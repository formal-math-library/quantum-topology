import Canon.Lemmas.FoundationalLemmas.SphereLSpectrum.Levels
import Canon.AlgebraicTopology.Spectrum.SModule.SAlg
import Canon.Lemmas.FoundationalLemmas.Hopkins.OrbitSpace
import Canon.Lemmas.FoundationalLemmas.SphereLSpectrum.Action
import Canon.Lemmas.FoundationalLemmas.SphereLSpectrum.Suspension

/-!
# The unit of the sphere `𝕃`-spectrum

## Main results

* `FoundationalLemmas.SphereLSpectrum.unit_act_algebraOfTwisted`: the unit of the sphere is
  equivariant.
-/

universe u v

open CategoryTheory OnePoint Topology CoordinateFree

noncomputable section

namespace FoundationalLemmas.SphereLSpectrum

open CoordinateFree.IndexingSet (mapIsometry zeroLevel)

variable {U : Type u} [NormedAddCommGroup U] [InnerProductSpace ℝ U]

variable (U) in
/-- The space `ℒ(2)` of isometries `U ⊕ U → U`. -/
abbrev IsometrySum : Type u := LinearIsometrySpace (PiLp 2 fun _ : Fin 2 => U) U

/-- A universe has an isometry `U ⊕ U → U`. -/
theorem nonempty_isometrySum [IsUniverse U] : Nonempty (IsometrySum U) := by
  obtain ⟨b, hb⟩ := Hopkins.exists_orthonormalBasis_nat (U := U)
  let c : Module.Basis (Σ _ : Fin 2, ℕ) ℝ (PiLp 2 fun _ : Fin 2 => U) :=
    (Pi.basis fun _ : Fin 2 => b).map (WithLp.linearEquiv 2 ℝ (Fin 2 → U)).symm
  have hc : ∀ p : Σ _ : Fin 2, ℕ, c p = Hopkins.summand p.1 (b p.2) := fun p => by
    simp only [c, Module.Basis.map_apply, Pi.basis_apply, Hopkins.summand_apply]
    rfl
  have hco : Orthonormal ℝ c := by
    refine orthonormal_iff_ite.2 fun p q => ?_
    obtain ⟨i, n⟩ := p
    obtain ⟨j, m⟩ := q
    rw [hc, hc]
    by_cases hij : i = j
    · subst hij
      rw [LinearIsometry.inner_map_map, orthonormal_iff_ite.1 hb n m]
      exact if_congr (by simp) rfl rfl
    · rw [if_neg fun h => hij (congrArg Sigma.fst h), Hopkins.summand_apply, Hopkins.summand_apply]
      simp [PiLp.inner_apply, Fin.sum_univ_two]
      fin_cases i <;> fin_cases j <;> simp_all
  have hw : Orthonormal ℝ fun p : Σ _ : Fin 2, ℕ => b (2 * p.2 + p.1) :=
    hb.comp _ fun ⟨i, n⟩ ⟨j, m⟩ h => by
      have h' : 2 * n + (i : ℕ) = 2 * m + (j : ℕ) := h
      have := i.isLt
      have := j.isLt
      obtain rfl : i = j := Fin.ext (by omega)
      obtain rfl : n = m := by omega
      rfl
  exact ⟨⟨(c.constr ℝ fun p => b (2 * p.2 + p.1)).isometryOfOrthonormal hco (by
    simpa [Function.comp_def] using hw)⟩⟩

/-- The image of the level `0` is the level `0`. -/
theorem mapIsometry_zeroLevel (k : U →ₗᵢ[ℝ] U) : mapIsometry k zeroLevel = zeroLevel :=
  Subtype.ext (Submodule.map_bot _)

/-- Structure maps at equal levels and equal vectors agree. -/
theorem structureMap_heq (Y : Prespectrum.{u, v} (allLevels U)) {V V' W W' : allLevels U}
    (hV : V = V') (hW : W = W')
    (h : V.1 ≤ W.1) (h' : V'.1 ≤ W'.1) {y : Y.space V} {y' : Y.space V'} (hy : y ≍ y')
    {a : ↥(W.1 ⊓ V.1ᗮ)} {a' : ↥(W'.1 ⊓ V'.1ᗮ)} (ha : (a : U) = a') :
    Y.structureMap V W h (y, OnePoint.some a) ≍
      Y.structureMap V' W' h' (y', OnePoint.some a') := by
  subst hV hW
  cases eq_of_heq hy
  cases Subtype.ext ha
  rfl

variable (E : SuspensionSpectrum.{u, 0, v} (allLevels U) (∞ : OnePoint (EuclideanSpace ℝ (Fin 0))))

/-- The point `1` of `S⁰` at the level `0` of the sphere. -/
def origin : E.spectrum.obj.space (zeroLevel (U := U)) :=
  E.unit.map zeroLevel (OnePoint.some 0, OnePoint.some 0)

/-- The point `v` of the sphere is the translate of the origin by `v`. -/
theorem unit_eq_structureMap (V : allLevels U) (v : V.1) :
    E.unit.map V (OnePoint.some v, OnePoint.some 0) =
      E.spectrum.obj.structureMap zeroLevel V bot_le
        (origin E, OnePoint.some (levelHomeomorph V.1 v)) := by
  refine (congrArg (fun z => E.unit.map V (OnePoint.some z, OnePoint.some 0))
    (Subtype.ext ?_)).trans
      (E.unit.map_structureMap zeroLevel V bot_le 0 (levelHomeomorph V.1 v) (OnePoint.some 0))
  exact (zero_add (v : U)).symm

/-- The suspension hom `v ↦ σ(y, v)` of a point `y` at the level `0`. -/
def translateHom {Y : Prespectrum.{u, v} (allLevels U)} (y : Y.space (zeroLevel (U := U))) :
    SuspensionHom (∞ : OnePoint (EuclideanSpace ℝ (Fin 0))) Y where
  map V :=
    { toFun := fun p => p.2.elim (Y.base V) fun _ =>
        Y.structureMap zeroLevel V bot_le (y, (levelHomeomorph V.1).onePointCongr p.1)
      continuous_toFun := by
        have : DiscreteTopology (OnePoint (EuclideanSpace ℝ (Fin 0))) :=
          discreteTopology_sphereZero
        refine continuous_prod_of_discrete_right.2 fun x => ?_
        induction x using OnePoint.rec with
        | infty => exact continuous_const
        | coe _ =>
          exact (Y.structureMap _ _ _).continuous.comp
            (continuous_const.prodMk (levelHomeomorph V.1).onePointCongr.continuous) }
  map_infty V x := by
    induction x using OnePoint.rec with
    | infty => rfl
    | coe x => exact Y.structureMap_infty _ _ _ y
  map_base V v := rfl
  map_structureMap V W h v a x := by
    induction x using OnePoint.rec with
    | infty => exact (Y.structureMap_base V W h _).symm
    | coe x => exact (Y.structureMap_trans _ _ _ _ h y (levelHomeomorph V.1 v) a).symm

variable {E}
variable (𝕃 : LinearIsometriesMonad.{u, v} U)
  (τ : TwistedHom (ContinuousMap.id (LinearIsometrySpace U U)) E.spectrum.obj E.spectrum.obj)
  (hτ : ∀ k (V : allLevels U) (v : V.1) x, (τ.hom k).map V (E.unit.map V (OnePoint.some v, x)) =
    E.unit.map (mapIsometry k.toLinearIsometry V)
      (OnePoint.some ⟨k.toLinearIsometry v, Submodule.mem_map_of_mem v.2⟩, x))

/-- The tautological unit `S^V → S_V` of the sphere is equivariant. -/
theorem unit_act_algebraOfTwisted (k : LinearIsometrySpace U U) (V : allLevels U) (v : V.1) :
    LSpectrum.act (algebraOfTwisted 𝕃 τ hτ) k V
        (E.unit.map V (OnePoint.some v, OnePoint.some 0)) =
      E.unit.map (mapIsometry k.toLinearIsometry V)
        (OnePoint.some ⟨k.toLinearIsometry v, Submodule.mem_map_of_mem v.2⟩, OnePoint.some 0) :=
  act_algebraOfTwisted 𝕃 τ hτ k V v _

/-- The origin is fixed by every isometry. -/
theorem act_origin (k : LinearIsometrySpace U U) :
    LSpectrum.act (algebraOfTwisted 𝕃 τ hτ) k zeroLevel (origin E) ≍ origin E :=
  (heq_of_eq (act_algebraOfTwisted 𝕃 τ hτ k zeroLevel 0 _)).trans
    (unit_heq E (mapIsometry_zeroLevel k.toLinearIsometry)
      (map_zero k.toLinearIsometry.toLinearMap) _)

end FoundationalLemmas.SphereLSpectrum
