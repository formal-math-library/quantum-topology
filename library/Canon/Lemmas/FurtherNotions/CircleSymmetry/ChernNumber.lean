import Canon.Lemmas.FurtherNotions.CharacterDual.Concentrated
import Canon.Lemmas.FurtherNotions.CircleSymmetry.RankZero
import Canon.Lemmas.FurtherNotions.CircleSymmetry.SpectrumCocycle
import Canon.Lemmas.FurtherNotions.CircleSymmetry.WindingSimplices
import Canon.Lemmas.StableHomotopy.ConcentratedDetection

/-!
# Integer invariants of surfaces with a circle bundle

For a group `Γ` that retracts to the circle the suspension spectrum of its classifying space, with a
point added, has a homomorphism from the second homotopy group to the integers that is not trivial:
the first Chern number.

## Main results

* `FurtherNotions.CircleSymmetry.exists_cocycle_of_retract`: the cocycle of the winding numbers.
* `FurtherNotions.CircleSymmetry.CocycleFamily.exists_character`: the homomorphism of a cocycle.
* `FurtherNotions.CircleSymmetry.exists_character_spectrum`: the statement above.
-/

open CategoryTheory Simplicial Opposite AlgebraicTopology CircleLevel MilnorJoin StiefelThom Matrix
open CobordismProgram CobordismProgram.coherentMapsSpace SequentialSpectrum
open FurtherNotions.CharacterDual

noncomputable section

namespace FurtherNotions.CircleSymmetry

/-- A space that retracts to the classifying space of the circle has an integral cocycle of degree
two, zero at a given point, that is not a coboundary over the complex numbers. -/
theorem exists_cocycle_of_retract {Y : Type} [TopologicalSpace Y] (y₀ : Y) (r : C(Y, Base Circle))
    (s : C(Base Circle, Y)) (h : ∀ b, r (s b) = b) :
    ∃ φ ∈ relativeCocycles ℤ Y ℤ {y₀} 2, ∀ b : singularCochain Y ℂ 1,
      SSet.coboundary (X := TopCat.toSSet.obj (TopCat.of Y)) b ≠ Int.castAddHom ℂ ∘ φ := by
  let w : singularCochain (Base Circle) ℤ 2 := windingNumber isPrincipalBundle_proj
  let σ₀ : (TopCat.toSSet.obj (TopCat.of Y)) _⦋2⦌ :=
    ((TopCat.of Y).toSSetObjEquiv (op ⦋2⦌)).symm (.const _ y₀)
  let u : singularCochain Y ℤ 2 := singularCochainMap ℤ ℤ 2 r w
  let k : singularCochain Y ℤ 2 := fun _ => u σ₀
  have hu : singularCoboundary ℤ Y ℤ 2 u = 0 := by
    refine (singularCochainMap_singularCoboundary ℤ ℤ 2 r w).symm.trans
      ((congrArg _ (funext fun σ => ?_)).trans (map_zero _))
    change ∑ i : Fin 4, ((-1) ^ (i : ℕ) : ℤ) • w ((TopCat.toSSet.obj _).δ i σ) = 0
    simpa only [δ_eq_restrictSimplex, smul_eq_mul] using
      sum_windingNumber_eq_zero isPrincipalBundle_proj σ
  have hk : singularCoboundary ℤ Y ℤ 2 k = 0 := funext fun σ => by
    change ∑ i : Fin 4, ((-1) ^ (i : ℕ) : ℤ) • u σ₀ = 0
    simp [Fin.sum_univ_four]
  refine ⟨u - k, ⟨mem_relativeCochains_iff_forall.2 fun σ hσ => ?_, LinearMap.mem_ker.2 ?_⟩,
    fun b hb => ?_⟩
  · obtain rfl : σ = σ₀ := ((TopCat.of Y).toSSetObjEquiv (op ⦋2⦌)).injective
      (ContinuousMap.ext hσ)
    exact sub_self _
  · rw [map_sub, hu, hk, sub_zero]
  · obtain ⟨σ, σ', hσ, hne⟩ := exists_windingNumber_ne
    have hs (σ : (TopCat.toSSet.obj (TopCat.of (Base Circle))) _⦋2⦌) :
        u ((TopCat.toSSet.map (TopCat.ofHom s)).app _ σ) = w σ := by
      have hr : TopCat.ofHom s ≫ TopCat.ofHom r = 𝟙 (TopCat.of (Base Circle)) :=
        TopCat.hom_ext (ContinuousMap.ext h)
      have e := congrArg (fun f => (TopCat.toSSet.map f).app (op ⦋2⦌) σ) hr
      rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_id] at e
      exact congrArg w e
    have e : SSet.coboundary (X := TopCat.toSSet.obj (TopCat.of Y)) b
          ((TopCat.toSSet.map (TopCat.ofHom s)).app _ σ) =
        SSet.coboundary (X := TopCat.toSSet.obj (TopCat.of Y)) b
          ((TopCat.toSSet.map (TopCat.ofHom s)).app _ σ') := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← SSet.δ_naturality_apply, ← SSet.δ_naturality_apply, hσ]
    rw [hb] at e
    exact hne ((hs σ).symm.trans ((sub_left_injective (Int.cast_injective e)).trans (hs σ')))

/-- A family of integral cocycles that starts with a cocycle that is not a coboundary over the
complex numbers gives a homomorphism from a homotopy group to the integers that is not trivial. -/
theorem CocycleFamily.exists_character {J : SequentialSpectrum.{0}} (hJ : J.IsAndersonDual 0)
    {X : SequentialSpectrum.{0}} {m : ℕ} (c : CocycleFamily ℤ m (singularSpectrum.obj X))
    (hc : ∀ b, SSet.coboundary b ≠ Int.castAddHom ℂ ∘ c.cocycle 0) :
    ∃ χ : X.homotopyGroup ((m + 2 : ℕ) : ℤ) →* Multiplicative ℤ, χ ≠ 1 := by
  let π := hoHomotopyGroupCommGrp.{0} ((m + 2 : ℕ) : ℤ)
  obtain ⟨e⟩ := (isConcentrated_cocyclesFrom ℤ m).nonempty_equiv
  let k := MulEquiv.ofBijective _ (weakEquivalences_realisationCounit X ((m + 2 : ℕ) : ℤ))
  let ψ : (spectrumRealisation.obj (singularSpectrum.obj X)).homotopyGroup ((m + 2 : ℕ) : ℤ) →*
      Multiplicative ℤ := e.toMonoidHom.comp (π.map c.classMap).hom
  refine ⟨ψ.comp k.symm.toMonoidHom, fun h => ?_⟩
  have h1 (b) : (π.map c.classMap).hom b = 1 := e.map_eq_one_iff.1
    ((congrArg ψ (k.symm_apply_apply b)).symm.trans (DFunLike.congr_fun h (k b)))
  obtain ⟨ι⟩ := (isConcentrated_cocyclesFrom ℂ m).nonempty_equiv
  have h0 : c.classMap ≫ realisationHo.map (cocyclesMap (Int.castAddHom ℂ) m) = 0 :=
    eq_zero_of_homotopyGroupMap_eq_one hJ (m + 2) (isConcentrated_cocyclesFrom ℂ m).subsingleton
      ι.toMonoidHom ι.bijective _ fun b =>
        (map_comp_hom_apply (F := π) c.classMap _ b).trans ((congrArg _ (h1 b)).trans (map_one _))
  obtain ⟨b, hb⟩ := c.exists_coboundary_of_classMap_comp_eq_zero (Int.castAddHom ℂ) h0
  exact hc b hb


section Retraction

variable {Γ : Type} [Group Γ] [TopologicalSpace Γ] (ρ : Γ →* orthogonalGroup (Fin 0) ℝ)

theorem not_isCollapsed_inl {P : Type} (x : Disc P true 0 0 0) :
    ¬ IsCollapsed (.inl x : Disc P true 0 0 0 ⊕ Unit) := fun h => by
  have h' : x.1.2.2 ⬝ᵥ x.1.2.2 = 1 := h
  simp [dotProduct] at h'

/-- The map from the first level of the suspension spectrum to the classifying space. -/
def levelToBase (χ : Γ →* Circle) (hχ : Continuous χ) :
    C(Space ρ (MilnorJoin Γ) true 0 0, Base Circle) where
  toFun := Quotient.lift (Sum.elim (fun x => proj Circle (mapFun χ x.1.1))
    fun _ => proj Circle (vertex 1)) (by
      rintro (x | u) b (⟨ha, hb⟩ | ⟨γ, rfl⟩)
      · exact (not_isCollapsed_inl x ha).elim
      · exact ((congrArg (proj Circle) (mapFun_smul χ γ x.1.1)).trans
          (isPrincipalBundle_proj.map_smul _ _)).symm
      · rcases b with y | u'
        · exact (not_isCollapsed_inl y hb).elim
        · rfl
      · rfl)
  continuous_toFun := ((continuous_proj.comp ((continuous_mapFun hχ).comp
    (continuous_fst.comp continuous_subtype_val))).sumElim continuous_const).quotient_lift _

/-- The point of the disc bundle over a point. -/
def discPoint {P : Type} (p : P) : Disc P true 0 0 0 :=
  ⟨(p, 0, 0), Matrix.ext fun i => i.elim0, fun _ => funext fun i => i.elim0, by simp⟩

/-- The map from the classifying space to the first level. -/
def baseToLevel (j : Circle →* Γ) (hj : Continuous j) :
    C(Base Circle, Space ρ (MilnorJoin Γ) true 0 0) where
  toFun := Quotient.lift (fun p => Quotient.mk (setoid ρ (MilnorJoin Γ) true 0 0)
    (.inl (discPoint (mapFun j p)))) (by
      rintro _ p ⟨z, rfl⟩
      have h : Disc.smul ρ (j z) (discPoint (mapFun j p)) = discPoint (mapFun j (z • p)) :=
        Subtype.ext (Prod.ext (mapFun_smul j z p).symm
          (Prod.ext (Matrix.ext fun _ i => i.elim0) rfl))
      exact (Quotient.sound (s := setoid ρ (MilnorJoin Γ) true 0 0) (a := .inl _) (b := .inl _)
        (.inr ⟨j z, congrArg Sum.inl h⟩)).symm)
  continuous_toFun := Continuous.quotient_lift ((continuous_quotient_mk'
    (s := setoid ρ (MilnorJoin Γ) true 0 0)).comp (continuous_inl.comp (Continuous.subtype_mk
      ((continuous_mapFun hj).prodMk continuous_const) _))) _

/-- A group that retracts to the circle has an integer invariant. -/
theorem exists_character_spectrum {J : SequentialSpectrum.{0}} (hJ : J.IsAndersonDual 0)
    (χ : Γ →* Circle) (hχ : Continuous χ) (j : Circle →* Γ) (hj : Continuous j)
    (h : ∀ z, χ (j z) = z) :
    ∃ c : (StiefelThom.spectrum ρ (MilnorJoin Γ) true 0).homotopyGroup ((0 + 2 : ℕ) : ℤ) →*
      Multiplicative ℤ, c ≠ 1 := by
  obtain ⟨φ, hφ, hφ'⟩ := exists_cocycle_of_retract (Space.base ρ) (levelToBase ρ χ hχ)
    (baseToLevel ρ j hj) (Quotient.ind fun p => congrArg (proj Circle)
      (Point.ext rfl (funext fun i => h _)))
  obtain ⟨c, rfl⟩ := exists_cocycleFamily (StiefelThom.spectrum ρ (MilnorJoin Γ) true 0)
    (cofibred_base ρ) (isCollapse_structMap ρ) hφ
  exact c.exists_character hJ hφ'

omit ρ in
/-- **The first Chern number**: the Madsen–Tillmann spectrum in dimension zero of a group that
retracts to the circle has an integer invariant in degree two. -/
theorem exists_character {n : ℕ} (hn : n = 0) (ρ : Γ →ₜ* orthogonalGroup (Fin n) ℝ)
    {J : SequentialSpectrum.{0}} (hJ : J.IsAndersonDual 0)
    (χ : Γ →* Circle) (hχ : Continuous χ) (j : Circle →* Γ) (hj : Continuous j)
    (h : ∀ z, χ (j z) = z) :
    ∃ c : (SequentialSpectrum.madsenTillmannSuspension ρ).homotopyGroup 2 →* Multiplicative ℤ,
      c ≠ 1 := by
  subst hn
  have h₂ : ((0 + 2 : ℕ) : ℤ) = 2 := by norm_num
  have h₃ := exists_character_spectrum ρ.toMonoidHom hJ χ hχ j hj h
  rw [h₂] at h₃
  exact h₃

end Retraction

end FurtherNotions.CircleSymmetry
