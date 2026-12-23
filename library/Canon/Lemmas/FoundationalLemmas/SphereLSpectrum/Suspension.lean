import Canon.AlgebraicTopology.Spectrum.SpaceAction
import Canon.AlgebraicTopology.Spectrum.Spectrification
import Canon.AlgebraicTopology.Spectrum.IndexingSetEquivalence

/-!
# The sphere spectrum on an indexing set is a suspension spectrum

The sphere prespectrum `V ↦ S^V` on the indexing set `A` has structure maps
`S^V ∧ S^{W - V} → S^W`, `(v, a) ↦ v + a`. Its spectrification is the suspension spectrum
`Σ^∞ S⁰`, with unit `(v, 1) ↦ v`.

## Main results

* `FoundationalLemmas.SphereLSpectrum.spherePrespectrum`: the sphere prespectrum.
* `FoundationalLemmas.SphereLSpectrum.spherePrespectrumHomEquiv`: its maps to `Y` are the
  suspension homs of `S⁰` into `Y`.
* `FoundationalLemmas.SphereLSpectrum.suspensionSphereZero`: its spectrification is `Σ^∞ S⁰`.
-/

universe u v

open CategoryTheory OnePoint Topology CoordinateFree

noncomputable section

namespace FoundationalLemmas.SphereLSpectrum

variable {U : Type u} [NormedAddCommGroup U] [InnerProductSpace ℝ U] {A : IndexingSet U}

/-- A subspace as the orthogonal complement of zero in it. -/
def levelHomeomorph (V : Submodule ℝ U) : ↥V ≃ₜ ↥(V ⊓ (⊥ : Submodule ℝ U)ᗮ) where
  toFun v := ⟨v.1, v.2, by simp⟩
  invFun v := ⟨v.1, v.2.1⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_subtype_val.subtype_mk _
  continuous_invFun := continuous_subtype_val.subtype_mk _

/-- For `V ≤ W`, addition identifies `V × (W - V)` with `W`. -/
def levelAdd (V W : A) (h : V.1 ≤ W.1) : ↥V.1 × ↥(W.1 ⊓ V.1ᗮ) ≃ₜ ↥W.1 :=
  (((levelHomeomorph V.1).prodCongr (Homeomorph.refl _)).trans (complementAdd bot_le h)).trans
    (levelHomeomorph W.1).symm

variable (A) in
/-- The sphere prespectrum `V ↦ S^V`, with structure maps `(v, a) ↦ v + a`. -/
def spherePrespectrum : Prespectrum.{u, u} A where
  space V := OnePoint ↥V.1
  base _ := ∞
  structureMap V W h := join (levelAdd V W h)
  structureMap_base _ _ _ a := join_infty_left _ a
  structureMap_infty _ _ _ x := join_infty_right _ x
  structureMap_self V x := by
    induction x using OnePoint.rec with
    | infty => exact join_infty_left _ _
    | coe v => exact congrArg OnePoint.some (Subtype.ext (add_zero (v : U)))
  structureMap_trans V₁ V₂ V₃ h₁₂ h₂₃ x a b := by
    induction x using OnePoint.rec with
    | infty => simp
    | coe v => exact congrArg OnePoint.some (Subtype.ext (add_assoc (v : U) a b))

/-- The two points of `S⁰` are discrete. -/
theorem discreteTopology_sphereZero : DiscreteTopology (OnePoint (EuclideanSpace ℝ (Fin 0))) :=
  haveI : Finite (OnePoint (EuclideanSpace ℝ (Fin 0))) :=
    inferInstanceAs (Finite (Option (EuclideanSpace ℝ (Fin 0))))
  inferInstance

attribute [local instance] discreteTopology_sphereZero

/-- Every finite point of `S⁰` is the point `1`. -/
theorem coe_eq_one (x : EuclideanSpace ℝ (Fin 0)) :
    (x : OnePoint (EuclideanSpace ℝ (Fin 0))) = OnePoint.some 0 :=
  congrArg OnePoint.some (Subsingleton.elim x 0)

/-- `(v, 1) ↦ v`, and everything else goes to the base point. -/
def levelUnit (V : A) :
    C(OnePoint ↥V.1 × OnePoint (EuclideanSpace ℝ (Fin 0)), OnePoint ↥V.1) where
  toFun p := p.2.elim ∞ fun _ => p.1
  continuous_toFun := continuous_prod_of_discrete_right.2 fun x => by
    induction x using OnePoint.rec with
    | infty => exact continuous_const
    | coe _ => exact continuous_id

variable (A) in
/-- The unit `S^V ∧ S⁰ → S^V` of the sphere prespectrum. -/
def sphereUnit :
    SuspensionHom (∞ : OnePoint (EuclideanSpace ℝ (Fin 0))) (spherePrespectrum A) where
  map := levelUnit
  map_infty V x := by induction x using OnePoint.rec <;> rfl
  map_base _ _ := rfl
  map_structureMap V W h v a x := by
    induction x using OnePoint.rec with
    | infty => exact (join_infty_left _ _).symm
    | coe x => rfl

/-- A map of the sphere prespectrum into `Y` is the same as a suspension hom of `S⁰` into `Y`. -/
def spherePrespectrumHomEquiv (Y : Prespectrum.{u, u} A) :
    (spherePrespectrum A ⟶ Y) ≃ SuspensionHom (∞ : OnePoint (EuclideanSpace ℝ (Fin 0))) Y where
  toFun f :=
    { map := fun V => (f.map V).comp (levelUnit V)
      map_infty := fun V x =>
        (congrArg (f.map V) ((sphereUnit A).map_infty V x)).trans (f.map_base V)
      map_base := fun V v =>
        (congrArg (f.map V) ((sphereUnit A).map_base V v)).trans (f.map_base V)
      map_structureMap := fun V W h v a x =>
        (congrArg (f.map W) ((sphereUnit A).map_structureMap V W h v a x)).trans
          (f.map_structureMap V W h _) }
  invFun g :=
    { map := fun V => (g.map V).comp ⟨fun v => (v, OnePoint.some 0),
        continuous_id.prodMk continuous_const⟩
      map_base := fun V => g.map_infty V _
      map_structureMap := fun V W h p => by
        obtain ⟨(v : OnePoint ↥V.1), a⟩ := p
        induction a using OnePoint.rec with
        | infty =>
          exact ((congrArg (fun z => g.map W (z, OnePoint.some 0))
            (join_infty_right (levelAdd V W h) v)).trans (g.map_infty W _)).trans
              (Y.structureMap_infty V W h _).symm
        | coe a =>
          induction v using OnePoint.rec with
          | infty =>
            exact (g.map_infty W _).trans ((Y.structureMap_base V W h _).symm.trans
              (congrArg (fun z => Y.structureMap V W h (z, OnePoint.some a))
                (g.map_infty V _).symm))
          | coe v => exact g.map_structureMap V W h v a _ }
  left_inv f := by
    refine Prespectrum.Hom.ext (funext fun V => ContinuousMap.ext fun v => ?_)
    rfl
  right_inv g := by
    refine SuspensionHom.ext (funext fun V => ContinuousMap.ext fun p => ?_)
    obtain ⟨v, x⟩ := p
    induction x using OnePoint.rec with
    | infty => exact (g.map_infty V _).trans (g.map_base V v).symm
    | coe x =>
      show g.map V (v, OnePoint.some 0) = g.map V (v, _)
      rw [coe_eq_one x]

variable (A) in
/-- The suspension spectrum `Σ^∞ S⁰`: the spectrification of the sphere prespectrum. -/
def suspensionSphereZero :
    SuspensionSpectrum.{u, 0, u} A (∞ : OnePoint (EuclideanSpace ℝ (Fin 0))) where
  spectrum := Prespectrum.spectrification (spherePrespectrum A)
  unit := spherePrespectrumHomEquiv _ (spherePrespectrum A).toSpectrification
  universal Y g := by
    refine ⟨Prespectrum.descend ((spherePrespectrumHomEquiv Y.obj).symm g),
      fun V => ContinuousMap.ext fun p => ?_, fun f hf => ?_⟩
    · refine Eq.trans ?_ (congrArg (fun k => k.map V p)
        ((spherePrespectrumHomEquiv Y.obj).apply_symm_apply g))
      exact congrArg (fun F : spherePrespectrum A ⟶ Y.obj => F.map V (levelUnit V p))
        (Prespectrum.toSpectrification_descend _)
    · refine Prespectrum.spectrification_hom_ext ?_
      rw [Prespectrum.toSpectrification_descend, Equiv.eq_symm_apply]
      exact SuspensionHom.ext (funext hf)

end FoundationalLemmas.SphereLSpectrum
