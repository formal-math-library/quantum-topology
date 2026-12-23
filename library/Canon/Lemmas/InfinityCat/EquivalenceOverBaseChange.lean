import Canon.InfinityCat.EquivalenceOver
import Canon.Lemmas.InfinityCat.BaseChange
import Canon.Lemmas.InfinityCat.Straightening.Edges

/-!
# Base change of equivalences over a base

An equivalence over the base between inner fibrations pulls back along any map from a
quasicategory to an equivalence: the transformations pull back, and their components lie in
fibres, which are unchanged.

## Main results

* `InfinityCat.IsEquivalenceOver.isEquivalence_baseChange`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Limits Opposite SSet

namespace InfinityCat

variable {X Y S T : SSet.{u}} {p : X ⟶ S} {q : Y ⟶ S}

/-- A natural equivalence over the base pulls back to a natural equivalence. -/
theorem AreNaturallyEquivalentOver.baseChange {A Z' : SSet.{u}} {iZ : Z' ⟶ Y} {r : Z' ⟶ T}
    {f : T ⟶ S} (hZ : IsPullback iZ r q f) {F G : A ⟶ Y} (h : AreNaturallyEquivalentOver q F G)
    {i : Z' ⟶ A} {F' G' : Z' ⟶ Z'} (hF : F' ≫ iZ = i ≫ F) (hF' : F' ≫ r = r)
    (hG : G' ≫ iZ = i ≫ G) (hG' : G' ≫ r = r) : AreNaturallyEquivalent F' G' := by
  obtain ⟨-, H, h₀, h₁, hH, hk⟩ := h
  let K : Z' ⊗ Δ[1] ⟶ Z' := hZ.lift (i ▷ Δ[1] ≫ H) (fst _ _ ≫ r) (by
    rw [Category.assoc, hH, whiskerRight_fst_assoc, ← reassoc_of% hF, hZ.w,
      reassoc_of% hF', Category.assoc])
  refine ⟨K, hZ.hom_ext ?_ ?_, hZ.hom_ext ?_ ?_, fun z => ?_⟩
  · rw [Category.assoc, hZ.lift_fst, ι₀_comp_assoc, h₀, hF]
  · rw [Category.assoc, hZ.lift_snd, ι₀_fst_assoc, hF']
  · rw [Category.assoc, hZ.lift_fst, ι₁_comp_assoc, h₁, hG]
  · rw [Category.assoc, hZ.lift_snd, ι₁_fst_assoc, hG']
  · obtain ⟨e, he, hi⟩ := hk (i.app _ z)
    have hs : f.app _ (r.app _ z) = (F ≫ q).app _ (i.app _ z) := by
      have h₂ : r ≫ f = i ≫ F ≫ q := by rw [← reassoc_of% hF, hZ.w, reassoc_of% hF']
      exact congrArg (fun φ : Z' ⟶ S => φ.app _ z) h₂
    let v : (fibre q ((F ≫ q).app _ (i.app _ z)) : SSet.{u}) ⟶ Z' :=
      hZ.lift (fibre q _).ι (SSet.const (r.app _ z)) (by
        rw [fibre_ι_comp, const_comp, hs])
    refine isInvertibleEdge_of_edge_eq ?_ (hi.map v)
    change v.app _ e = _
    have hw : lift (SSet.const z) (𝟙 Δ[1]) ≫ i ▷ Δ[1] =
        lift (SSet.const (i.app _ z)) (𝟙 Δ[1]) := by
      rw [lift_whiskerRight, const_comp]
    let ec : (Δ[1] : SSet.{u}) ⟶ (fibre q ((F ≫ q).app _ (i.app _ z)) : SSet.{u}) :=
      SSet.yonedaEquiv.symm e
    have hec : ec ≫ v = lift (SSet.const z) (𝟙 Δ[1]) ≫ K := by
      refine hZ.hom_ext ?_ ?_
      · rw [Category.assoc, Category.assoc, hZ.lift_fst, hZ.lift_fst, reassoc_of% hw]
        refine SSet.yonedaEquiv.injective ((SSet.yonedaEquiv_comp _ _).trans ?_)
        rw [Equiv.apply_symm_apply]
        exact he
      · rw [Category.assoc, Category.assoc, hZ.lift_snd, hZ.lift_snd, comp_const,
          lift_fst_assoc, const_comp]
    have := (SSet.yonedaEquiv_comp ec v).symm.trans (congrArg SSet.yonedaEquiv hec)
    rwa [Equiv.apply_symm_apply] at this

/-- An equivalence over the base between inner fibrations pulls back to an equivalence along a
map from a quasicategory. -/
theorem IsEquivalenceOver.isEquivalence_baseChange [Quasicategory T] [InnerFibration p]
    [InnerFibration q]
    {e : X ⟶ Y} (he : IsEquivalenceOver p q e) {f : T ⟶ S} {X' Y' : SSet.{u}} {iX : X' ⟶ X}
    {p' : X' ⟶ T} (hX : IsPullback iX p' p f) {iY : Y' ⟶ Y} {q' : Y' ⟶ T}
    (hY : IsPullback iY q' q f) {e' : X' ⟶ Y'} (he₁ : e' ≫ iY = iX ≫ e)
    (he₂ : e' ≫ q' = p') :
    IsEquivalence e' := by
  have : InnerFibration p' := Straightening.innerFibration_of_isPullback hX inferInstance
  have : InnerFibration q' := Straightening.innerFibration_of_isPullback hY inferInstance
  have : Quasicategory X' := quasicategory_of_innerFibration p'
  have : Quasicategory Y' := quasicategory_of_innerFibration q'
  obtain ⟨he₀, g, hg, hXX, hYY⟩ := he
  let g' : Y' ⟶ X' := hX.lift (iY ≫ g) q' (by rw [Category.assoc, hg, hY.w])
  refine ⟨inferInstance, inferInstance, g', ?_, ?_⟩
  · refine hXX.baseChange hX (i := iX) ?_ ?_ ?_ ?_
    · rw [Category.id_comp, Category.comp_id]
    · rw [Category.id_comp]
    · rw [Category.assoc, hX.lift_fst, reassoc_of% he₁]
    · rw [Category.assoc, hX.lift_snd, he₂]
  · refine hYY.baseChange hY (i := iY) ?_ ?_ ?_ ?_
    · rw [Category.assoc, he₁, hX.lift_fst_assoc, Category.assoc]
    · rw [Category.assoc, he₂, hX.lift_snd]
    · rw [Category.id_comp, Category.comp_id]
    · rw [Category.id_comp]

end InfinityCat
