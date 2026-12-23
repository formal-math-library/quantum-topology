import Canon.Lemmas.InfinityCat.PointwiseAdjoint.InitialBase
import Canon.Lemmas.InfinityCat.PointwiseAdjoint.RestrictionChangeOfBase

/-!
# Pointwise finality from final objects over slices

A strongly final section with an arrow to `d` is final at a strongly initial vertex.  So such a
section is pointwise final as soon as its restrictions to
slices, left fibrations over `K` with strongly initial vertices reaching every vertex, stay
strongly final; for sheaves this is base change along the maps of affines between the points of a
prestack.  By change of base this gives pointwise final objects over the edges of any base to
which `K` maps by a left fibration (Ben-Zvi, Francis and Nadler, proof of Proposition 3.10).

## Main results

* `InfinityCat.LocalComma.isPointwiseFinal_toComma_of_restrictions`: the criterion.
* `InfinityCat.LocalComma.exists_isPointwiseFinal_of_restriction`: objects over simplices below.
-/

universe u

open CategoryTheory SSet Simplicial Limits MonoidalCategory CartesianMonoidalCategory Opposite
open SSet.ArrowRetraction

noncomputable section

namespace InfinityCat

open MarkedPair

namespace LocalComma

variable {X S K Z : SSet.{u}} {q : X ⟶ S} {v : K ⟶ S} {z : Z ⟶ K}
  {d : (sectionsOver q (z ≫ v)) _⦋0⦌} [Quasicategory S]

/-- **A section is pointwise final when its restrictions to slices are strongly final.** -/
theorem isPointwiseFinal_toComma_of_restrictions (hq : IsCoCartesianFibration q)
    {u : (restrictionComma q v z d) _⦋0⦌}
    (h : ∀ p : K _⦋0⦌, ∃ (K' Z' : SSet.{u}) (g : K' ⟶ K) (z' : Z' ⟶ K') (gZ : Z' ⟶ Z)
      (hz : IsPullback gZ z' z g) (x : K' _⦋0⦌),
      leftFibrations g ∧ g.app _ x = p ∧ IsStronglyInitial x ∧
        IsStronglyFinal ((restrictionBaseMap hz.w q v (d := d) rfl).app _ u)) :
    IsPointwiseFinal ((toComma q v z d).app _ u) := by
  intro p σp hp
  obtain ⟨K', Z', g, z', gZ, hz, x, hg, rfl, hx, hu⟩ := h p
  obtain rfl : SSet.yonedaEquiv.symm x ≫ g = σp := by
    rw [← hp, Category.comp_id, SSet.yonedaEquiv_symm_comp]
  let k : (Δ[0] : SSet.{u}) ⟶ K' := SSet.yonedaEquiv.symm x
  have hk : k ≫ 𝟙 K' = k := Category.comp_id k
  have w₁ : g ≫ 𝟙 K = 𝟙 K' ≫ g := (Category.comp_id g).trans (Category.id_comp g).symm
  have w₂ : k ≫ 𝟙 K' ≫ g = k ≫ g := congrArg (k ≫ ·) (Category.id_comp g)
  let w := (toComma q v z d).app _ u
  -- the image at the vertex, moved to the slice
  have e : map q v z d g w₁ ≫ map q v z d k w₂ =
      map q v z d (SSet.yonedaEquiv.symm (g.app _ x)) hp :=
    map_comp _ _ _ _ hp (SSet.yonedaEquiv_symm_comp _ _)
  have h₁ := map_baseMap (q := q) (v := v) (d := d) hz.w rfl k (σ := 𝟙 K') (σ' := k) hk
  have h₂ := restrictionBaseMap_toComma hz.w q v (d := d) rfl
  have h₃ := isStronglyFinal_map_toComma_of_initial (y := k) hq
    ((Equiv.apply_symm_apply SSet.yonedaEquiv x).symm ▸ hx) hu
  have h₄ : (baseMap hz.w q v (d := d) rfl k).app _
        ((map q v z d k w₂).app _ ((map q v z d g w₁).app _ w)) =
      (map q (g ≫ v) z' _ k hk).app _ ((toComma q (g ≫ v) z' _).app _
        ((restrictionBaseMap hz.w q v (d := d) rfl).app _ u)) :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app h₁ (op ⦋0⦌))
        ((map q v z d g w₁).app _ w)).trans
      (congrArg ((map q (g ≫ v) z' _ k hk).app _)
        (ConcreteCategory.congr_hom (NatTrans.congr_app h₂ (op ⦋0⦌)) u).symm)
  have h₅ : IsStronglyFinal ((map q v z d k w₂).app _ ((map q v z d g w₁).app _ w)) :=
    (isStronglyFinal_baseMap_iff hq hg hz rfl _).1 (h₄ ▸ h₃)
  exact (ConcreteCategory.congr_hom (NatTrans.congr_app e (op ⦋0⦌)) w) ▸ h₅

/-- **Pointwise final objects below** are given by pointwise final sections above: over a map
that lifts along a left fibration `g` to one to `K'`, a section over `K'` with pointwise final
image gives a pointwise final object. -/
theorem exists_isPointwiseFinal_of_restriction (hq : IsCoCartesianFibration q)
    {K' Z' L : SSet.{u}} {g : K' ⟶ K} {z' : Z' ⟶ K'} {gZ : Z' ⟶ Z} (hg : leftFibrations g)
    (hz : IsPullback gZ z' z g)
    {u : (restrictionComma q (g ≫ v) z' ((restriction q gZ
      (by rw [← Category.assoc, hz.w, Category.assoc] : gZ ≫ z ≫ v = z' ≫ g ≫ v)).app _ d)) _⦋0⦌}
    (hu : IsPointwiseFinal ((toComma q (g ≫ v) z' _).app _ u)) (σ : L ⟶ K') :
    ∃ w : (comma q v z d (σ ≫ g)) _⦋0⦌, IsPointwiseFinal w :=
  (exists_isPointwiseFinal_comp_iff hq hg hz rfl).2 ⟨_, hu.map σ (Category.comp_id σ)⟩

end LocalComma

end InfinityCat
