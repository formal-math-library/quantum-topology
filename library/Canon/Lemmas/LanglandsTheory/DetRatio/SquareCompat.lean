import Canon.Lemmas.LanglandsSpectral.HK.DetTorsion.SquareMap

/-!
# Maps of modifications compatible with the complements

Two maps of sides over a map of disc squares respect the lattices as soon as both commute, on the
complements of the supports, with one map of the torsors there: partners then go to partners.

## Main results

* `LanglandsTheory.partners_boxHom`
* `LanglandsTheory.isLatticeHom_of_complement`
-/

noncomputable section

universe u

open CategoryTheory Limits TopologicalSpace MonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.DetCohomology AlgebraicGeometry.SchemeTorsor LanglandsSpectral
open ClassicalLanglands hiding associatedBundle

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LanglandsTheory

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {C S S' : Over (Spec (CommRingCat.of k))} {σ : S' ⟶ S}
  {c : DiscSquare H (C ⊗ S)} {c' : DiscSquare H (C ⊗ S')} {h : DiscSquare.Hom σ c c'}
  {F G : c.Side} {F' G' : c'.Side} (g : DiscSquare.Side.Hom h F F')
  (g' : DiscSquare.Side.Hom h G G') (V : FDComod.{u, u} k H)
  {σ₀ : c'.Y₀ ⟶ c.Y₀} (hσ₀ : σ₀ ≫ c.ι = c'.ι ≫ C ◁ σ) (p₀ : MapOver σ₀ c'.P₀ c.P₀)
  (hF : p₀.hom ≫ F.e.hom = F'.e.hom ≫ g.p.hom) (hG : p₀.hom ≫ G.e.hom = G'.e.hom ≫ g'.p.hom)

include hσ₀ in
/-- The inverse image of a box on the complement goes into that of the box below. -/
theorem complement_box_le {W : S.left.affineOpens} {W' : S'.left.affineOpens}
    (hW : W'.1 ≤ σ.left ⁻¹ᵁ W.1) (U : C.left.Opens) :
    c'.ι.left ⁻¹ᵁ box C.hom S' U W'.1 ≤ σ₀.left ⁻¹ᵁ (c.ι.left ⁻¹ᵁ box C.hom S U W.1) := by
  intro x hx
  show c.ι.left (σ₀.left x) ∈ box C.hom S U W.1
  rw [show c.ι.left (σ₀.left x) = (C ◁ σ).left (c'.ι.left x) from
    congrArg (fun t : c'.Y₀ ⟶ C ⊗ S => t.left x) hσ₀]
  exact box_le_preimage_whisker σ U hW hx

include hσ₀ hF hG in
/-- **Maps compatible with one map on the complements take partners to partners.** -/
theorem partners_boxHom {W : S.left.affineOpens} {W' : S'.left.affineOpens}
    (hW : W'.1 ≤ σ.left ⁻¹ᵁ W.1) {U : C.left.Opens}
    {s : Γ(bundle F V, box C.hom S U W.1)} {t : Γ(bundle G V, box C.hom S U W.1)}
    (hst : (s, t) ∈ partners F.e G.e V (box C.hom S U W.1)) :
    (boxHom g V hW U s, boxHom g' V hW U t) ∈ partners F'.e G'.e V (box C.hom S' U W'.1) := by
  have hs := comparisonHom_square V F.e p₀ g.p F'.e hF le_rfl (complement_box_le hσ₀ hW U)
    (box_le_preimage_whisker σ U hW) le_rfl s
  have ht := comparisonHom_square V G.e p₀ g'.p G'.e hG le_rfl (complement_box_le hσ₀ hW U)
    (box_le_preimage_whisker σ U hW) le_rfl t
  exact hs.symm.trans ((congrArg _ ((mem_partners V).1 hst)).trans ht)

include hσ₀ hF hG in
/-- **Maps compatible with one map on the complements respect the lattices.** -/
theorem isLatticeHom_of_complement {M M' N N' : ℕ} {hL : F.IsLattice G V M M'}
    {hL' : F'.IsLattice G' V N N'} (hle : (c.I ^ M).comap (C ◁ σ).left ≤ c'.I ^ N) :
    IsLatticeHom g g' V hL hL' where
  le := hle
  map_partner _ _ hW U s :=
    (latticeMap_eq hL' (s := ⟨_, boxHom_mem_latticeBox g V hW hle U s⟩)
      (partners_boxHom g g' V hσ₀ p₀ hF hG hW (latticeMap_mem hL U s))).symm

end LanglandsTheory

end
