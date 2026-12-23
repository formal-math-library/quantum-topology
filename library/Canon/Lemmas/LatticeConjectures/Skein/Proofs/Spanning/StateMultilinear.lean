/-
The values at graphs of coupons are multilinear in the coupons.
-/
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Loop.Assembly
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Spanning.StateBoxes

/-!
# Invariants at graphs of coupons

The graph of coupons of a thickened graph is isotopic in the core to the graph of the coupons in
the boxes of the vertices with the lanes outside them, and an invariant is multilinear in the
contents of boxes.

## Main results

* `LatticeConjectures.Skein.IsRegionInvariant.exists_multilinearMap_couponGraph`: invariants are
  multilinear in the coupons of a graph of coupons.
-/

open CategoryTheory MonoidalCategory CombinatorialMapB RibbonGraphB RibbonDiagramB RibbonSkein
open Set Function
open scoped ContDiff Manifold

noncomputable section

namespace LatticeConjectures.Skein

universe u v w

variable {D : Type u} [Fintype D] [DecidableEq D] {V E F : Type*} [Fintype V]
  [Fintype E] {Γ : CombinatorialMapB D V E F}
  {C : Type w} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [BraidedCategory C] [RightRigidCategory C] [MonoidalPreadditive C] [MonoidalLinear ℂ C]
  {θ : 𝟭 C ≅ 𝟭 C} {Z : Type*} [AddCommGroup Z] [Module ℂ Z] {U : Set (ℝ × ℝ × ℝ)}
  {f : InManifold C spaceManifoldOrientation → Z}

/-- **An invariant is multilinear in the coupons of a graph of coupons.** -/
theorem IsRegionInvariant.exists_multilinearMap_couponGraph (hf : IsRegionInvariant ℂ θ U f)
    (hθ : TensorCat.IsRibbon θ) (G : ThickGraph Γ) (hU : G.core ⊆ U) (hΓ : Γ.IsTrivalent)
    (up : E → Bool) (col : E → C) :
    ∃ Φ : MultilinearMap ℂ (fun v => 𝟙_ C ⟶ G.coupColour up col v) Z,
      ∀ φ, f (G.couponGraph hΓ isSpaceChart_id (subset_univ _) up col φ) = Φ φ := by
  classical
  obtain ⟨P, hl, -⟩ := exists_boxProfile [((1 / 4 : ℝ), (-1 : ℝ)), (5 / 8, 0), (7 / 8, 1)]
    (by norm_num) (by norm_num) (y₀ := 0) (δ := 1 / 8) (by norm_num) (by norm_num)
  have hP : ∀ _v : V, P.across (1 / 4) = -1 ∧ P.across (5 / 8) = 0 ∧ P.across (7 / 8) = 1 :=
    fun _ => ⟨hl ((1 / 4 : ℝ), (-1 : ℝ)) (by simp), hl ((5 / 8 : ℝ), (0 : ℝ)) (by simp),
      hl ((7 / 8 : ℝ), (1 : ℝ)) (by simp)⟩
  obtain ⟨S₀, hS, hS₀, hfig⟩ := G.exists_laneShape up col hP hΓ
  have hσ := G.isBoxes_vertexBox fun _ : V => P
  have hσU : ∀ j, (id ∘ G.stateBox (fun _ => P) j) '' Icc 0 1 ⊆ U := by
    rintro j _ ⟨x, -, rfl⟩
    exact hU (P.vertexBox_mem_core G _ x)
  let e := Fintype.equivFin V
  obtain ⟨Φ, hΦ⟩ := hf.exists_multilinearMap
    (hψ := isSpaceChart_id) (hσ := hσ) (hσN := fun _ => subset_univ _) (hS := hS)
    (hN := subset_univ _) hθ (by rw [image_id]; exact hS₀.trans hU) hσU
  let Ψ : MultilinearMap ℂ
      (fun j => 𝟙_ C ⟶ G.coupColour up col (e.symm j)) Z :=
    Φ.compLinearMap fun j =>
      Linear.rightComp ℂ (𝟙_ C) (eqToHom (G.obj_vertexRow up col (e.symm j)).symm)
  refine ⟨⟨fun φ => Ψ fun j => φ (e.symm j), fun {_} φ v x y => ?_, fun {_} φ v c x => ?_⟩,
    fun φ => ?_⟩
  · obtain ⟨j, rfl⟩ := e.symm.surjective v
    simp only [update_comp_eq_of_injective' _ e.symm.injective]
    exact Ψ.map_update_add _ j x y
  · obtain ⟨j, rfl⟩ := e.symm.surjective v
    simp only [update_comp_eq_of_injective' _ e.symm.injective]
    exact Ψ.map_update_smul _ j c x
  · set ψ := fun v => φ v ≫ eqToHom (G.obj_vertexRow up col v).symm with hψ
    have hiso := G.isLooseIsotopic_boxGraph_stateShape up col hP (hΓ := hΓ) φ isSpaceChart_id
      (subset_univ _) hfig (hσ := hσ) (hσN := fun _ => subset_univ _) (hS := hS)
      (hN := subset_univ _) ψ (fun v => by simp [hψ])
      (T := G.couponGraph hΓ isSpaceChart_id (subset_univ _) up col φ) (figure_looseGraph _ _ _)
    rw [← hf.map_isotopic (hiso.mono hU), hΦ]
    exact congrArg Φ (funext fun j => RibbonDiagramB.eval_coupon θ _ _ _)

end LatticeConjectures.Skein
