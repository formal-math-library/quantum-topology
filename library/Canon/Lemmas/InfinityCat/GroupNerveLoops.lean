import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal
import Mathlib.AlgebraicTopology.SimplicialSet.Nerve
import Mathlib.CategoryTheory.SingleObj

/-!
# Loops in the nerve of a group

A homotopy between constant maps from a simplicial set to the nerve of a group moves every vertex
along a loop, which is an element of the group.  The two ends of an edge move along the same loop.

## Main definitions

* `FurtherTheorems.PerfectStacks.loopAt H a`: the element of the group along which `H` moves the vertex
  `a`.

## Main results

* `FurtherTheorems.PerfectStacks.loopAt_eq_of_edge`: it is the same at both ends of an edge.
-/

universe u

open CategoryTheory MonoidalCategory Simplicial Opposite SSet

namespace FurtherTheorems.PerfectStacks

variable {G : Type u} [Group G] {W Z : SSet.{u}}

/-- The element of a group that an edge of its nerve is. -/
def edgeElement (s : (nerve (SingleObj G)) _⦋1⦌) : G :=
  ComposableArrows.map' s 0 1

theorem edgeElement_δ (t : (nerve (SingleObj G)) _⦋2⦌) :
    edgeElement ((nerve (SingleObj G)).δ 1 t) =
      edgeElement ((nerve (SingleObj G)).δ 0 t) * edgeElement ((nerve (SingleObj G)).δ 2 t) :=
  ComposableArrows.map'_comp t 0 1 2

theorem edgeElement_const (p : (nerve (SingleObj G)) _⦋0⦌) (s : W _⦋1⦌) :
    edgeElement ((const p : W ⟶ _).app _ s) = 1 :=
  ComposableArrows.map'_self p 0

/-- The element of the group along which a homotopy moves a vertex. -/
noncomputable def loopAt (H : Z ⊗ Δ[1] ⟶ nerve (SingleObj G)) (a : Z _⦋0⦌) : G :=
  edgeElement (H.app (op ⦋1⦌) (Z.σ 0 a, stdSimplex.objEquiv.symm (𝟙 _)))

theorem loopAt_whiskerRight (φ : W ⟶ Z) (H : Z ⊗ Δ[1] ⟶ nerve (SingleObj G)) (a : W _⦋0⦌) :
    loopAt (φ ▷ Δ[1] ≫ H) a = loopAt H (φ.app _ a) :=
  congrArg (fun s => edgeElement (H.app (op ⦋1⦌) s)) (Prod.ext (σ_naturality_apply φ 0 a) rfl)

theorem loopAt_snd (s : (nerve (SingleObj G)) _⦋1⦌) (a : Z _⦋0⦌) :
    loopAt (CartesianMonoidalCategory.snd Z Δ[1] ≫ yonedaEquiv.symm s) a = edgeElement s :=
  congrArg edgeElement (yonedaEquiv.apply_symm_apply s)

/-- A homotopy between constant maps moves the two ends of an edge along the same loop. -/
theorem loopAt_eq_of_edge {H : Z ⊗ Δ[1] ⟶ nerve (SingleObj G)} {p q : (nerve (SingleObj G)) _⦋0⦌}
    (h₀ : ι₀ ≫ H = const p) (h₁ : ι₁ ≫ H = const q) {a b : Z _⦋0⦌} (e : Edge a b) :
    loopAt H a = loopAt H b := by
  -- the square over the edge is cut into two triangles
  let s : (Z ⊗ Δ[1] : SSet.{u}) _⦋2⦌ :=
    (Z.σ 0 e.edge, stdSimplex.objEquiv.symm (SimplexCategory.σ 1))
  let t : (Z ⊗ Δ[1] : SSet.{u}) _⦋2⦌ :=
    (Z.σ 1 e.edge, stdSimplex.objEquiv.symm (SimplexCategory.σ 0))
  have hs := edgeElement_δ (H.app _ s)
  have ht := edgeElement_δ (H.app _ t)
  rw [← δ_naturality_apply, ← δ_naturality_apply, ← δ_naturality_apply] at hs ht
  have s₀ : (Z ⊗ Δ[1] : SSet.{u}).δ 0 s = (ι₁ : Z ⟶ Z ⊗ Δ[1]).app _ e.edge :=
    Prod.ext (δ_comp_σ_self_apply (i := 0) e.edge)
      (stdSimplex.objEquiv.injective (by ext i; fin_cases i <;> rfl))
  have s₂ : (Z ⊗ Δ[1] : SSet.{u}).δ 2 s = (Z.σ 0 a, stdSimplex.objEquiv.symm (𝟙 _)) :=
    Prod.ext ((δ_comp_σ_of_gt_apply (i := 1) (j := 0) Nat.one_pos e.edge).trans
      (congrArg (Z.σ 0) e.src_eq)) (stdSimplex.objEquiv.injective (by ext i; fin_cases i <;> rfl))
  have t₀ : (Z ⊗ Δ[1] : SSet.{u}).δ 0 t = (Z.σ 0 b, stdSimplex.objEquiv.symm (𝟙 _)) :=
    Prod.ext ((δ_comp_σ_of_le_apply (i := 0) (j := 0) le_rfl e.edge).trans
      (congrArg (Z.σ 0) e.tgt_eq)) (stdSimplex.objEquiv.injective (by ext i; fin_cases i <;> rfl))
  have t₁ : (Z ⊗ Δ[1] : SSet.{u}).δ 1 t = (Z ⊗ Δ[1] : SSet.{u}).δ 1 s :=
    Prod.ext ((δ_comp_σ_self_apply (i := 1) e.edge).trans
      (δ_comp_σ_succ_apply (i := 0) e.edge).symm)
      (stdSimplex.objEquiv.injective (by ext i; fin_cases i <;> rfl))
  have t₂ : (Z ⊗ Δ[1] : SSet.{u}).δ 2 t = (ι₀ : Z ⟶ Z ⊗ Δ[1]).app _ e.edge :=
    Prod.ext (δ_comp_σ_succ_apply (i := 1) e.edge)
      (stdSimplex.objEquiv.injective (by ext i; fin_cases i <;> rfl))
  have e₀ : edgeElement (H.app _ ((ι₀ : Z ⟶ Z ⊗ Δ[1]).app _ e.edge)) = 1 :=
    (congrArg (fun f : Z ⟶ _ => edgeElement (f.app _ e.edge)) h₀).trans (edgeElement_const p _)
  have e₁ : edgeElement (H.app _ ((ι₁ : Z ⟶ Z ⊗ Δ[1]).app _ e.edge)) = 1 :=
    (congrArg (fun f : Z ⟶ _ => edgeElement (f.app _ e.edge)) h₁).trans (edgeElement_const q _)
  rw [s₀, s₂, e₁, one_mul] at hs
  rw [t₀, t₁, t₂, e₀, mul_one] at ht
  exact hs.symm.trans ht

end FurtherTheorems.PerfectStacks
