/-
Smooth loops carrying a basis of the first homology of a spanning surface.
-/
import Canon.Bridge.Proofs.GordonLitherland.Homology
import Canon.Lemmas.GordonLitherland.Branched.InteriorLoops
import Canon.Lemmas.FurtherTheorems.GordonLitherland.PieceHomology
import Canon.Lemmas.FurtherTheorems.GordonLitherland.SurfacePieces

/-!
# Loops carrying the first homology of a spanning surface

The first homology of a spanning surface, connected or not, is free of finite rank, and a basis of
it is carried by smooth closed curves that miss the edge.

## Main results

* `FurtherTheorems.GordonLitherland.exists_loop_basis`.
-/

open scoped Manifold ContDiff
open Set Topology Knot AlgebraicTopology SingularHomology
open Knot.GordonLitherland (E3)
open Knot.IsGordonLitherlandForm (curveClass)

noncomputable section

namespace FurtherTheorems.GordonLitherland

/-- The inclusion of a piece into a union with a disjoint closed set is open. -/
theorem isOpenEmbedding_inclusion {A B F : Set E3} (hAF : A ⊆ F) (hB : IsClosed B)
    (hF : ∀ x ∈ F, x ∈ A ↔ x ∉ B) : IsOpenEmbedding (inclusion hAF) := by
  refine ⟨IsEmbedding.inclusion _, ?_⟩
  have h : range (inclusion hAF) = Subtype.val ⁻¹' Bᶜ := by
    rw [range_inclusion]
    ext x
    exact hF x x.2
  rw [h]
  exact hB.isOpen_compl.preimage continuous_subtype_val

/-- Bases of two modules are a basis of their direct sum. -/
theorem exists_basis_of_bijective_coprod {R M N P ι κ : Type*} [CommRing R] [AddCommGroup M]
    [AddCommGroup N] [AddCommGroup P] [Module R M] [Module R N] [Module R P]
    {f : M →ₗ[R] P} {g : N →ₗ[R] P} (h : Function.Bijective (f.coprod g)) (v : Module.Basis ι R M)
    (w : Module.Basis κ R N) : ∃ b : Module.Basis (ι ⊕ κ) R P,
      (∀ i, b (.inl i) = f (v i)) ∧ ∀ i, b (.inr i) = g (w i) :=
  ⟨(v.prod w).map (LinearEquiv.ofBijective _ h), by simp, by simp⟩

/-- **Loops carrying a basis.**  The first homology of a spanning surface has a finite basis carried
by smooth closed curves off the edge. -/
theorem exists_loop_basis {n : ℕ} {L : Link (𝓡 3) E3 n} {F : Set E3} (hF : L.IsSpanningSurface F) :
    ∃ (r : ℕ) (v : Module.Basis (Fin r) ℤ (integralH1 F)) (a : Fin r → C(Circle, F)),
      (∀ i, ContDiff ℝ ∞ fun t : ℝ => (a i (Circle.exp t) : E3)) ∧
      (∀ i z, (a i z : E3) ∉ L.carrier) ∧ ∀ i, v i = curveClass (a i) := by
  refine induction_pieces (P := fun F C => ∃ (r : ℕ) (v : Module.Basis (Fin r) ℤ (integralH1 F))
    (a : Fin r → C(Circle, F)), (∀ i, ContDiff ℝ ∞ fun t : ℝ => (a i (Circle.exp t) : E3)) ∧
      (∀ i z, (a i z : E3) ∉ C) ∧ ∀ i, v i = curveClass (a i)) ?_ ?_ ?_ hF
  · have : Subsingleton (integralH1 (∅ : Set E3)) :=
      subsingleton_singularHomology_of_totallyDisconnectedSpace _ one_ne_zero _
    exact ⟨0, Module.Basis.empty _, Fin.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
  · intro n L F hn hF hC
    have := hF.pathConnectedSpace hC
    let x₀ : F := ⟨_, hC.nonempty.some_mem⟩
    have := hF.free_abelianization hC hn x₀
    have := hF.finite_abelianization hC x₀
    let v := Module.finBasis ℤ (Additive (Abelianization (FundamentalGroup F x₀)))
    choose g hg using fun i => QuotientGroup.mk_surjective (Additive.toMul (v i))
    choose a ha hga haC using fun i =>
      Knot.GordonLitherland.exists_contDiff_representsLoop_notMem hC L.isClosed_carrier hF.2.2.1
        hF.2.2.2 (g i)
    refine ⟨_, v.map (Knot.GordonLitherland.baseEquiv x₀), a, ha, haC, fun i => ?_⟩
    rw [Module.Basis.map_apply, ← Knot.GordonLitherland.baseEquiv_apply (hga i)]
    exact congrArg _ (congrArg Additive.ofMul (hg i)).symm
  · rintro n L A B hA hB hAB hF ⟨r, v, a, ha, haC, hv⟩ ⟨s, w, b, hb, hbC, hw⟩
    let f : C(A, ↥(A ∪ B)) := ⟨_, continuous_inclusion subset_union_left⟩
    let g : C(B, ↥(A ∪ B)) := ⟨_, continuous_inclusion subset_union_right⟩
    have hf : IsOpenEmbedding f := isOpenEmbedding_inclusion subset_union_left hB fun x hx =>
      ⟨fun h => disjoint_left.1 hAB h, hx.resolve_right⟩
    have hg : IsOpenEmbedding g := isOpenEmbedding_inclusion subset_union_right hA fun x hx =>
      ⟨fun h => disjoint_right.1 hAB h, hx.resolve_left⟩
    obtain ⟨c, hcv, hcw⟩ := exists_basis_of_bijective_coprod (bijective_coprod_map hf hg
      (fun x y e => disjoint_left.1 hAB x.2 ((congrArg Subtype.val e : (x : E3) = y) ▸ y.2))
      (eq_univ_of_forall fun x => x.2.imp (fun h => ⟨⟨x, h⟩, rfl⟩) fun h => ⟨⟨x, h⟩, rfl⟩)) v w
    let d : Fin r ⊕ Fin s → C(Circle, ↥(A ∪ B)) :=
      Sum.elim (fun i => f.comp (a i)) fun i => g.comp (b i)
    have hd : ∀ k, (ContDiff ℝ ∞ fun t : ℝ => (d k (Circle.exp t) : E3)) ∧
        (∀ z, (d k z : E3) ∉ L.carrier) ∧ c k = curveClass (d k) := by
      rintro (i | i)
      · exact ⟨ha i, fun z hz => haC i z ⟨hz, (a i z).2⟩,
          (hcv i).trans ((congrArg _ (hv i)).trans (map_curveClass f (a i)))⟩
      · exact ⟨hb i, fun z hz => hbC i z ⟨hz, (b i z).2⟩,
          (hcw i).trans ((congrArg _ (hw i)).trans (map_curveClass g (b i)))⟩
    exact ⟨r + s, c.reindex finSumFinEquiv, fun i => d (finSumFinEquiv.symm i),
      fun i => (hd _).1, fun i => (hd _).2.1, fun i => (c.reindex_apply _ i).trans (hd _).2.2⟩

end FurtherTheorems.GordonLitherland
