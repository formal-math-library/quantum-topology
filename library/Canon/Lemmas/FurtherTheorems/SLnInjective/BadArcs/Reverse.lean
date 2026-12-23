/-
Arcs through a chain of faces, run backwards.
-/
import Canon.Lemmas.FurtherTheorems.SLnInjective.BadArcs.FaceChain
import Canon.Lemmas.FurtherTheorems.SLnQuantumTrace.CornerArc

/-!
# Arcs through a chain of faces, run backwards

## Main results

* `FurtherTheorems.SLnInjective.IsFaceChain.reverse`: the pieces of the reversed arc are the reversed
  pieces, in the opposite order.
-/

open scoped Manifold ContDiff
open Set Function Surface

namespace FurtherTheorems.SLnInjective.IsFaceChain

open Skein SLnQuantumTrace

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S] {F E : Type*}
  {lam : IdealTriangulation S F E} {c : ℝ → S} {m : ℕ} {a : Fin m → F} {p q : Fin m → Fin 3}
  {x : Fin m → ℝ → idealTriangle}

/-- **An arc through a chain of faces, run backwards.** -/
theorem reverse (h : IsFaceChain lam c a p q x) :
    IsFaceChain lam (fun t => c (1 - t)) (a ∘ Fin.rev) (q ∘ Fin.rev) (p ∘ Fin.rev)
      fun l r => x l.rev (1 - r) where
  isArcs := isArcs_reverse h.isArcs
  continuousOn l := (h.continuousOn l.rev).comp (by fun_prop) fun r hr =>
    ⟨by linarith [hr.2], by linarith [hr.1]⟩
  faceMap_eq l r hr := by
    have hm : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 l.pos.ne'
    rw [comp_apply, h.faceMap_eq l.rev _ ⟨by linarith [hr.2], by linarith [hr.1]⟩]
    congr 1
    rw [Fin.val_rev, Nat.cast_sub l.2, eq_sub_iff_add_eq, ← add_div, div_eq_one_iff_eq hm]
    push_cast
    ring
  exists_eq f y := by
    rintro ⟨t, ht, hy⟩
    obtain ⟨l, hl, r, hr, rfl⟩ := h.exists_eq f y
      ⟨1 - t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, hy⟩
    exact ⟨l.rev, by rw [comp_apply, Fin.rev_rev, hl], 1 - r,
      ⟨by linarith [hr.2], by linarith [hr.1]⟩, by rw [Fin.rev_rev, sub_sub_cancel]⟩
  start l := by
    rw [sub_zero]
    exact h.stop l.rev
  stop l := by
    rw [sub_self]
    exact h.start l.rev
  pos l r hr := h.pos l.rev _ ⟨by linarith [hr.2], by linarith [hr.1]⟩
  side_ne l := (h.side_ne l.rev).symm
  next_ne l l' hl := (h.next_ne l'.rev l.rev (by simp only [Fin.val_rev]; omega)).symm
  isTransverseAtB r hr hc := by
    obtain ⟨U, hU, φ, hφ, he, d, hd, hder⟩ :=
      h.isTransverseAtB (1 - r) ⟨by linarith [hr.2], by linarith [hr.1]⟩ hc
    refine ⟨U, hU, φ, hφ, he, -d, neg_ne_zero.2 hd, ?_⟩
    have h1 := hder.comp r ((hasDerivAt_id r).const_sub 1)
    rwa [mul_neg_one] at h1

end FurtherTheorems.SLnInjective.IsFaceChain
