import Canon.Lemmas.InfinityCat.AlgebraConservative
import Canon.Lemmas.InfinityCat.DeltaCut
import Canon.Lemmas.Links2.InfinityCat.FullSuboperad

/-!
# Algebras over the simplex category in a full suboperad

An algebra over the `n`-fold product of the simplex category takes its values in a full suboperad as
soon as its value at the corolla is one of the colours that span the suboperad.

## Main result

* `InfinityCat.app_mem_fullSuboperad_of_corolla`
-/

universe u

open CategoryTheory SSet Simplicial Opposite
open Published2 (fullSuboperad vertex_mem_fullSuboperad_iff)

namespace InfinityCat

/-- If a map over the cut functor sends inert edges to coCartesian ones and the corolla to a colour
in `D`, its values belong to the full suboperad that `D` spans. -/
theorem app_mem_fullSuboperad_of_corolla {O : SSet.{u}} {p : O ⟶ NFin.{u}} {D : Set (Color p)}
    {n : ℕ} {s : NDelta.{u} n ⟶ O} (hs : s ≫ p = NDelta.cut n)
    (hi : ∀ e, NDelta.IsInertEdge e → IsCoCartesianEdge p (s.app (op ⦋1⦌) e)) {c : Color p}
    (hc : c.1 = s.app _ (NDelta.corolla n)) (hD : c ∈ D) (x : (NDelta.{u} n) _⦋0⦌) :
    s.app _ x ∈ (fullSuboperad p D).obj (op ⦋0⦌) := by
  obtain ⟨I, rfl⟩ : ∃ I, x = NDelta.pt I :=
    ⟨(nerveEquiv x).unop.shape, (nerveEquiv.symm_apply_apply x).symm⟩
  have h (m) (y : (NDelta.{u} n).obj m) : p.app m (s.app m y) = (NDelta.cut n).app m y :=
    congrArg (fun φ => φ.app m y) hs
  refine vertex_mem_fullSuboperad_iff.2
    ⟨DeltaN.numCells I, (h _ _).trans (NDelta.cut_pt I), fun i => ?_⟩
  obtain ⟨a, rfl⟩ := (DeltaN.cellEquiv I).surjective i
  exact ⟨c, hD, s.app _ (NDelta.cellEdge I a).edge, ((NDelta.cellEdge I a).map s).src_eq,
    ((NDelta.cellEdge I a).map s).tgt_eq.trans hc.symm,
    (h _ _).trans (NDelta.cut_cellEdge_edge I a), hi _ (NDelta.isInertEdge_cellEdge I a)⟩

end InfinityCat
