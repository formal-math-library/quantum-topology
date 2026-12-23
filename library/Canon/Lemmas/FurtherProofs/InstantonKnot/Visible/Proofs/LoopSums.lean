/-
Closed curves in the sum of the classes of finitely many loops.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Visible.Proofs.CurvePieces
import Canon.Lemmas.FurtherProofs.InstantonKnot.Visible.Proofs.LoopCurve

/-!
# Closed curves next to several loops

Finitely many loops in a three-manifold are homotopic to disjoint embedded smooth circles.  So a map
to the circle is odd on the closed curve that consists of them if and only if the sum of its degrees
on the loops is odd.

## Main result

* `FurtherProofs.InstantonKnot.exists_forall_isOdd_iff`
-/

noncomputable section

open Set
open scoped Manifold ContDiff

namespace FurtherProofs.InstantonKnot

open PropertyP InstantonFloer.Admissible

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [T2Space N]

/-- The value of a double cover on a suitable closed curve is the product of those on given
loops. -/
theorem exists_forall_hasSign_prod {m : ℕ} (γ : Fin m → C(Circle, N)) :
    ∃ (w : Set N) (l : ℕ) (b : Fin l → C^∞⟮𝓡 1, Circle; 𝓡 3, N⟯), IsCircles w b ∧
      ∀ ρ : PathTransport N ℤˣ,
        HasSign ρ w (∏ k, ρ.toFun (FundamentalGroup.circleLoop (γ k))) := by
  induction m with
  | zero => exact ⟨∅, 0, Fin.elim0, ⟨fun k => k.elim0, fun k => k.elim0, by simp,
      fun k => k.elim0⟩, fun ρ => ⟨0, Fin.elim0, fun k => k.elim0, fun k => k.elim0, by simp, rfl⟩⟩
  | succ m ih =>
    obtain ⟨w, l, b, hb, h⟩ := ih fun k => γ k.castSucc
    obtain ⟨e, he, -, hd, ⟨F⟩⟩ :=
      exists_isCircles_homotopic (γ (Fin.last m)) isOpen_univ (subset_univ _) b
    have hwe : Disjoint w (range e) := by
      rw [hb.eq_iUnion, disjoint_iUnion_left]
      exact fun k => (hd k).symm
    refine ⟨w ∪ range e, l + 1, _, hb.union he hwe, fun ρ => ?_⟩
    rw [Fin.prod_univ_castSucc, ← ρ.toFun_circleLoop_eq_of_homotopic F]
    exact (h ρ).union ⟨1, fun _ => e, he.isEmbedding, he.pairwise_disjoint, he.eq_iUnion,
      by simp⟩ hwe

/-- **A closed curve in the sum of the classes of loops.** -/
theorem exists_forall_isOdd_iff {m : ℕ} {c : Fin m → ℝ → N}
    (hc : ∀ k, IsClosedCurve univ (c k)) :
    ∃ (w : Set N) (l : ℕ) (b : Fin l → C^∞⟮𝓡 1, Circle; 𝓡 3, N⟯), IsCircles w b ∧
      ∀ {η : N → ℂ} {d : Fin m → ℤ}, IsCircleMap η → (∀ k, HasDegree η (c k) (d k)) →
        (IsOdd w η ↔ Odd (∑ k, d k)) := by
  choose γ hγ using fun k => exists_circle_of_isClosedCurve (hc k)
  obtain ⟨w, l, b, hb, h⟩ := exists_forall_hasSign_prod γ
  refine ⟨w, l, b, hb, fun {η d} hη hd => ?_⟩
  obtain ⟨ρ, hρ, hw⟩ := exists_isOdd_iff hη
  have e : ∏ k, ρ.toFun (FundamentalGroup.circleLoop (γ k)) = (-1) ^ ∑ k, d k := by
    rw [Finset.prod_congr rfl fun k _ => hρ (γ := γ k) (m := d k) (by simpa only [hγ] using hd k)]
    exact (map_prod (zpowersHom ℤˣ (-1)) (fun k => Multiplicative.ofAdd (d k)) _).symm
  rw [hw hb]
  constructor
  · intro h'
    have h1 := (h ρ).unique h'
    rw [e] at h1
    by_contra h2
    rw [Int.not_odd_iff_even] at h2
    rw [h2.neg_one_zpow] at h1
    exact absurd h1 (by decide)
  · intro h'
    rw [← h'.neg_one_zpow, ← e]
    exact h ρ

end FurtherProofs.InstantonKnot

end
