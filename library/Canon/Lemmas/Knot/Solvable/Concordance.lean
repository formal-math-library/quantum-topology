/-
Solvability is preserved by concordance.
-/
import Canon.Lemmas.Knot.Solvable.Basic
import Canon.Lemmas.Knot.Solvable.Cobordism
import Canon.Lemmas.Knot.Solvable.HomologyCobordism
import Canon.Lemmas.Knot.Solvable.ZeroSurgeryUnique

/-!
# Solvability and concordance

* `Knot.IsSolvable.exists_isSolution`: a solvable knot has a solution for each model of its zero
  surgery.
* `Knot.isSolvable_iff_forall`: so it does not matter which model of the zero surgery is taken.
* `Knot.IsSolvable.of_concordant`: solvability of each level is preserved by concordance.
-/

open scoped Manifold ContDiff
open Metric

noncomputable section

namespace Knot

variable {m : ℕ} {K J : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}

/-- A solvable knot has a solution for the zero surgery along any zero-framed tube. -/
theorem IsSolvable.exists_isSolution (h : IsSolvable m K) {T : Tube K} (hT : T.IsZeroFramed)
    {M : Type} [TopologicalSpace M]
    (hM : Manifold3.IsDehnSurgery T (fun _ => 0) (fun _ => 1) M) :
    ∃ (W : Type) (_ : TopologicalSpace W) (i : C(M, W)), TopManifold.IsSolution m i := by
  obtain ⟨T', M', _, W, tW, i, hT', hM', hi⟩ := h
  obtain ⟨e⟩ := Tube.nonempty_homeomorph_of_isZeroFramed hT hT' hM hM'
  exact ⟨W, tW, _, hi.comp_homeomorph e⟩

/-- **The zero surgery may be any.**  A knot is `(m/2)`-solvable exactly when every space that is
its zero surgery, along whichever zero-framed tube, has an `(m/2)`-solution. -/
theorem isSolvable_iff_forall : IsSolvable m K ↔
    ∀ T : Tube K, T.IsZeroFramed → ∀ (M : Type) [TopologicalSpace M],
      Manifold3.IsDehnSurgery T (fun _ => 0) (fun _ => 1) M →
        ∃ (W : Type) (_ : TopologicalSpace W) (i : C(M, W)), TopManifold.IsSolution m i := by
  refine ⟨fun h T hT M _ hM => h.exists_isSolution hT hM, fun h => ?_⟩
  obtain ⟨T, hT⟩ := Tube.exists_isZeroFramed_sphere K
  obtain ⟨M, tM, hM⟩ := Manifold3.exists_isDehnSurgery T (p := fun _ => 0) (q := fun _ => 1)
    fun _ => isCoprime_one_right
  obtain ⟨W, tW, i, hi⟩ := h T hT M hM
  exact ⟨T, M, tM, W, tW, i, hT, hM, hi⟩

/-- Solvability of each level is preserved by concordance. -/
theorem IsSolvable.of_concordant (h : IsSolvable m K) (hc : Concordant K J) : IsSolvable m J := by
  obtain ⟨T, M, tM, W, tW, i, hT, hM, hi⟩ := h
  obtain ⟨T', M₁, tM₁, hT', hM₁, V, _, j₀, j₁, hV, _, _, h₀, h₁, hd, hb, hH₀, hH₁⟩ :=
    hc.exists_homologyCobordism hT hM
  obtain ⟨W', tW', i', hi'⟩ := hi.exists_of_cobordism hV h₀ h₁ hd hb hH₀ hH₁
  exact ⟨T', M₁, tM₁, W', tW', i', hT', hM₁, hi'⟩

end Knot

end
