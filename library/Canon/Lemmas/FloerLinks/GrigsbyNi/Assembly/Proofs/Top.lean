/-
Lemmas only: a straight pair about the closed strands gives a stack around the arcs of the tangle.
-/
import Canon.Lemmas.FloerLinks.GrigsbyNi.Assembly.Proofs.Stack
import Canon.Lemmas.FloerLinks.GrigsbyNi.Assembly.Proofs.Strands
import Canon.Lemmas.FloerLinks.GrigsbyNi.Levels.Proofs.LayerStackExists
import Canon.Lemmas.Manifold.SphereIsometry

/-!
# The stack around the arcs

Let the cores of the tubes of a lifted exterior in the sphere be the closed strands of closing data
of an upward string link, and let it carry a straight pair with small Euler bounds.  Then there is
a stack of layers whose lines meet the slab between the heights `0` and `1` exactly in the arcs,
run upwards, and whose outer discs lie beyond the slab.

## Main results

* `FloerLinks.GrigsbyNi.exists_stack_around_arcs`
-/

noncomputable section

open Set Metric Function Knot Canon Canon.Sutured Manifold3.DoubleSum
open scoped Manifold ContDiff

namespace FloerLinks.GrigsbyNi

/-- **The stack around the arcs.** -/
theorem exists_stack_around_arcs {n : ℕ} (T : BalancedTangle n 0)
    (hT : T.IsUpwardOriented) (D : ClosingData n) (hD : D.family.carrier 0 = T.carrier)
    (U : TopologicalSpace.Opens (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
    (X : LiftedExterior U n) (hcore : ∀ i s, X.tube i (s, 0) = D.strandFamily.curve 0 i s)
    {φ ψ : U → ℂ} {k a b : ℕ} {ε : ℤ} (h : X.IsStraightPair φ ψ k ε)
    (ha : EulerBound (sheet X.side φ) a) (hb : EulerBound (sheet X.side ψ) b)
    (hab : (a : ℤ) + b ≤ 2 * k * ((n : ℤ) - 1)) :
    ∃ (γ : Fin n → ℝ → ℂ × ℝ) (τ : ℕ → ℝ) (Ds : ℕ → ℂ → ℂ × ℝ) (M : ℕ) (φ₀ : Fin n → ℝ → ℝ),
      0 < M ∧ IsLayerStack γ τ Ds M ∧
      (∀ z ∈ closedBall (0 : ℂ) 1, (Ds 0 z).2 < -1 ∧ 2 < (Ds M z).2) ∧
      (∀ i u, (γ i u).2 ∈ Icc (0 : ℝ) 1 → u ∈ Icc (0 : ℝ) 1) ∧
      ∀ i, ContDiffOn ℝ ∞ (φ₀ i) (Icc 0 1) ∧ MapsTo (φ₀ i) (Icc 0 1) (Icc 0 1) ∧ φ₀ i 0 = 0 ∧
        φ₀ i 1 = 1 ∧ (∀ t ∈ Icc (0 : ℝ) 1, 0 < derivWithin (φ₀ i) (Icc 0 1) t) ∧
        ∀ t ∈ Icc (0 : ℝ) 1, T.arc i t = γ i (φ₀ i t) := by
  have hne : Nonempty U := by
    obtain ⟨δ, hδ, α, -⟩ := h.left.exists_wall
    exact ⟨X.proj (X.radius, 0)⟩
  have : LocallyCompactSpace U := U.2.locallyCompactSpace
  obtain ⟨τ, Ds, M, hM, hst, hR⟩ :=
    h.exists_isLayerStack (isOrientableManifold_opens_sphere U) ha hb hab 2
  obtain ⟨σ, φ₀, hφ₀⟩ := exists_strand_param D T hT hD
  have hline : ∀ i u, X.tube (σ i) (u, 0) = D.strandFamily.curve 0 (σ i) u := fun i u => hcore _ u
  refine ⟨fun i u => X.tube (σ i) (u, 0), τ, Ds, M, φ₀, hM, hst.reindex σ,
    fun z hz => ⟨by linarith [(hR z hz).1], (hR z hz).2⟩, fun i u hu => ?_, fun i => ?_⟩
  · simp only [hline] at hu
    exact mem_Icc_of_height_mem D (σ i) hu
  · obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hφ₀ i
    exact ⟨h1, h2, h3, h4, h5, fun t ht => by simp only [h6 t ht, hline]⟩

end FloerLinks.GrigsbyNi

end
