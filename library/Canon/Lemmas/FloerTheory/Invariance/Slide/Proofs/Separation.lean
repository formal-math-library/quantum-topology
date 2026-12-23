/-
Lemmas only: far points of windows tell the generators of a nearby family apart.
-/
import Canon.Lemmas.FloerApplications.Signs.Slide.Windows
import Canon.Lemmas.FloerAnalysis.CLS.DomainJump
import Canon.Lemmas.FloerAnalysis.HS.PairData
import Canon.Lemmas.FloerAnalysis.HS.Windows

/-!
# Far points tell generators apart

Windows at the crossings of two families have four far points each.  A class of discs between
tuples of a third family off the compact set of the windows whose domain vanishes at the far
points has no jump at the ends of the windows, so its two ends count alike in every window.  This
separates the generators of a thin slide without admissibility (Ozsváth and Szabó, *Holomorphic
disks and topological invariants for closed three-manifolds*, Section 9.2).

## Main results

* `FloerTheory.Slide.windowCount_eq_of_domain_eq_zero`: the ends count alike.
-/

open Set Function HeegaardFloer HeegaardFloer.CurveFamily Manifold3 FloerAnalysis FloerAnalysis.HS
open FarFloer.Signs (IsWindowData)
open scoped Manifold

noncomputable section

namespace FloerTheory.Slide

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {d : ℕ}
  {a b c : Fin d → Circle → S} {Q K : Set S} {circ : S → Fin d} {lo hi : S → ℝ}
  {ch : S → OpenPartialHomeomorph (univ : Set S) ℂ} {q : S → ZMod 4 → S}

omit [RiemannSurface S] in
/-- The angles of a tuple of `a` are determined up to whole turns. -/
private theorem exp_eq_of_mk_eq (ha : IsCurveFamily a) {s t : Fin d → ℝ}
    (h : SymmetricProductSpace.mk (fun k => a k (Circle.exp (s k))) =
      SymmetricProductSpace.mk fun k => a k (Circle.exp (t k))) (k : Fin d) :
    Circle.exp (s k) = Circle.exp (t k) := by
  obtain ⟨σ, hσ⟩ := (mk_fibres _ _).1 h
  have hk : a k (Circle.exp (t k)) = a (σ k) (Circle.exp (s (σ k))) := congrFun hσ k
  have hσk : σ k = k := by_contra fun hne =>
    disjoint_left.1 (ha.disjoint hne) ⟨_, hk.symm⟩ ⟨_, rfl⟩
  rw [hσk] at hk
  exact (ha.injective k hk).symm

/-- **The ends count alike.**  When a class between tuples of `(a, c)` has domain zero at the four
points of each window, its ends have the same count in each window. -/
theorem windowCount_eq_of_domain_eq_zero (hfar : IsWindowData a b Q K circ lo hi ch q)
    (ha : IsCurveFamily a) (hc : IsCurveFamily c) (hdisj : Disjoint (circleSet c) K)
    {x y : SymmetricProductSpace S d}
    {φ : WhitneyClass (torus (range ∘ a)) (torus (range ∘ c)) x y} {g : S → ℤ}
    (hg : IsDomain (range ∘ a) (range ∘ c) φ g)
    (hzero : ∀ p ∈ circleSet a ∩ circleSet b, ∀ j, g (q p j) = 0) {s t : Fin d → ℝ}
    (hs : SymmetricProductSpace.mk (fun k => a k (Circle.exp (s k))) = x)
    (ht : SymmetricProductSpace.mk (fun k => a k (Circle.exp (t k))) = y) {p : S}
    (hp : p ∈ circleSet a ∩ circleSet b) :
    windowCount (lo p) (hi p) (s (circ p)) = windowCount (lo p) (hi p) (t (circ p)) := by
  have : Nonempty S := ⟨p⟩
  obtain ⟨s', t', -, -, hs', ht', -, -, hjump, -⟩ := exists_boundary_jumps ha hc hg
  have hj : ∀ {j θ}, a j (Circle.exp θ) ∈ K → HasJump g (a j) θ (crossCount θ (s' j) (t' j)) :=
    fun {j θ} hK => hjump j θ fun i h =>
      disjoint_left.1 hdisj (mem_iUnion.2 ⟨i, h⟩) hK
  have hconst : ∀ u ∈ (univ \ (circleSet a ∪ circleSet b)) \ circleSet c,
      ∀ v ∈ connectedComponentIn ((univ \ (circleSet a ∪ circleSet b)) \ circleSet c) u,
        g v = g u := by
    have hsub : (univ \ (circleSet a ∪ circleSet b)) \ circleSet c ⊆
        offCurves (range ∘ a) (range ∘ c) := fun u hu h =>
      h.elim (fun h => hu.1.2 (Or.inl h)) hu.2
    exact fun u hu v hv => hg.eq_of_mem_connectedComponentIn
      (fun i => (isCompact_range (ha.continuous i)).isClosed)
      (fun i => (isCompact_range (hc.continuous i)).isClosed) (hsub hu)
      (connectedComponentIn_mono _ hsub hv)
  obtain ⟨h₁, h₂⟩ := hfar.passage _
    (isClosed_iUnion_of_finite fun k => (isCompact_range (hc.continuous k)).isClosed) hdisj g
    hconst p hp _ _ (hj (hfar.ends p hp).2) (hj (hfar.ends p hp).1)
  rw [hzero p hp, hzero p hp, sub_self] at h₁ h₂
  rw [windowCount_eq_of_exp_eq (exp_eq_of_mk_eq ha (hs.trans hs'.symm) (circ p)),
    windowCount_eq_of_exp_eq (exp_eq_of_mk_eq ha (ht.trans ht'.symm) (circ p)), ← sub_eq_zero,
    ← crossCount_sub_crossCount, ← h₁, ← h₂, sub_self]

end FloerTheory.Slide

end
