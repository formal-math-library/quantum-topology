/-
The values of periodic domains at points joined to the basepoint of a frame.
-/
import Canon.Lemmas.FloerTheory.TorsionNonvanishing.Joined
import Canon.Lemmas.FloerTheory.TorsionNonvanishing.Proofs.FamilyPeriodic

/-!
# The values of periodic domains at joined points

A periodic domain of a winding and the combination of the periodic domains of the frame by its
exponents have the same jumps across the lower circles.  So they agree at each point that a
connected set joins to the basepoint across lower circles only: the value there does not depend on
the winding.

## Main results

* `FloerAnalysis.HS.eq_of_hasJump_zero_of_disjoint`: one value without jumps.
* `FloerTheory.TorsionNonvanishing.WindFrame.IsJoined.apply_eq_sum`: the value at a joined point.
-/

open scoped Manifold Topology
open Set HeegaardFloer HeegaardFloer.CurveFamily Manifold3 FloerAnalysis

noncomputable section

namespace FloerAnalysis.HS

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {d : ℕ}

/-- **One value without jumps.**  On a preconnected set that misses the closed set `C` a function
constant on the regions of a family and of `C` that does not jump across the family has one
value. -/
theorem eq_of_hasJump_zero_of_disjoint {c : Fin d → Circle → S} (hc : IsCurveFamily c) {C : Set S}
    (hC : IsClosed C) {g : S → ℤ} (hg : ∀ u ∈ (circleSet c ∪ C)ᶜ,
      ∀ v ∈ connectedComponentIn (circleSet c ∪ C)ᶜ u, g v = g u)
    (hjump : ∀ k θ, c k (Circle.exp θ) ∉ C → HasJump g (c k) θ 0) {K : Set S}
    (hK : IsPreconnected K) (hKC : Disjoint K C) {x y : S} (hx : x ∈ K) (hxc : x ∉ circleSet c)
    (hy : y ∈ K) (hyc : y ∉ circleSet c) : g x = g y := by
  have hcl : IsClosed (circleSet c ∪ C) := (DomainBoundary.isClosed_curves hc).union hC
  have key : ∀ p ∈ K, p ∈ closure (circleSet c ∪ C)ᶜ ∧
      ∃ V ∈ 𝓝 p, ∃ l, ∀ q ∈ V ∩ (circleSet c ∪ C)ᶜ, g q = l := by
    intro p hp
    have hpC : p ∉ C := disjoint_left.1 hKC hp
    by_cases hpc : p ∈ circleSet c
    · obtain ⟨k, s, rfl⟩ := mem_iUnion.1 hpc
      obtain ⟨θ, rfl⟩ := Circle.exp_surjective s
      obtain ⟨h, l, hl⟩ := exists_eventually_eq_of_hasJump_zero hcl hg hc hC subset_union_left
        subset_rfl hpC (hjump k θ hpC)
      exact ⟨h, _, hl, l, fun q hq => hq.1 hq.2⟩
    · have hpU : p ∉ circleSet c ∪ C := fun h => h.elim hpc hpC
      exact ⟨subset_closure hpU, _, eventually_eq_of_components hcl hg hpU, g p, fun q hq => hq.1⟩
  exact eq_of_forall_exists_nhds_eq hK (fun p hp => (key p hp).1) (fun p hp => (key p hp).2)
    ⟨hx, fun h => h.elim hxc (disjoint_left.1 hKC hx)⟩
    ⟨hy, fun h => h.elim hyc (disjoint_left.1 hKC hy)⟩

end FloerAnalysis.HS

namespace FloerTheory.TorsionNonvanishing

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {d k : ℕ}

/-- **The value at a joined point** of a periodic domain of a winding is that of the periodic
domains of the frame. -/
theorem WindFrame.IsJoined.apply_eq_sum {F : WindFrame S d k} {w : S} (hj : F.IsJoined w) {n : ℤ}
    {h : Fin d → ℝ → ℝ} (hw : F.IsWinding n h) (hh : ∀ q s, |h q s| ≤ 1 / 2) {A : Finset (Fin k)}
    {f : S → ℤ}
    (hf : IsPeriodicDomain univ (circleSet F.lower) (circleSet (F.family A n h)) {F.z} f) :
    w ∉ circleSet (F.family A n h) ∧ f w = ∑ b ∈ A, F.exponent f b * F.periodic b w := by
  obtain ⟨K, hK, hzK, hwK, hb, hd⟩ := hj.exists_joined
  have hKA : Disjoint K (circleSet (F.family A n h)) := hw.isSmallTranslate.disjoint_family
    (fun i _ s => by linarith [(abs_le.1 (hh (F.idx i) s)).1]) hb hd
  have hKc : Disjoint K (circleSet F.core) := disjoint_left.2 fun p hp hp' => by
    obtain ⟨j, u, rfl⟩ := mem_iUnion.1 hp'
    exact hb j (Complex.arg u, 0) (by simp) hp
  have hwA := disjoint_left.1 hKA hwK
  obtain ⟨P, x, y, hP, -, hsum, hjump, hframe⟩ := hw.exists_periodicBasis A
  refine ⟨hwA, (hsum f hf w fun e => e.elim hj.notMem_lower hwA).trans
    (Finset.sum_congr rfl fun b hbA => ?_)⟩
  congr 1
  have hcA := (hw.isAttachingFamily A).isCurveFamily
  have hcc := F.isAttachingFamily_core.1.isCurveFamily
  have hconst : ∀ {T : Set S} {g : S → ℤ},
      IsPeriodicDomain univ (circleSet F.lower) T {F.z} g →
      ∀ {U : Set S}, circleSet F.lower ∪ T ⊆ U → ∀ u ∈ Uᶜ, ∀ v ∈ connectedComponentIn Uᶜ u,
        g v = g u := fun hg U hU u hu v hv =>
    hg.1 u ⟨mem_univ u, fun e => hu (hU e)⟩ v (connectedComponentIn_mono u
      (by rw [← compl_eq_univ_sdiff]; exact compl_subset_compl.2 hU) hv)
  have key := HS.eq_of_hasJump_zero_of_disjoint (g := P b - F.periodic b)
    (F.isAttachingFamily_lower F.z_notMem_lower).isCurveFamily
    ((DomainBoundary.isClosed_curves hcA).union (DomainBoundary.isClosed_curves hcc))
    (fun u hu v hv => by
      rw [Pi.sub_apply, Pi.sub_apply,
        hconst (hP b hbA) (union_subset_union_right _ subset_union_left) u hu v hv,
        hconst (F.isPeriodicDomain b) (union_subset_union_right _ subset_union_right) u hu v hv])
    (fun i θ hθ => by
      simpa using ((hjump b hbA i θ).1 fun e => hθ (.inl e)).sub
        (((hframe b).2 i θ).1 fun e => hθ (.inr e)))
    hK (hKA.union_right hKc) hwK hj.notMem_lower hzK F.z_notMem_lower
  rw [Pi.sub_apply, Pi.sub_apply, (hP b hbA).2.1 _ rfl, (F.isPeriodicDomain b).2.1 _ rfl] at key
  omega

end FloerTheory.TorsionNonvanishing
