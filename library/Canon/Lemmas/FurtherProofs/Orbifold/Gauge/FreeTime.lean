/-
The time on some of the ends of an orbifold.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.FreeTime
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.End
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Torsion

/-!
# The time on some of the ends

The closures of two cylindrical ends do not meet, since the exhaustion grows from their common
boundary in one direction only.  So it can be changed to a function which is the time on some of
the ends alone.

## Main results

* `FurtherProofs.Orbifold.IsEndSystem.disjoint_closure`,
  `FurtherProofs.Orbifold.IsEndSystem.exists_time`
-/

open scoped Topology
open Set Manifold

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [OrbifoldSpace I M]

/-- The places near a regular zero of a function where it is positive are joined to one place. -/
theorem exists_isPreconnected_of_mfderiv_ne_zero [I.Boundaryless] {τ : M → ℝ} {y : Cover I M}
    (hτ : ContMDiffAt I 𝓘(ℝ) 1 (τ ∘ proj) y) (h0 : τ (proj y) = 0)
    (h : mfderiv I 𝓘(ℝ) (τ ∘ proj) y ≠ 0) :
    ∃ z, ∀ᶠ x in 𝓝 (proj y), 0 < τ x → ∃ C ⊆ {x | 0 < τ x}, IsPreconnected C ∧ x ∈ C ∧ z ∈ C := by
  obtain ⟨z, hz⟩ := InstantonKnot.exists_isPreconnected_of_mfderiv_ne_zero hτ h0 h
  refine ⟨proj z, ?_⟩
  rw [← (isOpenQuotientMap_proj I M).map_nhds_eq, Filter.eventually_map]
  filter_upwards [hz] with x hx hx0
  obtain ⟨C, hC, hC1, hC2, hC3⟩ := hx hx0
  exact ⟨proj '' C, image_subset_iff.2 hC, hC1.image _ continuous_proj.continuousOn,
    mem_image_of_mem _ hC2, mem_image_of_mem _ hC3⟩

variable {n : ℕ} {T : MetricFrame I M (n + 1)} {E' : Type*} [NormedAddCommGroup E']
  [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {κ : Type*} {τ : M → ℝ} {Φ : κ → T.End J} (h : IsEndSystem τ Φ)
include h

/-- The exhaustion has no critical points on the closures of the ends. -/
theorem IsEndSystem.mfderiv_ne_zero [I.Boundaryless] {k : κ} {x : M}
    (hx : x ∈ closure (Φ k).map.target) :
    mfderiv I 𝓘(ℝ) (τ ∘ proj : Cover I M → ℝ) (lift x) ≠ 0 := by
  have h1 (y : M) (hy : y ∈ (Φ k).map.target) :
      1 ≤ ‖(MetricBundle.trivial T ℝ).gradient τ y‖ := by
    obtain ⟨p, hp, rfl⟩ : ∃ p ∈ (Φ k).map.source, (Φ k).map p = y :=
      ⟨_, (Φ k).map.map_target hy, (Φ k).map.right_inv hy⟩
    have h1 : τ ∘ (Φ k).map =ᶠ[𝓝 p] fun q => (Φ k).sign * q.1 := by
      filter_upwards [(Φ k).map.open_source.mem_nhds hp] with q hq using h.apply_map k q hq
    have h2 : MDifferentiableAt (𝓘(ℝ, ℝ).prod J) 𝓘(ℝ, ℝ) (fun q : ℝ × Cover J (Φ k).Slice =>
        (Φ k).sign * q.1) (p.1, lift p.2) :=
      (contMDiffAt_const.mul contMDiffAt_fst).mdifferentiableAt (n := 1) one_ne_zero
    have h3 : T.frameDeriv 0 τ ((Φ k).map p) = (Φ k).sign := by
      rw [← (Φ k).isIdentification.frameDeriv_comp hp 0 (h.contMDiff.isDiffFunctionAt _),
        (Φ k).frame.cylinder.frameDeriv_congr 0 h1]
      refine (InstantonKnot.frameDeriv_cylinderFrame_zero
        (e := (Φ k).frame.cover.frame) h2).trans ?_
      simp
    refine le_trans ?_ (PiLp.norm_apply_le _ 0)
    show 1 ≤ ‖(MetricBundle.trivial T ℝ).deriv 0 τ ((Φ k).map p)‖
    rw [MetricBundle.deriv_trivial, h3]
    exact (Φ k).abs_sign.ge
  have h2 : 1 ≤ ‖(MetricBundle.trivial T ℝ).gradient τ x‖ :=
    closure_minimal h1 (isClosed_le continuous_const (MetricBundle.isSmooth_gradient
      (MetricBundle.isSmooth_trivial (T := T).2 h.contMDiff)).continuous_norm) hx
  intro h4
  have h5 : (MetricBundle.trivial T ℝ).gradient τ x = 0 := PiLp.ext fun i => by
    refine (MetricBundle.deriv_trivial i τ x).trans ?_
    show mfderiv I 𝓘(ℝ) (τ ∘ proj : Cover I M → ℝ) (lift x) _ = 0
    rw [h4]
    rfl
  rw [h5, norm_zero] at h2
  exact not_lt_of_ge h2 one_pos

/-- Only finitely many ends have points. -/
theorem IsEndSystem.finite_nonempty : {k | (Φ k).map.target.Nonempty}.Finite := by
  have h1 : IsCompact {x | τ x = 1} := (h.isCompact_le 1).of_isClosed_subset
    (isClosed_eq h.contMDiff.continuous continuous_const) fun x hx => le_of_eq hx
  obtain ⟨t, ht⟩ := h1.elim_finite_subcover (fun k => (Φ k).map.target)
    (fun k => (Φ k).map.open_target) fun x hx => h.iUnion_target.ge (hx.ge.trans_lt' one_pos)
  refine t.finite_toSet.subset fun k ⟨x, _⟩ => ?_
  have h2 : ((Φ k).sign, ((Φ k).map.symm x).2) ∈ (Φ k).map.source :=
    ((Φ k).mem_source_map _).2 ((Φ k).sign_mul_self.ge.trans_lt' one_pos)
  obtain ⟨l, hl, hl'⟩ := mem_iUnion₂.1 (ht ((h.apply_map k _ h2).trans (Φ k).sign_mul_self))
  by_contra hk
  exact disjoint_left.1 (h.disjoint fun e : k = l => hk (Finset.mem_coe.2 (e ▸ hl)))
    ((Φ k).map.map_source h2) hl'

variable [I.Boundaryless]

/-- **The ends do not touch.** -/
theorem IsEndSystem.disjoint_closure {k l : κ} (hkl : k ≠ l) :
    Disjoint (closure (Φ k).map.target) (closure (Φ l).map.target) := by
  have hpos (k : κ) : (Φ k).map.target ⊆ {x | 0 < τ x} :=
    h.iUnion_target ▸ subset_iUnion (fun k => (Φ k).map.target) k
  have hsub (k : κ) {C : Set M} (hC : IsPreconnected C) (hC' : C ⊆ {x | 0 < τ x})
      (hk : (C ∩ (Φ k).map.target).Nonempty) : C ⊆ (Φ k).map.target := by
    refine hC.subset_left_of_subset_union (Φ k).map.open_target
      (isOpen_biUnion fun l (_ : l ∈ {l | l ≠ k}) => (Φ l).map.open_target)
      (disjoint_iUnion₂_right.2 fun l hl => h.disjoint (Ne.symm hl)) (fun x hx => ?_) hk
    obtain ⟨l, hl⟩ := mem_iUnion.1 (h.iUnion_target.symm ▸ hC' hx : x ∈ ⋃ k, (Φ k).map.target)
    by_cases hlk : l = k
    · exact .inl (hlk ▸ hl)
    · exact .inr (mem_biUnion (show l ∈ {l | l ≠ k} from hlk) hl)
  refine disjoint_left.2 fun x hk hl => ?_
  rcases lt_or_ge 0 (τ x) with hx | hx
  · obtain ⟨j, hj⟩ := mem_iUnion.1 (h.iUnion_target.symm ▸ hx : x ∈ ⋃ k, (Φ k).map.target)
    have h1 (k : κ) (hk : x ∈ closure (Φ k).map.target) : j = k := by
      obtain ⟨y, hy, hyk⟩ := mem_closure_iff.1 hk _ (Φ j).map.open_target hj
      by_contra hjk
      exact disjoint_left.1 (h.disjoint hjk) hy hyk
    exact hkl ((h1 k hk).symm.trans (h1 l hl))
  · have h0 : τ x = 0 := le_antisymm hx (closure_minimal (fun y hy => (hpos k hy).le)
      (isClosed_le continuous_const h.contMDiff.continuous) hk)
    obtain ⟨z, hz⟩ := exists_isPreconnected_of_mfderiv_ne_zero (y := lift x)
      ((h.contMDiff (lift x)).of_le (by norm_cast)) (by rwa [proj_lift]) (h.mfderiv_ne_zero hk)
    rw [proj_lift] at hz
    have h1 (k : κ) (hk : x ∈ closure (Φ k).map.target) : z ∈ (Φ k).map.target := by
      obtain ⟨y, hy, hyk⟩ := (mem_closure_iff_frequently.1 hk).and_eventually hz |>.exists
      obtain ⟨C, hC, hC1, hC2, hC3⟩ := hyk (hpos k hy)
      exact hsub k hC1 hC ⟨y, hC2, hy⟩ hC3
    exact disjoint_left.1 (h.disjoint hkl) (h1 k hk) (h1 l hl)

/-- **The time on some of the ends.** -/
theorem IsEndSystem.exists_time [T2Space M] (s : Set κ) :
    ∃ σ : M → ℝ, IsSmoothFunction I σ ∧
    (∀ k ∈ s, ∀ p ∈ (Φ k).map.source, σ ((Φ k).map p) = (Φ k).sign * p.1) ∧
    (∀ x, (∀ k ∈ s, x ∉ (Φ k).map.target) → σ x ≤ 0) ∧
    ∀ k ∉ s, ∀ x ∈ (Φ k).map.target, σ x = -1 := by
  have hc (s : Set κ) : IsClosed (⋃ k ∈ s, closure (Φ k).map.target) := by
    have h1 : ⋃ k ∈ s, closure (Φ k).map.target =
        ⋃ k ∈ s ∩ {k | (Φ k).map.target.Nonempty}, closure (Φ k).map.target :=
      Subset.antisymm (iUnion₂_subset fun k hk x hx => mem_biUnion (x := k)
        ⟨hk, closure_nonempty_iff.1 ⟨x, hx⟩⟩ hx) (biUnion_subset_biUnion_left inter_subset_left)
    exact h1 ▸ (h.finite_nonempty.inter_of_right s).isClosed_biUnion fun _ _ => isClosed_closure
  obtain ⟨χ, hχm, h0, h1, hχ⟩ := exists_isSmoothFunction_zero_one_nhds I (hc s) (hc sᶜ)
    (disjoint_iUnion₂_left.2 fun k hk => disjoint_iUnion₂_right.2 fun l hl =>
      h.disjoint_closure fun e => hl (e ▸ hk))
  replace h0 (k : κ) (hk : k ∈ s) {x : M} (hx : x ∈ (Φ k).map.target) : χ x = 0 :=
    h0.self_of_nhdsSet x (mem_biUnion hk (subset_closure hx))
  replace h1 (k : κ) (hk : k ∉ s) {x : M} (hx : x ∈ (Φ k).map.target) : χ x = 1 :=
    h1.self_of_nhdsSet x (mem_biUnion (show k ∈ sᶜ from hk) (subset_closure hx))
  refine ⟨fun x => (1 - χ x) * τ x - χ x,
    (((contMDiff_const (c := (1 : ℝ))).sub hχm).mul h.contMDiff).sub hχm, fun k hk p hp => ?_,
    fun x hx => ?_, fun k hk x hx => by simp [h1 k hk hx]⟩
  · simp [h0 k hk ((Φ k).map.map_source hp), h.apply_map k p hp]
  · rcases le_or_gt (τ x) 0 with hx0 | hx0
    · have h2 := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 (hχ x).2) hx0
      linarith [(hχ x).1]
    · obtain ⟨k, p, hp, rfl⟩ := h.exists_map_eq hx0
      have hk : k ∉ s := fun hk => hx k hk ((Φ k).map.map_source hp)
      simp [h1 k hk ((Φ k).map.map_source hp)]

end FurtherProofs.Orbifold
