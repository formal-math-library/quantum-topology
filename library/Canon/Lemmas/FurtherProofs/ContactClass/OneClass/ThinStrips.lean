/-
Narrow strips, and loops dual to them.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.Threaded.Bouquet
import Canon.Lemmas.FurtherProofs.ContactClass.Threaded.LoopStrips

/-!
# Narrow strips

The strips of an open book may be made narrow.  They still cross the dual loops, also if these run
through the same points with other parameters, and they miss a closed set that does not meet the
arcs in their middle.

## Main results

* `ContactClass.IsDualLoops.crossesStrips_comp`: the loops cross the narrow strips.
* `FarFloer.Contact.IsStripSystem.exists_disjoint`: the narrow strips miss a closed set.
-/

open Set Function Filter Topology ContactClass FarFloer.Contact
open scoped Manifold ContDiff

namespace FurtherProofs.ContactClass

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {w : M}
  {n d : ℕ} {L : Knot.Link (𝓡 3) M n} {T : Knot.Tube L} {π : M → ℂ} {δ : ℝ}
  {F : Fin d → ℝ × ℝ → M}

/-- Dual loops meet in one point only. -/
theorem _root_.ContactClass.IsDualLoops.isBouquet {κ : Type*} {F : κ → ℝ × ℝ → M} {g : κ → ℝ → M}
    (h : IsDualLoops π L F w g) : IsBouquet w g :=
  ⟨h.contMDiff, fun i u _ h0 => h.mfderiv_ne_zero i u (by rw [h0]; rfl), h.apply_zero, h.apply_one,
    h.eq_of_eq⟩

/-- Dual loops with other parameters cross narrow strips. -/
theorem _root_.ContactClass.IsDualLoops.crossesStrips_comp {K : Fin d → ℝ → M}
    (h : IsDualLoops π L F w K) {ε : ℝ} (hε : ε ∈ Ioc (0 : ℝ) 1) {ρ : Fin d → ℝ → ℝ}
    (hρ : ∀ k, ContDiff ℝ ∞ (ρ k) ∧ (∀ u, 0 < deriv (ρ k) u) ∧ ρ k 0 = 0 ∧ ρ k 1 = 1)
    {g : Fin d → ℝ → M} (hg : ∀ k, ∀ u ∈ Icc (0 : ℝ) 1, g k u = K k (ρ k u)) :
    CrossesStrips (fun k p => F k (p.1, ε * p.2)) g ∅ := by
  have hρI : ∀ k, ∀ u ∈ Icc (0 : ℝ) 1, ρ k u ∈ Icc (0 : ℝ) 1 := fun k u hu => by
    obtain ⟨-, h1, h2, h3⟩ := hρ k
    have h4 := (strictMono_of_deriv_pos h1).monotone
    exact ⟨h2 ▸ h4 hu.1, h3 ▸ h4 hu.2⟩
  have hstrip : ∀ k i, ∀ u ∈ Icc (0 : ℝ) 1, ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 / 2 : ℝ) (1 / 2),
      g k u = F i (p.1, ε * p.2) → i = k ∧ p.1 = 1 / 2 := fun k i u hu p hp he =>
    h.eq_of_mem_strip k i _ (hρI k u hu) (p.1, ε * p.2) ⟨hp.1, by
      constructor <;> nlinarith [hε.1, hε.2, hp.2.1, hp.2.2]⟩ ((hg k u hu).symm.trans he)
  refine ⟨fun k hk => absurd hk (notMem_empty k), fun k _ i u hu p hp he =>
    (hstrip k i u hu p hp he).2, fun k _ k' _ i i' u hu u' hu' p hp p' hp' he he' => by
      rw [(hstrip k i u hu p hp he).1, (hstrip k' i' u' hu' p' hp' he').1], fun k _ => ?_⟩
  obtain ⟨hs, hpos, h0, h1⟩ := hρ k
  obtain ⟨c, hc, he⟩ := h.exists_crossing k
  obtain ⟨u₀, hu₀, h2⟩ := intermediate_value_Ioo zero_le_one hs.continuous.continuousOn
    (show (1 / 2 : ℝ) ∈ Ioo (ρ k 0) (ρ k 1) by rw [h0, h1]; norm_num)
  have h3 : Tendsto (fun u => ρ k u - 1 / 2) (𝓝 u₀) (𝓝 0) :=
    (hs.continuous.sub continuous_const).tendsto' _ _ (sub_eq_zero.2 h2)
  refine ⟨k, u₀, hu₀, fun u => ε⁻¹ * (c * (ρ k u - 1 / 2)), .of_forall fun u =>
    (contDiff_const.mul (contDiff_const.mul (hs.sub contDiff_const))).contDiffAt, by simp [h2],
    ?_, ?_⟩
  · have h4 := ((((hs.differentiable (by simp) u₀).hasDerivAt.sub_const (1 / 2)).const_mul
      c).const_mul ε⁻¹).deriv
    exact h4.symm ▸ mul_pos (inv_pos.2 hε.1) (mul_pos hc (hpos u₀))
  · filter_upwards [h3.eventually he, Icc_mem_nhds hu₀.1 hu₀.2] with u h4 h5
    rw [hg k u h5, mul_inv_cancel_left₀ hε.1.ne', ← h4, add_sub_cancel]

/-- Strips about arcs that miss a closed set miss it if they are made narrow. -/
theorem _root_.FarFloer.Contact.IsStripSystem.exists_disjoint (hF : IsStripSystem π T δ F)
    {E : Set M} (hE : IsClosed E) (h0 : ∀ k, ∀ s ∈ Icc (0 : ℝ) 1, F k (s, 0) ∉ E) :
    ∃ ε ∈ Ioc (0 : ℝ) 1, ∀ k, Disjoint E ((fun p => F k (p.1, ε * p.2)) ''
      (Icc 0 1 ×ˢ Icc (-1) 1)) := by
  have h1 : ∀ k, ∃ η > 0, ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, F k p ∈ E → η ≤ |p.2| := by
    intro k
    have h2 : IsCompact (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) := isCompact_Icc.prod isCompact_Icc
    obtain ⟨η, hη, h3⟩ := (h2.of_isClosed_subset ((hF.continuousOn k).preimage_isClosed_of_isClosed
      h2.isClosed hE) inter_subset_left).exists_forall_le' (f := fun p => |p.2|) (a := 0)
      continuous_snd.abs.continuousOn fun p hp => abs_pos.2 fun h => h0 k p.1 hp.1.1 (by
        rw [← h]
        exact hp.2)
    exact ⟨η, hη, fun p hp hpE => h3 p ⟨hp, hpE⟩⟩
  choose η hη h1 using h1
  obtain ⟨ε, hε, hε1⟩ := ((eventually_all.2 fun k => Ioo_mem_nhdsGT (hη k)).and
    (Ioc_mem_nhdsGT one_pos)).exists
  refine ⟨ε, hε1, fun k => disjoint_right.2 ?_⟩
  rintro _ ⟨p, hp, rfl⟩ hpE
  have h2 : |ε * p.2| ≤ ε := by
    rw [abs_mul, abs_of_pos hε1.1]
    exact mul_le_of_le_one_right hε1.1.le (abs_le.2 hp.2)
  exact ((h1 k (p.1, ε * p.2) ⟨hp.1, abs_le.1 (h2.trans hε1.2)⟩ hpE).trans h2).not_gt (hε k).2

end FurtherProofs.ContactClass
