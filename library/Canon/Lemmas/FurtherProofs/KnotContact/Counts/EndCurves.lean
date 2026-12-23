/-
Oriented one-manifolds whose ends are given by curves.
-/
import Canon.Lemmas.FloerAnalysis.GLUB.OrientedEnds

/-!
# Ends given by curves

A configuration is given by shrinking sets of points near it.  It is an end of a one-manifold when
a curve runs into all of them and passes through every point of a small one.  Finitely many
configurations that are apart from each other and from every point, and that catch every
sequence without a limit, have signs that add up to zero, the sign of each being the direction of
its curve.

## Main definitions

* `KnotContact.IsEndCurve N e`: the curve `e` runs off to the configuration `N`.
* `KnotContact.HasSignedEnds N σ`: the configurations `N i` are the ends, with the signs `σ i`.

## Main results

* `KnotContact.HasSignedEnds.finsum_eq_zero`: the signs add up to zero.
-/

open Set Filter Topology FloerAnalysis.GLUB

noncomputable section

namespace KnotContact

variable {M : Type*} [TopologicalSpace M]

/-- The curve `e` runs off to the configuration with the neighbourhoods `N`, and near the
configuration there are no other points. -/
structure IsEndCurve (N : ℝ → Set M) (e : ℝ → M) : Prop where
  /-- The curve is continuous. -/
  continuousOn : ContinuousOn e (Ioi 0)
  /-- It is injective. -/
  injOn : InjOn e (Ioi 0)
  /-- It runs into every neighbourhood. -/
  eventually_mem : ∀ ε > 0, ∀ᶠ t in atTop, e t ∈ N ε
  /-- All points of a small neighbourhood are far out on it. -/
  exists_subset : ∀ T, ∃ ε > 0, N ε ⊆ e '' Ioi T

/-- The space `M` is a one-manifold, oriented by coordinates, and its ends are the configurations
with the neighbourhoods `N i`, each approached by a curve in the direction `σ i`. -/
structure HasSignedEnds {ι : Type*} (N : ι → ℝ → Set M) (σ : ι → ℤ) : Prop where
  /-- The space is Hausdorff. -/
  t2Space : T2Space M
  /-- It is second countable. -/
  secondCountableTopology : SecondCountableTopology M
  /-- It is a one-manifold. -/
  exists_chart : ∀ p : M, ∃ Φ : OpenPartialHomeomorph M ℝ, p ∈ Φ.source
  /-- The neighbourhoods shrink. -/
  mono : ∀ i {ε ε'}, 0 < ε → ε ≤ ε' → N i ε ⊆ N i ε'
  /-- No point is near a configuration. -/
  exists_notMem : ∀ i p, ∃ ε > 0, ∀ᶠ q in 𝓝 p, q ∉ N i ε
  /-- The configurations are apart. -/
  exists_disjoint : ∀ i j, i ≠ j → ∃ ε > 0, Disjoint (N i ε) (N j ε)
  /-- A sequence has a limit or runs to a configuration, after passing to a subsequence. -/
  tendsto_or : ∀ w : ℕ → M, (∃ p, ∃ k : ℕ → ℕ, StrictMono k ∧ Tendsto (w ∘ k) atTop (𝓝 p)) ∨
    ∃ i, ∃ k : ℕ → ℕ, StrictMono k ∧ ∀ ε > 0, ∀ᶠ n in atTop, w (k n) ∈ N i ε
  /-- Oriented by coordinates, the configurations are ends with the given directions. -/
  exists_curve : ∃ C : Set (Set M × (M → ℝ)), IsOrientingFamily C ∧ ∀ i, ∃ e : ℝ → M,
    IsEndCurve (N i) e ∧ (σ i = 1 ∨ σ i = -1) ∧ ∀ᶠ t in atTop, IsDirectedAt C e (σ i) t

/-- **The signs of the ends add up to zero.** -/
theorem HasSignedEnds.finsum_eq_zero {ι : Type*} [Finite ι] {N : ι → ℝ → Set M} {σ : ι → ℤ}
    (h : HasSignedEnds N σ) : ∑ᶠ i, σ i = 0 := by
  have := h.t2Space
  have := h.secondCountableTopology
  have hM := h.exists_chart
  have hmono := fun i {ε ε'} => h.mono i (ε := ε) (ε' := ε')
  obtain ⟨C, hC, hcurve⟩ := h.exists_curve
  choose e he hσ hdir using hcurve
  choose d hd hdis using h.exists_disjoint
  -- far out the curves are disjoint
  obtain ⟨ε, hε, hle⟩ : ∃ ε > 0, ∀ i j (h : i ≠ j), ε ≤ d i j h := by
    have : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ∈ Ioi (0 : ℝ) ∧ ∀ i j (h : i ≠ j), ε ≤ d i j h :=
      eventually_mem_nhdsWithin.and (eventually_all.2 fun i => eventually_all.2 fun j =>
        eventually_all.2 fun h =>
          eventually_nhdsWithin_of_eventually_nhds (eventually_le_nhds (hd i j h)))
    exact this.exists.imp fun ε h => ⟨h.1, h.2⟩
  obtain ⟨T, hT₀, hT⟩ : ∃ T > 0, ∀ t > T, ∀ i, e i t ∈ N i ε := by
    obtain ⟨T, hT⟩ := eventually_atTop.1 (eventually_all.2 fun i => (he i).eventually_mem ε hε)
    exact ⟨max T 1, lt_max_of_lt_right one_pos, fun t ht => hT t ((le_max_left _ _).trans ht.le)⟩
  let γ : ι → ℝ → M := fun i t => e i (t + T)
  have hpos : ∀ {t : ℝ}, 0 < t → t + T ∈ Ioi (0 : ℝ) := fun ht => add_pos ht hT₀
  have hcont : ∀ i, ContinuousOn (γ i) (Ioi 0) := fun i =>
    (he i).continuousOn.comp (continuous_id.add continuous_const).continuousOn fun t ht => hpos ht
  have hinj : ∀ i, InjOn (γ i) (Ioi 0) := fun i s hs t ht h =>
    add_right_cancel ((he i).injOn (hpos hs) (hpos ht) h)
  have hne : ∀ i, Nonempty M := fun i => ⟨e i 1⟩
  -- a point has a neighbourhood that the curve leaves
  have hleave : ∀ i p, ∃ V ∈ 𝓝 p, ∀ᶠ t in atTop, γ i t ∉ V := fun i p => by
    obtain ⟨η, hη, hp⟩ := h.exists_notMem i p
    refine ⟨_, hp, ?_⟩
    filter_upwards [(tendsto_atTop_add_const_right atTop T tendsto_id).eventually
      ((he i).eventually_mem η hη)] with t ht h
    exact h ht
  have hsys : IsEndSystem γ := by
    refine ⟨hcont, fun i j s t hs ht hst => ?_, fun i => ?_, 1, one_pos, ?_⟩
    · obtain rfl : i = j := by
        by_contra hij
        have h₁ := hmono i hε (hle i j hij) (hT (s + T) (by linarith) i)
        have h₂ := hmono j hε (hle i j hij) (hT (t + T) (by linarith) j)
        exact disjoint_left.1 (hdis i j hij) h₁ (by rwa [show e i (s + T) = e j (t + T) from hst])
      exact ⟨rfl, hinj i hs ht hst⟩
    · refine (hasBasis_cocompact.tendsto_right_iff).2 fun K hK => ?_
      choose V hV hev using hleave i
      obtain ⟨F, -, hF⟩ := hK.elim_nhds_subcover V fun p _ => hV p
      filter_upwards [(Filter.eventually_all_finset F).2 fun p _ => hev p] with t ht hmem
      obtain ⟨p, hp, hpt⟩ := mem_iUnion₂.1 (hF hmem)
      exact ht p hp hpt
    · refine isCompact_compl_iUnion_of_seq (fun i => isOpen_image_of_injOn_line
        (fun t => ⟨OpenPartialHomeomorph.refl ℝ, mem_univ t⟩) hM isOpen_Ioi
        ((hcont i).mono (Ioi_subset_Ioi zero_le_one)) ((hinj i).mono (Ioi_subset_Ioi zero_le_one)))
        fun x => (h.tendsto_or x).imp_right ?_
      rintro ⟨i, k, hk, hnear⟩
      obtain ⟨η, hη, hsub⟩ := (he i).exists_subset (1 + T)
      refine ⟨i, hk.tendsto_atTop.frequently (Eventually.frequently ?_)⟩
      filter_upwards [hnear η hη] with n hn
      obtain ⟨s, hs, hsn⟩ := hsub hn
      exact ⟨s - T, by simpa [lt_sub_iff_add_lt] using hs, by simp [γ, hsn]⟩
  refine hsys.sum_sign_eq_zero hM hC hσ fun i => ?_
  filter_upwards [(tendsto_atTop_add_const_right atTop T tendsto_id).eventually (hdir i)] with t ht
  have := IsDirectedAt.comp (θ := fun s => s + T) (k := 1) ht
    (continuous_id.add continuous_const).continuousAt (.inl rfl) one_pos fun a _ b _ h => by simpa
  rwa [mul_one] at this

end KnotContact

end
