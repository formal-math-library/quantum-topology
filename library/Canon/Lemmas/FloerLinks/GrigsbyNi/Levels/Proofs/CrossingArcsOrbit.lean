/-
The flow along the crossings and the orbits from edge to edge.
-/
import Canon.Lemmas.Analysis.SmoothFlow
import Canon.Lemmas.FloerLinks.GrigsbyNi.Levels.Proofs.CrossingArcsField
import Canon.Lemmas.FloerLinks.GrigsbyNi.Levels.Proofs.Slices
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Topology.Sequences

/-!
# The orbits along the crossings

A flow that enters a closed set at a point of a compact invariant part, near whose points that part
is a piece of an orbit, leaves the set again: it cannot return to where it entered.  The flow along
the crossings of a straight pair is such a flow, as the level map keeps its orbits in compact parts;
so it runs from every crossing on a tube to one on the wall, and back from every one on the wall.

## Main definitions

* `FloerLinks.GrigsbyNi.EntersAt`, `FloerLinks.GrigsbyNi.LeavesAt`
* `FloerLinks.GrigsbyNi.LiftedExterior.crossingPart`
* `FloerLinks.GrigsbyNi.LiftedExterior.IsCrossingFlow`

## Main results

* `FloerLinks.GrigsbyNi.exists_exit`
* `FloerLinks.GrigsbyNi.LiftedExterior.IsStraightPair.exists_crossingFlow`
* `FloerLinks.GrigsbyNi.LiftedExterior.IsCrossingFlow.exists_orbit_wall`
* `FloerLinks.GrigsbyNi.LiftedExterior.IsCrossingFlow.exists_orbit_tube`
-/

noncomputable section

open Set Metric Function Topology Filter Real
open scoped Manifold ContDiff

namespace FloerLinks

namespace GrigsbyNi

open Canon Canon.Sutured Manifold3.DoubleSum

/-- The orbit is outside the set just before and inside just after. -/
def EntersAt {M : Type*} (Θ : ℝ → M → M) (S : Set M) (p : M) : Prop :=
  ∃ η > (0 : ℝ), ∀ t ∈ Ioo 0 η, Θ t p ∈ S ∧ Θ (-t) p ∉ S

/-- The orbit is inside the set just before and outside just after. -/
def LeavesAt {M : Type*} (Θ : ℝ → M → M) (S : Set M) (p : M) : Prop :=
  ∃ η > (0 : ℝ), ∀ t ∈ Ioo 0 η, Θ t p ∉ S ∧ Θ (-t) p ∈ S

/-- Where an orbit enters or leaves a set the set is no neighbourhood. -/
theorem notMem_nhds_of_entersAt_or_leavesAt {M : Type*} [TopologicalSpace M] {Θ : ℝ → M → M}
    {S : Set M} {p : M} (hc : Continuous fun t => Θ t p) (h0 : Θ 0 p = p)
    (h : EntersAt Θ S p ∨ LeavesAt Θ S p) : S ∉ 𝓝 p := fun hS => by
  obtain ⟨δ, hδ, hδ'⟩ :=
    Metric.mem_nhds_iff.1 (hc.continuousAt.preimage_mem_nhds (x := (0 : ℝ)) (by rwa [h0]))
  rcases h with ⟨η, hη, h⟩ | ⟨η, hη, h⟩ <;>
    obtain ⟨s, hs, hs'⟩ := exists_between (lt_min hη hδ) <;>
    have h1 := h s ⟨hs, hs'.trans_le (min_le_left _ _)⟩
  · refine h1.2 (hδ' ?_)
    rw [mem_ball, dist_zero_right, norm_neg, norm_of_nonneg hs.le]
    exact hs'.trans_le (min_le_right _ _)
  · refine h1.1 (hδ' ?_)
    rw [mem_ball, dist_zero_right, norm_of_nonneg hs.le]
    exact hs'.trans_le (min_le_right _ _)

/-- An orbit does not enter and leave at once. -/
theorem not_leavesAt_of_entersAt {M : Type*} {Θ : ℝ → M → M} {S : Set M} {p : M}
    (h : EntersAt Θ S p) : ¬ LeavesAt Θ S p := fun ⟨η', hη', h'⟩ => by
  obtain ⟨η, hη, h⟩ := h
  obtain ⟨s, hs, hs'⟩ := exists_between (lt_min hη hη')
  exact (h' s ⟨hs, hs'.trans_le (min_le_right _ _)⟩).1
    (h s ⟨hs, hs'.trans_le (min_le_left _ _)⟩).1

/-- **An orbit that enters leaves again.** -/
theorem exists_exit {M : Type*} [TopologicalSpace M] [FirstCountableTopology M]
    {Θ : ℝ → M → M} (hc : ∀ p, Continuous fun t => Θ t p) (h0 : ∀ p, Θ 0 p = p)
    (hadd : ∀ s t p, Θ (s + t) p = Θ s (Θ t p)) {S K : Set M} (hS : IsClosed S)
    (hK : IsCompact K) (hKS : K ⊆ S)
    (hinv : ∀ p ∈ K, ∀ T ≥ (0 : ℝ), (∀ t ∈ Icc (0 : ℝ) T, Θ t p ∈ S) → Θ T p ∈ K)
    (hseg : ∀ q ∈ K, ∃ O ∈ 𝓝 q, ∀ y ∈ K, y ∈ O → ∃ τ ∈ Icc (-1 : ℝ) 1, Θ τ q = y)
    (hedge : ∀ p ∈ K, S ∈ 𝓝 p ∨ EntersAt Θ S p ∨ LeavesAt Θ S p)
    {p₀ : M} (hp : p₀ ∈ K) (hin : EntersAt Θ S p₀) :
    ∃ T > (0 : ℝ), LeavesAt Θ S (Θ T p₀) ∧ (∀ t ∈ Icc (0 : ℝ) T, Θ t p₀ ∈ K) ∧
      ∀ t ∈ Ioo (0 : ℝ) T, S ∈ 𝓝 (Θ t p₀) := by
  obtain ⟨η, hη, hin⟩ := hin
  set B := {t : ℝ | 0 ≤ t ∧ Θ t p₀ ∉ S}
  have hB : B.Nonempty := by
    by_contra hno
    have hall : ∀ t ≥ (0 : ℝ), Θ t p₀ ∈ S := fun t ht => by
      by_contra h
      exact hno ⟨t, ht, h⟩
    have hKall : ∀ t ≥ (0 : ℝ), Θ t p₀ ∈ K := fun t ht =>
      hinv p₀ hp t ht fun s hs => hall s hs.1
    obtain ⟨q, hq, f, hf, hlim⟩ :=
      hK.tendsto_subseq (x := fun j : ℕ => Θ (j : ℝ) p₀) fun j => hKall _ (Nat.cast_nonneg j)
    obtain ⟨O, hO, hseg⟩ := hseg q hq
    obtain ⟨j, hj⟩ := eventually_atTop.1 (hlim.eventually_mem hO)
    obtain ⟨τ, hτ, e1⟩ := hseg _ (hKall _ (Nat.cast_nonneg (f j))) (hj j le_rfl)
    obtain ⟨τ', hτ', e2⟩ :=
      hseg _ (hKall _ (Nat.cast_nonneg (f (j + 3)))) (hj (j + 3) (by omega))
    have hfj : (f j : ℝ) + 3 ≤ f (j + 3) := by
      have h1 := hf (show j < j + 1 by omega)
      have h2 := hf (show j + 1 < j + 2 by omega)
      have h3 := hf (show j + 2 < j + 3 by omega)
      exact_mod_cast (show f j + 3 ≤ f (j + 3) by omega)
    set P : ℝ := (f (j + 3) - τ') - (f j - τ)
    have hP : Θ P p₀ = p₀ := by
      have e3 : Θ (f (j + 3) - τ') p₀ = Θ (f j - τ) p₀ := by
        have h1 : ∀ a b : ℝ, Θ a q = Θ b p₀ → q = Θ (b - a) p₀ := fun a b hab => by
          rw [sub_eq_neg_add, hadd, ← hab, ← hadd, neg_add_cancel, h0]
        rw [← h1 _ _ e1, ← h1 _ _ e2]
      show Θ ((f (j + 3) - τ') - (f j - τ)) p₀ = p₀
      rw [sub_eq_neg_add, hadd, e3, ← hadd, neg_add_cancel, h0]
    have hP1 : 1 ≤ P := by
      simp only [P]
      linarith [hτ.1, hτ'.2]
    obtain ⟨t, ht, htη⟩ := exists_between (lt_min hη one_pos)
    refine (hin t ⟨ht, htη.trans_le (min_le_left _ _)⟩).2 ?_
    have h1 := hall (-t + P) (by linarith [htη.trans_le (min_le_right η 1)])
    rwa [hadd, hP] at h1
  have hbdd : BddBelow B := ⟨0, fun t ht => ht.1⟩
  set T := sInf B
  have hlow : η ≤ T := le_csInf hB fun t ht => not_lt.1 fun hlt => by
    rcases ht.1.eq_or_lt with h | h
    · exact ht.2 (by rw [← h, h0]; exact hKS hp)
    · exact ht.2 (hin t ⟨h, hlt⟩).1
  have hT : 0 < T := hη.trans_le hlow
  have hmem : ∀ t ∈ Icc (0 : ℝ) T, Θ t p₀ ∈ S := fun t ht => by
    have h1 : Icc (0 : ℝ) T ⊆ {t | Θ t p₀ ∈ S} := by
      rw [← closure_Ico hT.ne]
      exact closure_minimal (fun s hs => by
        by_contra h
        exact hs.2.not_ge (csInf_le hbdd ⟨hs.1, h⟩)) (hS.preimage (hc p₀))
    exact h1 ht
  have hTK : ∀ t ∈ Icc (0 : ℝ) T, Θ t p₀ ∈ K := fun t ht =>
    hinv p₀ hp t ht.1 fun s hs => hmem s ⟨hs.1, hs.2.trans ht.2⟩
  -- just after the exit the orbit is outside
  have hgood : ∀ δ > (0 : ℝ), ¬ ∀ s ∈ Ioo 0 δ, Θ s (Θ T p₀) ∈ S := fun δ hδ hall => by
    obtain ⟨t, ht, htlt⟩ := exists_lt_of_csInf_lt hB (show sInf B < T + δ by linarith)
    rcases (csInf_le hbdd ht).eq_or_lt with h | h
    · exact ht.2 (by rw [← h]; exact hmem T (right_mem_Icc.2 hT.le))
    · have := hall (t - T) ⟨by linarith, by linarith⟩
      rw [← hadd, sub_add_cancel] at this
      exact ht.2 this
  refine ⟨T, hT, ?_, hTK, fun t ht => ?_⟩
  · rcases hedge _ (hTK T (right_mem_Icc.2 hT.le)) with h | ⟨δ, hδ, h⟩ | h
    · obtain ⟨δ, hδ, hδ'⟩ := Metric.mem_nhds_iff.1
        ((hc (Θ T p₀)).continuousAt.preimage_mem_nhds (x := (0 : ℝ)) (by rwa [h0]))
      refine absurd (fun s hs => hδ' ?_) (hgood δ hδ)
      rw [mem_ball, dist_zero_right, norm_of_nonneg hs.1.le]
      exact hs.2
    · exact absurd (fun s hs => (h s hs).1) (hgood δ hδ)
    · exact h
  · rcases hedge _ (hTK t (Ioo_subset_Icc_self ht)) with h | ⟨δ, hδ, h⟩ | ⟨δ, hδ, h⟩
    · exact h
    · obtain ⟨s, hs, hs'⟩ := exists_between (lt_min hδ ht.1)
      refine absurd (hmem (-s + t) ⟨?_, ?_⟩) (by
        rw [hadd]; exact (h s ⟨hs, hs'.trans_le (min_le_left _ _)⟩).2)
      · linarith [hs'.trans_le (min_le_right δ t)]
      · linarith [ht.2]
    · obtain ⟨s, hs, hs'⟩ := exists_between (lt_min hδ (sub_pos.2 ht.2))
      refine absurd (hmem (s + t) ⟨?_, ?_⟩) (by
        rw [hadd]; exact (h s ⟨hs, hs'.trans_le (min_le_left _ _)⟩).1)
      · linarith [ht.1]
      · linarith [hs'.trans_le (min_le_right δ (T - t))]

/-- A function with positive derivative is below its value just before and above just after. -/
theorem exists_sign_of_hasDerivAt {f : ℝ → ℝ} {d : ℝ} (hf : HasDerivAt f d 0) (hd : 0 < d) :
    ∃ η > (0 : ℝ), ∀ t ∈ Ioo 0 η, f 0 < f t ∧ f (-t) < f 0 := by
  have h := (hasDerivAt_iff_tendsto_slope.1 hf).eventually_const_lt hd
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at h
  obtain ⟨η, hη, hη'⟩ := h
  refine ⟨η, hη, fun t ht => ⟨?_, ?_⟩⟩
  · have h1 := hη' (y := t) (by rw [dist_zero_right, norm_of_nonneg ht.1.le]; exact ht.2) ht.1.ne'
    rw [slope_def_field, sub_zero, lt_div_iff₀ ht.1] at h1
    linarith
  · have h1 := hη' (y := -t) (by rw [dist_zero_right, norm_neg, norm_of_nonneg ht.1.le]; exact ht.2)
      (neg_ne_zero.2 ht.1.ne')
    rw [slope_def_field, sub_zero, lt_div_iff_of_neg (by linarith [ht.1])] at h1
    linarith

namespace LiftedExterior

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] {n : ℕ}
  (X : LiftedExterior N n) {φ ψ : N → ℂ} {k : ℕ} {ε : ℤ} {w c : ℝ} {G : ℂ × ℝ → ℝ}

/-- The crossings in the lifted exterior on which `G` has the value `c`. -/
def crossingPart (φ ψ : N → ℂ) (G : ℂ × ℝ → ℝ) (c : ℝ) : Set (ℂ × ℝ) :=
  {p | p ∈ X.liftedSide ∧ φ (X.proj p) = 1 ∧ ψ (X.proj p) = 1 ∧ G p = c}

/-- A flow along the crossings that keeps both maps near a compact part of them. -/
structure IsCrossingFlow (φ ψ : N → ℂ) (K : Set (ℂ × ℝ)) (Θ : ℝ → ℂ × ℝ → ℂ × ℝ) : Prop where
  contDiff : ContDiff ℝ ∞ fun p : ℝ × (ℂ × ℝ) => Θ p.1 p.2
  zero : ∀ p, Θ 0 p = p
  add : ∀ s t p, Θ (s + t) p = Θ s (Θ t p)
  velocity : ∀ p ∈ K, ∃ μ > (0 : ℝ), HasDerivAt (fun t => Θ t p) (μ • X.crossField φ ψ p) 0
  keep : ∀ p ∈ X.domain, 3 / 4 < (φ (X.proj p)).re → 3 / 4 < (ψ (X.proj p)).re → ∀ t,
    Θ t p ∈ X.domain ∧ φ (X.proj (Θ t p)) = φ (X.proj p) ∧ ψ (X.proj (Θ t p)) = ψ (X.proj p)

omit [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] in
/-- Crossings are taken to minus one by every resolution. -/
theorem resolved_crossing {w : ℝ} (hw : IsWindow w) {x : N} (hP : φ x = 1) (hQ : ψ x = 1) :
    resolved w φ ψ x = -1 := by
  have hc : ∀ {θ : N → ℂ}, θ x = 1 → collapsed w θ x = -1 := fun {θ} hx => by
    rw [collapsed_eq_exp hw (by rw [hx, norm_one]) (by rw [hx, Complex.one_re]; norm_num), hx,
      nearTurn_eq (by rw [Complex.one_re]; norm_num), signedTurn_one, windowStep, zero_add,
      show w / (2 * w) = 1 / 2 by field_simp [hw.1.ne'], smoothTransition_half,
      show 2 * π * (1 / 2) = π by ring, Circle.coe_exp, Complex.exp_pi_mul_I]
  rw [resolved_apply, hc hP, hc hQ]
  norm_num

variable {X}

/-- On a crossing the level map is a half more than a whole number. -/
theorem IsLevelMap.exp_crossing (hG : X.IsLevelMap φ ψ k w G) (hw : IsWindow w) {p : ℂ × ℝ}
    (hp : p ∈ X.liftedSide) (hP : φ (X.proj p) = 1) (hQ : ψ (X.proj p) = 1) :
    (Circle.exp (2 * π * G p) : ℂ) = Circle.exp (2 * π * (1 / 2)) := by
  rw [hG.exp_eq p hp, resolved_crossing hw hP hQ, show 2 * π * (1 / 2) = π by ring,
    Circle.coe_exp, Complex.exp_pi_mul_I]

/-- The crossings of one value of a level map form a compact set. -/
theorem IsLevelMap.isCompact_crossingPart (hG : X.IsLevelMap φ ψ k w G) (hk : 0 < k)
    (hφ : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ φ) (hψ : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ ψ) (c : ℝ) :
    IsCompact (X.crossingPart φ ψ G c) := by
  obtain ⟨B, hB⟩ := hG.exists_bound_wall 1
  have hk' : (0 : ℝ) < 2 * k := by positivity
  have hcl : ∀ {θ : N → ℂ}, ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ θ →
      IsClosed (X.liftedSide ∩ {p | θ (X.proj p) = 1}) := fun {θ} hθ =>
    ContinuousOn.preimage_isClosed_of_isClosed (fun p hp =>
      (X.contDiffAt_pull hθ (X.liftedSide_subset_domain hp)).continuousAt.continuousWithinAt)
      X.isClosed_liftedSide isClosed_singleton
  have hKc : IsClosed (X.crossingPart φ ψ G c) := by
    have he : X.crossingPart φ ψ G c = (X.liftedSide ∩ {p | φ (X.proj p) = 1}) ∩
        ((X.liftedSide ∩ {p | ψ (X.proj p) = 1}) ∩ {p | G p = c}) := by
      ext p
      simp only [crossingPart, mem_inter_iff, mem_ofPred_eq]
      tauto
    rw [he]
    exact (hcl hφ).inter ((hcl hψ).inter (isClosed_eq hG.contDiff.continuous continuous_const))
  refine ((isCompact_closedBall (0 : ℂ) 1).prod (isCompact_Icc (a := (c - B) / (2 * k))
    (b := (c + B) / (2 * k)))).of_isClosed_subset hKc ?_
  rintro ⟨z, t⟩ ⟨hs, -, -, hc⟩
  have hz : ‖z‖ ≤ 1 := hs.1.trans X.radius_lt_one.le
  have h1 := abs_le.1 (hB z t hz)
  rw [hc] at h1
  exact ⟨mem_closedBall_zero_iff.2 hz, by rw [div_le_iff₀ hk']; linarith,
    by rw [le_div_iff₀ hk']; linarith⟩

/-- **The flow along the crossings.** -/
theorem IsStraightPair.exists_crossingFlow (h : X.IsStraightPair φ ψ k ε) {K : Set (ℂ × ℝ)}
    (hK : IsCompact K)
    (hKs : ∀ p ∈ K, p ∈ X.liftedSide ∧ φ (X.proj p) = 1 ∧ ψ (X.proj p) = 1) :
    ∃ Θ, X.IsCrossingFlow φ ψ K Θ := by
  have hφ := h.isCrossing.left.contMDiff
  have hψ := h.isCrossing.right.contMDiff
  set W := {p | p ∈ X.domain ∧ 3 / 4 < (φ (X.proj p)).re ∧ 3 / 4 < (ψ (X.proj p)).re}
  have hW : IsOpen W := isOpen_iff_mem_nhds.2 fun p ⟨hp, h1, h2⟩ => by
    filter_upwards [X.isOpen_domain.mem_nhds hp,
      (Complex.continuous_re.continuousAt.comp (X.contDiffAt_pull hφ hp).continuousAt)
        |>.eventually_const_lt h1,
      (Complex.continuous_re.continuousAt.comp (X.contDiffAt_pull hψ hp).continuousAt)
        |>.eventually_const_lt h2] with y a b c
    exact ⟨a, b, c⟩
  have hKW : K ⊆ W := fun p hp => by
    obtain ⟨a, b, c⟩ := hKs p hp
    refine ⟨X.liftedSide_subset_domain a, ?_, ?_⟩ <;> simp only [b, c, Complex.one_re] <;> norm_num
  obtain ⟨L, hL, hKL, hLW⟩ := exists_compact_between hK hW hKW
  obtain ⟨χ, hχs, hχ, hχr⟩ := (isOpen_interior (s := L)).exists_contDiff_support_eq (n := ⊤)
  set V : ℂ × ℝ → ℂ × ℝ := fun p => χ p • X.crossField φ ψ p
  have hout : ∀ p ∉ L, V p = 0 := fun p hp => by
    have : χ p = 0 := notMem_support.1 fun h' => hp (interior_subset (hχs ▸ h'))
    simp [V, this]
  have hV : ContDiff ℝ ∞ V := contDiff_iff_contDiffAt.2 fun p => by
    by_cases hp : p ∈ L
    · exact hχ.contDiffAt.smul (X.contDiffAt_crossField hφ hψ (hLW hp).1)
    · exact (contDiffAt_const (c := (0 : ℂ × ℝ))).congr_of_eventuallyEq
        ((hL.isClosed.isOpen_compl.eventually_mem hp).mono hout)
  obtain ⟨Θ, hΘ, h0, hd, hadd, hfix⟩ :=
    SmoothFlow.exists_contDiff_flow hV (HasCompactSupport.intro hL hout)
  refine ⟨Θ, hΘ, h0, hadd, fun p hp => ⟨χ p, ?_, ?_⟩, fun p hp h1 h2 => ?_⟩
  · exact lt_of_le_of_ne (hχr ⟨p, rfl⟩).1 (Ne.symm (mem_support.1 (hχs.symm ▸ hKL hp)))
  · simpa [V, h0] using hd 0 p
  -- orbits stay in the part where both maps are near one
  have hstay : ∀ t, Θ t p ∈ W := fun t => by
    by_contra hno
    have hV0 : V (Θ t p) = 0 := hout _ fun h' => hno (hLW h')
    have h3 := hfix (-t) _ hV0
    rw [← hadd, neg_add_cancel, h0] at h3
    exact hno (h3 ▸ ⟨hp, h1, h2⟩)
  have key : ∀ {θ : N → ℂ}, ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ θ → (∀ x, ‖θ x‖ = 1) →
      (∀ y ∈ W, 3 / 4 < (θ (X.proj y)).re) →
      (∀ y, fderiv ℝ (X.pulledTurn θ) y (X.crossField φ ψ y) = 0) →
      ∀ t, θ (X.proj (Θ t p)) = θ (X.proj p) := fun {θ} hθ hn hre hker => by
    have he : ∀ t, θ (X.proj (Θ t p)) = (Circle.exp (2 * π * X.pulledTurn θ (Θ t p)) : ℂ) := by
      intro t
      have h4 := hre _ (hstay t)
      rw [pulledTurn, nearTurn_eq (by linarith), exp_signedTurn (hn _) (by linarith)]
    have hz : ∀ t, HasDerivAt (fun s => X.pulledTurn θ (Θ s p)) 0 t := fun t => by
      have h5 := ((X.contDiffAt_pulledTurn hθ (hstay t).1).differentiableAt
        (by simp)).hasFDerivAt.comp_hasDerivAt t (hd t p)
      simpa [Function.comp_def, V, map_smul, hker] using h5
    intro t
    have h6 := is_const_of_deriv_eq_zero (fun s => (hz s).differentiableAt) (fun s => (hz s).deriv)
      t 0
    rw [he t, h6, ← he 0, h0]
  exact fun t => ⟨(hstay t).1,
    key hφ h.isCrossing.left.norm_eq_one (fun y hy => hy.2.1) (fun y => (apply_crossVec _ _).1) t,
    key hψ h.isCrossing.right.norm_eq_one (fun y hy => hy.2.2) (fun y => (apply_crossVec _ _).2) t⟩

namespace IsCrossingFlow

variable {K : Set (ℂ × ℝ)} {Θ : ℝ → ℂ × ℝ → ℂ × ℝ}

/-- A single orbit is smooth. -/
theorem contDiff_orbit (hΘ : X.IsCrossingFlow φ ψ K Θ) (p : ℂ × ℝ) :
    ContDiff ℝ ∞ fun t => Θ t p :=
  hΘ.contDiff.comp (contDiff_id.prodMk contDiff_const)

/-- The flow keeps the crossings. -/
theorem keep_one (hΘ : X.IsCrossingFlow φ ψ K Θ) {p : ℂ × ℝ} (hp : p ∈ X.domain)
    (hP : φ (X.proj p) = 1) (hQ : ψ (X.proj p) = 1) (t : ℝ) :
    Θ t p ∈ X.domain ∧ φ (X.proj (Θ t p)) = 1 ∧ ψ (X.proj (Θ t p)) = 1 := by
  obtain ⟨a, b, c⟩ := hΘ.keep p hp (by rw [hP, Complex.one_re]; norm_num)
    (by rw [hQ, Complex.one_re]; norm_num) t
  exact ⟨a, b.trans hP, c.trans hQ⟩

/-- An orbit inside the exterior keeps the value of the level map. -/
theorem mem_crossingPart (hΘ : X.IsCrossingFlow φ ψ (X.crossingPart φ ψ G c) Θ)
    (hG : X.IsLevelMap φ ψ k w G) (hw : IsWindow w) {p : ℂ × ℝ}
    (hp : p ∈ X.crossingPart φ ψ G c) {a b : ℝ} (h0 : (0 : ℝ) ∈ Icc a b)
    (hall : ∀ t ∈ Icc a b, Θ t p ∈ X.liftedSide) :
    ∀ t ∈ Icc a b, Θ t p ∈ X.crossingPart φ ψ G c := fun t ht => by
  obtain ⟨hs, hP, hQ, hc⟩ := hp
  have hpd := X.liftedSide_subset_domain hs
  have : PreconnectedSpace (Icc a b) :=
    isPreconnected_iff_preconnectedSpace.1 isPreconnected_Icc
  obtain ⟨j, hj⟩ := exists_int_eq_add (S := Icc a b) (a := fun t => G (Θ t p))
    (b := fun _ => (1 / 2 : ℝ))
    (hG.contDiff.continuous.comp ((hΘ.contDiff_orbit p).continuous.comp continuous_subtype_val))
    continuous_const fun t => hG.exp_crossing hw (hall t t.2) (hΘ.keep_one hpd hP hQ t).2.1
      (hΘ.keep_one hpd hP hQ t).2.2
  refine ⟨hall t ht, (hΘ.keep_one hpd hP hQ t).2.1, (hΘ.keep_one hpd hP hQ t).2.2, ?_⟩
  have h1 := hj ⟨0, h0⟩
  have h2 := hj ⟨t, ht⟩
  simp only [hΘ.zero] at h1
  linarith

/-- Near a crossing the crossings are a piece of its orbit. -/
theorem exists_segment (h : X.IsStraightPair φ ψ k ε) {q : ℂ × ℝ}
    (hq : q ∈ X.crossingPart φ ψ G c)
    (hΘ : X.IsCrossingFlow φ ψ (X.crossingPart φ ψ G c) Θ) :
    ∃ O ∈ 𝓝 q, ∀ y ∈ X.crossingPart φ ψ G c, y ∈ O →
      ∃ τ ∈ Icc (-1 : ℝ) 1, Θ τ q = y := by
  have hqd := X.liftedSide_subset_domain hq.1
  obtain ⟨μ, hμ, hvel⟩ := hΘ.velocity q hq
  obtain ⟨y₁, hy₁, hy₁'⟩ := h.exists_turn_vector hq.1 hq.2.1 hq.2.2.1 1 0
  obtain ⟨y₂, hy₂, hy₂'⟩ := h.exists_turn_vector hq.1 hq.2.1 hq.2.2.1 0 1
  set a := fderiv ℝ (X.pulledTurn φ) q
  set b := fderiv ℝ (X.pulledTurn ψ) q
  have hwedge : a y₁ * b y₂ - a y₂ * b y₁ = 1 := by rw [hy₁, hy₁', hy₂, hy₂']; norm_num
  have hcne : μ • X.crossField φ ψ q ≠ 0 :=
    smul_ne_zero hμ.ne' (crossVec_ne_zero (by rw [hwedge]; exact one_ne_zero))
  obtain ⟨l, -, hl⟩ := exists_dual_vector ℝ (μ • X.crossField φ ψ q) (norm_ne_zero_iff.2 hcne)
  have hl0 : l (μ • X.crossField φ ψ q) ≠ 0 := by
    rw [hl]
    simpa using hcne
  set Φ : ℂ × ℝ → ℝ × ℝ × ℝ := fun y => (X.pulledTurn φ y, X.pulledTurn ψ y, l y)
  have hΦ : ContDiffAt ℝ ∞ Φ q :=
    (X.contDiffAt_pulledTurn h.isCrossing.left.contMDiff hqd).prodMk
      ((X.contDiffAt_pulledTurn h.isCrossing.right.contMDiff hqd).prodMk l.contDiff.contDiffAt)
  set D : ℂ × ℝ →L[ℝ] ℝ × ℝ × ℝ := a.prod (b.prod l)
  have hD : HasFDerivAt Φ D q :=
    ((X.contDiffAt_pulledTurn h.isCrossing.left.contMDiff hqd).differentiableAt
      (by simp)).hasFDerivAt.prodMk
    (((X.contDiffAt_pulledTurn h.isCrossing.right.contMDiff hqd).differentiableAt
      (by simp)).hasFDerivAt.prodMk l.hasFDerivAt)
  have hinj : Injective D := (injective_iff_map_eq_zero D).2 fun x hx => by
    have ha : a x = 0 := congrArg Prod.fst hx
    have hb : b x = 0 := congrArg (fun u : ℝ × ℝ × ℝ => u.2.1) hx
    have hl' : l x = 0 := congrArg (fun u : ℝ × ℝ × ℝ => u.2.2) hx
    have h1 := triple_smul_crossVec ha hb y₁ y₂
    rw [hwedge, one_smul] at h1
    have h2 := congrArg l h1
    rw [map_smul, hl', smul_eq_mul, mul_eq_zero] at h2
    rcases h2 with h2 | h2
    · rw [← h1, h2, zero_smul]
    · refine absurd ?_ hl0
      rw [map_smul, show l (X.crossField φ ψ q) = 0 from h2, smul_zero]
  set E := ((D : ℂ × ℝ →ₗ[ℝ] ℝ × ℝ × ℝ).linearEquivOfInjective hinj
    (by simp [Module.finrank_prod, Complex.finrank_real_complex])).toContinuousLinearEquiv
  have hE : HasFDerivAt Φ (E : ℂ × ℝ →L[ℝ] ℝ × ℝ × ℝ) q := hD
  set inv := (hΦ.hasStrictFDerivAt' hE (by simp)).localInverse Φ E q
  have hleft : ∀ᶠ y in 𝓝 q, inv (Φ y) = y :=
    (hΦ.hasStrictFDerivAt' hE (by simp)).eventually_left_inverse
  have hτ : HasStrictDerivAt (fun t => l (Θ t q)) (l (μ • X.crossField φ ψ q)) 0 :=
    (l.contDiff.comp (hΘ.contDiff_orbit q)).contDiffAt.hasStrictDerivAt'
      (l.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hvel) (by simp)
  have hJ : ∀ᶠ t in 𝓝 (0 : ℝ), inv (Φ (Θ t q)) = Θ t q ∧ t ∈ Icc (-1 : ℝ) 1 :=
    ((hΘ.contDiff_orbit q).continuous.continuousAt.tendsto.eventually
      (by rwa [hΘ.zero])).and
        (Icc_mem_nhds (show (-1 : ℝ) < 0 by norm_num) (show (0 : ℝ) < 1 by norm_num))
  have himg : (fun t => l (Θ t q)) '' {t | inv (Φ (Θ t q)) = Θ t q ∧ t ∈ Icc (-1 : ℝ) 1} ∈
      𝓝 (l q) := by
    have h1 := hτ.map_nhds_eq hl0
    simp only [hΘ.zero] at h1
    rw [← h1]
    exact image_mem_map hJ
  refine ⟨_, inter_mem hleft (l.continuous.continuousAt.preimage_mem_nhds himg),
    fun y hy ⟨hyU, t, ⟨htU, ht⟩, hty⟩ => ⟨t, ht, ?_⟩⟩
  have hf : ∀ {θ : N → ℂ} {z : ℂ × ℝ}, θ (X.proj z) = 1 → X.pulledTurn θ z = 0 :=
    fun {θ z} hz => by
      rw [pulledTurn, hz, nearTurn_eq (by rw [Complex.one_re]; norm_num), signedTurn_one]
  obtain ⟨-, k1, k2⟩ := hΘ.keep_one hqd hq.2.1 hq.2.2.1 t
  have he : Φ (Θ t q) = Φ y := by
    simp only [Φ, hf k1, hf k2, hf hy.2.1, hf hy.2.2.1]
    exact Prod.ext rfl (Prod.ext rfl hty)
  exact (htU.symm.trans (congrArg _ he)).trans hyU

/-- The exterior near a crossing of the edge, along the flow. -/
theorem edge_cases (h : X.IsStraightPair φ ψ k 1) (hn : 0 < n)
    (hΘ : X.IsCrossingFlow φ ψ (X.crossingPart φ ψ G c) Θ) {p : ℂ × ℝ}
    (hp : p ∈ X.crossingPart φ ψ G c) :
    (X.liftedSide ∈ 𝓝 p ∧ ‖p.1‖ < X.radius ∧ 1 < X.tubeRadius p) ∨
      (X.tubeRadius p = 1 ∧ EntersAt Θ X.liftedSide p) ∨
      (‖p.1‖ = X.radius ∧ LeavesAt Θ X.liftedSide p) := by
  obtain ⟨hs, hP, hQ, hc'⟩ := hp
  obtain ⟨hr, hρ⟩ := X.mem_liftedSide_iff.1 hs
  obtain ⟨μ, hμ, hvel⟩ := hΘ.velocity p ⟨hs, hP, hQ, hc'⟩
  have hc := (hΘ.contDiff_orbit p).continuous.continuousAt (x := (0 : ℝ))
  rcases hρ.eq_or_lt with h1 | h1
  · obtain ⟨i, ⟨s, v⟩, hv, rfl⟩ := X.exists_of_tubeRadius_lt (h1 ▸ one_lt_two)
    rw [← h1] at hv
    have hrad : ‖(X.tube i (s, v)).1‖ < X.radius :=
      X.norm_tube_lt i _ (by rw [hv]; norm_num)
    have hd := ((X.contDiffAt_tubeRadius i (q := (s, v)) (by rw [hv]; norm_num)
      (norm_ne_zero_iff.1 (by rw [hv]; norm_num))).differentiableAt
      (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hvel (by rw [hΘ.zero])
    obtain ⟨η, hη, hsgn⟩ := exists_sign_of_hasDerivAt hd (by
      rw [map_smul, smul_eq_mul]
      exact mul_pos hμ (h.tubeRadius_rises i s hv hP hQ))
    obtain ⟨η', hη', hin⟩ := Metric.mem_nhds_iff.1 (hc.preimage_mem_nhds
      ((isOpen_lt continuous_fst.norm continuous_const).mem_nhds (by rwa [hΘ.zero] :
        ‖(Θ 0 (X.tube i (s, v))).1‖ < X.radius)))
    refine Or.inr (Or.inl ⟨h1.symm, min η η', lt_min hη hη', fun t ht => ?_⟩)
    obtain ⟨s1, s2⟩ := hsgn t ⟨ht.1, ht.2.trans_le (min_le_left _ _)⟩
    simp only [Function.comp_apply, hΘ.zero, ← h1] at s1 s2
    refine ⟨X.mem_liftedSide_iff.2 ⟨le_of_lt (hin ?_), s1.le⟩, fun hno => ?_⟩
    · rw [mem_ball, dist_zero_right, norm_of_nonneg ht.1.le]
      exact ht.2.trans_le (min_le_right _ _)
    · exact s2.not_ge (X.mem_liftedSide_iff.1 hno).2
  rcases hr.eq_or_lt with h2 | h2
  · obtain ⟨z, t₀⟩ := p
    have hz : z ≠ 0 := fun e => by simp [e] at h2; linarith [X.radius_pos]
    have hd := (((contDiffAt_norm ℝ (n := ∞) hz).comp ((z, t₀) : ℂ × ℝ)
      contDiffAt_fst).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hvel
      (by rw [hΘ.zero])
    obtain ⟨η, hη, hsgn⟩ := exists_sign_of_hasDerivAt hd (by
      rw [map_smul, smul_eq_mul]
      exact mul_pos hμ (h.norm_rises hn t₀ h2 hP hQ))
    have hnt : ((z, t₀) : ℂ × ℝ) ∉ X.tubes 1 := fun hmem => by
      obtain ⟨i, q, hq, he⟩ := mem_iUnion.1 hmem
      rw [← he, X.tubeRadius_tube i (lt_of_le_of_lt hq one_lt_two)] at h1
      exact h1.not_ge hq
    obtain ⟨η', hη', hin⟩ := Metric.mem_nhds_iff.1 (hc.preimage_mem_nhds
      ((X.isClosed_tubes 1).isOpen_compl.mem_nhds (by rwa [hΘ.zero])))
    refine Or.inr (Or.inr ⟨h2, min η η', lt_min hη hη', fun t ht => ?_⟩)
    obtain ⟨s1, s2⟩ := hsgn t ⟨ht.1, ht.2.trans_le (min_le_left _ _)⟩
    simp only [Function.comp_apply, hΘ.zero] at s1 s2
    rw [h2] at s1 s2
    refine ⟨fun hno => (lt_of_lt_of_le s1 hno.1).false, s2.le, fun i q hq he => ?_⟩
    exact hin (show -t ∈ ball (0 : ℝ) η' by
        rw [mem_ball, dist_zero_right, norm_neg, norm_of_nonneg ht.1.le]
        exact ht.2.trans_le (min_le_right _ _))
      (mem_iUnion.2 ⟨i, q, le_of_lt hq, he⟩)
  exact Or.inl ⟨X.liftedSide_mem_nhds h2 h1, h2, h1⟩

/-- **From a crossing on a tube the orbit runs to the wall.** -/
theorem exists_orbit_wall (hΘ : X.IsCrossingFlow φ ψ (X.crossingPart φ ψ G c) Θ)
    (h : X.IsStraightPair φ ψ k 1) (hG : X.IsLevelMap φ ψ k w G) (hw : IsWindow w) (hn : 0 < n)
    {p : ℂ × ℝ} (hp : p ∈ X.crossingPart φ ψ G c) (hρ : X.tubeRadius p = 1) :
    ∃ T > (0 : ℝ), ‖(Θ T p).1‖ = X.radius ∧
      (∀ t ∈ Icc (0 : ℝ) T, Θ t p ∈ X.crossingPart φ ψ G c) ∧
      ∀ t ∈ Ioo (0 : ℝ) T, ‖(Θ t p).1‖ < X.radius ∧ 1 < X.tubeRadius (Θ t p) := by
  have hedge := fun {q} hq => edge_cases h hn hΘ (p := q) hq
  have hin : EntersAt Θ X.liftedSide p := by
    rcases hedge hp with ⟨-, -, e⟩ | ⟨-, e⟩ | ⟨e, -⟩
    · exact absurd hρ e.ne'
    · exact e
    · obtain ⟨i, q, hq, he⟩ := X.exists_of_tubeRadius_lt (hρ ▸ one_lt_two)
      rw [hρ] at hq
      have := X.norm_tube_lt i q (by rw [hq]; norm_num)
      rw [he, e] at this
      exact absurd this (lt_irrefl _)
  obtain ⟨T, hT, hlv, hK, hint⟩ := exists_exit (Θ := Θ)
    (fun q => (hΘ.contDiff_orbit q).continuous) hΘ.zero hΘ.add X.isClosed_liftedSide
    (hG.isCompact_crossingPart h.pos h.isCrossing.left.contMDiff h.isCrossing.right.contMDiff c)
    (fun q hq => hq.1)
    (fun q hq T hT hall => hΘ.mem_crossingPart hG hw hq ⟨le_rfl, hT⟩ hall T ⟨hT, le_rfl⟩)
    (fun q hq => exists_segment h hq hΘ)
    (fun q hq => (hedge hq).imp (fun e => e.1) (Or.imp (fun e => e.2) fun e => e.2))
    hp hin
  have hcont := fun q => (hΘ.contDiff_orbit q).continuous
  refine ⟨T, hT, ?_, hK, fun t ht => ?_⟩
  · rcases hedge (hK T (right_mem_Icc.2 hT.le)) with ⟨e, -, -⟩ | ⟨-, e⟩ | ⟨e, -⟩
    · exact absurd e (notMem_nhds_of_entersAt_or_leavesAt (hcont _) (hΘ.zero _) (Or.inr hlv))
    · exact absurd hlv (not_leavesAt_of_entersAt e)
    · exact e
  · rcases hedge (hK t (Ioo_subset_Icc_self ht)) with ⟨-, e1, e2⟩ | ⟨-, e⟩ | ⟨-, e⟩
    · exact ⟨e1, e2⟩
    · exact absurd (hint t ht)
        (notMem_nhds_of_entersAt_or_leavesAt (hcont _) (hΘ.zero _) (Or.inl e))
    · exact absurd (hint t ht)
        (notMem_nhds_of_entersAt_or_leavesAt (hcont _) (hΘ.zero _) (Or.inr e))

/-- **From a crossing on the wall the orbit runs back to a tube.** -/
theorem exists_orbit_tube (hΘ : X.IsCrossingFlow φ ψ (X.crossingPart φ ψ G c) Θ)
    (h : X.IsStraightPair φ ψ k 1) (hG : X.IsLevelMap φ ψ k w G) (hw : IsWindow w) (hn : 0 < n)
    {p : ℂ × ℝ} (hp : p ∈ X.crossingPart φ ψ G c) (hr : ‖p.1‖ = X.radius) :
    ∃ T > (0 : ℝ), X.tubeRadius (Θ (-T) p) = 1 ∧
      ∀ t ∈ Icc (0 : ℝ) T, Θ (-t) p ∈ X.crossingPart φ ψ G c := by
  have hedge := fun {q} hq => edge_cases h hn hΘ (p := q) hq
  set Ψ : ℝ → ℂ × ℝ → ℂ × ℝ := fun t q => Θ (-t) q
  have hswap : ∀ {q}, (EntersAt Θ X.liftedSide q → LeavesAt Ψ X.liftedSide q) ∧
      (LeavesAt Θ X.liftedSide q → EntersAt Ψ X.liftedSide q) := fun {q} =>
    ⟨fun ⟨η, hη, e⟩ => ⟨η, hη, fun t ht => ⟨(e t ht).2, by simpa [Ψ] using (e t ht).1⟩⟩,
      fun ⟨η, hη, e⟩ => ⟨η, hη, fun t ht => ⟨(e t ht).2, by simpa [Ψ] using (e t ht).1⟩⟩⟩
  have hin : EntersAt Ψ X.liftedSide p := by
    rcases hedge hp with ⟨-, e, -⟩ | ⟨e, -⟩ | ⟨-, e⟩
    · exact absurd hr e.ne
    · obtain ⟨i, q, hq, he⟩ := X.exists_of_tubeRadius_lt (e ▸ one_lt_two)
      rw [e] at hq
      have := X.norm_tube_lt i q (by rw [hq]; norm_num)
      rw [he, hr] at this
      exact absurd this (lt_irrefl _)
    · exact hswap.2 e
  obtain ⟨T, hT, hlv, hK, -⟩ := exists_exit (Θ := Ψ)
    (fun q => (hΘ.contDiff_orbit q).continuous.comp continuous_neg) (fun q => by simp [Ψ, hΘ.zero])
    (fun s t q => by simp only [Ψ, neg_add, hΘ.add]) X.isClosed_liftedSide
    (hG.isCompact_crossingPart h.pos h.isCrossing.left.contMDiff h.isCrossing.right.contMDiff c)
    (fun q hq => hq.1)
    (fun q hq T hT hall => hΘ.mem_crossingPart hG hw hq (a := -T) (b := 0)
      ⟨neg_nonpos.2 hT, le_rfl⟩ (fun t ht => by
        simpa [Ψ] using hall (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩) (-T)
      ⟨le_rfl, neg_nonpos.2 hT⟩)
    (fun q hq => (exists_segment h hq hΘ).imp fun O hO => ⟨hO.1, fun y hy hyO => by
      obtain ⟨τ, hτ, e⟩ := hO.2 y hy hyO
      exact ⟨-τ, ⟨by linarith [hτ.2], by linarith [hτ.1]⟩, by simpa [Ψ] using e⟩⟩)
    (fun q hq => (hedge hq).imp (fun e => e.1) fun e => e.elim (fun e => Or.inr (hswap.1 e.2))
      fun e => Or.inl (hswap.2 e.2))
    hp hin
  refine ⟨T, hT, ?_, hK⟩
  rcases hedge (hK T (right_mem_Icc.2 hT.le)) with ⟨e, -, -⟩ | ⟨e, -⟩ | ⟨-, e⟩
  · exact absurd e (notMem_nhds_of_entersAt_or_leavesAt
      ((hΘ.contDiff_orbit _).continuous.comp continuous_neg) (by simp [Ψ, hΘ.zero]) (Or.inr hlv))
  · exact e
  · exact absurd hlv (not_leavesAt_of_entersAt (hswap.2 e))

end IsCrossingFlow

end LiftedExterior

end GrigsbyNi

end FloerLinks

end
