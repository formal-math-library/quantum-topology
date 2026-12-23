/-
The values of selected domains beyond the descent of a twisted curve.
-/
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.FractionalPositive
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.TwistedPassages

/-!
# The radius of the longitude across the descent

In the descent of the second curve of a twisted system the strands `[0, q (a + 1))` cross the
radius of the longitude below the middle and the strands `[q (a + 1), q m)` above it, once each.
A selected domain of the strand `j` jumps there by one at the strands of its residue between its
point and the middle and by nothing at the others.  So beyond the half band below, it has its
value at `w` less the turns `a - ⌊j / q⌋` that are missed, and above, its value at `z` less those
in excess.

## Main results

* `KnotFloer.SurgeryFormula.crossCount_window`: the passages of a short path in a window.
* `KnotFloer.SurgeryFormula.IsTwistedSystem.exists_radius_height`: the crossings of the radius.
* `KnotFloer.SurgeryFormula.IsTwistedSystem.far_values`: the values beyond the half band.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Function HeegaardFloer HeegaardFloer.CurveFamily Manifold3 Manifold3.TunnelFilling
  FloerAnalysis FloerAnalysis.Surgery FurtherProofs.RationalSurgery.FloerAnalysis.Surgery
  FloerAnalysis.Diag

noncomputable section

namespace FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

open _root_.KnotFloer.SurgeryFormula
open FurtherProofs.RationalSurgery

/-- The quotient of a number next to an integer. -/
theorem floor_div_near {q : ℕ} (hq : 0 < q) (d : ℤ) {x : ℝ} (hx : |x| < 1) :
    ⌊((d : ℝ) + x) / q⌋ = d / q - if x < 0 ∧ (q : ℤ) ∣ d then 1 else 0 := by
  obtain ⟨h1, h2⟩ := abs_lt.1 hx
  have hqz : (0 : ℤ) < q := by exact_mod_cast hq
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq
  have e : (d : ℝ) = q * (d / (q : ℤ) : ℤ) + (d % (q : ℤ) : ℤ) := by
    exact_mod_cast (Int.mul_ediv_add_emod d q).symm
  have hr0 : (0 : ℝ) ≤ (d % (q : ℤ) : ℤ) := by exact_mod_cast Int.emod_nonneg d hqz.ne'
  have hr1 : ((d % (q : ℤ) : ℤ) : ℝ) + 1 ≤ q := by exact_mod_cast Int.emod_lt_of_pos d hqz
  rw [Int.floor_eq_iff, le_div_iff₀ hqr, div_lt_iff₀ hqr]
  split_ifs with h
  · have hz : ((d % (q : ℤ) : ℤ) : ℝ) = 0 := by exact_mod_cast Int.emod_eq_zero_of_dvd h.2
    push_cast
    constructor <;> nlinarith [h.1]
  · have hx0 : 0 ≤ ((d % (q : ℤ) : ℤ) : ℝ) + x := by
      by_cases hd : (q : ℤ) ∣ d
      · linarith [not_lt.1 fun hn => h ⟨hn, hd⟩]
      · have : (1 : ℝ) ≤ (d % (q : ℤ) : ℤ) := by
          exact_mod_cast (Int.emod_nonneg d hqz.ne').lt_of_ne fun e =>
            hd (Int.dvd_of_emod_eq_zero e.symm)
        linarith
    push_cast
    constructor <;> nlinarith

/-- **The passages of a short path in a window**, from its middle to the height `θ`, at the height
`u` of the window `W`. -/
theorem crossCount_window {a₀ δ₀ u θ : ℝ} {q : ℕ} (hq : 0 < q) (hδ : 0 < δ₀) (hδ1 : δ₀ ≤ 1)
    (hu : |u| ≤ 3 / 4) (hθ : |θ| ≤ 3 / 4) (W w : ℤ) :
    crossCount ((a₀ + W * (2 * π) - δ₀ * u) / q) ((a₀ + w * (2 * π)) / q)
        ((a₀ + w * (2 * π) - δ₀ * θ) / q) =
      if (q : ℤ) ∣ w - W then (if u < 0 then 1 else 0) - (if u < θ then 1 else 0) else 0 := by
  have hπ := Real.two_pi_pos
  obtain ⟨hu1, hu2⟩ := abs_le.1 hu
  obtain ⟨hθ1, hθ2⟩ := abs_le.1 hθ
  have hnear : ∀ r : ℝ, |r| ≤ 3 / 2 → |δ₀ * r / (2 * π)| < 1 := fun r hr => by
    rw [abs_div, abs_of_pos hπ, div_lt_one hπ, abs_mul, abs_of_pos hδ]
    nlinarith [abs_nonneg r, Real.pi_gt_three]
  have e1 : (((a₀ + w * (2 * π) - δ₀ * θ) / q) - (a₀ + W * (2 * π) - δ₀ * u) / q) / (2 * π) =
      (((w - W : ℤ) : ℝ) + δ₀ * (u - θ) / (2 * π)) / q := by
    push_cast; field_simp; ring
  have e2 : (((a₀ + w * (2 * π)) / q) - (a₀ + W * (2 * π) - δ₀ * u) / q) / (2 * π) =
      (((w - W : ℤ) : ℝ) + δ₀ * u / (2 * π)) / q := by
    push_cast; field_simp; ring
  have hs : ∀ r : ℝ, δ₀ * r / (2 * π) < 0 ↔ r < 0 := fun r => by
    rw [div_lt_iff₀ hπ, zero_mul]
    exact ⟨fun h => by nlinarith, fun h => by nlinarith⟩
  rw [crossCount, e1, e2, floor_div_near hq _ (hnear _ (abs_le.2 ⟨by linarith, by linarith⟩)),
    floor_div_near hq _ (hnear _ (abs_le.2 ⟨by linarith, by linarith⟩))]
  simp only [hs, sub_neg]
  by_cases hd : (q : ℤ) ∣ w - W
  · simp only [hd, and_true, if_true]
    ring
  · simp [hd]

/-- Two strands are in one window up to whole turns exactly when they have one residue. -/
theorem dvd_strandWindow_sub_iff {q : ℕ} {N : ℤ} (h : IsCoprime (q : ℤ) N) (i j : ℤ) :
    (q : ℤ) ∣ strandWindow q N i - strandWindow q N j ↔ (q : ℤ) ∣ i - j := by
  have hi := strandWindow_spec h i
  have hj := strandWindow_spec h j
  constructor
  · rintro ⟨k, hk⟩
    exact ⟨N * k + strandTurns q N i - strandTurns q N j, by linear_combination N * hk - hi + hj⟩
  · rintro ⟨k, hk⟩
    exact h.dvd_of_dvd_mul_left
      ⟨k - strandTurns q N i + strandTurns q N j, by linear_combination hk + hi - hj⟩

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace E3 Y] {K : Knot.Link (𝓡 3) Y 1}
  {t₀ : ℕ} {T : Knot.Tube K} {φT : Fin t₀ → E3 → Y} {S : Type} [TopologicalSpace S]
  [ChartedSpace ℂ S] {ι : S → Y} {F : WindingFrame S (t₀ + 1)} {a₀ δ₀ : ℝ}
  {σ : ℝ × ℝ → ℝ} {q : ℕ} {n : ℤ} {m a : ℕ} {ε b c η φ : ℝ} {γ δ : Circle → S}
  (D : IsTwistedSystem T φT ι F a₀ δ₀ σ q n m a ε b c η φ γ δ)

/-- Below the zone of the turns the second curve crosses the radius where the descent takes the
height of the slot above it. -/
theorem twistLevel_eq_radius_iff (l : ℤ) {u : ℝ} (hu : u ≤ 5 / 8) :
    twistLevel q n m a ε (b + c) l u = F.s₀ ↔
      twistDescent m a u = b + c + slotLevel q ε l - F.s₀ := by
  rw [twistLevel, turnLevel_of_le hu]
  constructor <;> intro h <;> linarith

namespace IsTwistedSystem

include D

/-- The height above the radius of the longitude of a slot of the second curve. -/
theorem slot_sub_radius (r : ℤ) :
    ∃ e ∈ Ioo 0 π, b + c + slotLevel q ε r - F.s₀ = (r / q : ℤ) * (2 * π) + e := by
  obtain ⟨h1, h2⟩ := slotLevel_mem D.first.strands.pos D.width_pos r
  exact ⟨b + c + slotLevel q ε r - F.s₀ - (r / q : ℤ) * (2 * π),
    ⟨by linarith [D.radius_lt], by linarith [D.lt_half, D.neg]⟩, by ring⟩

/-- **A crossing of the radius** is in the descent, on a strand below `q m`, below the middle for
the strands below `q (a + 1)` and above it for the others. -/
theorem radius_side {l : ℤ} {u : ℝ} (hu : u ≤ 5 / 8)
    (h : twistLevel q n m a ε (b + c) l u = F.s₀) :
    0 ≤ l ∧ l < q * m ∧ (l < q * (a + 1) → u ∈ Ioo (-(1 / 2) : ℝ) (-(1 / 4))) ∧
      (q * (a + 1) ≤ l → u ∈ Ioo (1 / 4 : ℝ) (1 / 2)) := by
  rw [twistLevel_eq_radius_iff l hu] at h
  obtain ⟨e, ⟨he0, he1⟩, heq⟩ := D.slot_sub_radius l
  rw [heq] at h
  have hπ := Real.pi_pos
  have hqz : (0 : ℤ) < q := by exact_mod_cast D.first.strands.pos
  have hl : -(1 / 2) < u := not_le.1 fun h' => by
    rw [twistDescent_of_le h'] at h
    have hlo : (-1 : ℝ) < (l / q : ℤ) := by nlinarith
    have hhi : ((l / q : ℤ) : ℝ) < 0 := by nlinarith
    have : -1 < l / (q : ℤ) := by exact_mod_cast hlo
    have : l / (q : ℤ) < 0 := by exact_mod_cast hhi
    omega
  have hr : u < 1 / 2 := not_le.1 fun h' => by
    rw [twistDescent_of_ge h'] at h
    have hlo : ((m : ℤ) : ℝ) - 1 < (l / q : ℤ) := by push_cast; nlinarith
    have hhi : ((l / q : ℤ) : ℝ) < ((m : ℤ) : ℝ) := by push_cast; nlinarith
    have : (m : ℤ) - 1 < l / (q : ℤ) := by exact_mod_cast hlo
    have : l / (q : ℤ) < m := by exact_mod_cast hhi
    omega
  have hmono := monotone_twistDescent D.turns_lt
  have h0 : 0 ≤ twistDescent m a u := by
    rw [← twistDescent_of_le (m := m) (a := a) (le_refl (-(1 / 2) : ℝ))]
    exact hmono hl.le
  have hm : twistDescent m a u ≤ m * (2 * π) := by
    rw [← twistDescent_of_ge (m := m) (a := a) (le_refl (1 / 2 : ℝ))]
    exact hmono hr.le
  have hk0 : (-1 : ℝ) < (l / q : ℤ) := by nlinarith
  have hk1 : ((l / q : ℤ) : ℝ) < ((m : ℤ) : ℝ) := by push_cast; nlinarith
  have hk0' : -1 < l / (q : ℤ) := by exact_mod_cast hk0
  have hk1' : l / (q : ℤ) < m := by exact_mod_cast hk1
  have hv : (l / q : ℤ) * (2 * π) + e ∈ Ioo 0 ((m : ℝ) * (2 * π)) := by
    have h1 : (0 : ℝ) ≤ (l / q : ℤ) := by exact_mod_cast (by omega : 0 ≤ l / (q : ℤ))
    have h2 : ((l / q : ℤ) : ℝ) + 1 ≤ m := by exact_mod_cast hk1'
    constructor <;> nlinarith
  obtain ⟨hlow, hhigh⟩ := twistDescent_side D.turns_lt hv h
  refine ⟨?_, ?_, fun hla => hlow ?_, fun hla => hhigh ?_⟩
  · by_contra! hneg
    have := Int.ediv_neg_of_neg_of_pos hneg hqz
    omega
  · by_contra! hge
    have := Int.le_ediv_of_mul_le hqz (show (m : ℤ) * q ≤ l by linarith)
    omega
  · have : ((l / q : ℤ) : ℝ) ≤ a := by
      exact_mod_cast Int.lt_add_one_iff.1
        ((Int.ediv_lt_iff_lt_mul hqz).2 (show l < ((a : ℤ) + 1) * q by linarith))
    nlinarith
  · have : (a : ℝ) + 1 ≤ (l / q : ℤ) := by
      exact_mod_cast Int.le_ediv_of_mul_le hqz (show ((a : ℤ) + 1) * q ≤ l by linarith)
    nlinarith

/-- **Every strand of the descent crosses the radius.** -/
theorem exists_radius_height {l : ℤ} (h0 : 0 ≤ l) (h1 : l < q * m) :
    ∃ u ∈ Ioo (-(1 / 2) : ℝ) (1 / 2), twistLevel q n m a ε (b + c) l u = F.s₀ := by
  obtain ⟨e, ⟨he0, he1⟩, heq⟩ := D.slot_sub_radius l
  have hqz : (0 : ℤ) < q := by exact_mod_cast D.first.strands.pos
  have hk0 : (0 : ℝ) ≤ (l / q : ℤ) := by exact_mod_cast Int.ediv_nonneg h0 hqz.le
  have hk1 : ((l / q : ℤ) : ℝ) + 1 ≤ m := by
    exact_mod_cast (Int.ediv_lt_iff_lt_mul hqz).2 (show l < (m : ℤ) * q by linarith)
  have hI := intermediate_value_Ioo (show (-(1 / 2) : ℝ) ≤ 1 / 2 by norm_num)
    (contDiff_twistDescent (m := m) (a := a)).continuous.continuousOn
  rw [twistDescent_of_le le_rfl, twistDescent_of_ge le_rfl] at hI
  obtain ⟨u, hu, he⟩ := hI (show (l / q : ℤ) * (2 * π) + e ∈ Ioo 0 ((m : ℝ) * (2 * π)) by
    constructor <;> nlinarith [Real.pi_pos])
  exact ⟨u, hu, (twistLevel_eq_radius_iff l (by linarith [hu.2])).2 (he.trans heq.symm)⟩

variable [RiemannSurface S] {x₀ : ℝ}
  (hx₀ : x₀ ∈ Ioo (a₀ + δ₀ * (3 / 4)) (a₀ + 2 * π - δ₀ * (3 / 4)))
  {ρ : Fin (t₀ + 1) → Circle} {j : ℤ} {θ : ℝ} {v : SymmetricProductSpace S (t₀ + 1)}
  {f : S → ℤ}
  (h : IsSelectedDomain F a₀ δ₀ q (n + q * m) (twistLevel q n m a ε (b + c)) δ a x₀ ρ j θ v f)

include hx₀ h

/-- Between two heights of the radius the change is the sum of the jumps at the strands of the
residue. -/
theorem radius_sub_eq_residue {A B : ℝ} (hAB : A ≤ B) (hA : -(3 / 4) ≤ A) (hB : B ≤ 5 / 8)
    (h0 : (0 : ℝ) ∉ Icc A B) {s : Finset ℤ}
    (hs : ∀ l : ℤ, l ∈ s ↔ ∃ u ∈ Icc A B, twistLevel q n m a ε (b + c) l u = F.s₀)
    (hA' : ∀ l : ℤ, twistLevel q n m a ε (b + c) l A ≠ F.s₀)
    (hB' : ∀ l : ℤ, twistLevel q n m a ε (b + c) l B ≠ F.s₀) :
    f (F.band F.μ (F.s₀, B)) - f (F.band F.μ (F.s₀, A)) =
      ∑ l ∈ s, if l % q = j % q then
        (if l < q * (a + 1) then (1 : ℤ) else 0) - (if l / q ≤ j / q then 1 else 0) else 0 := by
  classical
  have hq := D.second.strands.pos
  have hqz : (0 : ℤ) < q := by exact_mod_cast hq
  have hfam := D.second.isCurveFamily_family
  obtain ⟨y, -, -, hd⟩ := h.domain
  have hside := fun (l : ℤ) u (hu : u ∈ Icc A B) (he : twistLevel q n m a ε (b + c) l u = F.s₀) =>
    D.radius_side (hu.2.trans hB) he
  choose! U hUI hUe using fun l (hl : l ∈ s) => (hs l).1 hl
  have hUinj : Set.InjOn U s := fun l hl l' hl' e => by
    have e' := hUe l hl
    rw [e] at e'
    exact (D.second.strands.strictMono _).injective (e'.trans (hUe l' hl').symm)
  have habs : ∀ u ∈ Icc A B, |u| ≤ 3 / 4 := fun u hu =>
    abs_le.2 ⟨hA.trans hu.1, hu.2.trans (hB.trans (by norm_num))⟩
  set C : Set S := circleSet F.lower ∪ circleSet (fractionalFamily F δ) ∪ circleSet F.core with hCd
  have hset : (univ \ (circleSet F.lower ∪ circleSet (fractionalFamily F δ))) \ circleSet F.core =
      Cᶜ := by
    rw [hCd, sdiff_sdiff, compl_eq_univ_sdiff]
  have hClo : IsClosed (circleSet F.lower) := DomainBoundary.isClosed_curves F.isCurveFamily_lower
  have hCco : IsClosed (circleSet F.core) := DomainBoundary.isClosed_curves F.isCurveFamily_core
  have hC : IsClosed C := (hClo.union (DomainBoundary.isClosed_curves hfam)).union hCco
  have hconst : ∀ u ∈ Cᶜ, ∀ w ∈ connectedComponentIn Cᶜ u, f w = f u :=
    fun u hu w hw => hd.const u (hset ▸ hu) w (hset ▸ hw)
  have hnot : ∀ u ∈ Icc A B, F.band F.μ (F.s₀, u) ∉ circleSet F.lower ∪ circleSet F.core :=
    fun u hu => not_or.2 ⟨F.notMem_lower ((habs u hu).trans_lt (by norm_num)),
      F.notMem_core ((habs u hu).trans_lt (by norm_num)) fun e => h0 (e ▸ hu)⟩
  have hmem : ∀ u ∈ Icc A B, F.band F.μ (F.s₀, u) ∈ circleSet (fractionalFamily F δ) →
      ∃ l ∈ s, U l = u := fun u hu hu' => by
    obtain ⟨i, z, hz⟩ := mem_iUnion.1 hu'
    rcases eq_or_ne i F.μ with rfl | hi
    · rw [fractionalFamily_self] at hz
      obtain ⟨l, hl⟩ := (D.second.curve.band_mem_middle_iff D.second.strands D.second.frame
        D.second.injective (habs u hu)).1 ⟨z, hz⟩
      have hls : l ∈ s := (hs l).2 ⟨u, hu, hl.symm⟩
      refine ⟨l, hls, ?_⟩
      obtain ⟨-, -, hlow, hhigh⟩ := hside l u hu hl.symm
      obtain ⟨-, -, hlow', hhigh'⟩ := hside l (U l) (hUI l hls) (hUe l hls)
      have hd1 := (twistLevel_eq_radius_iff l (hu.2.trans hB)).1 hl.symm
      have hd2 := (twistLevel_eq_radius_iff l ((hUI l hls).2.trans hB)).1 (hUe l hls)
      have hder : ∀ w, w ∈ Ioo (-(1 / 2) : ℝ) (-(1 / 4)) ∪ Ioo (1 / 4 : ℝ) (1 / 2) →
          0 < deriv (twistDescent m a) w := fun w hw => deriv_twistDescent_pos D.turns_lt hw
      rcases lt_or_ge l (q * ((a : ℤ) + 1)) with h' | h'
      · exact (strictMonoOn_of_deriv_pos (convex_Ioo _ _)
          contDiff_twistDescent.continuous.continuousOn fun w hw =>
            hder w (Or.inl (by simpa using hw))).injOn (hlow' h') (hlow h') (hd2.trans hd1.symm)
      · exact (strictMonoOn_of_deriv_pos (convex_Ioo _ _)
          contDiff_twistDescent.continuous.continuousOn fun w hw =>
            hder w (Or.inr (by simpa using hw))).injOn (hhigh' h') (hhigh h') (hd2.trans hd1.symm)
    · obtain ⟨p, rfl⟩ := Circle.exp_surjective z
      rw [fractionalFamily_exp δ hi] at hz
      exact absurd (F.band_disjoint i F.μ _ _ ((translateHeight_spec.2.2 p).trans_lt (by norm_num))
        ((habs u hu).trans_lt (by norm_num)) hz) hi
  -- the jump at a crossing
  set J : ℤ → ℤ := fun l => if l % q = j % q then
    (if l < q * (a + 1) then (1 : ℤ) else 0) - (if l / q ≤ j / q then 1 else 0) else 0
  set J' : ℝ → ℤ := fun e => if he : ∃ l ∈ s, U l = e then J he.choose else 0
  have hJ' : ∀ l ∈ s, J' (U l) = J l := fun l hl => by
    have he : ∃ l' ∈ s, U l' = U l := ⟨l, hl, rfl⟩
    simp only [J', dif_pos he, hUinj he.choose_spec.1 hl he.choose_spec.2]
  have hend : ∀ l ∈ s, U l ∈ Ioo A B := fun l hl =>
    ⟨(hUI l hl).1.lt_of_ne fun e => hA' l (e ▸ hUe l hl),
      (hUI l hl).2.lt_of_ne fun e => hB' l (e ▸ hUe l hl)⟩
  have key := sub_eq_sum_jumps (f := fun u => f (F.band F.μ (F.s₀, u))) (J := J') (s.image U) hAB
    (fun e he => by
      obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 he
      exact hend l hl)
    (fun u w hu huw hw he => by
      set P : ℝ → S := fun r => F.band F.μ (F.s₀, r)
      have hsub : P '' Icc u w ⊆ Cᶜ := by
        rintro _ ⟨r, hr, rfl⟩ hrC
        have hrI : r ∈ Icc A B := ⟨hu.trans hr.1, hr.2.trans hw⟩
        obtain ⟨hn1, hn2⟩ := not_or.1 (hnot r hrI)
        obtain ⟨l, hl, rfl⟩ := hmem r hrI
          ((hrC.resolve_right hn2).resolve_left hn1)
        exact he _ (Finset.mem_image_of_mem _ hl) hr
      exact hconst _ (hsub (mem_image_of_mem _ (left_mem_Icc.2 huw))) _
        ((isPreconnected_Icc.image P
          ((F.isBand F.μ).contMDiff.continuous.comp (by fun_prop)).continuousOn)
          |>.subset_connectedComponentIn (mem_image_of_mem _ (left_mem_Icc.2 huw)) hsub
            (mem_image_of_mem _ (right_mem_Icc.2 huw))))
    (fun e he => by
      obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 he
      rw [hJ' l hl]
      obtain ⟨hl0, hl1, hlow, hhigh⟩ := hside l _ (hUI l hl) (hUe l hl)
      set u := U l with hu_def
      have hz : u ∈ Ioo (-(1 / 2) : ℝ) (-(1 / 4)) ∪ Ioo (1 / 4 : ℝ) (1 / 2) := by
        rcases lt_or_ge l (q * ((a : ℤ) + 1)) with h' | h'
        exacts [Or.inl (hlow h'), Or.inr (hhigh h')]
      have hu34 : |u| < 3 / 4 := by
        rcases hz with hz | hz <;> exact abs_lt.2 ⟨by linarith [hz.1], by linarith [hz.2]⟩
      have hband : δ (Circle.exp ((a₀ + strandWindow q (n + q * m) l * (2 * π) - δ₀ * u) / q)) =
          F.band F.μ (F.s₀, u) := by
        rw [← strandParam, D.second.apply_strandParam _ hu34.le, hUe l hl]
      have hjump : HasJump f δ
          ((a₀ + strandWindow q (n + q * m) l * (2 * π) - δ₀ * u) / q) (J l) := by
        convert h.hasJump_family D.second hx₀ (hband ▸ hnot u (hUI l hl)) using 1
        rw [crossCount_window hq D.second.frame.pos D.second.frame.le_one hu34.le
          (h.height.trans (by norm_num))]
        simp only [J, dvd_strandWindow_sub_iff D.second.strands.coprime]
        have hres : (q : ℤ) ∣ q * a + j % q - l ↔ l % q = j % q := by
          rw [show (q : ℤ) * a + j % q - l = (j % q - l) + a * q by ring,
            Int.dvd_add_left (Dvd.intro_left _ rfl), ← Int.modEq_iff_dvd, Int.ModEq,
            Int.emod_emod_of_dvd _ dvd_rfl]
        simp only [hres]
        rcases em (l % q = j % q) with hr | hr
        swap; · simp only [hr, if_false]
        simp only [hr, if_true]
        have hside0 : u < 0 ↔ l < q * ((a : ℤ) + 1) :=
          ⟨fun hu0 => not_le.1 fun h' => by linarith [(hhigh h').1],
            fun h' => by linarith [(hlow h').2]⟩
        -- the height is below that of the domain exactly for the strands up to its turns
        have hsideθ : u < θ ↔ l / (q : ℤ) ≤ j / q := by
          have hslot : slotLevel q ε l = slotLevel q ε j + ((l / q - j / q : ℤ) : ℝ) * (2 * π) := by
            rw [← slotLevel_add_mul hq]
            congr 1
            linarith [Int.mul_ediv_add_emod l q, Int.mul_ediv_add_emod j q]
          obtain ⟨p, hp⟩ := h.crossing
          have hx := coreLevel_mem F.s₀ (ρ F.μ)
          have hne : coreLevel F.s₀ (ρ F.μ) ≠ F.s₀ - 2 * π := fun e => by
            have hm := hp F.μ
            rw [← exp_coreLevel F.s₀ (ρ F.μ), e, F.core_exp] at hm
            refine F.notMem_lower (t := 0) (by simp) (mem_iUnion.2 ⟨p F.μ, ?_⟩)
            rwa [← (F.isBand F.μ).periodic_int (-1) F.s₀ 0,
              show F.s₀ + ((-1 : ℤ) : ℝ) * (2 * π) = F.s₀ - 2 * π by push_cast; ring]
          have hθle : θ ≤ 5 / 8 := by linarith [(abs_le.1 h.height).2]
          have hDθ : twistDescent m a θ =
              b + c + slotLevel q ε j - coreLevel F.s₀ (ρ F.μ) := by
            rw [← h.level, twistLevel, turnLevel_of_le hθle]
            ring
          have hDu := (twistLevel_eq_radius_iff l ((hUI l hl).2.trans hB)).1 (hUe l hl)
          have hmono := monotone_twistDescent D.turns_lt
          rw [hslot] at hDu
          constructor <;> intro hlt
          · by_contra! hle
            have := hmono hlt.le
            have hk : ((j / q : ℤ) : ℝ) + 1 ≤ (l / q : ℤ) := by exact_mod_cast hle
            rw [hDθ, hDu] at this
            push_cast at this
            nlinarith [hx.1.lt_of_ne hne.symm, hx.2, Real.pi_pos]
          · by_contra! hge
            have := hmono hge
            have hk : ((l / q : ℤ) : ℝ) ≤ (j / q : ℤ) := by exact_mod_cast hlt
            rw [hDθ, hDu] at this
            push_cast at this
            nlinarith [hx.1.lt_of_ne hne.symm, hx.2, Real.pi_pos]
        simp only [hside0, hsideθ]
      have hloc : ∀ᶠ y in 𝓝 (F.band F.μ (twistLevel q n m a ε (b + c) l u, u)),
          y ∈ C → y ∈ range δ := by
        obtain ⟨V, hV, hpV, hVc⟩ := exists_isOpen_arc hfam F.μ
          ((a₀ + strandWindow q (n + q * m) l * (2 * π) - δ₀ * u) / q) (A := univ) univ_mem
        rw [fractionalFamily_self, hband] at hpV
        rw [hUe l hl]
        filter_upwards [hV.mem_nhds hpV,
          (hClo.union hCco).isOpen_compl.mem_nhds (hnot u (hUI l hl))] with p hpV' hpc hp
        obtain ⟨hp1, hp2⟩ := not_or.1 hpc
        obtain ⟨k, z, rfl⟩ := mem_iUnion.1 ((hp.resolve_right hp2).resolve_left hp1)
        obtain rfl := (hVc k z hpV').1
        exact ⟨z, (congrFun (fractionalFamily_self δ) z).symm⟩
      have hder : deriv (twistLevel q n m a ε (b + c) l) u < 0 := by
        have hev : twistLevel q n m a ε (b + c) l =ᶠ[𝓝 u]
            fun w => b + c + slotLevel q ε l - twistDescent m a w := by
          filter_upwards [Iio_mem_nhds (show u < 5 / 8 by
            rcases hz with hz | hz <;> linarith [hz.2])] with w hw
          rw [twistLevel, turnLevel_of_le (le_of_lt hw)]
        rw [hev.deriv_eq, deriv_const_sub, neg_lt_zero]
        exact deriv_twistDescent_pos D.turns_lt hz
      have := D.second.eventually_sub_eq_dir hfam (fractionalFamily_self δ) hC hconst hu34 hjump
        hloc
        (e := (0, 1)) (by simpa using hder)
      rw [hUe l hl] at this
      simpa using this)
  rw [Finset.sum_image hUinj] at key
  exact key.trans (Finset.sum_congr rfl fun l hl => hJ' l hl)

/-- **The values beyond the half band**: at `w` less the turns missed and at `z` less those in
excess. -/
theorem far_values (hj0 : 0 ≤ j) (hj1 : j < q * m) {g : S → ℤ}
    (hg : WindingFrame.IsOutsideExtension F (fractionalFamily F δ) f g) :
    g (F.band F.μ (F.s₀, -(3 / 4))) = f F.wPoint - max ((a : ℤ) - j / q) 0 ∧
      g (F.band F.μ (F.s₀, 3 / 4)) = f F.zPoint - max (j / q - (a : ℤ)) 0 := by
  classical
  set L := twistLevel q n m a ε (b + c)
  have hq := D.second.strands.pos
  have hqz : (0 : ℤ) < q := by exact_mod_cast hq
  have ham : (a : ℤ) + 1 ≤ m := by exact_mod_cast D.turns_lt
  have hbnd : (q : ℤ) * (a + 1) ≤ q * m := mul_le_mul_of_nonneg_left ham hqz.le
  have hoff : ∀ (u : ℝ) (l : ℤ), u ≤ 5 / 8 →
      (u ≤ -(1 / 2) ∨ |u| ≤ 1 / 4 ∨ 1 / 2 ≤ u) → L l u ≠ F.s₀ := by
    intro u l hu hcase he
    obtain ⟨-, -, hlow, hhigh⟩ := D.radius_side hu he
    rcases lt_or_ge l (q * ((a : ℤ) + 1)) with h' | h'
    · have := hlow h'
      rcases hcase with h1 | h1 | h1
      · linarith [this.1]
      · linarith [this.2, (abs_le.1 h1).1]
      · linarith [this.2]
    · have := hhigh h'
      rcases hcase with h1 | h1 | h1
      · linarith [this.1]
      · linarith [this.1, (abs_le.1 h1).2]
      · linarith [this.2]
  have hlo := D.radius_sub_eq_residue hx₀ h (A := -(3 / 4)) (B := -(1 / 4)) (by norm_num) le_rfl
    (by norm_num) (by norm_num) (s := Finset.Ico 0 (q * ((a : ℤ) + 1)))
    (fun l => by
      constructor
      · intro hl
        rw [Finset.mem_Ico] at hl
        obtain ⟨u, hu, he⟩ := D.exists_radius_height hl.1 (hl.2.trans_le hbnd)
        have := (D.radius_side (by linarith [hu.2]) he).2.2.1 hl.2
        exact ⟨u, ⟨by linarith [this.1], this.2.le⟩, he⟩
      · rintro ⟨u, hu, he⟩
        obtain ⟨h0, -, -, hhigh⟩ := D.radius_side (by linarith [hu.2]) he
        refine Finset.mem_Ico.2 ⟨h0, not_le.1 fun h' => ?_⟩
        linarith [hu.2, (hhigh h').1])
    (fun l => hoff _ l (by norm_num) (Or.inl (by norm_num)))
    (fun l => hoff _ l (by norm_num) (Or.inr (Or.inl (by norm_num))))
  have hhi := D.radius_sub_eq_residue hx₀ h (A := 1 / 4) (B := 9 / 16) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (s := Finset.Ico (q * ((a : ℤ) + 1)) (q * m))
    (fun l => by
      constructor
      · intro hl
        rw [Finset.mem_Ico] at hl
        obtain ⟨u, hu, he⟩ := D.exists_radius_height ((by nlinarith : (0 : ℤ) ≤ _).trans hl.1) hl.2
        have := (D.radius_side (by linarith [hu.2]) he).2.2.2 hl.1
        exact ⟨u, ⟨this.1.le, by linarith [this.2]⟩, he⟩
      · rintro ⟨u, hu, he⟩
        obtain ⟨-, h1, hlow, -⟩ := D.radius_side (by linarith [hu.2]) he
        refine Finset.mem_Ico.2 ⟨not_lt.1 fun h' => ?_, h1⟩
        linarith [hu.1, (hlow h').2])
    (fun l => hoff _ l (by norm_num) (Or.inr (Or.inl (by norm_num))))
    (fun l => hoff _ l (by norm_num) (Or.inr (Or.inr (by norm_num))))
  have hr0 := Int.emod_nonneg j hqz.ne'
  have hr1 := Int.emod_lt_of_pos j hqz
  -- the strands of the residue
  have hres : ∀ lo hi : ℤ, ∀ F' : ℤ → ℤ,
      ∑ l ∈ Finset.Ico ((q : ℤ) * lo) (q * hi), (if l % q = j % q then F' l else 0) =
        ∑ k ∈ Finset.Ico lo hi, F' (k * q + j % q) := fun lo hi F' => by
    rw [← Finset.sum_filter]
    refine (Finset.sum_nbij' (fun k => k * q + j % q) (fun l => l / q) ?_ ?_ ?_ ?_
      fun _ _ => rfl).symm
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_Ico] at hk ⊢
      refine ⟨⟨by nlinarith [hk.1], by nlinarith [hk.2]⟩, ?_⟩
      rw [add_comm, Int.add_mul_emod_self_right, Int.emod_emod_of_dvd _ dvd_rfl]
    · intro l hl
      simp only [Finset.mem_filter, Finset.mem_Ico] at hl ⊢
      exact ⟨Int.le_ediv_of_mul_le hqz (by linarith [hl.1.1]),
        (Int.ediv_lt_iff_lt_mul hqz).2 (by linarith [hl.1.2])⟩
    · intro k _
      rw [add_comm, Int.add_mul_ediv_right _ _ hqz.ne', Int.ediv_eq_zero_of_lt hr0 hr1, zero_add]
    · intro l hl
      simp only [Finset.mem_filter] at hl
      have := Int.mul_ediv_add_emod l q
      linarith [hl.2]
  have hK0 : 0 ≤ j / (q : ℤ) := Int.ediv_nonneg hj0 hqz.le
  have hK1 : j / (q : ℤ) < m := (Int.ediv_lt_iff_lt_mul hqz).2 (by linarith)
  have hdiv : ∀ k : ℤ, (k * q + j % q) / (q : ℤ) = k := fun k => by
    rw [add_comm, Int.add_mul_ediv_right _ _ hqz.ne', Int.ediv_eq_zero_of_lt hr0 hr1, zero_add]
  rw [show Finset.Ico (0 : ℤ) (q * ((a : ℤ) + 1)) = Finset.Ico ((q : ℤ) * 0) (q * (a + 1)) by
    rw [mul_zero], hres] at hlo
  rw [hres] at hhi
  have hlow : ∀ k : ℤ, k ∈ Finset.Ico (0 : ℤ) (a + 1) →
      (if k * q + j % q < q * ((a : ℤ) + 1) then (1 : ℤ) else 0) -
          (if (k * q + j % q) / q ≤ j / q then 1 else 0) = if j / q < k then 1 else 0 := by
    intro k hk
    rw [Finset.mem_Ico] at hk
    rw [if_pos (by nlinarith [hk.2]), hdiv]
    split_ifs <;> omega
  have hhigh : ∀ k : ℤ, k ∈ Finset.Ico ((a : ℤ) + 1) m →
      (if k * q + j % q < q * ((a : ℤ) + 1) then (1 : ℤ) else 0) -
          (if (k * q + j % q) / q ≤ j / q then 1 else 0) = -(if k ≤ j / q then 1 else 0) := by
    intro k hk
    rw [Finset.mem_Ico] at hk
    rw [if_neg (by nlinarith [hk.1]), hdiv]
    ring
  rw [Finset.sum_congr rfl hlow, Finset.sum_boole,
    show (Finset.Ico (0 : ℤ) (a + 1)).filter (fun k => j / (q : ℤ) < k) =
      Finset.Ioc (j / (q : ℤ)) a from Finset.ext fun k => by
        simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_Ioc]; omega, Int.card_Ioc] at hlo
  rw [Finset.sum_congr rfl hhigh, Finset.sum_neg_distrib, Finset.sum_boole,
    show (Finset.Ico ((a : ℤ) + 1) m).filter (fun k => k ≤ j / (q : ℤ)) =
      Finset.Ioc (a : ℤ) (j / (q : ℤ)) from Finset.ext fun k => by
        simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_Ioc]; omega, Int.card_Ioc] at hhi
  simp only [Int.toNat_eq_max] at hlo hhi
  have hregion : ∀ u : ℝ, -(3 / 4) ≤ u → u ≤ 3 / 4 → 1 / 2 < |u| →
      F.band F.μ (F.s₀, u) ∈ (univ \ (circleSet F.lower ∪ circleSet F.core)) \ F.halfBands :=
    fun u h1 h2 h3 => by
      have hu1 : |u| < 1 := (abs_le.2 ⟨h1, h2⟩).trans_lt (by norm_num)
      exact ⟨⟨mem_univ _, not_or.2 ⟨F.notMem_lower hu1,
        F.notMem_core hu1 fun e => by rw [e, abs_zero] at h3; linarith⟩⟩,
        fun hH => by rw [F.band_mem_halfBands_iff hu1] at hH; simp only at hH; linarith⟩
  have hval : ∀ u : ℝ, -(3 / 4) ≤ u → u ≤ 5 / 8 → 1 / 2 < |u| →
      g (F.band F.μ (F.s₀, u)) = f (F.band F.μ (F.s₀, u)) := fun u h1 h2 h3 => by
    have hU := hregion u h1 (by linarith) h3
    refine ((hg.2 _ hU).2.self_of_nhds ⟨⟨mem_univ _, not_or.2 ⟨fun h' => hU.1.2 (Or.inl h'),
      fun h' => ?_⟩⟩, fun h' => hU.1.2 (Or.inr h')⟩).symm
    obtain ⟨i, z, hz⟩ := mem_iUnion.1 h'
    rcases eq_or_ne i F.μ with rfl | hi
    · rw [fractionalFamily_self] at hz
      obtain ⟨l, hl⟩ := (D.second.curve.band_mem_middle_iff D.second.strands D.second.frame
        D.second.injective (abs_le.2 ⟨h1, by linarith⟩)).1 ⟨z, hz⟩
      refine hoff u l h2 ?_ hl.symm
      rcases lt_abs.1 h3 with h' | h'
      exacts [Or.inr (Or.inr h'.le), Or.inl (by linarith)]
    · obtain ⟨p, rfl⟩ := Circle.exp_surjective z
      rw [fractionalFamily_exp δ hi] at hz
      exact hi (F.band_disjoint i F.μ _ _ ((translateHeight_spec.2.2 p).trans_lt (by norm_num))
        (abs_lt.2 ⟨by linarith, by linarith⟩) hz)
  refine ⟨?_, ?_⟩
  · rw [hval _ le_rfl (by norm_num) (by norm_num [abs_of_neg])]
    show f (F.band F.μ (F.s₀, -(3 / 4))) = f (F.band F.μ (F.s₀, -(1 / 4))) - _
    linarith
  · have hseg : (fun u : ℝ => F.band F.μ (F.s₀, u)) '' Icc (9 / 16) (3 / 4) ⊆
        (univ \ (circleSet F.lower ∪ circleSet F.core)) \ F.halfBands := by
      rintro _ ⟨u, hu, rfl⟩
      exact hregion u (by linarith [hu.1]) hu.2
        (by rw [abs_of_pos (by linarith [hu.1])]; linarith [hu.1])
    have hpre := (isPreconnected_Icc (a := (9 / 16 : ℝ)) (b := 3 / 4)).image
      (fun u : ℝ => F.band F.μ (F.s₀, u))
      ((F.isBand F.μ).contMDiff.continuous.comp (by fun_prop)).continuousOn
    rw [hpre.constant (hg.1.mono hseg) (mem_image_of_mem _ (show (3 / 4 : ℝ) ∈ Icc (9 / 16) (3 / 4)
        from ⟨by norm_num, le_rfl⟩))
      (mem_image_of_mem _ (show (9 / 16 : ℝ) ∈ Icc (9 / 16) (3 / 4) from ⟨le_rfl, by norm_num⟩)),
      hval _ (by norm_num) (by norm_num) (by norm_num)]
    show f (F.band F.μ (F.s₀, 9 / 16)) = f (F.band F.μ (F.s₀, 1 / 4)) - _
    linarith

end IsTwistedSystem

end FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

end
