/-
The words of the discs over a thin knot along a braid word in blocks.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.BlockPlaces
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.BuildingArcs
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.BuildingRest
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.BuildingTurns
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.FlatBoundary

/-!
# The words over blocks

A building of discs of the quadric over a thin knot along a braid word in blocks stays between two
slices or goes over half of the circle.  In the first case it has a flat word, as its chords have
nearly the same direction.  In the second case its word consists of the chords of a half turn.

## Main results

* `KnotContact.Thin.Blocks.eventually_words_add`: the words over strands at any height.
* `KnotContact.Thin.Blocks.eventually_words`: the words over blocks.
-/

open Filter Set Braid
open scoped ContDiff Topology

noncomputable section

namespace KnotContact.Thin.Blocks

open Compactness (Chord stripCylinder)

variable {n m : ℕ} {β : Blocks n} {q : ℕ} {i₀ : Fin n} {r z : Fin n → ℝ → ℝ}

theorem HasNumber.of_point (h : IsConfLoop (β.slot β.length) r z) {ε : ℝ} (hε : 0 < ε)
    {T g : ℝ} {s : ZMod (2 * m)} {a : Fin n}
    (hT : point r z ε i₀ T = point r z ε (β.strandAt q s a) (wideAngle s + g)) :
    β.HasNumber q i₀ T s g a := by
  obtain ⟨-, k, hk⟩ := eq_of_point_eq h hε hT
  obtain rfl : T = wideAngle s + g + k * (2 * Real.pi) := by linarith
  rw [point_add h] at hT
  obtain ⟨h1, -⟩ := eq_of_point_eq h hε hT
  exact ⟨k, rfl, h.inj _ _ _ h1.1 h1.2⟩

private theorem joins_of_point (h : IsConfLoop (β.slot β.length) r z) {ε : ℝ} (hε : 0 < ε)
    {K : SpaceKnot} {N : SlicedChord n m → ReebChord K} (hN : IsNaming r z ε (β.strandAt q) N)
    {x : SlicedChord n m} {S E : ℝ} (hS : point r z ε i₀ S = (N x).start.1)
    (hE : point r z ε i₀ E = (N x).start.1 + (N x).length • (N x).start.2) :
    β.Joins q i₀ S E x := by
  have h1 (s : ZMod (2 * m)) : narrowAngle s = wideAngle s + -(Real.pi / (2 * m)) := by
    rw [narrowAngle, wideAngle]
    ring
  have h2 (s : ZMod (2 * m)) : wideAngle s = wideAngle s + 0 := (add_zero _).symm
  have hS := hS.trans (hN.start x)
  have hE := hE.trans (hN.finish x)
  rcases x with ⟨s, p⟩ | ⟨s, p⟩ | ⟨s, i, j⟩ | ⟨s, i, j⟩
  · exact ⟨.of_point h hε (h1 s ▸ hS), .of_point h hε (h1 s ▸ hE)⟩
  · exact ⟨.of_point h hε (h2 s ▸ hS), .of_point h hε (h2 s ▸ hE)⟩
  · exact ⟨.of_point h hε (h1 s ▸ hS), .of_point h hε (h1 (opposite s) ▸ hE)⟩
  · exact ⟨.of_point h hε (h2 s ▸ hS), .of_point h hε (h2 (opposite s) ▸ hE)⟩

/-- The ends of the chords of a thin knot, with any coordinates. -/
theorem eventually_hasEnds (hm0 : 0 < m) (C : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ {r z : Fin n → ℝ → ℝ}, IsTame m C (β.slot β.length) r z →
      ∀ (K : SpaceKnot) (p : Space) (i₀ : Fin n), (∀ a, K 0 a = point r z ε i₀ (n * a)) →
      ∀ N : SlicedChord n m → ReebChord K, IsNaming r z ε (β.strandAt q) N →
      ∀ (S : LinkCoordinates K p) (Θ : (Fin 3 → ℝ) → ℝ), Continuous Θ →
      (∀ v, HasAngle (n * v 0) (Θ v) (torusPoint K S.normal (v 0) (v 1)).2) →
      ∀ F : Chord (conormalCone K) → S.FramedChord,
      (∀ c, (F c).IsOver (stripCylinder (c, false))) →
      ∀ (x : SlicedChord n m) (a a' : Fin 3 → ℤ),
      let v := (F (.ofReebChord (N x))).right + turns a
      let v' := (F (.ofReebChord (N x))).left + turns a'
      β.HasEnds q i₀ r z ε δ N x (n * v 0) (n * v' 0) (Θ v) (Θ v') := by
  filter_upwards [IsSteep.eventually_ends hm0 C hδ, self_mem_nhdsWithin] with ε hends (hε : 0 < ε)
    r z h K p i₀ hK N hN S Θ hΘ hΘ' F hF x a a' v v'
  obtain ⟨φ, hφ, hφ'⟩ := exists_periods S.isSeifertNormal hΘ hΘ'
  have hΘa (w : Fin 3 → ℝ) (b : Fin 3 → ℤ) : (Θ (w + turns b) : Real.Angle) = Θ w := by
    obtain ⟨l, hl⟩ := hφ' (b 0, b 1)
    rw [hφ, hl]
    simp
  obtain ⟨hR, hL⟩ := torusPoint_ends (hF (.ofReebChord (N x)))
  have hw (w : Fin 3 → ℝ) (b : Fin 3 → ℤ) :
      torusPoint K S.normal ((w + turns b) 0) ((w + turns b) 1) =
        torusPoint K S.normal (w 0) (w 1) :=
    (S.isSeifertNormal.torusPoint_eq_iff.2
      ⟨b 0, b 1, by simp [turns]; ring, by simp [turns]; ring⟩).symm
  have hR' := (hw _ a).trans hR
  have hL' := (hw _ a').trans hL
  have hS : point r z ε i₀ (n * v 0) = (N x).start.1 :=
    (hK _).symm.trans (congrArg Prod.fst hR')
  have hE : point r z ε i₀ (n * v' 0) = (N x).start.1 + (N x).length • (N x).start.2 :=
    (hK _).symm.trans (congrArg Prod.fst hL')
  have hj := joins_of_point h.toIsConfLoop hε hN hS hE
  have hn (w : Fin 3 → ℝ) (b : Fin 3 → ℤ) :
      ((n * (w + turns b) 0 : ℝ) : Real.Angle) = (n * w 0 : ℝ) :=
    Real.Angle.angle_eq_iff_two_pi_dvd_sub.2 ⟨n * b 0, by simp [turns]; ring⟩
  have hcoe {a b : ℝ} {l : ℤ} (h : a - b = l * (2 * Real.pi)) : (a : Real.Angle) = b :=
    Real.Angle.angle_eq_iff_two_pi_dvd_sub.2 ⟨l, by rw [h]; ring⟩
  obtain ⟨k, ⟨l, h1⟩, h2⟩ := hends h.toIsSteep K p i₀ hK S Θ hΘ' _ _ (hF (.ofReebChord (N x)))
  refine ⟨hj, hS, hE, ?_, fun hx => ?_, fun hx => ?_⟩
  · have h1 := hΘ' v'
    rwa [hL'] at h1
  · obtain ⟨h3, -, l', h4⟩ | ⟨-, ⟨l', h3⟩, -⟩ := h2
    · exact ⟨h3, by rw [hΘa, hΘa, hcoe h4]⟩
    · have h4 := hj.coe_eq hx
      rw [hn, hn, hcoe h1, hcoe h3, Real.Angle.coe_add, left_eq_add] at h4
      exact absurd h4 Real.Angle.pi_ne_zero
  · obtain ⟨-, ⟨l', h3⟩, -⟩ | ⟨h3, -, ψ, hψ, ⟨l₁, h4⟩, l₂, h5⟩ := h2
    · have h4 := hj.coe_eq_add_pi hm0 hx
      rw [hn, hn, hcoe h1, hcoe h3, left_eq_add] at h4
      exact absurd h4 Real.Angle.pi_ne_zero
    · exact ⟨h3.1, h3.2, ψ, hψ, by rw [hΘa, hcoe h4], by rw [hΘa, hcoe h5]⟩

/-- The strands of blocks at the height `z₀`. -/
theorem exists_strands (n : ℕ) {M : ℕ} (hM : 0 < M) {d : ℝ} (hd : d ∈ Icc (1 / 2) (3 / 2))
    (b z₀ : ℝ) : ∃ D g : ℝ, 0 < g ∧ ∀ η > 0, ∀ᶠ q : ℕ in atTop,
      ∀ (β : Blocks n) (r z : Fin n → ℝ → ℝ), β.length = M →
      r = ripple (M * q) b (b ^ 2) (β.radius d) →
      z = ripple (M * q) b 0 (fun i θ => β.height d i θ + z₀) →
      (∀ i θ, |r i θ| ≤ D ∧ |z i θ| ≤ D) ∧
      (∀ i j θ, i ≠ j → g ≤ |r i θ - r j θ| + |z i θ - z j θ|) ∧
      (∀ i θ θ', |θ - θ'| ≤ Real.pi / (M * q : ℕ) → |r i θ - r i θ'| ≤ η ∧ |z i θ - z i θ'| ≤ η) ∧
      β.HasPlaces q (M * q) r z z₀ D g η ∧
      ∃ B s₀ : ℝ → ℝ, ∀ θ ∈ Icc (Real.pi - 2 * (Real.pi / (M * q : ℕ)))
        (2 * Real.pi + 2 * (Real.pi / (M * q : ℕ))), |B θ| ≤ η ∧ |s₀ θ - 1| ≤ η ∧
        ∀ i, (r i θ + z i θ * Complex.I : ℂ) =
          B θ + s₀ θ * (n ^ 2 - β.slot M i ^ 2 + (z₀ - β.slot M i) * Complex.I) := by
  obtain ⟨D, g, hg, H⟩ := exists_places n hM hd b
  refine ⟨D + |z₀| + 1, g, hg, fun η hη => ?_⟩
  have hwave : ∀ᶠ q : ℕ in atTop, (b ^ 2 + |b| + |b * z₀|) / (M * q : ℕ) ≤ min (η / 4) 1 :=
    ((tendsto_const_div_atTop_nhds_zero_nat _).comp
      (tendsto_id.const_mul_atTop' hM)).eventually_le_const (by positivity)
  filter_upwards [H (η / 2) (half_pos hη), exists_rest n hM hd b 2, hwave]
    with q hq hq' hw β r z hβ hr hz
  subst hβ
  set w : ℝ → ℝ := fun θ => Real.cos (2 * (β.length * q : ℕ) * θ) / (β.length * q : ℕ) with hw'
  obtain ⟨hD, hg', hη', hP⟩ := hq β r (ripple (β.length * q) b 0 (β.height d)) rfl hr rfl
  specialize hq' β r _ rfl hr rfl
  set z' := ripple (β.length * q) b 0 (β.height d) with hz'
  have hzz (i θ) : z i θ = z' i θ + z₀ + b * z₀ * w θ := by
    rw [hz, hz', hw', ripple, ripple]
    ring
  have hwle (θ : ℝ) : |b ^ 2 * w θ| ≤ min (η / 4) 1 ∧ |b * w θ| ≤ min (η / 4) 1 ∧
      |b * z₀ * w θ| ≤ min (η / 4) 1 := by
    have h2 : |w θ| ≤ 1 / (β.length * q : ℕ) := by
      rw [abs_div, Nat.abs_cast]
      gcongr
      exact Real.abs_cos_le_one _
    have h3 := mul_le_mul_of_nonneg_left h2
      (add_nonneg (add_nonneg (sq_nonneg b) (abs_nonneg b)) (abs_nonneg (b * z₀)))
    rw [mul_one_div] at h3
    rw [abs_mul, abs_mul b, abs_mul (b * z₀), abs_sq]
    have h4 := mul_nonneg (sq_nonneg b) (abs_nonneg (w θ))
    have h5 := mul_nonneg (abs_nonneg b) (abs_nonneg (w θ))
    have h6 := mul_nonneg (abs_nonneg (b * z₀)) (abs_nonneg (w θ))
    refine ⟨?_, ?_, ?_⟩ <;> linarith
  have hsub (i j θ) : z i θ - z j θ = z' i θ - z' j θ := by
    rw [hzz, hzz]
    ring
  have hslow (i θ θ') (hθ : |θ - θ'| ≤ Real.pi / (β.length * q : ℕ)) :
      |r i θ - r i θ'| ≤ η ∧ |z i θ - z i θ'| ≤ η := by
    obtain ⟨h1, h2⟩ := hη' i θ θ' hθ
    have h3 := (hwle θ).2.2.trans (min_le_left _ _)
    have h4 := (hwle θ').2.2.trans (min_le_left _ _)
    refine ⟨h1.trans (half_le_self hη.le), ?_⟩
    rw [hzz, hzz]
    rw [abs_le] at h2 h3 h4 ⊢
    constructor <;> linarith
  have hpos (θ) := (hwle θ).2.2.trans (min_le_left _ _)
  have hsub' (i θ) : z i θ - z₀ = z' i θ + b * z₀ * w θ := by
    rw [hzz]
    ring
  refine ⟨fun i θ => ⟨(hD i θ).1.trans (by linarith [abs_nonneg z₀]), ?_⟩, fun i j θ hij => ?_,
    hslow, ⟨fun s => ?_, fun s a ha i => hslow i _ _ ?_⟩, fun θ => b ^ 2 * w θ,
    fun θ => 1 + b * w θ, fun θ hθ => ⟨?_, ?_, fun i => ?_⟩⟩
  · rw [hzz]
    exact (abs_add_three _ _ _).trans
      (add_le_add_three (hD i θ).2 le_rfl ((hwle θ).2.2.trans (min_le_right _ _)))
  · rw [hsub]
    exact hg' i j θ hij
  · obtain ⟨h1, h2⟩ := hP s (wideAngle s) (by simp; positivity)
    refine ⟨fun i => ?_, fun i j hij => ?_, fun i hi => ?_, fun g hg i hi => ?_, fun g hg => ?_⟩
    all_goals simp only [widePlace_re, widePlace_im]
    · refine ⟨(hD _ _).1.trans (by linarith [abs_nonneg z₀]), ?_⟩
      rw [hsub']
      exact (abs_add_le _ _).trans (by
        linarith [(hD (β.strandAt q s i) (wideAngle s)).2, abs_nonneg z₀,
          (hwle (wideAngle s)).2.2.trans (min_le_right _ _)])
    · rw [sub_sub_sub_cancel_right, hsub]
      exact hg' _ _ _ ((β.strandAt q s).injective.ne hij)
    · refine ⟨(h1 i hi).1.trans (half_le_self hη.le), ?_⟩
      rw [hsub', add_right_comm]
      exact (abs_add_le _ _).trans (by linarith [(h1 i hi).2, hpos (wideAngle s)])
    · have h3 := (h2 g hg).1 i hi
      have h4 := abs_le.1 (hpos (wideAngle s))
      rw [hsub']
      exact ⟨by linarith [h3.1], by linarith [h3.2]⟩
    · rw [sub_sub_sub_cancel_right, hsub]
      exact (h2 g hg).2
  · rw [add_sub_cancel_left]
    rw [mul_comm, ← div_div] at ha
    exact ha.trans (half_le_self (by positivity))
  · exact (hwle θ).1.trans ((min_le_left _ _).trans (by linarith))
  · rw [add_sub_cancel_left]
    exact (hwle θ).2.1.trans ((min_le_left _ _).trans (by linarith))
  · have h1 := hq' θ (by push_cast at hθ ⊢; simpa only [mul_div_assoc] using hθ) i
    rw [hzz]
    push_cast at h1 ⊢
    linear_combination h1

/-- The height of the covector of a short chord where the strands rest. -/
private theorem length_mul_height (hm : β.length * q = m) (hm0 : 0 < m)
    (h : IsConfLoop (β.slot β.length) r z) (h1 : β.getD (β.length - 1) none = none) {L : Set Phase}
    {d : Chord L} {ε S E g c z₀ : ℝ} {i j : Fin n}
    (hz : ∀ a, z a (Real.pi + g) = c * (z₀ - β.slot β.length a))
    (hE : β.HasNumber q i₀ E ((m - 1 : ℕ) : ZMod (2 * m)) g i)
    (hS : β.HasNumber q i₀ S ((m - 1 : ℕ) : ZMod (2 * m)) g j)
    (hS' : point r z ε i₀ S = d.start.1)
    (hE' : point r z ε i₀ E = d.start.1 + d.length • d.start.2) :
    d.length * d.start.2 2 = ε * c * (j - i) := by
  have h2 := congrArg (fun v : Space => v 2) ((hE.point_eq h ε).symm.trans hE')
  have h3 := congrArg (fun v : Space => v 2) ((hS.point_eq h ε).symm.trans hS')
  simp only [point, ClosedBraid.cyl, wideAngle_pred hm0, hz, slot_strandAt hm hm0 h1] at h2 h3
  simp at h2 h3
  linear_combination h3 - h2

/-- At rest the middle one of three strands is outside of the line through the two others. -/
private theorem rest_convex (σ : Equiv.Perm (Fin n)) (z₀ : ℝ) {y : Fin n → ℂ}
    (hy : y = fun i => (n ^ 2 - σ i ^ 2 + (z₀ - σ i) * Complex.I : ℂ)) :
    (Function.Injective fun i => (y i).im) ∧ ∀ i j l, (y i).im < (y j).im → (y j).im < (y l).im →
      0 < ((y i - y j) * star (y l - y j)).im := by
  have h1 (i : Fin n) : (y i).re = n ^ 2 - σ i ^ 2 ∧ (y i).im = z₀ - σ i := by
    rw [hy]
    constructor <;> simp [sq]
  refine ⟨fun i j h => ?_, fun i j l h h' => ?_⟩
  · simp only [h1, sub_right_inj, Nat.cast_inj, Fin.val_inj] at h
    exact σ.injective h
  · rw [Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im]
    simp only [Complex.sub_re, Complex.sub_im, h1] at h h' ⊢
    have h2 := mul_pos (mul_pos (sub_pos.2 h) (sub_pos.2 h')) (sub_pos.2 (h.trans h'))
    linarith

/-- **The words over blocks**, at any height `z₀`.  A building of discs of the quadric that joins
short chords, or long ones, has a flat word.  All others go over half of the circle; if the strands
rest there, they have at most one letter, which joins the same two numbers as the long chord. -/
theorem eventually_words_add (n : ℕ) {M : ℕ} (hM : 0 < M) {d : ℝ} (hd : d ∈ Icc (1 / 2) (3 / 2))
    (b z₀ : ℝ) : ∀ᶠ q : ℕ in atTop, ∀ (β : Blocks n) (r z : Fin n → ℝ → ℝ), β.length = M →
      r = ripple (M * q) b (b ^ 2) (β.radius d) →
      z = ripple (M * q) b 0 (fun i θ => β.height d i θ + z₀) →
      IsSliced (M * q) (β.slot M) r z →
      ∀ {k₀ : ℝ → ℝ}, ContDiff ℝ ∞ k₀ → (∀ a, k₀ a ∈ Icc (0 : ℝ) 1) → (∀ a ≤ 4, k₀ a = 1) →
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ (K : SpaceKnot) (p : Space) (i₀ : Fin n),
      (∀ a, K 0 a = point r z ε i₀ (n * a)) →
      ∀ N : SlicedChord n (M * q) → ReebChord K, IsNaming r z ε (β.strandAt q) N →
      ∀ (S : LinkCoordinates K p) (Θ : (Fin 3 → ℝ) → ℝ), Continuous Θ →
      (∀ v, HasAngle (n * v 0) (Θ v) (torusPoint K S.normal (v 0) (v 1)).2) →
      ∀ F : Chord (conormalCone K) → S.FramedChord,
      (∀ c, (F c).IsOver (stripCylinder (c, false))) →
      ∀ (x : SlicedChord n (M * q)) (k : ℕ) (y : Fin k → SlicedChord n (M * q))
        (A : Fin (k + 1) → Fin 3 → ℤ),
      IsBuildingWord (wordClass _) (fun x => (chordLetter x, 1))
        (S.IsDiscClass (quadricStructure fun q => k₀ (‖q‖ ^ 2)) F) (.ofReebChord (N x))
        (arcWord (wordClass _) A fun i => (chordLetter (.ofReebChord (N (y i))), 1)) →
      let total (f : (Fin 3 → ℝ) → ℝ) : ℝ :=
        ∑ j, arcChange f (fun x => (F (.ofReebChord (N x))).left)
          (fun x => (F (.ofReebChord (N x))).right) x y A j
      ((x.IsLong → ∃ i, (y i).IsLong) → total (fun v => n * v 0) = 0 ∧ |total Θ| < 1 ∧
        β.FlatWord q (fun x => (N x).length) x (List.ofFn y)) ∧
      (x.IsLong → (∀ i, ¬ (y i).IsLong) → ∃ σ δ : ℤˣ, total (fun v => n * v 0) = σ * Real.pi ∧
        |total Θ - δ * Real.pi| < 1 ∧ (∀ i, y i ∈ x.halfChords σ) ∧
        (β.getD 0 none = none → β.getD (M - 1) none = none → ∀ i j,
          x = .c (if σ = 1 then 0 else ((M * q : ℕ) : ZMod (2 * (M * q)))) i j →
          k ≤ 1 ∧ (k = 0 → i = j) ∧ ∀ l, ∃ s o, (y l = .a s o ∨ y l = .b s o) ∧ o.1 = (i, j) ∧
            (δ = 1 → i < j) ∧ (δ = -1 → j < i))) := by
  obtain rfl | hn := n.eq_zero_or_pos
  · exact .of_forall fun q β r z _ _ _ _ k₀ _ _ _ => .of_forall fun ε K p i₀ => i₀.elim0
  obtain ⟨D, g, hg, hstrands⟩ := exists_strands n hM hd b z₀
  obtain ⟨τ, hτ, hsmall⟩ := exists_isSmall hn D hg
  obtain ⟨η₁, hη₁, hslow⟩ :=
    exists_margin_of_slow_building n (D := D) hg (κ := τ / 8) (by positivity)
  choose η₂ hη₂ hrest using fun σ : Equiv.Perm (Fin n) => exists_margin_of_rest_building (D := D) hg
    (rest_convex σ z₀ rfl).1 (rest_convex σ z₀ rfl).2
  have hle {a : ℝ} (ha : 0 < a) : ∀ᶠ η in 𝓝[>] (0 : ℝ), η ≤ a :=
    mem_of_superset (Ioc_mem_nhdsGT ha) fun η h => h.2
  obtain ⟨η, ⟨hs, hη1, hη2, hη3⟩, hη : 0 < η⟩ := ((hsmall.and ((hle hη₁).and
    ((eventually_all.2 fun σ => hle (hη₂ σ)).and (hle one_half_pos)))).and
    self_mem_nhdsWithin).exists
  filter_upwards [hstrands η hη, eventually_gt_atTop 0] with q hq hq0 β r z hβ hr hz h k₀ hk hk₀ h1
  subst hβ
  have hm0 : 0 < β.length * q := Nat.mul_pos hM hq0
  obtain ⟨hD, hg', hη', hP, B, s₀, hB⟩ := hq β r z rfl hr hz
  obtain ⟨C, -, h'⟩ := h.exists_isTame hm0
  have hu : Real.pi / (β.length * q : ℕ) = 2 * (Real.pi / (2 * (β.length * q : ℕ))) ∧
      0 < Real.pi / (2 * (β.length * q : ℕ)) := by
    have : (0 : ℝ) < (β.length * q : ℕ) := Nat.cast_pos.2 hm0
    exact ⟨by field_simp, by positivity⟩
  filter_upwards [self_mem_nhdsWithin, IsTame.eventually_building_turns (n := n) hm0 C hk hk₀ h1,
    hslow hm0 C hk hk₀ h1, eventually_hasEnds (β := β) (q := q) hm0 C (δ := τ / 8) (by positivity),
    IsSteep.eventually_sum_length_le (n := n) hm0 C hk hk₀, hrest (β.slot β.length) hm0 C hk hk₀ h1]
    with ε (hε : 0 < ε) hturn hslow hends hlen hrest K p i₀ hK N hN S Θ hΘ hΘ' F hF x k y A hword
      total
  set s : Fin (k + 1) → Fin 3 → ℝ := Fin.cons (F (.ofReebChord (N x))).left
    fun i => (F (.ofReebChord (N (y i)))).right with hs'
  set t : Fin (k + 1) → Fin 3 → ℝ := fun j => (Fin.snoc (fun i => (F (.ofReebChord (N (y i)))).left)
    (F (.ofReebChord (N x))).right : Fin (k + 1) → Fin 3 → ℝ) j + turns (A j) with ht'
  obtain ⟨hflat, hhalf⟩ := hturn h' K p i₀ hK S Θ hΘ hΘ' F hF _ k _ A hword s t rfl rfl
  replace hslow := hslow h' hD hg' (fun i θ θ' hθ => ⟨(hη' i θ θ' hθ).1.trans hη1,
    (hη' i θ θ' hθ).2.trans hη1⟩) K p i₀ hK S Θ hΘ hΘ' F hF _ k _ A hword s t rfl rfl
  replace hrest := hrest h' hD hg' (fun i θ θ' hθ => ⟨(hη' i θ θ' hθ).1.trans (hη2 _),
    (hη' i θ θ' hθ).2.trans (hη2 _)⟩) (θ₀ := Real.pi + Real.pi / (2 * (β.length * q : ℕ)))
    (B := B) (s₀ := s₀) (fun θ hθ => by
      rw [mul_div_assoc] at hθ
      obtain ⟨h2, h3, h4⟩ := hB θ ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
      exact ⟨h2.trans (hη2 _), h3.trans (hη2 _), h4⟩) K p i₀ hK S Θ hΘ hΘ' F hF _ k _ A hword s t
        rfl rfl
  replace hends := hends h' K p i₀ hK N hN S Θ hΘ hΘ' F hF
  have h0 : turns 0 = 0 := by
    funext i
    simp [turns]
  have hx : β.HasEnds q i₀ r z ε (τ / 8) N x (n * t (Fin.last k) 0) (n * s 0 0)
      (Θ (t (Fin.last k))) (Θ (s 0)) := by
    simpa only [h0, add_zero, hs', ht', Fin.snoc_last, Fin.cons_zero] using
      hends x (A (Fin.last k)) 0
  have hy (i : Fin k) : β.HasEnds q i₀ r z ε (τ / 8) N (y i) (n * s i.succ 0) (n * t i.castSucc 0)
      (Θ (s i.succ)) (Θ (t i.castSucc)) := by
    simpa only [h0, add_zero, hs', ht', Fin.snoc_castSucc, Fin.cons_succ] using
      hends (y i) 0 (A i.castSucc)
  simp only [mul_sub] at hflat hhalf hrest
  refine ⟨fun hlong => ?_, fun hxl hyl => ?_⟩
  · have h6 : (N x).length < 1 ∨ ∃ i, 1 ≤ (N (y i)).length := by
      by_cases h2 : x.IsLong
      · obtain ⟨i, hi⟩ := hlong h2
        exact .inr ⟨i, one_le_two.trans ((hy i).long hi).1⟩
      · exact .inl (hx.short h2).1
    obtain ⟨h2, h3, h4, h5⟩ := hflat h6
    replace h5 {s'} {i : Fin n} (h6 : β.HasNumber q i₀ (n * s 0 0)
        (s' : ZMod (2 * (β.length * q))) (-(Real.pi / (2 * (β.length * q : ℕ)))) i) :
        k = 1 ∧ ∀ i, y i = x := by
      obtain ⟨h7, h8⟩ := h5 ((h6.cos_eq hm0).trans_lt (by norm_num))
      refine ⟨h7, fun i => hN.bijective.injective ?_⟩
      exact ReebChord.ext (congrArg Chord.start (h8 i)) (congrArg Chord.length (h8 i))
    refine ⟨h3, h2, flatWord_of_hasEnds rfl hm0 h.toIsConfLoop hε hP hs hy h4 h3
      (fun j => (hslow h6 j).le) hN hx (sum_letters_le
        (len := Chord.length)
        (fun c k e A ⟨_, u, hu, _⟩ => (hlen h'.toIsSteep K ⟨i₀, hK⟩ c k e _ u hu).1) hword) hlong
          ?_⟩
    rintro (⟨s', p, rfl⟩ | ⟨s', i, j, rfl⟩)
    exacts [h5 hx.joins.2, h5 hx.joins.2]
  · have h2 := one_le_two.trans (hx.long hxl).1
    have h3 (i : Fin k) := ((hy i).short (hyl i)).1
    obtain ⟨σ, δ, h4, h5, h6, h7⟩ := hhalf h2 h3
    have h8 : ∀ s' i j, x = .c s' i j → ∀ i, σ * ∑ j ∈ Finset.Iic i, (n * t j 0 - n * s j 0) ∈
        Icc (-(Real.pi / (β.length * q : ℕ))) (Real.pi + Real.pi / (β.length * q : ℕ)) := by
      rintro s' i j rfl
      exact h7 ((hx.joins.2.cos_eq hm0).trans_lt (by norm_num))
    refine ⟨σ, δ, h5, h4, mem_halfChords hm0 hxl hx.joins (fun i => (hy i).joins) hyl h6 h8,
      fun hb0 hb1 i j hxe => ?_⟩
    subst hxe
    obtain ⟨h9, -⟩ := hasNumber_of_rest rfl hm0 hb1 hb0 hx.joins
    obtain ⟨h10, h11, -⟩ := hrest h2 h3 σ δ h4 h5 (by
      obtain ⟨l, hl, -⟩ := h9
      refine ⟨l, hl.trans ?_⟩
      rw [wideAngle_pred hm0]
      ring)
    obtain ⟨h12, h13⟩ := pair_of_rest rfl hm0 hb1 hb0 hx.joins (fun i => (hy i).joins) hyl h5
      (h8 _ _ _ rfl) h10
    refine ⟨h10, h12, fun l => ?_⟩
    obtain ⟨s', o, h14, h15, a, ha, h16, h17⟩ := h13 l
    obtain ⟨-, h18, h19⟩ := hB (Real.pi + a) ⟨by linarith [ha.1], by linarith [ha.2]⟩
    have h20 := length_mul_height (d := .ofReebChord (N (y l))) rfl hm0 h.toIsConfLoop hb1
      (c := s₀ (Real.pi + a)) (z₀ := z₀) (fun i => by
        simpa [sq] using congrArg Complex.im (h19 i)) h16 h17 (hy l).start (hy l).finish
    have h21 : 0 < δ * ((j : ℝ) - i) := by
      have h22 : 0 < ε * s₀ (Real.pi + a) :=
        mul_pos hε (by linarith [neg_le_of_abs_le (h18.trans hη3)])
      have h23 := mul_pos (Chord.ofReebChord (N (y l))).length_pos (h11 l)
      rw [mul_left_comm, h20, mul_left_comm] at h23
      exact pos_of_mul_pos_right h23 h22.le
    refine ⟨s', o, h14, h15, ?_, ?_⟩ <;> rintro rfl
    · have : (i : ℝ) < j := by simpa using h21
      exact_mod_cast this
    · have : (j : ℝ) < i := by simpa using h21
      exact_mod_cast this

/-- **The words over blocks.**  A building of discs of the quadric that joins short chords, or long
ones, has a flat word.  All others go over half of the circle; if the strands rest there, they have
at most one letter, which joins the same two numbers as the long chord. -/
theorem eventually_words (n : ℕ) {M : ℕ} (hM : 0 < M) {d : ℝ} (hd : d ∈ Icc (1 / 2) (3 / 2))
    (b : ℝ) : ∀ᶠ q : ℕ in atTop, ∀ (β : Blocks n) (r z : Fin n → ℝ → ℝ), β.length = M →
      r = ripple (M * q) b (b ^ 2) (β.radius d) → z = ripple (M * q) b 0 (β.height d) →
      IsSliced (M * q) (β.slot M) r z →
      ∀ {k₀ : ℝ → ℝ}, ContDiff ℝ ∞ k₀ → (∀ a, k₀ a ∈ Icc (0 : ℝ) 1) → (∀ a ≤ 4, k₀ a = 1) →
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ (K : SpaceKnot) (p : Space) (i₀ : Fin n),
      (∀ a, K 0 a = point r z ε i₀ (n * a)) →
      ∀ N : SlicedChord n (M * q) → ReebChord K, IsNaming r z ε (β.strandAt q) N →
      ∀ (S : LinkCoordinates K p) (Θ : (Fin 3 → ℝ) → ℝ), Continuous Θ →
      (∀ v, HasAngle (n * v 0) (Θ v) (torusPoint K S.normal (v 0) (v 1)).2) →
      ∀ F : Chord (conormalCone K) → S.FramedChord,
      (∀ c, (F c).IsOver (stripCylinder (c, false))) →
      ∀ (x : SlicedChord n (M * q)) (k : ℕ) (y : Fin k → SlicedChord n (M * q))
        (A : Fin (k + 1) → Fin 3 → ℤ),
      IsBuildingWord (wordClass _) (fun x => (chordLetter x, 1))
        (S.IsDiscClass (quadricStructure fun q => k₀ (‖q‖ ^ 2)) F) (.ofReebChord (N x))
        (arcWord (wordClass _) A fun i => (chordLetter (.ofReebChord (N (y i))), 1)) →
      let total (f : (Fin 3 → ℝ) → ℝ) : ℝ :=
        ∑ j, arcChange f (fun x => (F (.ofReebChord (N x))).left)
          (fun x => (F (.ofReebChord (N x))).right) x y A j
      ((x.IsLong → ∃ i, (y i).IsLong) → total (fun v => n * v 0) = 0 ∧ |total Θ| < 1 ∧
        β.FlatWord q (fun x => (N x).length) x (List.ofFn y)) ∧
      (x.IsLong → (∀ i, ¬ (y i).IsLong) → ∃ σ δ : ℤˣ, total (fun v => n * v 0) = σ * Real.pi ∧
        |total Θ - δ * Real.pi| < 1 ∧ (∀ i, y i ∈ x.halfChords σ) ∧
        (β.getD 0 none = none → β.getD (M - 1) none = none → ∀ i j,
          x = .c (if σ = 1 then 0 else ((M * q : ℕ) : ZMod (2 * (M * q)))) i j →
          k ≤ 1 ∧ (k = 0 → i = j) ∧ ∀ l, ∃ s o, (y l = .a s o ∨ y l = .b s o) ∧ o.1 = (i, j) ∧
            (δ = 1 → i < j) ∧ (δ = -1 → j < i))) := by
  simpa only [add_zero] using eventually_words_add n hM hd b 0

end KnotContact.Thin.Blocks

end
