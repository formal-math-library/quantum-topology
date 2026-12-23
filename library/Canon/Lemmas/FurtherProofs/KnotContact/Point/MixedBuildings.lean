/-
Buildings of discs with a chord from the centre to a thin knot on top.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Isotopy.PathWords
import Canon.Lemmas.FurtherProofs.KnotContact.Point.Feet
import Canon.Lemmas.FurtherProofs.KnotContact.Point.MixedArcs
import Canon.Lemmas.FurtherProofs.KnotContact.Point.NarrowMixed
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.BoundaryNumbers
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.BuildingArcs
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.TurnedDiscs
import Canon.Lemmas.FurtherProofs.KnotContact.Weights.LinkBuildings
import Canon.Lemmas.FurtherProofs.KnotContact.Weights.NearDiscs

/-!
# Buildings over a thin knot with a chord from the origin on top

The discs of such a building have short chords, or a chord from the origin and short ones.  If the
strands move little between neighbouring slices, the boundary stays next to the slice of the top,
and the covector hardly turns.

## Main definition

* `KnotContact.Thin.IsNearTop`: the letters of such a building.

## Main results

* `KnotContact.IsBuildingWord.restrict`: buildings over a sort of chords that the discs keep.
* `KnotContact.Thin.exists_margin_of_slow_mixed_building`
-/

open Filter Set Braid Braid.ClosedBraid
open scoped ContDiff Topology RealInnerProductSpace

noncomputable section

namespace KnotContact

/-- A building over a chord of a sort that the discs keep has only discs over this sort. -/
theorem IsBuildingWord.restrict {ι W : Type*} [Monoid W] {κ : Multiplicative (Fin 3 → ℤ) →* W}
    {letter : ι → W} {discs : ι → ∀ k, (Fin k → ι) → (Fin (k + 1) → Fin 3 → ℤ) → Prop}
    {P : ι → Prop} (hP : ∀ c k e A, discs c k e A → P c → ∀ i, P (e i)) {c : ι} {w : W}
    (h : IsBuildingWord κ letter discs c w) (hc : P c) :
    IsBuildingWord κ letter (fun c k e A => discs c k e A ∧ P c) c w := by
  induction h with
  | letter c => exact .letter c
  | disc mem word ih => exact .disc ⟨mem, hc⟩ fun i => ih i (hP _ _ _ _ mem hc i)

namespace Thin

section Places

variable {X : Type} (pure narrow : X → Prop) (u : ℝ)

/-- The letters `l` of a building with the top `c` are at most `u` away from it, at a narrow slice
the top alone; over a pure top the whole change `g` is zero. -/
def IsNearTop (c : X) (l : List (ℝ × X)) (g : ℝ) : Prop :=
  (∀ q ∈ l, |q.1| ≤ u) ∧ (narrow c → l = [(0, c)]) ∧ (pure c → g = 0)

variable {pure narrow u}

/-- A disc with such buildings at its punctures. -/
theorem isNearTop_disc {c : X} {k : ℕ} {e : Fin k → X} {P : Fin k → ℝ} {T : ℝ}
    (hP : ∀ i, |P i| ≤ u ∧ (P i = 0 ∨ (narrow (e i) ↔ ¬ narrow c)))
    (hc : narrow c → k = 1 ∧ ∀ i, e i = c) (hT : pure c → (∀ i, pure (e i)) ∧ T = 0)
    (he : ∀ i j, i < j → pure (e i)) {l : Fin k → List (ℝ × X)} {g : Fin k → ℝ}
    (hl : ∀ i, IsNearTop pure narrow u (e i) (l i) (g i)) :
    IsNearTop pure narrow u c (List.ofFn fun i => (l i).map
      (Prod.map (P i + ∑ j ∈ Finset.Iio i, g j + ·) id)).flatten (T + ∑ i, g i) := by
  have h1 (i : Fin k) : P i + ∑ j ∈ Finset.Iio i, g j = P i := by
    rw [Finset.sum_eq_zero fun j hj => (hl j).2.2 (he j i (Finset.mem_Iio.1 hj)), add_zero]
  simp only [h1]
  refine ⟨fun q hq => ?_, fun hn => ?_, fun hm => ?_⟩
  · obtain ⟨_, h2, h3⟩ := List.mem_flatten.1 hq
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 h2
    obtain ⟨q', hq', rfl⟩ := List.mem_map.1 h3
    obtain ⟨h4, h5⟩ := hP i
    by_cases h6 : narrow (e i)
    · rw [(hl i).2.1 h6, List.mem_singleton] at hq'
      subst hq'
      simpa using h4
    · obtain h7 | h7 := h5
      · simpa [h7] using (hl i).1 q' hq'
      · have h8 : narrow c := not_not.1 fun h8 => h6 (h7.2 h8)
        exact absurd ((hc h8).2 i ▸ h8) h6
  · obtain ⟨rfl, h2⟩ := hc hn
    have h3 : P 0 = 0 := (hP 0).2.resolve_right (by simp [h2, hn])
    simp [(hl 0).2.1 (by rwa [h2]), h2, h3]
  · obtain ⟨h2, h3⟩ := hT hm
    rw [h3, zero_add]
    exact Finset.sum_eq_zero fun i _ => (hl i).2.2 (h2 i)

end Places

open Compactness (Chord stripCylinder)

section Lengths

variable {n : ℕ} {ρ : Equiv.Perm (Fin n)} {r z : Fin n → ℝ → ℝ} {ε D : ℝ} {K : SpaceKnot}
  (h : IsConfLoop ρ r z) (hε : 0 < ε) (hK : IsKnot r z ε K)
include h hε hK

/-- Chords between a thin knot and the origin are nearly radii of the circle. -/
theorem length_of_not_isPure {c : LinkChord K 0} (hc : ¬ c.IsPure) : 1 ≤ c.length ∧
    ((∀ i θ, |r i θ| ≤ D ∧ |z i θ| ≤ D) → c.length ≤ 1 + 2 * ε * D) := by
  have key {q : Phase} (hq : q ∈ unitConormal K) : 1 ≤ ‖q.1‖ ∧
      ((∀ i θ, |r i θ| ≤ D ∧ |z i θ| ≤ D) → ‖q.1‖ ≤ 1 + 2 * ε * D) := by
    obtain ⟨s, hs, -⟩ := hq
    obtain ⟨i, hi⟩ := hK
    rw [← hs, hi, point]
    have h1 := mul_pos hε (h.pos i (n * s))
    refine ⟨?_, fun hD => ?_⟩
    · refine le_trans ?_ (abs_fst_le_norm_cyl _ _)
      rw [abs_of_pos (by positivity)]
      linarith
    · obtain ⟨h2, h3⟩ := hD i (n * s)
      refine (norm_cyl_le _ _).trans ?_
      rw [abs_of_pos (by positivity), abs_mul, abs_of_pos hε]
      rw [abs_of_pos (h.pos i _)] at h2
      nlinarith
  have hn : ‖c.start.2‖ = 1 := (Chord.ofLinkChord c).norm_start
  obtain hc | hc := c.isPure_or.resolve_left hc
  · have h1 : ‖c.finish.1‖ = c.length := by
      show ‖c.start.1 + c.length • c.start.2‖ = _
      rw [hc.1.1, zero_add, norm_smul, hn, mul_one, Real.norm_of_nonneg c.length_pos.le]
    exact h1 ▸ key hc.2
  · have h1 : ‖c.start.1‖ = c.length := by
      have h2 : c.start.1 + c.length • c.start.2 = 0 := hc.2.1
      rw [eq_neg_of_add_eq_zero_left h2, norm_neg, norm_smul, hn, mul_one,
        Real.norm_of_nonneg c.length_pos.le]
    exact h1 ▸ key hc.1

end Lengths

section Ends

variable {K : SpaceKnot} {p : Space} {c : LinkChord K p}
  (hlong : ∀ x : LinkChord K p, ¬ x.IsPure → x.length ∈ Ico 1 2)
include hlong

/-- Chords that are together not longer than a short one are short. -/
theorem isPure_of_sum_length_le {k : ℕ} {e : Fin k → LinkChord K p}
    (h : ∑ i, (e i).length ≤ c.length) (hc : c.length < 1) (i : Fin k) :
    (e i).IsPure ∧ (e i).length < 1 := by
  have h1 := ((Finset.single_le_sum (f := fun i => (e i).length) (fun i _ => (e i).length_pos.le)
    (Finset.mem_univ i)).trans h).trans_lt hc
  exact ⟨not_not.1 fun h2 => (hlong _ h2).1.not_gt h1, h1⟩

/-- Chords that are together with one between the knot and the point not longer than another one are
short. -/
theorem isPure_of_sum_length_le_of_not_isPure {l : ℕ} {e : Fin (l + 1) → LinkChord K p}
    (h : ∑ i, (e i).length ≤ c.length) (hc : ¬ c.IsPure) (he : ¬ (e (Fin.last l)).IsPure)
    (i : Fin l) : (e i.castSucc).IsPure ∧ (e i.castSucc).length < 1 := by
  rw [Fin.sum_univ_castSucc] at h
  have h1 := Finset.single_le_sum (f := fun i : Fin l => (e i.castSucc).length)
    (fun i _ => (e i.castSucc).length_pos.le) (Finset.mem_univ i)
  have h2 : (e i.castSucc).length < 1 := by linarith [(hlong _ hc).2, (hlong _ he).1]
  exact ⟨not_not.1 fun h3 => (hlong _ h3).1.not_gt h2, h2⟩

end Ends

section Shape

variable {K : SpaceKnot} {p : Space} {S : LinkCoordinates K p} {J : Phase → Phase →L[ℝ] Phase}
  {F : LinkChord K p → S.FramedChord} {c : LinkChord K p} {k : ℕ} {e : Fin k → LinkChord K p}
  {A : Fin (k + 1) → Fin 3 → ℤ} (hF : ∀ c, (F c).IsOver (c.cylinder false))
include hF

/-- A disc with a chord to the knot at infinity has one at its last end, and then the boundary is on
the fibre. -/
theorem exists_last_of_isToKnot (hA : S.IsNegativeClass J F c k e A) (hc : c.IsToKnot) :
    ∃ (l : ℕ) (h : l + 1 = k), (e (Fin.cast h (Fin.last l))).IsToKnot ∧ A (Fin.last k) = 0 := by
  obtain ⟨x, u, hu, hA⟩ := LinkCoordinates.isNegativeClass_iff.1 hA
  have h1 := hA.mem_or (hu.isFramedDisc (hF c) fun i => hF (e i)) hu.strictMono (Fin.last k)
  simp only [Fin.snoc_last, (hF c).curve_ends.2, cond_false] at h1
  obtain ⟨h2, -, h3⟩ := h1.resolve_left fun ⟨_, t, ht⟩ => S.ne t (ht.trans hc.1.1)
  obtain _ | l := k
  · obtain ⟨t, ht, -⟩ := hc.2
    exact absurd (ht.trans ((congrArg Prod.fst (hF c).curve_ends.1).symm.trans h2)) (S.ne t)
  · have h4 : (e (Fin.last l)).start.1 = p :=
      (congrArg Prod.fst (hF (e (Fin.last l))).curve_ends.2).symm.trans h2
    obtain h5 | h5 | h5 := (e (Fin.last l)).isPure_or
    · obtain ⟨t, ht, -⟩ := h5.1
      exact absurd (ht.trans h4) (S.ne t)
    · exact ⟨l, rfl, h5, h3⟩
    · obtain ⟨t, ht, -⟩ := h5.1
      exact absurd (ht.trans h4) (S.ne t)

/-- A disc whose ends are pure chords is one on the knot. -/
theorem isDisc_of_isPure {x : Fin k → ℝ} {u : ℂ → Phase}
    (hu : IsDisc (conormalCone K ∪ fibreCone p) J x u (c.cylinder false)
      fun i => (e i).cylinder false) (hc : c.IsPure) (he : ∀ i, (e i).IsPure) :
    IsDisc (conormalCone K) J x u (stripCylinder (.ofReebChord (c.toReebChord hc), false))
      fun i => stripCylinder (.ofReebChord ((e i).toReebChord (he i)), false) :=
  { hu with
    boundary := fun t ht => (hu.boundary t ht).resolve_right fun h =>
      (hu.isFramedDisc (hF c) fun i => hF (e i)).fst_ne (fun i => (he i).fst_curve_ne (hF _))
        (fun _ => (hc.fst_curve_ne (hF _)).2) ht h.1 }

/-- So its classes are those of a disc on the knot. -/
theorem isDiscClass_of_isPure (hA : S.IsNegativeClass J F c k e A) (hc : c.IsPure)
    (he : ∀ i, (e i).IsPure) :
    S.IsDiscClass J (fun c => F (c.toReebChord.toLinkChord p)) (.ofReebChord (c.toReebChord hc)) k
      (fun i => .ofReebChord ((e i).toReebChord (he i))) A := by
  obtain ⟨x, u, hu, hA⟩ := LinkCoordinates.isNegativeClass_iff.1 hA
  exact ⟨x, u, isDisc_of_isPure hF hu hc he, hA⟩

end Shape

/-- Two slices at most half a step apart are the same, or one is narrow and the other one wide. -/
theorem eq_zero_or_cos_iff {m : ℕ} (hm : 0 < m) {a b P : ℝ} (ha : Real.sin (2 * m * a) = 0)
    (hb : Real.sin (2 * m * b) = 0) (hP : |P| ≤ Real.pi / (2 * m))
    (h : (b : Real.Angle) = a + (P : ℝ)) :
    P = 0 ∨ (Real.cos (2 * m * b) < 0 ↔ ¬ Real.cos (2 * m * a) < 0) := by
  have hm' : (0 : ℝ) < 2 * m := by positivity
  rw [← Real.Angle.coe_add, Real.Angle.angle_eq_iff_two_pi_dvd_sub] at h
  obtain ⟨q, hq⟩ := h
  have h1 : 2 * m * b = 2 * m * a + 2 * m * P + (2 * m * q : ℤ) * (2 * Real.pi) := by
    push_cast
    linear_combination 2 * m * hq
  have h2 : Real.sin (2 * m * b) = Real.cos (2 * m * a) * Real.sin (2 * m * P) ∧
      Real.cos (2 * m * b) = Real.cos (2 * m * a) * Real.cos (2 * m * P) := by
    rw [h1, Real.sin_add_int_mul_two_pi, Real.cos_add_int_mul_two_pi, Real.sin_add, Real.cos_add,
      ha]
    constructor <;> ring
  have h3 : Real.cos (2 * m * a) ≠ 0 := fun h3 => by
    have := Real.sin_sq_add_cos_sq (2 * m * a)
    rw [ha, h3] at this
    norm_num at this
  rw [h2.1] at hb
  have h4 := (mul_eq_zero.1 hb).resolve_left h3
  rw [le_div_iff₀ hm', ← abs_of_pos hm', ← abs_mul, mul_comm] at hP
  obtain ⟨w, hw⟩ := Real.sin_eq_zero_iff.1 h4
  rw [← hw, abs_mul, abs_of_pos Real.pi_pos, mul_le_iff_le_one_left Real.pi_pos,
    ← Int.cast_abs] at hP
  have h5 : |w| ≤ 1 := by exact_mod_cast hP
  obtain rfl | h6 := eq_or_ne w 0
  · left
    rw [Int.cast_zero, zero_mul] at hw
    exact (mul_eq_zero.1 hw.symm).resolve_left hm'.ne'
  · right
    have h7 : Real.cos (2 * m * P) = -1 := by
      rw [← hw]
      obtain rfl | rfl : w = 1 ∨ w = -1 := by
        rw [abs_le] at h5
        omega
      · simp
      · simp
    rw [h2.2, h7, mul_neg_one, neg_lt_zero, not_lt]
    exact ⟨le_of_lt, fun h => h.lt_of_ne h3.symm⟩

/-- **Buildings with a chord from the origin on top.** -/
theorem exists_margin_of_slow_mixed_building (n : ℕ) {g D κ : ℝ} (hg : 0 < g) (hκ : 0 < κ) :
    ∃ η > 0, ∀ {m : ℕ} (_ : 0 < m) (C : ℝ) {k₀ : ℝ → ℝ} (_ : ContDiff ℝ ∞ k₀)
      (_ : ∀ a, k₀ a ∈ Icc (0 : ℝ) 1) (_ : ∀ a ≤ 4, k₀ a = 1),
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ {ρ : Equiv.Perm (Fin n)} {r z : Fin n → ℝ → ℝ} (_ : IsTame m C ρ r z)
      (_ : ∀ i θ, |r i θ| ≤ D ∧ |z i θ| ≤ D)
      (_ : ∀ i j θ, i ≠ j → g ≤ |r i θ - r j θ| + |z i θ - z j θ|)
      (_ : ∀ i θ θ', |θ - θ'| ≤ Real.pi / m → |r i θ - r i θ'| ≤ η ∧ |z i θ - z i θ'| ≤ η)
      (_ : ∀ i, IsWave m (r i)) (_ : ∀ i θ, |Real.sin (2 * m * θ)| ≤ C * |deriv (r i) θ|)
      (_ : ∀ i t, ⟪point r z ε i t, deriv (point r z ε i) t⟫ = 0 → Real.sin (2 * m * t) = 0)
      (K : SpaceKnot) (i₀ : Fin n), (∀ a, K 0 a = point r z ε i₀ (n * a)) →
      HasMorseLinkChords K 0 →
      ∀ (S : LinkCoordinates K 0) (Θ : (Fin 3 → ℝ) → ℝ), Continuous Θ →
      (∀ v, HasAngle (n * v 0) (Θ v) (torusPoint K S.normal (v 0) (v 1)).2) →
      ∀ F : LinkChord K 0 → S.FramedChord, (∀ c, (F c).IsOver (c.cylinder false)) →
      ∀ (c : LinkChord K 0) (l : ℕ) (e : Fin (l + 1) → LinkChord K 0) (A : Fin (l + 2) → Fin 3 → ℤ),
      c.IsToKnot → IsBuildingWord (wordClass _) (fun x => (chordLetter x, 1))
        (S.IsNegativeClass (quadricStructure fun q => k₀ (‖q‖ ^ 2)) F) c
        (arcWord (wordClass _) A fun i => (chordLetter (e i), 1)) →
      ∀ s t : Fin (l + 1) → Fin 3 → ℝ,
      s = Fin.cons (F c).left (fun i : Fin l => (F (e i.castSucc)).right) →
      t = (fun j => (F (e j)).left + turns (A j.castSucc)) →
      (∀ i, |∑ j ∈ Finset.Iic i, (Θ (t j) - Θ (s j))| < κ ∧
        |∑ j ∈ Finset.Iic i, n * (t j 0 - s j 0)| ≤ Real.pi / (2 * m)) ∧
        (Real.cos (2 * m * (n * (F c).left 0)) < 0 → l = 0 ∧ ∀ i, e i = c) ∧
          ∑ i, (e i).length ≤ c.length := by
  set N₀ := ⌊4 * |D| / g⌋₊ with hN₀
  set κ₁ := min 1 (κ / (4 * (N₀ + 1) ^ 2)) with hκ₁
  have hκ₀ : 0 < κ₁ := by positivity
  obtain ⟨η₁, hη₁, H₁⟩ := exists_margin_of_slow_mixed n (D := D) hg hκ₀
  obtain ⟨η₂, hη₂, H₂⟩ := exists_margin_of_slow_bound n (D := D) hg hκ₀
  refine ⟨min η₁ η₂, by positivity, fun {m} hm C {k₀} hk hk₀ h1 => ?_⟩
  have hsmall : ∀ᶠ ε : ℝ in 𝓝[>] 0, 2 * ε * |D| < 1 := by
    have h2 : Tendsto (fun ε : ℝ => 2 * ε * |D|) (𝓝[>] 0) (𝓝 0) :=
      ((continuous_const.mul continuous_id).mul continuous_const).tendsto' _ _ (by simp)
        |>.mono_left nhdsWithin_le_nhds
    exact h2.eventually_lt_const one_pos
  filter_upwards [self_mem_nhdsWithin, hsmall, H₁ hm C hk hk₀ h1, H₂ hm C hk hk₀ h1,
    IsTame.eventually_isTurnedDisc (n := n) hm C hk hk₀ h1,
    IsSteep.eventually_ends (n := n) hm C one_pos, IsSteep.eventually_length (n := n) hm C g |D|,
    IsTame.eventually_eq_mixed_top (n := n) hm C hk hk₀ h1] with ε (hε : 0 < ε) hεD hmixed hpure
      hturn hends hlen htop ρ r z h hD hgap hη hwave hsteep hcrit K i₀ hK hnd S Θ hΘ hΘ' F hF c l e
      A hc hw s t hs ht
  set J := quadricStructure fun q : Space => k₀ (‖q‖ ^ 2) with hJ
  set u := Real.pi / (2 * m) with hu
  have hu0 : 0 < u := by positivity
  have hKn : IsKnot r z ε K := ⟨i₀, hK⟩
  have hD' : ∀ i θ, |r i θ| ≤ |D| ∧ |z i θ| ≤ |D| := fun i θ =>
    ⟨(hD i θ).1.trans (le_abs_self D), (hD i θ).2.trans (le_abs_self D)⟩
  have hη₁ : ∀ i θ θ', |θ - θ'| ≤ Real.pi / m → |r i θ - r i θ'| ≤ η₁ ∧ |z i θ - z i θ'| ≤ η₁ :=
    fun i θ θ' hθ => ⟨(hη i θ θ' hθ).1.trans (min_le_left _ _),
      (hη i θ θ' hθ).2.trans (min_le_left _ _)⟩
  have hη₂ : ∀ i θ θ', |θ - θ'| ≤ Real.pi / m → |r i θ - r i θ'| ≤ η₂ ∧ |z i θ - z i θ'| ≤ η₂ :=
    fun i θ θ' hθ => ⟨(hη i θ θ' hθ).1.trans (min_le_right _ _),
      (hη i θ θ' hθ).2.trans (min_le_right _ _)⟩
  -- the lengths
  have hlong {x : LinkChord K 0} (hx : ¬ x.IsPure) : 1 ≤ x.length ∧ x.length ≤ 1 + 2 * ε * |D| := by
    obtain ⟨h2, h3⟩ := length_of_not_isPure (D := |D|) h.toIsConfLoop hε hKn hx
    exact ⟨h2, h3 hD'⟩
  have hto {x : LinkChord K 0} (hx : x.IsToKnot) : ¬ x.IsPure := fun h2 => by
    obtain ⟨t, ht, -⟩ := h2.1
    exact S.ne t (ht.trans hx.1.1)
  have hsum {c : LinkChord K 0} {k : ℕ} {e : Fin k → LinkChord K 0} {A : Fin (k + 1) → Fin 3 → ℤ}
      (hA : S.IsNegativeClass J F c k e A) : ∑ i, (e i).length ≤ c.length := by
    obtain ⟨x, v, hv, -⟩ := hA
    exact hv.sum_length_le_of_link hnd hk hk₀
  have hlong' (x : LinkChord K 0) (hx : ¬ x.IsPure) : x.length ∈ Ico 1 2 :=
    ⟨(hlong hx).1, by linarith [(hlong hx).2]⟩
  have hends₁ {c : LinkChord K 0} {k : ℕ} {e : Fin k → LinkChord K 0} {A : Fin (k + 1) → Fin 3 → ℤ}
      (hA : S.IsNegativeClass J F c k e A) (hc : c.length < 1) (i : Fin k) :
      (e i).IsPure ∧ (e i).length < 1 := isPure_of_sum_length_le hlong' (hsum hA) hc i
  have hends₂ {c : LinkChord K 0} {l : ℕ} {e : Fin (l + 1) → LinkChord K 0}
      {A : Fin (l + 2) → Fin 3 → ℤ} (hA : S.IsNegativeClass J F c (l + 1) e A) (hc : c.IsToKnot) :
      (∀ i : Fin l, (e i.castSucc).IsPure ∧ (e i.castSucc).length < 1) ∧ (e (Fin.last l)).IsToKnot ∧
        A (Fin.last (l + 1)) = 0 := by
    obtain ⟨l', h2, h3, h4⟩ := exists_last_of_isToKnot hF hA hc
    obtain rfl : l' = l := by omega
    exact ⟨isPure_of_sum_length_le_of_not_isPure hlong' (hsum hA) (hto hc) (hto h3), h3, h4⟩
  -- the sort of chords that the discs keep
  let good (x : LinkChord K 0) : Prop := x.IsPure ∧ x.length < 1 ∨ x.IsToKnot
  replace hw := hw.restrict (P := good) (fun c k e A hA hc i => by
    obtain hc | hc := hc
    · exact .inl (hends₁ hA hc.2 i)
    · obtain ⟨l', rfl, -⟩ := exists_last_of_isToKnot hF hA hc
      induction i using Fin.lastCases with
      | last => exact .inr (hends₂ hA hc).2.1
      | cast i => exact .inl ((hends₂ hA hc).1 i)) (.inr hc)
  let F' (c : Chord (conormalCone K)) : S.FramedChord := F (c.toReebChord.toLinkChord 0)
  have hF' (c : Chord (conormalCone K)) : (F' c).IsOver (stripCylinder (c, false)) := hF _
  -- the arcs of mixed discs
  have harc {G : Type} [AddCommGroup G] (f : (Fin 3 → ℝ) → G) (c : LinkChord K 0) {l : ℕ}
      (e : Fin (l + 1) → LinkChord K 0) (A : Fin (l + 2) → Fin 3 → ℤ) (j : Fin (l + 1)) :
      arcChange f (fun x => (F x).left) (fun x => (F x).right) c e A j.castSucc =
        f ((F (e j)).left + turns (A j.castSucc)) -
          f ((Fin.cons (F c).left fun i : Fin l => (F (e i.castSucc)).right :
            Fin (l + 1) → Fin 3 → ℝ) j) := by
    rw [arcChange, Fin.snoc_castSucc]
    induction j using Fin.cases with
    | zero => rfl
    | succ j => rfl
  have harc₀ {G : Type} [AddCommGroup G] (f : (Fin 3 → ℝ) → G) {c : LinkChord K 0} {l : ℕ}
      {e : Fin (l + 1) → LinkChord K 0} {A : Fin (l + 2) → Fin 3 → ℤ} (hc : c.IsToKnot)
      (he : (e (Fin.last l)).IsToKnot) (hA : A (Fin.last (l + 1)) = 0) :
      arcChange f (fun x => (F x).left) (fun x => (F x).right) c e A (Fin.last (l + 1)) = 0 := by
    have h2 {x : LinkChord K 0} (hx : x.IsToKnot) : (F x).right = 0 :=
      (F x).right_mem.eq_zero (by rw [(hF x).curve_ends.2]; exact hx.1.1)
    rw [arcChange, Fin.snoc_last, hA, turns_zero, add_zero, h2 hc,
      show Fin.last (l + 1) = (Fin.last l).succ from rfl, Fin.cons_succ, h2 he, sub_self]
  have hIic {G : Type} [AddCommGroup G] {l : ℕ} (f : Fin (l + 2) → G) (i : Fin (l + 1)) :
      ∑ j ∈ Finset.Iic i.castSucc, f j = ∑ j ∈ Finset.Iic i, f j.castSucc := by
    rw [← Fin.map_castSuccEmb_Iic, Finset.sum_map]
    rfl
  -- short chords stay at one angle
  have hjump {x : LinkChord K 0} (hx : x.IsPure) (hx' : x.length < 1) :
      ((n * (F x).left 0 : ℝ) : Real.Angle) = (n * (F x).right 0 : ℝ) := by
    obtain ⟨k, ⟨q, hq⟩, h2 | h2⟩ := hends h.toIsSteep K 0 i₀ hK S Θ hΘ'
      (.ofReebChord (x.toReebChord hx)) (F x) (hF x)
    · obtain ⟨-, ⟨q', hq'⟩, -⟩ := h2
      refine Real.Angle.angle_eq_iff_two_pi_dvd_sub.2 ⟨q' - q, ?_⟩
      push_cast
      linarith
    · exact absurd hx' (not_lt.2 (one_le_two.trans h2.1.1))
  have hmod (v : Fin 3 → ℝ) (a : Fin 3 → ℤ) :
      ((n * (v + turns a) 0 : ℝ) : Real.Angle) = (n * v 0 : ℝ) :=
    Real.Angle.angle_eq_iff_two_pi_dvd_sub.2 ⟨n * a 0, by simp [turns]; ring⟩
  let left (x : LinkChord K 0) : Fin 3 → ℝ := (F x).left
  let right (x : LinkChord K 0) : Fin 3 → ℝ := (F x).right
  let narrow (x : LinkChord K 0) : Prop := Real.cos (2 * m * (n * left x 0)) < 0
  -- discs with a chord from the origin on top
  have hmix {c : LinkChord K 0} {l : ℕ} {e : Fin (l + 1) → LinkChord K 0}
      {A : Fin (l + 2) → Fin 3 → ℤ} (hA : S.IsNegativeClass J F c (l + 1) e A) (hc : c.IsToKnot) :
      (∀ j : Fin (l + 1), |arcChange Θ left right c e A j.castSucc| < κ₁) ∧
        (∀ i : Fin (l + 1),
          |∑ j ∈ Finset.Iic i.castSucc, arcChange (fun v => n * v 0) left right c e A j| ≤ u ∧
          (∑ j ∈ Finset.Iic i.castSucc, arcChange (fun v => n * v 0) left right c e A j = 0 ∨
            (narrow (e i) ↔ ¬ narrow c))) ∧ (narrow c → l = 0 ∧ ∀ i, e i = c) := by
    obtain ⟨h2, h3, -⟩ := hends₂ hA hc
    obtain ⟨x, v, hv, hA⟩ := LinkCoordinates.isNegativeClass_iff.1 hA
    obtain ⟨h4, h5, h6⟩ := hmixed h hD hgap hη₁ hcrit K i₀ hK hnd S Θ hΘ hΘ' l x v c e hv hc
      (fun i => (h2 i).1) h3 (F c) (fun i => F (e i)) A (hF c) (fun i => hF (e i)) hA _ _ rfl rfl
    have h7 (i : Fin (l + 1)) :
        ∑ j ∈ Finset.Iic i.castSucc, arcChange (fun v => n * v 0) left right c e A j =
          ∑ j ∈ Finset.Iic i, n * (((F (e j)).left + turns (A j.castSucc)) 0 -
            (Fin.cons (F c).left fun i : Fin l => (F (e i.castSucc)).right :
              Fin (l + 1) → Fin 3 → ℝ) j 0) := by
      rw [hIic]
      exact Finset.sum_congr rfl fun j _ => (harc _ c e A j).trans (mul_sub _ _ _).symm
    refine ⟨fun j => ?_, fun i => ?_, fun hn => ?_⟩
    · rw [harc]
      exact h4 j
    · rw [h7]
      refine ⟨h5 i, eq_zero_or_cos_iff hm (h6 0).1 ?_ (h5 i) ?_⟩
      · have h8 := (h6 i).2
        rwa [show 2 * m * (n * ((F (e i)).left + turns (A i.castSucc)) 0) =
          2 * m * (n * (F (e i)).left 0) + (2 * m * n * A i.castSucc 0 : ℤ) * (2 * Real.pi) by
            simp [turns]; ring, Real.sin_add_int_mul_two_pi] at h8
      · have h8 := Blocks.coe_eq_add_sum
          (S := fun j => n * (Fin.cons (F c).left fun i : Fin l => (F (e i.castSucc)).right :
            Fin (l + 1) → Fin 3 → ℝ) j 0)
          (E := fun j => n * ((F (e j)).left + turns (A j.castSucc)) 0)
          (w := fun _ => (n * (F c).left 0 : ℝ)) rfl (fun i => by
            rw [hmod, hjump (h2 i).1 (h2 i).2, Fin.cons_succ, sub_self, sub_self]) i
        rw [hmod] at h8
        simpa only [mul_sub] using h8
    · exact htop h hwave hsteep K i₀ hK hnd S l x v c e hv hc (fun i => (h2 i).1) h3 (F c)
        (fun i => F (e i)) A (hF c) (fun i => hF (e i)) hA hn
  -- short chords on top
  have hpure₀ {x y : LinkChord K 0} (hx : x.IsPure) (hy : y.IsPure)
      (hxy : Chord.ofReebChord (x.toReebChord hx) = .ofReebChord (y.toReebChord hy)) : x = y :=
    LinkChord.ext (congrArg Chord.start hxy) (congrArg Chord.length hxy)
  obtain ⟨ψ, -, hturn⟩ := hturn h K 0 i₀ hK S Θ hΘ hΘ' F' hF'
  have hshort {c : LinkChord K 0} {k : ℕ} {e : Fin k → LinkChord K 0} {A : Fin (k + 1) → Fin 3 → ℤ}
      (hA : S.IsNegativeClass J F c k e A) (hc : c.IsPure) (hc' : c.length < 1) :
      ∑ j, arcChange (fun v => n * v 0) left right c e A j = 0 ∧
        (∀ i : Fin k,
          |∑ j ∈ Finset.Iic i.castSucc, arcChange (fun v => n * v 0) left right c e A j| ≤ u ∧
          (∑ j ∈ Finset.Iic i.castSucc, arcChange (fun v => n * v 0) left right c e A j = 0 ∨
            (narrow (e i) ↔ ¬ narrow c))) ∧ (narrow c → k = 1 ∧ ∀ i, e i = c) := by
    have h2 i := hends₁ hA hc' i
    have h3 := hturn _ k _ A (isDiscClass_of_isPure hF hA hc fun i => (h2 i).1) _ rfl
    have h4 (I : Finset (Fin (k + 1))) :
        (∑ j ∈ I, arcChange (fun v => ((n * v 0, Θ v) : ℝ × ℝ)) (fun c => (F' c).left)
          (fun c => (F' c).right) (.ofReebChord (c.toReebChord hc))
          (fun i => .ofReebChord ((e i).toReebChord (h2 i).1)) A j).1 =
        ∑ j ∈ I, arcChange (fun v => n * v 0) left right c e A j := by
      rw [Prod.fst_sum]
      rfl
    obtain ⟨-, h5, h6, h7⟩ | ⟨h5, -⟩ := h3
    · rw [h4] at h5
      simp only [h4] at h6
      exact ⟨h5, h6, fun hn => (h7 hn).imp id fun h8 i => hpure₀ (h2 i).1 hc (h8 i)⟩
    · exact absurd hc' h5.not_gt
  -- the places
  have hplaces := hw.changes_induction (f := fun v : Fin 3 → ℝ => n * v 0)
    (φ := (AddMonoidHom.mulLeft (n * (2 * Real.pi))).comp
      ((Int.castAddHom ℝ).comp (AddMonoidHom.fst ℤ ℤ)))
    (fun v a => by simp [turns]; ring) (left := left) (right := right)
    (P := IsNearTop LinkChord.IsPure narrow u) (fun c => ⟨by simp [hu0.le], by simp, fun _ => rfl⟩)
    fun c k e A hA l g hl => by
      obtain ⟨hA, hc | hc⟩ := hA
      · obtain ⟨h2, h3, h4⟩ := hshort hA hc.1 hc.2
        have h5 i := (hends₁ hA hc.2 i).1
        exact isNearTop_disc h3 h4 (fun _ => ⟨h5, h2⟩) (fun i _ _ => h5 i) hl
      · obtain ⟨k, rfl, -⟩ := exists_last_of_isToKnot hF hA hc
        obtain ⟨-, h2, h3⟩ := hmix hA hc
        refine isNearTop_disc h2 (fun hn => ?_) (fun h4 => absurd h4 (hto hc))
          (fun i j hij => ?_) hl
        · obtain ⟨rfl, h4⟩ := h3 hn
          exact ⟨rfl, h4⟩
        · obtain ⟨i, rfl⟩ := Fin.exists_castSucc_eq.2 (hij.trans_le (Fin.le_last j)).ne
          exact ((hends₂ hA hc).1 i).1
  -- the covector
  obtain ⟨φ, hφ, hφ'⟩ := exists_periods S.isSeifertNormal hΘ hΘ'
  obtain ⟨B', hB', hB''⟩ := hpure h hD hgap hη₂ K 0 i₀ hK S Θ hΘ hΘ' F' hF'
  have hlen {x : LinkChord K 0} (hx : x.IsPure) : g / 2 * ε ≤ x.length :=
    (hlen h.toIsSteep hD' hgap K hKn (.ofReebChord (x.toReebChord hx))).1
  have hg' : 0 < g / 2 * ε := by positivity
  set W := 2 * (N₀ + 1) * κ₁ with hW
  let N (x : LinkChord K 0) : ℕ := ⌊(x.length - 1) / (g / 2 * ε)⌋₊
  let B (x : LinkChord K 0) : ℝ := by
    classical exact if hx : x.IsPure then B' (.ofReebChord (x.toReebChord hx)) else
      if narrow x then 0 else (N x + 1) * W
  have hN {x : LinkChord K 0} (hx : ¬ x.IsPure) : N x ≤ N₀ := Nat.floor_mono <| by
    rw [div_le_div_iff₀ hg' hg]
    nlinarith [(hlong hx).2]
  have hB₁ {x : LinkChord K 0} (hx : x.IsPure) : B x = B' (.ofReebChord (x.toReebChord hx)) :=
    dif_pos hx
  have hB₂ {x : LinkChord K 0} (hx : ¬ x.IsPure) :
      B x = by classical exact if narrow x then 0 else (N x + 1) * W := dif_neg hx
  have hBκ : B c < κ := by
    rw [hB₂ (hto hc)]
    split_ifs
    · exact hκ
    · have h2 : (N c : ℝ) ≤ N₀ := by exact_mod_cast hN (hto hc)
      have h3 : κ₁ * (2 * (N₀ + 1) ^ 2) ≤ κ / 2 := by
        refine (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)).trans_eq ?_
        field_simp
        norm_num
      have h4 : (N c + 1 : ℝ) * W ≤ (N₀ + 1) * W :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      rw [hW] at h4 ⊢
      linarith
  have hangle := abs_sum_arcChange_le (f := Θ) (left := left) (right := right) (len := fun _ => 0)
    (B := B) hφ (fun x => ?_) (fun _ _ _ _ _ _ => le_rfl) (fun _ _ _ _ _ _ _ h2 => by linarith)
    (fun c k e A hA _ => ?_) hw (.inl one_pos)
  · subst hs ht
    refine ⟨fun i => ⟨?_, ?_⟩, fun hn => ?_, ?_⟩
    · have h2 := hangle i.castSucc
      rw [hIic] at h2
      refine lt_of_le_of_lt (le_of_eq_of_le ?_ h2) hBκ
      exact congrArg _ (Finset.sum_congr rfl fun j _ => (harc Θ c e A j).symm)
    · have h2 := hplaces.1 _ (List.mem_ofFn.2 ⟨i, rfl⟩)
      simp only [hIic] at h2
      refine le_of_eq_of_le ?_ h2
      exact congrArg _ (Finset.sum_congr rfl fun j _ => (mul_sub _ _ _).trans
        (harc (fun v => n * v 0) c e A j).symm)
    · have h2 := hplaces.2.1 hn
      have h3 : l + 1 = 1 := by simpa using congrArg List.length h2
      refine ⟨by omega, fun i => ?_⟩
      have h4 : ∀ q ∈ [((0 : ℝ), c)], q.2 = c := by simp
      rw [← h2] at h4
      exact h4 _ (List.mem_ofFn.2 ⟨i, rfl⟩)
    · exact sum_letters_le (fun c k e A hA => hsum hA.1) hw
  · by_cases hx : x.IsPure
    · rw [hB₁ hx]
      exact (hB' _).1
    · rw [hB₂ hx]
      split_ifs <;> positivity
  · obtain ⟨hA, hc | hc⟩ := hA
    · have h2 i := (hends₁ hA hc.2 i).1
      have h3 := hB'' _ k _ A (isDiscClass_of_isPure hF hA hc.1 h2) (.inl hc.2)
      rw [hB₁ hc.1]
      simp only [hB₁ (h2 _)]
      exact h3
    · obtain ⟨k, rfl, -⟩ := exists_last_of_isToKnot hF hA hc
      obtain ⟨h2, h3, h4⟩ := hends₂ hA hc
      obtain ⟨h5, h6, h7⟩ := hmix hA hc
      have h8 : arcChange Θ left right c e A (Fin.last (k + 1)) = 0 := harc₀ Θ hc h3 h4
      by_cases h9 : k = 0 ∧ ∀ i, e i = c
      · obtain ⟨rfl, h9⟩ := h9
        have h10 (j : Fin 2) : arcChange Θ left right c e A j = 0 := by
          refine arcChange_eq_zero hφ hφ' h9 ?_
          induction j using Fin.lastCases with
          | last =>
            rw [h8, abs_zero]
            exact one_pos
          | cast j => exact (h5 j).trans_le (min_le_left _ _)
        simp [h10, h9]
      have h10 : ¬ narrow c := fun h => h9 (h7 h)
      have hgk : k * (g / 2 * ε) ≤ ∑ i : Fin k, (e i.castSucc).length := by
        refine le_of_eq_of_le ?_ (Finset.card_nsmul_le_sum _ _ _ fun i _ => hlen (h2 i).1)
        simp
      have hsum' := hsum hA
      rw [Fin.sum_univ_castSucc] at hsum'
      have hNk : N (e (Fin.last k)) + k ≤ N c := by
        rw [← Nat.floor_add_natCast (div_nonneg (sub_nonneg.2 (hlong (hto h3)).1) hg'.le)]
        refine Nat.floor_mono ?_
        rw [← mul_div_cancel_right₀ (k : ℝ) hg'.ne', ← add_div]
        exact div_le_div_of_nonneg_right (by linarith) hg'.le
      have h11 : B (e (Fin.last k)) ≤ N c * W := by
        rw [hB₂ (hto h3)]
        split_ifs with h12
        · positivity
        · refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          have h13 : k ≠ 0 := by
            rintro rfl
            have h13 := (h6 0).2.resolve_right fun h => h12 (h.2 h10)
            rw [hIic, show Finset.Iic (0 : Fin 1) = {0} from rfl, Finset.sum_singleton,
              harc (fun v => n * v 0), sub_eq_zero] at h13
            have h14 := mul_left_cancel₀ (Nat.cast_ne_zero.2 i₀.pos.ne') h13
            refine h9 ⟨rfl, Fin.forall_fin_one.2 ?_⟩
            have h15 {x : LinkChord K 0} (hx : x.IsToKnot) (a : Fin 3 → ℤ) :
                K 0 (((F x).left + turns a) 0) = x.finish.1 := by
              refine congrArg Prod.fst (((F x).torusPoint_left ?_ a).trans (hF x).curve_ends.1)
              rw [(hF x).curve_ends.1]
              obtain ⟨q, hq, -⟩ := hx.2
              exact hq ▸ S.ne q
            refine eq_of_finish h3 hc
              ((h15 h3 (A (Fin.castSucc 0))).symm.trans (Eq.trans ?_ (h15 hc 0)))
            rw [turns_zero, add_zero]
            exact congrArg (K 0) h14
          exact_mod_cast show N (e (Fin.last k)) + 1 ≤ N c by omega
      have hk : (k : ℝ) ≤ N₀ := by
        exact_mod_cast (Nat.le_add_left k _).trans (hNk.trans (hN (hto hc)))
      have h12 : ∑ j : Fin (k + 1), |arcChange Θ left right c e A j.castSucc| ≤ (k + 1) * κ₁ := by
        refine (Finset.sum_le_card_nsmul _ _ κ₁ fun j _ => (h5 j).le).trans_eq ?_
        simp
      have h13 : ∑ i : Fin k, B (e i.castSucc) ≤ k * κ₁ := by
        refine (Finset.sum_le_card_nsmul _ _ κ₁ fun j _ => ?_).trans_eq ?_
        · rw [hB₁ (h2 j).1]
          exact (hB' _).2.le
        · simp
      rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc (f := fun i => B (e i)), h8, abs_zero,
        hB₂ (hto hc), if_neg h10]
      rw [hW] at h11 ⊢
      nlinarith

end Thin

end KnotContact
