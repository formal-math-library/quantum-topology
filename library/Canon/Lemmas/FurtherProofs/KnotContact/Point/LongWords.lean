/-
The long chords of discs with two positive chords between a thin knot and the origin.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Point.LongTrails
import Canon.Lemmas.FurtherProofs.KnotContact.Point.MixedDiscs
import Canon.Lemmas.FurtherProofs.KnotContact.Point.NearTrails
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.NormalTurns

/-!
# Long chords between two positive chords

A disc over a thin knot has a chord from the origin to a wide slice on top, and one back to the
origin, from the slice opposite to a narrow one next to the top, at its last puncture.  A long chord
at one of its other punctures joins these two slices at the same strands, if there are no others,
and the classes of the disc are those of the way along the knot.  If there are others, then it is
shorter than that chord.

## Main results

* `KnotContact.Thin.AxisKnot.eventually_long_lt`: a long chord beside others.
* `KnotContact.Thin.AxisKnot.eventually_long_eq`: a long chord that is alone.
* `KnotContact.Thin.AxisKnot.eventually_long_words`: both cases.
-/

open Filter Set Topology Braid Braid.ClosedBraid Multiplicative
open scoped ContDiff RealInnerProductSpace

noncomputable section

namespace KnotContact

open Compactness (Chord)
open LinkCoordinates

/-- **Two pure chords of a disc with two positive ones** are together at most as long as these. -/
theorem IsProductDisc.length_add_le {K : SpaceKnot} {p : Space} {J : Phase → Phase →L[ℝ] Phase}
    (hJ : IsCylindrical J) {R : ℝ} (hstd : ∀ x : Phase, x.2 ≠ 0 → R < ‖x.1‖ → ∀ v : Phase,
      J x v = (‖x.2‖⁻¹ • v.2, -(‖x.2‖ • v.1)))
    (hR : ∀ x ∈ conormalCone K ∪ fibreCone p, ‖x.1‖ ≤ R) (hK : HasMorseLinkChords K p)
    {a c : LinkChord K p} {E : LinkDisc K p J} (h : IsProductDisc a c E) {i j : Fin E.arity}
    (hij : i ≠ j) (hi : (E.chord i).IsPure) (hj : (E.chord j).IsPure) :
    (E.chord i).length + (E.chord j).length ≤ a.length + c.length := by
  obtain ⟨⟨-, h0, h1, h2, h3⟩, rfl, h4, -, -⟩ := h
  have h5 := E.isDisc.sum_action_le (c := (E.top, false))
    (e := fun i => (E.chord i, E.isPositive i)) hJ hstd hR hK
  set l : Fin E.arity := ⟨E.arity - 1, by omega⟩ with hl
  have hne {i : Fin E.arity} (hi : (E.chord i).IsPure) : i ≠ l := by
    rintro rfl
    obtain ⟨t, ht, -⟩ := hi.2
    exact hK.notMem t (ht.trans h2.2.1)
  have h6 (i : Fin E.arity) (hi : i ≠ l) :
      LinkChord.action (E.chord i, E.isPositive i) = (E.chord i).length := by
    rw [LinkChord.action, h3 i (lt_of_le_of_ne (by omega) (Fin.val_ne_of_ne hi)), cond_false]
  have h7 : LinkChord.action (E.chord l, E.isPositive l) = -c.length := by
    rw [LinkChord.action, h1, cond_true, h4 l (by simp [hl]; omega)]
  have h8 : ∑ k ∈ {i, j}, LinkChord.action (E.chord k, E.isPositive k) ≤
      ∑ k ∈ Finset.univ.erase l, LinkChord.action (E.chord k, E.isPositive k) := by
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun k hk _ => ?_
    · simp [Finset.insert_subset_iff, hne hi, hne hj]
    · rw [h6 k (Finset.ne_of_mem_erase hk)]
      exact (E.chord k).length_pos.le
  rw [Finset.sum_pair hij, h6 i (hne hi), h6 j (hne hj)] at h8
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ l), h7] at h5
  simp only [LinkChord.action, cond_false] at h5 h8
  linarith

namespace Thin

variable {n m : ℕ}

/-- Each strand of a knot has its parameters at a slice. -/
theorem Blocks.exists_hasNumber {β : Blocks n} (hρ : ∀ i j, (β.slot β.length).SameCycle i j) (q : ℕ)
    (i₀ : Fin n) (s : ZMod (2 * m)) (g : ℝ) (i : Fin n) : ∃ T, β.HasNumber q i₀ T s g i := by
  obtain ⟨k, hk⟩ := hρ i₀ (β.strandAt q s i)
  exact ⟨_, k, rfl, hk⟩

private theorem int_eq_zero {c : ℝ} (hc : 0 < c) {k : ℤ} (h : |c * k| < c) : k = 0 := by
  rw [abs_mul, abs_of_pos hc, mul_lt_iff_lt_one_right hc, ← Int.cast_abs] at h
  exact Int.abs_lt_one_iff.1 (by exact_mod_cast h)

/-- Two angles in one range. -/
private theorem eq_of_coe_eq {a b c d : ℝ} (ha : a ∈ Ico c d) (hb : b ∈ Ico c d)
    (hd : d - c = 2 * Real.pi) (h : (a : Real.Angle) = b) : a = b := by
  obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 h
  have h1 := int_eq_zero Real.two_pi_pos (k := k)
    (hk ▸ abs_lt.2 ⟨by linarith [ha.1, hb.2], by linarith [ha.2, hb.1]⟩)
  rw [h1, Int.cast_zero, mul_zero] at hk
  exact sub_eq_zero.1 hk

/-- A wide slice next to the narrow one after the step `s`. -/
private theorem Blocks.exists_beside {β : Blocks n} {q : ℕ} (hm : β.length * q = m) (hm0 : 0 < m)
    (s : ZMod (2 * m)) (i : Fin n) (w : Bool) :
    ∃ (t : ZMod (2 * m)) (k : Fin n) (G : ℝ),
      (bif w then AxisChord.toWide (s + 1) (β.renumber q s i) else .toWide s i) = .toWide t k ∧
      |G| = Real.pi / (2 * m) ∧ (bif w then t = s + 1 ∧ G < 0 else t = s ∧ k = i ∧ 0 < G) ∧
      ∀ i₀ T, β.HasNumber q i₀ T t 0 k →
        β.HasNumber q i₀ (T + G) (s + 1) (-(Real.pi / (2 * m))) (β.renumber q s i) := by
  have hu : 0 < Real.pi / (2 * m) := by positivity
  cases w with
  | false =>
    refine ⟨s, i, _, rfl, abs_of_pos hu, ⟨rfl, rfl, hu⟩, fun i₀ T hT => ?_⟩
    convert (Blocks.HasNumber.next hm hm0).2 (hT.add (Real.pi / (2 * m))) using 1
    field_simp
    ring
  | true =>
    exact ⟨s + 1, _, _, rfl, by rw [abs_neg, abs_of_pos hu], ⟨rfl, neg_lt_zero.2 hu⟩,
      fun i₀ T hT => by simpa using hT.add (-(Real.pi / (2 * m)))⟩

/-- **A long chord beside other ones** is shorter than the one between the strands of the two
positive chords. -/
theorem AxisKnot.eventually_long_lt (n : ℕ) {M : ℕ} (hM : 0 < M) {δ : ℝ}
    (hδ : δ ∈ Icc (1 / 2) (3 / 2)) (b c : ℝ) : ∀ᶠ q : ℕ in atTop, ∀ β : Blocks n, β.length = M →
      ∀ᶠ ε : ℝ in 𝓝[>] 0, β.IsClosed M → ∀ A : AxisKnot n (M * q), A.IsThin β q δ b c ε →
      HasMorseLinkChords A.knot 0 → (∀ s, ‖A.knot 0 s‖ ≤ 3) →
      ∀ J : Phase → Phase →L[ℝ] Phase, IsCylindrical J → (∀ x : Phase, x.2 ≠ 0 → 3 < ‖x.1‖ →
        ∀ v : Phase, J x v = (‖x.2‖⁻¹ • v.2, -(‖x.2‖ • v.1))) →
      ∀ (E : LinkDisc A.knot 0 J) s i j (w : Bool),
      IsProductDisc (A.axisName (bif w then .toWide (s + 1) (β.renumber q s i) else .toWide s i))
        (A.axisName (.fromNarrow (opposite (s + 1)) j)) E → 2 < E.arity → ∀ a, (E.chord a).IsPure →
      (E.chord a).length < (A.name (.c (opposite (s + 1)) (β.renumber q s i) j)).length := by
  obtain ⟨D, g, hg, hstrands⟩ := Blocks.exists_strands n hM hδ b c
  filter_upwards [hstrands (g / 8) (by positivity), eventually_gt_atTop 0] with q hq hq0 β hβM
  obtain rfl := hβM
  have hm : 0 < β.length * q := Nat.mul_pos hM hq0
  obtain ⟨hD, hgap, hslow, -⟩ := hq β _ _ rfl rfl rfl
  set r := ripple (β.length * q) b (b ^ 2) (β.radius δ)
  set z := ripple (β.length * q) b 0 fun i θ => β.height δ i θ + c
  by_cases hsl : IsSliced (β.length * q) (β.slot β.length) r z
  swap
  · exact .of_forall fun ε _ A hA => absurd hA.isSliced hsl
  obtain ⟨C, -, hC⟩ := hsl.exists_isTame hm
  have hsmall : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε * D ^ 2 < g / 4 :=
    ((continuous_id.mul continuous_const).tendsto' (0 : ℝ) 0 (by simp) |>.mono_left
      nhdsWithin_le_nhds).eventually_lt_const (by positivity)
  filter_upwards [self_mem_nhdsWithin, hsmall, IsSteep.eventually_length hm C g D]
    with ε (hε : 0 < ε) hεD hlen hβ A hA hnd hR J hJ hstd E s i j w hE hcard a ha
  have hR' : ∀ x ∈ conormalCone A.knot ∪ fibreCone 0, ‖x.1‖ ≤ 3 := by
    rintro x (⟨-, s, hs, -⟩ | hx)
    · exact hs ▸ hR s
    · rw [hx.1, norm_zero]
      norm_num
  -- another short chord
  obtain ⟨a', ha', hne⟩ : ∃ a', (E.chord a').IsPure ∧ a ≠ a' := by
    obtain ha' | ha' := eq_or_ne a.val 0
    · exact ⟨⟨1, by omega⟩, hE.2.2.2.1 _ (show 1 + 1 < E.arity by omega),
        fun h => by simp [h] at ha'⟩
    · exact ⟨⟨0, by omega⟩, hE.2.2.2.1 _ (show 0 + 1 < E.arity by omega),
        fun h => ha' (congrArg Fin.val h)⟩
  obtain ⟨h1, -⟩ := hlen hC.toIsSteep hD hgap A.knot ⟨_, hA.knot_eq⟩
    (.ofReebChord ((E.chord a').toReebChord ha'))
  have h2 := hE.length_add_le hJ hstd hR' hnd hne ha ha'
  -- the parameters of the ends
  have hloop := hsl.toIsConfLoop
  set u := Real.pi / (2 * (β.length * q : ℕ)) with hu
  have hnarrow (s : ZMod (2 * (β.length * q))) : narrowAngle s = wideAngle s + -u := by
    rw [narrowAngle, wideAngle]
    ring
  obtain ⟨t, k, G, ht, hG, -, hnext⟩ := Blocks.exists_beside (β := β) rfl hm s i w
  obtain ⟨S, hS⟩ := Blocks.exists_hasNumber hβ.sameCycle q ⟨0, hA.pos⟩ (opposite (s + 1)) (-u) j
  obtain ⟨T, hT⟩ := Blocks.exists_hasNumber hβ.sameCycle q ⟨0, hA.pos⟩ t 0 k
  have hF := hnext _ _ hT
  rw [ht] at h2
  replace hT : (A.axisName (.toWide t k)).length = ‖point r z ε ⟨0, hA.pos⟩ T‖ := by
    obtain ⟨h3, h4⟩ := hA.isAxisNaming.isToKnot (.toWide t k) trivial
    rw [LinkChord.length_eq, h3.1.1, sub_zero, h4, hT.point_eq hloop, add_zero]
    rfl
  have h3 : (A.axisName (.fromNarrow (opposite (s + 1)) j)).length =
      ‖point r z ε ⟨0, hA.pos⟩ S‖ := by
    obtain ⟨h3, h4⟩ := hA.isAxisNaming.isFromKnot (.fromNarrow (opposite (s + 1)) j) id
    rw [LinkChord.length_eq, h3.2.1, zero_sub, norm_neg, h4, hS.point_eq hloop, ← hnarrow]
    rfl
  have h4 : (A.name (.c (opposite (s + 1)) (β.renumber q s i) j)).length =
      ‖point r z ε ⟨0, hA.pos⟩ (T + G) - point r z ε ⟨0, hA.pos⟩ S‖ := by
    refine (((A.name _).toLinkChord 0).length_eq).trans ?_
    have h5 := hA.isNaming.finish (.c (opposite (s + 1)) (β.renumber q s i) j)
    have h6 := hA.isNaming.start (.c (opposite (s + 1)) (β.renumber q s i) j)
    simp only [SlicedChord.finishAt, SlicedChord.startAt, opposite_opposite] at h5 h6
    rw [hF.point_eq hloop, hS.point_eq hloop, ← hnarrow, ← hnarrow]
    exact congrArg norm (congrArg₂ _ h5 h6)
  have h5 := norm_point_add_norm_point_le hε (hsl.toIsConfLoop.pos _) (fun θ => (hD _ θ).2)
    (i := ⟨0, hA.pos⟩) (S := S) (S' := S) (T := T + G) (T' := T)
    (Blocks.Joins.coe_eq_add_pi hm (y := .c (opposite (s + 1)) (β.renumber q s i) j)
      ⟨hS, by rwa [opposite_opposite]⟩ trivial)
  have h6 := abs_le.1 (hslow ⟨0, hA.pos⟩ (T + G) T (by
    rw [add_sub_cancel_left, hG]
    have : (0 : ℝ) < (β.length * q : ℕ) := Nat.cast_pos.2 hm
    gcongr
    linarith)).1
  rw [← hT, ← h3, ← h4] at h5
  change _ ≤ (E.chord a').length at h1
  have h7 := mul_le_mul_of_nonneg_left h6.1 hε.le
  have h8 := mul_lt_mul_of_pos_left hεD hε
  linarith [mul_pos hε hg]

/-- **A long chord that is alone** between the two positive chords of a disc. -/
theorem AxisKnot.eventually_long_eq (n : ℕ) {M : ℕ} (hM : 0 < M) (δ b c : ℝ) :
    ∀ᶠ q : ℕ in atTop, ∀ β : Blocks n, β.length = M → ∀ᶠ ε : ℝ in 𝓝[>] 0, β.IsClosed M →
      ∀ A : AxisKnot n (M * q), A.IsThin β q δ b c ε → HasMorseLinkChords A.knot 0 →
      (∀ s, ‖A.knot 0 s‖ < 2) →
      ∀ J : ℕ → Phase → Phase →L[ℝ] Phase, StructureTendsto 3 J modelStructure →
      (∀ j, IsCylindrical (J j)) → ∀ᶠ k in atTop,
      ∀ (E : LinkDisc A.knot 0 (J k)) s i j (w : Bool),
      IsProductDisc (A.axisName (bif w then .toWide (s + 1) (β.renumber q s i) else .toWide s i))
        (A.axisName (.fromNarrow (opposite (s + 1)) j)) E → E.arity = 2 →
      ∀ a s' x y, E.chord a = (A.name (.c s' x y)).toLinkChord 0 →
      s' = opposite (s + 1) ∧ x = β.renumber q s i ∧ y = j ∧
        ∀ γ γ' : Fin 1 → Multiplicative (ℤ × ℤ),
          E.HasKnotWord A.coordinates.normal A.coord 0 γ Fin.elim0 →
          E.HasKnotWord A.coordinates.normal A.coord 1 γ' Fin.elim0 →
          γ 0 = (A.choice β fun _ _ => 1).passageAt s i (!w) ∧ γ' 0 = 1 := by
  filter_upwards [eventually_gt_atTop 1] with q hq1 β hβM
  by_cases hsl : IsSliced (M * q) (β.slot M) (ripple (M * q) b (b ^ 2) (β.radius δ))
    (ripple (M * q) b 0 fun i θ => β.height δ i θ + c) ∧
      ∀ i, IsWave (M * q) (ripple (M * q) b (b ^ 2) (β.radius δ) i)
  swap
  · exact .of_forall fun ε _ A hA => absurd ⟨hβM ▸ hA.isSliced, hA.isWave⟩ hsl
  obtain ⟨hsl, hwave⟩ := hsl
  obtain rfl : β.length = M := hβM
  have hm1 : 1 < β.length * q := by nlinarith
  have hm : 0 < β.length * q := by omega
  obtain ⟨C, htame, hsteep⟩ := hsl.exists_isTame_of_isWave hm hwave
  filter_upwards [self_mem_nhdsWithin, IsTame.eventually_long_trail (n := n) hm C,
    eventually_all.2 fun i => hsl.eventually_slice_axis hm (hwave i),
    Blocks.eventually_hasEnds (β := β) (q := q) hm C one_pos,
    IsSteep.eventually_level (n := n) (m := β.length * q) C one_pos]
    with ε (hε : 0 < ε) htrail hcrit hends hlevel hβ A hA hnd hK2 J hJ hJn
  have hK3 (s) : ‖A.knot 0 s‖ ≤ 3 := (hK2 s).le.trans (by norm_num)
  have hF (c) := (hA.isChordFraming c).2.1
  filter_upwards [hJ.eventually_isModelTrail hJn hnd hK3 hA.continuous_angle hA.hasAngle hF]
    with k hk E s i j w hE hcard a s' x y hxy
  set r := ripple (β.length * q) b (b ^ 2) (β.radius δ)
  set z := ripple (β.length * q) b 0 fun i θ => β.height δ i θ + c
  set i₀ : Fin n := ⟨0, hA.pos⟩
  set F := A.framing
  obtain ⟨t, k₀, G, ht, hG, hG', hnext⟩ := Blocks.exists_beside (β := β) rfl hm s i w
  rw [ht] at hE
  obtain ⟨⟨h0, h1, h2, h3, h4⟩, h5, h6, h7, -⟩ := hE
  set d := (A.name (.c s' x y)).toLinkChord 0
  set u := A.axisName (.fromNarrow (opposite (s + 1)) j)
  have hd : d.IsPure := ReebChord.isPure_toLinkChord _
  obtain ⟨hu, hu'⟩ := hA.isAxisNaming.isFromKnot (.fromNarrow (opposite (s + 1)) j) id
  have hloop := hsl.toIsConfLoop
  set v := Real.pi / (2 * (β.length * q : ℕ)) with hv0
  have hv : 0 < v := by positivity
  have hv2 : Real.pi / (β.length * q : ℕ) = 2 * v := by
    rw [hv0]
    field_simp
  have hnarrow (s : ZMod (2 * (β.length * q))) : narrowAngle s = wideAngle s + -v := by
    rw [narrowAngle, wideAngle]
    ring
  have hnum {T} (hT : point r z ε i₀ T = u.start.1) :
      β.HasNumber q i₀ T (opposite (s + 1)) (-v) j := by
    refine .of_point hloop hε ((hT.trans hu').trans ?_)
    rw [← hnarrow]
    rfl
  obtain ⟨B, hB⟩ := (E.isFramedDisc hA.isChordFraming).exists_hasClasses E.puncture_strictMono
  replace hends (a a') := hends htame A.knot 0 i₀ hA.knot_eq A.name hA.isNaming A.coordinates
    A.angle hA.continuous_angle hA.hasAngle (fun c => F (c.toReebChord.toLinkChord 0))
      (fun c => hF _) (.c s' x y) a a'
  have key {l : ℕ} (e : Fin l → LinkChord A.knot 0 × Bool) (B : Fin (l + 1) → Fin 3 → ℤ)
      (hl : l = 2) (h8 : e ⟨0, by omega⟩ = (d, false)) (h9 : e ⟨1, by omega⟩ = (u, true))
      (h10 : A.coordinates.IsLinkClass (J k) F (E.top, false) l e B) :
      |n * ((F d).left + turns (B ⟨0, by omega⟩)) 0 - n * (F E.top).left 0| ≤
          Real.pi / (β.length * q : ℕ) ∧
        |A.angle ((F d).left + turns (B ⟨0, by omega⟩)) - A.angle (F E.top).left| < 3 ∧
        n * ((F u).right + turns (B ⟨1, by omega⟩)) 0 - n * (F d).right 0 = 0 ∧
        |A.angle ((F u).right + turns (B ⟨1, by omega⟩)) - A.angle (F d).right| < 2 := by
    subst hl
    obtain rfl : e = ![(d, false), (u, true)] := funext (Fin.forall_fin_two.2 ⟨h8, h9⟩)
    have h11 := hk _ _ _ B ?_ h10
    · rw [List.ofFn_succ, List.ofFn_succ, List.ofFn_zero] at h11
      change IsModelTrail n A.angle F _ [(∑ j ∈ {0}, _, (d, false)), (∑ j ∈ {0, 1}, _, (u, true))] _
        at h11
      rw [Finset.sum_singleton, Finset.sum_pair (by decide)] at h11
      obtain ⟨h12, h13, h14, h15⟩ := htrail htame hwave hsteep hcrit A.knot i₀ hA.knot_eq hnd hK2
        A.coordinates A.angle hA.continuous_angle hA.hasAngle F hF E.top d u _ _ _ h0 hd
        (one_le_two.trans ((hends 0 0).long trivial).1) hu (fun t ht => by
          rw [(hnum ((hA.knot_eq t).symm.trans ht)).cos_eq hm]
          norm_num) h11
      rw [Prod.fst_add, add_eq_left] at h14
      rw [Prod.snd_add, add_sub_cancel_left] at h15
      exact ⟨h12, h13, h14, h15⟩
    · refine Fin.forall_fin_two.2 ⟨fun h11 => by simp at h11, fun _ => ⟨hu, Fin.forall_fin_two.2
        ⟨fun _ => ⟨Fin.zero_lt_one, rfl, hd⟩, fun h11 => absurd rfl h11⟩⟩⟩
  have ha : a = ⟨0, by omega⟩ := Fin.ext (by
    by_contra (h8 : (a : ℕ) ≠ 0)
    have h9 := hxy.symm.trans (h6 a (by omega))
    exact LinkChord.LeavesKnot.not_isPure (x := (u, true)) hu A.coordinates.ne (h9 ▸ hd))
  obtain ⟨h8, h9, h10, h11⟩ := key (fun i => (E.chord i, E.isPositive i)) B hcard
    (Prod.ext (ha ▸ hxy) (h4 _ (by simp [hcard]))) (Prod.ext (h6 _ (by simp [hcard]))
      ((congrArg E.isPositive (Fin.ext (show 1 = E.arity - 1 by omega))).trans h2))
    ⟨E.puncture, E.toFun, E.isDisc, hB⟩
  set T₀ := n * (F E.top).left 0
  set T₁ := n * ((F d).left + turns (B ⟨0, by omega⟩)) 0
  -- the slice and the strand of the ends
  have hleft (a) := LinkCoordinates.torusPoint_endFraming hF (x := (E.top, false)) h0.2 a
  have hright (a) := LinkCoordinates.torusPoint_endFraming hF (x := (u, true)) hu.1 a
  have hT₀ : β.HasNumber q i₀ T₀ t 0 k₀ := by
    have h12 := hleft 0
    rw [turns_zero, add_zero] at h12
    refine .of_point hloop hε (((hA.knot_eq _).symm.trans (congrArg Prod.fst h12)).trans ?_)
    change E.top.finish.1 = _
    rw [h5, (hA.isAxisNaming.isToKnot (.toWide t k₀) trivial).2, add_zero]
    rfl
  have h12 (a) := (hends 0 a).joins
  simp only [turns_zero, add_zero] at h12
  obtain ⟨hs', hy⟩ : s' = opposite (s + 1) ∧ y = j := by
    have h13 : β.HasNumber q i₀ _ _ _ _ :=
      hnum ((hA.knot_eq _).symm.trans (congrArg Prod.fst (hright (B ⟨1, by omega⟩))))
    have h14 : n * ((endFraming F (u, true)).left + turns (B ⟨1, by omega⟩)) 0 =
      n * (F d).right 0 := sub_eq_zero.1 h10
    rw [h14] at h13
    obtain ⟨h15, -, h16⟩ | ⟨-, h15, -⟩ := h13.eq_or_eq rfl hm (by rw [abs_neg, abs_of_pos hv])
      (h12 0).1 (.inl rfl)
    exacts [⟨h15, h16⟩, absurd h15 (by linarith)]
  have h13 : β.HasNumber q i₀ T₁ (s + 1) (-v) x := by
    have h14 : opposite s' = s + 1 := by rw [hs', opposite_opposite]
    exact h14 ▸ (h12 (B ⟨0, by omega⟩)).2
  have h14 : T₁ = T₀ + G := by
    have h15 := hT₀.add (T₁ - T₀)
    rw [add_sub_cancel, zero_add] at h15
    obtain ⟨l, h16, h17⟩ := h15.exists_int hm h13
    have h18 := abs_le.1 h8
    rw [h17, hv2] at h18
    have h19 : l = 0 ∨ l = 1 := by
      have h19 : (-1 : ℝ) < l := by nlinarith
      have h20 : (l : ℝ) < 2 := by nlinarith
      have h21 : -1 < l := by exact_mod_cast h19
      have h22 : l < 2 := by exact_mod_cast h20
      omega
    have : Fact (1 < 2 * (β.length * q)) := ⟨by omega⟩
    rw [← sub_eq_iff_eq_add', h17, hv2]
    cases w with
    | false =>
      obtain ⟨rfl, -, h20⟩ := hG'
      obtain rfl := h19.resolve_left fun h => by simp [h] at h16
      rw [abs_of_pos h20] at hG
      rw [hG]
      push_cast
      ring
    | true =>
      obtain ⟨rfl, h20⟩ := hG'
      obtain rfl := h19.resolve_right fun h => by simp [h] at h16
      rw [abs_of_neg h20] at hG
      rw [← hG]
      push_cast
      ring
  have hx : x = β.renumber q s i := h13.unique (h14 ▸ hnext _ _ hT₀)
  refine ⟨hs', hx, hy, fun γ γ' hγ hγ' => ?_⟩
  rw [(hγ.eq (E.hasKnotWord hA.isEndCoordinates hA.isChordFraming hB (lo := 0) (m := 0)
    (b := Fin.elim0) (by omega)
    (fun i => i.elim0) h0.2)).1, (hγ'.eq (E.hasKnotWord hA.isEndCoordinates hA.isChordFraming hB
      (lo := 1) (m := 0) (b := Fin.elim0) (by omega) (fun i => i.elim0) (by
        rw [LinkDisc.arcSource, dif_pos (by simp)]
        have h15 : E.isPositive ⟨0, by omega⟩ = false := h4 _ (by simp [hcard])
        have h16 : E.chord ⟨0, by omega⟩ = d := ha ▸ hxy
        simp only [Nat.sub_self]
        rw [h15, h16]
        exact hd.1))).1]
  -- the ways along the knot
  have hturns (v : Fin 3 → ℝ) (a : Fin 3 → ℤ) :
      n * (v + turns a) 0 = n * v 0 + 2 * Real.pi * n * a 0 := by
    simp [turns]
    ring
  have h15 := hT₀.class_eq hβ.sameCycle rfl hm1 hq1 (hA.isAxisFraming.left_mem _ h0.2).1
    (hA.isAxisFraming.left_mem _ hd.2).1 hG (.of_point hloop hε (by
      have h15 := (hends 0 0).finish.trans (hends 0 (B ⟨0, by omega⟩)).finish.symm
      have h16 := (hT₀.add G).point_eq hloop ε
      rw [turns_zero, add_zero] at h15
      rw [zero_add, ← h14] at h16
      exact h15.trans h16)) ((hturns _ _).symm.trans h14)
  have h16 : B ⟨1, by omega⟩ 0 = 0 := by
    have h16 := (hA.isAxisFraming.right_mem u hu.1).1
    have h17 := (hA.isAxisFraming.right_mem d hd.1).1
    have h18 : (0 : ℝ) < n := Nat.cast_pos.2 hA.pos
    rw [hturns] at h10
    rw [mem_Ico] at h16 h17
    exact int_eq_zero (c := 2 * Real.pi * n) (by positivity)
      (abs_lt.2 ⟨by linarith, by linarith⟩)
  -- the angles
  have hpi := Real.pi_gt_three
  obtain ⟨-, -, ψ, hψ, h17, h18⟩ := (hends 0 0).long trivial
  simp only [turns_zero, add_zero] at h17 h18
  rw [abs_le] at hψ
  have h19 : A.angle (F d).left = ψ := eq_of_coe_eq (hA.isAxisFraming.left_mem d hd.2).2
    ⟨by linarith, by linarith⟩ (by ring) h17
  have h20 : A.angle (F d).right = Real.pi - ψ := eq_of_coe_eq (hA.isAxisFraming.right_mem d hd.1).2
    ⟨by linarith, by linarith⟩ (by ring) h18
  have hlev {v : Fin 3 → ℝ} {x : Phase} {a : ℝ}
      (hx : torusPoint A.knot A.coordinates.normal (v 0) (v 1) = x) (hn : ‖x.2‖ = 1)
      (ha : x.1 = a • x.2) := hlevel htame.toIsSteep i₀ _ _ a x.2 hn (hx ▸ hA.hasAngle v)
        ((hA.knot_eq _).symm.trans ((congrArg Prod.fst hx).trans ha))
  have h21 : |A.angle (F E.top).left| < 1 := by
    have h21 := hleft 0
    rw [turns_zero, add_zero] at h21
    obtain ⟨φ, hφ, l, hl⟩ := (hlev h21 (Chord.ofLinkChord E.top).norm_start (a := E.top.length) (by
      change E.top.start.1 + E.top.length • E.top.start.2 = _
      rw [h0.1.1, zero_add]
      rfl)).1 E.top.length_pos
    rw [abs_lt] at hφ
    exact eq_of_coe_eq (hA.isAxisFraming.left_mem _ h0.2).2 ⟨by linarith, by linarith⟩ (by ring)
      (Real.Angle.angle_eq_iff_two_pi_dvd_sub.2 ⟨l, sub_eq_iff_eq_add'.2 hl⟩) ▸ abs_lt.2 hφ
  have h22 : |A.angle (F u).right - Real.pi| < 1 := by
    have h22 := hright 0
    rw [turns_zero, add_zero] at h22
    obtain ⟨φ, hφ, l, hl⟩ := (hlev h22 (Chord.ofLinkChord u).norm_start (a := -u.length) (by
      have h23 : u.start.1 + u.length • u.start.2 = 0 := hu.2.1
      rw [neg_smul]
      exact eq_neg_of_add_eq_zero_left h23)).2 (neg_lt_zero.2 u.length_pos)
    rw [abs_lt] at hφ
    have h23 : A.angle (F u).right = Real.pi - φ := eq_of_coe_eq
      (hA.isAxisFraming.right_mem _ hu.1).2 ⟨by linarith, by linarith⟩ (by ring)
      (Real.Angle.angle_eq_iff_two_pi_dvd_sub.2 ⟨l, sub_eq_iff_eq_add'.2 hl⟩)
    rw [h23]
    exact abs_lt.2 ⟨by linarith, by linarith⟩
  have hexp : β.loopClass 1 = β.exponent := BraidGroup.toAdd_exponentSum_mk _
  rw [hA.angle_add_turns] at h9 h11
  rw [abs_lt] at h9 h11 h21 h22
  have h23 : B ⟨0, by omega⟩ 1 = β.exponent * B ⟨0, by omega⟩ 0 := by
    rw [← hexp, eq_comm, ← sub_eq_zero]
    refine int_eq_zero Real.two_pi_pos (abs_lt.2 ?_)
    push_cast
    constructor <;> linarith
  have h24 : B ⟨1, by omega⟩ 1 = β.exponent * B ⟨1, by omega⟩ 0 := by
    rw [← hexp, eq_comm, ← sub_eq_zero]
    refine int_eq_zero Real.two_pi_pos (abs_lt.2 ?_)
    push_cast
    constructor <;> linarith
  refine ⟨AxisKnot.ofAdd_eq_passageAt (h15.trans ?_) h23, ?_⟩
  · cases w with
    | false => simp [hG'.1, hG'.2.1, hG'.2.2]
    | true => simp [hG'.2.le]
  · rw [h16, mul_zero] at h24
    exact congrArg ofAdd (Prod.ext h16 h24)

/-- **The long chords of discs with two positive ones** next to the opposite slice: the one that may
be alone, and shorter ones. -/
theorem AxisKnot.eventually_long_words (n : ℕ) {M : ℕ} (hM : 0 < M) {δ : ℝ}
    (hδ : δ ∈ Icc (1 / 2) (3 / 2)) (b c : ℝ) : ∀ᶠ q : ℕ in atTop, ∀ᶠ ε : ℝ in 𝓝[>] 0,
      ∀ β : Blocks n, β.IsClosed M → ∀ A : AxisKnot n (M * q), A.IsThin β q δ b c ε →
      HasMorseLinkChords A.knot 0 → (∀ s, ‖A.knot 0 s‖ < 2) →
      ∀ J : ℕ → Phase → Phase →L[ℝ] Phase, StructureTendsto 3 J modelStructure →
      (∀ j, IsCylindrical (J j)) → ∀ᶠ k in atTop,
      ∀ (E : LinkDisc A.knot 0 (J k)) s i j (w : Bool),
      IsProductDisc (A.axisName (bif w then .toWide (s + 1) (β.renumber q s i) else .toWide s i))
        (A.axisName (.fromNarrow (opposite (s + 1)) j)) E →
      ∀ a s' x y, E.chord a = (A.name (.c s' x y)).toLinkChord 0 →
        2 < E.arity ∧ (A.name (.c s' x y)).length <
            (A.name (.c (opposite (s + 1)) (β.renumber q s i) j)).length ∨
          E.arity = 2 ∧ s' = opposite (s + 1) ∧ x = β.renumber q s i ∧ y = j ∧
            ∀ γ γ' : Fin 1 → Multiplicative (ℤ × ℤ),
              E.HasKnotWord A.coordinates.normal A.coord 0 γ Fin.elim0 →
              E.HasKnotWord A.coordinates.normal A.coord 1 γ' Fin.elim0 →
              γ 0 = (bif w then 1 else (A.choice β fun _ _ => 1).passage s i) ∧ γ' 0 = 1 := by
  filter_upwards [eventually_long_lt n hM hδ b c, eventually_long_eq n hM δ b c] with q hlt heq
  have hfin : {β : Blocks n | β.length = M}.Finite := List.finite_length_eq _ M
  filter_upwards [(eventually_all_finite hfin).2 fun β hβ => hlt β hβ,
    (eventually_all_finite hfin).2 fun β hβ => heq β hβ] with ε hlt heq β hβ A hA hnd hR J hJ hJn
  filter_upwards [heq β hβ.length_eq hβ A hA hnd hR J hJ hJn] with k hk E s i j w hE a s' x y hxy
  obtain h | h : 2 < E.arity ∨ E.arity = 2 := by
    have h1 : (a : ℕ) + 1 ≠ E.arity := fun h1 => by
      have h2 := hxy.symm.trans (hE.2.2.1 a h1)
      exact LinkChord.LeavesKnot.not_isPure (x := (A.axisName _, true))
        (hA.isAxisNaming.isFromKnot (.fromNarrow (opposite (s + 1)) j) id).1 A.coordinates.ne
        (h2 ▸ ReebChord.isPure_toLinkChord _)
    omega
  · refine .inl ⟨h, ?_⟩
    have h1 := hlt β hβ.length_eq hβ A hA hnd (fun s => (hR s).le.trans (by norm_num)) (J k) (hJn k)
      (fun x hx hx' v => by rw [hJ.far k x hx hx'.le, modelStructure_apply hx hx'.le]) E s i j w hE
      h a (hxy ▸ ReebChord.isPure_toLinkChord _)
    rwa [hxy] at h1
  · obtain ⟨h1, h2, h3, h4⟩ := hk E s i j w hE h a s' x y hxy
    refine .inr ⟨h, h1, h2, h3, fun γ γ' hγ hγ' => ?_⟩
    cases w <;> exact h4 γ γ' hγ hγ'

end Thin

end KnotContact

end
