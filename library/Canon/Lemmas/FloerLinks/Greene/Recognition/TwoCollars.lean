/-
The complement of two disjoint bands of a surface.
-/
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Connected.LocallyPathConnected
import Mathlib.Analysis.Convex.PathConnected

/-!
# The complement of two bands

Two collared curves of a surface, neither of which separates, are together non-separating if
the angle across the collar of the first has no lift on the complement of the second.

## Main results

* `FloerLinks.Greene.joinedIn_compl_band`: the complement of one band;
* `FloerLinks.Greene.joinedIn_compl_bands`: the complement of the two bands.
-/

open Set Topology
open scoped Real

noncomputable section

namespace FloerLinks.Greene

variable {T : Type*} [TopologicalSpace T]

/-- A locally constant predicate on a preconnected open set is constant on it. -/
theorem iff_of_eventually_iff {Y : Set T} (hY : IsPreconnected Y) {P : T → Prop}
    (h : ∀ x ∈ Y, ∀ᶠ y in 𝓝 x, (P y ↔ P x)) {x y : T} (hx : x ∈ Y) (hy : y ∈ Y) : P x ↔ P y := by
  classical
  have hc : ContinuousOn (fun z => decide (P z)) Y := fun z hz => ContinuousAt.continuousWithinAt
    (Filter.EventuallyEq.continuousAt (y := decide (P z))
      ((h z hz).mono fun w hw => by simp [hw]))
  simpa using hY.constant hc hx hy

/-- The parameter across the band, clamped to it. -/
def bandParam (s : ℝ) : ℝ := max 0 (min 1 ((s + 1) / 2))

/-- The parameter across the band is continuous. -/
theorem continuous_bandParam : Continuous bandParam := by
  unfold bandParam; fun_prop

/-- Left of the band the parameter is `0`. -/
theorem bandParam_of_le {s : ℝ} (h : s ≤ -1) : bandParam s = 0 :=
  max_eq_left (min_le_of_right_le (by linarith))

/-- Right of the band the parameter is `1`. -/
theorem bandParam_of_ge {s : ℝ} (h : 1 ≤ s) : bandParam s = 1 := by
  simp [bandParam, min_eq_left (show (1 : ℝ) ≤ (s + 1) / 2 by linarith)]

variable [LocallyPathConnectedSpace T] {q : Circle × ℝ → T}

/-- In an open set nearby points are joined. -/
theorem eventually_joinedIn {G : Set T} (hG : IsOpen G) {x : T} (hx : x ∈ G) :
    ∀ᶠ y in 𝓝 x, JoinedIn G x y :=
  (hG.pathComponentIn x).mem_nhds (mem_pathComponentIn_self hx)

omit [LocallyPathConnectedSpace T] in
/-- Images of path connected sets give joined points. -/
theorem joinedIn_image {G : Set T} {A : Type*} [TopologicalSpace A] {f : A → T} (hf : Continuous f)
    {s : Set A} (hs : IsPathConnected s) (h : MapsTo f s G) {a b : A} (ha : a ∈ s) (hb : b ∈ s) :
    JoinedIn G (f a) (f b) :=
  ((hs.image hf).joinedIn _ (mem_image_of_mem f ha) _ (mem_image_of_mem f hb)).mono h.image_subset

/-- One half of a collar is path connected. -/
theorem isPathConnected_collarHalf {s : Set ℝ} (hs : Convex ℝ s) (hne : s.Nonempty) :
    IsPathConnected ((univ : Set Circle) ×ˢ s) :=
  IsPathConnected.prod (isPathConnected_univ) (hs.isPathConnected hne)

/-- **One band.** If the middle of a collar does not separate, neither does the band. -/
theorem joinedIn_compl_band (hq : IsOpenEmbedding q)
    (hS : IsClosed (q '' (univ ×ˢ Icc (-1) 1)))
    (hR : IsPreconnected (q '' (univ ×ˢ {0}))ᶜ) {x y : T} (hx : x ∉ q '' (univ ×ˢ Icc (-1) 1))
    (hy : y ∉ q '' (univ ×ˢ Icc (-1) 1)) : JoinedIn (q '' (univ ×ˢ Icc (-1) 1))ᶜ x y := by
  classical
  set S := q '' (univ ×ˢ Icc (-1 : ℝ) 1)
  have hmem : ∀ z s, q (z, s) ∈ S ↔ s ∈ Icc (-1 : ℝ) 1 := fun z s => by
    simp [S, hq.injective.mem_set_image]
  have hp : ∀ s ∈ Ioi (0 : ℝ), ∀ z, q (z, s) ∉ S → JoinedIn Sᶜ (q (1, 2)) (q (z, s)) := by
    intro s hs z hz
    rw [hmem] at hz
    exact joinedIn_image hq.continuous (isPathConnected_collarHalf (convex_Ioi 1) nonempty_Ioi)
      (fun p hp' => by simpa [hmem] using fun _ => hp'.2) ⟨mem_univ _, by norm_num⟩
      ⟨mem_univ _, show (1 : ℝ) < s from not_le.1 fun h => hz ⟨by linarith [mem_Ioi.1 hs], h⟩⟩
  have hm : ∀ s ∈ Iio (0 : ℝ), ∀ z, q (z, s) ∉ S → JoinedIn Sᶜ (q (1, -2)) (q (z, s)) := by
    intro s hs z hz
    rw [hmem] at hz
    exact joinedIn_image hq.continuous (isPathConnected_collarHalf (convex_Iio (-1)) nonempty_Iio)
      (fun p hp' => by simpa [hmem] using fun h => absurd hp'.2 (not_lt.2 h))
      ⟨mem_univ _, by norm_num⟩
      ⟨mem_univ _, show s < -1 from not_le.1 fun h => hz ⟨h, by linarith [mem_Iio.1 hs]⟩⟩
  let A := q '' (univ ×ˢ Ioi 0)
  let B := q '' (univ ×ˢ Iio 0)
  have hAo : IsOpen A := hq.isOpenMap _ (isOpen_univ.prod isOpen_Ioi)
  have hBo : IsOpen B := hq.isOpenMap _ (isOpen_univ.prod isOpen_Iio)
  have hAB : ∀ z ∈ A, z ∉ B := by
    rintro _ ⟨⟨z, s⟩, ⟨-, hs⟩, rfl⟩ h
    have hs' : 0 < s := hs
    have : s < 0 := ((hq.injective.mem_set_image).1 h).2
    linarith
  let P : T → Prop := fun z => if z ∈ A then JoinedIn Sᶜ x (q (1, 2))
    else if z ∈ B then JoinedIn Sᶜ x (q (1, -2)) else JoinedIn Sᶜ x z
  have hPG : ∀ z, z ∉ S → (P z ↔ JoinedIn Sᶜ x z) := by
    intro z hz
    simp only [P]
    split_ifs with h1 h2
    · obtain ⟨⟨w, s⟩, ⟨-, hs⟩, rfl⟩ := h1
      exact ⟨fun h => h.trans (hp s hs w hz), fun h => h.trans (hp s hs w hz).symm⟩
    · obtain ⟨⟨w, s⟩, ⟨-, hs⟩, rfl⟩ := h2
      exact ⟨fun h => h.trans (hm s hs w hz), fun h => h.trans (hm s hs w hz).symm⟩
    · rfl
  have hloc : ∀ z ∈ (q '' (univ ×ˢ {0}))ᶜ, ∀ᶠ w in 𝓝 z, (P w ↔ P z) := by
    intro z hz
    by_cases hzS : z ∈ S
    · obtain ⟨⟨c, s⟩, ⟨-, hs⟩, rfl⟩ := hzS
      rcases lt_trichotomy s 0 with hs0 | rfl | hs0
      · filter_upwards [hBo.mem_nhds (mem_image_of_mem q ⟨mem_univ c, hs0⟩)] with w hw
        have hzB : q (c, s) ∈ B := mem_image_of_mem q ⟨mem_univ c, hs0⟩
        have h1 : w ∉ A := fun h => hAB w h hw
        have h2 : q (c, s) ∉ A := fun h => hAB _ h hzB
        simp [P, hw, hzB, h1, h2]
      · exact absurd ⟨(c, 0), ⟨mem_univ _, rfl⟩, rfl⟩ hz
      · filter_upwards [hAo.mem_nhds (mem_image_of_mem q ⟨mem_univ c, hs0⟩)] with w hw
        have hzA : q (c, s) ∈ A := mem_image_of_mem q ⟨mem_univ c, hs0⟩
        simp [P, hw, hzA]
    · filter_upwards [hS.isOpen_compl.mem_nhds hzS, eventually_joinedIn hS.isOpen_compl hzS]
        with w hw hj
      rw [hPG w hw, hPG z hzS]
      exact ⟨fun h => h.trans hj.symm, fun h => h.trans hj⟩
  have hSR : ∀ z ∉ S, z ∈ (q '' (univ ×ˢ {0}))ᶜ := fun z hz h =>
    hz (image_mono (prod_mono_right (singleton_subset_iff.2 (by norm_num))) h)
  exact (hPG y hy).1 ((iff_of_eventually_iff hR hloc (hSR x hx) (hSR y hy)).1
    ((hPG x hx).2 (JoinedIn.refl hx)))

variable {u : ℝ × ℝ → T}

/-- **Two bands.** If two disjoint collared curves do not separate and the angle across the first
band has no lift off the second curve, the two bands together do not separate. -/
theorem joinedIn_compl_bands (hq : IsOpenEmbedding q) (hu : IsOpenMap u) (huc : Continuous u)
    (huinj : ∀ {s t x y : ℝ}, u (s, x) = u (t, y) → x = y)
    (hS : IsClosed (q '' (univ ×ˢ Icc (-1) 1))) (hB : IsClosed (u '' (univ ×ˢ Icc (-1) 1)))
    (hdisj : ∀ z s t x, |x| ≤ 2 → q (z, s) ≠ u (t, x))
    (hR : IsPreconnected (q '' (univ ×ˢ {0}))ᶜ) (hK : IsPreconnected (u '' (univ ×ˢ {0}))ᶜ)
    {Θ : T → Circle} (hΘq : ∀ z s, Θ (q (z, s)) = Circle.exp (2 * π * bandParam s))
    (hΘ₁ : ∀ x ∉ q '' (univ ×ˢ Icc (-1) 1), Θ x = 1)
    (hΘ : ¬ ∃ Λ : T → ℝ, ContinuousOn Λ (u '' (univ ×ˢ {0}))ᶜ ∧
      ∀ x ∈ (u '' (univ ×ˢ {0}))ᶜ, Circle.exp (Λ x) = Θ x)
    {x y : T} (hx : x ∈ (q '' (univ ×ˢ Icc (-1) 1) ∪ u '' (univ ×ˢ Icc (-1) 1))ᶜ)
    (hy : y ∈ (q '' (univ ×ˢ Icc (-1) 1) ∪ u '' (univ ×ˢ Icc (-1) 1))ᶜ) :
    JoinedIn (q '' (univ ×ˢ Icc (-1) 1) ∪ u '' (univ ×ˢ Icc (-1) 1))ᶜ x y := by
  classical
  set S := q '' (univ ×ˢ Icc (-1 : ℝ) 1)
  set B := u '' (univ ×ˢ Icc (-1 : ℝ) 1)
  set G := (S ∪ B)ᶜ
  have hG : IsOpen G := (hS.union hB).isOpen_compl
  have hqG : ∀ z s, q (z, s) ∈ G ↔ s ∉ Icc (-1 : ℝ) 1 := fun z s => by
    refine ⟨fun h hs => h (Or.inl ⟨_, ⟨mem_univ _, hs⟩, rfl⟩), fun hs h => ?_⟩
    rcases h with h | ⟨⟨t, r⟩, ⟨-, hr⟩, h⟩
    · exact hs ((hq.injective.mem_set_image).1 h).2
    · exact hdisj z s t r (abs_le.2 ⟨by linarith [hr.1], by linarith [hr.2]⟩) h.symm
  have huG : ∀ t r, |r| ≤ 2 → (u (t, r) ∈ G ↔ r ∉ Icc (-1 : ℝ) 1) := fun t r hr' => by
    refine ⟨fun h hr => h (Or.inr ⟨_, ⟨mem_univ _, hr⟩, rfl⟩), fun hr h => ?_⟩
    rcases h with ⟨⟨z, s⟩, -, h⟩ | ⟨⟨t', r'⟩, ⟨-, hr''⟩, h⟩
    · exact hdisj z s t r hr' h
    · exact hr (huinj h ▸ hr'')
  -- the four collars
  have hqp : ∀ z s, 1 < s → JoinedIn G (q (1, 2)) (q (z, s)) := fun z s hs =>
    joinedIn_image (a := ((1 : Circle), (2 : ℝ))) (b := (z, s)) hq.continuous
      (isPathConnected_collarHalf (convex_Ioi 1) nonempty_Ioi)
      (fun p hp => (hqG p.1 p.2).2 fun h => absurd hp.2 (not_lt.2 h.2))
      ⟨mem_univ _, by norm_num⟩ ⟨mem_univ _, hs⟩
  have hqm : ∀ z s, s < -1 → JoinedIn G (q (1, -2)) (q (z, s)) := fun z s hs =>
    joinedIn_image (a := ((1 : Circle), (-2 : ℝ))) (b := (z, s)) hq.continuous
      (isPathConnected_collarHalf (convex_Iio (-1)) nonempty_Iio)
      (fun p hp => (hqG p.1 p.2).2 fun h => absurd hp.2 (not_lt.2 h.1))
      ⟨mem_univ _, by norm_num⟩ ⟨mem_univ _, hs⟩
  have hup : ∀ t r, 1 < r → r ≤ 2 → JoinedIn G (u (0, 2)) (u (t, r)) := fun t r h1 h2 =>
    joinedIn_image (a := ((0 : ℝ), (2 : ℝ))) (b := (t, r))
      (s := univ ×ˢ Ioc (1 : ℝ) 2) huc
      ((convex_univ.prod (convex_Ioc (1 : ℝ) 2)).isPathConnected
        ⟨(0, 2), by simp⟩)
      (fun p hp => (huG p.1 p.2 (abs_le.2 ⟨by linarith [hp.2.1], hp.2.2⟩)).2
        fun h => absurd hp.2.1 (not_lt.2 h.2))
      (by simp) ⟨mem_univ _, h1, h2⟩
  have hum : ∀ t r, r < -1 → -2 ≤ r → JoinedIn G (u (0, -2)) (u (t, r)) := fun t r h1 h2 =>
    joinedIn_image (a := ((0 : ℝ), (-2 : ℝ))) (b := (t, r))
      (s := univ ×ˢ Ico (-2 : ℝ) (-1)) huc
      ((convex_univ.prod (convex_Ico (-2 : ℝ) (-1))).isPathConnected
        ⟨(0, -2), by norm_num⟩)
      (fun p hp => (huG p.1 p.2 (abs_le.2 ⟨hp.2.1, by linarith [hp.2.2]⟩)).2
        fun h => absurd hp.2.2 (not_lt.2 h.1))
      (by norm_num) ⟨mem_univ _, h2, h1⟩
  have hPp : u (0, 2) ∈ G := (huG _ _ (by norm_num)).2 fun h => by linarith [h.2]
  have hPm : u (0, -2) ∈ G := (huG _ _ (by norm_num)).2 fun h => by linarith [h.1]
  set V := range q
  have huV : ∀ t r, |r| ≤ 2 → u (t, r) ∉ V := fun t r hr ⟨⟨z, s⟩, h⟩ => hdisj z s t r hr h
  let χ : T → ℝ := fun z => if JoinedIn G (u (0, 2)) z then 1 else 0
  have hχ : ∀ {z w}, JoinedIn G z w → χ z = χ w := fun h => by
    simp only [χ]
    exact if_congr ⟨fun h' => h'.trans h, fun h' => h'.trans h.symm⟩ rfl rfl
  -- the two sides of the second band are joined
  have hsides : JoinedIn G (u (0, 2)) (u (0, -2)) := by
    by_contra hne
    let D := u '' (univ ×ˢ Ioo 0 2)
    let E := u '' (univ ×ˢ Ioo (-2) 0)
    have hDo : IsOpen D := hu _ (isOpen_univ.prod isOpen_Ioo)
    have hEo : IsOpen E := hu _ (isOpen_univ.prod isOpen_Ioo)
    have hDE : ∀ z ∈ E, z ∉ D := by
      rintro _ ⟨⟨t, r⟩, ⟨-, hr⟩, rfl⟩ ⟨⟨t', r'⟩, ⟨-, hr'⟩, h⟩
      have h1 : r' = r := huinj h
      have : r < 0 := hr.2
      have : 0 < r' := hr'.1
      linarith
    set a := χ (q (1, 2)) with ha
    set b := χ (q (1, -2)) with hb
    let L : T → ℝ := fun z =>
      if hz : z ∈ V then b + (a - b) * bandParam hz.choose.2 else
        if z ∈ D then 1 else if z ∈ E then 0 else χ z
    have hLq : ∀ z s, L (q (z, s)) = b + (a - b) * bandParam s := fun z s => by
      have hz : q (z, s) ∈ V := mem_range_self _
      simp only [L, dif_pos hz, hq.injective hz.choose_spec]
    have hLD : ∀ z ∈ D, L z = 1 := by
      rintro _ ⟨⟨t, r⟩, ⟨-, hr⟩, rfl⟩
      have hV : u (t, r) ∉ V := huV t r (abs_le.2 ⟨by linarith [hr.1], hr.2.le⟩)
      simp [L, hV, show u (t, r) ∈ D from ⟨_, ⟨mem_univ _, hr⟩, rfl⟩]
    have hLE : ∀ z ∈ E, L z = 0 := by
      rintro z hzE
      obtain ⟨⟨t, r⟩, ⟨-, hr⟩, rfl⟩ := id hzE
      have hV : u (t, r) ∉ V := huV t r (abs_le.2 ⟨hr.1.le, by linarith [hr.2]⟩)
      simp [L, hV, hDE _ hzE, hzE]
    have hLG : ∀ z ∈ G, L z = χ z := by
      intro z hz
      by_cases hzV : z ∈ V
      · obtain ⟨⟨c, s⟩, rfl⟩ := hzV
        rw [hLq]
        rw [hqG] at hz
        rcases not_and_or.1 hz with h | h
        · rw [bandParam_of_le (not_le.1 h).le, hb, mul_zero, add_zero, hχ (hqm c s (not_le.1 h))]
        · rw [bandParam_of_ge (not_le.1 h).le, ha, mul_one, add_sub_cancel,
            hχ (hqp c s (not_le.1 h))]
      · by_cases hzD : z ∈ D
        · rw [hLD z hzD]
          obtain ⟨⟨t, r⟩, ⟨-, hr⟩, rfl⟩ := hzD
          rw [huG t r (abs_le.2 ⟨by linarith [hr.1], hr.2.le⟩)] at hz
          have h1 : 1 < r := not_le.1 fun h => hz ⟨by linarith [hr.1], h⟩
          simp [χ, hup t r h1 hr.2.le]
        · by_cases hzE : z ∈ E
          · rw [hLE z hzE]
            obtain ⟨⟨t, r⟩, ⟨-, hr⟩, rfl⟩ := hzE
            rw [huG t r (abs_le.2 ⟨hr.1.le, by linarith [hr.2]⟩)] at hz
            have h1 : r < -1 := not_le.1 fun h => hz ⟨h, by linarith [hr.2]⟩
            rw [← hχ (hum t r h1 hr.1.le)]
            simp [χ, hne]
          · simp [L, hzV, hzD, hzE]
    have hcase : ∀ z ∈ (u '' (univ ×ˢ {0}))ᶜ, z ∈ V ∨ z ∈ D ∨ z ∈ E ∨ z ∈ G := by
      intro z hz
      by_contra h
      simp only [not_or] at h
      obtain ⟨hV', hD', hE', hG'⟩ := h
      rcases not_not.1 hG' with ⟨p, -, rfl⟩ | ⟨⟨t, r⟩, ⟨-, hr⟩, rfl⟩
      · exact hV' (mem_range_self p)
      · rcases lt_trichotomy r 0 with h' | rfl | h'
        · exact hE' ⟨_, ⟨mem_univ _, by linarith [hr.1], h'⟩, rfl⟩
        · exact hz ⟨(t, 0), ⟨mem_univ _, rfl⟩, rfl⟩
        · exact hD' ⟨_, ⟨mem_univ _, h', by linarith [hr.2]⟩, rfl⟩
    have hLc : ContinuousOn L (u '' (univ ×ˢ {0}))ᶜ := by
      intro z hz
      refine ContinuousAt.continuousWithinAt ?_
      rcases hcase z hz with h | h | h | h
      · obtain ⟨⟨c, s⟩, rfl⟩ := h
        refine hq.continuousAt_iff.1 ?_
        rw [show L ∘ q = fun p : Circle × ℝ => b + (a - b) * bandParam p.2 from
          funext fun p => hLq p.1 p.2]
        have := continuous_bandParam
        fun_prop
      · exact Filter.EventuallyEq.continuousAt (Filter.eventually_of_mem (hDo.mem_nhds h) hLD)
      · exact Filter.EventuallyEq.continuousAt (Filter.eventually_of_mem (hEo.mem_nhds h) hLE)
      · refine Filter.EventuallyEq.continuousAt (y := χ z) ?_
        filter_upwards [hG.mem_nhds h, eventually_joinedIn hG h] with w hw hj
        rw [hLG w hw, hχ hj]
    have hL01 : ∀ z ∈ (u '' (univ ×ˢ {0}))ᶜ, z ∉ V → L z = 0 ∨ L z = 1 := by
      intro z hz hzV
      rcases hcase z hz with h | h | h | h
      · exact absurd h hzV
      · exact .inr (hLD z h)
      · exact .inl (hLE z h)
      · rw [hLG z h]; simp only [χ]; split_ifs <;> simp
    have hχ01 : ∀ z, χ z = 0 ∨ χ z = 1 := fun z => by simp only [χ]; split_ifs <;> simp
    have hexp : ∀ z ∈ (u '' (univ ×ˢ {0}))ᶜ, z ∉ V → Circle.exp (2 * π * L z) = 1 ∧ Θ z = 1 :=
      fun z hz hzV => ⟨by rcases hL01 z hz hzV with h | h <;> simp [h],
        hΘ₁ z fun ⟨p, _, hp⟩ => hzV ⟨p, hp⟩⟩
    have hab : a ≠ b := by
      intro hab
      have hKu : ∀ r, r ≠ 0 → u (0, r) ∈ (u '' (univ ×ˢ {0}))ᶜ :=
        fun r hr ⟨⟨t, r'⟩, ⟨_, h0⟩, h⟩ =>
        hr ((huinj h).symm.trans h0)
      obtain ⟨w, hw, hwL⟩ := hK.intermediate_value₂ (hKu (-1) (by norm_num))
        (hKu 1 one_ne_zero) hLc (continuousOn_const (c := (1 : ℝ) / 2))
        (by rw [hLE (u (0, -1)) ⟨(0, -1), ⟨mem_univ _, by norm_num⟩, rfl⟩]; norm_num)
        (by rw [hLD (u (0, 1)) ⟨(0, 1), ⟨mem_univ _, by norm_num⟩, rfl⟩]; norm_num)
      have hL' : L w = 0 ∨ L w = 1 := by
        by_cases hwV : w ∈ V
        · obtain ⟨⟨c, s⟩, rfl⟩ := hwV
          rw [hLq, hab, sub_self, zero_mul, add_zero]
          exact hχ01 _
        · exact hL01 w hw hwV
      rcases hL' with h | h <;> rw [h] at hwL <;> norm_num at hwL
    obtain ⟨e₀, e₁, he⟩ : ∃ e₀ e₁ : ℤ, ∀ θ : ℝ, b + (a - b) * θ = e₀ + e₁ * θ ∧
        (e₁ = 1 ∨ e₁ = -1) := by
      rcases hχ01 (q (1, 2)) with h | h <;> rcases hχ01 (q (1, -2)) with h' | h' <;>
        rw [← ha] at h <;> rw [← hb] at h'
      · exact absurd (h.trans h'.symm) hab
      · exact ⟨1, -1, fun θ => ⟨by rw [h, h']; push_cast; ring, .inr rfl⟩⟩
      · exact ⟨0, 1, fun θ => ⟨by rw [h, h']; push_cast; ring, .inl rfl⟩⟩
      · exact absurd (h.trans h'.symm) hab
    have he₁ : ((e₁ : ℝ) = 1 ∨ (e₁ : ℝ) = -1) := (he 0).2.imp (by simp +contextual)
      (by simp +contextual)
    refine hΘ ⟨fun z => 2 * π * e₁ * L z, continuousOn_const.mul hLc, fun z hz => ?_⟩
    by_cases hzV : z ∈ V
    · obtain ⟨⟨c, s⟩, rfl⟩ := hzV
      simp only [hΘq, hLq, (he _).1]
      refine Circle.exp_eq_exp.2 ⟨e₁ * e₀, ?_⟩
      rcases he₁ with h | h <;> push_cast <;> rw [h] <;> ring
    · obtain ⟨h1, h2⟩ := hexp z hz hzV
      rw [h2]
      rcases hL01 z hz hzV with h | h <;> rcases he₁ with h' | h' <;> simp [h, h']
  -- the second band added to the complement of the first
  have hall : ∀ z ∈ G, JoinedIn G (u (0, 2)) z := by
    intro z hz
    let W := u '' (univ ×ˢ Ioo (-2) 2)
    have hWo : IsOpen W := hu _ (isOpen_univ.prod isOpen_Ioo)
    let P : T → Prop := fun w => w ∈ W ∨ JoinedIn G (u (0, 2)) w
    have hPG : ∀ w ∈ G, (P w ↔ JoinedIn G (u (0, 2)) w) := by
      refine fun w hw => ⟨fun h => h.elim ?_ id, Or.inr⟩
      rintro ⟨⟨t, r⟩, ⟨-, hr⟩, rfl⟩
      rw [huG t r (abs_le.2 ⟨hr.1.le, hr.2.le⟩)] at hw
      rcases not_and_or.1 hw with h | h
      · exact hsides.trans (hum t r (not_le.1 h) hr.1.le)
      · exact hup t r (not_le.1 h) hr.2.le
    have hloc : ∀ w ∈ Sᶜ, ∀ᶠ v in 𝓝 w, (P v ↔ P w) := by
      intro w hw
      by_cases hwW : w ∈ W
      · filter_upwards [hWo.mem_nhds hwW] with v hv
        simp [P, hv, hwW]
      · have hwG : w ∈ G := fun h => h.elim hw fun ⟨p, ⟨_, hp⟩, hpw⟩ =>
          hwW ⟨p, ⟨mem_univ _, by linarith [hp.1], by linarith [hp.2]⟩, hpw⟩
        filter_upwards [hG.mem_nhds hwG, eventually_joinedIn hG hwG] with v hv hj
        rw [hPG v hv, hPG w hwG]
        exact ⟨fun h => h.trans hj.symm, fun h => h.trans hj⟩
    have hu2 : u (0, 2) ∈ Sᶜ := fun h => hPp (.inl h)
    have hSc : IsPreconnected Sᶜ :=
      (IsPathConnected.isConnected (F := Sᶜ) ⟨u (0, 2), hu2, fun {w} hw =>
        joinedIn_compl_band hq hS hR hu2 hw⟩).isPreconnected
    exact (hPG z hz).1 ((iff_of_eventually_iff hSc hloc (fun h => hPp (.inl h))
      fun h => hz (.inl h)).1 ((hPG _ hPp).2 (JoinedIn.refl hPp)))
  exact (hall x hx).symm.trans (hall y hy)

end FloerLinks.Greene

end
