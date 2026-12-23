/-
Strips of cobordisms near the trivial one are uniformly near the cylinders over their chords.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.Homogeneous
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.MovingData
import Canon.Lemmas.FurtherProofs.KnotContact.Isotopy.JoinedCylinders
import Canon.Lemmas.FurtherProofs.KnotContact.Isotopy.UniformlyNear

/-!
# The distance of strips from cylinders

The data below and above a cobordism near the trivial one have chords near a nondegenerate chord of
the limit.  A strip between them is near translates of the cylinder over this chord on short pieces.
It does not drift, so after a dilation it is near the cylinder over the lower chord except near
infinity, and near that over the upper chord except near the origin.

## Main results

* `KnotContact.uniformlyNear_cylinder`: cylinders over chords that converge.
* `KnotContact.IsNearTrivial.uniformlyNear_cylinder`: strips between such chords.
-/

open Filter Set Topology
open scoped ContDiff Manifold

noncomputable section

namespace KnotContact

open Compactness

variable {K : ℕ → SpaceKnot} {K₀ : SpaceKnot} {p : ℕ → Space} {p₀ : Space}
  {c : LinkChord K₀ p₀} {c₀ : ∀ n, LinkChord (K n) (p n)}

theorem LinkChord.snd_cylinder_ne_zero {K : SpaceKnot} {p : Space} (c : LinkChord K p) {z : ℂ}
    (hz : z ≠ 0) : (c.cylinder false (halfLog z)).2 ≠ 0 :=
  norm_pos_iff.1 (c.norm_snd_cylinder hz ▸ Real.rpow_pos_of_pos (norm_pos_iff.2 hz) _)

/-- The cylinder over a chord of the link is homogeneous. -/
theorem LinkChord.isHomogeneous_cylinder {K : SpaceKnot} {p : Space} (c : LinkChord K p) :
    IsHomogeneous (fun z => c.cylinder false (halfLog z)) (c.length / Real.pi) :=
  isHomogeneous_chordCylinders (Chord.ofLinkChord c, false)

/-- The cylinders over chords that converge do so uniformly on half annuli. -/
theorem uniformlyNear_cylinder (hs : Tendsto (fun n => (c₀ n).start) atTop (𝓝 c.start))
    (hl : Tendsto (fun n => (c₀ n).length) atTop (𝓝 c.length)) {r : ℝ} (hr : 0 < r) (r' : ℝ) :
    UniformlyNear {z ∈ upperHalf | r ≤ ‖z‖ ∧ ‖z‖ ≤ r'}
      (fun n z => (c₀ n).cylinder false (halfLog z)) fun _ z => c.cylinder false (halfLog z) := by
  set b := max |Real.log r| |Real.log r'|
  have hS : {z ∈ upperHalf | r ≤ ‖z‖ ∧ ‖z‖ ≤ r'} ⊆
      {z ∈ upperHalf | z ≠ 0 ∧ |Real.log ‖z‖| ≤ b} := fun z hz => by
    have h0 : 0 < ‖z‖ := hr.trans_le hz.2.1
    refine ⟨hz.1, norm_pos_iff.1 h0, abs_le_max_abs_abs (Real.log_le_log hr hz.2.1)
      (Real.log_le_log h0 hz.2.2)⟩
  have hI : Complex.I ∈ {z ∈ upperHalf | z ≠ 0 ∧ |Real.log ‖z‖| ≤ b} := by
    simp [upperHalf, b]
  refine (UniformlyNear.of_translate (fun n z hz => c.snd_cylinder_ne_zero hz.2.1) hI ?_
    fun ε hε => ?_).mono hS
  · intro ε hε
    have h1 : Continuous fun y : Phase × ℝ => flowCylinder y.1 y.2 (halfLog Complex.I) := by
      unfold flowCylinder
      fun_prop
    have h2 := tendsto_relDist_of_tendsto
      ((h1.tendsto (c.start, c.length)).comp (hs.prodMk_nhds hl))
    filter_upwards [h2.eventually_le_const hε] with n hn z hz
    rw [mem_singleton_iff] at hz
    exact hz ▸ hn
  · have h1 : Continuous fun y : Phase × ℝ => ‖y.1.1 - c.start.1‖ +
        ‖y.2 • y.1.2 - c.length • c.start.2‖ +
          (2 * (b * |y.2 - c.length|) + ‖y.1.2 - c.start.2‖) := by
      fun_prop
    have h2 := (h1.tendsto (c.start, c.length)).comp (hs.prodMk_nhds hl)
    have h3 := (hl.sub_const c.length).abs.const_mul b
    simp only [sub_self, norm_zero, abs_zero, mul_zero, add_zero] at h2 h3
    filter_upwards [h2.eventually_le_const hε, h3.eventually_le_const one_pos] with n hn hn'
    obtain ⟨s, hs, h4⟩ := exists_relDist_flowCylinder_le (Chord.ofLinkChord (c₀ n)).norm_start
      (Chord.ofLinkChord c).norm_start hn' 0
    exact ⟨s, hs, fun z hz => (h4 z hz.1 hz.2.1 (by simpa using hz.2.2)).trans hn⟩

/-- Curves near translates of the cylinder over a nondegenerate chord on short pieces, and near the
cylinder itself on one half circle, are near the cylinders over the chords that converge to it. -/
private theorem uniformlyNear_cylinder_of_isNearTranslate {J : ℕ → Phase → Phase →L[ℝ] Phase}
    {J₀ : Phase → Phase →L[ℝ] Phase} {R B t₀ : ℝ} {I : Set ℝ} {u : ℕ → ℂ → Phase}
    (hK : KnotTendsto K K₀) (hp : Tendsto p atTop (𝓝 p₀)) (h₀ : ∀ s, K₀ 0 s ≠ p₀)
    (hJ : ∀ n, IsCylindrical (J n)) (hJ₀ : IsCylindrical J₀) (hlim : StructureTendsto R J J₀)
    (hc : c.IsNondegenerate) (hs : Tendsto (fun n => (c₀ n).start) atTop (𝓝 c.start))
    (hl : Tendsto (fun n => (c₀ n).length) atTop (𝓝 c.length)) (hI : I.OrdConnected)
    (hI0 : I ⊆ Ioi 0) (ht₀ : t₀ ∈ I)
    (hu : ∀ᶠ n in atTop, IsBoundedCurve ⟨J n, fun x => ‖x.2‖⁻¹⟩ (conormalCone (K n) ∪
      fibreCone (p n)) B upperHalf {z | ∃ t ∈ I, t / 2 < ‖z‖ ∧ ‖z‖ < 4 * t} (u n))
    (hnear : ∀ η > 0, ∀ᶠ n in atTop, ∀ t ∈ I,
      IsNearTranslate (fun z => c.cylinder false (halfLog z)) η (u n) 0 t (2 * t))
    (h1 : UniformlyNear {(t₀ * Complex.I : ℂ)} u fun n z => (c₀ n).cylinder false (halfLog z)) :
    UniformlyNear {z ∈ upperHalf | ‖z‖ ∈ I} u fun n z => (c₀ n).cylinder false (halfLog z) := by
  have ht : 0 < t₀ := hI0 ht₀
  refine .of_translate (fun n z hz => (c₀ n).snd_cylinder_ne_zero (norm_pos_iff.1 (hI0 hz.2)))
    (z₀ := t₀ * Complex.I) ?_ h1 fun ε hε => ?_
  · simpa [upperHalf, abs_of_pos ht] using ⟨ht.le, ht₀⟩
  let P (n : ℕ) : Prop := IsBoundedCurve ⟨J n, fun x => ‖x.2‖⁻¹⟩ (conormalCone (K n) ∪
    fibreCone (p n)) B upperHalf {z | ∃ t ∈ I, t / 2 < ‖z‖ ∧ ‖z‖ < 4 * t} (u n)
  have h2 := eventually_exists_translate hK hp h₀ hJ hJ₀ hlim
    (Chord.isNondegenerate_of_linkChord (c := Chord.ofLinkChord c) h₀ rfl rfl hc)
    (c := fun n => Chord.ofLinkChord (c₀ n)) hs hl (I := fun n => {t ∈ I | P n}) (u := u) (R := B)
    (fun n => ?_) (fun n => ?_) (fun η hη => (hnear η hη).mono fun n hn t ht => hn t ht.1) hε
  · filter_upwards [hu, h2] with n hn ⟨s, hs, h3⟩
    exact ⟨s, hs, fun z hz => h3 z hz.1 ⟨hz.2, hn⟩⟩
  · refine ⟨⟨fun x hx y hy z hz => ⟨hI.out hx.1 hy.1 hz, hx.2⟩⟩, fun t ht => hI0 ht.1⟩
  · by_cases hn : P n
    · have h3 : {t ∈ I | P n} = I := sep_eq_self_iff_mem_true.2 fun _ _ => hn
      rw [h3]
      exact hn
    · have h3 : {t ∈ I | P n} = ∅ := sep_eq_empty_iff_mem_false.2 fun _ _ => hn
      simp only [h3, mem_empty_iff_false, false_and, exists_false]
      exact ⟨⟨isOpen_empty, by simp, by simp [mapsTo_empty], by simp, by simp [mapsTo_empty]⟩,
        by simp⟩

/-- Covectors of length one that are near multiples of each other are near each other. -/
private theorem relDist_le_of_norm_eq_one {x y : Phase} {s ε : ℝ} (hs : 0 < s) (hx : ‖x.2‖ = 1)
    (hy : ‖y.2‖ = 1) (hε : ε ≤ 1 / 2) (h : relDist x (scaleFibre s y) ≤ ε) :
    relDist x y ≤ 5 * ε := by
  have h0 : ‖(scaleFibre s y).2‖ = s := by
    rw [scaleFibre, norm_smul, hy, mul_one, Real.norm_of_nonneg hs.le]
  have h1 := norm_snd_sub_le (norm_pos_iff.1 (h0 ▸ hs)) x
  have h2 : ‖x.1 - y.1‖ ≤ ε := (le_add_of_nonneg_right (by positivity)).trans h
  have h3 := abs_norm_sub_norm_le x.2 (scaleFibre s y).2
  have h4 : ‖(scaleFibre s y).2 - y.2‖ = |s - 1| := by
    have h5 : (scaleFibre s y).2 - y.2 = (s - 1) • y.2 := by simp [scaleFibre, sub_smul]
    rw [h5, norm_smul, hy, mul_one, Real.norm_eq_abs]
  have h5 := norm_sub_le_norm_sub_add_norm_sub x.2 (scaleFibre s y).2 y.2
  rw [h0] at h1 h3
  rw [hx] at h3
  rw [h4, abs_sub_comm] at h5
  have h6 := mul_le_mul_of_nonneg_right h hs.le
  have h7 := abs_le.1 (h3.trans (h1.trans h6))
  have h8 : ε * s ≤ ε * 2 :=
    mul_le_mul_of_nonneg_left (by nlinarith) ((relDist_nonneg _ _).trans h)
  rw [relDist, hy, inv_one, one_mul]
  linarith

/-- Maps that are near translates of a cylinder on short pieces, and have a covector of length one
at a given point, are near the cylinder itself on half annuli. -/
private theorem uniformlyNear_annulus {u : ℕ → ℂ → Phase} (hnear : ∀ η > 0, ∀ᶠ n in atTop, ∀ t > 0,
      IsNearTranslate (fun z => c.cylinder false (halfLog z)) η (u n) 0 t (2 * t))
    (h1 : ∀ n, ‖(u n Complex.I).2‖ = 1) {r : ℝ} (hr : 0 < r) (r' : ℝ) :
    UniformlyNear {z ∈ upperHalf | r ≤ ‖z‖ ∧ ‖z‖ ≤ r'} u
      fun _ z => c.cylinder false (halfLog z) := by
  have hI : Complex.I ∈ {z ∈ upperHalf | min r 1 ≤ ‖z‖ ∧ ‖z‖ ≤ max r' 2} := by
    simp [upperHalf]
  have hr0 : 0 < min r 1 := lt_min hr one_pos
  refine (UniformlyNear.of_translate (fun n z hz => c.snd_cylinder_ne_zero
    (norm_pos_iff.1 (hr0.trans_le hz.2.1))) hI (fun ε hε => ?_) fun ε hε => ?_).mono fun z hz =>
      ⟨hz.1, (min_le_left _ _).trans hz.2.1, hz.2.2.trans (le_max_left _ _)⟩
  · filter_upwards [hnear _ (lt_min one_half_pos (by positivity : 0 < ε / 5))] with n hn z hz
    obtain ⟨s, hs, h2⟩ := hn 1 one_pos
    rw [mem_singleton_iff.1 hz]
    have h3 : 5 * min (1 / 2) (ε / 5) ≤ ε := by linarith [min_le_right (1 / 2 : ℝ) (ε / 5)]
    refine (relDist_le_of_norm_eq_one hs (h1 n) ?_ (min_le_left _ _) ?_).trans h3
    · simp [c.norm_snd_cylinder Complex.I_ne_zero]
    · simpa using h2 Complex.I (by simp [upperHalf]) (by simp) (by simp)
  · filter_upwards [eventually_isNearTranslate_annulus (κ := c.length / Real.pi)
      c.isHomogeneous_cylinder.map_mul (fun z _ h0 => c.snd_cylinder_ne_zero h0) hnear
      hr0 (r' := max r' 2) (by linarith [min_le_right r 1, le_max_right r' 2]) hε]
      with n ⟨s, hs, h2⟩
    exact ⟨s, hs, fun z hz => by
      simpa using h2 z hz.1 (by simpa using hz.2.1) (by simpa using hz.2.2)⟩

private theorem isOpen_pieces (I : Set ℝ) :
    IsOpen {z : ℂ | ∃ t ∈ I, t / 2 < ‖z‖ ∧ ‖z‖ < 4 * t} := by
  have h1 : {z : ℂ | ∃ t ∈ I, t / 2 < ‖z‖ ∧ ‖z‖ < 4 * t} =
      ⋃ t ∈ I, {z : ℂ | t / 2 < ‖z‖} ∩ {z | ‖z‖ < 4 * t} := by
    ext
    simp only [mem_iUnion, mem_inter_iff, exists_prop]
    rfl
  exact h1 ▸ isOpen_biUnion fun t _ =>
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)

variable {K' : ℕ → SpaceKnot} {p' : ℕ → Space} {J J' : ℕ → Phase → Phase →L[ℝ] Phase}
  {J₀ : Phase → Phase →L[ℝ] Phase} {C : ∀ n, Cobordism (K n) (p n) (J n) (K' n) (p' n) (J' n)}
  {R R' : ℝ} {c₁ : ∀ n, LinkChord (K' n) (p' n)} {u : ℕ → ℂ → Phase}

/-- **Strips near a cylinder.**  Let the data below and above cobordisms near the trivial one have
chords `c₀ n` and `c₁ n` with one nondegenerate limit.  Strips that are near translates of the
cylinder over this limit on short pieces, and normalised at one point, are near the cylinder over
`c₀ n` except near infinity, and near that over `c₁ n` except near the origin. -/
theorem IsNearTrivial.uniformlyNear_cylinder (h : IsNearTrivial C R J₀) (hK : KnotTendsto K K₀)
    (hK' : KnotTendsto K' K₀) (hp : Tendsto p atTop (𝓝 p₀)) (hp' : Tendsto p' atTop (𝓝 p₀))
    (h₀ : ∀ s, K₀ 0 s ≠ p₀) (hJ : ∀ n, IsCylindrical (J n)) (hJ' : ∀ n, IsCylindrical (J' n))
    (hJ₀ : IsCylindrical J₀) (hlim : StructureTendsto R' J J₀) (hlim' : StructureTendsto R' J' J₀)
    (hc : c.IsNondegenerate) (hs₀ : Tendsto (fun n => (c₀ n).start) atTop (𝓝 c.start))
    (hl₀ : Tendsto (fun n => (c₀ n).length) atTop (𝓝 c.length))
    (hs₁ : Tendsto (fun n => (c₁ n).start) atTop (𝓝 c.start))
    (hl₁ : Tendsto (fun n => (c₁ n).length) atTop (𝓝 c.length))
    (hu : ∀ n, IsCurve (C n).acs (conormalCone (K n) ∪ fibreCone (p n)) upperHalf {0}ᶜ (u n))
    (hnear : ∀ η > 0, ∀ᶠ n in atTop, ∀ t > 0,
      IsNearTranslate (fun z => c.cylinder false (halfLog z)) η (u n) 0 t (2 * t))
    (h1 : ∀ n, ‖(u n Complex.I).2‖ = 1) {r : ℝ} (hr : 0 < r) :
    UniformlyNear {z ∈ upperHalf | z ≠ 0 ∧ ‖z‖ ≤ r} u
        (fun n z => (c₀ n).cylinder false (halfLog z)) ∧
      UniformlyNear {z ∈ upperHalf | r ≤ ‖z‖} (fun n z => cotangentLift (C n).map (u n z))
        fun n z => (c₁ n).cylinder false (halfLog z) := by
  have hκ : 0 < c.length / Real.pi := div_pos c.length_pos Real.pi_pos
  have hlog : 0 < Real.log 2 := Real.log_pos one_lt_two
  -- the size of the covectors
  have hgrow : ∀ᶠ n in atTop, ∀ z ∈ upperHalf, z ≠ 0 →
      |Real.log ‖(u n z).2‖ - c.length / Real.pi * Real.log ‖z‖| ≤
        c.length / Real.pi / 2 * |Real.log ‖z‖| + Real.log 2 := by
    set ε := min (1 / 2) (min (c.length / Real.pi * Real.log 2 / 8) (Real.log 2 / 8))
    have hε : 0 < ε := by positivity
    have h2 : ε ≤ c.length / Real.pi * Real.log 2 / 8 := (min_le_right _ _).trans (min_le_left _ _)
    have h3 : ε ≤ Real.log 2 / 8 := (min_le_right _ _).trans (min_le_right _ _)
    filter_upwards [hnear ε hε] with n hn z hz h0
    refine (abs_log_norm_sub_mul_log_le c.isHomogeneous_cylinder.map_mul
      (fun z _ h0 => c.norm_snd_cylinder h0) (min_le_left _ _) (by linarith) hn (h1 n) hz
        h0).trans ?_
    linarith
  -- the image in the upper data
  have hL := isLagrangianCone_union h₀
  obtain ⟨B, hB⟩ := exists_norm_fst_le K₀ p₀
  have hV {z : ℂ} (hz : z ∈ upperHalf) (h0 : z ≠ 0) :
      ‖(c.cylinder false (halfLog z)).1‖ ≤ B :=
    (isBoundedCurve_chordCylinders hJ₀ hL hB (Chord.ofLinkChord c, false)
      (T := ⟨J₀, fun x => ‖x.2‖⁻¹⟩) ⟨fun _ _ => rfl, fun _ _ => rfl⟩).norm_le z ⟨h0, hz⟩
  have hnear' (η : ℝ) (hη : 0 < η) : ∀ᶠ n in atTop, ∀ t > 0,
      IsNearTranslate (fun z => c.cylinder false (halfLog z)) η
        (fun z => cotangentLift (C n).map (u n z)) 0 t (2 * t) := by
    filter_upwards [hnear _ (half_pos hη),
      eventually_relDist_cotangentLift_le h.tendsto_map B (half_pos hη)] with n hn hn' t ht
    obtain ⟨s, hs, h2⟩ := hn t ht
    refine ⟨s, hs, fun z hz h3 h4 => (hn' _ _ ?_ ?_ (h2 z hz h3 h4)).trans_eq (by ring)⟩
    all_goals have h0 : z - (0 : ℝ) ≠ 0 := norm_pos_iff.1 (ht.trans_le h3)
    · exact hV (by simpa using hz) h0
    · exact smul_ne_zero hs.ne' (c.snd_cylinder_ne_zero h0)
  have hbound {w : ℂ → Phase} (hw : ∀ t > 0,
      IsNearTranslate (fun z => c.cylinder false (halfLog z)) 1 w 0 t (2 * t)) {z : ℂ}
      (hz : z ∈ upperHalf) (h0 : z ≠ 0) : ‖(w z).1‖ ≤ B + 1 := by
    obtain ⟨s, hs, h2⟩ := hw ‖z‖ (norm_pos_iff.2 h0)
    have h3 := h2 z hz (by simp) (by simp; linarith [norm_nonneg z])
    rw [Complex.ofReal_zero, sub_zero] at h3
    have h4 : ‖(w z).1 - (c.cylinder false (halfLog z)).1‖ ≤ 1 :=
      (le_add_of_nonneg_right (by positivity)).trans h3
    linarith [norm_le_norm_add_norm_sub' (w z).1 (c.cylinder false (halfLog z)).1, hV hz h0]
  -- on half annuli
  have hmid {a : ℝ} (ha : 0 < a) (b : ℝ) :
      UniformlyNear {z ∈ upperHalf | a ≤ ‖z‖ ∧ ‖z‖ ≤ b} u
          (fun n z => (c₀ n).cylinder false (halfLog z)) ∧
        UniformlyNear {z ∈ upperHalf | a ≤ ‖z‖ ∧ ‖z‖ ≤ b}
          (fun n z => cotangentLift (C n).map (u n z))
          fun n z => (c₁ n).cylinder false (halfLog z) := by
    have h0 (z : ℂ) (hz : z ∈ {z ∈ upperHalf | a ≤ ‖z‖ ∧ ‖z‖ ≤ b}) : z ≠ 0 :=
      norm_pos_iff.1 (ha.trans_le hz.2.1)
    have h2 (n : ℕ) (z : ℂ) (hz : z ∈ {z ∈ upperHalf | a ≤ ‖z‖ ∧ ‖z‖ ≤ b}) :=
      c.snd_cylinder_ne_zero (h0 z hz)
    have h3 := uniformlyNear_annulus hnear h1 ha b
    exact ⟨h3.of_near (KnotContact.uniformlyNear_cylinder hs₀ hl₀ ha b) h2,
      (h3.lift h.tendsto_map (fun n z hz => hV hz.1 (h0 z hz)) h2).of_near
        (KnotContact.uniformlyNear_cylinder hs₁ hl₁ ha b) h2⟩
  constructor
  · -- near the origin
    have h2 : UniformlyNear {z ∈ upperHalf | ‖z‖ ∈ Ioc 0 (1 / 4)} u
        fun n z => (c₀ n).cylinder false (halfLog z) := by
      refine uniformlyNear_cylinder_of_isNearTranslate hK hp h₀ hJ hJ₀ hlim hc hs₀ hl₀
        ordConnected_Ioc Ioc_subset_Ioi_self (t₀ := 1 / 4) (by norm_num) (B := B + 1) ?_
        (fun η hη => (hnear η hη).mono fun n hn t ht => hn t ht.1)
        ((hmid (a := 1 / 4) (by norm_num) 1).1.mono ?_)
      · filter_upwards [hgrow, hnear 1 one_pos] with n hn hn'
        have h3 {z : ℂ} (hz : ∃ t ∈ Ioc (0 : ℝ) (1 / 4), t / 2 < ‖z‖ ∧ ‖z‖ < 4 * t) :
            z ≠ 0 ∧ ‖z‖ ≤ 1 := by
          obtain ⟨t, ht, h3, h4⟩ := hz
          exact ⟨norm_pos_iff.1 ((half_pos ht.1).trans h3), by linarith [ht.2]⟩
        refine ⟨⟨isOpen_pieces _, (hu n).contDiffOn.mono fun z hz => ⟨(h3 hz.1).1, hz.2⟩,
          (hu n).mapsTo.mono_left fun z hz => ⟨(h3 hz.1).1, hz.2⟩, fun z hz => ?_,
          (hu n).boundary.mono_left fun z hz => ⟨(h3 hz.1).1, hz.2⟩⟩,
          fun z hz => hbound hn' hz.2 (h3 hz.1).1⟩
        have h4 : z ∈ {0}ᶜ ∩ upperHalf := ⟨(h3 hz.1).1, hz.2⟩
        have h5 := (hu n).mapsTo h4
        have h6 := (abs_le.1 (hn z hz.2 h4.1)).2
        have h7 := Real.log_nonpos (norm_nonneg z) (h3 hz.1).2
        rw [abs_of_nonpos h7] at h6
        have h8 : Real.log ‖(u n z).2‖ ≤ Real.log 2 := by nlinarith
        change _ + J n (u n z) _ = 0
        rw [← h.lower n _ h5 ((Real.log_le_log_iff (norm_pos_iff.2 h5) two_pos).1 h8)]
        exact (hu n).holomorphic z h4
      · rintro z rfl
        norm_num [upperHalf]
    refine (h2.union (hmid (a := 1 / 4) (by norm_num) r).1).mono fun z hz => ?_
    exact (le_total ‖z‖ (1 / 4)).imp (fun h3 => ⟨hz.1, norm_pos_iff.2 hz.2.1, h3⟩) fun h3 =>
      ⟨hz.1, h3, hz.2.2⟩
  · -- near infinity
    obtain ⟨a, ha, ha'⟩ : ∃ a : ℝ, 1 ≤ a ∧ Real.log 6 ≤ c.length / Real.pi / 2 * Real.log a := by
      refine ⟨Real.exp (2 * Real.log 6 / (c.length / Real.pi)), Real.one_le_exp (by positivity), ?_⟩
      rw [Real.log_exp]
      have h2 := c.length_pos.ne'
      exact le_of_eq (by field_simp)
    have ha0 : 0 < a := one_pos.trans_le ha
    have ht₁ : 0 < 2 * a := by positivity
    have h2 : UniformlyNear {z ∈ upperHalf | ‖z‖ ∈ Ici (2 * a)}
        (fun n z => cotangentLift (C n).map (u n z))
        fun n z => (c₁ n).cylinder false (halfLog z) := by
      refine uniformlyNear_cylinder_of_isNearTranslate hK' hp' h₀ hJ' hJ₀ hlim' hc hs₁ hl₁
        ordConnected_Ici (fun t ht => ht₁.trans_le ht) (t₀ := 2 * a) self_mem_Ici (B := B + 1) ?_
        (fun η hη => (hnear' η hη).mono fun n hn t ht => hn t (ht₁.trans_le ht))
        ((hmid ht₁ (2 * a)).2.mono ?_)
      · filter_upwards [hgrow, hnear' 1 one_pos] with n hn hn'
        have h3 {z : ℂ} (hz : ∃ t ∈ Ici (2 * a), t / 2 < ‖z‖ ∧ ‖z‖ < 4 * t) :
            z ≠ 0 ∧ a ≤ ‖z‖ := by
          obtain ⟨t, ht, h3, h4⟩ := hz
          have h5 : a ≤ ‖z‖ := by linarith [mem_Ici.1 ht]
          exact ⟨norm_pos_iff.1 (ha0.trans_le h5), h5⟩
        have h4 {z : ℂ}
            (hz : z ∈ {z : ℂ | ∃ t ∈ Ici (2 * a), t / 2 < ‖z‖ ∧ ‖z‖ < 4 * t} ∩ upperHalf) :
            z ∈ {0}ᶜ ∩ upperHalf := ⟨(h3 hz.1).1, hz.2⟩
        have h5 : IsCurve (pullBack (cotangentLift (C n).map) (J' n))
            (cotangentLift (C n).map ⁻¹' (conormalCone (K' n) ∪ fibreCone (p' n))) upperHalf
              {z : ℂ | ∃ t ∈ Ici (2 * a), t / 2 < ‖z‖ ∧ ‖z‖ < 4 * t} (u n) := by
          refine ⟨isOpen_pieces _, (hu n).contDiffOn.mono fun z => h4,
            fun z hz => (hu n).mapsTo (h4 hz), fun z hz => ?_, fun z hz => ?_⟩
          · have h5 := (hu n).mapsTo (h4 hz)
            have h6 := (abs_le.1 (hn z hz.2 (h4 hz).1)).1
            have h7 := Real.log_le_log ha0 (h3 hz.1).2
            rw [abs_of_nonneg ((Real.log_nonneg ha).trans h7)] at h6
            have h8 := mul_le_mul_of_nonneg_left h7 (half_pos hκ).le
            have h9 : Real.log 6 = Real.log 3 + Real.log 2 := by
              rw [← Real.log_mul (by norm_num) (by norm_num)]
              norm_num
            have h10 : Real.log 3 ≤ Real.log ‖(u n z).2‖ := by linarith
            rw [← h.upper n _ ((Real.log_le_log_iff three_pos (norm_pos_iff.2 h5)).1 h10)]
            exact (hu n).holomorphic z (h4 hz)
          · rw [(C n).preimage_union]
            exact (hu n).boundary ⟨(h3 hz.1).1, hz.2⟩
        exact ⟨(isCurve_pullBack_iff (C n).map uniqueDiffOn_upperHalf).1 h5,
          fun z hz => hbound hn' hz.2 (h3 hz.1).1⟩
      · rintro z rfl
        simp [upperHalf, abs_of_pos ha0, ha0.le]
    refine (h2.union (hmid hr (2 * a)).2).mono fun z hz => ?_
    exact (le_total (2 * a) ‖z‖).imp (fun h3 => ⟨hz.1, h3⟩) fun h3 => ⟨hz.1, hz.2, h3⟩

end KnotContact

end
