/-
A connected open set of the plane whose vertical chords on a line all cut off small pieces
does not reach far on both sides of the line.
-/
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.LocallyConvex.WithSeminorms
import Mathlib.Topology.Connected.LocallyConnected

/-!
# Short chords do not let a domain straddle a line

Let `V` be a connected open subset of the plane and `a` a real number.  The vertical line
`re z = a` meets `V` in open intervals, the *chords* of `V`.  Suppose that every chord divides
`V` into two sides, given by disjoint open sets `S` and `B`, of which `S` stays within `ε` of the
line.  Then `V` cannot contain both a point to the left of the line `re z = a - ε` and a point to
the right of the line `re z = a + ε` (`Jordan.not_straddle_of_small_sides`).

This is the step of the subdivision of a Jordan cell into small cells in which only short chords
are left: the small side of a short chord of a Jordan domain is small.
-/

open Set Metric

namespace Jordan

/-- A point of the plane moved to the left by `ρ`. -/
private theorem dist_sub_ofReal (w : ℂ) {ρ : ℝ} (hρ : 0 ≤ ρ) : dist (w - (ρ : ℂ)) w = ρ := by
  rw [dist_eq_norm, sub_sub_cancel_left, norm_neg, Complex.norm_real, Real.norm_of_nonneg hρ]

/-- Let `V` be a connected open set of the plane such that every chord of `V` on the vertical
line `re z = a` (an open interval from height `t₁` to height `t₂`, with end points outside `V`)
comes with disjoint open sets `S`, `B` that cover the rest of `V`, do not meet the chord, with
`S` accumulating at every point of the chord and lying within `ε` of the line.  Then `V` does not
contain a point with real part less than `a - ε` together with one with real part greater than
`a + ε`. -/
theorem not_straddle_of_small_sides {V : Set ℂ} (hV : IsOpen V) (hVc : IsPreconnected V)
    {a ε : ℝ} (hε : 0 < ε)
    (hside : ∀ z ∈ V, z.re = a → ∃ (t₁ t₂ : ℝ) (S B : Set ℂ), t₁ < z.im ∧ z.im < t₂ ∧
      (∀ w : ℂ, w.re = a → t₁ < w.im → w.im < t₂ → w ∈ V ∧ w ∈ closure S ∧ w ∉ S ∧ w ∉ B) ∧
      (∀ w : ℂ, w.re = a → (w.im = t₁ ∨ w.im = t₂) → w ∉ V) ∧ IsOpen S ∧ IsOpen B ∧
      Disjoint S B ∧ (∀ w ∈ V, ¬ (w.re = a ∧ t₁ ≤ w.im ∧ w.im ≤ t₂) → w ∈ S ∨ w ∈ B) ∧
      ∀ w ∈ S, |w.re - a| < ε)
    {z₁ z₂ : ℂ} (hz₁ : z₁ ∈ V) (hz₂ : z₂ ∈ V) (h1 : z₁.re < a - ε) (h2 : a + ε < z₂.re) :
    False := by
  classical
  choose! t₁ t₂ S B ht₁ ht₂ hchord hends hSo hBo hSB hcov hsmall using hside
  have hleft_open : IsOpen {w : ℂ | w.re < a} := isOpen_lt Complex.continuous_re continuous_const
  have hright_open : IsOpen {w : ℂ | a < w.re} := isOpen_lt continuous_const Complex.continuous_re
  set W := connectedComponentIn (V ∩ {w : ℂ | w.re < a}) z₁ with hW
  have hW_open : IsOpen W := (hV.inter hleft_open).connectedComponentIn
  have hz₁W : z₁ ∈ W := mem_connectedComponentIn ⟨hz₁, show z₁.re < a by linarith⟩
  have hWsub : W ⊆ V ∩ {w : ℂ | w.re < a} := connectedComponentIn_subset _ _
  have hWpre : IsPreconnected W := isPreconnected_connectedComponentIn
  have hWmax : ∀ T : Set ℂ, IsPreconnected T → T ⊆ V ∩ {w : ℂ | w.re < a} → (T ∩ W).Nonempty →
      T ⊆ W := by
    rintro T hT hTsub ⟨x, hxT, hxW⟩
    have := hT.subset_connectedComponentIn hxT hTsub
    rwa [← connectedComponentIn_eq hxW] at this
  -- the component `W` lies on the large side of every chord
  have hWB : ∀ z ∈ V, z.re = a → W ⊆ B z := by
    intro z hz hza
    refine hWpre.subset_right_of_subset_union (hSo z hz hza) (hBo z hz hza) (hSB z hz hza)
      (fun w hw => hcov z hz hza w (hWsub hw).1 fun h => ?_) ⟨z₁, hz₁W, ?_⟩
    · exact absurd h.1 (ne_of_lt (hWsub hw).2)
    · refine (hcov z hz hza z₁ hz₁ fun h => ?_).resolve_left fun h => ?_
      · linarith [h.1]
      · have := hsmall z hz hza z₁ h
        rw [abs_lt] at this
        linarith [this.1]
  -- preconnected subsets off the chord of `z` meeting the small side lie in the small side
  have hSmax : ∀ z ∈ V, z.re = a → ∀ T : Set ℂ, IsPreconnected T → T ⊆ V →
      (∀ w ∈ T, ¬ (w.re = a ∧ t₁ z ≤ w.im ∧ w.im ≤ t₂ z)) → (T ∩ S z).Nonempty → T ⊆ S z := by
    intro z hz hza T hT hTV hTL hTS
    exact hT.subset_left_of_subset_union (hSo z hz hza) (hBo z hz hza) (hSB z hz hza)
      (fun w hw => hcov z hz hza w (hTV hw) (hTL w hw)) hTS
  -- the set of points whose small left half discs lie in `W`
  set A : Set ℂ := {z | ∃ r > 0, ∀ w, dist w z < r → w.re < a → w ∈ W} with hA
  have hA_open : IsOpen A := by
    rw [Metric.isOpen_iff]
    rintro z ⟨r, hr, hz⟩
    refine ⟨r / 2, by positivity, fun z' hz' => ⟨r / 2, by positivity, fun w hw hwa => ?_⟩⟩
    refine hz w ?_ hwa
    have := dist_triangle w z' z
    rw [mem_ball] at hz'
    linarith
  have hhalf : ∀ z ∈ V, z.re = a → ∀ r > 0, ball z r ⊆ V → (ball z r ∩ W).Nonempty → z ∈ A := by
    rintro z hz hza r hr hball ⟨x, hxb, hxW⟩
    refine ⟨r, hr, fun w hw hwa => ?_⟩
    have hsub : ball z r ∩ {w : ℂ | w.re < a} ⊆ W :=
      hWmax _ ((convex_ball z r).inter (convex_halfSpace_re_lt a)).isPreconnected
        (fun w hw => ⟨hball hw.1, hw.2⟩) ⟨x, ⟨hxb, (hWsub hxW).2⟩, hxW⟩
    exact hsub ⟨hw, hwa⟩
  -- the property `A` spreads along chords
  have hprop : ∀ z ∈ V, z.re = a → ∀ x : ℂ, x.re = a → t₁ z < x.im → x.im < t₂ z → x ∈ A →
      ∀ w : ℂ, w.re = a → t₁ z < w.im → w.im < t₂ z → w ∈ A := by
    intro z hz hza x hxa hx1 hx2 hxA w hwa hw1 hw2
    have hφ : Continuous fun s : ℝ => (⟨a, s⟩ : ℂ) := by
      have : (fun s : ℝ => (⟨a, s⟩ : ℂ)) = fun s : ℝ => (a : ℂ) + s * Complex.I := by
        funext s
        apply Complex.ext <;> simp
      rw [this]
      fun_prop
    have hB'_open : IsOpen (interior Wᶜ) := isOpen_interior
    have hdisj : Disjoint ((fun s : ℝ => (⟨a, s⟩ : ℂ)) ⁻¹' A)
        ((fun s : ℝ => (⟨a, s⟩ : ℂ)) ⁻¹' interior Wᶜ) := by
      rw [disjoint_left]
      rintro s ⟨r, hr, hs⟩ hs'
      obtain ⟨r', hr', hball⟩ := Metric.isOpen_iff.1 isOpen_interior _ hs'
      have hρ : 0 < min r r' / 2 := by positivity
      have hd := dist_sub_ofReal (⟨a, s⟩ : ℂ) hρ.le
      have h3 : ((⟨a, s⟩ : ℂ) - ((min r r' / 2 : ℝ) : ℂ)) ∈ W := by
        refine hs _ ?_ ?_
        · rw [hd]; linarith [min_le_left r r']
        · simp only [Complex.sub_re, Complex.ofReal_re]; linarith
      have h4 : ((⟨a, s⟩ : ℂ) - ((min r r' / 2 : ℝ) : ℂ)) ∈ interior Wᶜ := by
        refine hball ?_
        rw [mem_ball, hd]; linarith [min_le_right r r']
      exact interior_subset h4 h3
    have hcover : Ioo (t₁ z) (t₂ z) ⊆ (fun s : ℝ => (⟨a, s⟩ : ℂ)) ⁻¹' A ∪
        (fun s : ℝ => (⟨a, s⟩ : ℂ)) ⁻¹' interior Wᶜ := by
      intro s hs
      have hsV : (⟨a, s⟩ : ℂ) ∈ V := (hchord z hz hza ⟨a, s⟩ rfl hs.1 hs.2).1
      obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hV _ hsV
      by_cases hne : (ball (⟨a, s⟩ : ℂ) r ∩ W).Nonempty
      · exact Or.inl (hhalf _ hsV rfl r hr hball hne)
      · refine Or.inr (mem_interior.2 ⟨ball (⟨a, s⟩ : ℂ) r, fun y hy hyW => hne ⟨y, hy, hyW⟩,
          isOpen_ball, mem_ball_self hr⟩)
    have hxeq : x = ⟨a, x.im⟩ := by rw [← hxa]
    have hweq : w = ⟨a, w.im⟩ := by rw [← hwa]
    have := (isPreconnected_Ioo (a := t₁ z) (b := t₂ z)).subset_left_of_subset_union
      (hA_open.preimage hφ) (hB'_open.preimage hφ) hdisj hcover
      ⟨x.im, ⟨hx1, hx2⟩, by rw [mem_preimage, ← hxeq]; exact hxA⟩
    have hw := this ⟨hw1, hw2⟩
    rw [mem_preimage, ← hweq] at hw
    exact hw
  set Z : Set ℂ := W ∪ {w | w ∈ V ∧ ∃ z ∈ V, z.re = a ∧ z ∈ A ∧
    ((w.re = a ∧ t₁ z < w.im ∧ w.im < t₂ z) ∨ w ∈ S z)} with hZ
  have him : ∀ w x : ℂ, |w.im - x.im| ≤ dist w x := fun w x => by
    rw [dist_eq_norm, ← Complex.sub_im]; exact Complex.abs_im_le_norm _
  have hZopen : IsOpen Z := by
    rw [Metric.isOpen_iff]
    rintro x (hx | ⟨hxV, z, hz, hza, hzA, hx | hx⟩)
    · obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hW_open x hx
      exact ⟨r, hr, fun w hw => Or.inl (hball hw)⟩
    · obtain ⟨hxa, hx1, hx2⟩ := hx
      have hxA : x ∈ A := hprop z hz hza z hza (ht₁ z hz hza) (ht₂ z hz hza) hzA x hxa hx1 hx2
      obtain ⟨r₀, hr₀, hxW⟩ := hxA
      obtain ⟨r₁, hr₁, hball⟩ := Metric.isOpen_iff.1 hV x hxV
      set r := min (min r₀ r₁) (min (x.im - t₁ z) (t₂ z - x.im)) with hr
      have hrpos : 0 < r := lt_min (lt_min hr₀ hr₁) (lt_min (by linarith) (by linarith))
      have hr_le₀ : r ≤ r₀ := (min_le_left _ _).trans (min_le_left _ _)
      have hr_le₁ : r ≤ r₁ := (min_le_left _ _).trans (min_le_right _ _)
      have hr_le₂ : r ≤ x.im - t₁ z := (min_le_right _ _).trans (min_le_left _ _)
      have hr_le₃ : r ≤ t₂ z - x.im := (min_le_right _ _).trans (min_le_right _ _)
      have hchord_of : ∀ w ∈ ball x r, w.re = a → t₁ z < w.im ∧ w.im < t₂ z := by
        intro w hw hwa
        have h := him w x
        rw [mem_ball] at hw
        rw [abs_le] at h
        constructor <;> linarith [h.1, h.2]
      -- the right half disc lies in the small side
      have hHR : ball x r ∩ {w : ℂ | a < w.re} ⊆ S z := by
        refine hSmax z hz hza _ ((convex_ball x r).inter (convex_halfSpace_re_gt a)).isPreconnected
          (fun w hw => hball (ball_subset_ball hr_le₁ hw.1))
          (fun w hw h => absurd h.1 (ne_of_gt hw.2)) ?_
        obtain ⟨w', hw'S, hw'd⟩ := Metric.mem_closure_iff.1 (hchord z hz hza x hxa hx1 hx2).2.1 r
          hrpos
        have hw'b : w' ∈ ball x r := by rw [mem_ball, dist_comm]; exact hw'd
        rcases lt_trichotomy w'.re a with h | h | h
        · exfalso
          have : w' ∈ W := hxW w' (lt_of_lt_of_le hw'b hr_le₀) h
          exact (hSB z hz hza).le_bot ⟨hw'S, hWB z hz hza this⟩
        · exfalso
          obtain ⟨h5, h6⟩ := hchord_of w' hw'b h
          exact (hchord z hz hza w' h h5 h6).2.2.1 hw'S
        · exact ⟨w', ⟨hw'b, h⟩, hw'S⟩
      refine ⟨r, hrpos, fun w hw => ?_⟩
      have hwV : w ∈ V := hball (ball_subset_ball hr_le₁ hw)
      rcases lt_trichotomy w.re a with h | h | h
      · exact Or.inl (hxW w (lt_of_lt_of_le hw hr_le₀) h)
      · exact Or.inr ⟨hwV, z, hz, hza, hzA, Or.inl ⟨h, hchord_of w hw h⟩⟩
      · exact Or.inr ⟨hwV, z, hz, hza, hzA, Or.inr (hHR ⟨hw, h⟩)⟩
    · obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 (hV.inter (hSo z hz hza)) x ⟨hxV, hx⟩
      exact ⟨r, hr, fun w hw => Or.inr ⟨(hball hw).1, z, hz, hza, hzA, Or.inr (hball hw).2⟩⟩
  have hZclosed : closure Z ∩ V ⊆ Z := by
    rintro x ⟨hxcl, hxV⟩
    rw [Metric.mem_closure_iff] at hxcl
    -- a ball around `x` off the line that meets `Z` lies in `W` or in a small side
    have hoff : ∀ r > 0, ball x r ⊆ V → (∀ w ∈ ball x r, w.re ≠ a) →
        (∀ w ∈ ball x r ∩ W, ball x r ⊆ {w : ℂ | w.re < a}) → x ∈ Z := by
      intro r hr hball hoffline hWcase
      obtain ⟨w, hwZ, hwd⟩ := hxcl r hr
      have hwb : w ∈ ball x r := by rw [mem_ball, dist_comm]; exact hwd
      rcases hwZ with hwW | ⟨hwV, z, hz, hza, hzA, hw | hw⟩
      · exact Or.inl (hWmax _ (convex_ball x r).isPreconnected
          (fun y hy => ⟨hball hy, hWcase w ⟨hwb, hwW⟩ hy⟩) ⟨w, hwb, hwW⟩ (mem_ball_self hr))
      · exact absurd hw.1 (hoffline w hwb)
      · have := hSmax z hz hza _ (convex_ball x r).isPreconnected hball
          (fun y hy h => hoffline y hy h.1) ⟨w, hwb, hw⟩
        exact Or.inr ⟨hxV, z, hz, hza, hzA, Or.inr (this (mem_ball_self hr))⟩
    rcases lt_trichotomy x.re a with hxa | hxa | hxa
    · obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 (hV.inter hleft_open) x ⟨hxV, hxa⟩
      exact hoff r hr (fun w hw => (hball hw).1) (fun w hw => ne_of_lt (hball hw).2)
        fun w _ y hy => (hball hy).2
    · -- `x` on the line
      have hx1 := ht₁ x hxV hxa
      have hx2 := ht₂ x hxV hxa
      obtain ⟨r₁, hr₁, hball⟩ := Metric.isOpen_iff.1 hV x hxV
      set r := min r₁ (min (x.im - t₁ x) (t₂ x - x.im)) with hr
      have hrpos : 0 < r := lt_min hr₁ (lt_min (by linarith) (by linarith))
      have hr_le₁ : r ≤ r₁ := min_le_left _ _
      have hr_le₂ : r ≤ x.im - t₁ x := (min_le_right _ _).trans (min_le_left _ _)
      have hr_le₃ : r ≤ t₂ x - x.im := (min_le_right _ _).trans (min_le_right _ _)
      have hballV : ball x r ⊆ V := (ball_subset_ball hr_le₁).trans hball
      have hchord_of : ∀ w ∈ ball x r, t₁ x < w.im ∧ w.im < t₂ x := by
        intro w hw
        have h := him w x
        rw [mem_ball] at hw
        rw [abs_le] at h
        constructor <;> linarith [h.1, h.2]
      -- if the ball meets `W`, then `x` has the property `A`
      have hcaseW : (ball x r ∩ W).Nonempty → x ∈ Z := fun hne =>
        Or.inr ⟨hxV, x, hxV, hxa, hhalf x hxV hxa r hrpos hballV hne, Or.inl ⟨hxa, hx1, hx2⟩⟩
      obtain ⟨w, hwZ, hwd⟩ := hxcl r hrpos
      have hwb : w ∈ ball x r := by rw [mem_ball, dist_comm]; exact hwd
      rcases hwZ with hwW | ⟨hwV, z, hz, hza, hzA, hw | hw⟩
      · exact hcaseW ⟨w, hwb, hwW⟩
      · obtain ⟨hwa, hw1, hw2⟩ := hw
        obtain ⟨r', hr', hwW⟩ := hprop z hz hza z hza (ht₁ z hz hza) (ht₂ z hz hza) hzA w hwa
          hw1 hw2
        rw [mem_ball] at hwb
        have hρ : 0 < min r' (r - dist w x) / 2 := by
          have : 0 < r - dist w x := by linarith
          positivity
        have hd := dist_sub_ofReal w hρ.le
        refine hcaseW ⟨w - ((min r' (r - dist w x) / 2 : ℝ) : ℂ), ?_, hwW _ ?_ ?_⟩
        · rw [mem_ball]
          have := dist_triangle (w - ((min r' (r - dist w x) / 2 : ℝ) : ℂ)) w x
          have := min_le_right r' (r - dist w x)
          linarith
        · rw [hd]
          have := min_le_left r' (r - dist w x)
          linarith
        · simp only [Complex.sub_re, Complex.ofReal_re]; linarith
      · by_cases hx : t₁ z < x.im ∧ x.im < t₂ z
        · have hxA : x ∈ A := hprop z hz hza z hza (ht₁ z hz hza) (ht₂ z hz hza) hzA x hxa
            hx.1 hx.2
          exact Or.inr ⟨hxV, x, hxV, hxa, hxA, Or.inl ⟨hxa, hx1, hx2⟩⟩
        · have hsub : ball x r ⊆ S z := by
            refine hSmax z hz hza _ (convex_ball x r).isPreconnected hballV (fun y hy h => ?_)
              ⟨w, hwb, hw⟩
            obtain ⟨hya, hy1, hy2⟩ := h
            obtain ⟨hy3, hy4⟩ := hchord_of y hy
            rw [not_and_or, not_lt, not_lt] at hx
            rcases hx with hx | hx
            · exact hends z hz hza ⟨a, t₁ z⟩ rfl (Or.inl rfl)
                (hchord x hxV hxa ⟨a, t₁ z⟩ rfl (by simp only; linarith)
                  (by simp only; linarith)).1
            · exact hends z hz hza ⟨a, t₂ z⟩ rfl (Or.inr rfl)
                (hchord x hxV hxa ⟨a, t₂ z⟩ rfl (by simp only; linarith)
                  (by simp only; linarith)).1
          exact Or.inr ⟨hxV, z, hz, hza, hzA, Or.inr (hsub (mem_ball_self hrpos))⟩
    · obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 (hV.inter hright_open) x ⟨hxV, hxa⟩
      refine hoff r hr (fun w hw => (hball hw).1) (fun w hw => ne_of_gt (hball hw).2)
        fun w hw => ?_
      have h3 : w.re < a := (hWsub hw.2).2
      have h4 : a < w.re := (hball hw.1).2
      exact absurd h3 (not_lt.2 h4.le)
  have hVZ : V ⊆ Z := hVc.subset_of_closure_inter_subset hZopen ⟨z₁, hz₁, Or.inl hz₁W⟩ hZclosed
  rcases hVZ hz₂ with h | ⟨-, z, hz, hza, -, h | h⟩
  · have : z₂.re < a := (hWsub h).2
    linarith
  · linarith [h.1]
  · have := hsmall z hz hza z₂ h
    rw [abs_lt] at this
    linarith [this.2]

end Jordan
