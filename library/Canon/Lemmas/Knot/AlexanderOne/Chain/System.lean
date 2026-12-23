/-
Generic systems of chains over prescribed steps along given curves.
-/
import Canon.Lemmas.Knot.AlexanderOne.Chain.Branches
import Canon.Lemmas.Knot.AlexanderOne.Chain.Generic

/-!
# Systems of chains over steps

Steps along finitely many framed curves, each with a sign, and small distinct shifts for them
give a system of chains: the movie of a step starts at its curve with the field scaled by the
signed shift, and its raise grows with the shift.  Offsets of different curves meet only at equal
shifts, so the starts are disjoint at equal height, and small perturbations make the system
generic, together with any finitely many further movies without offset, as those of discs.

## Main definitions

* `Knot.AlexanderOne.Chain.WalkSteps`
* `Knot.AlexanderOne.Chain.WalkSteps.Movies` and its `system`

## Main results

* `Knot.AlexanderOne.Chain.WalkSteps.exists_movies`
-/

open scoped ContDiff Topology
open Set Real Function Filter

noncomputable section

namespace Knot.AlexanderOne.Chain

/-- Finitely many rows of steps, each with a label and a sign. -/
structure WalkSteps (k : Type*) where
  /-- The number of rows. -/
  count : ℕ
  /-- The number of steps of each row. -/
  length : Fin count → ℕ
  /-- There is one. -/
  length_pos : ∀ i, 0 < length i
  /-- The labels. -/
  label : ∀ i, Fin (length i) → k
  /-- The signs. -/
  sign : ∀ i, Fin (length i) → ℤ
  /-- They are `1` or `-1`. -/
  sign_eq : ∀ i p, sign i p = 1 ∨ sign i p = -1

namespace WalkSteps

variable {k : Type*}

/-- A step of one of the rows. -/
abbrev Step (P : WalkSteps k) : Type := Σ i : Fin P.count, Fin (P.length i)

/-- The foot of the axis of a row. -/
def axisFoot (i : ℕ) : EuclideanSpace ℝ (Fin 3) := !₂[3 * (i : ℝ), 0, 0]

/-- The axes of two rows are far apart. -/
theorem two_lt_norm_flatPart_axisFoot_sub {i j : ℕ} (h : i ≠ j) :
    2 < ‖flatPart (axisFoot i - axisFoot j)‖ := by
  have h1 : (1 : ℝ) ≤ |(i : ℝ) - j| := by
    rcases lt_or_gt_of_ne h with hlt | hlt
    · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (Nat.cast_le.2 hlt.le))]
      have : (i : ℝ) + 1 ≤ j := by exact_mod_cast hlt
      linarith
    · rw [abs_of_nonneg (sub_nonneg.2 (Nat.cast_le.2 hlt.le))]
      have : (j : ℝ) + 1 ≤ i := by exact_mod_cast hlt
      linarith
  have h2 := PiLp.norm_apply_le (flatPart (axisFoot i - axisFoot j)) 0
  rw [flatPart_apply] at h2 ⊢
  simp [axisFoot, ← mul_sub] at h2 ⊢
  linarith

/-- Thick movies for the steps: they start at the curves with the fields scaled by the signed
shifts and end at circles stacked on the axes of the rows. -/
structure Movies (P : WalkSteps k) (b n : k → ℝ → EuclideanSpace ℝ (Fin 3)) (width : ℝ) where
  /-- The shifts. -/
  shift : P.Step → ℝ
  /-- They are positive. -/
  shift_pos : ∀ z, 0 < shift z
  /-- They are less than the width. -/
  shift_lt : ∀ z, shift z < width
  /-- They are distinct. -/
  shift_injective : Injective shift
  /-- The curves. -/
  curve : P.Step → ℝ → ℝ → EuclideanSpace ℝ (Fin 3)
  /-- The fields. -/
  field : P.Step → ℝ → ℝ → EuclideanSpace ℝ (Fin 3)
  /-- The perturbations. -/
  perturb : P.Step → Fin 3 → EuclideanSpace ℝ (Fin 3)
  /-- The families are thick. -/
  thick : ∀ z, IsThickFamily (curve z) (field z)
  /-- So are the perturbed families. -/
  cross_ne : ∀ z, ∀ c t a : ℝ, |a| ≤ 1 →
    cross (deriv (branch (curve z) (field z) (perturb z) a c) t) (field z (moveTime c) t) ≠ 0
  /-- The families start at the curves. -/
  curve_zero : ∀ z, curve z 0 = b (P.label z.1 z.2)
  /-- with the scaled fields. -/
  field_zero : ∀ z, field z 0 =
    fun t => ((P.sign z.1 z.2 : ℝ) * shift z) • n (P.label z.1 z.2) t
  /-- They end at circles on the axes. -/
  curve_one : ∀ z, curve z 1 = axisCircle (axisFoot (z.1 : ℕ) + (2 * (z.2 : ℝ)) • vert)
  /-- with the vertical field. -/
  field_one : ∀ z, field z 1 = fun _ => vert

variable {P : WalkSteps k} {b n : k → ℝ → EuclideanSpace ℝ (Fin 3)} {width : ℝ}

/-- The system of chains of the movies, with base `m`, slope `A` and the raises `T` plus the
shifts. -/
def Movies.system (M : P.Movies b n width)
    (hinj : ∀ y s t, b y s = b y t → (s : Real.Angle) = t)
    (hoff : ∀ y y' t t' s s', |s| ≤ width → |s'| ≤ width →
      b y t + s • n y t = b y' t' + s' • n y' t' → s = s' ∧ b y t = b y' t')
    (m : ℝ) {A : ℝ} (hA : 0 < A) {T : ℝ} (hT : 0 ≤ T) : ChainSystem where
  count := P.count
  chain i :=
    { pieces := P.length i
      pieces_pos := P.length_pos i
      axis := axisFoot (i : ℕ)
      base := m
      slope := A
      slope_pos := hA
      curve := fun p => M.curve ⟨i, p⟩
      field := fun p => M.field ⟨i, p⟩
      perturb := fun p => M.perturb ⟨i, p⟩
      raise := fun p => T + M.shift ⟨i, p⟩
      raise_nonneg := fun p => add_nonneg hT (M.shift_pos _).le
      thick := fun p => M.thick _
      cross_ne := fun p => M.cross_ne _
      curve_one := fun p => M.curve_one _
      field_one := fun p => M.field_one _ }
  base_eq _ _ := rfl
  slope_eq _ _ := rfl
  far i j h := two_lt_norm_flatPart_axisFoot_sub (Fin.val_ne_of_ne h)
  static := by
    intro i j p q a a' s t ha ha' hh he
    simp only [M.curve_zero, M.field_zero, smul_smul] at he
    have hsgn : ∀ (z : P.Step), |(P.sign z.1 z.2 : ℝ)| = 1 := fun z => by
      rcases P.sign_eq z.1 z.2 with h | h <;> simp [h]
    have hle : ∀ (z : P.Step) (c : ℝ), |c| ≤ 1 →
        |c * ((P.sign z.1 z.2 : ℝ) * M.shift z)| = M.shift z * |c| ∧
          |c * ((P.sign z.1 z.2 : ℝ) * M.shift z)| ≤ width := fun z c hc => by
      have e : |c * ((P.sign z.1 z.2 : ℝ) * M.shift z)| = M.shift z * |c| := by
        rw [abs_mul, abs_mul, hsgn z, abs_of_pos (M.shift_pos z)]
        ring
      exact ⟨e, e.trans_le ((mul_le_of_le_one_right (M.shift_pos z).le hc).trans
        (M.shift_lt z).le)⟩
    obtain ⟨heq, hpt⟩ := hoff _ _ _ _ _ _ (hle ⟨i, p⟩ a ha).2 (hle ⟨j, q⟩ a' ha').2 he
    have habs : M.shift ⟨i, p⟩ * |a| = M.shift ⟨j, q⟩ * |a'| := by
      rw [← (hle ⟨i, p⟩ a ha).1, ← (hle ⟨j, q⟩ a' ha').1, heq]
    have hz : (⟨i, p⟩ : P.Step) = ⟨j, q⟩ := M.shift_injective (by
      rcases lt_trichotomy (M.shift ⟨i, p⟩) (M.shift ⟨j, q⟩) with h | h | h
      · exact absurd habs (mul_abs_lt_of_height_eq hA (add_nonneg hT (M.shift_pos _).le)
          (add_lt_add_right h T) (M.shift_pos _) h ha ha' hh).ne
      · exact h
      · exact absurd habs (mul_abs_lt_of_height_eq hA (add_nonneg hT (M.shift_pos _).le)
          (add_lt_add_right h T) (M.shift_pos _) h ha' ha hh.symm).ne')
    cases hz
    refine ⟨rfl, rfl, ?_, hinj _ _ _ hpt⟩
    refine mul_right_cancel₀ (mul_ne_zero ?_ (M.shift_pos _).ne') heq
    rcases P.sign_eq i p with h | h <;> simp [h]

/-- **Generic movies exist.** Over framed curves that deform with both fields to the circle, any
steps have movies with shifts below any bound, whose systems are all generic.  Finitely many other
thick families are perturbed with them, so that their middle branches stay immersed, cross each
other and the branches of the steps only regularly, and have no points at three angles.  No three
branches of the steps meet in one point. -/
theorem exists_movies [Finite k] (P : WalkSteps k)
    (hhom : ∀ y, IsFramedHomotopic (circleCurve 1) (fun _ => vert) (b y) (n y))
    (hhom' : ∀ y, IsFramedHomotopic (circleCurve 1) (fun _ => vert) (b y) fun t => -n y t)
    (hw : 0 < width) {δ : ℝ} (hδ : 0 < δ) {ι : Type*} [Finite ι]
    {Γ' W' : ι → ℝ → ℝ → EuclideanSpace ℝ (Fin 3)}
    (hthick' : ∀ i, IsThickFamily (Γ' i) (W' i)) :
    ∃ (M : P.Movies b n width) (τ' : ι → Fin 3 → EuclideanSpace ℝ (Fin 3)),
      (∀ z, M.shift z < δ) ∧
      (∀ hinj hoff m (A : ℝ) (hA : 0 < A) (T : ℝ) (hT : 0 ≤ T),
        (M.system hinj hoff m hA hT).IsGeneric ∧ (M.system hinj hoff m hA hT).HasNoTriple) ∧
      (∀ i c t, cross (deriv (branch (Γ' i) (W' i) (τ' i) 0 c) t) (W' i (moveTime c) t) ≠ 0) ∧
      (∀ i j, ∀ x : ℝ × ℝ × ℝ, x.1 ∈ Ioo (-3 / 8 : ℝ) (-1 / 8) →
        (i ≠ j ∨ (x.2.1 : Real.Angle) ≠ x.2.2) →
        branch (Γ' i) (W' i) (τ' i) 0 x.1 x.2.1 = branch (Γ' j) (W' j) (τ' j) 0 x.1 x.2.2 →
        crossingDet (branch (Γ' i) (W' i) (τ' i) 0) (branch (Γ' j) (W' j) (τ' j) 0) x ≠ 0) ∧
      (∀ i, ∀ c s t u : ℝ, c ∈ Ioo (-3 / 8 : ℝ) (-1 / 8) → (s : Real.Angle) ≠ t →
        (s : Real.Angle) ≠ u → (t : Real.Angle) ≠ u →
        branch (Γ' i) (W' i) (τ' i) 0 c s = branch (Γ' i) (W' i) (τ' i) 0 c t →
        branch (Γ' i) (W' i) (τ' i) 0 c s ≠ branch (Γ' i) (W' i) (τ' i) 0 c u) ∧
      ∀ i z d, ∀ x : ℝ × ℝ × ℝ, x.1 ∈ Ioo (-3 / 8 : ℝ) (-1 / 8) →
        branch (Γ' i) (W' i) (τ' i) 0 x.1 x.2.1 =
          movingBranch (M.curve z) (M.field z) (M.perturb z) (branchOffset d) x.1 x.2.2 →
        crossingDet (branch (Γ' i) (W' i) (τ' i) 0)
          (movingBranch (M.curve z) (M.field z) (M.perturb z) (branchOffset d)) x ≠ 0 := by
  classical
  have hν : ∀ z : P.Step, IsFramedHomotopic (circleCurve 1) (fun _ => vert)
      (b (P.label z.1 z.2)) fun t => (P.sign z.1 z.2 : ℝ) • n (P.label z.1 z.2) t := fun z => by
    rcases P.sign_eq z.1 z.2 with h | h <;> rw [h]
    · simpa using hhom _
    · simpa using hhom' _
  have hev := eventually_all.2 fun z : P.Step => eventually_exists_thickFamily (hν z)
  obtain ⟨η, hη, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hev
  obtain ⟨u, hu, huη, huδ, huw⟩ : ∃ u > 0, u ≤ η ∧ u ≤ δ ∧ u ≤ width :=
    ⟨min η (min δ width), lt_min hη (lt_min hδ hw), min_le_left _ _,
      (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
  let idx := Fintype.equivFin P.Step
  let ε : P.Step → ℝ := fun z => u * (((idx z : ℕ) + 1) / (Fintype.card P.Step + 2))
  have hε : ∀ z, 0 < ε z ∧ ε z < u := fun z => by
    refine ⟨by positivity, mul_lt_of_lt_one_right hu ?_⟩
    rw [div_lt_one (by positivity)]
    have : ((idx z : ℕ) : ℝ) < Fintype.card P.Step := by exact_mod_cast (idx z).2
    linarith
  have hεinj : Injective ε := fun z z' h => by
    have h1 := mul_left_cancel₀ hu.ne' h
    rw [div_left_inj' (by positivity), add_left_inj] at h1
    exact idx.injective (Fin.ext (by exact_mod_cast h1))
  choose Γ W hthick h0 hW0 h1 hW1 using fun z : P.Step =>
    hsub (a := ε z) ⟨(hε z).1, (hε z).2.trans_le huη⟩ z
      (axisFoot (z.1 : ℕ) + (2 * (z.2 : ℝ)) • vert)
  have : Fintype ι := Fintype.ofFinite ι
  let G : ι ⊕ P.Step → ℝ → ℝ → EuclideanSpace ℝ (Fin 3) := Sum.elim Γ' Γ
  let H : ι ⊕ P.Step → ℝ → ℝ → EuclideanSpace ℝ (Fin 3) := Sum.elim W' W
  have hthickGH : ∀ m, IsThickFamily (G m) (H m) := fun m => by
    cases m
    exacts [hthick' _, hthick _]
  have hU : ∀ᶠ τ in 𝓝 (0 : ι ⊕ P.Step → Fin 3 → EuclideanSpace ℝ (Fin 3)), ∀ m, ∀ c t a : ℝ,
      |a| ≤ 1 → cross (deriv (branch (G m) (H m) (τ m) a c) t) (H m (moveTime c) t) ≠ 0 :=
    eventually_all.2 fun m =>
      Tendsto.eventually (f := fun τ : ι ⊕ P.Step → Fin 3 → EuclideanSpace ℝ (Fin 3) => τ m)
        ((continuous_apply m).tendsto' 0 0 rfl) (eventually_cross_branch_ne_zero (hthickGH m))
  obtain ⟨σ, hσ, hall, htri⟩ := exists_mem_generic_perturbation
    (fun m => (hthickGH m).contDiff_curve) (fun m => (hthickGH m).contDiff_field)
    (A := fun d : Option Bool => d.elim (fun _ => 0) branchOffset)
    (fun d => match d with
      | none => contDiff_const
      | some d => contDiff_branchOffset d) hU
  have hτ : ∀ z, ∀ c t a : ℝ, |a| ≤ 1 →
      cross (deriv (branch (Γ z) (W z) (σ (.inr z)) a c) t) (W z (moveTime c) t) ≠ 0 :=
    fun z => hσ (.inr z)
  let M : P.Movies b n width :=
    { shift := ε
      shift_pos := fun z => (hε z).1
      shift_lt := fun z => (hε z).2.trans_le huw
      shift_injective := hεinj
      curve := Γ
      field := W
      perturb := fun z => σ (.inr z)
      thick := hthick
      cross_ne := hτ
      curve_zero := h0
      field_zero := fun z => by
        rw [hW0]
        funext t
        simp [smul_smul, mul_comm]
      curve_one := h1
      field_one := hW1 }
  refine ⟨M, fun i => σ (.inl i), fun z => (hε z).2.trans_le huδ,
    fun hinj hoff m A hA T hT => ?_, fun i c t => hσ (.inl i) c t 0 (by simp),
    fun i j x hx hne he => hall (.inl i) (.inl j) none none x hx (hne.imp_left (by simp)) he,
    fun i c s t u hc hst hsu htu =>
      htri (.inl i) (.inl i) (.inl i) none none none c s t u hc (.inr hst) (.inr hsu) (.inr htu),
    fun i z d x hx he => hall (.inl i) (.inr z) none (some d) x hx (.inl (by simp)) he⟩
  -- two branches of one step at one angle are apart
  have hsep : ∀ {z z' : P.Step} {d d' : Bool} {c s t : ℝ}, c ∈ Ioo (-3 / 8 : ℝ) (-1 / 8) →
      ((⟨z, d⟩ : (M.system hinj hoff m hA hT).Branch) ≠ ⟨z', d'⟩ ∨ (s : Real.Angle) ≠ t) →
      (M.system hinj hoff m hA hT).movie (z, d) c s =
        (M.system hinj hoff m hA hT).movie (z', d') c t →
      (Sum.inr z : ι ⊕ P.Step) ≠ .inr z' ∨ (s : Real.Angle) ≠ t := by
    intro z z' d d' c s t hc hne he
    by_contra hcon
    simp only [not_or, not_not] at hcon
    obtain ⟨hz, hang⟩ := hcon
    obtain rfl := Sum.inr_injective hz
    have hd : d ≠ d' := fun h => (hne.resolve_left fun hB => hB (by rw [h])) hang
    obtain ⟨l, hl⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 hang
    have hper := periodic_branch (hthick z) (τ := σ (.inr z)) (branchOffset d' c) c
    have he' : branch (Γ z) (W z) (σ (.inr z)) (branchOffset d c) c s =
        branch (Γ z) (W z) (σ (.inr z)) (branchOffset d' c) c t := he
    rw [show s = t + l * (2 * π) by linarith] at he'
    rw [← hper.int_mul l t] at he'
    simp only [branch, add_right_inj] at he'
    have hW : W z (moveTime c) (t + l * (2 * π)) ≠ 0 := fun h0' =>
      hτ z c (t + l * (2 * π)) 0 (by simp) (by simp [h0', cross])
    exact hd (branchOffset_injective (abs_le.2 ⟨by linarith [hc.1], by linarith [hc.2]⟩)
      (smul_left_injective ℝ hW he'))
  constructor
  · rintro ⟨z, d⟩ ⟨z', d'⟩ x hx hne he
    exact hall (.inr z) (.inr z') (some d) (some d') x hx (hsep hx hne he) he
  · rintro ⟨z, d⟩ ⟨z', d'⟩ ⟨z'', d''⟩ c s t u hc h1 h2 h3 he he'
    exact htri (.inr z) (.inr z') (.inr z'') (some d) (some d') (some d'') c s t u hc
      (hsep hc h1 he) (hsep hc h2 he') (hsep hc h3 (he.symm.trans he')) he he'

/-- At time zero a branch is the curve of its step, shifted by half the signed shift. -/
theorem Movies.movie_zero (M : P.Movies b n width) (hinj hoff) (m : ℝ) {A : ℝ} (hA : 0 < A)
    {T : ℝ} (hT : 0 ≤ T) (z : P.Step) (d : Bool) (t : ℝ) :
    (M.system hinj hoff m hA hT).movie (z, d) 0 t = b (P.label z.1 z.2) t +
      ((if d then 1 else -1) * (P.sign z.1 z.2 : ℝ) * M.shift z / 2) • n (P.label z.1 z.2) t := by
  show branch (M.curve z) (M.field z) (M.perturb z) (branchOffset d 0) 0 t = _
  rw [branch_of_ge (by norm_num), M.curve_zero, M.field_zero, branchOffset, timeOffset_zero]
  dsimp only
  rw [smul_smul]
  congr 2
  cases d <;> simp <;> ring

end WalkSteps

end Knot.AlexanderOne.Chain
