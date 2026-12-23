/-
The levels of a saddle on a square moved onto curves of the same shape.
-/
import Canon.Lemmas.FloerLinks.MorseFlat.LineMove
import Canon.Lemmas.FloerLinks.MorseFlat.SaddleModel
import Canon.Lemmas.FoamCategories.Lasagna.RoundDisc

/-!
# The levels of a saddle moved in a disc

In tilted coordinates a level meets each horizontal line in two points, symmetric data of one
function.  A move on each vertical line fits the gap in the middle and a move on each horizontal
line the two points, so the levels go onto the curves `y₀² = v` by homeomorphisms that are
continuous in the time and move nothing outside the disc.

## Main results

* `FloerLinks.MorseFlat.SquareInDisc.exists_saddleMoves`: the homeomorphisms.
-/

open Set FoamCat

noncomputable section

namespace FloerLinks.MorseFlat

/-- Half the chord of the disc of radius `r` at the distance `x` from the centre. -/
def halfChord (r x : ℝ) : ℝ := √(max 0 (r ^ 2 - x ^ 2))

theorem halfChord_nonneg (r x : ℝ) : 0 ≤ halfChord r x := Real.sqrt_nonneg _

theorem halfChord_le_abs {r x y : ℝ} (h : r ^ 2 ≤ x ^ 2 + y ^ 2) : halfChord r x ≤ |y| :=
  (Real.sqrt_le_left (abs_nonneg y)).2 (by
    rw [sq_abs]
    exact max_le (sq_nonneg y) (by linarith))

theorem le_halfChord {r x y : ℝ} (h : x ^ 2 + y ^ 2 ≤ r ^ 2) : y ≤ halfChord r x :=
  Real.le_sqrt_of_sq_le (le_max_of_le_right (by linarith))

@[fun_prop]
theorem continuous_halfChord (r : ℝ) : Continuous (halfChord r) := by
  unfold halfChord
  fun_prop

namespace SquareInDisc

variable (S : SquareInDisc) {c g : ℝ → ℝ} {v : ℝ × ℝ → ℝ}

theorem halfChord_v : halfChord S.r S.v = S.u := by
  rw [halfChord, show S.r ^ 2 - S.v ^ 2 = S.u ^ 2 by linarith [S.sq_add_sq],
    max_eq_right (sq_nonneg _), Real.sqrt_sq S.bounds.1.le]

/-- **The moves.**  The levels at the numbers `c z` go onto the curves `y₀² = v (z, y₁)`, whose
gaps `|y₁| < g z` open with those of the levels. -/
theorem exists_saddleMoves (hc : Continuous c) (hg : Continuous g) (hv : Continuous v)
    (hcl : ∀ z, |c z| ≤ S.lam) (hg01 : ∀ z, 0 ≤ g z ∧ g z < S.v)
    (hg0 : ∀ z, g z = 0 ↔ c z ≤ 0)
    (hend : ∀ z, v (z, S.v) = S.u ^ 2 ∧ v (z, -S.v) = S.u ^ 2)
    (hlt : ∀ z s, |s| < S.v → v (z, s) + s ^ 2 < S.r ^ 2)
    (hnonpos : ∀ z s, |s| ≤ S.v → (v (z, s) ≤ 0 ↔ 0 ≤ c z ∧ |s| ≤ g z))
    (hneg : ∀ z s, |s| ≤ S.v → (v (z, s) < 0 ↔ |s| < g z)) :
    ∃ H : ℝ → (ℝ × ℝ) ≃ₜ (ℝ × ℝ), Continuous (fun p : ℝ × (ℝ × ℝ) => H p.1 p.2) ∧
      (∀ z, ∀ p : ℝ × ℝ, S.r ^ 2 ≤ p.1 ^ 2 + p.2 ^ 2 → H z p = p) ∧
      ∀ z p, p ∈ S.level (c z) ↔
        |(H z p).2| ≤ S.v ∧ (H z p).1 ^ 2 = v (z, (H z p).2) := by
  obtain ⟨A, hA, hends, hsum, hlevel⟩ := S.exists_branch
  obtain ⟨hu, hv0, hlu, hlv, hlr, hvr⟩ := S.bounds
  have hr := S.r_pos
  have huv := S.sq_add_sq
  set V := S.v with hV
  set κ : ℝ → ℝ := fun z => max (c z) 0 * (15 / 16) with hκdef
  have hκ0 : ∀ z, 0 ≤ κ z := fun z => mul_nonneg (le_max_right _ _) (by norm_num)
  have hκV : ∀ z, κ z < V := fun z => by
    have := max_le (abs_le.1 (hcl z)).2 S.lam_pos.le
    simp only [hκdef]
    linarith [S.lam_pos]
  have hκiff : ∀ z, κ z = 0 ↔ g z = 0 := fun z => by
    rw [hg0]
    simp [hκdef]
  -- the moves on vertical lines
  set lam : ℝ → ℝ := fun x => min 1 (halfChord S.r x / V) with hlamdef
  have hlam0 : ∀ x, 0 ≤ lam x := fun x => le_min zero_le_one (div_nonneg (halfChord_nonneg _ _) hv0.le)
  have hlamR : ∀ x, V * lam x ≤ halfChord S.r x := fun x =>
    (mul_le_mul_of_nonneg_left (min_le_right _ _) hv0.le).trans (by rw [mul_div_cancel₀ _ hv0.ne'])
  have hlam1 : ∀ x, x ^ 2 ≤ S.u ^ 2 → lam x = 1 := fun x hx =>
    min_eq_left ((one_le_div hv0).2 (le_halfChord (by linarith)))
  have hcol : ∀ z x, CollapseTogether (V * lam x) (-(κ z * lam x), κ z * lam x)
      (-(g z * lam x), g z * lam x) := fun z x => by
    have h0 := hlam0 x
    have b₁ := mul_le_mul_of_nonneg_right (hκV z).le h0
    have b₂ := mul_le_mul_of_nonneg_right (hg01 z).2.le h0
    have a₁ := mul_nonneg (hκ0 z) h0
    have a₂ := mul_nonneg (hg01 z).1 h0
    rcases h0.eq_or_lt with e | e
    · constructor <;> simp [← e]
    have k₁ : κ z * lam x ≠ V * lam x := fun h => (hκV z).ne (mul_right_cancel₀ e.ne' h)
    have k₂ : g z * lam x ≠ V * lam x := fun h => (hg01 z).2.ne (mul_right_cancel₀ e.ne' h)
    refine ⟨⟨by linarith, by linarith, b₁⟩, ⟨by linarith, by linarith, b₂⟩, ?_, ?_,
      iff_of_false k₁ k₂⟩
    · exact iff_of_false (fun h => k₁ (by linarith)) fun h => k₂ (by linarith)
    · rw [neg_eq_self, mul_eq_zero_iff_right e.ne', neg_eq_self, mul_eq_zero_iff_right e.ne',
        hκiff]
  let col : ℝ → (ℝ × ℝ) ≃ₜ (ℝ × ℝ) := fun z =>
    columnMove _ _ _ (by fun_prop) (by fun_prop) (by fun_prop) (hcol z)
  -- the inverse move on a line near the middle
  set ψ : ℝ → ℝ → ℝ := fun z s => lineMove V (-g z, g z) (-κ z, κ z) s with hψdef
  have hmid : ∀ z, CollapseTogether V (-κ z, κ z) (-g z, g z) := fun z => by
    simpa [hlam1 0 (by nlinarith)] using hcol z 0
  have hψc : Continuous fun y : ℝ × ℝ => ψ y.1 y.2 := by
    simp only [hψdef]
    exact continuous_lineMove continuous_const (by fun_prop) (by fun_prop) continuous_snd
      fun y => (hmid y.1).symm
  have hψe : ∀ z, ψ z V = V ∧ ψ z (-V) = -V ∧ ψ z (g z) = κ z ∧ ψ z (-g z) = -κ z := fun z =>
    ⟨lineMove_of_le (hmid z).symm le_rfl, lineMove_of_le_neg (hmid z).symm le_rfl,
      lineMove_snd (hmid z).symm, lineMove_fst (hmid z).symm⟩
  have hψm : ∀ z, StrictMono (ψ z) := fun z => strictMono_lineMove (hmid z).symm
  have hψV : ∀ z s, |ψ z s| ≤ V ↔ |s| ≤ V := fun z s => by
    rw [abs_le, abs_le]
    conv_lhs => rw [← (hψe z).2.1, (hψm z).le_iff_le]
    conv_lhs => arg 2; rw [← (hψe z).1, (hψm z).le_iff_le]
  have hψg : ∀ z s, (|ψ z s| ≤ κ z ↔ |s| ≤ g z) ∧ (|ψ z s| < κ z ↔ |s| < g z) := fun z s => by
    rw [abs_le, abs_le, abs_lt, abs_lt, ← (hψe z).2.2.2, ← (hψe z).2.2.1, (hψm z).le_iff_le,
      (hψm z).le_iff_le, (hψm z).lt_iff_lt, (hψm z).lt_iff_lt]
    exact ⟨Iff.rfl, Iff.rfl⟩
  -- the moves on horizontal lines
  set cut : ℝ → ℝ := fun s => max (-V) (min V s) with hcutdef
  have hcut : ∀ s, |cut s| ≤ V := fun s =>
    abs_le.2 ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  have hcutid : ∀ s, |s| ≤ V → cut s = s := fun s hs => by
    rw [hcutdef]
    simp only [min_eq_right (abs_le.1 hs).2, max_eq_right (abs_le.1 hs).1]
  have hcutout : ∀ s, V ≤ |s| → cut s = V ∨ cut s = -V := fun s hs => by
    rw [hcutdef]
    rcases le_abs.1 hs with h | h
    · exact .inl (by simp only [min_eq_left h, max_eq_right (by linarith : -V ≤ V)])
    · exact .inr (by simp only [max_eq_left ((min_le_right _ _).trans (by linarith : s ≤ -V))])
  set R : ℝ → ℝ := halfChord S.r
  set P : ℝ → ℝ → ℝ := fun z s => A (c z, ψ z (cut s)) with hP
  set Q : ℝ → ℝ → ℝ := fun z s => A (c z, -ψ z (cut s)) with hQ
  set W : ℝ → ℝ → ℝ := fun z s => √(max (v (z, cut s)) 0) with hW
  set a : ℝ → ℝ → ℝ × ℝ := fun z s => (max (-R s) (-Q z s), min (R s) (P z s)) with hadef
  set b : ℝ → ℝ → ℝ × ℝ := fun z s => (max (-R s) (-W z s), min (R s) (W z s)) with hbdef
  have hPQ : ∀ z s, 0 ≤ P z s + Q z s ∧ (P z s + Q z s = 0 ↔ 0 ≤ c z ∧ |cut s| ≤ g z) ∧
      P z s ^ 2 ≤ S.u ^ 2 ∧ Q z s ^ 2 ≤ S.u ^ 2 := fun z s => by
    obtain ⟨h₁, h₂, h₃⟩ := hsum (c z) (ψ z (cut s)) (hcl z) ((hψV z _).2 (hcut s))
    obtain ⟨-, -, h₃'⟩ := hsum (c z) (-ψ z (cut s)) (hcl z)
      (by rw [abs_neg]; exact (hψV z _).2 (hcut s))
    refine ⟨h₁, h₂.trans (and_congr_right fun h0 => ?_), h₃, h₃'⟩
    rw [← (hψg z (cut s)).1, hκdef]
    simp only [max_eq_left h0]
  have hbranch : ∀ z s, |s| ≤ V → a z s = (-Q z s, P z s) ∧ b z s = (-W z s, W z s) ∧
      P z s ≤ R s ∧ Q z s ≤ R s ∧ W z s ≤ R s := fun z s hs => by
    obtain ⟨-, -, h₁, h₂⟩ := hPQ z s
    have hu' : S.u ≤ R s := le_halfChord (by nlinarith [sq_le_sq.2 (hs.trans (le_abs_self V))])
    have e₁ := abs_le.1 (abs_le_of_sq_le_sq h₁ hu.le)
    have e₂ := abs_le.1 (abs_le_of_sq_le_sq h₂ hu.le)
    have hWR : W z s ≤ R s := by
      refine Real.sqrt_le_sqrt ?_
      rw [hcutid s hs]
      refine max_le ?_ (le_max_left _ _)
      rcases hs.eq_or_lt with e | e
      · refine le_max_of_le_right ?_
        rw [show s ^ 2 = V ^ 2 by rw [← sq_abs, e]]
        rcases abs_choice s with e' | e' <;> rw [e'] at e
        · rw [e, (hend z).1]; linarith
        · rw [show s = -V by linarith, (hend z).2]; linarith
      · exact le_max_of_le_right (by linarith [hlt z s e])
    refine ⟨?_, ?_, by linarith, by linarith, hWR⟩
    · simp only [hadef, max_eq_right (show -R s ≤ -Q z s by linarith),
        min_eq_right (show P z s ≤ R s by linarith)]
    · simp only [hbdef, max_eq_right (show -R s ≤ -W z s by linarith), min_eq_right hWR]
  have hout : ∀ z s, V ≤ |s| → a z s = (-R s, R s) ∧ b z s = (-R s, R s) := fun z s hs => by
    have hR : R s ≤ S.u := S.halfChord_v ▸ Real.sqrt_le_sqrt (max_le_max le_rfl (by
      nlinarith [sq_le_sq.2 ((abs_of_pos hv0).trans_le hs)]))
    obtain ⟨e₁, e₂, e₃⟩ : P z s = S.u ∧ Q z s = S.u ∧ W z s = S.u := by
      simp only [hP, hQ, hW]
      rcases hcutout s hs with e | e <;>
        simp only [e, (hψe z).1, (hψe z).2.1, neg_neg, (hends _ (hcl z)).1, (hends _ (hcl z)).2,
          (hend z).1, (hend z).2, max_eq_left (sq_nonneg S.u), Real.sqrt_sq hu.le, and_self]
    simp only [hadef, hbdef, e₁, e₂, e₃, min_eq_left hR,
      max_eq_left (show -S.u ≤ -R s by linarith), and_self]
  have hrow : ∀ z s, CollapseTogether (R s) (a z s) (b z s) := fun z s => by
    rcases le_or_gt V |s| with hs | hs
    · obtain ⟨e₁, e₂⟩ := hout z s hs
      have := halfChord_nonneg S.r s
      constructor <;> simp [e₁, e₂] <;> linarith
    obtain ⟨e₁, e₂, hP', hQ', hW'⟩ := hbranch z s hs.le
    obtain ⟨h₁, h₂, h₃, h₄⟩ := hPQ z s
    have hW0 : 0 ≤ W z s := Real.sqrt_nonneg _
    have hu' : S.u < R s := Real.lt_sqrt_of_sq_lt (lt_max_of_lt_right (by
      nlinarith [sq_lt_sq.2 (hs.trans_le (le_abs_self V))]))
    have a₁ := abs_le.1 (abs_le_of_sq_le_sq h₃ hu.le)
    have a₂ := abs_le.1 (abs_le_of_sq_le_sq h₄ hu.le)
    have hW'' : W z s < R s := Real.sqrt_lt_sqrt (le_max_right _ _) (by
      rw [hcutid s hs.le]
      refine max_lt (lt_max_of_lt_right (by linarith [hlt z s hs])) (lt_max_of_lt_right ?_)
      nlinarith [sq_lt_sq.2 (hs.trans_le ((hvr.trans (le_abs_self S.r))))])
    rw [e₁, e₂]
    refine ⟨⟨by linarith, by linarith, hP'⟩, ⟨by linarith, by linarith, hW'⟩, ?_, ?_, ?_⟩
    · exact iff_of_false (fun e => by linarith) fun e => by linarith
    · refine (⟨fun e => by linarith, fun e => by linarith⟩ : -Q z s = P z s ↔ P z s + Q z s = 0).trans
        (h₂.trans ((hnonpos z (cut s) (hcut s)).symm.trans
          ⟨fun e => ?_, fun e => ?_⟩))
      · simp [hW, max_eq_right e]
      · have : W z s = 0 := by linarith
        simpa [hW, Real.sqrt_eq_zero (le_max_right _ _)] using this
    · exact iff_of_false (fun e => by linarith) fun e => by linarith
  let row : ℝ → (ℝ × ℝ) ≃ₜ (ℝ × ℝ) := fun z =>
    rowMove R (a z) (b z) (continuous_halfChord _) (by fun_prop) (by fun_prop) (hrow z)
  obtain ⟨tilt, htilt⟩ := S.exists_tilt
  refine ⟨fun z => ((tilt.toFun 1).trans (col z)).trans (row z), ?_, fun z p hp => ?_,
    fun z p => ?_⟩
  · show Continuous fun p : ℝ × (ℝ × ℝ) => row p.1 (col p.1 (tilt.toFun 1 p.2))
    have hc' : Continuous fun p : ℝ × (ℝ × ℝ) => col p.1 p.2 := by
      show Continuous fun p : ℝ × (ℝ × ℝ) => (p.2.1, lineMove (V * lam p.2.1)
        (-(κ p.1 * lam p.2.1), κ p.1 * lam p.2.1) (-(g p.1 * lam p.2.1), g p.1 * lam p.2.1) p.2.2)
      refine continuous_snd.fst.prodMk (continuous_lineMove ?_ ?_ ?_ continuous_snd.snd
        fun p => hcol p.1 p.2.1) <;> fun_prop
    have hr' : Continuous fun p : ℝ × (ℝ × ℝ) => row p.1 p.2 := by
      refine (continuous_lineMove ?_ ?_ ?_ continuous_snd.fst
        fun p => hrow p.1 p.2.2).prodMk continuous_snd.snd
      · exact (continuous_halfChord _).comp continuous_snd.snd
      all_goals fun_prop
    exact hr'.comp (continuous_fst.prodMk
      (hc'.comp (continuous_fst.prodMk ((tilt.toFun 1).continuous.comp continuous_snd))))
  · show row z (col z (tilt.toFun 1 p)) = p
    rw [htilt, show S.tiltHeight p = p.2 by simp [tiltHeight, S.bend_eq_zero hp]]
    have e : col z p = p := by
      refine Prod.ext rfl ?_
      rcases le_abs.1 (halfChord_le_abs hp) with h | h
      · exact lineMove_of_le (hcol z p.1) ((hlamR _).trans h)
      · exact lineMove_of_le_neg (hcol z p.1) (show p.2 ≤ -(V * lam p.1) by
          linarith [show V * lam p.1 ≤ halfChord S.r p.1 from hlamR p.1])
    rw [show ((p.1, p.2) : ℝ × ℝ) = p from rfl, e]
    refine Prod.ext ?_ rfl
    rcases le_abs.1 (halfChord_le_abs (x := p.2) (y := p.1) (r := S.r) (by linarith)) with h | h
    · exact lineMove_of_le (hrow z p.2) h
    · exact lineMove_of_le_neg (hrow z p.2) (show p.1 ≤ -halfChord S.r p.2 by linarith)
  show _ ↔ |(row z (col z (tilt.toFun 1 p))).2| ≤ V ∧
    (row z (col z (tilt.toFun 1 p))).1 ^ 2 = v (z, (row z (col z (tilt.toFun 1 p))).2)
  rw [hlevel _ p (hcl z), htilt]
  set x := p.1
  set s := S.tiltHeight p
  set s' := lineMove (V * lam x) (-(κ z * lam x), κ z * lam x) (-(g z * lam x), g z * lam x) s
  set x' := lineMove (R s') (a z s') (b z s') x with hx'
  show _ ↔ |s'| ≤ V ∧ x' ^ 2 = v (z, s')
  have hnear : x ^ 2 ≤ S.u ^ 2 → ψ z s' = s := fun hx => by
    simp only [hψdef, s', hlam1 x hx, mul_one]
    exact lineMove_lineMove (hmid z) s
  have hWv : |s'| ≤ V → ¬|s'| < g z → W z s' ^ 2 = v (z, s') := fun h₁ h₂ => by
    have := mt (hneg z s' h₁).1 h₂
    rw [hW]
    simp only [hcutid s' h₁, max_eq_left (not_lt.1 this), Real.sq_sqrt (not_lt.1 this)]
  have hgap : ∀ t, |t| < c z * (15 / 16) ↔ |t| < κ z := fun t => by
    refine ⟨fun h => h.trans_le (mul_le_mul_of_nonneg_right (le_max_left _ _) (by norm_num)),
      fun h => ?_⟩
    rcases le_total (c z) 0 with e | e
    · simp only [hκdef, max_eq_right e, zero_mul] at h
      exact absurd h (abs_nonneg t).not_gt
    · simpa only [hκdef, max_eq_left e] using h
  constructor
  · rintro ⟨hs, hx, hng⟩
    have hxu : x ^ 2 ≤ S.u ^ 2 := by
      rcases hx with e | e <;> rw [e]
      · exact (hsum _ s (hcl z) hs).2.2
      · rw [neg_sq]
        exact (hsum _ (-s) (hcl z) (by rwa [abs_neg])).2.2
    have hψs := hnear hxu
    have hs' : |s'| ≤ V := (hψV z s').1 (by rwa [hψs])
    have hng' : ¬|s'| < g z := fun h => hng ((hgap s).2 (by
      rw [← hψs]
      exact (hψg z s').2.2 h))
    obtain ⟨e₁, e₂, -⟩ := hbranch z s' hs'
    refine ⟨hs', ?_⟩
    have ea : x = (a z s').1 ∨ x = (a z s').2 := by
      rw [e₁]
      simp only [hP, hQ, hcutid s' hs', hψs]
      exact hx.symm
    rcases ea with e | e
    · rw [hx', e, lineMove_fst (hrow z s'), e₂, neg_sq, hWv hs' hng']
    · rw [hx', e, lineMove_snd (hrow z s'), e₂, hWv hs' hng']
  · rintro ⟨hs', hsq⟩
    have hng' : ¬|s'| < g z := fun h => by linarith [(hneg z s' hs').2 h, sq_nonneg x']
    obtain ⟨e₁, e₂, -⟩ := hbranch z s' hs'
    obtain ⟨-, -, h₃, h₄⟩ := hPQ z s'
    have ea : x = -Q z s' ∨ x = P z s' := by
      have eW := hWv hs' hng'
      rw [← hsq, sq_eq_sq_iff_eq_or_eq_neg] at eW
      have hinj := (strictMono_lineMove (hrow z s')).injective
      rcases eW with e | e
      · refine .inr (hinj ?_)
        rw [← hx', ← e, ← show (a z s').2 = P z s' by rw [e₁], lineMove_snd (hrow z s'), e₂]
      · refine .inl (hinj ?_)
        rw [← hx', ← show (a z s').1 = -Q z s' by rw [e₁], lineMove_fst (hrow z s'), e₂]
        linarith
    have hxu : x ^ 2 ≤ S.u ^ 2 := by
      rcases ea with e | e <;> rw [e]
      · rwa [neg_sq]
      · exact h₃
    have hψs := hnear hxu
    refine ⟨hψs ▸ (hψV z s').2 hs', ?_, fun h => hng' ((hψg z s').2.1 (hψs ▸ (hgap s).1 h))⟩
    simp only [hP, hQ, hcutid s' hs', hψs] at ea
    exact ea.symm

end SquareInDisc

end FloerLinks.MorseFlat

end
