/-
From the hierarchical closure of a string picture to the closure behind it.
-/
import Canon.Lemmas.Kontsevich.Closing.Behind
import Canon.Lemmas.Kontsevich.Closing.HierStrands
import Canon.Lemmas.Kontsevich.Plat.RealizeLink

/-!
# The hierarchical closure is the closure behind

At a small scale the link of a string picture in the hierarchical data is isotopic to the link of
the string picture closed straight behind: the descending strands are first shifted behind and
held at their top places, and then everything is straightened by a convex move.

* `Kontsevich.Closing.retractFamily`, `Kontsevich.Closing.straightenFamily`: the two moves.
* `Kontsevich.Closing.insertFamily_pic_congr`: data with the same places give the same picture.
* `Kontsevich.Closing.isotopicB_hierClosing`: the isotopy.
-/

open Set

open scoped ContDiff

noncomputable section

namespace Kontsevich

namespace Closing

open LinkInvariance Milnor Plat StrandChord.Plat StrandChord.ClosedPlat

variable {m : ℕ}

/-- The shift of the descending places behind. -/
def behindShift (c : ℝ) (j : Fin (2 * m)) : ℂ :=
  if isUp j then 0 else (c : ℂ) * Complex.I

/-- The shift does not change real parts. -/
theorem behindShift_re (c : ℝ) (j : Fin (2 * m)) : (behindShift c j).re = 0 := by
  unfold behindShift
  split_ifs <;> simp

/-- The shift behind is smooth in the distance. -/
theorem contDiff_behindShift {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {c : E → ℝ}
    (hc : ContDiff ℝ ∞ c) (j : Fin (2 * m)) : ContDiff ℝ ∞ fun e => behindShift (c e) j := by
  unfold behindShift
  split_ifs
  · exact contDiff_const
  · exact (Complex.ofRealCLM.contDiff.comp hc).mul contDiff_const

/-- The height at which a descending strand is read: the height itself for `κ = 0`, the top for
`κ = 1`. -/
def retractHeight (κ s : ℝ) : ℝ :=
  (1 - κ) * (s * Real.smoothTransition (16 * s - 1)) + κ

/-- Near the middle the height is constant. -/
theorem retractHeight_of_le (κ : ℝ) {s : ℝ} (hs : s ≤ 1 / 16) : retractHeight κ s = κ := by
  rw [retractHeight, Real.smoothTransition.zero_of_nonpos (by linarith)]
  ring

/-- Above the top the height stays above the top. -/
theorem one_le_retractHeight {κ s : ℝ} (hκ : κ ≤ 1) (hs : 1 ≤ s) : 1 ≤ retractHeight κ s := by
  rw [retractHeight, Real.smoothTransition.one_of_one_le (by linarith)]
  nlinarith

/-- **The retraction.** The descending strands are shifted behind up to the distance `R` and then
held at their top places. -/
def retractFamily (r : Fin m → ℝ) (π : Equiv.Perm (Fin m)) (u R : ℝ) : DatumFamily m where
  x := fun j σ =>
    (hierBase (2 * m) u j : ℂ) + behindShift (R * Real.smoothTransition (2 * σ)) j
  H := fun s _ => 2 + (s : ℕ)
  Z := fun j σ t => upperStrand r π u j
      (if isUp j then |t| else retractHeight (Real.smoothTransition (2 * σ - 1)) |t|) +
    behindShift (R * Real.smoothTransition (2 * σ)) j
  τ := 1

/-- The place of a string behind it, after the move by `a`. -/
def straightPlace (r : Fin m → ℝ) (π : Equiv.Perm (Fin m)) (u R S a : ℝ) (j : Fin (2 * m)) : ℂ :=
  (((1 - a) * hierBase (2 * m) u j + a * r (π.symm (slot j)) : ℝ) : ℂ) +
    behindShift ((1 - a) * R + a * S) j

/-- **The straightening.** The convex move to the data behind. -/
def straightenFamily (r : Fin m → ℝ) (π : Equiv.Perm (Fin m)) (u R S : ℝ) : DatumFamily m where
  x := fun j σ => straightPlace r π u R S (Real.smoothTransition σ) j
  H := fun s σ => (1 - Real.smoothTransition σ) * (2 + (s : ℕ)) +
    Real.smoothTransition σ * (2 + (π.symm s : ℕ))
  Z := fun j σ t =>
    if isUp j then (1 - Real.smoothTransition σ) • upperStrand r π u j |t| +
      Real.smoothTransition σ • ((r (π.symm (slot j)) : ℝ) : ℂ)
    else straightPlace r π u R S (Real.smoothTransition σ) j
  τ := 1

/-- Data with the same places and heights carry a string picture to the same link picture. -/
theorem insertFamily_pic_congr (M : StringPicture m) (h : ℝ) {π π' : Equiv.Perm (Fin m)}
    {F F' : DatumFamily m} {δ δ' : ℝ → ℝ} {a b : ℝ}
    (hH : ∀ i, F.H (π i) a = F'.H (π' i) b)
    (he : ∀ i t, (F.datum a).pos (even (π i)) t = (F'.datum b).pos (even (π' i)) t)
    (ho : ∀ i t, (F.datum a).pos (odd (π i)) t = (F'.datum b).pos (odd (π' i)) t)
    (hδ : δ a = δ' b) :
    (insertFamily M h π F δ).pic a = (insertFamily M h π' F' δ').pic b := by
  simp only [LinkPictureFamily.pic, Invariance.PictureFamily.pic, insertFamily,
    LinkPicture.mk.injEq, Invariance.Picture.mk.injEq, heq_eq_eq, and_true, true_and]
  refine ⟨?_, ?_, ?_⟩ <;> funext e <;> induction e using Fin.addCases with
  | left x => simp [hH, he, hδ]
  | right i => simp [hH, funext (ho i)]

variable {r : Fin m → ℝ} {π : Equiv.Perm (Fin m)} {u B R S : ℝ}

/-- The base points of the pairs are in order. -/
theorem hierBase_lt_of_slot_lt (hu : 0 < u) (hu2 : u < 1 / 2) {p q : Fin (2 * m)}
    (h : slot p < slot q) : hierBase (2 * m) u p < hierBase (2 * m) u q :=
  strictMono_hierBase hu (by linarith) (Fin.lt_def.2 (by
    have := Fin.lt_def.1 h
    simp only [StrandChord.Plat.val_slot] at this
    omega))

/-- A convex combination of two strict inequalities. -/
theorem combination_lt {a x x' y y' : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1) (hx : x < x') (hy : y < y') :
    (1 - a) * x + a * y < (1 - a) * x' + a * y' := by
  rcases ha.eq_or_lt with h | h
  · rw [← h]
    linarith
  · nlinarith

/-- An odd or an even place. -/
theorem eq_even_or_odd (j : Fin (2 * m)) : (∃ k, j = even k) ∨ ∃ k, j = odd k := by
  rcases Nat.mod_two_eq_zero_or_one j.val with h | h
  · exact Or.inl ⟨slot j, (even_slot h).symm⟩
  · exact Or.inr ⟨slot j, (odd_slot h).symm⟩

/-- With `κ = 0` a descending strand is read at its height. -/
theorem upperStrand_retract_zero {u : ℝ} {j : Fin (2 * m)} {t : ℝ} :
    upperStrand r π u j (retractHeight 0 t) = upperStrand r π u j t := by
  rw [retractHeight, sub_zero, one_mul, add_zero]
  rcases le_or_gt (1 / 8 : ℝ) t with h | h
  · rw [Real.smoothTransition.one_of_one_le (by linarith), mul_one]
  · rw [upperStrand_of_le_quarter u j (t := t) (by linarith), upperStrand_of_le_quarter u j]
    rcases le_or_gt 0 t with h0 | h0
    · nlinarith [Real.smoothTransition.le_one (16 * t - 1)]
    · nlinarith [Real.smoothTransition.nonneg (16 * t - 1)]

/-- A smooth strand is smooth at each value of the parameter. -/
theorem contDiff_Z_apply {F : ℝ → ℝ → ℂ} (hF : ContDiff ℝ ∞ fun q : ℝ × ℝ => F q.1 q.2) (σ : ℝ) :
    ContDiff ℝ ∞ (F σ) :=
  hF.comp (contDiff_const.prodMk contDiff_id)

/-- From the height `1` on the retracted strands stand at their places. -/
theorem retractFamily_Z_top (σ : ℝ) (j : Fin (2 * m)) {t : ℝ} (ht : 1 ≤ |t|) :
    (retractFamily r π u R).Z j σ t = (retractFamily r π u R).x j σ := by
  simp only [retractFamily]
  rw [upperStrand_of_one_le]
  split_ifs
  · exact ht
  · exact one_le_retractHeight (Real.smoothTransition.le_one _) ht

/-- The retracted strands are smooth. -/
theorem contDiff_retractFamily_Z (j : Fin (2 * m)) :
    ContDiff ℝ ∞ fun q : ℝ × ℝ => (retractFamily r π u R).Z j q.1 q.2 := by
  have hshift : ContDiff ℝ ∞ fun q : ℝ × ℝ =>
      behindShift (R * Real.smoothTransition (2 * q.1)) j :=
    contDiff_behindShift (contDiff_const.mul (Real.smoothTransition.contDiff.comp
      (contDiff_const.mul contDiff_fst))) j
  have hstrand : ∀ f : ℝ × ℝ → ℝ, ContDiff ℝ ∞ f →
      ContDiff ℝ ∞ fun q => upperStrand r π u j (f q) := fun f hf =>
    (contDiff_upperStrand (r := r) (π := π) j).comp (contDiff_const.prodMk hf)
  simp only [retractFamily]
  cases hj : isUp j
  · simp only [Bool.false_eq_true, if_false]
    refine ((contDiff_comp_abs (hstrand
      (fun q : ℝ × ℝ => retractHeight (Real.smoothTransition (2 * q.1 - 1)) q.2) ?_)
      (show (0 : ℝ) < 1 / 16 by norm_num) fun σ t ht => ?_).add hshift)
    · exact ((contDiff_const.sub (Real.smoothTransition.contDiff.comp
        ((contDiff_const.mul contDiff_fst).sub contDiff_const))).mul (contDiff_snd.mul
          (Real.smoothTransition.contDiff.comp
            ((contDiff_const.mul contDiff_snd).sub contDiff_const)))).add
        (Real.smoothTransition.contDiff.comp
          ((contDiff_const.mul contDiff_fst).sub contDiff_const))
    · simp only [retractHeight_of_le _ ht, retractHeight_of_le _ (by norm_num : (0 : ℝ) ≤ 1 / 16)]
  · simp only [if_true]
    exact ((contDiff_comp_abs (hstrand (fun q : ℝ × ℝ => q.2) contDiff_snd)
      (show (0 : ℝ) < 1 / 4 by norm_num) fun σ t ht => by
        simp only [upperStrand_of_le_quarter u j ht,
          upperStrand_of_le_quarter u j (by norm_num : (0 : ℝ) ≤ 1 / 4)]).add hshift)

/-- From the height `1` on the straightened strands stand at their places. -/
theorem straightenFamily_Z_top (σ : ℝ) (j : Fin (2 * m)) {t : ℝ} (ht : 1 ≤ |t|) :
    (straightenFamily r π u R S).Z j σ t = (straightenFamily r π u R S).x j σ := by
  simp only [straightenFamily]
  split_ifs with hj
  · rw [upperStrand_of_one_le u j ht, straightPlace, behindShift, if_pos hj]
    simp [Complex.real_smul]
  · rfl

/-- The straightened places are smooth. -/
theorem contDiff_straightPlace (j : Fin (2 * m)) :
    ContDiff ℝ ∞ fun a => straightPlace r π u R S a j :=
  (Complex.ofRealCLM.contDiff.comp (((contDiff_const.sub contDiff_id).mul contDiff_const).add
    (contDiff_id.mul contDiff_const))).add (contDiff_behindShift
      (((contDiff_const.sub contDiff_id).mul contDiff_const).add
        (contDiff_id.mul contDiff_const)) j)

/-- The straightened strands are smooth. -/
theorem contDiff_straightenFamily_Z (j : Fin (2 * m)) :
    ContDiff ℝ ∞ fun q : ℝ × ℝ => (straightenFamily r π u R S).Z j q.1 q.2 := by
  simp only [straightenFamily]
  have ha : ContDiff ℝ ∞ fun q : ℝ × ℝ => Real.smoothTransition q.1 :=
    Real.smoothTransition.contDiff.comp contDiff_fst
  cases isUp j
  · simp only [Bool.false_eq_true, if_false]
    exact (contDiff_straightPlace j).comp ha
  · simp only [if_true]
    refine ((contDiff_const.sub ha).smul (contDiff_comp_abs ((contDiff_upperStrand (r := r)
      (π := π) j).comp ((contDiff_const (c := u)).prodMk contDiff_snd))
      (show (0 : ℝ) < 1 / 4 by norm_num) fun σ t ht => ?_)).add (ha.smul contDiff_const)
    simp only [Function.comp_apply, upperStrand_of_le_quarter u j ht,
      upperStrand_of_le_quarter u j (by norm_num : (0 : ℝ) ≤ 1 / 4)]

variable (hπ : StrictMono fun k => r (π.symm k)) (hu : 0 < u) (hu2 : u < 1 / 2)
  (hr : ∀ i, |r i| ≤ B) (hB : 0 ≤ B) (huB : u * B < 1)

include hπ hu hu2 hr hB huB in
/-- The retracted strands of one height are apart. -/
theorem retractFamily_Z_injective (hR : B + 1 < R) (σ t : ℝ) :
    Function.Injective fun j => (retractFamily r π u R).Z j σ t := by
  intro a b hab
  simp only [retractFamily] at hab
  set κ := Real.smoothTransition (2 * σ - 1) with hκ
  set c := R * Real.smoothTransition (2 * σ) with hc
  have hc0 : 0 ≤ c := mul_nonneg (by linarith) (Real.smoothTransition.nonneg _)
  have mixed : ∀ k l, upperStrand r π u (even k) |t| =
      upperStrand r π u (odd l) (retractHeight κ |t|) + (c : ℂ) * Complex.I → False := by
    intro k l he
    rcases le_or_gt (2 * σ) 1 with hσ | hσ
    · have hκ0 : κ = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
      rw [hκ0, upperStrand_retract_zero] at he
      have hre := congrArg Complex.re he
      have him := congrArg Complex.im he
      simp at hre him
      have h1 := im_upperStrand_le hu hu2 k l _ hre
      have hc' : c = 0 := by linarith
      rw [hc', Complex.ofReal_zero, zero_mul, add_zero] at he
      exact StrandChord.Plat.even_ne_odd k l
        (upperStrand_injective hπ hu hu2 hr huB _ he)
    · have hc' : c = R := by
        rw [hc, Real.smoothTransition.one_of_one_le hσ.le, mul_one]
      have him := congrArg Complex.im he
      simp at him
      have h1 := im_upperStrand_nonpos (r := r) (π := π) hu hu2 k |t|
      have h2 := (abs_le.1 (abs_im_upperStrand_le (r := r) (π := π) hu hu2 (odd l)
        (retractHeight κ |t|))).1
      linarith
  rcases eq_even_or_odd a with ⟨k, rfl⟩ | ⟨k, rfl⟩ <;>
    rcases eq_even_or_odd b with ⟨l, rfl⟩ | ⟨l, rfl⟩ <;>
    simp only [behindShift, isUp_even, isUp_odd, if_true, Bool.false_eq_true, if_false,
      add_zero, add_left_inj] at hab
  · exact upperStrand_injective hπ hu hu2 hr huB _ hab
  · exact (mixed k l hab).elim
  · exact (mixed l k hab.symm).elim
  · exact upperStrand_injective hπ hu hu2 hr huB _ hab

include hu hu2 hB huB in
/-- The descending strands stay outside the string picture. -/
theorem retractFamily_Z_outer (hR : B + 1 < R) (σ : ℝ) (k : Fin m) {t : ℝ}
    (ht : t ∈ Icc (-(1 / 4)) (1 / 4)) : u ^ m * B < ‖(retractFamily r π u R).Z (odd k) σ t‖ := by
  simp only [retractFamily, isUp_odd, Bool.false_eq_true, if_false, behindShift]
  set κ := Real.smoothTransition (2 * σ - 1) with hκ
  rcases le_or_gt (2 * σ) 1 with hσ | hσ
  · rw [show κ = 0 from Real.smoothTransition.zero_of_nonpos (by linarith),
      upperStrand_retract_zero,
      upperStrand_of_le_quarter u _ (abs_le.2 ⟨by linarith [ht.1], ht.2⟩)]
    simp only [isUp_odd, Bool.false_eq_true, if_false]
    refine lt_of_lt_of_le ?_ (Complex.re_le_norm _)
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im, zero_mul,
      Complex.I_re, mul_zero, sub_self, add_zero]
    have hlt := ((nestTop m).symm (odd (k))).isLt
    have h := le_nestTop_symm_odd (k)
    refine lt_of_lt_of_le ?_ (pow_le_pow_of_le_one hu.le (by linarith)
      (show 2 * m - 1 - ((nestTop m).symm (odd (k))).val ≤ m - 1 by omega))
    have hm : m - 1 + 1 = m := by omega
    calc u ^ m * B = u ^ (m - 1) * (u * B) := by rw [← mul_assoc, ← pow_succ, hm]
      _ < u ^ (m - 1) * 1 := mul_lt_mul_of_pos_left huB (pow_pos hu _)
      _ = u ^ (m - 1) := mul_one _
  · rw [Real.smoothTransition.one_of_one_le hσ.le, mul_one]
    refine lt_of_lt_of_le ?_ (Complex.im_le_norm _)
    have h2 := (abs_le.1 (abs_im_upperStrand_le (r := r) (π := π) hu hu2 (odd (k))
      (retractHeight κ |t|))).1
    have h3 : u ^ m * B ≤ 1 * B :=
      mul_le_mul_of_nonneg_right (pow_le_one₀ hu.le (by linarith)) hB
    simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one,
      Complex.ofReal_im, Complex.I_re, zero_mul, add_zero]
    linarith

include hπ hu hu2 hr hB huB in
/-- **The retraction carries the string picture.** -/
theorem isCarrier_retractFamily (hR : B + 1 < R) :
    IsCarrier (retractFamily r π u R) π (fun i => (r i : ℂ)) B (fun _ => u ^ m) univ where
  plat σ _ :=
    { two_le_H := fun s => le_add_of_nonneg_right (Nat.cast_nonneg _)
      smooth := fun j => contDiff_Z_apply (contDiff_retractFamily_Z j) σ
      bot := fun j t ht => retractFamily_Z_top σ j (by rw [abs_of_neg (by linarith)]; linarith)
      top := fun j t ht => retractFamily_Z_top σ j (ht.trans (le_abs_self t))
      injective := fun t =>
        retractFamily_Z_injective hπ hu hu2 hr hB huB hR σ t
      parity := fun j => rfl
      cap_ne := fun a b hab t _ _ _ => legPos_ne_of_lt Complex.reLm (fun c d hcd => by
        simp only [DatumFamily.datum, retractFamily, Complex.reLm_coe, Complex.add_re,
          Complex.ofReal_re, behindShift_re, add_zero]
        exact hierBase_lt_of_slot_lt hu hu2 hcd) hab _ _ }
  perm := rfl
  smooth_x j := (contDiff_const.add (contDiff_behindShift
    (contDiff_const.mul (Real.smoothTransition.contDiff.comp (contDiff_const.mul contDiff_id)))
    j)).contDiffOn
  smooth_H _ := contDiffOn_const
  smooth_Z j := (contDiff_retractFamily_Z j).contDiffOn
  smooth_δ := contDiffOn_const
  δ_pos _ _ := pow_pos hu m
  inner σ _ i t ht := by
    simp only [retractFamily, isUp_even, if_true, behindShift, add_zero]
    rw [upperStrand_of_le_quarter u _ (abs_le.2 ⟨by linarith [ht.1], ht.2⟩)]
    simp
  outer σ _ i t ht := retractFamily_Z_outer hu hu2 hB huB hR σ (π i) ht

include hπ hu hu2 hB in
/-- **The straightening carries the string picture.** -/
theorem isCarrier_straightenFamily (hR : B < R) (hS : B < S) :
    IsCarrier (straightenFamily r π u R S) π (fun i => (r i : ℂ)) B
      (fun σ => (1 - Real.smoothTransition σ) * u ^ m + Real.smoothTransition σ) univ where
  plat σ _ :=
    { two_le_H := fun s => by
        simp only [DatumFamily.datum, straightenFamily]
        nlinarith [Real.smoothTransition.nonneg σ, Real.smoothTransition.le_one σ,
          Nat.cast_nonneg (α := ℝ) (s : ℕ), Nat.cast_nonneg (α := ℝ) (π.symm s : ℕ)]
      smooth := fun j => contDiff_Z_apply (contDiff_straightenFamily_Z j) σ
      bot := fun j t ht => straightenFamily_Z_top σ j (by rw [abs_of_neg (by linarith)]; linarith)
      top := fun j t ht => straightenFamily_Z_top σ j (ht.trans (le_abs_self t))
      injective := fun t => by
        intro p q hpq
        simp only [DatumFamily.datum, straightenFamily] at hpq
        set a := Real.smoothTransition σ
        have ha := Real.smoothTransition.nonneg σ
        have ha' := Real.smoothTransition.le_one σ
        have hsep : ∀ k, 0 < (1 - a) * R + a * S ∧
            ((1 - a) • upperStrand r π u (even k) |t| +
              a • ((r (π.symm k) : ℝ) : ℂ)).im ≤ 0 := fun k => by
          refine ⟨by
            have := combination_lt ha ha' hR hS
            linarith, ?_⟩
          simp only [Complex.add_im, Complex.smul_im, Complex.ofReal_im,
            smul_eq_mul]
          simpa using mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 ha')
            (im_upperStrand_nonpos (r := r) (π := π) hu hu2 k |t|)
        rcases eq_even_or_odd p with ⟨k, rfl⟩ | ⟨k, rfl⟩ <;>
          rcases eq_even_or_odd q with ⟨l, rfl⟩ | ⟨l, rfl⟩ <;>
          simp only [straightPlace, behindShift, isUp_even, isUp_odd, if_true, Bool.false_eq_true,
            if_false, slot_even, slot_odd, add_left_inj, Complex.ofReal_inj] at hpq
        · refine congrArg even (StrictMono.injective (f := fun k : Fin m =>
            ((1 - a) • upperStrand r π u (even k) |t| + a • ((r (π.symm k) : ℝ) : ℂ)).re)
            (fun k l hkl => ?_) (congrArg Complex.re hpq))
          simpa using combination_lt ha ha' (strictMono_re_upperStrand hu hu2 hπ |t| hkl) (hπ hkl)
        · have := congrArg Complex.im hpq
          simp at this
          linarith [(hsep k).1, mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 ha')
            (im_upperStrand_nonpos (r := r) (π := π) hu hu2 k |t|), this]
        · have := congrArg Complex.im hpq
          simp at this
          linarith [(hsep l).1, mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 ha')
            (im_upperStrand_nonpos (r := r) (π := π) hu hu2 l |t|), this]
        · refine congrArg odd (StrictMono.injective (f := fun k : Fin m =>
            (1 - a) * hierBase (2 * m) u (odd k) + a * r (π.symm k)) (fun k l hkl => ?_) hpq)
          exact combination_lt ha ha'
            (hierBase_lt_of_slot_lt hu hu2 (by simpa using hkl)) (hπ hkl)
      parity := fun j => rfl
      cap_ne := fun p q hpq t _ _ _ => legPos_ne_of_lt Complex.reLm (fun c d hcd => by
        simp only [DatumFamily.datum, straightenFamily, straightPlace, Complex.reLm_coe,
          Complex.add_re, Complex.ofReal_re, behindShift_re, add_zero]
        exact combination_lt (Real.smoothTransition.nonneg σ) (Real.smoothTransition.le_one σ)
          (hierBase_lt_of_slot_lt hu hu2 hcd) (hπ hcd)) hpq _ _ }
  perm := rfl
  smooth_x j := ((contDiff_straightPlace j).comp Real.smoothTransition.contDiff).contDiffOn
  smooth_H _ := (((contDiff_const.sub Real.smoothTransition.contDiff).mul contDiff_const).add
    (Real.smoothTransition.contDiff.mul contDiff_const)).contDiffOn
  smooth_Z j := (contDiff_straightenFamily_Z j).contDiffOn
  smooth_δ := (((contDiff_const.sub Real.smoothTransition.contDiff).mul contDiff_const).add
    Real.smoothTransition.contDiff).contDiffOn
  δ_pos σ _ := by
    rcases (Real.smoothTransition.nonneg σ).eq_or_lt with h | h
    · rw [← h]
      simpa using pow_pos hu m
    · nlinarith [Real.smoothTransition.le_one σ, pow_pos hu m]
  inner σ _ i t ht := by
    simp only [straightenFamily, isUp_even, if_true, slot_even, Equiv.symm_apply_apply]
    rw [upperStrand_of_le_quarter u _ (abs_le.2 ⟨by linarith [ht.1], ht.2⟩)]
    simp [Complex.real_smul]
    ring
  outer σ _ i t ht := by
    simp only [straightenFamily, isUp_odd, Bool.false_eq_true, if_false, straightPlace,
      behindShift]
    refine lt_of_lt_of_le ?_ (Complex.im_le_norm _)
    simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one,
      Complex.ofReal_im, Complex.I_re, zero_mul, add_zero, zero_add]
    have ha := Real.smoothTransition.nonneg σ
    have ha' := Real.smoothTransition.le_one σ
    have h1 : u ^ m ≤ 1 := pow_le_one₀ hu.le (by linarith)
    have h2 := combination_lt ha ha' hR hS
    have h3 : ((1 - Real.smoothTransition σ) * u ^ m + Real.smoothTransition σ) * B ≤ 1 * B :=
      mul_le_mul_of_nonneg_right (by nlinarith) hB
    linarith

variable {M : StringPicture m} {h : ℝ}

include hπ hu hu2 hr hB huB in
/-- **The hierarchical closure of a string picture is isotopic to the closure behind it.** -/
theorem isotopicB_hierClosing (hM : M.IsMorseLike h fun i => (r i : ℂ)) (hh : 0 < h)
    (hpos : ∀ e t, M.Alive e t → ‖M.pos e t‖ ≤ B) (hS : B < S) {L L' : Link3 m}
    (hL : ((insertFamily M h π (hierClosing r π) fun u => u ^ m).pic u).Presents L)
    (hLM : L.IsMorse)
    (hL' :
      ((insertFamily M h 1 (behindFamily (fun i => (r i : ℂ)) S) fun _ => 1).pic 0).Presents L')
    (hLM' : L'.IsMorse) : L.IsotopicB L' := by
  have hR : B + 1 < B + 2 := by linarith
  have h1 := isMorseLikeOn_insertFamily hM hh
    (isCarrier_retractFamily hπ hu hu2 hr hB huB hR) hpos
  have h2 := isMorseLikeOn_insertFamily hM hh
    (isCarrier_straightenFamily hπ hu hu2 hB (show B < B + 2 by linarith) hS) hpos
  have hne : ∀ i, insertOrder M.strand i ≠ [] := fun i =>
    List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)
  have e0 : (insertFamily M h π (retractFamily r π u (B + 2)) fun _ => u ^ m).pic 0 =
      (insertFamily M h π (hierClosing r π) fun u => u ^ m).pic u := by
    refine insertFamily_pic_congr M h (fun i => rfl) (fun i t => ?_) (fun i t => ?_) rfl <;>
      simp [DatumFamily.datum, Plat.Datum.pos, retractFamily, hierClosing, behindShift,
        Real.smoothTransition.zero, upperStrand_retract_zero,
        Real.smoothTransition.zero_of_nonpos (show (-1 : ℝ) ≤ 0 by norm_num)]
  have e1 : (insertFamily M h π (retractFamily r π u (B + 2)) fun _ => u ^ m).pic 1 =
      (insertFamily M h π (straightenFamily r π u (B + 2) S)
        fun σ => (1 - Real.smoothTransition σ) * u ^ m + Real.smoothTransition σ).pic 0 := by
    have h21 : Real.smoothTransition (2 - 1) = 1 :=
      Real.smoothTransition.one_of_one_le (by norm_num)
    have h20 : Real.smoothTransition 2 = 1 :=
      Real.smoothTransition.one_of_one_le (by norm_num)
    have htop : ∀ j t, upperStrand r π u j (retractHeight 1 t) =
        (hierBase (2 * m) u j : ℂ) := fun j t =>
      upperStrand_of_one_le u j (by simp [retractHeight])
    refine insertFamily_pic_congr M h (fun i => ?_) (fun i t => ?_) (fun i t => ?_) ?_
    · simp [retractFamily, straightenFamily]
    all_goals simp [DatumFamily.datum, Plat.Datum.pos, retractFamily, straightenFamily,
      straightPlace, behindShift, Real.smoothTransition.zero, h21, h20, htop, partner_even,
      partner_odd]
  have e2 : (insertFamily M h π (straightenFamily r π u (B + 2) S)
        fun σ => (1 - Real.smoothTransition σ) * u ^ m + Real.smoothTransition σ).pic 1 =
      (insertFamily M h 1 (behindFamily (fun i => (r i : ℂ)) S) fun _ => 1).pic 0 := by
    refine insertFamily_pic_congr M h (fun i => ?_) (fun i t => ?_) (fun i t => ?_) ?_
    · simp [straightenFamily, behindFamily, Real.smoothTransition.one]
    all_goals simp [DatumFamily.datum, Plat.Datum.pos, straightenFamily, straightPlace,
      behindFamily, behindPlace, behindShift, Real.smoothTransition.one, partner_even, partner_odd]
  obtain ⟨G, -, hG⟩ := h1.exists_linkFamily isOpen_univ hne
  obtain ⟨hG1, hG1M⟩ := hG 1 (mem_univ 1)
  refine (h1.isotopicB isOpen_univ (subset_univ _) hne (e0 ▸ hL) hG1 hLM hG1M).trans
    (h2.isotopicB isOpen_univ (subset_univ _) hne (e1 ▸ hG1) (e2 ▸ hL') hG1M hLM')

end Closing

end Kontsevich

end
