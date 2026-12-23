/-
The discs of a cobordism that changes the data little.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Isotopy.ChordPairs
import Canon.Lemmas.FurtherProofs.KnotContact.Isotopy.LeadingDiscs
import Canon.Lemmas.FurtherProofs.KnotContact.Linear.IndependentSymmetries

/-!
# The discs of small steps

A disc of a cobordism with negative finite punctures is known, with its letters, from the map on the
open half plane: only at these punctures the covectors tend to zero, and the directions from which a
puncture is approached give the points of its chord.  So among the discs of a small step that are
counted there is exactly one strip at each chord that has a name on both sides.

## Main results

* `KnotContact.Cobordism.Disc.exists_chord_eq`: discs that agree up to a symmetry of the half plane
  have common letters.
* `KnotContact.Cobordism.IsSmallStep.hasLeadingDisc`, `KnotContact.Cobordism.IsSmallStep.rank_lt`:
  the letters of the discs of a small step.
-/

open Set Filter Topology UpperHalfPlane
open scoped MatrixGroups

noncomputable section

namespace KnotContact

section Ray

variable (g : SL(2, ℝ)) {x θ : ℝ} (hθ : θ ∈ Ioo 0 Real.pi) {z : ℝ → ℍ}
  (hz : ∀ s, (z s : ℂ) = x + Complex.exp (-s + θ * Complex.I))

include hθ hz

/-- Symmetries carry the rays to one boundary point to infinity. -/
private theorem tendsto_norm_smul (h : g 1 0 * x + g 1 1 = 0) :
    Tendsto (fun s => ‖((g • z s : ℍ) : ℂ)‖) atTop atTop := by
  have h0 : (g 1 0 : ℂ) * x + g 1 1 = 0 := by exact_mod_cast h
  have h1 : g 1 0 ≠ 0 := fun h1 => by
    have h2 := g.2
    rw [Matrix.det_fin_two, h1] at h2
    simp_all
  have hs := Real.sin_pos_of_mem_Ioo hθ
  refine tendsto_atTop_mono (fun s => (le_abs_self _).trans (Complex.abs_im_le_norm _))
    ((Real.tendsto_exp_atTop.const_mul_atTop (by positivity :
      0 < Real.sin θ / g 1 0 ^ 2)).congr fun s => ?_)
  have h2 : denom g (z s) = g 1 0 * Complex.exp (-s + θ * Complex.I) := by
    change (g 1 0 : ℂ) * z s + g 1 1 = _
    rw [hz]
    linear_combination h0
  have h3 : (z s).im = Real.exp (-s) * Real.sin θ := by
    rw [← coe_im, hz]
    simp [Complex.exp_im]
  have h4 : Complex.normSq (denom g (z s)) = g 1 0 ^ 2 * Real.exp (-s) ^ 2 := by
    rw [h2, Complex.normSq_eq_norm_sq, norm_mul, Complex.norm_exp, mul_pow]
    simp
  have h5 : (g • z s).im = (z s).im / Complex.normSq (denom g (z s)) := by
    change ((g : GL (Fin 2) ℝ) • z s).im = _
    simpa using im_smul_eq_div_normSq g (z s)
  rw [coe_im, h5, h3, h4, Real.exp_neg]
  field_simp

/-- They carry the rays to any other one to curves with the same directions at a boundary point. -/
private theorem tendsto_arg_smul (h : g 1 0 * x + g 1 1 ≠ 0) {y : ℝ}
    (hy : y = (g 0 0 * x + g 0 1) / (g 1 0 * x + g 1 1)) :
    Tendsto (fun s => ((g • z s : ℍ) : ℂ)) atTop (𝓝 y) ∧
      Tendsto (fun s => (((g • z s : ℍ) : ℂ) - y).arg) atTop (𝓝 θ) := by
  have h0 : Tendsto (fun s : ℝ => Complex.exp (-s + θ * Complex.I)) atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.2 ?_
    simpa [Complex.norm_exp] using Real.tendsto_exp_neg_atTop_nhds_zero
  have hx : (g 1 0 : ℂ) * x + g 1 1 ≠ 0 := by exact_mod_cast h
  let k (s : ℝ) : ℂ := ((g 1 0 * (z s : ℂ) + g 1 1) * (g 1 0 * x + g 1 1))⁻¹
  have h1 (s) : ((g • z s : ℍ) : ℂ) = y + Complex.exp (-s + θ * Complex.I) * k s := by
    have h2 : (z s : ℂ) * g 1 0 + g 1 1 ≠ 0 := by
      simpa [denom, mul_comm] using denom_ne_zero g (z s)
    have h3 : (g 0 0 : ℂ) * g 1 1 - g 0 1 * g 1 0 = 1 := by
      have := g.2
      rw [Matrix.det_fin_two] at this
      exact_mod_cast this
    rw [coe_specialLinearGroup_apply, hy, ← sub_eq_iff_eq_add'.2 (hz s)]
    simp only [Algebra.algebraMap_self, RingHom.id_apply, k]
    push_cast
    field_simp
    linear_combination (z s - x : ℂ) * h3
  have h2 : Tendsto k atTop (𝓝 (((g 1 0 * x + g 1 1) ^ 2)⁻¹ : ℝ)) := by
    have h3 := ((h0.const_add (x : ℂ)).const_mul (g 1 0 : ℂ)).add_const (g 1 1 : ℂ)
    simp only [← hz, add_zero] at h3
    convert (h3.mul_const ((g 1 0 : ℂ) * x + g 1 1)).inv₀ (mul_ne_zero hx hx) using 2
    push_cast
    rw [sq]
  constructor
  · have h3 := (h0.mul h2).const_add (y : ℂ)
    rw [zero_mul, add_zero] at h3
    exact h3.congr fun s => (h1 s).symm
  · have h3 : (0 : ℝ) < ((g 1 0 * x + g 1 1) ^ 2)⁻¹ := by positivity
    have h4 : (Complex.exp (θ * Complex.I) * (((g 1 0 * x + g 1 1) ^ 2)⁻¹ : ℝ)).arg = θ := by
      rw [Complex.arg_mul_real h3, Complex.exp_mul_I,
        Complex.arg_cos_add_sin_mul_I ⟨by linarith [hθ.1, Real.pi_pos], hθ.2.le⟩]
    have h5 := (Complex.continuousAt_arg (Complex.mem_slitPlane_iff_arg.2 ⟨h4.trans_ne hθ.2.ne,
      mul_ne_zero (Complex.exp_ne_zero _) (Complex.ofReal_ne_zero.2 h3.ne')⟩)).tendsto.comp
        (h2.const_mul _)
    rw [h4] at h5
    refine h5.congr fun s => ?_
    rw [h1, add_sub_cancel_left, Function.comp_apply, Complex.exp_add, mul_assoc,
      ← Complex.ofReal_neg, ← Complex.ofReal_exp, Complex.arg_real_mul _ (Real.exp_pos _)]

end Ray

namespace Cobordism

variable {K₀ K₁ : SpaceKnot} {p₀ p₁ : Space} {J₀ J₁ : Phase → Phase →L[ℝ] Phase}
  {C : Cobordism K₀ p₀ J₀ K₁ p₁ J₁}

/-- Points of the half plane that tend to infinity do not have small covectors. -/
private theorem Disc.false_of_tendsto (E : C.Disc) {z : ℝ → ℍ}
    (hz : Tendsto (fun s => ‖(z s : ℂ)‖) atTop atTop)
    (h : ∀ᶠ s in atTop, ‖(E.toFun (z s)).2‖ < 1) : False := by
  obtain ⟨R, hR⟩ := E.exists_lt_norm (b := false) rfl E.isDisc.asymptotic_top C.ratio
  obtain ⟨s, hs, hs'⟩ := ((hz.eventually_ge_atTop (Real.exp R)).and h).exists
  have h1 := hR (Complex.log (z s)) ⟨by
    rw [Complex.log_im, Complex.arg_nonneg_iff]
    exact (z s).im_pos.le, Complex.log_im_le_pi _⟩ (by
      rw [cond_false, one_mul, Complex.log_re,
        Real.le_log_iff_exp_le (norm_pos_iff.2 (z s).ne_zero)]
      exact hs)
  rw [Complex.exp_log (z s).ne_zero, Complex.ofReal_zero, zero_add] at h1
  exact (C.lift_lt _ hs'.le).not_gt h1

/-- **Discs that agree up to a symmetry of the half plane have common letters.** -/
theorem Disc.exists_chord_eq {D E : C.Disc}
    (h : HalfMap.IsMoved ⊥ E.isDisc.halfMap D.isDisc.halfMap) (hE : ∀ j, (E.chord j).isLeft)
    {i : Fin D.arity} {b : LinkChord K₀ p₀} (hb : D.chord i = .inl b) :
    ∃ j, E.chord j = .inl b := by
  obtain ⟨g, c, hc, hg⟩ := h
  obtain rfl := Subgroup.mem_bot.1 hc
  have hD : IsAsymptoticToCylinder D.toFun (D.puncture i) (-1) (b.cylinder false) := by
    have h1 := D.isDisc.asymptotic i
    rwa [hb] at h1
  set x := D.puncture i
  -- the rays to the puncture
  have hpos (θ : Ioo 0 Real.pi) (s : ℝ) : 0 < (x + Complex.exp (-s + θ * Complex.I)).im := by
    simpa [Complex.exp_im] using
      mul_pos (Real.exp_pos _) (Real.sin_pos_of_pos_of_lt_pi θ.2.1 θ.2.2)
  let z (θ : Ioo 0 Real.pi) (s : ℝ) : ℍ := ⟨x + Complex.exp (-s + θ * Complex.I), hpos θ s⟩
  have hz (θ) (s) : D.toFun (z θ s) = E.toFun ↑(g • z θ s) := by
    refine (DFunLike.congr_fun hg (z θ s)).symm.trans ?_
    simp [HalfMap.move, IsDisc.halfMap]
  have hstrip (θ : Ioo 0 Real.pi) (s : ℝ) : (-s + θ * Complex.I : ℂ) ∈ endStrip := by
    simpa [endStrip] using ⟨θ.2.1.le, θ.2.2.le⟩
  let θ₀ : Ioo 0 Real.pi := ⟨Real.pi / 2, by positivity, half_lt_self Real.pi_pos⟩
  have hsmall {ε : ℝ} (hε : 0 < ε) : ∀ᶠ s in atTop, ‖(E.toFun ↑(g • z θ₀ s)).2‖ < ε := by
    obtain ⟨R, hR⟩ := hD.exists_norm_lt hε
    filter_upwards [eventually_ge_atTop R] with s hs
    rw [← hz]
    exact hR _ (hstrip θ₀ s) (by simpa using hs)
  -- they are carried to rays to one puncture of the other disc
  have h0 : g 1 0 * x + g 1 1 ≠ 0 := fun h0 => E.false_of_tendsto
    (tendsto_norm_smul g θ₀.2 (z := z θ₀) (fun _ => rfl) h0) (hsmall one_pos)
  set y : ℝ := (g 0 0 * x + g 0 1) / (g 1 0 * x + g 1 1) with hy
  have hray (θ : Ioo 0 Real.pi) := tendsto_arg_smul g θ.2 (z := z θ) (fun _ => rfl) h0 hy
  obtain ⟨j, hj⟩ : ∃ j, y = E.puncture j := by
    by_contra! hp
    have hm : (y : ℂ) ∈ puncturedHalf E.puncture :=
      ⟨by simp, fun j hj => hp j (Complex.ofReal_injective hj)⟩
    have h1 := (E.isDisc.contDiffOn.continuousOn _ hm).tendsto.comp (tendsto_nhdsWithin_iff.2
      ⟨(hray θ₀).1, .of_forall fun s => ⟨(g • z θ₀ s).im_pos.le, fun j hj =>
        (g • z θ₀ s).im_pos.ne' (by rw [← coe_im, hj, Complex.ofReal_im])⟩⟩)
    have h2 := norm_pos_iff.2 (E.isDisc.fibre_ne_zero _ hm)
    linarith [le_of_tendsto h1.snd_nhds.norm ((hsmall (half_pos h2)).mono fun s hs => hs.le)]
  obtain ⟨b', hb'⟩ := Sum.isLeft_iff.1 (hE j)
  have hE' : IsAsymptoticToCylinder E.toFun y (-1) (b'.cylinder false) := by
    have h1 := E.isDisc.asymptotic j
    rwa [hb', ← hj] at h1
  obtain ⟨R, -, hR⟩ := E.isDisc.exists_contDiffOn_exp y (σ := -1) (by simp)
  obtain ⟨R', -, hR'⟩ := D.isDisc.exists_contDiffOn_exp x (σ := -1) (by simp)
  refine ⟨j, hb'.trans (congrArg _ (LinkChord.eq_of_unitCovector_cylinder_eq (b := false)
    fun θ hθ => ?_).1)⟩
  have hne (s) : ((g • z ⟨θ, hθ⟩ s : ℍ) : ℂ) - y ≠ 0 := fun h =>
    (g • z ⟨θ, hθ⟩ s).im_pos.ne' (by rw [← coe_im, sub_eq_zero.1 h, Complex.ofReal_im])
  have h1 := hE'.tendsto_unitCovector (b'.isCylinderMap _) (.inr rfl) hR (l := atTop)
    (w := fun s => Complex.log (((g • z ⟨θ, hθ⟩ s : ℍ) : ℂ) - y)) (θ := θ)
    (.of_forall fun s => ⟨by
      rw [Complex.log_im, Complex.arg_nonneg_iff]
      simpa using (g • z ⟨θ, hθ⟩ s).im_pos.le, Complex.log_im_le_pi _⟩) (by
      have h2 := ((hray ⟨θ, hθ⟩).1.sub_const (y : ℂ)).norm
      rw [sub_self, norm_zero] at h2
      simpa [Complex.log_re, Function.comp_def] using Real.tendsto_log_nhdsGT_zero.comp
        (tendsto_nhdsWithin_iff.2 ⟨h2, .of_forall fun s => norm_pos_iff.2 (hne s)⟩)) (by
      simpa only [Complex.log_im] using (hray ⟨θ, hθ⟩).2)
  have h2 := hD.tendsto_unitCovector (b.isCylinderMap _) (.inr rfl) hR' (l := atTop)
    (w := fun s : ℝ => -s + θ * Complex.I) (θ := θ) (.of_forall (hstrip ⟨θ, hθ⟩))
    (tendsto_id.congr fun s => by simp) (by simp)
  refine tendsto_nhds_unique h1 (h2.congr fun s => ?_)
  rw [Complex.exp_log (hne s), add_sub_cancel, ← hz]

variable {X Y : Type} {W : C.ArcRule} {upper : X → LinkChord K₁ p₁} {lower : Y → LinkChord K₀ p₀}
  {cap₁ : X → EndOperator} {cap₀ : Y → EndOperator} {I Q₀ Q₁ : Type*}
  {e₀ : I ⊕ (Q₀ ⊕ Q₀) ≃ LinkChord K₀ p₀} {e₁ : I ⊕ (Q₁ ⊕ Q₁) ≃ LinkChord K₁ p₁}
  {w₀ : I ⊕ Q₀ → ℕ} {w₁ : I ⊕ Q₁ → ℕ} {a : X} {b : Y}

/-- The letters of a disc that is counted have smaller ranks than the chord at infinity, or it is
the strip at a chord. -/
private theorem IsSmallStep.lt_or_isStrip (h : C.IsSmallStep e₀ e₁ w₀ w₁)
    (F : (C.kind W upper lower cap₁ cap₀).Count) (k : F.index a) :
    (∀ j, w₀ (pairName e₀ (lower ((C.kind W upper lower cap₁ cap₀).chord (F.disc k) j))) <
      w₁ (pairName e₁ (upper a))) ∨
        ∃ i, upper a = e₁ (.inl i) ∧ (F.disc k).1.IsStrip (e₁ (.inl i)) (e₀ (.inl i)) := by
  have h1 : (F.disc k).1.top = upper a := (F.disc k).2.2.1.trans (congrArg _ (F.top_eq k))
  rw [← h1]
  exact (h.short _ _ (F.disc k).2.2.2).imp_right fun ⟨i, hi⟩ => ⟨i, hi.1, hi⟩

/-- **The strip at a chord is counted once**, and all other discs have letters of smaller rank. -/
theorem IsSmallStep.hasLeadingDisc (h : C.IsSmallStep e₀ e₁ w₀ w₁) (hl : Function.Injective lower)
    (F : (C.kind W upper lower cap₁ cap₀).Count) {i : I} (ha : upper a = e₁ (.inl i))
    (hb : lower b = e₀ (.inl i)) :
    F.HasLeadingDisc (fun c => w₀ (pairName e₀ (lower c))) a b := by
  have hw : w₁ (pairName e₁ (upper a)) = w₀ (pairName e₀ (lower b)) := by
    simp [ha, hb, pairName, h.rank_eq]
  have key {k : F.index a} (hk : ∃ j, w₁ (pairName e₁ (upper a)) ≤
      w₀ (pairName e₀ (lower ((C.kind W upper lower cap₁ cap₀).chord (F.disc k) j)))) :
      (F.disc k).1.IsStrip (e₁ (.inl i)) (e₀ (.inl i)) := by
    obtain ⟨i', h1, h2⟩ := (h.lt_or_isStrip F k).resolve_left fun h1 => by
      obtain ⟨j, hj⟩ := hk
      exact hj.not_gt (h1 j)
    obtain rfl : i' = i := by simpa using h1.symm.trans ha
    exact h2
  obtain ⟨D, hD⟩ := h.exists_isStrip i
  let t : (C.kind W upper lower cap₁ cap₀).Disc := ⟨D, (a, fun _ => b), hD.1.trans ha.symm,
    fun j => (hD.2.2 j).trans (congrArg _ hb.symm)⟩
  obtain ⟨k, hk⟩ := F.exists_isSame t (by
    change (upper a).degree = ∑ _ : Fin D.arity, (lower b).degree
    simp [ha, hb, hD.2.1, h.degree_eq])
  obtain ⟨j, hj⟩ := Disc.exists_chord_eq hk (fun j => by rw [(F.disc k).2.2.2 j]; rfl)
    (hD.2.2 (Fin.cast hD.2.1.symm 0))
  have h1 := key ⟨j, hw.trans_le (congrArg (fun c => w₀ (pairName e₀ c))
    (hb.trans (Sum.inl.inj (((F.disc k).2.2.2 j).symm.trans hj)).symm)).le⟩
  refine ⟨k, ⟨h1.2.1, fun j => hl (Sum.inl.inj (((F.disc k).2.2.2 j).symm.trans
    ((h1.2.2 j).trans (congrArg _ hb.symm))))⟩, fun k' hk' j => lt_of_not_ge fun h2 => hk' ?_⟩
  exact F.injective k' k ((HalfMap.isMoved_equivalence _).trans
    (h.isMoved i _ _ (key ⟨j, hw.trans_le h2⟩) hD) ((HalfMap.isMoved_equivalence _).symm hk))

/-- The letters of the discs at the chords of a pair have smaller rank. -/
theorem IsSmallStep.rank_lt (h : C.IsSmallStep e₀ e₁ w₀ w₁)
    (F : (C.kind W upper lower cap₁ cap₀).Count) {q : Q₁ ⊕ Q₁} (ha : upper a = e₁ (.inr q))
    (k : F.index a) (j) :
    w₀ (pairName e₀ (lower ((C.kind W upper lower cap₁ cap₀).chord (F.disc k) j))) <
      w₁ (pairName e₁ (upper a)) :=
  (h.lt_or_isStrip F k).resolve_right (fun ⟨i, hi, _⟩ => by simpa using ha.symm.trans hi) j

end Cobordism

end KnotContact

end
