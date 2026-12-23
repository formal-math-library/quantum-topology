/-
Discs with the same ends that are near each other have the same sign.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.AllPoints
import Canon.Lemmas.FurtherProofs.KnotContact.Counts.VelocitySigns
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.BoundedDiscs
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.NeckLimits
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.Regular
import Canon.Lemmas.FurtherProofs.KnotContact.Linear.EndSpeeds
import Canon.Lemmas.FurtherProofs.KnotContact.Linear.PositiveFraming
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.Elimination
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.NearMotions
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.NearSign
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.TargetSigns

/-!
# The signs of near discs

Regular discs with given ends have signs when they are oriented by solutions of their linearised
equations.  When discs and solutions converge on the open half plane, the discs converge at all
points, so their linearised equations are near that of the limit and have the same sign.

## Main definition

* `KnotContact.FramedTarget.HasRegularDiscs`: the discs with given ends are regular discs of a
  setting of compactness.

## Main results

* `KnotContact.IsDisc.translationField_ne_zero`: discs are not constant.
* `KnotContact.FramedTarget.HasRegularDiscs.hasDiscSigns`: the discs have signs.

Role: lemma.
-/

open Set Filter Topology UpperHalfPlane
open scoped ContDiff

noncomputable section

namespace KnotContact

open Compactness Gluing

variable {F : FramedTarget} {L : Set Phase} {k n N : ℕ} {x b : Fin k → ℝ} {u C : ℂ → Phase}
  {U : Fin k → ℂ → Phase} {r : Vec} {κ : Option (Fin k) → ℝ} {ρ : ℝ} {top : EndOperator}
  {E : Fin k → EndOperator} {s : Fin k → Vec} {v : Fin n → ℂ → Vec} {σ τ : ℤˣ}

private theorem isMarkedBy_insert (P : DiscProblem) :
    P.IsMarkedBy (insert (-Complex.I) (Finset.univ.image fun i => (P.puncture i : ℂ))) := by
  refine ⟨⟨⟨_, Finset.mem_insert_self _ _⟩, fun a ha => ?_⟩, fun a => ?_⟩
  · rcases Finset.mem_insert.1 ha with rfl | ha
    · simp
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 ha
      exact (Complex.ofReal_im _).le
  · have h : (a : ℂ) ≠ -Complex.I := fun h => by simpa using congrArg Complex.im h
    simp [h, eq_comm]

/-- **Discs are not constant.** -/
theorem IsDisc.translationField_ne_zero (hu : IsDisc L F.acs x u C U) (hF : F.IsComplex)
    (hs : F.HasEndSpeeds x u r κ) (hr : r ≠ 0) : F.translationField x u ≠ 0 := by
  intro h0
  have h1 (w : ℂ) : F.scalingField x u w = 0 := by
    by_cases hw : w ∈ puncturedHalf x
    · have h2 := congrFun h0 w
      simp only [FramedTarget.translationField, FramedTarget.field, if_pos hw, Pi.zero_apply,
        eq_neg_of_add_eq_zero_left (hu.holomorphic w hw), map_neg,
        hF.inverse_acs (hu.fibre_ne_zero w hw), neg_eq_zero, smul_eq_zero, Complex.I_ne_zero,
        false_or] at h2
      have h3 : fderivWithin ℝ u upperHalf w w = w.re • fderivWithin ℝ u upperHalf w 1 +
          w.im • fderivWithin ℝ u upperHalf w Complex.I := by
        rw [← map_smul, ← map_smul, ← map_add]
        exact congrArg _ (by simp)
      rw [FramedTarget.scalingField, FramedTarget.field, if_pos hw, h3,
        eq_neg_of_add_eq_zero_left (hu.holomorphic w hw), map_add, map_smul, map_smul, map_neg,
        hF.inverse_acs (hu.fibre_ne_zero w hw), h2]
      simp
    · exact if_neg hw
  have h2 := norm_pos_iff.2 (smul_ne_zero (hs.ne_zero none) hr)
  obtain ⟨R, hR⟩ := hs.decay_top.exists_norm_lt h2
  have h3 := hR R (by simp [endStrip, Real.pi_pos.le]) (by simp)
  rw [h1, zero_sub, norm_neg] at h3
  exact h3.false

/-- **Cut motions as unknowns.**  The sign of the linearised equation of a disc for equations that
do not see the motions cut off about the points `b i`. -/
theorem FramedTarget.HasSign.hasSign_cutProblem (h : F.HasSign x u r v top E σ)
    (hu : IsDisc L F.acs x u C U) (hF : F.IsComplex) (hs : F.HasEndSpeeds x u r κ)
    (hP : (F.problem x u r).HasIndex n) (htop : top.IsCap r) (hE : ∀ i, (E i).IsCap (s i))
    (hends : (F.problem x u r).HasEnds top E) (hv : ∀ i, F.IsSolution x u r (v i)) (hρ : 0 < ρ)
    (hb : ∀ i j, i ≠ j → 4 * ρ < |b i - b j|) (hx : ∀ i, |x i - b i| < ρ)
    {Q : Fin n → (ℂ → Vec) → ℝ} (hQ0 : ∀ i j, Q i (F.cutVariation κ b ρ x u j) = 0)
    (hQ : (F.cutProblem κ b ρ x u r).IsFramedBy Q)
    (hτ : 0 < ((τ : ℤ) : ℝ) * (Matrix.of fun i j => Q i (v j)).det) :
    (F.cutProblem κ b ρ x u r).HasSign top E Q (σ * τ) := by
  have hnil {α : Type} {m : ℕ} (f : Fin m → α) (g : Fin (0 * 2) → α) : Fin.append f g = f :=
    funext (Fin.append_left f g)
  have h1 := h.addUnknowns (m := 0) (τ := τ) hP htop hE hends
    (fun j => hu.contDiffOn_endVariation hF j) hv (hs.cutVariation_sub_mem hu hF hρ hb hx)
    (η := Fin.elim0) (fun l => l.elim0) (Q := Q) hQ0
  rw [hnil, hnil] at h1
  exact h1 (FramedTarget.hasEnds_cutProblem hu hF hρ hb hx hends) hQ hτ

variable {ν : Type*} {𝒯 : Set Target} {T : Target} {R δ : ℝ} {V : Cylinders ν} {P : Phase → Phase}
  {c : ν} {e : Fin k → ν}

/-- The discs of the framed target `F` with the cylinders `C` and `U i` at their ends are the discs
of a setting of gluing.  They are regular of index `N`, and `top` and `E i` are operators of the
ends of their linearised equations. -/
structure FramedTarget.HasRegularDiscs (F : FramedTarget) (𝒯 : Set Target) (T : Target)
    (L : Set Phase) (R : ℝ) (V : Cylinders ν) (P : Phase → Phase) (δ : ℝ) (c : ν) (e : Fin k → ν)
    (C : ℂ → Phase) (U : Fin k → ℂ → Phase) (r : Vec) (top : EndOperator) (E : Fin k → EndOperator)
    (κ : Option (Fin k) → ℝ) (N : ℕ) : Prop extends IsGluingSetting 𝒯 L R V P δ where
  mem : T ∈ 𝒯
  isTame : F.IsTame L
  acs_eq : T.acs = F.acs
  ker_eq : ∀ y ∈ L, (fderiv ℝ P y).ker = (F.boundary y).range
  isCap_top : top.IsCap r
  isCap : ∀ i, ∃ s, (E i).IsCap s
  index_eq : N + ∑ i, (E i).index = k * 2 + top.index
  isDisc_iff : ∀ {x u}, StrictMono x → (IsDisc L F.acs x u C U ↔ IsEndDisc T L R V x c e u)
  hasInvariantEnds : ∀ {x u}, IsDisc L F.acs x u C U → F.HasInvariantEnds x u C U r κ
  hasIndex : ∀ {x u}, IsDisc L F.acs x u C U → (F.problem x u r).HasIndex N
  isRegular : ∀ {x u}, IsDisc L F.acs x u C U → (F.problem x u r).IsRegular
  hasEnds : ∀ {x u}, IsDisc L F.acs x u C U → (F.problem x u r).HasEnds top E

namespace FramedTarget.HasRegularDiscs

variable (h : F.HasRegularDiscs 𝒯 T L R V P δ c e C U r top E κ N)

include h

/-- The discs are discs of the setting. -/
theorem isEndDisc (hu : IsDisc L F.acs x u C U) : IsEndDisc T L R V x c e u :=
  (h.isDisc_iff hu.strictMono).1 hu

/-- No solution vanishes far above the punctures. -/
theorem eq_zero (hu : IsDisc L F.acs x u C U) {ξ : ℂ → Vec} (hξ : ξ ∈ (F.problem x u r).sections)
    {v : Fin (k * 2) → ℝ} (hv : dbarOperator x (F.potential u) ξ +
      ∑ j, v j • (F.problem x u r).image j = 0)
    (h0 : ∀ z ∈ {z : ℂ | 2 * cutoffRadius x < z.im}, ξ z = 0) : ξ = 0 ∧ v = 0 := by
  have he := h.hasInvariantEnds hu
  have hx := hu.strictMono.injective
  exact hu.eq_zero_of_eqOn_of_isInvariantFrame h.isTame.toIsComplex
    (fun i => ⟨he.ne_zero _, he.isCylinderMap i, he.exists_frame i⟩)
    (isOpen_lt continuous_const Complex.continuous_im) (nonempty_cutoffRadius_lt_im hx)
    (fun z hz => cutoffRadius_lt_norm_sub _ hz) hξ hv fun z hz => h0 z hz.1

/-- **Discs have exactly one sign**, oriented by independent solutions. -/
theorem existsUnique_hasSign (hu : IsDisc L F.acs x u C U) {v : Fin N → ℂ → Vec}
    (hv : ∀ i, F.IsSolution x u r (v i)) (hli : LinearIndependent ℝ v) :
    ∃! σ : ℤˣ, F.HasSign x u r v top E σ := by
  have hs (j) := hu.contDiffOn_endVariation h.isTame.toIsComplex j
  choose s hE using h.isCap
  exact FramedTarget.existsUnique_hasSign hs (h.hasIndex hu) h.isCap_top hE (h.hasEnds hu)
    h.index_eq hv (exists_isPositiveFraming (h.hasIndex hu) (h.isRegular hu) hs
      (setOf_cutoffRadius_lt_im hu.strictMono.injective) (fun z hz => cutoffRadius_lt_norm_sub _ hz)
        (fun ξ hξ v hv h0 => h.eq_zero hu hξ hv h0) hv hli)

/-- **The signs of near discs.**  There are finitely many points of the open half plane so that
discs have the sign of their limit if the solutions that orient them converge there. -/
theorem exists_finset (hw : IsDisc L F.acs b u C U) {W : Fin N → ℂ → Phase}
    (hW : ∀ i, F.IsSolution b u r (F.field b u (W i)))
    (hσ : F.HasSign b u r (fun i => F.field b u (W i)) top E σ) :
    ∃ Z : Finset ℂ, (∀ z ∈ Z, 0 < z.im) ∧ ∀ {a : ℕ → Fin k → ℝ} {w : ℕ → ℂ → Phase}
      {W' : ℕ → Fin N → ℂ → Phase}, (∀ n, IsDisc L F.acs (a n) (w n) C U) →
        (∀ n i, F.IsSolution (a n) (w n) r (F.field (a n) (w n) (W' n i))) →
          TendstoLocallyUniformlyOn w u atTop {z | 0 < z.im} →
            (∀ i, ∀ z ∈ Z, Tendsto (fun n => W' n i z) atTop (𝓝 (W i z))) →
              ∀ᶠ n in atTop, F.HasSign (a n) (w n) r (fun i => F.field (a n) (w n) (W' n i))
                top E σ := by
  have hF := h.isTame.toIsComplex
  have heqOn : EqOn T.acs F.acs punctured := h.acs_eq ▸ eqOn_refl _ _
  have hb := hw.strictMono.injective
  have hP := h.hasIndex hw
  have hs := hw.hasEndSpeeds hF (h.hasInvariantEnds hw)
  choose s hE using h.isCap
  -- equations far above the punctures
  obtain ⟨m, f, hf, hfr⟩ := hP.exists_isFramedBy (h.isRegular hw) (setOf_cutoffRadius_lt_im hb)
    fun ξ hξ v hv h0 => h.eq_zero hw hξ hv h0
  obtain rfl : m = N := by exact_mod_cast hP.eq_of_isFramedBy hfr
  set ρ := cutoffRadius b with hρ'
  have hρ : 0 < ρ := cutoffRadius_pos hb
  have hbρ : ∀ i j, i ≠ j → 4 * ρ < |b i - b j| := four_mul_cutoffRadius_lt hb
  have hx0 (i) : |b i - b i| < ρ := by simpa using hρ
  let Q (i : Fin m) (ξ : ℂ → Vec) : ℝ := (f i).sum fun z ℓ => ℓ (ξ z)
  have hQ {ξ : ℂ → Vec} (i) (hξ : ∀ z ∈ (f i).support, ξ z = 0) : Q i ξ = 0 :=
    Finset.sum_eq_zero fun z hz => by simp [hξ z hz]
  have hcut {x : Fin k → ℝ} {u : ℂ → Phase} (i j) :
      ∀ z ∈ (f i).support, F.cutVariation κ b ρ x u j z = 0 := fun z hz => by
    rw [cutVariation, motionField, field,
      Gluing.bump_eq_zero hρ (cutoffRadius_lt_norm_sub b (hf i z hz) j.divNat).le, zero_smul,
      map_zero, map_zero, ite_self]
  have hend (i j) : ∀ z ∈ (f i).support, F.endVariation b u j z = 0 := fun z hz =>
    endVariation_eq_zero hb (cutoffRadius_lt_norm_sub _ (hf i z hz) _).le
  have himage := image_cutProblem_mem (κ := κ) (r := r) hw hF hρ hbρ hx0
  have hends := hasEnds_cutProblem (κ := κ) hw hF hρ hbρ hx0 (h.hasEnds hw)
  have hframed : (F.cutProblem κ b ρ b u r).IsFramedBy Q := by
    refine hfr.of_image (c := 1) (fun _ => one_ne_zero) (hs.cutVariation_sub_mem hw hF hρ hbρ hx0)
      (fun i j => hQ i fun z hz => by rw [Pi.sub_apply, hcut i j z hz, hend i j z hz, sub_zero])
        (fun j => ?_) himage
    rw [Pi.one_apply, one_smul]
    exact hs.image_cutProblem hw hF hρ hbρ hx0 j
  -- their values on the solutions
  have hdet : (Matrix.of fun i j => Q i (F.field b u (W j))).det ≠ 0 := by
    obtain ⟨Q', hQ'⟩ := hσ.1
    exact isUnit_iff_ne_zero.1 ((Matrix.isUnit_iff_isUnit_det _).1
      (Matrix.mulVec_injective_iff_isUnit.1 (mulVec_injective
        (fun j => hw.contDiffOn_endVariation hF j) hfr (fun i j => hQ i (hend i j)) hW
          hQ'.linearIndependent)))
  obtain ⟨τ, hτ⟩ : ∃ τ : ℤˣ,
      0 < ((τ : ℤ) : ℝ) * (Matrix.of fun i j => Q i (F.field b u (W j))).det := by
    rcases hdet.lt_or_gt with h | h
    · exact ⟨-1, by simpa using h⟩
    · exact ⟨1, by simpa using h⟩
  have hsign := hσ.hasSign_cutProblem hw hF hs hP h.isCap_top hE (h.hasEnds hw) hW hρ hbρ hx0
    (fun i j => hQ i (hcut i j)) hframed hτ
  obtain ⟨C₀, hC₀⟩ := (h.isEndDisc hw).exists_isBoundedMap h.toIsSetting h.mem
  have hX : (F.problem b u r).IsMarkedBy
      (insert (-Complex.I) (Finset.univ.image fun i => (b i : ℂ))) := isMarkedBy_insert _
  obtain ⟨t₁, ht₁, hnear⟩ := DiscProblem.exists_hasSign_of_isNearOn (hP.of_image himage)
    h.isCap_top hE hends hframed hsign hX
  have him (i) (z) (hz : z ∈ (f i).support) : 0 < z.im := (mul_pos two_pos hρ).trans (hf i z hz)
  refine ⟨Finset.univ.biUnion fun i => (f i).support, fun z hz => ?_,
    fun {a w W'} hw' hW' hconv hval => ?_⟩
  · obtain ⟨i, -, hz⟩ := Finset.mem_biUnion.1 hz
    exact him i z hz
  -- the discs converge at all points
  have hdisc : TendstoDisc (fun n => {z | z ∈ upperHalf ∧ ∀ i, z ≠ a n i}) a w b u :=
    h.tendstoDisc (fun n => ⟨h.mem, h.isEndDisc (hw' n)⟩) ⟨h.mem, h.isEndDisc hw⟩
      (Target.tendstoTarget_of_isSame fun _ => .refl T)
        (fun n i j hij => (hw' n).strictMono (hw.strictMono.lt_iff_lt.1 hij)) hconv
  have hD : ∀ᶠ n in atTop, ∀ z ∈ univ ∩ upperHalf, ∀ t, 0 < t → t ≤ 1 + ‖z‖ →
      (∀ i, t ≤ ‖z - a n i‖) →
        Metric.ball z (1 * t) ∩ upperHalf ⊆ {z | z ∈ upperHalf ∧ ∀ i, z ≠ a n i} ∧
          IsBoundedCurve T L R upperHalf (Metric.ball z (1 * t)) (w n) :=
    .of_forall fun n z _ t _ _ hta => by
      have h1 : ∀ y ∈ Metric.ball z (1 * t), ∀ i, y ≠ a n i := fun y hy i hi => by
        rw [one_mul, hi, mem_ball_iff_norm'] at hy
        exact (hta i).not_gt hy
      exact ⟨fun y hy => ⟨hy.2, h1 y hy.1⟩,
        (h.isEndDisc (hw' n)).isBoundedCurve.mono Metric.isOpen_ball h1⟩
  obtain ⟨t₀, ht₀, hclose⟩ := hdisc.eventually_isNearOn h.isTame h.isFamily
    h.isLagrangianCone h.mem heqOn hX hb (h.isEndDisc hw).isBoundedCurve hC₀
      (O := fun _ => univ) one_pos hD
  obtain ⟨t, ht0, ht⟩ : ∃ t, t ∈ Ioo (0 : ℝ) (min t₀ t₁) := exists_between (lt_min ht₀ ht₁)
  rw [lt_min_iff] at ht
  obtain ⟨η, hη, hnear⟩ := hnear t ⟨ht0, ht.2⟩
  have hpt : ∀ᶠ n in atTop, ∀ i, |a n i - b i| < ρ := eventually_all.2 fun i =>
    Metric.tendsto_nhds.1 (hdisc.tendsto_point i) ρ hρ
  have himg (j : Fin (k * 2)) : ∀ᶠ n in atTop, IsNearImage η
      ((F.cutProblem κ b ρ b u r).image j) ((F.cutProblem κ b ρ (a n) (w n) r).image j) := by
    set i := j.divNat with hi
    have hS {y : ℝ} {i' : Fin k} (hy : |y - b i'| < ρ) :
        (y : ℂ) ∉ {z : ℂ | ρ ≤ ‖z - b i‖ ∧ ‖z - b i‖ ≤ 2 * ρ} := fun ⟨h1, h2⟩ => by
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at h1 h2
      rcases eq_or_ne i i' with hi' | hi'
      · rw [hi'] at h1
        exact h1.not_gt hy
      · have h3 := abs_sub_le (b i) y (b i')
        rw [abs_sub_comm (b i) y] at h3
        linarith [hbρ i i' hi']
    refine hdisc.eventually_isNearImage h.isTame h.isFamily h.isLagrangianCone
      h.mem heqOn hX hb (h.isEndDisc hw).isBoundedCurve hC₀ one_pos hD hw
      (hw.translationField_ne_zero hF hs hP.1.1) hw' (Gluing.contDiff_bump hρ)
      (S := {z : ℂ | ρ ≤ ‖z - b i‖ ∧ ‖z - b i‖ ≤ 2 * ρ}) ?_ (fun i' => hS (hx0 i')) ?_
      (.of_forall fun n => subset_univ _) ?_
      (c := fun z => if (j.modNat : ℕ) = 0 then (κ (some i))⁻¹ • (z - b i) else 1) ?_ ?_
      (c' := fun n z => if (j.modNat : ℕ) = 0 then (κ (some i))⁻¹ • (z - a n i) else 1) ?_ ?_ hη
    · exact (isCompact_closedBall (b i : ℂ) (2 * ρ)).of_isClosed_subset
        (isClosed_Icc.preimage (f := fun z : ℂ => ‖z - b i‖) (by fun_prop))
          fun z hz => mem_closedBall_iff_norm.2 hz.2
    · exact hpt.mono fun n hn i' => hS (hn i')
    · intro z hz
      have hn : Tendsto (fun y : ℂ => ‖y - b i‖) (𝓝 z) (𝓝 ‖z - b i‖) :=
        Continuous.tendsto (by fun_prop) _
      obtain ⟨q, hq⟩ : ∃ q : ℝ, Gluing.bump (b i) ρ =ᶠ[𝓝 z] fun _ => q := by
        rcases lt_or_ge ‖z - b i‖ ρ with h1 | h1
        · exact ⟨1, (hn.eventually_lt_const h1).mono fun y hy => Gluing.bump_eq_one hρ hy.le⟩
        · exact ⟨0, (hn.eventually_const_lt (not_le.1 fun h2 => hz ⟨h1, h2⟩)).mono
            fun y hy => Gluing.bump_eq_zero hρ hy.le⟩
      rw [hq.fderiv_eq, fderiv_const_apply]
    · split_ifs <;> fun_prop
    · intro z hz
      split_ifs
      · refine smul_ne_zero (inv_ne_zero (hs.ne_zero _)) fun h1 => hz.1.not_gt ?_
        rwa [h1, norm_zero]
      · exact one_ne_zero
    · exact fun n => by split_ifs <;> fun_prop
    · split_ifs
      · refine Metric.tendstoUniformlyOn_iff.2 fun ε hε => ?_
        have h1 := ((hdisc.tendsto_point i).sub_const (b i)).norm.const_mul |(κ (some i))⁻¹|
        rw [sub_self, norm_zero, mul_zero] at h1
        filter_upwards [h1.eventually_lt_const hε] with n hn z _
        refine lt_of_eq_of_lt ?_ hn
        rw [dist_eq_norm, ← smul_sub, sub_sub_sub_cancel_left, norm_smul, Real.norm_eq_abs,
          ← Complex.ofReal_sub, Complex.norm_real]
      · exact fun V hV => .of_forall fun _ _ _ => refl_mem_uniformity hV
  have hdet' : ∀ᶠ n in atTop, 0 < ((τ : ℤ) : ℝ) *
      (Matrix.of fun i j => Q i (F.field (a n) (w n) (W' n j))).det := by
    have h1 (z : ℂ) (hz : 0 < z.im) {x : Fin k → ℝ} : z ∈ puncturedHalf x :=
      ⟨hz.le, fun i hi => by simp [hi] at hz⟩
    have h2 : Tendsto (fun n => Matrix.of fun i j => Q i (F.field (a n) (w n) (W' n j))) atTop
        (𝓝 (Matrix.of fun i j => Q i (F.field b u (W j)))) := by
      refine tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => tendsto_finsetSum _ fun z hz =>
        ((f i z).continuous.tendsto _).comp ?_
      have h3 := him i z hz
      have h4 : ContinuousAt (fun y => (F.frame y).inverse) (u z) :=
        (hF.contDiffOn_inverse contDiffOn_id fun _ h => h).continuousOn.continuousAt
          ((isOpen_ne_fun continuous_snd continuous_const).mem_nhds (hw.fibre_ne_zero z (h1 z h3)))
      simp only [field, if_pos (h1 z h3)]
      exact (isBoundedBilinearMap_apply.continuous.tendsto _).comp
        ((h4.tendsto.comp (hconv.tendsto_at h3)).prodMk_nhds
          (hval j z (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ i, hz⟩)))
    exact (((continuous_id.matrix_det.tendsto _).comp h2).const_mul _).eventually_const_lt hτ
  filter_upwards [hclose t ⟨ht0, ht.1⟩ η hη, eventually_all.2 himg, hpt, hdet'] with n h1 h2 h3 h4
  have hn := hw' n
  have hsn := hn.hasEndSpeeds hF (h.hasInvariantEnds hn)
  have hindex := (h.hasIndex hn).of_image
    (image_cutProblem_mem (κ := κ) (r := r) hn hF hρ hbρ h3)
  have hendsn := hasEnds_cutProblem (κ := κ) hn hF hρ hbρ h3 (h.hasEnds hn)
  obtain ⟨h5, h6⟩ := hnear (a n) (F.boundaryFrame (w n)) (F.potential (w n))
    (F.cutProblem κ b ρ (a n) (w n) r).image ⟨h1.1.abs_sub_le, h1.1.away, h1.1.near⟩ h2
    ((h.isRegular hn).of_image (hsn.cutVariation_sub_mem hn hF hρ hbρ h3)
      (hsn.image_cutProblem hn hF hρ hbρ h3)) ⟨_, hindex⟩ hendsn fun i z hz =>
        ⟨(him i z hz).le, fun j hj => by
          have h5 := him i z hz
          rw [hj, Complex.ofReal_im] at h5
          exact h5.false⟩
  have hli : LinearIndependent ℝ fun i => F.field (a n) (w n) (W' n i) := by
    refine Fintype.linearIndependent_iff.2 fun g hg => ?_
    by_contra! h0
    obtain ⟨i₀, hi₀⟩ := h0
    refine (right_ne_zero_of_mul h4.ne') (Matrix.exists_mulVec_eq_zero_iff.1
      ⟨g, fun h0 => hi₀ (congrFun h0 i₀), funext fun i => ?_⟩)
    let q : (ℂ → Vec) →ₗ[ℝ] ℝ := (isLinearMap_discForm (hfr.2.1 i)).mk'
    have h5 := congrArg q hg
    rw [map_sum, map_zero] at h5
    exact (Finset.sum_congr rfl fun j _ => (mul_comm _ _).trans (map_smul q _ _).symm).trans h5
  obtain ⟨σ', hσ', -⟩ := h.existsUnique_hasSign hn (hW' n) hli
  have h7 := hσ'.hasSign_cutProblem hn hF hsn (h.hasIndex hn) h.isCap_top hE (h.hasEnds hn) (hW' n)
    hρ hbρ h3 (fun i j => hQ i (hcut i j)) h5 h4
  have h8 := (DiscProblem.existsUnique_hasSign hindex h.isCap_top hE hendsn h5 h.index_eq).unique
    h7 h6
  rwa [← mul_right_cancel h8]

/-- **The discs have signs.** -/
theorem hasDiscSigns : F.HasDiscSigns L C U r top E N where
  existsUnique hu _ hv hli := h.existsUnique_hasSign hu hv hli
  of_det hu _ hv _ _ hσ _ hA := by
    choose s hE using h.isCap
    exact hσ.of_det (fun j => hu.contDiffOn_endVariation h.isTame.toIsComplex j) (h.hasIndex hu)
      h.isCap_top hE (h.hasEnds hu) hv hA
  eventually {x u} hu {W σ} hW hσ {ι l x' u' W'} hu' hW' hlim hval := by
    obtain ⟨Z, hZ, H⟩ := h.exists_finset hu hW hσ
    by_contra h0
    let Φ (j : ι) : HalfMap × (Fin N → Z → Phase) := ((hu' j).halfMap, fun i z => W' j i z)
    have h1 : Tendsto Φ l (𝓝 (hu.halfMap, fun i z => W i z)) := hlim.prodMk_nhds
      (tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun z => hval i ⟨z, hZ z z.2⟩)
    obtain ⟨j, hj, hj'⟩ := exists_seq_forall_of_frequently
      ((not_eventually.1 h0).filter_mono h1.le_comap)
    have h2 := tendsto_comap_iff.1 hj
    have h3 (i : Fin N) (z : Z) : Continuous fun p : HalfMap × (Fin N → Z → Phase) => p.2 i z := by
      fun_prop
    obtain ⟨n, hn⟩ := (H (fun n => hu' (j n)) (fun n => hW' (j n))
      ((Gluing.tendstoLocallyUniformlyOn_iff_tendsto (fun _ _ => rfl) fun _ => rfl).2
        ((continuous_fst.tendsto _).comp h2))
          fun i z hz => ((h3 i ⟨z, hz⟩).tendsto _).comp h2).exists
    exact hj' n hn

end FramedTarget.HasRegularDiscs

end KnotContact

end
