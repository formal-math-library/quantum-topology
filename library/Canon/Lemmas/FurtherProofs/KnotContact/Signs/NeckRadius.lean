/-
The radius at which translation at the neck is cut off.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.ClosedExchange
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.ClosedPairs

/-!
# The radius at the neck

An added unknown of a framed operator can be replaced by one whose vector differs from its vector by
the image of a section, if the values of the equations on this section are added to the matrix.  So
the radius at which translation at the neck is cut off does not change the sign of the closed disc
glued from two operators.

## Main results

* `KnotContact.relSign_shear`: the relative sign of the two framings.
* `KnotContact.HasClosedSign.shear`: the sign on the closed disc.
* `KnotContact.EndOperator.IsOpposite.exists_hasClosedSign_neck`: the radius at the neck.
-/

open Filter FloerAnalysis.Orientation Set SingularInstanton Topology
open scoped ContDiff

noncomputable section

namespace KnotContact

/-- **A shear.**  Images of unknowns are added to the vectors of a framing, and the values of its
equations on them to its matrix.  It stays a framing, with the relative sign one. -/
theorem relSign_shear {U T : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup T] [Module ℝ T]
    {U0 : Submodule ℝ U} {T0 : Submodule ℝ T} {Q0 : Set (U → ℝ)} {D : U → T} {m n : ℕ}
    {ψ : Fin m → T} {Q : U → Fin n → ℝ} {M : Matrix (Fin n) (Fin m) ℝ}
    (hD : IsLinearMap ℝ fun u : U0 => D u) (hT : ∀ u ∈ U0, D u ∈ T0)
    (hg : Border.IsFraming (⟨m, n, ψ, Q, M⟩ : Border U T) D U0 T0 Q0) (h : Fin m → U0) :
    let b : Border U T := ⟨m, n, fun j => ψ j + D (h j), Q, M + .of fun i j => Q (h j) i⟩
    b.IsFraming D U0 T0 Q0 ∧ relSign D (U0 : Set U) T0 Q0 b ⟨m, n, ψ, Q, M⟩ = 1 := by
  intro b
  obtain ⟨h1, h2, h3, h4, h5⟩ := (Border.isFraming_mk_iff ψ Q M).1 hg
  let QL : U0 →ₗ[ℝ] Fin n → ℝ :=
    ⟨⟨fun u => Q u, fun u v => h3 _ u.2 _ v.2⟩, fun c u => h4 c _ u.2⟩
  have hQ (p : Fin m → ℝ) (u : U0) : Q (u + ∑ j, p j • h j : U0) =
      Q u + (Matrix.of fun i j => Q (h j) i).mulVec p := by
    refine (map_add QL _ _).trans (congrArg (Q u + ·) ?_)
    rw [map_sum]
    ext i
    simp [QL, Matrix.mulVec, dotProduct, mul_comm]
  let e : U × (Fin m → ℝ) ≃ U × (Fin m → ℝ) :=
    { toFun := fun x => (x.1 + (∑ j, x.2 j • h j : U0), x.2)
      invFun := fun x => (x.1 - (∑ j, x.2 j • h j : U0), x.2)
      left_inv := fun x => by simp
      right_inv := fun x => by simp }
  have hf : b.IsFraming D U0 T0 Q0 := by
    refine (Border.isFraming_mk_iff _ Q _).2 ⟨fun j => T0.add_mem (h1 j) (hT _ (h j).2), h2, h3, h4,
      fun f hf y => ?_⟩
    refine (e.existsUnique_congr (q := fun x => x.1 ∈ U0 ∧ Border.extend D ψ Q M x = (f, y))
      fun {x} => ?_).2 (h5 f hf y)
    rw [show (e x).1 ∈ U0 ↔ x.1 ∈ U0 from U0.add_mem_iff_left (Subtype.prop _)]
    refine and_congr_right fun hx => ?_
    rw [show Border.extend D (fun j => ψ j + D (h j)) Q (M + .of fun i j => Q (h j) i) x =
      Border.extend D ψ Q M (e x) from Prod.ext ?_ ?_]
    · have h6 := (IsLinearMap.mk' _ hD).map_add ⟨x.1, hx⟩ (∑ j, x.2 j • h j)
      simp only [map_sum, map_smul, IsLinearMap.mk'_apply] at h6
      refine Eq.trans ?_ (congrArg (· + ∑ j, x.2 j • ψ j) h6.symm)
      simp only [Border.extend, smul_add, Finset.sum_add_distrib]
      abel
    · refine Eq.trans ?_ (congrArg (· + M.mulVec x.2) (hQ x.2 ⟨x.1, hx⟩)).symm
      change Q x.1 + _ = _
      rw [Matrix.add_mulVec]
      abel
  refine ⟨hf, ?_⟩
  choose k hk using fun b : Fin n =>
    (((Border.isFraming_mk_iff _ Q _).1 hf).2.2.2.2 0 T0.zero_mem (Pi.single b 1)).exists
  have key := relSign_mul_sign_det hD hf hg (P := 1) (h := h)
    (k := fun b => ⟨_, (hk b).1⟩) (p := .of fun j b => (k b).2 j)
    (fun j => by simp [Matrix.one_apply, add_comm]) fun b => congrArg Prod.fst (hk b).2
  have h7 : (Matrix.of fun i b => Q (k b).1 i) + (M + .of fun i j => Q (h j) i) *
      (Matrix.of fun j b => (k b).2 j) = 1 := by
    ext i b
    have h8 := congrFun (congrArg Prod.snd (hk b).2) i
    refine Eq.trans ?_ (h8.trans ?_)
    · rfl
    · simp [Matrix.one_apply, Pi.single_apply]
  have h8 : (Matrix.of fun i b => Q (((⟨_, (hk b).1⟩ : U0) + ∑ j, (k b).2 j • h j : U0) : U) i) +
      M * ((1 : Matrix (Fin m) (Fin m) ℝ) * Matrix.of fun j b => (k b).2 j) = 1 := by
    rw [← h7, Matrix.one_mul, Matrix.add_mul]
    ext i b
    refine (congrArg (· + _) (congrFun (hQ (k b).2 ⟨_, (hk b).1⟩) i)).trans ?_
    exact (add_assoc (Q (k b).1 i) _ _).trans (congrArg (Q (k b).1 i + ·) (add_comm _ _))
  have h9 := key.trans (congrArg (fun N : Matrix (Fin n) (Fin n) ℝ =>
    (SignType.sign (1 : Matrix (Fin m) (Fin m) ℝ).det : ℤ) * (SignType.sign N.det : ℤ)) h7)
  have h10 := (congrArg (fun N : Matrix (Fin n) (Fin n) ℝ => relSign D (U0 : Set U) T0 Q0 b
    ⟨m, n, ψ, Q, M⟩ * (SignType.sign N.det : ℤ)) h8).symm.trans h9
  simpa using h10

/-- **A shear on the closed disc** does not change the sign. -/
theorem HasClosedSign.shear {B : ℂ → Vec →L[ℝ] Vec} (hB : B ∈ closedPotentials) {m n : ℕ}
    {ψ : Fin m → ℂ → Vec} {Q : (ℂ → Vec) → Fin n → ℝ} {M : Matrix (Fin n) (Fin m) ℝ} {σ : ℤˣ}
    (hs : HasClosedSign B ⟨m, n, ψ, Q, M⟩ σ) {h : Fin m → ℂ → Vec}
    (hh : ∀ j, h j ∈ closedSections) : HasClosedSign B
      ⟨m, n, fun j => ψ j + dbarOperator (Fin.elim0 : Fin 0 → ℝ) B (h j), Q,
        M + .of fun i j => Q (h j) i⟩ σ := by
  have hb : ClosedFrames ⟨m, n, ψ, Q, M⟩ B := by
    have := (TransportSign.isFraming hs σ.ne_zero).1
    rwa [segment_start] at this
  obtain ⟨h1, h2⟩ := relSign_shear (U0 := closedSectionSpace) (T0 := closedTargetSpace)
    (realises_closed hB).isLinearMap (fun ξ hξ => dbarOperator_mem_closedTargets hB hξ) hb
    fun j => ⟨_, hh j⟩
  exact (congrArg (· * (σ : ℤ)) h2).trans (one_mul _) ▸ hs.of_relSign hB hb h1

namespace EndProblem

variable (Z : EndProblem) (C' : EndOperator) (r : Vec) (R lam : ℝ)
  (F : ℝ → (Fin 3 → ℝ) →L[ℝ] Vec) (B : ℂ → Vec →L[ℝ] Vec)

theorem closedStar_form_castAdd (i : Fin Z.equations) (ξ : ℂ → Vec) :
    (Z.closedStar C' r R lam F B).form (Fin.castAdd C'.index i) ξ =
      Z.form i fun z => ξ (lam * z) :=
  congrFun (Fin.append_left (fun j (ξ : ℂ → Vec) => Z.form j fun z => ξ (lam * z))
    (fun j (ξ : ℂ → Vec) => C'.forms j fun z => ξ (invert z)) i) ξ

theorem closedStar_form_natAdd (i : Fin C'.index) (ξ : ℂ → Vec) :
    (Z.closedStar C' r R lam F B).form (Fin.natAdd Z.equations i) ξ =
      C'.forms i fun z => ξ (invert z) :=
  congrFun (Fin.append_right (fun j (ξ : ℂ → Vec) => Z.form j fun z => ξ (lam * z))
    (fun j (ξ : ℂ → Vec) => C'.forms j fun z => ξ (invert z)) i) ξ

theorem closedStar_image_natAdd (i : Fin 1) :
    (Z.closedStar C' r R lam F B).image (Fin.natAdd Z.unknowns i) =
      invertForm (C'.operator (neckVariation r R)) :=
  Fin.append_right (fun j z => lam⁻¹ • Z.image j (z / lam))
    (fun _ => invertForm (C'.operator (neckVariation r R))) i

end EndProblem

namespace EndOperator

variable {C C' : EndOperator} {r : Vec} {R R' ε : ℝ} {Φ : ℂ → Vec →L[ℂ] Vec}

/-- Between the cut-offs of translation at two radii. -/
theorem neckVariation_sub_eq_zero (hR : 0 < R) (hR' : 0 < R') {z : ℂ}
    (hz : ‖z‖ ≤ min R R' ∨ 2 * max R R' ≤ ‖z‖) :
    neckVariation r R' z - neckVariation r R z = 0 := by
  rcases hz with hz | hz
  · rw [neckVariation_of_le hR' (hz.trans (min_le_right _ _)),
      neckVariation_of_le hR (hz.trans (min_le_left _ _)), sub_self]
  · rw [neckVariation_of_ge hR' (by linarith [le_max_right R R']),
      neckVariation_of_ge hR (by linarith [le_max_left R R']), sub_self]

/-- The difference of the translations at the neck at two radii, as a section over the closed
disc. -/
theorem IsOpposite.neck_mem_closedSections (h : C.IsOpposite C' R) (hC' : C'.IsCap r)
    (hR' : C'.IsStatic R') (hε : 0 < ε) (hεR : 2 * √ε * R ≤ 1) (hεR' : 2 * max R R' * (ε * R) ≤ 1)
    (hΦ : IsClosedGauge C C' ε Φ) : (upperHalf.indicator fun z => (Φ z).inverse
      (neckVariation r R' (invert z) - neckVariation r R (invert z))) ∈ closedSections := by
  have h0 := h.isStatic.1
  have h0' := hR'.1
  have hm : 0 < min R R' := lt_min h0 h0'
  have hM : 0 < 2 * max R R' := by positivity
  have hu : ContDiff ℝ ∞ fun z => neckVariation r R' (invert z) - neckVariation r R (invert z) := by
    refine contDiff_iff_contDiffAt.2 fun z => ?_
    rcases eq_or_ne z 0 with rfl | hz
    · refine (contDiffAt_const (c := 0)).congr_of_eventuallyEq ?_
      filter_upwards [Metric.ball_mem_nhds (0 : ℂ) (inv_pos.2 hM)] with z hz
      rcases eq_or_ne z 0 with rfl | hz0
      · exact neckVariation_sub_eq_zero h0 h0' (.inl (by simpa [invert] using hm.le))
      · refine neckVariation_sub_eq_zero h0 h0' (.inr ?_)
        rw [norm_invert, le_inv_comm₀ hM (norm_pos_iff.2 hz0)]
        exact (mem_ball_zero_iff.1 hz).le
    · exact ((contDiff_neckVariation h0').sub (contDiff_neckVariation h0)).contDiffAt.comp z
        (contDiffAt_invert hz)
  refine mem_closedSections_of_far (R := (min R R')⁻¹) ?_ (fun z hz => indicator_of_notMem hz _)
    (fun z hz hzR => ?_) fun s i => ?_
  · exact (contDiffOn_frame_apply (contDiffOn_frame_inverse hΦ.1 hΦ.2.1) hu.contDiffOn).congr
      fun z hz => indicator_of_mem hz _
  · rw [indicator_of_mem hz, neckVariation_sub_eq_zero h0 h0' (.inl ?_), map_zero]
    rw [norm_invert, inv_le_comm₀ ((inv_pos.2 hm).trans_le hzR) hm]
    exact hzR
  · have hs : (s : ℂ) ∈ upperHalf := (Complex.ofReal_im s).ge
    rw [indicator_of_mem hs]
    by_cases h1 : ‖invert s‖ ≤ min R R' ∨ 2 * max R R' ≤ ‖invert s‖
    · rw [neckVariation_sub_eq_zero h0 h0' h1, map_zero]
      rfl
    · obtain ⟨h2, h3⟩ := not_or.1 h1
      rw [not_le, norm_invert, Complex.norm_real, Real.norm_eq_abs] at h2 h3
      have hs0 : 0 < |s| := inv_pos.1 (hm.trans h2)
      have h4 : C'.IsStatic (min R R') := by
        rcases min_choice R R' with h4 | h4 <;> rw [h4]
        exacts [h.isStatic_turned, hR']
      obtain ⟨v, hv⟩ := hC'.radial_mem_range h4 (s := -1 / s) (by
        rw [abs_div, abs_neg, abs_one, one_div]
        exact h2.le)
      have h5 : Φ s (fun i => (v i : ℂ)) = r := by
        rw [← hΦ.2.2.2, h.closedFrame_of_ge hε hεR ?_, hv]
        rw [inv_lt_iff_one_lt_mul₀ hs0] at h3
        exact le_of_mul_le_mul_left (hεR'.trans h3.le) hM
      have h6 : (Φ s).inverse r = fun i => (v i : ℂ) := by
        rw [← h5, (isInvertible_of_bijective (hΦ.2.1 s hs)).inverse_apply_self]
      rw [neckVariation, neckVariation, ← sub_smul, ← Complex.coe_smul, map_smul, h6]
      simp

/-- The image of the difference of the translations at the neck at two radii. -/
theorem IsOpposite.dbarOperator_neck (h : C.IsOpposite C' R) (hR' : C'.IsStatic R') (hε : 0 < ε)
    (hεR : 2 * √ε * R ≤ 1) (hεR' : 2 * max R R' * (ε * R) ≤ 1) {ξ : ℂ → Vec}
    (hξ : ∀ z ∈ upperHalf, ξ z = neckVariation r R' (invert z) - neckVariation r R (invert z))
    {z : ℂ} (hz : z ∈ upperHalf) :
    dbarOperator (Fin.elim0 : Fin 0 → ℝ) (closedPotential C C' ε) ξ z =
      invertForm (C'.operator (neckVariation r R')) z -
        invertForm (C'.operator (neckVariation r R)) z := by
  have h0 := h.isStatic.1
  have h0' := hR'.1
  have hM : 0 < 2 * max R R' := by positivity
  have hfar {w : ℂ} (hw : w ∈ upperHalf) (h1 : 2 * max R R' * ‖w‖ ≤ 1) : ξ w = 0 := by
    rw [hξ w hw]
    rcases eq_or_ne w 0 with rfl | hw0
    · exact neckVariation_sub_eq_zero h0 h0' (.inl (by simpa [invert] using (lt_min h0 h0').le))
    · refine neckVariation_sub_eq_zero h0 h0' (.inr ?_)
      rwa [norm_invert, le_inv_comm₀ hM (norm_pos_iff.2 hw0), ← one_div, le_div_iff₀' hM]
  rcases eq_or_ne z 0 with rfl | hz0
  · have h1 : ξ =ᶠ[𝓝[upperHalf] 0] fun _ => 0 := by
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
        (Metric.ball_mem_nhds (0 : ℂ) (inv_pos.2 hM))] with w hw hw'
      refine hfar hw ?_
      rw [← le_div_iff₀' hM, one_div]
      exact (mem_ball_zero_iff.1 hw').le
    rw [dbarOperator_apply _ _ hz, h1.fderivWithin_eq (h1.self_of_nhdsWithin hz),
      h1.self_of_nhdsWithin hz]
    simp [invertForm]
  · have hw := contDiff_neckVariation (r := r) h0
    have hw' := contDiff_neckVariation (r := r) h0'
    have h1 : closedPotential C C' ε z (ξ z) = invertForm C'.potential z (ξ z) := by
      rcases le_total (ε * R) ‖z‖ with h1 | h1
      · rw [h.closedPotential_of_ge hε hεR hz h1]
      · rw [hfar hz ((mul_le_mul_of_nonneg_left h1 hM.le).trans hεR'), map_zero, map_zero]
    have h2 : invertForm (C'.operator (neckVariation r R' - neckVariation r R)) z =
        invertForm (C'.operator (neckVariation r R')) z -
          invertForm (C'.operator (neckVariation r R)) z := by
      rw [operator, dbarOperator_sub hw'.contDiffOn hw.contDiffOn]
      exact smul_sub _ _ _
    rw [← h2, operator, invertForm_dbarOperator (ξ := neckVariation r R' - neckVariation r R) hz hz0
      ((hw'.sub hw).differentiable (by simp) _).differentiableWithinAt, dbarOperator_apply _ _ hz,
      dbarOperator_apply _ _ hz, h1, fderivWithin_congr hξ (hξ z hz), hξ z hz]
    rfl

/-- **The radius at the neck.**  The sign of the closed disc glued from two operators is the same
for each radius beyond which the second is invariant under scaling. -/
theorem IsOpposite.exists_hasClosedSign_neck (h : C.IsOpposite C' R) (hC : C.IsFramed r)
    (hC' : C'.IsCap r) (hq : ∀ j (ξ ξ' : ℂ → Vec),
      (∀ z ∈ upperHalf, ‖z‖ ≤ R → ξ z = ξ' z) → C'.forms j ξ = C'.forms j ξ')
    (hR' : C'.IsStatic R') : ∃ ε₀ > 0, ∀ ε ∈ Ioo (0 : ℝ) ε₀, ∀ κ : ℤˣ,
      (C.toProblem.closedStar C' r R ε (closedFrame C C' ε) (closedPotential C C' ε)).HasClosedSign
        κ → ∀ Φ, IsClosedGauge C C' ε Φ →
      HasClosedSign (gaugePotential Φ (closedPotential C C' ε))
        ⟨1, C.index + C'.index, fun _ z => (Φ z).inverse
            (invertForm (C'.operator (neckVariation r R')) z),
          pairForms C C' ε Φ,
          Matrix.of fun i _ => Fin.append (fun _ : Fin C.index => (0 : ℝ))
            (fun i => C'.forms i (neckVariation r R')) i⟩ κ := by
  have h0 := h.isStatic.1
  have h0' := hR'.1
  obtain ⟨A, hA, hAu, hQ⟩ := exists_finite_of_mem_discForms (Q := fun ξ i => C.forms i ξ)
    hC.2.2.2.2.1
  obtain ⟨N, hN0, hN⟩ := hA.isBounded.exists_pos_norm_le
  obtain ⟨ε₀, hε₀, hε₁⟩ : ∃ ε₀ > 0, ∀ ε ∈ Ioo (0 : ℝ) ε₀, √ε ≤ 1 ∧ 2 * √ε * R ≤ 1 ∧
      2 * max R R' * (ε * (R + N)) ≤ 1 := by
    have h1 : ∀ᶠ ε : ℝ in 𝓝 0, √ε < 1 ∧ 2 * √ε * R < 1 ∧ 2 * max R R' * (ε * (R + N)) < 1 := by
      refine .and ?_ (.and ?_ ?_) <;>
        exact (Continuous.tendsto' (by fun_prop) 0 0 (by simp)).eventually_lt_const one_pos
    obtain ⟨ε₀, hε₀, h1⟩ := Metric.eventually_nhds_iff.1 h1
    refine ⟨ε₀, hε₀, fun ε hε => ?_⟩
    obtain ⟨h2, h3, h4⟩ := h1 (by
      rw [Real.dist_0_eq_abs, abs_of_pos hε.1]
      exact hε.2)
    exact ⟨h2.le, h3.le, h4.le⟩
  refine ⟨ε₀, hε₀, fun ε hε κ hκ Φ hΦ => ?_⟩
  obtain ⟨h1, hεR, h2⟩ := hε₁ ε hε
  have hε0 : 0 < ε := hε.1
  have hM : 0 < 2 * max R R' := by positivity
  have hεR' : 2 * max R R' * (ε * R) ≤ 1 := by
    refine le_trans ?_ h2
    gcongr
    linarith
  have hB := (h.isClosedStar hC.1 hC.2.2.1 hC'.isFramed hε0 le_rfl le_rfl (by simpa using h1)
    (by simpa [mul_assoc] using hεR)).mem_closedPotentials hC'.isFramed.2.2.1
  set E := C.toProblem.closedStar C' r R ε (closedFrame C C' ε) (closedPotential C C' ε)
  set S : ℂ → Vec := upperHalf.indicator fun z => (Φ z).inverse
    (neckVariation r R' (invert z) - neckVariation r R (invert z))
  have hS : S ∈ closedSections := h.neck_mem_closedSections hC' hR' hε0 hεR hεR' hΦ
  have hΦS (z : ℂ) (hz : z ∈ upperHalf) :
      Φ z (S z) = neckVariation r R' (invert z) - neckVariation r R (invert z) := by
    rw [show S z = _ from indicator_of_mem hz _,
      (isInvertible_of_bijective (hΦ.2.1 z hz)).self_apply_inverse]
  have key := HasClosedSign.shear (EndProblem.IsClosedGauge.gaugePotential_mem (E := E) hΦ hB)
    (hκ.2 Φ hΦ) (h := fun _ => S) fun _ => hS
  have e1 : (fun (j : Fin E.unknowns) => (fun z => (Φ z).inverse (E.image j z)) +
      dbarOperator (Fin.elim0 : Fin 0 → ℝ) (gaugePotential Φ (closedPotential C C' ε)) S) =
        fun (_ : Fin 1) z => (Φ z).inverse (invertForm (C'.operator (neckVariation r R')) z) := by
    funext j z
    have hj : E.image j = invertForm (C'.operator (neckVariation r R)) := by
      change Fin (0 + 1) at j
      induction j using Fin.addCases with
      | left j => exact j.elim0
      | right j => exact C.toProblem.closedStar_image_natAdd ..
    rw [hj]
    by_cases hz : z ∈ upperHalf
    · rw [Pi.add_apply, dbarOperator_gaugePotential_apply hΦ.1 hz (hΦ.2.1 z hz)
        ((hS.2.1 z hz).differentiableWithinAt (by simp)),
        h.dbarOperator_neck hR' hε0 hεR hεR' hΦS hz, ← map_add, add_sub_cancel]
    · have h3 (w : ℂ → Vec) : invertForm (C'.operator w) z = 0 := by
        refine smul_eq_zero_of_right _ (if_neg fun h4 => hz ?_)
        rw [← invert_invert (z := z) fun h5 => hz (by simp [h5, upperHalf])]
        exact invert_mem_upperHalf h4.1
      rw [Pi.add_apply, h3, h3, map_zero, zero_add]
      exact if_neg fun h4 => hz h4.1
  have hL (i : Fin C.index) (ξ : ℂ → Vec) :
      E.form (Fin.castAdd C'.index i) ξ = C.forms i fun z => ξ (ε • z) := by
    simp only [Complex.real_smul]
    exact C.toProblem.closedStar_form_castAdd ..
  have hR (i : Fin C'.index) (ξ : ℂ → Vec) :
      E.form (Fin.natAdd C.index i) ξ = C'.forms i fun z => ξ (invert z) :=
    C.toProblem.closedStar_form_natAdd ..
  have e2 : (fun (ξ : ℂ → Vec) i => E.form i fun z => Φ z (ξ z)) = pairForms C C' ε Φ := by
    funext ξ i
    change Fin (C.index + C'.index) at i
    induction i using Fin.addCases with
    | left i =>
      refine (hL i _).trans ?_
      rw [pairForms, Fin.append_left]
    | right i =>
      refine (hR i _).trans ?_
      rw [pairForms, Fin.append_right]
  have e3 (i : Fin (C.index + C'.index)) : E.form i (fun z => Φ z (S z)) =
      Fin.append (fun _ : Fin C.index => (0 : ℝ)) (fun i => C'.forms i (neckVariation r R')) i := by
    induction i using Fin.addCases with
    | left i =>
      refine (hL i _).trans ?_
      rw [Fin.append_left]
      refine (congrFun (hQ _ 0 fun z hz => ?_) i).trans
        (isLinearMap_discForm (hC.2.2.2.2.1 i)).map_zero
      have hzu : ε • z ∈ upperHalf := by
        simpa [upperHalf] using mul_nonneg hε0.le (hAu hz).1
      refine (hΦS _ hzu).trans (neckVariation_sub_eq_zero h0 h0' ?_)
      rcases eq_or_ne z 0 with rfl | hz0
      · exact .inl (by simpa [invert] using (lt_min h0 h0').le)
      · refine .inr ?_
        rw [norm_invert, le_inv_comm₀ hM (norm_pos_iff.2 (smul_ne_zero hε0.ne' hz0)), ← one_div,
          le_div_iff₀' hM, norm_smul, Real.norm_of_nonneg hε0.le]
        refine le_trans ?_ h2
        gcongr
        linarith [hN z hz]
    | right i =>
      refine (hR i _).trans ?_
      rw [Fin.append_right]
      refine hq i _ _ fun z hz hzR => (hΦS _ (invert_mem_upperHalf hz)).trans ?_
      have h3 : invert (invert z) = z := by
        rcases eq_or_ne z 0 with rfl | hz0
        exacts [by simp [invert], invert_invert hz0]
      rw [h3, neckVariation_of_le h0 hzR, sub_zero]
  have e4 : (0 + .of fun i _ => E.form i fun z => Φ z (S z) : Matrix (Fin E.equations)
      (Fin E.unknowns) ℝ) = Matrix.of fun i (_ : Fin 1) =>
        Fin.append (fun _ : Fin C.index => (0 : ℝ)) (fun i => C'.forms i (neckVariation r R')) i :=
    (zero_add _).trans (congrArg Matrix.of (funext₂ fun i _ => e3 i))
  rw [← e1, ← e2, ← e4]
  exact key

end EndOperator

end KnotContact

end
