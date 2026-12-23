/-
Functions on the half-plane with one given pole and real periods.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Charts.HodgeDecomposition
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.Dbar.Parametrix
import Canon.Lemmas.FurtherTheory.Faithful.Ricci.Singular
import Canon.Lemmas.FurtherProofs.LaszloSection.Residue

/-!
# Functions with a given pole and real periods

Every principal part at a point of a compact surface is that of a function with values in a flat
unitary bundle, if the function may have periods.  When the bundle has a real structure the periods
can be chosen imaginary.

## Main result

* `LaszloRoute.exists_pole_of_real`
-/

noncomputable section

open Complex Filter Set Topology Metric FurtherTheory.Faithful LowDimensionalTopology.TwistedHodge
open FurtherProofs.LaszloSection
open UpperHalfPlane (upperHalfPlaneSet isOpen_upperHalfPlaneSet)
open scoped ComplexConjugate ContDiff MatrixGroups

namespace LaszloRoute

variable {Γ : Type*} [Group Γ] {ι : Γ →* SL(2, ℝ)} {V : Type} [NormedAddCommGroup V]

variable [InnerProductSpace ℂ V] [FiniteDimensional ℂ V] {R : Γ →* (V ≃ₗᵢ[ℂ] V)} {r : ℝ}

/-- The primitives of an equivariant holomorphic form have periods. -/
theorem exists_primitive {a : ℂ → V} (ha : DifferentiableOn ℂ a upperHalfPlaneSet)
    (hae : IsEquivariantForm ι R a) : ∃ (F : ℂ → V) (c : Γ → V),
      (∀ z ∈ upperHalfPlaneSet, HasDerivAt F (a z) z) ∧ IsAffineEquivariant ι R c F := by
  have hU := isOpen_upperHalfPlaneSet
  have hI : I ∈ upperHalfPlaneSet := by simp [upperHalfPlaneSet]
  obtain ⟨F, hF⟩ := (convex_halfSpace_im_gt 0).exists_forall_hasDerivWithinAt ha
  have hF' : ∀ z ∈ upperHalfPlaneSet, HasDerivAt F (a z) z := fun z hz =>
    (hF z hz).hasDerivAt (hU.mem_nhds hz)
  refine ⟨F, fun γ => F (moebius (ι γ) I) - R γ (F I), hF', fun γ z hz => ?_⟩
  have h1 : ∀ z ∈ upperHalfPlaneSet, HasDerivAt (fun z => F (moebius (ι γ) z) - R γ (F z)) 0 z :=
    fun z hz => by
      have h2 := (hF' _ (moebius_mem (ι γ) hz)).scomp z
        (differentiableAt_moebius (ι γ) hz).hasDerivAt
      have h3 := ((R γ : V →L[ℂ] V).hasFDerivAt (x := F z)).comp_hasDerivAt z (hF' z hz)
      refine (h2.sub h3).congr_deriv ?_
      rw [hae γ z hz]
      exact sub_self _
  have h2 := hU.is_const_of_deriv_eq_zero (convex_halfSpace_im_gt 0).isPreconnected
    (fun z hz => (h1 z hz).differentiableAt.differentiableWithinAt) (fun z hz => (h1 z hz).deriv)
    hz hI
  exact (sub_eq_iff_eq_add.1 h2)

/-- **Functions with a given pole and imaginary periods.** -/
theorem exists_pole_of_real [Nontrivial V] (h : IsProperCocompact ι) (hr : IsMarkedDisc ι r)
    {K : V →L[ℝ] V} (hK : ∀ (c : ℂ) v, K (c • v) = conj c • K v) (hKK : ∀ v, K (K v) = v)
    (hKR : ∀ γ v, K (R γ v) = R γ (K v)) {E : ℂ → V} (hE : DifferentiableOn ℂ E (ball 0 r \ {0})) :
    ∃ (α β : ℂ → V) (c : Γ → V), (∀ z ∈ offMarked ι, DifferentiableAt ℂ α z) ∧
      (∀ γ, ∀ z ∈ offMarked ι, α (moebius (ι γ) z) = c γ + R γ (α z)) ∧ (∀ γ, K (c γ) = -c γ) ∧
      DifferentiableOn ℂ β (ball 0 r) ∧ ∀ s ∈ ball (0 : ℂ) r, s ≠ 0 → α (I + s) = E s + β s := by
  have hI : I ∈ upperHalfPlaneSet := by simp [upperHalfPlaneSet]
  have hIr : I ∈ ball I r := mem_ball_self hr.pos
  have hrU : ball I r ⊆ upperHalfPlaneSet := ball_subset_closedBall.trans hr.subset
  obtain ⟨e, he⟩ := exists_norm_eq V zero_le_one
  let T : V →L[ℂ] V →L[ℂ] V := ContinuousLinearMap.smulRightL ℂ V V (innerSL ℂ e)
  have hT : ∀ v, T v e = v := fun v => by simp [T, he]
  obtain ⟨ψ, hψ, hψc, hψr, hψ1⟩ := exists_eventuallyEq_one (isCompact_singleton (x := I))
    isOpen_ball (singleton_subset_iff.2 hIr)
  -- the cut-off principal part and its `∂̄`
  let g : ℂ → V := fun w => ψ w • E (w - I)
  let D : ℂ → V := fun w => dzbar ψ w • E (w - I)
  have hE' : ∀ w ∈ ball I r, w ≠ I → ContDiffAt ℝ ∞ (fun w => E (w - I)) w ∧
      DifferentiableAt ℂ (fun w => E (w - I)) w := fun w hw hwI => by
    have h1 : AnalyticAt ℂ E (w - I) := hE.analyticAt
      ((isOpen_ball.sdiff isClosed_singleton).mem_nhds
        ⟨by simpa [dist_eq_norm] using hw, by simpa [sub_eq_zero] using hwI⟩)
    have h2 : AnalyticAt ℂ (fun w => E (w - I)) w :=
      AnalyticAt.comp (f := fun w => w - I) h1 (by fun_prop)
    exact ⟨h2.contDiffAt.restrict_scalars ℝ, h2.differentiableAt⟩
  have hg : ∀ w ≠ I, ContDiffAt ℝ ∞ g w ∧ dzbar g w = D w := fun w hwI => by
    by_cases hw : w ∈ ball I r
    · refine ⟨hψ.contDiffAt.smul (hE' w hw hwI).1, ?_⟩
      rw [dzbar_smul (hψ.differentiable (by simp) w) ((hE' w hw hwI).1.differentiableAt (by simp)),
        dzbar_eq_zero_of_differentiableAt (hE' w hw hwI).2, smul_zero, add_zero]
    · have h0 : ψ =ᶠ[𝓝 w] 0 := notMem_tsupport_iff_eventuallyEq.1 fun hm => hw (hψr hm)
      have h1 : g =ᶠ[𝓝 w] fun _ => 0 := h0.mono fun u hu => by
        simp only [g, hu, Pi.zero_apply, zero_smul]
      refine ⟨contDiffAt_const.congr_of_eventuallyEq h1, ?_⟩
      rw [(dz_congr h1).2]
      simp only [D, (dz_congr h0).2]
      simp [dzbar]
  have hD : ContDiff ℝ ∞ D := contDiff_iff_contDiffAt.2 fun w => by
    have h0 : dzbar ψ =ᶠ[𝓝 w] 0 → ContDiffAt ℝ ∞ D w := fun h0 =>
      (contDiffAt_const (c := (0 : V))).congr_of_eventuallyEq (h0.mono fun u hu => by
        simp only [D, hu, Pi.zero_apply, zero_smul])
    by_cases hw : w ∈ ball I r
    · rcases eq_or_ne w I with rfl | hwI
      · refine h0 ((hψ1 I rfl).eventuallyEq_nhds.mono fun u hu => ?_)
        rw [(dz_congr hu).2]
        simp [dzbar]
      · exact (contDiffAt_dz hψ.contDiffAt).2.smul (hE' w hw hwI).1
    · exact h0 ((notMem_tsupport_iff_eventuallyEq.1 fun hm => hw (hψr hm)).eventuallyEq_nhds.mono
        fun u hu => (dz_congr hu).2.trans (by simp [dzbar]))
  have hgs : tsupport (fun w => T (g w)) ⊆ tsupport ψ := closure_mono fun w hw hn => hw (by
    simp only [g, hn, zero_smul, map_zero])
  have hDs : Function.support (fun w => T (D w)) ⊆ tsupport ψ := fun w hw =>
    by_contra fun hn => hw (by simp [D, (dz_of_notMem_tsupport hn).2])
  have hLU := hψr.trans hrU
  have hRR : ∀ γ v, R γ (R γ⁻¹ v) = v := fun γ v => by
    rw [← LinearIsometryEquiv.trans_apply, ← LinearIsometryEquiv.mul_def, ← map_mul, mul_inv_cancel,
      map_one]
    rfl
  let j : Γ → ℂ → V →L[ℂ] V := fun γ _ => (R γ⁻¹ : V →L[ℂ] V)
  have hj : IsFactor ι j := ⟨fun z _ => by ext v; simp [j], fun γ δ z _ => by ext v; simp [j]⟩
  have hjd : ∀ γ, DifferentiableOn ℂ (j γ) upperHalfPlaneSet := fun γ => differentiableOn_const _
  set P : ℂ → V := fun z => average ι j (fun w => T (g w)) z e with hP
  set η : ℂ → V := fun z => average ι (barFactor ι j) (fun w => T (D w)) z e with hη
  have hTg : ∀ w ≠ I, ContDiffAt ℝ ∞ (fun w => T (g w)) w ∧ dzbar (fun w => T (g w)) w = T (D w) :=
    fun w hw => ⟨(T.restrictScalars ℝ).contDiff.contDiffAt.comp w (hg w hw).1, by
      rw [(dz_clm T ((hg w hw).1.differentiableAt (by simp))).2, (hg w hw).2]⟩
  have hPe : ∀ γ, ∀ z ∈ upperHalfPlaneSet, P (moebius (ι γ) z) = R γ (P z) := fun γ z hz => by
    have h1 := congrArg (· e) (hj.isAutomorphic_average h hψc hLU
      ((subset_tsupport _).trans hgs) γ z hz)
    have h2 : R γ⁻¹ (P (moebius (ι γ) z)) = P z := h1
    rw [← h2, hRR]
  have hPs : ∀ z ∈ offMarked ι, ContDiffAt ℝ ∞ P z ∧ dzbar P z = η z := fun z hz => by
    obtain ⟨S, hS⟩ := exists_average_eventuallyEq (A := V →L[ℂ] V) h hψc hLU hz.1
    have h1 : ContDiffAt ℝ ∞ (average ι j fun w => T (g w)) z := by
      refine ContDiffAt.congr_of_eventuallyEq (ContDiffAt.sum fun γ _ => contDiffAt_const.mul ?_)
        (hS j _ ((subset_tsupport _).trans hgs))
      exact (hTg _ (hz.2 γ)).1.comp z ((contDiffOn_moebius (ι γ)).contDiffAt
        (isOpen_upperHalfPlaneSet.mem_nhds hz.1))
    let L : (V →L[ℂ] V) →L[ℂ] V := ContinuousLinearMap.apply ℂ V e
    refine ⟨(L.restrictScalars ℝ).contDiff.contDiffAt.comp z h1, ?_⟩
    refine (dz_clm L (h1.differentiableAt (by simp))).2.trans (congrArg L ?_)
    rw [dzbar_average h hψc hLU hgs hjd hz.1 fun γ => (hTg _ (hz.2 γ)).1.differentiableAt (by simp)]
    exact finsum_congr fun γ => by rw [(hTg _ (hz.2 γ)).2]
  have hηs : ContDiffOn ℝ ∞ η upperHalfPlaneSet :=
    ((ContinuousLinearMap.apply ℂ V e).restrictScalars ℝ).contDiff.comp_contDiffOn
      (contDiffOn_average h hψc hLU hDs (fun γ => (contDiffOn_barFactor (hjd γ)).2)
        ((T.restrictScalars ℝ).contDiff.comp hD))
  have hb : IsEquivariantForm ι R fun z => K (η z) := fun γ z hz => by
    have h1 := congrArg (· e) (hj.barFactor.isAutomorphic_average h hψc hLU hDs γ z hz)
    have h2 : conj (deriv (moebius (ι γ)) z) • R γ⁻¹ (η (moebius (ι γ) z)) = η z := h1
    beta_reduce
    rw [← h2, hK, hKR, conj_conj, map_smul, hRR]
  obtain ⟨x, a, hx, ha, hxa⟩ := exists_eq_dz_add h (K.contDiff.comp_contDiffOn hηs) hb
  have hae : IsEquivariantForm ι R a := fun γ z hz => by
    have h1 : _ • (K ∘ η) _ = R γ ((K ∘ η) z) := hb γ z hz
    rw [hxa z hz, hxa _ (moebius_mem _ hz), smul_add, map_add,
      (hx.1.dz_moebius (hx.2.of_le (by norm_num)) γ hz).1] at h1
    exact add_left_cancel h1
  obtain ⟨F, f, hF, hFe⟩ := exists_primitive ha hae
  have hU := isOpen_upperHalfPlaneSet
  have hxd : ∀ z ∈ upperHalfPlaneSet, DifferentiableAt ℝ x z := fun z hz =>
    (hx.2.contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp)
  have hFd : ∀ z ∈ upperHalfPlaneSet, DifferentiableAt ℝ F z := fun z hz =>
    (hF z hz).differentiableAt.restrictScalars ℝ
  -- the smooth part
  let S : ℂ → V := fun z => F z - K (F z) - K (x z)
  have hSd : ∀ z ∈ upperHalfPlaneSet, DifferentiableAt ℝ S z ∧ dzbar S z = -η z := fun z hz => by
    have h1 := (hF z hz).hasFDerivAt.restrictScalars ℝ
    have h2 := (h1.sub (K.hasFDerivAt.comp z h1)).sub (K.hasFDerivAt.comp z (hxd z hz).hasFDerivAt)
    refine ⟨h2.differentiableAt, (dz_eq_of_hasFDerivAt h2 (a := a z - K (dzbar x z)) fun v => ?_).2⟩
    have h3 : K (K (η z)) = K (dz x z + a z) := congrArg K (hxa z hz)
    rw [← hKK (η z), h3]
    simp [fderiv_apply_eq_dz, hK, smul_sub]
    abel
  have hPg : ∀ w ∈ ball I r, P w = g w := fun w hw => by
    have h1 : ∀ γ, moebius (ι γ) w ∈ tsupport ψ → γ ∈ ({1} : Finset Γ) := fun γ hγ =>
      Finset.mem_singleton.2 (hr.eq_one γ w (ball_subset_closedBall hw)
        (ball_subset_closedBall (hψr hγ)))
    rw [hP]
    beta_reduce
    rw [average_eq_sum h1 ((subset_tsupport _).trans hgs), Finset.sum_singleton, map_one,
      moebius_one (hrU hw)]
    simp [j, hT]
  set α : ℂ → V := fun z => P z + S z with hα
  set β : ℂ → V := fun s => (ψ (I + s) - 1) • E s + S (I + s) with hβ
  have hαd : ∀ z ∈ offMarked ι, DifferentiableAt ℂ α z := fun z hz => by
    refine differentiableAt_of_dzbar_eq_zero
      (((hPs z hz).1.differentiableAt (by simp)).add (hSd z hz.1).1) ?_
    exact (dz_add ((hPs z hz).1.differentiableAt (by simp)) (hSd z hz.1).1).2.trans (by
      rw [(hPs z hz).2, (hSd z hz.1).2, add_neg_cancel])
  have hαβ : ∀ s ∈ ball (0 : ℂ) r, α (I + s) = E s + β s := fun s hs => by
    have h1 : I + s ∈ ball I r := by simpa using hs
    simp only [hα, hβ, hPg _ h1, g, add_sub_cancel_left, sub_smul, one_smul]
    abel
  refine ⟨α, β, fun γ => f γ - K (f γ), hαd, fun γ z hz => ?_, fun γ => ?_, ?_, fun s hs _ =>
    hαβ s hs⟩
  · have h1 := hx.1 γ z hz.1
    rw [Pi.zero_apply, zero_add] at h1
    simp only [hα, S, hPe γ z hz.1, hFe γ z hz.1, h1, map_add, map_sub, hKR]
    abel
  · rw [map_sub, hKK, neg_sub]
  refine (Complex.differentiableOn_compl_singleton_and_continuousAt_iff
    (ball_mem_nhds 0 hr.pos)).1 ⟨fun s hs => ?_, ?_⟩
  · have h1 : DifferentiableAt ℂ (fun s => α (I + s) - E s) s := by
      refine (DifferentiableAt.comp s (hαd _ (hr.sdiff_subset ?_)) (by fun_prop)).sub
        (hE.differentiableAt ((isOpen_ball.sdiff isClosed_singleton).mem_nhds hs))
      simpa using hs
    refine (h1.congr_of_eventuallyEq ?_).differentiableWithinAt
    filter_upwards [isOpen_ball.mem_nhds hs.1] with t ht
    rw [hαβ t ht, add_sub_cancel_left]
  · have h1 : ContinuousAt (fun s => S (I + s)) 0 :=
      ContinuousAt.comp_of_eq (hSd I hI).1.continuousAt (by fun_prop) (add_zero I)
    refine h1.congr ?_
    have h2 : Tendsto (fun s => I + s) (𝓝 0) (𝓝 I) :=
      (continuous_const.add continuous_id).tendsto' _ _ (add_zero I)
    filter_upwards [h2.eventually (hψ1 I rfl)] with s hs
    rw [hβ]
    beta_reduce
    rw [hs, sub_self, zero_smul, zero_add]

end LaszloRoute

end
