/-
The term of order zero along a path of connections, in every order of the scale.
-/
import Canon.Lemmas.GaugeAnalysis.ClosedFraming.BracketTerm
import Canon.Lemmas.GaugeAnalysis.ClosedFraming.SectionTransfer
import Canon.Lemmas.GaugeAnalysis.ClosedFraming.GradientMap
import Canon.Lemmas.GaugeAnalysis.ClosedFraming.HessianContinuity
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Cylinder.SmoothComposition

/-!
# The terms of order zero along a path of connections

Along a path of connections that is bounded with all its derivatives the perturbed Hessian, less
that of a base connection, is a path of order zero: its lift to each order from the second is a
smooth map with bounded derivatives of the path of connections in that order, so it is bounded
smooth, and it approaches its ends with every exponential rate with which the connections do.

## Main results

* `FarTopology.InstantonClosed.Cylinder.isBddSmooth_scaleMap_path`: the lifts.
* `FarTopology.InstantonClosed.Cylinder.exists_pathTerms`: the path of order zero.
-/

open Set Module MeasureTheory UniformSpace InstantonFloer.Closed
open SpectralFlow (SolvableOperator)
open scoped Manifold ContDiff Quaternion RealInnerProductSpace

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.InstantonClosed.Cylinder

open scoped BoundedContinuousFunction

section Completion

/-- A constant path is bounded smooth. -/
theorem isBddSmooth_const {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] (y : X) (j : ℕ) :
    IsBddSmooth j fun _ : ℝ => y := by
  induction j generalizing y with
  | zero => exact ⟨continuous_const, ‖y‖, fun _ => le_rfl⟩
  | succ j ih => exact ⟨⟨‖y‖, fun _ => le_rfl⟩, _, fun t => hasDerivAt_const t y, ih 0⟩

variable {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S]

/-- A bound on the space bounds an operator of the completion. -/
theorem norm_le_of_forall_coe {L : Completion S →L[ℝ] Completion S} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ u : S, ‖L u‖ ≤ C * ‖u‖) : ‖L‖ ≤ C :=
  L.opNorm_le_bound hC fun x => by
    induction x using Completion.induction_on with
    | hp => exact isClosed_le (by fun_prop) (by fun_prop)
    | ih u => simpa [Completion.norm_coe] using h u

end Completion

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [T2Space M] [ConnectedSpace M] [MeasurableSpace M]
  [BorelSpace M] {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}
  (P : PerturbationFamily e) (π : P.Element) {A₀ : Form M} (hA₀ : IsConnection A₀)

omit [ConnectedSpace M] in
/-- The Hessians are near where the connections are. -/
theorem exists_norm_extension_sub_le : ∃ C : ℝ, 0 ≤ C ∧ ∀ {A A' : Form M} (hA : IsConnection A)
    (hA' : IsConnection A') (ρ : ℝ), 0 < ρ → (∀ a x, ‖A' a x - A a x‖ ≤ ρ) →
      ‖(isJetBounded_hessianEnd_sub hA₀ P π hA').extension -
        (isJetBounded_hessianEnd_sub hA₀ P π hA).extension‖ ≤ C * ρ := by
  obtain ⟨C, hC0, hC⟩ := exists_norm_hessianEnd_sub_le P π
  refine ⟨C, hC0, fun {A A'} hA hA' ρ hρ hd => norm_le_of_forall_coe (by positivity) fun u => ?_⟩
  rw [sub_apply, IsJetBounded.extension_coe, IsJetBounded.extension_coe, ← Completion.coe_sub,
    Completion.norm_coe, LinearMap.sub_apply, LinearMap.sub_apply, sub_sub_sub_cancel_right]
  exact hC hA hA' ρ hρ hd u

omit [ConnectedSpace M] in
/-- **The terms of order zero in square mean** form a bounded continuous path, and a weight
which keeps the distance of the connections from one of them bounded does so for the operators. -/
theorem exists_pathTerm {A : ℝ → Form M} (hA : ∀ t, IsConnection (A t))
    (hp : IsBddPairPath e fun t => (0, A t - A₀)) :
    ∃ B : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e)),
      (∀ t, B t = (isJetBounded_hessianEnd_sub hA₀ P π (hA t)).extension) ∧
      ∀ (c : Form M) (hc : IsConnection c) (φ : ℝ → ℝ),
        IsBddPairPath e (fun t => Real.exp (φ t) • (0, A t - c)) →
          ∃ C, ∀ t, ‖Real.exp (φ t) •
            (B t - (isJetBounded_hessianEnd_sub hA₀ P π hc).extension)‖ ≤ C := by
  obtain ⟨L, hL0, hL⟩ := exists_norm_extension_sub_le P π hA₀
  obtain ⟨R, hR⟩ := hp.exists_bound 0 []
  obtain ⟨R₁, hR₁⟩ := hp.exists_bound 1 []
  have hsup : ∀ t a x, ‖A t a x - A₀ a x‖ ≤ |R| + 1 := fun t a x =>
    ((hR t x).2 a).trans ((le_abs_self R).trans (le_add_of_nonneg_right zero_le_one))
  have hlip : ∀ s t a x, ‖A t a x - A s a x‖ ≤ (|R₁| + 1) * |t - s| := fun s t a x => by
    have hd : Differentiable ℝ fun r => (A r - A₀) a x :=
      (contDiff_time (F := fun r => (A r - A₀) a) (hp.smooth_snd a) x).differentiable (by simp)
    have h := convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le (C := |R₁| + 1)
      (fun r _ => (hd r).hasDerivAt.hasDerivWithinAt)
      (fun r _ => ((hR₁ r x).2 a).trans ((le_abs_self R₁).trans
        (le_add_of_nonneg_right zero_le_one))) (mem_univ s) (mem_univ t)
    simpa using h
  set T : ℝ → Completion (PairFields e) →L[ℝ] Completion (PairFields e) :=
    fun t => (isJetBounded_hessianEnd_sub hA₀ P π (hA t)).extension
  have hcont : Continuous T := by
    refine (LipschitzWith.of_dist_le_mul (K := ⟨L * (|R₁| + 1), by positivity⟩)
      fun t s => ?_).continuous
    rcases eq_or_ne t s with rfl | hne
    · simp
    rw [dist_eq_norm, Real.dist_eq]
    refine (hL (hA s) (hA t) ((|R₁| + 1) * |t - s|)
      (mul_pos (by positivity) (abs_pos.2 (sub_ne_zero.2 hne))) fun a x => hlip s t a x).trans_eq ?_
    exact (mul_assoc _ _ _).symm
  set T₀ := (isJetBounded_hessianEnd_sub hA₀ P π hA₀).extension
  have hbd : ∀ t, ‖T t‖ ≤ ‖T₀‖ + L * (|R| + 1) := fun t =>
    (norm_le_insert' (T t) T₀).trans
      (add_le_add le_rfl (hL hA₀ (hA t) _ (by positivity) (hsup t)))
  refine ⟨BoundedContinuousFunction.ofNormedAddCommGroup T hcont _ hbd, fun t => rfl,
    fun c hc φ hw => ?_⟩
  obtain ⟨D, hD⟩ := hw.exists_bound 0 []
  refine ⟨L * (|D| + 1), fun t => ?_⟩
  have hexp := Real.exp_pos (φ t)
  rw [norm_smul, Real.norm_of_nonneg hexp.le]
  refine (mul_le_mul_of_nonneg_left (hL hc (hA t) ((Real.exp (φ t))⁻¹ * (|D| + 1))
    (by positivity) fun a x => ?_) hexp.le).trans_eq (by field_simp)
  rw [le_inv_mul_iff₀ hexp, ← Real.norm_of_nonneg hexp.le, ← norm_smul]
  exact ((hD t x).2 a).trans ((le_abs_self D).trans (le_add_of_nonneg_right zero_le_one))

omit [T2Space M] [ConnectedSpace M] in
/-- The terms of order zero of equal connections are equal. -/
theorem hessianEnd_apply_congr {c c' : Form M} (hc : IsConnection c) (hc' : IsConnection c')
    (h : c' = c) (u : PairFields e) :
    extendedHessianEnd hc' u = extendedHessianEnd hc u ∧
      gradientDerivEnd P π hc' u = gradientDerivEnd P π hc u := by
  subst h
  exact ⟨rfl, rfl⟩

/-- **The lift to an order in terms of the smooth map**: the brackets and the difference of two
derivatives. -/
theorem scaleMap_hessianEnd_sub_eq {n : ℕ} (hn : 2 ≤ n)
    {Ψ : Completion (PairFields e) → Completion (PairFields e)}
    (hΨ : ∀ (b : Form M) (hb : IsConnection b) (u : PairFields e),
      fderiv ℝ Ψ ((solvableOperator_extendedHessianEnd hA₀).embed n (formField e b hb))
          ((solvableOperator_extendedHessianEnd hA₀).embed n u) =
        (solvableOperator_extendedHessianEnd hA₀).embed n
          (gradientDerivEnd P π (hA₀.add hb) u))
    {c : Form M} (hc : IsConnection c) (hb : IsConnection (c - A₀))
    (h0 : IsConnection (0 : Form M)) :
    SolvableOperator.scaleMap ((isJetBounded_hessianEnd_sub hA₀ P π hc).isScaleBounded hA₀ hn) =
      SolvableOperator.scaleMap₂ (isScaleBounded₂_bracketMap hA₀ hn)
          ((solvableOperator_extendedHessianEnd hA₀).embed n (formField e (c - A₀) hb)) +
        (fderiv ℝ Ψ
            ((solvableOperator_extendedHessianEnd hA₀).embed n (formField e (c - A₀) hb)) -
          fderiv ℝ Ψ ((solvableOperator_extendedHessianEnd hA₀).embed n (formField e 0 h0))) := by
  refine SolvableOperator.ext_embed (hT := solvableOperator_extendedHessianEnd hA₀) (m := n)
    fun u => ?_
  rw [SolvableOperator.scaleMap_embed, add_apply, SolvableOperator.scaleMap₂_embed,
    LinearMap.sub_apply, sub_apply, hΨ, hΨ, ← map_sub, ← map_add]
  refine congrArg _ ?_
  obtain ⟨hce, hcg⟩ := hessianEnd_apply_congr P π hc (hA₀.add hb) (add_sub_cancel A₀ c) u
  have hadd := extendedHessianEnd_add hA₀ hb u
  rw [hce] at hadd
  rw [hcg, (hessianEnd_apply_congr P π hA₀ (hA₀.add h0) (add_zero A₀) u).2]
  simp only [hessianEnd, LinearMap.add_apply, hadd]
  abel

/-- **The lifts along a path.**  Along a path of connections which is bounded with all its
derivatives the Hessian, less that of the base, gives on every order from the second a bounded
smooth path of operators, and a weight which keeps the distance of the connections from one of
them bounded smooth does so for the distance of the operators. -/
theorem isBddSmooth_scaleMap_path {n : ℕ} (hn : 2 ≤ n)
    {Ψ : Completion (PairFields e) → Completion (PairFields e)} (hΨc : ContDiff ℝ ∞ Ψ)
    (hΨb : ∀ (k : ℕ) (R : ℝ), ∃ C, ∀ x, ‖x‖ ≤ R → ‖iteratedFDeriv ℝ k Ψ x‖ ≤ C)
    (hΨ : ∀ (b : Form M) (hb : IsConnection b) (u : PairFields e),
      fderiv ℝ Ψ ((solvableOperator_extendedHessianEnd hA₀).embed n (formField e b hb))
          ((solvableOperator_extendedHessianEnd hA₀).embed n u) =
        (solvableOperator_extendedHessianEnd hA₀).embed n
          (gradientDerivEnd P π (hA₀.add hb) u))
    {A : ℝ → Form M} (hA : ∀ t, IsConnection (A t))
    (hp : IsBddPairPath e fun t => (0, A t - A₀)) :
    (∀ j, IsBddSmooth j fun t => SolvableOperator.scaleMap
      ((isJetBounded_hessianEnd_sub hA₀ P π (hA t)).isScaleBounded hA₀ hn)) ∧
    ∀ (c : Form M) (hc : IsConnection c) (φ d : ℝ → ℝ), (∀ t, HasDerivAt φ (d t) t) →
      (∀ j, IsBddSmooth j d) → IsBddPairPath e (fun t => Real.exp (φ t) • (0, A t - c)) →
      ∀ j, IsBddSmooth j fun t => Real.exp (φ t) • (SolvableOperator.scaleMap
        ((isJetBounded_hessianEnd_sub hA₀ P π (hA t)).isScaleBounded hA₀ hn) -
          SolvableOperator.scaleMap
            ((isJetBounded_hessianEnd_sub hA₀ P π hc).isScaleBounded hA₀ hn)) := by
  have h0 : IsConnection (0 : Form M) := fun _ => ⟨contMDiff_const, fun _ => by simp⟩
  have hsub : ∀ t, IsConnection (A t - A₀) := fun t => (hp.isSmoothPair t).2.2
  set hT := solvableOperator_extendedHessianEnd (e := e) hA₀
  let p : ℝ → Completion (PairFields e) :=
    fun t => hT.embed n (formField e (A t - A₀) (hsub t))
  have hpb : ∀ j, IsBddSmooth j p := fun j => hp.isBddFieldPath_fieldPath hA₀ n j
  have hd' := hΨc.fderiv_right (m := ∞) (by simp)
  have hdb := exists_bound_iteratedFDeriv_fderiv hΨb
  have hkey : ∀ t, SolvableOperator.scaleMap
      ((isJetBounded_hessianEnd_sub hA₀ P π (hA t)).isScaleBounded hA₀ hn) = _ := fun t =>
    scaleMap_hessianEnd_sub_eq P π hA₀ hn hΨ (hA t) (hsub t) h0
  refine ⟨fun j => ?_, fun c hc φ d hφ hd hw j => ?_⟩
  · simp only [hkey]
    exact ((hpb j).map (SolvableOperator.scaleMap₂ (isScaleBounded₂_bracketMap hA₀ hn))).add
      (((hpb j).comp_contDiff hd' hdb).sub (isBddSmooth_const _ j))
  have hcs : IsConnection (c - A₀) := by simpa [sub_eq_add_neg] using hc.add (hA₀.smul (-1))
  simp only [hkey, scaleMap_hessianEnd_sub_eq P π hA₀ hn hΨ hc hcs h0, add_sub_add_comm,
    sub_sub_sub_cancel_right, smul_add]
  let q := hT.embed n (formField e (c - A₀) hcs)
  have hwp : ∀ j, IsBddSmooth j fun t => Real.exp (φ t) • (p t - q) := fun j => by
    have heq : (fun t => Real.exp (φ t) • (p t - q)) = fun t =>
        hT.embed n (hw.fieldPath t) := funext fun t => by
      rw [← map_sub, ← map_smul]
      refine congrArg _ (toPair_injective ?_)
      rw [IsBddPairPath.toPair_fieldPath, map_smul, map_sub,
        show toPair (formField e (A t - A₀) (hsub t)) = (0, A t - A₀) from toPair_ofPair _ _,
        show toPair (formField e (c - A₀) hcs) = (0, c - A₀) from toPair_ofPair _ _,
        Prod.mk_sub_mk, sub_sub_sub_cancel_right, sub_zero]
    rw [heq]
    exact hw.isBddFieldPath_fieldPath hA₀ n j
  refine IsBddSmooth.add ?_ (isBddSmooth_weight_comp_sub hd' hdb hφ hd hpb hwp j)
  simpa only [map_smul, map_sub] using
    (hwp j).map (SolvableOperator.scaleMap₂ (isScaleBounded₂_bracketMap hA₀ hn))

/-- A slice of a map with bounded derivatives has bounded derivatives. -/
theorem exists_bound_iteratedFDeriv_slice {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {G : X × Y → Z} (hG : ContDiff ℝ ∞ G)
    (hb : ∀ (k : ℕ) (R : ℝ), ∃ C, ∀ p, ‖p‖ ≤ R → ‖iteratedFDeriv ℝ k G p‖ ≤ C) (x : X) (k : ℕ)
    (R : ℝ) : ∃ C, ∀ y, ‖y‖ ≤ R → ‖iteratedFDeriv ℝ k (fun y => G (x, y)) y‖ ≤ C := by
  obtain ⟨C, hC⟩ := hb k (‖x‖ + |R|)
  refine ⟨C, fun y hy => ?_⟩
  have heq : (fun y => G (x, y)) =
      (fun p => G ((x, 0) + p)) ∘ ContinuousLinearMap.inr ℝ X Y := by
    funext y
    simp
  have hs : ContDiff ℝ ∞ fun p => G ((x, 0) + p) := hG.comp (contDiff_const.add contDiff_id)
  rw [heq, (ContinuousLinearMap.inr ℝ X Y).iteratedFDeriv_comp_right hs y
    (by exact_mod_cast le_top)]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  rw [iteratedFDeriv_comp_add_left]
  refine (mul_le_of_le_one_right (norm_nonneg _) (Finset.prod_le_one (fun _ _ => norm_nonneg _)
    fun _ _ => ContinuousLinearMap.norm_inr_le_one _ _ _)).trans (hC _ ?_)
  refine norm_prod_le_iff.2 ⟨?_, ?_⟩
  · simp [abs_nonneg]
  · simpa using hy.trans ((le_abs_self R).trans (le_add_of_nonneg_left (norm_nonneg x)))

omit [ConnectedSpace M] in
/-- **The gradient of one perturbation as a smooth map of the field.** -/
theorem exists_slice_gradientMap {n : ℕ} (hn : 2 ≤ n) :
    ∃ Ψ : Completion (PairFields e) → Completion (PairFields e), ContDiff ℝ ∞ Ψ ∧
      (∀ (k : ℕ) (R : ℝ), ∃ C, ∀ x, ‖x‖ ≤ R → ‖iteratedFDeriv ℝ k Ψ x‖ ≤ C) ∧
      ∀ (b : Form M) (hb : IsConnection b) (u : PairFields e),
        fderiv ℝ Ψ ((solvableOperator_extendedHessianEnd hA₀).embed n (formField e b hb))
            ((solvableOperator_extendedHessianEnd hA₀).embed n u) =
          (solvableOperator_extendedHessianEnd hA₀).embed n
            (gradientDerivEnd P π (hA₀.add hb) u) := by
  obtain ⟨G, hGc, hGb, -, hGd⟩ := exists_contDiff_gradientMap P hA₀ hn
  refine ⟨fun x => G (π, x), hGc.comp (contDiff_prodMk_right π),
    exists_bound_iteratedFDeriv_slice hGc hGb π, fun b hb u => ?_⟩
  set hT := solvableOperator_extendedHessianEnd (e := e) hA₀
  set x := hT.embed n (formField e b hb)
  have hfd : HasFDerivAt (fun y => G (π, y)) _ x :=
    (hGc.differentiable (by simp) (π, x)).hasFDerivAt.comp x (hasFDerivAt_prodMk_right π x)
  rw [hfd.fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply, x]
  rw [hGd π 0 (formField e b hb) u]
  have h2 : A₀ + (toPair (formField e b hb)).2 = A₀ + b := by
    rw [show toPair (formField e b hb) = (0, b) from toPair_ofPair _ _]
  refine congrArg _ ?_
  rw [(hessianEnd_apply_congr P π (hA₀.add hb)
    (isConnection_add_snd_toPair hA₀ (formField e b hb)) h2 u).2, add_eq_right]
  refine toPair_injective ?_
  rw [show toPair (formField e _ _) = ((0 : M → ℍ[ℝ]), _) from toPair_ofPair _ _, map_zero]
  refine Prod.ext rfl (funext fun a => funext fun y => ?_)
  exact (tsum_congr fun i => zero_smul ℝ _).trans tsum_zero

/-- **The Hessian along a path is a path of order zero** relative to the Hessian of the base,
and it approaches the Hessian of a connection as fast as the path approaches the connection. -/
theorem exists_pathTerms {A : ℝ → Form M} (hA : ∀ t, IsConnection (A t))
    (hp : IsBddPairPath e fun t => (0, A t - A₀)) :
    ∃ B : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e)),
      IsZeroOrderPath hA₀ (fun t => hessianEnd P π (hA t) - hessianEnd P π hA₀) B ∧
      (∀ t, B t = (isJetBounded_hessianEnd_sub hA₀ P π (hA t)).extension) ∧
      ∀ (c : Form M) (hc : IsConnection c) (φ d : ℝ → ℝ), (∀ t, HasDerivAt φ (d t) t) →
        (∀ j, IsBddSmooth j d) → IsBddPairPath e (fun t => Real.exp (φ t) • (0, A t - c)) →
        (∃ C, ∀ t, ‖Real.exp (φ t) •
          (B t - (isJetBounded_hessianEnd_sub hA₀ P π hc).extension)‖ ≤ C) ∧
        ∀ (n : ℕ) (hn : 2 ≤ n) (j : ℕ), IsBddSmooth j fun t => Real.exp (φ t) •
          (SolvableOperator.scaleMap
            ((isJetBounded_hessianEnd_sub hA₀ P π (hA t)).isScaleBounded hA₀ hn) -
          SolvableOperator.scaleMap
            ((isJetBounded_hessianEnd_sub hA₀ P π hc).isScaleBounded hA₀ hn)) := by
  obtain ⟨B, hB, hBw⟩ := exists_pathTerm P π hA₀ hA hp
  choose Ψ h1 h2 h3 using fun n (hn : 2 ≤ n) => exists_slice_gradientMap P π hA₀ hn
  have hlift := fun n (hn : 2 ≤ n) =>
    isBddSmooth_scaleMap_path P π hA₀ hn (h1 n hn) (h2 n hn) (h3 n hn) hA hp
  refine ⟨B, ⟨fun t u => by rw [hB, IsJetBounded.extension_coe],
    fun n t => if hn : 2 ≤ n then SolvableOperator.scaleMap
      ((isJetBounded_hessianEnd_sub hA₀ P π (hA t)).isScaleBounded hA₀ hn) else 0,
    fun n hn j => by simpa only [dif_pos hn] using (hlift n hn).1 j, fun n hn t x => ?_⟩, hB,
    fun c hc φ d hφ hd hw => ⟨hBw c hc φ hw, fun n hn j => (hlift n hn).2 c hc φ d hφ hd hw j⟩⟩
  simp only [dif_pos hn, hB]
  exact (isJetBounded_hessianEnd_sub hA₀ P π (hA t)).inclusion_pow_scaleMap hA₀ hn x

end FarTopology.InstantonClosed.Cylinder
