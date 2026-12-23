/-
The switch squares of interpolating data along paths with ends have models.
-/
import Canon.Lemmas.GaugeAnalysis.ClosedFraming.HomotopyTermLift
import Canon.Lemmas.GaugeAnalysis.ClosedFraming.MovingSwitchTerms
import Canon.Lemmas.GaugeAnalysis.ClosedFraming.SwitchModel

/-!
# Models of the switch squares of interpolating data

In every order and every small weight the squares along a path with ends are read along the frames
of the data by two lifted terms, the switched one being their combination.  The terms are Lipschitz
images of the connection, so they tend in the order to those of the two ends, by which the
operators of the ends are read along constant frames.

## Main definitions

* `FarTopology.InstantonClosed.IsEndReadTerm`: the reading of the term of an end.
* `FarTopology.InstantonClosed.HasMovedGap`: the gap of an end around a weight.

## Main results

* `FarTopology.InstantonClosed.exists_endReading`: the operator of an end.
* `FarTopology.InstantonClosed.tendsto_readTerms`: the limits in the order.
* `FarTopology.InstantonClosed.exists_isSwitchModel_of_gap`,
  `FarTopology.InstantonClosed.exists_isSwitchModel_homotopy`: the model.
-/

open Set Module Filter Topology UniformSpace InstantonFloer.Closed
open SpectralFlow (SolvableOperator)
open scoped Manifold ContDiff Quaternion RealInnerProductSpace BoundedContinuousFunction

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.InstantonClosed

open Cylinder

/-- The switch before the time `r` is a bounded smooth parameter. -/
theorem isBddSmooth_smoothTransition_sub (r : ℝ) (j : ℕ) :
    IsBddSmooth j fun t : ℝ => Real.smoothTransition (r - t) := by
  have h : ∀ j, IsBddSmooth j fun t : ℝ => Real.smoothTransition (-t) :=
    isBddSmooth_of_eventually_const (p := 1) (q := 0)
      (Real.smoothTransition.contDiff.comp contDiff_neg)
      (fun t ht => Real.smoothTransition.one_of_one_le (le_neg.1 ht.le))
      fun t ht => Real.smoothTransition.zero_of_nonpos (neg_nonpos.2 (zero_le_one.trans ht.le))
  simpa using (h j).comp_sub_const r

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]
  {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}

/-- **A moving operator of constant frames** from its form in that frame. -/
theorem isMovingOperator_constFrame {f : OrientedFrame o} {K : ℝ → End ℝ (PairFields f)}
    {K' : ℝ → End ℝ (PairFields e)}
    (hK : ∀ t v, K' t (frameFields e f v) = frameFields e f (K t v))
    {D : PairPath M → PairPath M}
    (hD : ∀ (u : smoothPaths M) t, D u t = timeDeriv (u : PairPath M) t +
      toPair (K t (smoothField f u t) -
        extendedHessianEnd isConnection_trivial (smoothField f u t))) :
    IsMovingOperator e (fun _ => f) K' D := fun u t => by
  obtain ⟨z, hz, hd⟩ := isMovingOperator_const hD u t
  refine ⟨z, hz, fun φ => ?_⟩
  obtain ⟨ψ, rfl⟩ := (frameFields e f).surjective φ
  have h := hd ψ
  simp only [pathPairFields_const, frameHessian_self, frameFields_self] at h
  simp only [show ∀ s, pathPairFields e (fun _ => f) u s = frameFields e f (smoothField f u s)
    from fun s => rfl, LinearIsometryEquiv.inner_map_map, frameHessian_apply,
    LinearIsometryEquiv.symm_apply_apply, hK, ← map_sub, ← map_add]
  exact h

/-- A path of order zero at one time is one. -/
theorem isZeroOrderPath_at_time {K : ℝ → End ℝ (PairFields e)} {A : Form M} {hA : IsConnection A}
    {B : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e))}
    (hK : IsZeroOrderPath hA K B) (t₀ : ℝ) :
    IsZeroOrderPath hA (fun _ => K t₀) (BoundedContinuousFunction.const ℝ (B t₀)) := by
  obtain ⟨Bs, -, hl⟩ := hK.exists_lifts
  exact ⟨fun _ u => hK.apply_coe t₀ u, fun n _ => Bs n t₀, fun n _ j => isBddSmooth_const _ j,
    fun n hn _ x => hl n hn t₀ x⟩

variable (e) in
/-- In the order `n` and the weight `exp (d t)` the operator `X` reads the deformed term of an end
moved to the frame `e`. -/
def IsEndReadTerm (n : ℕ) (d : ℝ) {f : OrientedFrame o} (Q : PerturbationFamily f)
    (ρ : Q.Element) {c : Form M} (hc : IsConnection c) (σ : ℝ)
    (X : Completion (PairFields e) →L[ℝ] Completion (PairFields e)) : Prop :=
  ∀ u, X ((trivialScale e).embed n u) = (trivialScale e).embed n
      ((movedEndMap e Q ρ hc + σ • deformIncrement e f (movedEndMap e Q ρ hc)) u) -
    d • (trivialScale e).embed n u

variable (e) in
/-- The deformed terms of an end, switched and not, have the gap `d` around the weight `d` when they
are moved to the frame `e`. -/
def HasMovedGap {f : OrientedFrame o} (Q : PerturbationFamily f) (ρ : Q.Element) {c : Form M}
    (hc : IsConnection c) (d : ℝ) : Prop :=
  ∀ σ, σ = 0 ∨ σ = 1 → ∀ (G : ℝ → OrientedFrame o) t, G t = f → ∀ X, IsMovedEndTerm e Q ρ hc σ X →
    IsEndGap toCompletion (movingHessian e G t)
      (X - d • ContinuousLinearMap.id ℝ (Completion (PairFields e))) d

/-- An end with an injective Hessian has gaps around all small weights. -/
theorem eventually_hasMovedGap_of_injective {f : OrientedFrame o} (Q : PerturbationFamily f)
    (ρ : Q.Element) {c : Form M} (hc : IsConnection c)
    (hinj : Function.Injective (hessianEnd Q ρ hc)) :
    ∀ᶠ d in 𝓝[>] (0 : ℝ), HasMovedGap e Q ρ hc d := by
  obtain ⟨g₀, hg₀, h₀⟩ := exists_movingGap_threshold (e := e) Q ρ hc (σ := 0) (.inr ⟨rfl, hinj⟩)
  obtain ⟨g₁, hg₁, h₁⟩ := exists_movingGap_threshold (e := e) Q ρ hc (σ := 1) (.inl rfl)
  filter_upwards [Ioc_mem_nhdsGT hg₀, Ioc_mem_nhdsGT hg₁] with d hd₀ hd₁ σ hσ
  rcases hσ with rfl | rfl
  exacts [h₀ d hd₀, h₁ d hd₁]

variable [ConnectedSpace M] {e' : OrientedFrame o} {P : PerturbationFamily e} {π : P.Element}
  {P' : PerturbationFamily e'} {π' : P'.Element} (H : Homotopy P π P' π')

/-- **The operator of an end read along constant frames**: the switched term of its two readings. -/
theorem exists_endReading {f : OrientedFrame o} (Q : PerturbationFamily f) (ρ : Q.Element)
    {c : Form M} (hc : IsConnection c)
    {B₀ : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e))}
    (hK : IsZeroOrderPath isConnection_trivial (fun _ => movedEndMap e Q ρ hc) B₀) {d : ℝ}
    (hgap : ∀ σ, σ = 0 ∨ σ = 1 → ∀ X, IsMovedEndTerm e Q ρ hc σ X →
      IsEndGap toCompletion (movingHessian e (fun _ => f) 0)
        (X - d • ContinuousLinearMap.id ℝ (Completion (PairFields e))) d) {n : ℕ} (hn : 2 ≤ n) :
    ∃ X₀ X₁, IsEndReadTerm e n d Q ρ hc 0 X₀ ∧ IsEndReadTerm e n d Q ρ hc 1 X₁ ∧
      IsReadOperator e (fun _ => f) n d (endOperator Q ρ c)
        (switchTerm (BoundedContinuousFunction.const ℝ X₀)
          (BoundedContinuousFunction.const ℝ X₁) 0) := by
  have hrest : IsRestingPath e (fun _ => f) 0 :=
    ⟨fun i j => (contMDiff_transition e f i j).comp contMDiff_snd, fun _ _ => rfl, fun _ _ => rfl⟩
  have hconst : ∀ σ : ℝ, ∃ X, IsEndReadTerm e n d Q ρ hc σ X := fun σ => by
    obtain ⟨_, B', -, -, hterm, -⟩ := exists_movingReadTerm hrest.smooth hrest.left hrest.right hK
      (s := fun _ => σ) (isBddSmooth_const _) d hn
    exact ⟨B' 0, hterm 0⟩
  obtain ⟨X₀, hX₀⟩ := hconst 0
  obtain ⟨X₁, hX₁⟩ := hconst 1
  let s : ℝ → ℝ := fun t => Real.smoothTransition (-t)
  have hs0 : ∀ t, 0 ≤ t → s t = 0 := fun t ht =>
    Real.smoothTransition.zero_of_nonpos (neg_nonpos.2 ht)
  have hs1 : ∀ t, t ≤ -1 → s t = 1 := fun t ht =>
    Real.smoothTransition.one_of_one_le (le_neg.1 ht)
  have hs : ∀ j, IsBddSmooth j s := fun j => by
    simpa [s] using isBddSmooth_smoothTransition_sub 0 j
  obtain ⟨B, B', hB, hrel, hterm, hnear⟩ :=
    exists_movingReadTerm hrest.smooth hrest.left hrest.right hK hs d hn
  obtain ⟨Ym, hYm⟩ := exists_movedEnd_extension (e := e) Q ρ hc 1
  obtain ⟨Yp, hYp⟩ := exists_movedEnd_extension (e := e) Q ρ hc 0
  have hB₀ : ∀ t, B₀ t = B₀ 0 := fun t => ContinuousLinearMap.coeFn_injective (eq_of_forall_coe
    (B₀ t).continuous (B₀ 0).continuous fun u =>
      (hK.apply_coe t u).trans (hK.apply_coe 0 u).symm)
  obtain ⟨C', hm, hp⟩ := exists_exp_rates_of_le B (BoundedContinuousFunction.const ℝ (B₀ 0))
    (Xm := Ym) (Xp := Yp) (Ym := B₀ 0) (Yp := B₀ 0) (C := 0) (κ := 1) (N := 1) zero_le_one
    (fun t _ => by simp) (fun t _ => by simp)
    (fun t ht _ => (hnear t (by rw [hs1 t ht]; exact right_mem_Icc.2 zero_le_one) (hK.apply_coe 0)
      (X := Ym) fun u => by rw [hs1 t ht]; exact hYm u).trans_eq (by simp [hB₀ t]))
    (fun t ht _ => (hnear t
      (by rw [hs0 t (zero_le_one.trans ht)]; exact left_mem_Icc.2 zero_le_one)
      (hK.apply_coe 0) (X := Yp) fun u => by
        rw [hs0 t (zero_le_one.trans ht)]; exact hYp u).trans_eq (by simp [hB₀ t]))
  refine ⟨X₀, X₁, hX₀, hX₁, ?_⟩
  rw [← hterm.eq (B' := switchTerm (BoundedContinuousFunction.const ℝ X₀)
    (BoundedContinuousFunction.const ℝ X₁) 0) fun t u => ?_]
  · refine ⟨0, _, B, hrest, hB, ?_,
      ⟨Yp, Ym, 1, C', one_pos, hp, hm, hgap 0 (.inl rfl) Yp hYp, ?_⟩, hrel⟩
    · exact isMovingOperator_constFrame (fun t v => deformed_moved_eq Q ρ hc (s t) v)
        fun u t => pathOperator_eq_deformedTerm Q ρ isConnection_trivial (fun _ => hc) s u t
    · simpa only [neg_zero] using hgap 1 (.inr rfl) Ym hYm
  · simp only [switchTerm_apply, BoundedContinuousFunction.const_apply, zero_sub,
      add_apply, smul_apply, sub_apply, hX₀ u, hX₁ u, deformedMovingTerm, s,
      LinearMap.add_apply, LinearMap.smul_apply, map_add, map_smul]
    module

omit [ConnectedSpace M] in
/-- The switched term of two readings reads the switched term. -/
theorem isMovingDeformedTerm_switchTerm {n : ℕ} {d : ℝ} {F : ℝ → OrientedFrame o}
    {K : ℝ → End ℝ (PairFields e)}
    {B₀ B₁ : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e))}
    (h₀ : IsMovingDeformedTerm e n d F K (fun _ => 0) B₀)
    (h₁ : IsMovingDeformedTerm e n d F K (fun _ => 1) B₁) (r : ℝ) :
    IsMovingDeformedTerm e n d F K (fun t => Real.smoothTransition (r - t))
      (switchTerm B₀ B₁ r) := fun t u => by
  simp only [switchTerm_apply, add_apply, smul_apply, sub_apply, h₀ t u, h₁ t u,
    deformedMovingTerm, LinearMap.add_apply, LinearMap.smul_apply, map_add, map_smul]
  module

omit [ConnectedSpace M] [T2Space M] in
/-- Up to the time `0` the term is the moved term of the first end. -/
theorem homotopyTerm_eq_movedEndMap_of_nonpos {t : ℝ} (ht : t ≤ 0) {c : Form M}
    (hc : IsConnection c) : homotopyTerm H t hc = movedEndMap e P π hc :=
  LinearMap.ext fun u => by
    obtain ⟨w, rfl⟩ := (frameFields e e).surjective u
    rw [movedEndMap_frameFields, homotopyTerm_of_frame_eq H (H.frame_left t ht)
      (frameVelocity_eq_zero_of_notMem_Ioo H fun h => ht.not_gt h.1) hc
      (R := hessianEnd P π hc) fun v => by rw [operatorAt_of_nonpos H ht, toPair_hessianEnd]]

omit [ConnectedSpace M] [T2Space M] in
/-- From the time `1` on the term is the moved term of the second end. -/
theorem homotopyTerm_eq_movedEndMap_of_one_le {t : ℝ} (ht : 1 ≤ t) {c : Form M}
    (hc : IsConnection c) : homotopyTerm H t hc = movedEndMap e P' π' hc :=
  LinearMap.ext fun u => by
    obtain ⟨w, rfl⟩ := (frameFields e e').surjective u
    rw [movedEndMap_frameFields, homotopyTerm_of_frame_eq H (H.frame_right t ht)
      (frameVelocity_eq_zero_of_notMem_Ioo H fun h => ht.not_gt h.2) hc
      (R := hessianEnd P' π' hc) fun v => by rw [operatorAt_of_one_le H ht, toPair_hessianEnd]]

/-- The term of a connection at one time extends to a constant path of order zero. -/
theorem exists_isZeroOrderPath_homotopyTerm_at {c : Form M} (hc : IsConnection c) (t : ℝ) :
    ∃ B, IsZeroOrderPath (e := e) isConnection_trivial (fun _ => homotopyTerm H t hc) B := by
  have hz : ∀ S, IsExpSmall e S fun _ => ((0 : M → ℍ[ℝ]), c - c) := fun S => by
    rw [sub_self]
    exact ⟨1, one_pos, isBoundedBy_zero⟩
  obtain ⟨B, hB⟩ := exists_isZeroOrderPath_homotopyTerm (α := c) (β := c) H (A := fun _ => c)
    (fun _ => hc) (fun a => (hc a).1.comp contMDiff_snd) (hz _) (hz _) hc hc
  exact ⟨_, isZeroOrderPath_at_time hB t⟩

omit [ConnectedSpace M] in
/-- A connection in an order is the connection less the base, and the base. -/
theorem embed_formField_eq_connectionEmbed (n : ℕ) {c : Form M} (hc : IsConnection c) :
    (trivialScale e).embed n (formField e c hc) =
      connectionEmbed e isConnection_trivial n hc +
        (trivialScale e).embed n (formField e _ isConnection_trivial) := by
  rw [connectionEmbed, ← map_add]
  refine congrArg _ (toPair_injective ?_)
  simp [toPair_formField]

/-- **In the order the readings of constant parameters tend to the readings of the ends.** -/
theorem tendsto_readTerms {α β : Form M} {A : ℝ → Form M} (hA : IsEndPath e α β A)
    (hα : IsConnection α) (hβ : IsConnection β) {d : ℝ} {n : ℕ} (hn : 2 ≤ n) :
    (∀ {σ : ℝ}, σ ∈ Icc (0 : ℝ) 1 → ∀ {B' X},
      IsMovingDeformedTerm e n d H.frame (fun t => homotopyTerm H t (hA.1 t)) (fun _ => σ) B' →
        IsEndReadTerm e n d P π hα σ X → Tendsto B' atBot (𝓝 X)) ∧
    ∀ {σ : ℝ}, σ ∈ Icc (0 : ℝ) 1 → ∀ {B' X},
      IsMovingDeformedTerm e n d H.frame (fun t => homotopyTerm H t (hA.1 t)) (fun _ => σ) B' →
        IsEndReadTerm e n d P' π' hβ σ X → Tendsto B' atTop (𝓝 X) := by
  set K : ℝ → End ℝ (PairFields e) := fun t => homotopyTerm H t (hA.1 t)
  obtain ⟨Γ, hΓ, hΓL⟩ := exists_homotopyTermLift H hn
  obtain ⟨C, δ, hδ, hCm, hCp, hCb⟩ :=
    exists_bound_connectionEmbed isConnection_trivial hA hα hβ n
  obtain ⟨Cl, hCl, hlip⟩ := exists_norm_deformed_lift_sub_le (e := e) hn
  set x : ∀ {c : Form M}, IsConnection c → Completion (PairFields e) :=
    fun {c} hc => (trivialScale e).embed n (formField e c hc)
  set R := |C| + ‖connectionEmbed e isConnection_trivial n hα‖ +
    ‖connectionEmbed e isConnection_trivial n hβ‖ +
      ‖(trivialScale e).embed n (formField e _ isConnection_trivial)‖
  obtain ⟨L, hL, hΓb⟩ := hΓL R
  have hxA : ∀ t, ‖x (hA.1 t)‖ ≤ R := fun t => by
    rw [show x (hA.1 t) = _ from embed_formField_eq_connectionEmbed n (hA.1 t)]
    refine (norm_add_le _ _).trans ?_
    linarith [hCb t, le_abs_self C, norm_nonneg (connectionEmbed e isConnection_trivial n hα),
      norm_nonneg (connectionEmbed e isConnection_trivial n hβ)]
  have hxd : ∀ t {c : Form M} (hc : IsConnection c), ‖x (hA.1 t) - x hc‖ =
      ‖connectionEmbed e isConnection_trivial n (hA.1 t) -
        connectionEmbed e isConnection_trivial n hc‖ := fun t c hc => by
    rw [show x (hA.1 t) = _ from embed_formField_eq_connectionEmbed n (hA.1 t),
      show x hc = _ from embed_formField_eq_connectionEmbed n hc, add_sub_add_right_eq_sub]
  have hlim : ∀ {Q : OrientedFrame o} {σ : ℝ}, σ ∈ Icc (0 : ℝ) 1 → ∀ t, H.frame t = Q →
      ∀ {B' : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e))},
        IsMovingDeformedTerm e n d H.frame K (fun _ => σ) B' → ∀ {c : Form M} (hc : IsConnection c)
          {X : Completion (PairFields e) →L[ℝ] Completion (PairFields e)},
          (∀ u, X ((trivialScale e).embed n u) = (trivialScale e).embed n
              ((homotopyTerm H t hc + σ • deformIncrement e Q (homotopyTerm H t hc)) u) -
            d • (trivialScale e).embed n u) → ‖x hc‖ ≤ R →
          ‖B' t - X‖ ≤ Cl * (L * ‖connectionEmbed e isConnection_trivial n (hA.1 t) -
            connectionEmbed e isConnection_trivial n hc‖) := by
    intro Q σ hσ t hQ B' hB' c hc X hX hcR
    refine (hlip Q hσ (fun u => ?_) hX (hΓ t (hA.1 t)) (hΓ t hc)).trans
      (mul_le_mul_of_nonneg_left ((hΓb t _ _ (hxA t) hcR).trans_eq (by rw [hxd t hc])) hCl)
    rw [← hQ]
    exact hB' t u
  have hxa : ‖x hα‖ ≤ R := by
    rw [show x hα = _ from embed_formField_eq_connectionEmbed n hα]
    refine (norm_add_le _ _).trans ?_
    linarith [abs_nonneg C, norm_nonneg (connectionEmbed e isConnection_trivial n hβ)]
  have hxb : ‖x hβ‖ ≤ R := by
    rw [show x hβ = _ from embed_formField_eq_connectionEmbed n hβ]
    refine (norm_add_le _ _).trans ?_
    linarith [abs_nonneg C, norm_nonneg (connectionEmbed e isConnection_trivial n hα)]
  have htm : ∀ {σ : ℝ}, σ ∈ Icc (0 : ℝ) 1 → ∀ {B' X},
      IsMovingDeformedTerm e n d H.frame K (fun _ => σ) B' → IsEndReadTerm e n d P π hα σ X →
        Tendsto B' atBot (𝓝 X) := fun {σ} hσ {B' X} hB' hX => by
    refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero' (.of_forall fun _ => norm_nonneg _)
      (g := fun t => Cl * (L * (C * Real.exp (δ * t)))) ?_ ?_)
    · filter_upwards [eventually_le_atBot (-1 : ℝ)] with t ht
      refine (hlim hσ t (H.frame_left t (ht.trans (by norm_num))) hB' hα (fun u => ?_) hxa).trans
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hCm t (ht.trans (by norm_num))) hL)
          hCl)
      rw [homotopyTerm_eq_movedEndMap_of_nonpos H (ht.trans (by norm_num)) hα]
      exact hX u
    · simpa using (((Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atBot hδ)).const_mul
        C).const_mul L).const_mul Cl
  have htp : ∀ {σ : ℝ}, σ ∈ Icc (0 : ℝ) 1 → ∀ {B' X},
      IsMovingDeformedTerm e n d H.frame K (fun _ => σ) B' → IsEndReadTerm e n d P' π' hβ σ X →
        Tendsto B' atTop (𝓝 X) := fun {σ} hσ {B' X} hB' hX => by
    refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero' (.of_forall fun _ => norm_nonneg _)
      (g := fun t => Cl * (L * (C * Real.exp (-δ * t)))) ?_ ?_)
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
      refine (hlim hσ t (H.frame_right t ht) hB' hβ (fun u => ?_) hxb).trans
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hCp t (zero_le_one.trans ht)) hL)
          hCl)
      rw [homotopyTerm_eq_movedEndMap_of_one_le H ht hβ]
      exact hX u
    · simpa using (((Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg
        (neg_neg_of_pos hδ))).const_mul C).const_mul L).const_mul Cl
  exact ⟨htm, htp⟩

/-- **The switch model of interpolating data along a path with ends**, in every order and every
weight below the gaps of both ends. -/
theorem exists_isSwitchModel_of_gap {α β : Form M} (hα : IsConnection α) (hβ : IsConnection β)
    {d : ℝ} (hgm : HasMovedGap e P π hα d) (hgp : HasMovedGap e P' π' hβ d) {n : ℕ} (hn : 2 ≤ n)
    {A : ℝ → Form M} (hA : IsEndPath e α β A) :
    ∃ B Xm Xp, IsSwitchModel e n d (fun t => H.operatorAt t (A t)) (endOperator P π α)
      (endOperator P' π' β) H.frame 1 B Xm Xp := by
  have hm1 : H.frame (-1) = e := H.frame_left _ (by norm_num)
  have hp1 : H.frame 1 = e' := H.frame_right 1 le_rfl
  have hrest : IsRestingPath e H.frame 1 := ⟨H.smooth_frame,
    fun t ht => by rw [H.frame_left t (by linarith), hm1],
    fun t ht => by rw [H.frame_right t ht, hp1]⟩
  set K : ℝ → End ℝ (PairFields e) := fun t => homotopyTerm H t (hA.1 t)
  -- readings with a parameter
  have hread : ∀ {s : ℝ → ℝ}, (∀ j, IsBddSmooth j s) → ∀ {N sm sp : ℝ},
      (∀ t, t ≤ -N → s t = sm) → (∀ t, N ≤ t → s t = sp) → (sm = 0 ∨ sm = 1) →
      (sp = 0 ∨ sp = 1) → ∃ B', IsMovingDeformedTerm e n d H.frame K s B' ∧
        IsReadOperator e H.frame n d (pathOperator (fun t => H.operatorAt t (A t)) s) B' := by
    intro s hs N sm sp hsm hsp hsm' hsp'
    obtain ⟨B, B', Ym, Yp, C, κ, hκ, hB, hrel, hterm, hYm, hYp, hkm, hkp⟩ :=
      exists_homotopyReadTerm H hA hα hβ hs hsm hsp
        (by rcases hsm' with rfl | rfl <;> simp) (by rcases hsp' with rfl | rfl <;> simp) d hn
    exact ⟨B', hterm, 1, _, B, hrest, hB, isMovingOperator_homotopyPathOperator H hA.1 s,
      ⟨Yp, Ym, κ, C, hκ, hkp, hkm, hgp sp hsp' _ _ hp1 Yp hYp, hgm sm hsm' _ _ hm1 Ym hYm⟩, hrel⟩
  obtain ⟨B₀, hB₀, hr₀⟩ := hread (s := fun _ => 0) (isBddSmooth_const _) (N := 0) (sm := 0)
    (sp := 0) (fun _ _ => rfl) (fun _ _ => rfl) (.inl rfl) (.inl rfl)
  obtain ⟨B₁, hB₁, hr₁⟩ := hread (s := fun _ => 1) (isBddSmooth_const _) (N := 0) (sm := 1)
    (sp := 1) (fun _ _ => rfl) (fun _ _ => rfl) (.inr rfl) (.inr rfl)
  -- the ends
  obtain ⟨_, hKm⟩ := exists_isZeroOrderPath_homotopyTerm_at H hα (-1)
  rw [homotopyTerm_eq_movedEndMap_of_nonpos H (by norm_num) hα] at hKm
  obtain ⟨_, hKp⟩ := exists_isZeroOrderPath_homotopyTerm_at H hβ 1
  rw [homotopyTerm_eq_movedEndMap_of_one_le H le_rfl hβ] at hKp
  obtain ⟨Xm₀, Xm₁, hXm₀, hXm₁, hrm⟩ :=
    exists_endReading P π hα hKm (fun σ hσ => hgm σ hσ _ 0 rfl) hn
  obtain ⟨Xp₀, Xp₁, hXp₀, hXp₁, hrp⟩ :=
    exists_endReading P' π' hβ hKp (fun σ hσ => hgp σ hσ _ 0 rfl) hn
  obtain ⟨htm, htp⟩ := tendsto_readTerms H hA hα hβ (d := d) hn
  refine ⟨![B₀, B₁], ![Xm₀, Xm₁], ![Xp₀, Xp₁],
    { rest := hrest
      linearised := hr₀
      complexLinear := hr₁
      switched := fun r => ?_
      early := by rw [hm1]; exact hrm
      late := by rw [hp1]; exact hrp
      tendsto_atBot := Fin.forall_fin_two.2 ⟨htm (left_mem_Icc.2 zero_le_one) hB₀ hXm₀,
        htm (right_mem_Icc.2 zero_le_one) hB₁ hXm₁⟩
      tendsto_atTop := Fin.forall_fin_two.2 ⟨htp (left_mem_Icc.2 zero_le_one) hB₀ hXp₀,
        htp (right_mem_Icc.2 zero_le_one) hB₁ hXp₁⟩ }⟩
  obtain ⟨B', hB', hr⟩ := hread (s := fun t => Real.smoothTransition (r - t))
    (isBddSmooth_smoothTransition_sub r)
    (N := |r| + 1) (sm := 1) (sp := 0)
    (fun t ht => Real.smoothTransition.one_of_one_le (by linarith [neg_abs_le r]))
    (fun t ht => Real.smoothTransition.zero_of_nonpos (by linarith [le_abs_self r]))
    (.inr rfl) (.inl rfl)
  rw [show (![B₀, B₁] : Fin 2 → _) 0 = B₀ from rfl, show (![B₀, B₁] : Fin 2 → _) 1 = B₁ from rfl,
    ← hB'.eq (isMovingDeformedTerm_switchTerm hB₀ hB₁ r)]
  simpa [switchOperator, neg_sub] using hr

/-- **The switch model where the Hessians at the ends are injective**, in every order and every
small weight. -/
theorem exists_isSwitchModel_homotopy {α β : Form M} (hα : IsConnection α) (hβ : IsConnection β)
    (hinjα : Function.Injective (hessianEnd P π hα))
    (hinjβ : Function.Injective (hessianEnd P' π' hβ)) :
    ∃ g > 0, ∀ d ∈ Ioc (0 : ℝ) g, ∀ n, 2 ≤ n → ∀ A, IsEndPath e α β A →
      ∃ B Xm Xp, IsSwitchModel e n d (fun t => H.operatorAt t (A t)) (endOperator P π α)
        (endOperator P' π' β) H.frame 1 B Xm Xp := by
  obtain ⟨g, hg, h⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1
    ((eventually_hasMovedGap_of_injective (e := e) P π hα hinjα).and
      (eventually_hasMovedGap_of_injective (e := e) P' π' hβ hinjβ))
  exact ⟨g, hg, fun d hd n hn A hA => exists_isSwitchModel_of_gap H hα hβ (h hd).1 (h hd).2 hn hA⟩

end FarTopology.InstantonClosed

end
