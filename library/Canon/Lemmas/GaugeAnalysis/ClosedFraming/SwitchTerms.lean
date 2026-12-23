/-
The terms of switched deformed operators in one order of the scale and one linear weight.
-/
import Canon.Lemmas.GaugeAnalysis.ClosedFraming.LinearReading
import Canon.Lemmas.GaugeAnalysis.ClosedFraming.LocallyFramed
import Canon.Lemmas.GaugeAnalysis.ClosedFraming.FieldMap

/-!
# Deformed terms along paths with ends

In an order `n` and the weight `exp (d t)` the operator `d/dt - L(c t)` deformed by `s t` is read
by the lift of its term less `d`.  Small weights are below the gaps of both kinds of ends, the lift
is unique, it depends Lipschitz on the connection read in the order `n` at a fixed parameter, and
along one path with ends it is continuous in the two centres of the switch.

## Main definitions

* `FarTopology.InstantonClosed.connectionEmbed`: a connection less the base, in the order `n`.
* `FarTopology.InstantonClosed.IsDeformedTerm`: the lifted term less the weight.

## Main results

* `FarTopology.InstantonClosed.exists_gap_threshold`: the weights below the gap of an end.
* `FarTopology.InstantonClosed.exists_readOperator`: the reading along a path with ends.
* `FarTopology.InstantonClosed.exists_norm_isDeformedTerm_sub_le`: the Lipschitz bound.
* `FarTopology.InstantonClosed.exists_bound_connectionEmbed`: paths with ends in the order `n`.
* `FarTopology.InstantonClosed.exists_continuous_switchTerm`: continuity in the centres.
-/

open Set Module Filter Topology UniformSpace InstantonFloer.Closed
open SpectralFlow (SolvableOperator)
open scoped Manifold ContDiff Quaternion RealInnerProductSpace BoundedContinuousFunction

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.InstantonClosed

open Cylinder

section

variable {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] {T : End ℝ S}
  (hT : SolvableOperator T) {n : ℕ}

/-- A lift less a multiple of the identity lifts the operator less the multiple, and on the order
it is the operator less the multiple. -/
theorem lift_sub_smul_id {F F' : Completion S →L[ℝ] Completion S} {f : S → S}
    (hl : ∀ x, (hT.inclusion ^ n) (F' x) = F ((hT.inclusion ^ n) x)) (hf : ∀ u : S, F u = f u)
    (d : ℝ) :
    (∀ x, (hT.inclusion ^ n) ((F' - d • ContinuousLinearMap.id ℝ (Completion S)) x) =
      (F - d • ContinuousLinearMap.id ℝ (Completion S)) ((hT.inclusion ^ n) x)) ∧
    ∀ u, (F' - d • ContinuousLinearMap.id ℝ (Completion S)) (hT.embed n u) =
      hT.embed n (f u) - d • hT.embed n u := by
  refine ⟨fun x => ?_, fun u => hT.injective_inclusion_pow n ?_⟩
  · simp only [sub_apply, smul_apply, ContinuousLinearMap.id_apply, map_sub, map_smul, hl]
  · simp only [sub_apply, smul_apply, ContinuousLinearMap.id_apply, map_sub, map_smul, hl,
      inclusion_pow_embed_self, hf]

/-- Two operators on the order with one shift, whose terms differ by a combination of conjugates,
differ by the combination. -/
theorem sub_eq_neg_add_smul_conj {X X' D D' J : Completion S →L[ℝ] Completion S}
    {f g p q j : S → S} {c d : ℝ}
    (hX : ∀ u, X (hT.embed n u) = hT.embed n (f u) - d • hT.embed n u)
    (hX' : ∀ u, X' (hT.embed n u) = hT.embed n (g u) - d • hT.embed n u)
    (hD : ∀ u, D (hT.embed n u) = hT.embed n (p u))
    (hD' : ∀ u, D' (hT.embed n u) = hT.embed n (q u))
    (hJ : ∀ u, J (hT.embed n u) = hT.embed n (j u))
    (hfg : ∀ u, f u - g u = -(p u - q u) + c • ((p u - q u) + j (p (j u) - q (j u)))) :
    X - X' = -(D - D') + c • ((D - D') + J ∘L (D - D') ∘L J) :=
  SolvableOperator.ext_embed (hT := hT) (m := n) fun u => by
    simp only [sub_apply, add_apply, neg_apply, smul_apply, ContinuousLinearMap.comp_apply, hX,
      hX', hD, hD', hJ, ← map_sub, ← map_neg, ← map_add, ← map_smul, sub_sub_sub_cancel_right]
    exact congrArg _ (hfg u)

end

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]
  {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o} (P : PerturbationFamily e)
  (π : P.Element) {A₀ : Form M} (hA₀ : IsConnection A₀)

omit [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M] in
/-- A connection less another is a connection. -/
theorem isConnection_sub_base {c c₀ : Form M} (hc : IsConnection c) (hc₀ : IsConnection c₀) :
    IsConnection (c - c₀) := by
  simpa [sub_eq_add_neg] using hc.add (hc₀.smul (-1))

variable (e) in
/-- The connection `c` less the base in the order `n`. -/
def connectionEmbed (n : ℕ) {c : Form M} (hc : IsConnection c) : Completion (PairFields e) :=
  (solvableOperator_extendedHessianEnd hA₀).embed n
    (formField e (c - A₀) (isConnection_sub_base hc hA₀))

/-- In the order `n` and the weight `exp (d t)` the term along `c` with the parameter `s` is
`B'`. -/
def IsDeformedTerm (n : ℕ) (d : ℝ) {c : ℝ → Form M} (hc : ∀ t, IsConnection (c t)) (s : ℝ → ℝ)
    (B' : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e))) : Prop :=
  ∀ (t : ℝ) (u : PairFields e), B' t ((solvableOperator_extendedHessianEnd hA₀).embed n u) =
    (solvableOperator_extendedHessianEnd hA₀).embed n (deformedTerm P π hA₀ (hc t) (s t) u) -
      d • (solvableOperator_extendedHessianEnd hA₀).embed n u

variable {P π hA₀}

/-- **The term is unique.** -/
theorem IsDeformedTerm.eq {n : ℕ} {d : ℝ} {c : ℝ → Form M} {hc : ∀ t, IsConnection (c t)}
    {s : ℝ → ℝ} {B B' : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e))}
    (h : IsDeformedTerm P π hA₀ n d hc s B) (h' : IsDeformedTerm P π hA₀ n d hc s B') :
    B = B' :=
  BoundedContinuousFunction.ext fun t =>
    SolvableOperator.ext_embed (hT := solvableOperator_extendedHessianEnd hA₀) (m := n) fun u =>
      (h t u).trans (h' t u).symm

variable (P π) in
/-- The deformed term at a connection is bounded in square mean. -/
theorem exists_deformedTerm_extension (hA₀ : IsConnection A₀) {a : Form M}
    (ha : IsConnection a) (σ : ℝ) :
    ∃ Ba : Completion (PairFields e) →L[ℝ] Completion (PairFields e),
      ∀ u : PairFields e, Ba u = (deformedTerm P π hA₀ ha σ u : Completion (PairFields e)) := by
  have hK : IsJetBounded (deformedTerm P π hA₀ ha σ) := by
    have h := (((isJetBounded_hessianEnd_sub hA₀ P π ha).add
      (isJetBounded_gradientDerivEnd P π hA₀)).neg.add
        ((isJetBounded_hessianEnd_sub_complexPart P π ha).smul σ)).add
          ((isJetBounded_pairIEnd (e := e)).smul σ)
    convert h using 1
    simp only [deformedTerm, hessianEnd]
    abel
  exact ⟨hK.extension, fun u => IsJetBounded.extension_coe hK u⟩

variable [ConnectedSpace M]

omit [ConnectedSpace M] in
variable (P π) in
/-- **Small weights are below the gap of an end**, switched, or not switched with an injective
Hessian. -/
theorem exists_gap_threshold (hA₀ : IsConnection A₀) {a : Form M} (ha : IsConnection a) {σ : ℝ}
    (hσ : σ = 1 ∨ σ = 0 ∧ Function.Injective (hessianEnd P π ha)) :
    ∃ g > 0, ∀ d ∈ Ioc (0 : ℝ) g,
      ∀ Ba : Completion (PairFields e) →L[ℝ] Completion (PairFields e),
        (∀ u : PairFields e, Ba u = (deformedTerm P π hA₀ ha σ u : Completion (PairFields e))) →
          IsEndGap toCompletion (-(toCompletion ∘ₗ extendedHessianEnd hA₀))
            (Ba - d • ContinuousLinearMap.id ℝ (Completion (PairFields e))) d := by
  rcases hσ with rfl | ⟨rfl, hinj⟩
  · obtain ⟨γ, hγ, hle⟩ := exists_gap_eigenvalues
      (solvableOperator_complexPart_hessianEnd P π ha).toRegularOperator
    obtain ⟨Bc, -, -, hBc, hgap⟩ := exists_isEndGap_complexEnd P π ha hA₀
    refine ⟨γ, hγ, fun d hd Ba hBa => ?_⟩
    rw [show Ba = Bc from ContinuousLinearMap.coeFn_injective
      (eq_of_forall_coe Ba.continuous Bc.continuous fun u => by
        rw [hBa, hBc]
        congr 1
        simp only [deformedTerm, LinearMap.add_apply, LinearMap.sub_apply, one_smul]
        abel)]
    refine hgap d d hd.1 fun ν u h h0 => ?_
    obtain ⟨h1, h2⟩ := hle ν u h h0
    rcases le_abs.1 h1 with h1 | h1 <;> rcases le_abs.1 h2 with h2 | h2 <;>
      first
        | exact le_abs.2 (.inl (by linarith [hd.1, hd.2]))
        | exact le_abs.2 (.inr (by linarith [hd.1, hd.2]))
  · obtain ⟨Bc, hBc, hBs, ι, b, ev, lam, hb, hAe, hne, hfin⟩ :=
      exists_endBasis_hessian P π hA₀ ha hinj
    obtain ⟨μ, hμ, hgap⟩ := exists_gap hne hfin
    refine ⟨μ / 2, half_pos hμ, fun d hd Ba hBa => ?_⟩
    rw [show Ba = Bc from ContinuousLinearMap.coeFn_injective
      (eq_of_forall_coe Ba.continuous Bc.continuous fun u => by
        rw [hBa, hBc]
        simp [deformedTerm])]
    refine isEndGap_of_eigenbasis hb hAe (fun φ ψ => ?_) hBs hfin hd.1 d fun k => ?_
    · simp only [LinearMap.neg_apply, LinearMap.comp_apply, toCompletion_apply, inner_neg_left,
        inner_neg_right, Completion.inner_coe, isSymmetric_extendedHessianEnd hA₀ φ ψ]
    · have h := abs_sub_abs_le_abs_sub (lam k) d
      rw [abs_of_pos hd.1] at h
      linarith [hgap k, hd.2]

/-- **The reading along a path with ends.**  With a parameter which is constant far out and a
weight below the gaps of both ends the deformed operator has a reading, given by its term. -/
theorem exists_readOperator {a b : Form M} {c : ℝ → Form M}
    (h : IsEndPath e a b c) (ha : IsConnection a) (hb : IsConnection b) {s : ℝ → ℝ}
    (hs : ∀ j, IsBddSmooth j s) {N sm sp : ℝ} (hsm : ∀ t, t ≤ -N → s t = sm)
    (hsp : ∀ t, N ≤ t → s t = sp) (hsmI : sm ∈ Icc (0 : ℝ) 1) (hspI : sp ∈ Icc (0 : ℝ) 1) {d : ℝ}
    (hgm : ∀ Ba : Completion (PairFields e) →L[ℝ] Completion (PairFields e),
      (∀ u : PairFields e, Ba u =
          (deformedTerm P π isConnection_trivial ha sm u : Completion (PairFields e))) →
        IsEndGap toCompletion (movingHessian e (fun _ => e) 0)
          (Ba - d • ContinuousLinearMap.id ℝ (Completion (PairFields e))) d)
    (hgp : ∀ Ba : Completion (PairFields e) →L[ℝ] Completion (PairFields e),
      (∀ u : PairFields e, Ba u =
          (deformedTerm P π isConnection_trivial hb sp u : Completion (PairFields e))) →
        IsEndGap toCompletion (movingHessian e (fun _ => e) 0)
          (Ba - d • ContinuousLinearMap.id ℝ (Completion (PairFields e))) d)
    {n : ℕ} (hn : 2 ≤ n) :
    ∃ B', IsReadOperator e (fun _ => e) n d (pathOperator (fun t => hessian P π (c t)) s) B' ∧
      IsDeformedTerm P π isConnection_trivial n d h.1 s B' := by
  obtain ⟨hdiff, κ, hκ, C, hC, hp, hm⟩ :=
    exists_hessianEnd_sub_le_of_ends isConnection_trivial h.1 h.2.1 h.2.2.1 h.2.2.2 ha hb
  obtain ⟨B, hB⟩ := exists_isZeroOrderPath_deformed P π h.1 hdiff hs
  obtain ⟨Bm, hBm⟩ := exists_deformedTerm_extension P π isConnection_trivial ha sm
  obtain ⟨Bp, hBp⟩ := exists_deformedTerm_extension P π isConnection_trivial hb sp
  obtain ⟨Bs, hBs, hl⟩ := hB.exists_lifts
  obtain ⟨CB, hCB⟩ := (hBs n hn 0).exists_bound
  obtain ⟨B', hB'⟩ : ∃ B' : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e)),
      ∀ t, B' t = Bs n t - d • ContinuousLinearMap.id ℝ (Completion (PairFields e)) :=
    ⟨BoundedContinuousFunction.ofNormedAddCommGroup (Bs n) (hBs n hn 0).continuous CB hCB -
      BoundedContinuousFunction.const ℝ (d • ContinuousLinearMap.id ℝ (Completion (PairFields e))),
      fun t => rfl⟩
  have hlift := fun t => lift_sub_smul_id _ (hl n hn t) (hB.apply_coe t) d
  have hend : ∀ t {a' : Form M} (ha' : IsConnection a') {σ R : ℝ}
      {Ba : Completion (PairFields e) →L[ℝ] Completion (PairFields e)}, 0 ≤ R → s t = σ →
      σ ∈ Icc (0 : ℝ) 1 →
      (∀ u : PairFields e, Ba u =
          (deformedTerm P π isConnection_trivial ha' σ u : Completion (PairFields e))) →
      (∀ u : PairFields e, ‖hessianEnd P π (h.1 t) u - hessianEnd P π ha' u‖ ≤ R * ‖u‖) →
      ‖B t - Ba‖ ≤ R := fun t a' ha' σ R Ba hR hσ hσI hBa hh => by
    refine norm_le_of_forall_coe hR fun u => ?_
    rw [sub_apply, hB.apply_coe, hBa, hσ, ← Completion.coe_sub, Completion.norm_coe]
    exact norm_deformedTerm_sub_le P π _ _ hσI hh u
  obtain ⟨Kp, hKp⟩ := exists_norm_le_exp_of_bounded (g := fun t => B t - Bp) hκ.le
    (fun t => (norm_sub_le _ _).trans (add_le_add (B.norm_coe_le_norm t) le_rfl))
    (C := C) (T := max N 0) fun t ht => hend t hb (by positivity)
      (hsp t ((le_max_left _ _).trans ht)) hspI hBp (hp t ((le_max_right _ _).trans ht))
  obtain ⟨Km, hKm⟩ := exists_norm_le_exp_of_bounded (g := fun t => B (-t) - Bm) hκ.le
    (fun t => (norm_sub_le _ _).trans (add_le_add (B.norm_coe_le_norm _) le_rfl))
    (C := C) (T := max N 0) fun t ht => hend (-t) ha (by positivity)
      (hsm _ (neg_le_neg ((le_max_left _ _).trans ht))) hsmI hBm fun u => by
        simpa using hm (-t) (neg_nonpos.2 ((le_max_right _ _).trans ht)) u
  refine ⟨B', isReadOperator_const hB
    (fun u t => pathOperator_eq_deformedTerm P π isConnection_trivial h.1 s u t)
    ⟨Bp, Bm, κ, max Kp Km, hκ, fun t ht => (hKp t ht).trans (mul_le_mul_of_nonneg_right
      (le_max_left _ _) (Real.exp_pos _).le), fun t ht => ?_,
      hgp Bp hBp, by simpa only [neg_zero] using hgm Bm hBm⟩
    fun t x => (hB' t).symm ▸ (hlift t).1 x, fun t u => (hB' t).symm ▸ (hlift t).2 u⟩
  · have h' := hKm (-t) (neg_nonneg.2 ht)
    rw [neg_neg, neg_mul_neg] at h'
    exact h'.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le)

variable (P π) in
/-- The Hessian in the order `n` is Lipschitz in the connection on balls of the order. -/
theorem exists_norm_scaleMap_hessianEnd_sub_le (hA₀ : IsConnection A₀) {n : ℕ} (hn : 2 ≤ n)
    (R : ℝ) :
    ∃ K, 0 ≤ K ∧ ∀ {a a' : Form M} (ha : IsConnection a) (ha' : IsConnection a'),
      ‖connectionEmbed e hA₀ n ha‖ ≤ R → ‖connectionEmbed e hA₀ n ha'‖ ≤ R →
        ‖SolvableOperator.scaleMap
              ((isJetBounded_hessianEnd_sub hA₀ P π ha).isScaleBounded hA₀ hn) -
            SolvableOperator.scaleMap
              ((isJetBounded_hessianEnd_sub hA₀ P π ha').isScaleBounded hA₀ hn)‖ ≤
          K * ‖connectionEmbed e hA₀ n ha - connectionEmbed e hA₀ n ha'‖ := by
  obtain ⟨Ψ, hΨc, hΨb, hΨ⟩ := exists_slice_gradientMap P π hA₀ hn
  obtain ⟨L, -, hL⟩ := exists_lipschitzOnWith_of_bound hΨc hΨb R
  refine ⟨‖SolvableOperator.scaleMap₂ (isScaleBounded₂_bracketMap (e := e) hA₀ hn)‖ + L,
    add_nonneg (norm_nonneg _) L.2, fun {a a'} ha ha' hR hR' => ?_⟩
  have h0 : IsConnection (0 : Form M) := fun _ => ⟨contMDiff_const, fun _ => by simp⟩
  simp only [scaleMap_hessianEnd_sub_eq P π hA₀ hn hΨ ha (isConnection_sub_base ha hA₀) h0,
    scaleMap_hessianEnd_sub_eq P π hA₀ hn hΨ ha' (isConnection_sub_base ha' hA₀) h0,
    add_sub_add_comm, sub_sub_sub_cancel_right]
  refine (norm_add_le _ _).trans ?_
  rw [add_mul]
  refine add_le_add ?_ (hL.norm_sub_le (mem_closedBall_zero_iff.2 hR)
    (mem_closedBall_zero_iff.2 hR'))
  rw [← map_sub]
  exact ContinuousLinearMap.le_opNorm _ _

variable (P π) in
/-- **The term is Lipschitz in the connection** at a fixed parameter, on balls of the order. -/
theorem exists_norm_isDeformedTerm_sub_le (hA₀ : IsConnection A₀) {n : ℕ} (hn : 2 ≤ n) (R : ℝ) :
    ∃ K, 0 ≤ K ∧ ∀ {d : ℝ} {c c' : ℝ → Form M} {hc : ∀ t, IsConnection (c t)}
      {hc' : ∀ t, IsConnection (c' t)} {s s' : ℝ → ℝ}
      {B B' : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e))},
      IsDeformedTerm P π hA₀ n d hc s B → IsDeformedTerm P π hA₀ n d hc' s' B' →
        ∀ t t', s t = s' t' → s t ∈ Icc (0 : ℝ) 1 →
          ‖connectionEmbed e hA₀ n (hc t)‖ ≤ R → ‖connectionEmbed e hA₀ n (hc' t')‖ ≤ R →
            ‖B t - B' t'‖ ≤
              K * ‖connectionEmbed e hA₀ n (hc t) - connectionEmbed e hA₀ n (hc' t')‖ := by
  obtain ⟨K, hK, hX⟩ := exists_norm_scaleMap_hessianEnd_sub_le P π hA₀ hn R
  have hJu := SolvableOperator.scaleMap_embed
    ((isJetBounded_pairIEnd (e := e)).isScaleBounded hA₀ hn)
  generalize SolvableOperator.scaleMap
    ((isJetBounded_pairIEnd (e := e)).isScaleBounded hA₀ hn) = J at hJu
  refine ⟨(1 + 1 / 2 * (1 + ‖J‖ * ‖J‖)) * K,
    mul_nonneg (add_nonneg zero_le_one (mul_nonneg (by norm_num)
      (add_nonneg zero_le_one (mul_self_nonneg _)))) hK,
    fun {d c c' hc hc' s s' B B'} hB hB' t t' hst hI hR hR' => ?_⟩
  have heq := sub_eq_neg_add_smul_conj (c := s t / 2) _ (hB t) (hB' t')
    (SolvableOperator.scaleMap_embed
      ((isJetBounded_hessianEnd_sub hA₀ P π (hc t)).isScaleBounded hA₀ hn))
    (SolvableOperator.scaleMap_embed
      ((isJetBounded_hessianEnd_sub hA₀ P π (hc' t')).isScaleBounded hA₀ hn)) hJu fun u => by
    simp only [deformedTerm, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply,
      complexPart_apply, map_sub, ← hst]
    module
  rw [heq, mul_assoc]
  refine (norm_neg_add_smul_conj_le _ _ (C := 1 / 2) ?_).trans (mul_le_mul_of_nonneg_left
    (hX _ _ hR hR') (add_nonneg zero_le_one (mul_nonneg (by norm_num)
      (add_nonneg zero_le_one (mul_self_nonneg _)))))
  rw [abs_of_nonneg (div_nonneg hI.1 two_pos.le)]
  exact div_le_div_of_nonneg_right hI.2 two_pos.le

omit [ConnectedSpace M] in
/-- A spliced path in the order `n` is spliced from the paths in the order `n`. -/
theorem connectionEmbed_preglue {n : ℕ} {b : Form M} (hb : IsConnection b) {A B : ℝ → Form M}
    (hA : ∀ t, IsConnection (A t)) (hB : ∀ t, IsConnection (B t)) {T t : ℝ}
    (hc : IsConnection (preglue b A B T t)) :
    connectionEmbed e hA₀ n hc = preglue (connectionEmbed e hA₀ n hb)
      (fun r => connectionEmbed e hA₀ n (hA r)) (fun r => connectionEmbed e hA₀ n (hB r)) T t := by
  simp only [connectionEmbed, preglue, ← map_sub, ← map_smul, ← map_add]
  refine congrArg _ (toPair_injective ?_)
  simp only [map_add, map_smul, map_sub, toPair_formField, Prod.mk_sub_mk, Prod.smul_mk,
    Prod.mk_add_mk, sub_zero, smul_zero, add_zero]
  exact Prod.ext rfl (by dsimp only; module)

omit [ConnectedSpace M] in
/-- **A path with ends in the order `n`** is bounded and approaches its ends exponentially. -/
theorem exists_bound_connectionEmbed {a b : Form M} {c : ℝ → Form M} (hA₀ : IsConnection A₀)
    (h : IsEndPath e a b c) (ha : IsConnection a) (hb : IsConnection b) (n : ℕ) :
    ∃ C δ : ℝ, 0 < δ ∧
      (∀ t, t ≤ 0 → ‖connectionEmbed e hA₀ n (h.1 t) - connectionEmbed e hA₀ n ha‖ ≤
        C * Real.exp (δ * t)) ∧
      (∀ t, 0 ≤ t → ‖connectionEmbed e hA₀ n (h.1 t) - connectionEmbed e hA₀ n hb‖ ≤
        C * Real.exp (-δ * t)) ∧
      ∀ t, ‖connectionEmbed e hA₀ n (h.1 t)‖ ≤ C := by
  obtain ⟨δ, hδ, hwm, hwp⟩ := exists_weight_sub_of_ends h.1 h.2.1 h.2.2.1 h.2.2.2 ha hb
  have hp := isBddPairPath_sub_of_ends h.1 h.2.1 h.2.2.1 h.2.2.2 ha hb hA₀
  obtain ⟨Cm, hCm⟩ := hwm.exists_norm_embed_le hA₀ n
  obtain ⟨Cp, hCp⟩ := hwp.exists_norm_embed_le hA₀ n
  obtain ⟨C0, hC0⟩ := hp.exists_norm_embed_le hA₀ n
  have key : ∀ {φ : ℝ → ℝ} {a' : Form M} (ha' : IsConnection a')
      (hw : IsBddPairPath e fun r => Real.exp (φ r) • ((0 : M → ℍ[ℝ]), c r - a')) (t : ℝ),
      ‖(solvableOperator_extendedHessianEnd hA₀).embed n (hw.fieldPath t)‖ =
        Real.exp (φ t) * ‖connectionEmbed e hA₀ n (h.1 t) - connectionEmbed e hA₀ n ha'‖ :=
    fun {φ a'} ha' hw t => by
      rw [connectionEmbed, connectionEmbed, ← map_sub,
        show hw.fieldPath t = Real.exp (φ t) • (formField e (c t - A₀)
          (isConnection_sub_base (h.1 t) hA₀) - formField e (a' - A₀)
            (isConnection_sub_base ha' hA₀)) from toPair_injective (by
          rw [IsBddPairPath.toPair_fieldPath, map_smul, map_sub, toPair_formField,
            toPair_formField, Prod.mk_sub_mk, sub_zero, sub_sub_sub_cancel_right]),
        map_smul, norm_smul, Real.norm_eq_abs, Real.abs_exp]
  refine ⟨max (max |Cm| |Cp| * Real.exp δ) C0, δ, hδ, fun t ht => ?_, fun t ht => ?_, fun t => ?_⟩
  · have hq := abs_le.1 (abs_weightExponent_sub_le_of_nonpos (a := -δ) (b := 0) ht)
    rw [abs_neg, abs_of_pos hδ] at hq
    have h1 := (key ha hwm t).symm.trans_le (hCm t)
    rw [← le_div_iff₀' (Real.exp_pos _), div_eq_mul_inv, ← Real.exp_neg] at h1
    refine h1.trans ((mul_le_mul_of_nonneg_right ((le_abs_self Cm).trans (le_max_left _ |Cp|))
      (Real.exp_pos _).le).trans ((mul_le_mul_of_nonneg_left (Real.exp_le_exp.2
        (show -weightExponent (-δ) 0 t ≤ δ + δ * t by linarith)) (by positivity)).trans ?_))
    rw [Real.exp_add, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
  · have hq := abs_le.1 (abs_weightExponent_sub_le_of_nonneg (a := 0) (b := δ) ht)
    rw [abs_of_pos hδ] at hq
    have h1 := (key hb hwp t).symm.trans_le (hCp t)
    rw [← le_div_iff₀' (Real.exp_pos _), div_eq_mul_inv, ← Real.exp_neg] at h1
    refine h1.trans ((mul_le_mul_of_nonneg_right ((le_abs_self Cp).trans (le_max_right |Cm| _))
      (Real.exp_pos _).le).trans ((mul_le_mul_of_nonneg_left (Real.exp_le_exp.2
        (show -weightExponent 0 δ t ≤ δ + -δ * t by linarith)) (by positivity)).trans ?_))
    rw [Real.exp_add, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
  · refine le_trans (le_of_eq ?_) ((hC0 t).trans (le_max_right _ _))
    rw [connectionEmbed]
    congr 2

/-- **Continuity in the centres.**  Along one path with ends the terms of the switched operators
form a continuous family. -/
theorem exists_continuous_switchTerm {a b : Form M} {c : ℝ → Form M} (hA₀ : IsConnection A₀)
    (h : IsEndPath e a b c) (ha : IsConnection a) (hb : IsConnection b) {s : ℝ → ℝ}
    (hs : ∀ j, IsBddSmooth j s) {n : ℕ} (hn : 2 ≤ n) (d : ℝ) :
    ∃ B' : ℝ × ℝ → ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e)),
      Continuous B' ∧ ∀ p : ℝ × ℝ,
        IsDeformedTerm P π hA₀ n d (c := fun t => c (t - p.1)) (fun t => h.1 (t - p.1))
          (fun t => s (t - p.2)) (B' p) := by
  obtain ⟨hdiff, -⟩ := exists_hessianEnd_sub_le_of_ends hA₀ h.1 h.2.1 h.2.2.1 h.2.2.2 ha hb
  obtain ⟨B, hB, hl⟩ := exists_deformedSquare (P := P) (π := π) hA₀ h.1 hdiff hs
  obtain ⟨Bn, hBn, hBl⟩ := hl n hn
  refine ⟨fun p => Bn p -
    BoundedContinuousFunction.const ℝ (d • ContinuousLinearMap.id ℝ (Completion (PairFields e))),
    hBn.sub continuous_const, fun p t u => ?_⟩
  exact (lift_sub_smul_id _ (hBl p t) ((hB p).apply_coe t) d).2 u

end FarTopology.InstantonClosed

end
