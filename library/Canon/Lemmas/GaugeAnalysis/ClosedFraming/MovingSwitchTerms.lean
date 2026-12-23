/-
The terms of switched deformed operators along a moving path of frames, in one order of the scale
and one linear weight.
-/
import Canon.Lemmas.GaugeAnalysis.ClosedFraming.HomotopyMoving
import Canon.Lemmas.GaugeAnalysis.ClosedFraming.HomotopyTerm
import Canon.Lemmas.GaugeAnalysis.ClosedFraming.SwitchTerms

/-!
# Deformed terms along moving frames

An operator whose linearised and complex linear forms are moving equations is one at every
parameter: its term is the term `K` plus the parameter times the increment to the complex linear
one.  In an order `n` and the weight `exp (d t)` it is read by the lift of this term less `d`,
which is Lipschitz in the lift of `K` at one frame and parameter and continuous in the two centres
of a switch; far out it tends to the moved deformed terms of the ends as fast as `K` does.

## Main definitions

* `FarTopology.InstantonClosed.deformedMovingTerm`: the term with a parameter.
* `FarTopology.InstantonClosed.IsMovingDeformedTerm`: its lift less the weight.
* `FarTopology.InstantonClosed.IsMovedEndTerm`: the moved deformed term of an end.

## Main results

* `FarTopology.InstantonClosed.isMovingOperator_pathOperator`: the equation with a parameter.
* `FarTopology.InstantonClosed.exists_movingReadTerm`: the reading along moving frames.
* `FarTopology.InstantonClosed.exists_movingGap_threshold`: the weights below the gap of an end.
* `FarTopology.InstantonClosed.exists_norm_deformed_lift_sub_le`: the Lipschitz bound.
* `FarTopology.InstantonClosed.exists_continuous_movingSwitchTerm`: continuity in the centres.
* `FarTopology.InstantonClosed.exists_homotopyReadTerm`: interpolating data along paths with ends.
-/

open Set Module Filter Topology UniformSpace InstantonFloer.Closed
open SpectralFlow (SolvableOperator)
open scoped Manifold ContDiff Quaternion RealInnerProductSpace BoundedContinuousFunction

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.InstantonClosed

open Cylinder

/-- Lifts of two terms which differ by a combination of conjugates of the difference of two others
are no further apart than a multiple of the lifts of these. -/
theorem norm_sub_le_of_lift_conj {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S]
    {T : End ℝ S} (hT : SolvableOperator T) {n : ℕ}
    {X X' Y Y' J : Completion S →L[ℝ] Completion S} {f g p q j : S → S} {σ d : ℝ}
    (hσ : σ ∈ Icc (0 : ℝ) 1)
    (hX : ∀ u, X (hT.embed n u) = hT.embed n (f u) - d • hT.embed n u)
    (hX' : ∀ u, X' (hT.embed n u) = hT.embed n (g u) - d • hT.embed n u)
    (hY : ∀ u, Y (hT.embed n u) = hT.embed n (p u))
    (hY' : ∀ u, Y' (hT.embed n u) = hT.embed n (q u))
    (hJ : ∀ u, J (hT.embed n u) = hT.embed n (j u))
    (hfg : ∀ u, f u - g u =
      -(-p u - -q u) + (σ / 2) • ((-p u - -q u) + j (-p (j u) - -q (j u)))) :
    ‖X - X'‖ ≤ (1 + 1 / 2 * (1 + ‖J‖ * ‖J‖)) * ‖Y - Y'‖ := by
  rw [sub_eq_neg_add_smul_conj hT (D := -Y) (D' := -Y') (p := fun u => -p u) (q := fun u => -q u)
      hX hX' (fun u => by rw [neg_apply, hY, map_neg]) (fun u => by rw [neg_apply, hY', map_neg])
      hJ hfg,
    show ‖Y - Y'‖ = ‖-Y - -Y'‖ by rw [neg_sub_neg, norm_sub_rev]]
  refine norm_neg_add_smul_conj_le _ _ ?_
  rw [abs_of_nonneg (div_nonneg hσ.1 two_pos.le)]
  exact div_le_div_of_nonneg_right hσ.2 two_pos.le

/-- A bounded path which far out is no further from its limits than a path from its own tends to
them as fast. -/
theorem exists_exp_rates_of_le {E : Type*} [NormedAddCommGroup E] (B B₀ : ℝ →ᵇ E)
    {Xm Xp Ym Yp : E} {C κ N : ℝ} (hκ : 0 ≤ κ)
    (hm : ∀ t, t ≤ 0 → ‖B₀ t - Ym‖ ≤ C * Real.exp (κ * t))
    (hp : ∀ t, 0 ≤ t → ‖B₀ t - Yp‖ ≤ C * Real.exp (-κ * t))
    (hnm : ∀ t, t ≤ -N → t ≤ 0 → ‖B t - Xm‖ ≤ ‖B₀ t - Ym‖)
    (hnp : ∀ t, N ≤ t → 1 ≤ t → ‖B t - Xp‖ ≤ ‖B₀ t - Yp‖) :
    ∃ C', (∀ t, t ≤ 0 → ‖B t - Xm‖ ≤ C' * Real.exp (κ * t)) ∧
      ∀ t, 0 ≤ t → ‖B t - Xp‖ ≤ C' * Real.exp (-κ * t) := by
  obtain ⟨Km, hKm⟩ := exists_norm_le_exp_of_bounded (g := fun t => B (-t) - Xm) hκ
    (fun t => (norm_sub_le _ _).trans (add_le_add (B.norm_coe_le_norm _) le_rfl))
    (C := C) (T := max N 0) fun t ht =>
      have ht0 : -t ≤ 0 := neg_nonpos.2 ((le_max_right _ _).trans ht)
      (hnm _ (neg_le_neg ((le_max_left _ _).trans ht)) ht0).trans
        ((hm _ ht0).trans_eq (by rw [mul_neg, neg_mul]))
  obtain ⟨Kp, hKp⟩ := exists_norm_le_exp_of_bounded (g := fun t => B t - Xp) hκ
    (fun t => (norm_sub_le _ _).trans (add_le_add (B.norm_coe_le_norm _) le_rfl))
    (C := C) (T := max N 1) fun t ht =>
      (hnp t ((le_max_left _ _).trans ht) ((le_max_right _ _).trans ht)).trans
        (hp t (zero_le_one.trans ((le_max_right _ _).trans ht)))
  refine ⟨max Km Kp, fun t ht => ?_, fun t ht => (hKp t ht).trans
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le)⟩
  have h := hKm (-t) (neg_nonneg.2 ht)
  rw [neg_neg, neg_mul_neg] at h
  exact h.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M]
  {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}

variable (e) in
/-- The term of an end in the frame `f`, moved to the frame `e`. -/
def movedEndMap {f : OrientedFrame o} (P : PerturbationFamily f) (π : P.Element) {c : Form M}
    (hc : IsConnection c) : End ℝ (PairFields e) :=
  (frameFields e f).toLinearEquiv.conj
    (extendedHessianEnd isConnection_trivial - hessianEnd P π hc)

/-- The moved term of an end through the isometry. -/
theorem movedEndMap_frameFields {f : OrientedFrame o} (P : PerturbationFamily f) (π : P.Element)
    {c : Form M} (hc : IsConnection c) (v : PairFields f) :
    movedEndMap e P π hc (frameFields e f v) =
      frameFields e f (extendedHessianEnd isConnection_trivial v - hessianEnd P π hc v) := by
  rw [movedEndMap, LinearEquiv.conj_apply_apply, LinearIsometryEquiv.coe_toLinearEquiv,
    ← LinearIsometryEquiv.toLinearEquiv_symm, LinearIsometryEquiv.coe_toLinearEquiv,
    LinearIsometryEquiv.symm_apply_apply, LinearMap.sub_apply]

variable (e) in
/-- The increment from the term `K` at the frame `f` to the term of the complex linear operator. -/
def deformIncrement (f : OrientedFrame o) (K : End ℝ (PairFields e)) : End ℝ (PairFields e) :=
  (frameHessian e f - complexPart (pairIEnd e) (frameHessian e f)) +
    complexPart (pairIEnd e) K + pairIEnd e - K

variable (e) in
/-- The term along the frames `F` with the term `K` and the parameter `s`. -/
def deformedMovingTerm (F : ℝ → OrientedFrame o) (K : ℝ → End ℝ (PairFields e)) (s : ℝ → ℝ)
    (t : ℝ) : End ℝ (PairFields e) :=
  K t + s t • deformIncrement e (F t) (K t)

variable (e) in
/-- The operator `X` extends the deformed term of an end in the frame `f`, moved to `e`. -/
def IsMovedEndTerm {f : OrientedFrame o} (P : PerturbationFamily f) (π : P.Element) {c : Form M}
    (hc : IsConnection c) (σ : ℝ)
    (X : Completion (PairFields e) →L[ℝ] Completion (PairFields e)) : Prop :=
  ∀ u : PairFields e, X u =
    ((movedEndMap e P π hc + σ • deformIncrement e f (movedEndMap e P π hc)) u :
      Completion (PairFields e))

/-- At the parameter `1` the term of interpolating data is that of the complex linear operator. -/
theorem deformedMovingTerm_one {e' : OrientedFrame o} {P : PerturbationFamily e} {π : P.Element}
    {P' : PerturbationFamily e'} {π' : P'.Element} (H : Homotopy P π P' π') {A : ℝ → Form M}
    (hA : ∀ t, IsConnection (A t)) :
    deformedMovingTerm e H.frame (fun t => homotopyTerm H t (hA t)) (fun _ => 1) =
      complexTerm H hA := by
  funext t
  simp only [deformedMovingTerm, deformIncrement, complexTerm, one_smul]
  abel

/-- **The equation with a parameter** follows from the linearised and the complex linear one. -/
theorem isMovingOperator_pathOperator {F : ℝ → OrientedFrame o}
    {K : ℝ → End ℝ (PairFields e)} {L : ℝ → Pair M → Pair M}
    (h₀ : IsMovingOperator e F K (pathOperator L fun _ => 0))
    (h₁ : IsMovingOperator e F (deformedMovingTerm e F K fun _ => 1)
      (pathOperator L fun _ => 1)) (s : ℝ → ℝ) :
    IsMovingOperator e F (deformedMovingTerm e F K s) (pathOperator L s) := fun u t => by
  obtain ⟨z₀, hz₀, hd₀⟩ := h₀ u t
  obtain ⟨z₁, hz₁, hd₁⟩ := h₁ u t
  refine ⟨z₀ + s t • (z₁ - z₀), ?_, fun φ => (hd₀ φ).congr_deriv ?_⟩
  · rw [map_add, map_smul, map_sub, ← hz₀, ← hz₁]
    simp only [pathOperator, deformedOperator]
    module
  · have h := (hd₀ φ).unique (hd₁ φ)
    simp only [deformedMovingTerm, LinearMap.add_apply, LinearMap.smul_apply, one_smul, map_add,
      map_smul, map_sub, inner_add_left, inner_sub_left, real_inner_smul_left] at h ⊢
    linear_combination (s t) * h

variable [T2Space M]

variable (e) in
/-- In the order `n` and the weight `exp (d t)` the term along the frames `F` with the term `K`
and the parameter `s` is `B'`. -/
def IsMovingDeformedTerm (n : ℕ) (d : ℝ) (F : ℝ → OrientedFrame o)
    (K : ℝ → End ℝ (PairFields e)) (s : ℝ → ℝ)
    (B' : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e))) : Prop :=
  ∀ (t : ℝ) (u : PairFields e),
    B' t ((solvableOperator_extendedHessianEnd (e := e) isConnection_trivial).embed n u) =
      (solvableOperator_extendedHessianEnd (e := e) isConnection_trivial).embed n
          (deformedMovingTerm e F K s t u) -
        d • (solvableOperator_extendedHessianEnd (e := e) isConnection_trivial).embed n u

/-- **The term is unique.** -/
theorem IsMovingDeformedTerm.eq {n : ℕ} {d : ℝ} {F : ℝ → OrientedFrame o}
    {K : ℝ → End ℝ (PairFields e)} {s : ℝ → ℝ}
    {B B' : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e))}
    (h : IsMovingDeformedTerm e n d F K s B) (h' : IsMovingDeformedTerm e n d F K s B') :
    B = B' :=
  BoundedContinuousFunction.ext fun t =>
    SolvableOperator.ext_embed (hT := solvableOperator_extendedHessianEnd isConnection_trivial)
      (m := n) fun u => (h t u).trans (h' t u).symm

omit [T2Space M] in
/-- Deforming at a fixed frame and a parameter between `0` and `1` does not increase the distance
of two terms. -/
theorem norm_deformed_sub_le (f : OrientedFrame o) {K K' : End ℝ (PairFields e)} {σ R : ℝ}
    (hσ : σ ∈ Icc (0 : ℝ) 1) (h : ∀ u, ‖K u - K' u‖ ≤ R * ‖u‖) (u : PairFields e) :
    ‖(K + σ • deformIncrement e f K) u - (K' + σ • deformIncrement e f K') u‖ ≤ R * ‖u‖ := by
  have hcp : complexPart (pairIEnd e) K u - complexPart (pairIEnd e) K' u =
      complexPart (pairIEnd e) (K - K') u := by
    simp only [complexPart_apply, LinearMap.sub_apply, map_sub]
    module
  rw [show (K + σ • deformIncrement e f K) u - (K' + σ • deformIncrement e f K') u =
      (1 - σ) • (K u - K' u) +
        σ • (complexPart (pairIEnd e) K u - complexPart (pairIEnd e) K' u) from by
    simp only [deformIncrement, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply]
    module, hcp]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hσ.1,
    abs_of_nonneg (sub_nonneg.2 hσ.2)]
  refine (add_le_add (mul_le_mul_of_nonneg_left (h u) (sub_nonneg.2 hσ.2))
    (mul_le_mul_of_nonneg_left (norm_complexPart_le (T := K - K') h u) hσ.1)).trans_eq ?_
  ring

omit [T2Space M] in
/-- The extensions of deformed terms are no further apart than those of the terms. -/
theorem norm_deformed_extension_sub_le (f : OrientedFrame o) {K K' : End ℝ (PairFields e)}
    {σ : ℝ} (hσ : σ ∈ Icc (0 : ℝ) 1)
    {X X' Y Y' : Completion (PairFields e) →L[ℝ] Completion (PairFields e)}
    (hX : ∀ u : PairFields e, X u =
      ((K + σ • deformIncrement e f K) u : Completion (PairFields e)))
    (hX' : ∀ u : PairFields e, X' u =
      ((K' + σ • deformIncrement e f K') u : Completion (PairFields e)))
    (hY : ∀ u : PairFields e, Y u = (K u : Completion (PairFields e)))
    (hY' : ∀ u : PairFields e, Y' u = (K' u : Completion (PairFields e))) :
    ‖X - X'‖ ≤ ‖Y - Y'‖ := by
  refine norm_le_of_forall_coe (norm_nonneg _) fun u => ?_
  rw [sub_apply, hX, hX', ← Completion.coe_sub, Completion.norm_coe]
  refine norm_deformed_sub_le f hσ (fun v => ?_) u
  have hv := (Y - Y').le_opNorm (v : Completion (PairFields e))
  rwa [sub_apply, hY, hY', ← Completion.coe_sub, Completion.norm_coe, Completion.norm_coe] at hv

omit [T2Space M] in
/-- The difference of two deformed terms as a combination of conjugates. -/
theorem deformed_sub_deformed (f : OrientedFrame o) (K K' : End ℝ (PairFields e)) (σ : ℝ)
    (u : PairFields e) :
    (K + σ • deformIncrement e f K) u - (K' + σ • deformIncrement e f K') u =
      -(-K u - -K' u) + (σ / 2) • ((-K u - -K' u) +
        pairIEnd e (-K (pairIEnd e u) - -K' (pairIEnd e u))) := by
  simp only [deformIncrement, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply,
    complexPart_apply, map_sub, map_neg]
  module

/-- **The deformed term is Lipschitz in the term** at one frame and parameter, in one order. -/
theorem exists_norm_deformed_lift_sub_le {n : ℕ} (hn : 2 ≤ n) :
    ∃ C, 0 ≤ C ∧ ∀ (f : OrientedFrame o) {K K' : End ℝ (PairFields e)} {σ d : ℝ}
      {X X' X₀ X₀' : Completion (PairFields e) →L[ℝ] Completion (PairFields e)},
      σ ∈ Icc (0 : ℝ) 1 →
      (∀ u, X ((solvableOperator_extendedHessianEnd (e := e) isConnection_trivial).embed n u) =
        (solvableOperator_extendedHessianEnd (e := e) isConnection_trivial).embed n
            ((K + σ • deformIncrement e f K) u) -
          d • (solvableOperator_extendedHessianEnd (e := e) isConnection_trivial).embed n u) →
      (∀ u, X' ((solvableOperator_extendedHessianEnd (e := e) isConnection_trivial).embed n u) =
        (solvableOperator_extendedHessianEnd (e := e) isConnection_trivial).embed n
            ((K' + σ • deformIncrement e f K') u) -
          d • (solvableOperator_extendedHessianEnd (e := e) isConnection_trivial).embed n u) →
      (∀ u, X₀ ((solvableOperator_extendedHessianEnd (e := e) isConnection_trivial).embed n u) =
        (solvableOperator_extendedHessianEnd (e := e) isConnection_trivial).embed n (K u)) →
      (∀ u, X₀' ((solvableOperator_extendedHessianEnd (e := e) isConnection_trivial).embed n u) =
        (solvableOperator_extendedHessianEnd (e := e) isConnection_trivial).embed n (K' u)) →
        ‖X - X'‖ ≤ C * ‖X₀ - X₀'‖ := by
  obtain ⟨J, hJ⟩ : ∃ J : Completion (PairFields e) →L[ℝ] Completion (PairFields e),
      ∀ u, J ((solvableOperator_extendedHessianEnd (e := e) isConnection_trivial).embed n u) =
        (solvableOperator_extendedHessianEnd (e := e) isConnection_trivial).embed n
          (pairIEnd e u) :=
    ⟨_, SolvableOperator.scaleMap_embed
      ((isJetBounded_pairIEnd (e := e)).isScaleBounded isConnection_trivial hn)⟩
  have hC : 0 ≤ 1 + 1 / 2 * (1 + ‖J‖ * ‖J‖) := add_nonneg zero_le_one
    (mul_nonneg (by norm_num) (add_nonneg zero_le_one (mul_self_nonneg _)))
  exact ⟨_, hC, fun f {K K' σ d X X' X₀ X₀'} hσ hX hX' hX₀ hX₀' =>
    norm_sub_le_of_lift_conj _ hσ hX hX' hX₀ hX₀' hJ fun u =>
      deformed_sub_deformed f K K' σ u⟩

variable [ConnectedSpace M] {F : ℝ → OrientedFrame o}
  (hF : ∀ a b, IsSmoothFamily fun t x => e.transition (F t) x a b) {a : ℝ}
  (hFl : ∀ t, t ≤ -a → F t = F (-a)) (hFr : ∀ t, a ≤ t → F t = F a)

include hF hFl hFr in
/-- The deformed term is a path of order zero where the term is one. -/
theorem exists_isZeroOrderPath_deformedMovingTerm {K : ℝ → End ℝ (PairFields e)}
    {B₀ : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e))}
    (hK : IsZeroOrderPath isConnection_trivial K B₀) {s : ℝ → ℝ}
    (hs : ∀ j, IsBddSmooth j s) :
    ∃ B, IsZeroOrderPath isConnection_trivial (deformedMovingTerm e F K s) B := by
  obtain ⟨_, hc⟩ := exists_isZeroOrderPath_complexLinearTerm hF hFl hFr hK
  obtain ⟨_, hn⟩ := hK.exists_smul (s := fun _ => (-1 : ℝ)) (isBddSmooth_const _)
  obtain ⟨_, hi⟩ := hc.exists_add hn
  obtain ⟨_, hsi⟩ := hi.exists_smul hs
  obtain ⟨B, hB⟩ := hK.exists_add hsi
  refine ⟨B, ?_⟩
  convert hB using 1
  funext t
  simp only [deformedMovingTerm, deformIncrement]
  module

include hF hFl hFr in
/-- **The reading along moving frames.**  The deformed term has an extension and a lift less the
weight, and where the parameter is constant and the frames rest it is as near to a deformed end as
the term to the end. -/
theorem exists_movingReadTerm {K : ℝ → End ℝ (PairFields e)}
    {B₀ : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e))}
    (hK : IsZeroOrderPath isConnection_trivial K B₀) {s : ℝ → ℝ}
    (hs : ∀ j, IsBddSmooth j s) (d : ℝ) {n : ℕ} (hn : 2 ≤ n) :
    ∃ B B' : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e)),
      IsZeroOrderPath isConnection_trivial (deformedMovingTerm e F K s) B ∧
      (∀ t x, ((solvableOperator_extendedHessianEnd (e := e) isConnection_trivial).inclusion ^ n)
          (B' t x) = (B t - d • ContinuousLinearMap.id ℝ (Completion (PairFields e)))
        (((solvableOperator_extendedHessianEnd (e := e) isConnection_trivial).inclusion ^ n) x)) ∧
      IsMovingDeformedTerm e n d F K s B' ∧
      ∀ (t : ℝ) {K' : End ℝ (PairFields e)}
        {Y X : Completion (PairFields e) →L[ℝ] Completion (PairFields e)},
        s t ∈ Icc (0 : ℝ) 1 →
        (∀ u : PairFields e, Y u = (K' u : Completion (PairFields e))) →
        (∀ u : PairFields e, X u =
          ((K' + s t • deformIncrement e (F t) K') u : Completion (PairFields e))) →
          ‖B t - X‖ ≤ ‖B₀ t - Y‖ := by
  obtain ⟨B, hB⟩ := exists_isZeroOrderPath_deformedMovingTerm hF hFl hFr hK hs
  obtain ⟨Bs, hBs, hl⟩ := hB.exists_lifts
  obtain ⟨CB, hCB⟩ := (hBs n hn 0).exists_bound
  obtain ⟨B', hB'⟩ : ∃ B' : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e)),
      ∀ t, B' t = Bs n t - d • ContinuousLinearMap.id ℝ (Completion (PairFields e)) :=
    ⟨BoundedContinuousFunction.ofNormedAddCommGroup (Bs n) (hBs n hn 0).continuous CB hCB -
      BoundedContinuousFunction.const ℝ (d • ContinuousLinearMap.id ℝ (Completion (PairFields e))),
      fun t => rfl⟩
  have hlift := fun t => lift_sub_smul_id _ (hl n hn t) (hB.apply_coe t) d
  exact ⟨B, B', hB, fun t x => (hB' t).symm ▸ (hlift t).1 x,
    fun t u => (hB' t).symm ▸ (hlift t).2 u, fun t K' Y X hσ hY hX =>
      norm_deformed_extension_sub_le (F t) hσ (hB.apply_coe t) hX (hK.apply_coe t) hY⟩

include hF hFl hFr in
/-- **Continuity in the centres.**  The terms of the switched operators along translated data form
a continuous family. -/
theorem exists_continuous_movingSwitchTerm {K : ℝ → End ℝ (PairFields e)}
    {B₀ : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e))}
    (hK : IsZeroOrderPath isConnection_trivial K B₀) {s : ℝ → ℝ}
    (hs : ∀ j, IsBddSmooth j s) (d : ℝ) {n : ℕ} (hn : 2 ≤ n) :
    ∃ B' : ℝ × ℝ → ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e)),
      Continuous B' ∧ ∀ p : ℝ × ℝ, IsMovingDeformedTerm e n d (fun t => F (t - p.1))
        (fun t => K (t - p.1)) (fun t => s (t - p.2)) (B' p) := by
  obtain ⟨_, hc⟩ := exists_isZeroOrderPath_complexLinearTerm hF hFl hFr hK
  obtain ⟨_, hng⟩ := hK.exists_smul (s := fun _ => (-1 : ℝ)) (isBddSmooth_const _)
  obtain ⟨_, hi⟩ := hc.exists_add hng
  obtain ⟨B, hB, hl⟩ := hK.exists_switchFamily hi hs
  obtain ⟨Bn, hBn, hBl⟩ := hl n hn
  refine ⟨fun p => Bn p -
    BoundedContinuousFunction.const ℝ (d • ContinuousLinearMap.id ℝ (Completion (PairFields e))),
    hBn.sub continuous_const, fun p t u => ?_⟩
  refine (lift_sub_smul_id _ (hBl p t) ((hB p).apply_coe t) d).2 u |>.trans ?_
  simp only [deformedMovingTerm, deformIncrement]
  congr 2
  simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply]
  module

omit [ConnectedSpace M] [T2Space M] in
/-- The complex linear part of a moved term through the isometry. -/
theorem complexPart_movedEndMap {f : OrientedFrame o} (P : PerturbationFamily f) (π : P.Element)
    {c : Form M} (hc : IsConnection c) (v : PairFields f) :
    complexPart (pairIEnd e) (movedEndMap e P π hc) (frameFields e f v) =
      frameFields e f (complexPart (pairIEnd f) (extendedHessianEnd isConnection_trivial -
        hessianEnd P π hc) v) := by
  rw [movedEndMap, frameFields_complexPart, LinearIsometryEquiv.symm_apply_apply]

omit [ConnectedSpace M] [T2Space M] in
/-- The deformed term of an end in the frame `f`, moved to the frame `e`. -/
theorem deformed_moved_eq {f : OrientedFrame o} (P : PerturbationFamily f) (π : P.Element)
    {c : Form M} (hc : IsConnection c) (σ : ℝ) (v : PairFields f) :
    (movedEndMap e P π hc + σ • deformIncrement e f (movedEndMap e P π hc)) (frameFields e f v) =
      frameFields e f (deformedTerm P π isConnection_trivial hc σ v) := by
  have hH : frameHessian e f (frameFields e f v) =
      frameFields e f (extendedHessianEnd isConnection_trivial v) := by
    rw [frameHessian_apply, LinearIsometryEquiv.symm_apply_apply]
  have hcH : complexPart (pairIEnd e) (frameHessian e f) (frameFields e f v) =
      frameFields e f (complexPart (pairIEnd f) (extendedHessianEnd isConnection_trivial) v) := by
    rw [frameHessian, frameFields_complexPart, LinearIsometryEquiv.symm_apply_apply]
  rw [LinearMap.add_apply, LinearMap.smul_apply, deformIncrement, LinearMap.sub_apply,
    LinearMap.add_apply, LinearMap.add_apply, LinearMap.sub_apply, hH, hcH,
    complexPart_movedEndMap, movedEndMap_frameFields, ← frameFields_pairIEnd]
  simp only [← map_sub, ← map_add, ← map_smul]
  refine congrArg _ ?_
  simp only [deformedTerm, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply,
    complexPart_apply, map_sub]
  module

omit [ConnectedSpace M] in
/-- **Small weights are below the gap of a moved end**, switched, or not switched with an
injective Hessian. -/
theorem exists_movingGap_threshold {f : OrientedFrame o} (P : PerturbationFamily f)
    (π : P.Element) {c : Form M} (hc : IsConnection c) {σ : ℝ}
    (hσ : σ = 1 ∨ σ = 0 ∧ Function.Injective (hessianEnd P π hc)) :
    ∃ g > 0, ∀ d ∈ Ioc (0 : ℝ) g, ∀ (G : ℝ → OrientedFrame o) (t : ℝ), G t = f →
      ∀ X : Completion (PairFields e) →L[ℝ] Completion (PairFields e),
        IsMovedEndTerm e P π hc σ X →
          IsEndGap toCompletion (movingHessian e G t)
            (X - d • ContinuousLinearMap.id ℝ (Completion (PairFields e))) d := by
  obtain ⟨g, hg, hgap⟩ := exists_gap_threshold P π isConnection_trivial hc hσ
  obtain ⟨Bf, hBf⟩ := exists_deformedTerm_extension P π isConnection_trivial hc σ
  refine ⟨g, hg, fun d hd G t hG X hX => ?_⟩
  have h := isEndGap_movingHessian e f isConnection_trivial hG (hgap d hd Bf hBf)
  rw [movedTerm_trivial] at h
  refine (congrArg (fun Y => IsEndGap toCompletion (movingHessian e G t) Y d) ?_).mp h
  refine ContinuousLinearMap.coeFn_injective (eq_of_forall_coe (ContinuousLinearMap.continuous _)
    (ContinuousLinearMap.continuous _) fun u => ?_)
  obtain ⟨v, rfl⟩ := (frameFields e f).surjective u
  rw [completionConj_apply, ← completionCongr_coe, LinearIsometryEquiv.symm_apply_apply,
    sub_apply, sub_apply, hBf, smul_apply, smul_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.id_apply, completionCongr_coe, hX, deformed_moved_eq, map_sub, map_smul,
    completionCongr_coe, completionCongr_coe]

variable {e' : OrientedFrame o} {P : PerturbationFamily e} {π : P.Element}
  {P' : PerturbationFamily e'} {π' : P'.Element} (H : Homotopy P π P' π') {A : ℝ → Form M}

omit [ConnectedSpace M] in
/-- **The operators of interpolating data with a parameter are moving equations.** -/
theorem isMovingOperator_homotopyPathOperator (hA : ∀ t, IsConnection (A t)) (s : ℝ → ℝ) :
    IsMovingOperator e H.frame (deformedMovingTerm e H.frame (fun t => homotopyTerm H t (hA t)) s)
      (pathOperator (fun t => H.operatorAt t (A t)) s) := by
  refine isMovingOperator_pathOperator ?_ ?_ s
  · rw [show pathOperator (fun t => H.operatorAt t (A t)) (fun _ => 0) = H.linearizedOperator A
      from funext fun u => funext fun t => by
        simp [pathOperator, deformedOperator, Homotopy.linearizedOperator, sub_eq_add_neg]]
    exact isMovingOperator_linearizedOperator H hA
  · rw [deformedMovingTerm_one]
    exact isMovingOperator_complexOperator H hA

variable {α β : Form M}

omit [ConnectedSpace M] in
/-- An extension of the moved deformed term of an end. -/
theorem exists_movedEnd_extension {f : OrientedFrame o} (P : PerturbationFamily f) (π : P.Element)
    {c : Form M} (hc : IsConnection c) (σ : ℝ) :
    ∃ X : Completion (PairFields e) →L[ℝ] Completion (PairFields e),
      IsMovedEndTerm e P π hc σ X := by
  obtain ⟨Y, hY⟩ := exists_deformedTerm_extension P π isConnection_trivial hc σ
  refine ⟨completionConj e f Y, fun u => ?_⟩
  obtain ⟨v, rfl⟩ := (frameFields e f).surjective u
  rw [completionConj_apply, ← completionCongr_coe, LinearIsometryEquiv.symm_apply_apply, hY,
    completionCongr_coe, deformed_moved_eq]

omit [ConnectedSpace M] in
/-- The moved term of an end on fields. -/
theorem movedTerm_endTerm_coe {f : OrientedFrame o} (P : PerturbationFamily f) (π : P.Element)
    {c : Form M} (hc : IsConnection c) (u : PairFields e) :
    movedTerm e f isConnection_trivial (endTerm P π hc) u =
      (movedEndMap e P π hc u : Completion (PairFields e)) := by
  obtain ⟨v, rfl⟩ := (frameFields e f).surjective u
  rw [movedTerm_trivial, completionConj_apply, ← completionCongr_coe,
    LinearIsometryEquiv.symm_apply_apply, endTerm_coe, completionCongr_coe,
    movedEndMap_frameFields]

omit [ConnectedSpace M] in
/-- In its own frame the moved term of an end is the term. -/
theorem endTerm_coe_eq_movedEndMap {c : Form M} (hc : IsConnection c) (u : PairFields e) :
    endTerm P π hc u = (movedEndMap e P π hc u : Completion (PairFields e)) := by
  conv_rhs => rw [← frameFields_self e u, movedEndMap_frameFields, frameFields_self]
  rw [endTerm_coe]

/-- **The reading of interpolating data along a path with ends**: the lift of the term and its
exponential limits, the moved deformed terms of the ends. -/
theorem exists_homotopyReadTerm (hend : IsEndPath e α β A) (hα : IsConnection α)
    (hβ : IsConnection β) {s : ℝ → ℝ} (hs : ∀ j, IsBddSmooth j s) {N sm sp : ℝ}
    (hsm : ∀ t, t ≤ -N → s t = sm) (hsp : ∀ t, N ≤ t → s t = sp) (hsmI : sm ∈ Icc (0 : ℝ) 1)
    (hspI : sp ∈ Icc (0 : ℝ) 1) (d : ℝ) {n : ℕ} (hn : 2 ≤ n) :
    ∃ (B B' : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e)))
      (Bm Bp : Completion (PairFields e) →L[ℝ] Completion (PairFields e)) (C κ : ℝ), 0 < κ ∧
      IsZeroOrderPath isConnection_trivial
        (deformedMovingTerm e H.frame (fun t => homotopyTerm H t (hend.1 t)) s) B ∧
      (∀ t x, ((solvableOperator_extendedHessianEnd (e := e) isConnection_trivial).inclusion ^ n)
          (B' t x) = (B t - d • ContinuousLinearMap.id ℝ (Completion (PairFields e)))
        (((solvableOperator_extendedHessianEnd (e := e) isConnection_trivial).inclusion ^ n) x)) ∧
      IsMovingDeformedTerm e n d H.frame (fun t => homotopyTerm H t (hend.1 t)) s B' ∧
      IsMovedEndTerm e P π hα sm Bm ∧ IsMovedEndTerm e P' π' hβ sp Bp ∧
      (∀ t, t ≤ 0 → ‖B t - Bm‖ ≤ C * Real.exp (κ * t)) ∧
      ∀ t, 0 ≤ t → ‖B t - Bp‖ ≤ C * Real.exp (-κ * t) := by
  obtain ⟨B₀, C, κ, hκ, hK, hm, hp, -, -⟩ := exists_homotopyPath_of_ends H α β hend.1 hend.2.1
    hend.2.2.1 hend.2.2.2 hα hβ
  obtain ⟨B, B', hB, hrel, hterm, hnear⟩ := exists_movingReadTerm H.smooth_frame (a := 1)
    (fun t ht => by rw [H.frame_left t (by linarith), H.frame_left (-1) (by norm_num)])
    (fun t ht => by rw [H.frame_right t ht, H.frame_right 1 le_rfl]) hK hs d hn
  obtain ⟨Xm, hXm⟩ := exists_movedEnd_extension (e := e) P π hα sm
  obtain ⟨Xp, hXp⟩ := exists_movedEnd_extension (e := e) P' π' hβ sp
  obtain ⟨C', hm', hp'⟩ := exists_exp_rates_of_le B B₀ (N := N) hκ.le hm hp
    (fun t ht ht0 => hnear t (hsm t ht ▸ hsmI) (endTerm_coe_eq_movedEndMap hα)
      fun u => by rw [hXm, hsm t ht, H.frame_left t ht0])
    fun t ht ht1 => hnear t (hsp t ht ▸ hspI) (movedTerm_endTerm_coe P' π' hβ)
      fun u => by rw [hXp, hsp t ht, H.frame_right t ht1]
  exact ⟨B, B', Xm, Xp, C', κ, hκ, hB, hrel, hterm, hXm, hXp, hm', hp'⟩

end FarTopology.InstantonClosed

end
