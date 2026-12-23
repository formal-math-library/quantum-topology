/-
Solutions of a Sobolev class over a cobordism are instantons up to gauge transformations.
-/
import Canon.Lemmas.TopologicalTheories.Excision.SobolevUniform
import Canon.Lemmas.FurtherProofs.Excision.EqualLimits
import Canon.Lemmas.FurtherProofs.Excision.LimitImages
import Canon.Lemmas.FurtherProofs.Excision.NearSolutions
import Canon.Lemmas.FurtherProofs.Excision.SobolevGauge
import Canon.Lemmas.FurtherProofs.Excision.SobolevReadings
import Canon.Lemmas.FurtherProofs.Orbifold.Slice.RoughLimit
import Canon.Lemmas.FurtherProofs.Orbifold.Slice.WeakComposites

/-!
# Solutions of a Sobolev class over a cobordism

The moduli spaces of singular instanton homology consist of the solutions of the perturbed equation
of anti-self-duality in a space of connections `A₀ + L²_k`, up to gauge transformations of
determinant one.  Between critical points each of these solutions has a smooth transform which tends
exponentially to its limits.  So they are the instantons of the cobordism.

## Main results

* `FarTopology.Excision.CobordismData.IsSobolevSolution.exists_carries_isInstanton`: solutions of
  class `L²_k` are instantons up to gauge transformations.
* `FarTopology.Excision.CobordismData.IsInstanton.isSobolevSolution`: instantons are solutions.
* `FarTopology.Excision.CobordismData.IsInstanton.exists_isSobolevSolution`: a connection `A₀` which
  is constant on the ends.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter MeasureTheory InstantonWeb
open FarTopology.Excision.ParallelFrame (conjTurn)
open FurtherProofs.Orbifold FurtherProofs.Orbifold.Official

noncomputable section

namespace FarTopology.Excision.CobordismData

variable {X X' : TwistedLink} {φ : AddSubgroup (signClasses X.Y)}
  {φ' : AddSubgroup (signClasses X'.Y)} {W : Type} [TopologicalSpace W]
  [ChartedSpace (EuclideanSpace ℝ (Fin 4)) W] [T2Space W] [IsManifold (𝓡 4) ∞ W]
  {a : TwistedFloerData X φ} {b : TwistedFloerData X' φ'} {left : ℝ × X.Y → W}
  {right : ℝ × X'.Y → W} {S₄ w₄ : Set W} {φ₄ : AddSubgroup (signClasses W)}
  {E : CobordismData a b left right S₄ w₄ φ₄} [Nonempty X.Y] [Nonempty X'.Y]
  {α : MarkedConnection a.atlas univ X.curve} {β : MarkedConnection b.atlas univ X'.curve}
  {c : MarkedConnection E.atlas univ w₄}
  (hc : Supplements.IsBetween E.leftEnd E.rightEnd α β c) {k : ℕ} (hk : 3 ≤ k)
include hc hk

/-- **Solutions of class `L²_k` are instantons up to gauge transformations**: between critical
points each solution of the equation `F⁺ + V = 0` in the space `c + L²_k` is carried to an instanton
by a gauge transformation of determinant one. -/
theorem IsSobolevSolution.exists_carries_isInstanton
    (hα : α.form ∈ criticalForms a.metric a.perturbation α.spin)
    (hβ : β.form ∈ criticalForms b.metric b.perturbation β.spin)
    (hW : ∀ x : W, ¬IsCompact (connectedComponent x)) {A : FrameOneForm E.atlas}
    (h : E.IsSobolevSolution α β c k A) :
    ∃ (C : {C // c.bundle.IsConnection C}) (q : E.atlas.Index → Coord 4 → ℍ[ℝ]),
      IsGaugeTransformation c.bundle q ∧ Carries (fun i x => conjTurn (q i x)) A C.1 ∧
        E.IsInstanton α β (c.withForm C) := by
  have : SigmaCompactSpace W := (E.bifoldEnds hc.1 hc.2).sigmaCompactSpace
  have : SigmaCompactSpace (Bifold E.atlas) := this
  borelize W
  obtain ⟨S, δ, hδ, m, Q, hS, hQ, hm⟩ := exists_isTermOf_isBetween hc
  have hδ' : 0 ≤ δ := hδ ▸ zero_le_one
  -- approximations by smooth connections
  obtain ⟨ψ, hψ⟩ := h.exists_tendsToInSobolev
  obtain ⟨d, hd⟩ := E.exists_tendsToInSobolev hm (C := ⟨c.form, c.isConnection⟩) hc k
  replace hd : E.TendsToInSobolev c k d (c.form - m.form) := hd
  have hv : E.TendsToInSobolev c k (ψ + d) (A - m.form) := by
    rw [← sub_add_sub_cancel A c.form m.form]
    exact hψ.add hd
  have h0 (n : ℕ) : c.bundle.IsConnection (m.form + (ψ + d) n) :=
    GaugeAnalysis.isConnection_add m.isConnection (hv.1 n).1
  have h1 (i : E.atlas.Index) (K : Set (Coord 4)) (hK : K ⊆ E.atlas.domain i) (hKc : IsCompact K) :
      TendstoUniformlyOn (fun n => (m.form + (ψ + d) n) i) (A i) atTop K := by
    have h2 : TendstoUniformlyOn (fun _ : ℕ => m.form i) (m.form i) atTop K :=
      fun u hu => .of_forall fun _ x _ => refl_mem_uniformity hu
    simpa using! h2.add (hv.2.tendstoUniformlyOn hk (fun n => contDiffOn_of_isOneForm (hv.1 n).1)
      (.compact hK hKc : CovariantNorm.IsPart E.leftEnd E.rightEnd i K))
  -- the left hand side of the equation tends to zero
  have h2 : Tendsto (fun n => eLpNorm (Q.equation (0 + m.read ((ψ + d) n))) 2 m.frame.volume) atTop
      (𝓝 0) := by
    obtain ⟨R, hR, -⟩ := hψ.exists_norm_read_le (m := m) hk hδ'
    obtain ⟨R', -, hR'⟩ := hd.exists_norm_read_le (m := m) hk hδ'
    have h3 (n : ℕ) : c.form + ψ n + (d n - (c.form - m.form)) = m.form + (ψ + d) n := by
      rw [Pi.add_apply]
      abel
    have h4 (n : ℕ) (x : Bifold E.atlas) :
        ‖m.read (c.form + ψ n - m.form) x‖ ≤ (R' + R : NNReal) := by
      rw [add_sub_right_comm]
      exact (congrArg norm (congrFun (map_add m.readMap _ _) x)).trans_le
        (norm_add_le_of_le (hR' x) (hR n x))
    have h5 := (tendsto_equation_iff hδ hQ h0).2 fun i D hD => by
      simpa only [h3] using hd.tendsto_leftSide hk hδ hQ
        (GaugeAnalysis.isOneForm_sub c.isConnection m.isConnection)
          (fun n => GaugeAnalysis.isConnection_add c.isConnection (hψ.1 n).1) h4
            (fun i D => h.tendsto_leftSide hψ i D) hD
    simpa only [add_sub_cancel_left, zero_add] using h5
  -- the critical connections at the ends
  have hY := isCritical_zero hS hα hβ
  have hr (e) : (S e).IsRegular := by
    borelize X.Y X'.Y
    rcases e with e | e
    exacts [isRegular (hS (.inl e)) a.isGood, isRegular (hS (.inr e)) b.isGood]
  have h3 (x : Bifold E.atlas) (hx : 1 < m.ends.time x) : Q.equation 0 x = 0 := by
    obtain ⟨e, p, hp, rfl⟩ := m.ends.isEndSystem.exists_map_eq (one_pos.trans hx)
    rw [m.ends.isEndSystem.apply_map e p hp] at hx
    exact (QuaternionBundle.End.IsConstantAfter.equation_eq_zero (e := m.ends.toEnd e)
      (x := ⟦⟨0, hY e⟩⟧) ⟨⟨0, hY e⟩, rfl, fun _ _ _ => PiLp.ext (Fin.cases rfl fun _ => rfl)⟩
        (hQ.isSliceTermAfter hδ' hS zero_le_one (fun e t ht => endTerm_eq_endGradient
          (by linarith [show 1 + δ + 1 < _ * t from ht])) e) QuaternionBundle.isConnection_zero
            (one_pos.trans hx) hx (one_pos.trans hx)).1
  have h4 (U : Set (Bifold E.atlas)) (hU : IsClopen U) (hne : U.Nonempty) :
      ∃ y ∈ U, 0 < m.ends.time y := by
    by_contra! h5
    obtain ⟨x, hx⟩ := hne
    exact hW x ((m.ends.isEndSystem.isCompact_le 0).of_isClosed_subset isClosed_connectedComponent
      ((hU.connectedComponent_subset hx).trans h5))
  -- the smooth solution
  obtain ⟨A', u, hA', hA'Y, hu⟩ := Q.exists_isSolution_of_tendstoUniformly m.ends
    (B := fun e => ⟨0, hY e⟩) (A₀ := 0) h4
      (fun e f hf hf0 h => (hr e).eq_zero_of_covForm (hY e) ⟨hf, .of_compactSpace f, hf0⟩ h)
      (by simp) ⟨QuaternionBundle.isConnection_zero, 0, fun _ _ _ _ =>
        PiLp.ext (Fin.cases rfl fun _ => rfl)⟩ ⟨1, h3⟩ (fun n => m.isConnection_read (hv.1 n).1)
          hv.hasCompactSupport_read (hv.tendstoUniformly_read hk hδ')
            (hv.tendsto_orderSize hδ' (by omega)) h2
  obtain ⟨u', hu', C, hC, hCi⟩ := exists_isInstanton_of_mem_near hS hδ' hδ.le hQ hA' (fun _ => rfl)
    hA'Y
  rw [zero_add] at hu
  obtain ⟨q, hq, hqC⟩ := m.exists_isGaugeTransformation C.2 h0 h1
    (hu.trans (hC ▸ QuaternionBundle.isWeakGauge_gaugeTransform hu'))
  exact ⟨C, q, hq, hqC, hCi⟩

/-- **Instantons are solutions of class `L²_k`.** -/
theorem IsInstanton.isSobolevSolution {C : {C // c.bundle.IsConnection C}}
    (h : E.IsInstanton α β (c.withForm C)) : E.IsSobolevSolution α β c k C.1 := by
  have : SigmaCompactSpace W := (E.bifoldEnds hc.1 hc.2).sigmaCompactSpace
  borelize W
  obtain ⟨S, δ, hδ, m, Q, -, hQ, hm⟩ := exists_isTermOf_isBetween hc
  have hC : Supplements.IsBetween E.leftEnd E.rightEnd α β (c.withForm C) := ⟨h.1, h.2.1⟩
  refine ⟨E.exists_tendsToInSobolev hc hC k, fun {ψ} hψ i D hD => ?_⟩
  obtain ⟨d, hd⟩ := E.exists_tendsToInSobolev hm hC k
  obtain ⟨R, -, hR⟩ := TendsToInSobolev.exists_norm_read_le (c := c) (m := m) hd hk
    (hδ ▸ zero_le_one)
  have h1 (n : ℕ) : C.1 + (ψ n - (C.1 - c.form)) = c.form + ψ n := by abel
  have h2 : E.perturb α β (c.withForm C) C.1 = E.perturb α β c C.1 := by
    rw [perturb, perturb, if_pos hc, if_pos hC]
    rfl
  have h3 (i D) (hD : CovariantNorm.IsPart E.leftEnd E.rightEnd i D) :
      Tendsto (fun _ : ℕ => normSq 0 0 D (E.leftSide α β c C.1 i)) atTop (𝓝 0) := by
    have h4 : ∀ z ∈ D, ‖E.leftSide α β c C.1 i z‖ₑ ^ 2 = 0 := fun z hz => by
      have h5 : E.leftSide α β c C.1 i z = 0 := by
        funext μ ν
        rw [leftSide, ← h2]
        exact h.2.2 i z (hD.subset hz) μ ν
      rw [h5, enorm_eq_nnnorm, nnnorm_zero, ENNReal.coe_zero, zero_pow two_ne_zero]
    rw [CovariantNorm.normSq_zero_zero, setLIntegral_congr_fun hD.measurableSet h4]
    simp
  simpa only [h1] using hψ.tendsto_leftSide hk hδ hQ (GaugeAnalysis.isOneForm_sub C.2 c.isConnection)
    (fun _ => C.2) (fun _ => hR) h3 hD

omit hc hk in
/-- **Each instanton is a solution of class `L²_k`** with respect to a connection that is constant
on the ends. -/
theorem IsInstanton.exists_isSobolevSolution (h : E.IsInstanton α β c) :
    ∃ B : {B // c.bundle.IsConnection B},
      (∀ t < -2, E.leftEnd.oneFormPath B.1 t = (0, α.form)) ∧
        (∀ t > 2, E.rightEnd.oneFormPath B.1 t = (0, β.form)) ∧
          ∀ k ≥ 3, E.IsSobolevSolution α β (c.withForm B) k c.form := by
  have : SigmaCompactSpace W := (E.bifoldEnds h.1 h.2.1).sigmaCompactSpace
  borelize W
  obtain ⟨S, δ, rfl, m, -, -, -, hm⟩ := exists_isTermOf_isBetween ⟨h.1, h.2.1⟩
  refine ⟨⟨m.form, m.isConnection⟩, fun t ht => ?_, fun t ht => ?_, fun k hk =>
    IsInstanton.isSobolevSolution hm hk (C := ⟨c.form, c.isConnection⟩) h⟩
  · obtain ⟨h1, h2⟩ := m.isConstantAfter (.inl 0) t (show (1 : ℝ) + 1 < -1 * t by linarith)
    exact Prod.ext h1 h2
  · obtain ⟨h1, h2⟩ := m.isConstantAfter (.inr 0) t (show (1 : ℝ) + 1 < 1 * t by linarith)
    exact Prod.ext h1 h2

end FarTopology.Excision.CobordismData
