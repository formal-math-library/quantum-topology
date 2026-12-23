/-
The product cylinder of a closed bifold is good exactly if the bifold is, without perturbation.
-/
import Canon.Lemmas.GaugeAnalysis.ConvexBundles.Good
import Canon.Lemmas.GaugeAnalysis.WebConnection
import Canon.Lemmas.GaugeAnalysis.WebTemporalGauge.Instanton

/-!
# Good product cylinders

A trajectory on a marked bundle is a connection without time component on the pull-back of the
bundle to the product cylinder, with the limits of the trajectory.  Without perturbation it is an
instanton, regular and of index `d` exactly if the trajectory is.  So the bifold is good exactly if
its critical connections are non-degenerate and the product cylinder is good.

## Main definitions

* `GaugeAnalysis.WebTemporalGauge.ofFlow`: the connection of a path of connections.

## Main results

* `GaugeAnalysis.WebTemporalGauge.isInstanton_ofFlow`: trajectories are instantons.
* `GaugeAnalysis.WebTemporalGauge.isGoodUpTo_iff_cobordism`: good bifolds and good cylinders.
-/

open scoped Manifold ContDiff Topology
open Set Filter InstantonWeb InstantonWeb.FlatModel InstantonWeb.CylinderModel

noncomputable section

namespace GaugeAnalysis.WebTemporalGauge

open WebProductCylinder

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {S U w : Set M} {A : BifoldAtlas 3 I M S} {P : BifoldBundle A} {b : ℝ → FrameOneForm A}

/-- The 1-form without time component of a path of 1-forms. -/
abbrev flowForm (b : ℝ → FrameOneForm A) : FrameOneForm (atlas A) :=
  ofPath fun t => ((0 : FrameZeroForm A), b t)

/-- A smooth path of connections is a connection on the pulled-back bundle. -/
theorem isConnection_flowForm (hb : ∀ t, P.IsConnection (b t))
    (hs : ∀ i μ, ContDiffOn ℝ ∞ (fun p : ℝ × Coord 3 => b p.1 i p.2 μ) (univ ×ˢ A.domain i)) :
    (bundle P).IsConnection (flowForm b) := by
  have h : flowForm b = form (b 0) + ofPath fun t => ((0 : FrameZeroForm A), b t - b 0) := by
    rw [show form (b 0) = ofPath fun _ => ((0 : FrameZeroForm A), b 0) from rfl, ← map_add]
    exact congrArg ofPath (funext fun t => by simp)
  rw [h]
  exact isConnection_add (isConnection_form (hb 0)) (isOneForm_ofPath
    (fun t => ⟨(pairForms P).zero_mem.1, isOneForm_sub (hb t) (hb 0)⟩)
    fun i => ⟨contDiffOn_const, fun μ =>
      (hs i μ).sub (((hb 0).1 i μ).comp contDiff_snd.contDiffOn fun p hp => hp.2)⟩)

/-- Its path is the given one. -/
theorem timePath_flowForm (b : ℝ → FrameOneForm A) :
    (fun t => (timePath (flowForm b) t).2) = b := by
  rw [timePath_ofPath]

/-- It has no time component and is one over all windows. -/
theorem flowForm_window (b : ℝ → FrameOneForm A) (q : (atlas A).Index) (z : Coord 4)
    (hz : z ∈ (atlas A).domain q) :
    flowForm b q z 0 = 0 ∧ flowForm b q z = flowForm b (none, q.2) z := by
  have h := ofPath_apply (fun t => ((0 : FrameZeroForm A), b t)) hz.1
  have h' := ofPath_apply (fun t => ((0 : FrameZeroForm A), b t)) (q := (none, q.2)) (z := z)
    trivial
  refine ⟨h.1, funext fun μ => ?_⟩
  cases μ using Fin.cases with
  | zero => exact h.1.trans h'.1.symm
  | succ k => exact (h.2 k).trans (h'.2 k).symm

/-- A connection in the frame of identities is itself. -/
theorem gaugeForm_one {Q : BifoldBundle (atlas A)} {C : FrameOneForm (atlas A)}
    (hC : Q.IsConnection C) : gaugeForm (fun _ _ => 1) C = C := by
  funext q z μ
  by_cases hz : z ∈ (atlas A).domain q
  · rw [gaugeForm_apply hz]
    simp [pderiv]
  · exact (if_neg hz).trans (congrFun (hC.2.1 q z hz) μ).symm

/-- The curvature of a smooth path of connections: the velocity of the path and the curvature of
its values. -/
theorem curvature_flowForm (hb : ∀ t, P.IsConnection (b t))
    (hs : ∀ i μ, ContDiffOn ℝ ∞ (fun p : ℝ × Coord 3 => b p.1 i p.2 μ) (univ ×ˢ A.domain i))
    {q : (atlas A).Index} {z : Coord 4} (hz : z ∈ (atlas A).domain q) :
    (∀ k : Fin 3, curvature (flowForm b) q z 0 k.succ =
        deriv (fun s => b s q.2 (spaceProj z) k) (z 0)) ∧
      ∀ a c : Fin 3, curvature (flowForm b) q z a.succ c.succ =
        curvature (b (z 0)) q.2 (spaceProj z) a c := by
  have hC := isConnection_flowForm hb hs
  have hK : IsTemporalFrame P (bundle P) (flowForm b) fun _ _ => 1 :=
    ⟨BifoldConnection.isBundleIso_refl _, fun q z hz => by
      simp [pderiv, (flowForm_window b q z hz).1]⟩
  have hg : gaugePath (fun _ _ => 1) (flowForm b) = b := by
    funext t
    rw [gaugePath, gaugeForm_one hC, timePath_ofPath]
  have h := curvature_gaugeForm hK hC hz
  simp only [hg, one_mul, star_one, mul_one] at h
  exact h

variable {g : BifoldMetric A} {c : MarkedConnection A U w} {α : FrameOneForm A}

/-- The marked connection on the product of a smooth path of connections. -/
def ofFlow (c : MarkedConnection A U w) (hb : ∀ t, c.bundle.IsConnection (b t))
    (hs : ∀ i μ, ContDiffOn ℝ ∞ (fun p : ℝ × Coord 3 => b p.1 i p.2 μ) (univ ×ˢ A.domain i)) :
    MarkedConnection (atlas A) (univ ×ˢ U) (univ ×ˢ w) where
  bundle := bundle c.bundle
  form := flowForm b
  isConnection := isConnection_flowForm hb hs
  spin := spin c.spin
  isMarking := isMarking_spin c.isMarking

/-- The marked bundle of `c` with another connection. -/
def withForm (c : MarkedConnection A U w) (hα : c.bundle.IsConnection α) :
    MarkedConnection A U w where
  __ := c
  form := α
  isConnection := hα

/-- It tends to the limits of the path. -/
theorem isAsymptotic_ofFlow (hb : ∀ t, c.bundle.IsConnection (b t))
    (hs : ∀ i μ, ContDiffOn ℝ ∞ (fun p : ℝ × Coord 3 => b p.1 i p.2 μ) (univ ×ˢ A.domain i))
    (hα : c.bundle.IsConnection α) (o : Option Bool) {T : Set ℝ} (hT : T ⊆ window o)
    (h : IsExpSmall T fun t => ((0 : FrameZeroForm A), b t - α)) :
    (productEnd g o).IsAsymptotic (ofFlow c hb hs) (withForm c hα) T := by
  obtain ⟨h1, h2, h3, -⟩ := isAsymptotic_marked (g := g) (c := c) o hT
  refine ⟨h1, h2, h3, isExpSmall_congr (isOpen_window o) hT (fun t ht i x hx => ?_) h⟩
  obtain ⟨e0, es⟩ := ofPath_apply (fun t => ((0 : FrameZeroForm A), b t)) (q := (o, i))
    (z := joinTime t x) ht
  simp only [joinTime_time, spaceProj_joinTime] at e0 es
  exact ⟨((congrArg (· - (0 : End3)) e0).trans (sub_self _)).symm,
    fun μ => (congrArg (· - α i x μ) (es μ)).symm⟩

/-- A trajectory is anti-self-dual on the product, without perturbation. -/
theorem selfDualPart_flowForm {L : SpinLift P (U \ (S ∪ w))} {β : FrameOneForm A}
    (hb : IsFlowLine g (noPerturbation A U w) L α β b) {q : (atlas A).Index} {z : Coord 4}
    (hz : z ∈ (atlas A).domain q) (μ ν : Fin 4) :
    selfDualPart (metric g) (curvature (flowForm b)) q z μ ν = 0 := by
  have hanti : ∀ μ ν, curvature (flowForm b) q z ν μ = -curvature (flowForm b) q z μ ν :=
    fun μ ν => by
      simp only [curvature]
      abel
  have hG := g.posDef_gram q.2 _ hz.2
  obtain ⟨ha, hs⟩ := selfDualPart_spec (g := metric g) (i := q) (z := z) rfl hG.1 hG.det_pos hanti
  refine selfDual_ext (g := metric g) (i := q) (z := z) (β' := 0) rfl hG.1 ha
    (fun μ ν => by simp) hs
    (fun μ ν => by simp [-smul_zero, selfDualPart, starFour, smul_zero_end]) (fun k => ?_) μ ν
  obtain ⟨c0, cs⟩ := curvature_flowForm hb.1 hb.2.1 hz
  have h := hb.2.2.1 (z 0) q.2 k _ hz.2
  rw [vectorField, gradient_nil_eq, add_zero] at h
  rw [selfDualPart, starFour_time (g := metric g) (i := q) (z := z) rfl hanti]
  simp only [c0, cs]
  exact (congrArg (fun a : End3 => (2 : ℝ)⁻¹ • a) h).trans (smul_zero_end _)

/-- It solves the equation on an end. -/
theorem solvesEquation_ofFlow {β : FrameOneForm A}
    (hb : IsFlowLine g (noPerturbation A U w) c.spin α β b) (o : Option Bool) (dist : ℝ → ℝ)
    (c' : MarkedConnection A U w) :
    (productEnd g o).SolvesEquation (noPerturbation A U w) (endPerturbation A U w) dist
      (ofFlow c hb.1 hb.2.1) c' := by
  intro i t ht x hx μ
  have hz : joinTime t x ∈ (atlas A).domain (o, i) := ⟨ht, (spaceProj_joinTime t x).symm ▸ hx⟩
  have hsl : (productEnd g o).slice (flowForm b) t = b t := funext fun i => funext₂ fun x k => by
    have h := (ofPath_apply (fun t => ((0 : FrameZeroForm A), b t)) (q := (o, i))
      (z := joinTime t x) ht).2 k
    simp only [joinTime_time, spaceProj_joinTime] at h
    exact h
  have h0 := (curvature_flowForm hb.1 hb.2.1 hz).1 μ
  simp only [joinTime_time, spaceProj_joinTime] at h0
  change curvature (flowForm b) (o, i) (joinTime t x) 0 μ.succ +
      starTwo g (curvature ((productEnd g o).slice (flowForm b) t)) i x μ +
        (endPerturbation A U w).term g (noPerturbation A U w) c'.spin (dist t)
          ((productEnd g o).slice (flowForm b) t) i x μ = 0
  rw [hsl, h0]
  have h := hb.2.2.1 t i μ x hx
  simpa [-smul_zero, vectorField, EndPerturbation.term, endPerturbation, gradient_nil_eq,
    smul_zero_end] using h

variable (hA : A.IsOriented) {hD : ∀ i, Convex ℝ (A.domain i)}

/-- **Trajectories are instantons** of the product cylinder, without perturbation. -/
theorem isInstanton_ofFlow {β : FrameOneForm A}
    (hc : c.form ∈ criticalForms g (noPerturbation A U w) c.spin)
    (hβ : β ∈ criticalForms g (noPerturbation A U w) c.spin)
    (hb : IsFlowLine g (noPerturbation A U w) c.spin c.form β b) :
    (cobordism hA hD g (noPerturbation A U w)).IsInstanton
      (ofFlow c hb.1 hb.2.1, c, withForm c hβ.1) :=
  ⟨hc, hβ, isAsymptotic_ofFlow hb.1 hb.2.1 c.isConnection (some false) (farTimes_subset false)
      (isExpSmall_mono (fun t (ht : t ≤ -1) => show t ≤ 0 by linarith) hb.2.2.2.1),
    isAsymptotic_ofFlow hb.1 hb.2.1 hβ.1 (some true) (farTimes_subset true)
      (isExpSmall_mono (fun t (ht : 2 ≤ t) => show 0 ≤ t by linarith) hb.2.2.2.2),
    fun q z hz _ μ ν => selfDualPart_flowForm hb hz μ ν, solvesEquation_ofFlow hb _ _ _,
    solvesEquation_ofFlow hb _ _ _⟩

/-- **Good cylinders are good perturbations:** a closed oriented bifold without perturbation is
good up to `k` exactly if its critical connections are non-degenerate and the product cylinder is
good up to `k`. -/
theorem isGoodUpTo_iff_cobordism [CompactSpace M] [T2Space M] [FiniteDimensional ℝ E]
    [IsManifold I ∞ M] {k : ℤ} :
    IsGoodUpTo g (noPerturbation A U w) k ↔
      (∀ c : MarkedConnection A U w, c.form ∈ criticalForms g (noPerturbation A U w) c.spin →
        IsNondegenerate g (noPerturbation A U w) c.spin c.form) ∧
      (cobordism hA hD g (noPerturbation A U w)).IsGoodUpTo k := by
  refine ⟨fun h => ⟨fun c hc => (Supplements.isGoodOver h c hc).1, isGoodUpTo_cobordism h⟩,
    fun ⟨h1, h2⟩ => (Supplements.isGoodUpTo_iff_isGoodOver hA hD).2 fun c hc =>
      ⟨h1 c hc, fun β hβ b hb d hd hi => ?_⟩⟩
  have hT := isInstanton_ofFlow hA (hD := hD) hc hβ hb
  have hr := (pathIso hA (g := g) (flowForm_window b) c.spin).onto_iff
  have hd' := (pathIso hA (g := g) (flowForm_window b) c.spin).hasRelationIndex_iff (d := d)
  rw [timePath_flowForm] at hr hd'
  exact hr.1 ((isRegular_nil_iff hA).1 (h2 _ hT d hd ((hasIndex_nil_iff hA).2
    ⟨⟨hT.1, hT.2.1, hT.2.2.1, hT.2.2.2.1⟩, hd'.2 (hasIndex_path_iff.1 hi)⟩)))

end GaugeAnalysis.WebTemporalGauge

end
