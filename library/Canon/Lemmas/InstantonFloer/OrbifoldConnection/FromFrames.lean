/-
Every bifold bundle with a connection in the sense of orbifold frames comes from a bundle with
connection over the regular part.
-/
import Canon.Lemmas.InstantonFloer.OrbifoldConnection.Bifold
import Canon.Lemmas.InstantonFloer.OrbifoldConnection.Sections
import Canon.Lemmas.FurtherTheorems.DottedFoams.LoopTrace

/-!
# Bifold connections from frames

A bifold bundle with a connection on it, given by changes of frames and components, defines a bundle
with connection on the regular part, and this is a bifold connection.

## Main definitions

* `InstantonWeb.SO3Connection.ofFrames`: the bundle with connection.

## Main results

* `InstantonWeb.SO3Connection.isFramed_ofFrames`: it has the given changes of frames and components.
* `InstantonWeb.SO3Connection.IsFramed.isBifoldConnection`: a bundle with connection that has frames
  is a bifold connection.
-/

open scoped Manifold ContDiff Topology
open Bundle Set TopologicalSpace GaugeAnalysis.Marking FurtherTheorems.DottedFoams

noncomputable section

namespace InstantonWeb.SO3Connection

section Action

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {S : Set M} {A : BifoldAtlas n I M S}
  {P : BifoldBundle A} {B : FrameOneForm A} {hB : P.IsConnection B}
  {V : SO3Connection I A.regularPart}
  {Ψ : ∀ i (x : A.freePart i), EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] V.Fibre (A.regularChart i x)}

/-- In frames the action of the local group on the extension is given by the extension of the
changes of frames. -/
theorem IsFramed.isAction (h : V.IsFramed hB Ψ) {i : A.Index} {s : Fin n → ℤˣ}
    (hs : s ∈ signGroup (A.axes i)) {k : Coord n → End3} (hk : ContinuousOn k (A.domain i))
    (hkP : ∀ r ∈ A.domain i, IsFree (A.axes i) r → k r = P.transition i i r (signAct s r)) :
    V.IsAction (W := chartProduct (A.chartDomain i) (B i) (hB.1 i) (hB.2.2.1 i)) (Ψ i) hs
      fun x => k x where
  continuous := by
    have h1 : Continuous fun z : A.chartDomain i × EuclideanSpace ℝ (Fin 3) =>
        (A.domainTurn hs z.1, k z.1 z.2) :=
      (Continuous.subtype_mk ((GaugeAnalysis.continuous_signAct s).comp
        (continuous_subtype_val.comp continuous_fst)) _).prodMk
        ((hk.comp_continuous (continuous_subtype_val.comp continuous_fst)
          fun z => z.1.2).clm_apply continuous_snd)
    exact (Trivial.homeomorphProd _ (EuclideanSpace ℝ (Fin 3))).symm.continuous.comp
      (h1.comp (Trivial.homeomorphProd _ (EuclideanSpace ℝ (Fin 3))).continuous)
  apply_eq x w := by
    have h1 := h.transition_eq i i x (A.freeTurn hs x)
      ((A.chart_eq_iff i _ x.2.1 _ (A.freeTurn hs x).2.1).2 ⟨s, hs, rfl⟩) w
    exact (congrArg (fun a : End3 =>
      TotalSpace.mk' (EuclideanSpace ℝ (Fin 3)) (A.regularChart i (A.freeTurn hs x))
      (Ψ i (A.freeTurn hs x) (a w))) (hkP x x.2.1 x.2.2)).trans h1

/-- A bundle with connection that has frames is a bifold connection. -/
theorem IsFramed.isBifoldConnection (h : V.IsFramed hB Ψ) : V.IsBifoldConnection := by
  intro i
  refine ⟨chartProduct (A.chartDomain i) (B i) (hB.1 i) (hB.2.2.1 i), Ψ i,
    ⟨frameProduct hB i, fun _ => LinearIsometryEquiv.refl ℝ (EuclideanSpace ℝ (Fin 3)),
      ⟨contMDiff_freeInclusion i,
      fun x => ?_, fun x => pullsBackAt_chartProduct_refl (a := A.freeInclusion i) (x := x)
        fun _ => rfl⟩, h.isPullback i⟩, fun x s hs hs1 hst => ?_⟩
  · exact DFunLike.congr_fun (Orientation.map_refl (Fin 3)) standardOrientation
  · obtain ⟨k, hk, hkP⟩ := P.exists_extension i i _ _ (GaugeAnalysis.isLift_signAct i hs)
    refine ⟨fun x => k x, h.isAction hs hk.continuousOn hkP, ?_⟩
    by_contra! hc
    have hsx := (hst s hs).2 (Or.inr rfl)
    refine P.nontrivial_action i x x.2 s hs hs1 hsx (fun t ht h => (hst t ht).1 h) (A.domain i) k
      (A.isOpen_domain i) x.2 hk.continuousOn (fun r hr hf => hkP r hr hf.2)
      (ContinuousLinearMap.ext fun w => ?_)
    exact congrArg (fun z : TotalSpace (EuclideanSpace ℝ (Fin 3))
      (Bundle.Trivial (A.chartDomain i) (EuclideanSpace ℝ (Fin 3))) =>
        (z.2 : EuclideanSpace ℝ (Fin 3)))
      (hc w)

end Action

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {S : Set M} {A : BifoldAtlas n I M S}

variable (A) in
omit [IsManifold I ∞ M] in
/-- The regular part avoids the singular set. -/
theorem disjoint_regularPart : Disjoint (A.regularPart : Set M) S := disjoint_compl_left

variable (A) in
/-- The bifold structure of the regular part. -/
abbrev regularAtlas : BifoldAtlas n I A.regularPart ∅ :=
  openAtlas A A.regularPart (disjoint_regularPart A)

variable {P : BifoldBundle A} {B : FrameOneForm A} {σ ρ : ChartSection (regularAtlas A)}
  {p : A.regularPart}

/-- The chart of a section. -/
def sectionIndex (σ : ChartSection (regularAtlas A)) : A.Index := Patch.index σ.index

/-- The values of a section are free points. -/
theorem isRegularPoint_section (hσ : p ∈ σ.baseSet) :
    A.IsRegularPoint (sectionIndex σ) (σ.toFun p) :=
  (Patch.mem_dom σ.index _ (σ.mapsTo hσ)).1

/-- They lie over the points. -/
theorem chart_section (hσ : p ∈ σ.baseSet) : A.chart (sectionIndex σ) (σ.toFun p) = p :=
  (Patch.coe_chart σ.index (σ.mapsTo hσ)).symm.trans (congrArg Subtype.val (σ.chart_toFun p hσ))

/-- Frames at the free points of a chart in which the connection has given components. -/
theorem isPullback_frameProduct (hB : P.IsConnection B) {i : A.Index}
    {V : SO3Connection I A.regularPart}
    {Ψ : ∀ x : A.freePart i, EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] V.Fibre (A.regularChart i x)}
    (hΨ : ∀ x, Orientation.map (Fin 3) (Ψ x).toLinearEquiv standardOrientation =
      V.orientation (A.regularChart i x))
    (h : ∀ x, ∃ e : ∀ q, EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] V.Fibre q,
      (∀ u, V.SmoothAt (fun q => e q u) (A.regularChart i x)) ∧
      (∀ᶠ y in 𝓝 x, ∀ u, Ψ y u = e (A.regularChart i y) u) ∧
      ∀ u (v : Coord n), V.cov (fun q => e q u) (A.regularChart i x)
        (mfderiv 𝓘(ℝ, Coord n) I (A.regularChart i) x v) =
          e (A.regularChart i x) (formOf (B i) x v u)) :
    (frameProduct hB i).IsPullback V (A.regularChart i) Ψ := by
  refine ⟨contMDiff_regularChart i, hΨ, fun x => ?_⟩
  obtain ⟨e, he, heΨ, hv⟩ := h x
  have h1 (u : EuclideanSpace ℝ (Fin 3)) :
      (fun y => (Ψ y).symm (e (A.regularChart i y) u)) =ᶠ[𝓝 x] fun _ => u := by
    filter_upwards [heΨ] with y hy
    rw [← hy, LinearIsometryEquiv.symm_apply_apply]
  refine pullsBackAt_product_of_frame
    (hθ := isSmoothForm_formOf (D := A.freePart i) fun μ => (hB.1 i μ).mono fun _ hx => hx.1)
    (hs := fun x v => star_formOf (hB.2.2.1 i) x v) (contMDiff_regularChart _ x) he fun u =>
    ⟨contMDiffAt_const.congr_of_eventuallyEq (h1 u), fun v => ?_⟩
  have h2 := (DFunLike.congr_fun (h1 u).mfderiv_eq v).trans (mvfderiv_const_apply u x v)
  refine Eq.trans (congrArg (Ψ x) ?_) ((heΨ.self_of_nhds _).trans (hv u v).symm)
  exact (congrArg₂ (fun a b : EuclideanSpace ℝ (Fin 3) => a + b) h2
    (congrArg (formOf (B i) x v) (h1 u).self_of_nhds)).trans (zero_add _)

variable [FiniteDimensional ℝ E]

variable (P) in
/-- The vector bundle of a bifold bundle over the regular part. -/
abbrev regularCore : VectorBundleCore ℝ A.regularPart (EuclideanSpace ℝ (Fin 3))
    (ChartSection (regularAtlas A)) :=
  sectionCore (openBundle (disjoint_regularPart A) P)

/-- The forms of a connection in the frames of this bundle. -/
abbrev regularForms (hB : P.IsConnection B) : ChernWeil.FrameForms I (regularCore P) :=
  sectionForms (isConnection_openForm hB)

/-- The bundle with connection over the regular part. -/
def ofFrames (hB : P.IsConnection B) : SO3Connection I A.regularPart :=
  ofFrameForms (regularForms hB) fun σ _ _ =>
    star_formOf ((isConnection_openForm (hO := disjoint_regularPart A) hB).2.2.1 σ.index) _ _

variable (hB : P.IsConnection B) {i j : A.Index}

omit [FiniteDimensional ℝ E] in
/-- The changes of frames from the points of a chart to the values of a section are rotations. -/
theorem isRotation_section (P : BifoldBundle A) (x : A.freePart i)
    (hσ : A.regularChart i x ∈ σ.baseSet) :
    IsRotation (P.transition i (sectionIndex σ) x (σ.toFun (A.regularChart i x))) :=
  P.isRotation _ _ _ _ x.2 (isRegularPoint_section hσ) (chart_section hσ).symm

/-- The frames of the bundle at the free points of the charts. -/
def chartFrame (i : A.Index) (x : A.freePart i) :
    EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] (ofFrames hB).Fibre (A.regularChart i x) :=
  (isRotation_section P x ((regularCore P).mem_baseSet_at (A.regularChart i x))).toIsometry.trans
    (coreFrame (regularCore P) ((regularCore P).indexAt (A.regularChart i x)) _)

/-- The frames in terms of any section. -/
theorem chartFrame_apply (x : A.freePart i) (hσ : A.regularChart i x ∈ σ.baseSet)
    (u : EuclideanSpace ℝ (Fin 3)) :
    chartFrame hB i x u = coreFrame (regularCore P) σ (A.regularChart i x)
      (P.transition i (sectionIndex σ) x (σ.toFun (A.regularChart i x)) u) := by
  have hτ := (regularCore P).mem_baseSet_at (A.regularChart i x)
  refine Eq.trans ?_ (coreFrame_coordChange (Z := regularCore P) hσ hτ _)
  refine congrArg
    (coreFrame (regularCore P) ((regularCore P).indexAt (A.regularChart i x)) _) ?_
  exact congrArg (fun a : End3 => a u) (P.transition_comp _ _ _ _ _ _ x.2
    (isRegularPoint_section hσ) (isRegularPoint_section hτ) (chart_section hσ).symm
    ((chart_section hσ).trans (chart_section hτ).symm)).symm

/-- The frames of different charts. -/
theorem chartFrame_transition (x : A.freePart i) (y : A.freePart j) (h : A.chart i x = A.chart j y)
    (u : EuclideanSpace ℝ (Fin 3)) :
    TotalSpace.mk' (EuclideanSpace ℝ (Fin 3)) (A.regularChart j y)
      (chartFrame hB j y (P.transition i j x y u)) =
      TotalSpace.mk' (EuclideanSpace ℝ (Fin 3)) (A.regularChart i x) (chartFrame hB i x u) := by
  have h1 : A.regularChart j y = A.regularChart i x := Subtype.ext h.symm
  have hτ := (regularCore P).mem_baseSet_at (A.regularChart i x)
  have hτ' : A.regularChart j y ∈ (regularCore P).baseSet
    ((regularCore P).indexAt (A.regularChart i x)) := h1 ▸ hτ
  rw [chartFrame_apply hB x hτ, chartFrame_apply hB y hτ', h1]
  refine congrArg (fun w => TotalSpace.mk' (EuclideanSpace ℝ (Fin 3)) _
    (coreFrame (regularCore P) _ _ w)) ?_
  exact congrArg (fun a : End3 => a u) (P.transition_comp _ _ _ _ _ _ x.2 y.2
    (isRegularPoint_section hτ) h (h.symm.trans (chart_section hτ).symm))

/-- Through each free point of a chart there is a section inverse to the chart. -/
theorem exists_section (x : A.freePart i) : ∃ σ : ChartSection (regularAtlas A),
    sectionIndex σ = i ∧ (x : Coord n) ∈ Patch.dom σ.index ∧
      ∀ᶠ y : A.freePart i in 𝓝 x, A.regularChart i y ∈ σ.baseSet ∧
        σ.toFun (A.regularChart i y) = y := by
  obtain ⟨c, hc, hxc, -⟩ := exists_patch (O := A.regularPart) x.2 (A.regularChart i x).2
    Filter.univ_mem
  obtain ⟨σ, rfl, -, -, W, hW, -, hW'⟩ := exists_injOn_chartSection (A := regularAtlas A) c hxc
  refine ⟨σ, hc, hxc, ?_⟩
  filter_upwards [continuous_subtype_val.continuousAt.preimage_mem_nhds
    (Filter.inter_mem hW ((Patch.isOpen_dom σ.index).mem_nhds hxc))] with y hy
  have h : A.regularChart i y = (regularAtlas A).chart σ.index y :=
    Subtype.ext ((Patch.coe_chart σ.index hy.2).trans (by rw [hc]; rfl)).symm
  rw [h]
  exact hW' y hy.1

/-- The form in a section which is inverse to a chart. -/
theorem form_regularChart {x : A.freePart (sectionIndex σ)} (hx : (x : Coord n) ∈ Patch.dom σ.index)
    (hσ : ∀ᶠ y : A.freePart (sectionIndex σ) in 𝓝 x,
      A.regularChart (sectionIndex σ) y ∈ σ.baseSet ∧
        σ.toFun (A.regularChart (sectionIndex σ) y) = y) (v : Coord n) :
    (regularForms hB).form σ (A.regularChart (sectionIndex σ) x)
      (mfderiv 𝓘(ℝ, Coord n) I (A.regularChart (sectionIndex σ)) x v) =
        formOf (B (sectionIndex σ)) x v := by
  have h0 : (fun y => σ.toFun (A.regularChart (sectionIndex σ) y)) =ᶠ[𝓝 x] Subtype.val :=
    hσ.mono fun y hy => hy.2
  have h1 : mfderiv I 𝓘(ℝ, Coord n) σ.toFun (A.regularChart (sectionIndex σ) x)
      (mfderiv 𝓘(ℝ, Coord n) I (A.regularChart (sectionIndex σ)) x v) = v :=
    (mfderiv_comp_apply' (σ.contMDiffOn_toFun.contMDiffAt
      (σ.isOpen_baseSet.mem_nhds hσ.self_of_nhds.1))
        (contMDiff_regularChart (sectionIndex σ) x) v).symm.trans
      ((DFunLike.congr_fun h0.mfderiv_eq v).trans
        (DFunLike.congr_fun (Manifold.mfderiv_opens_subtype_val (I := 𝓘(ℝ, Coord n)) _ x) v))
  refine (congrArg₂ (fun y => formOf (openForm (disjoint_regularPart A) B σ.index) y)
    hσ.self_of_nhds.2 h1).trans ?_
  rw [formOf_apply, formOf_apply]
  exact Finset.sum_congr rfl fun μ _ => congrArg (v μ • ·) (congrFun (openForm_apply hx) μ)

/-- Near each free point of a chart there is a smooth frame in which the connection has the given
components. -/
theorem exists_frame_ofFrames (x : A.freePart i) :
    ∃ e : ∀ q, EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] (ofFrames hB).Fibre q,
      (∀ u, (ofFrames hB).SmoothAt (fun q => e q u) (A.regularChart i x)) ∧
      (∀ᶠ y in 𝓝 x, ∀ u, chartFrame hB i y u = e (A.regularChart i y) u) ∧
      ∀ u (v : Coord n), (ofFrames hB).cov (fun q => e q u) (A.regularChart i x)
        (mfderiv 𝓘(ℝ, Coord n) I (A.regularChart i) x v) =
          e (A.regularChart i x) (formOf (B i) x v u) := by
  obtain ⟨σ, rfl, hxσ, hσ⟩ := exists_section x
  refine ⟨coreFrame (regularCore P) σ,
    contMDiffAt_coreFrame hσ.self_of_nhds.1, ?_, fun u v => ?_⟩
  · filter_upwards [hσ] with y hy u
    refine (chartFrame_apply hB y hy.1 u).trans
      (congrArg (coreFrame (regularCore P) σ (A.regularChart (sectionIndex σ) y)) ?_)
    rw [hy.2, P.transition_self _ _ y.2]
    rfl
  · exact (connection_coreFrame hσ.self_of_nhds.1 u _).trans (congrArg
      (fun a : End3 => coreFrame (regularCore P) σ (A.regularChart (sectionIndex σ) x) (a u))
      (form_regularChart hB hxσ hσ v))

/-- The frames are positive. -/
theorem map_chartFrame (x : A.freePart i) :
    Orientation.map (Fin 3) (chartFrame hB i x).toLinearEquiv standardOrientation =
      (ofFrames hB).orientation (A.regularChart i x) := by
  have hτ := (regularCore P).mem_baseSet_at (A.regularChart i x)
  let T : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] (ofFrames hB).Fibre (A.regularChart i x) :=
    coreFrame (regularCore P) ((regularCore P).indexAt (A.regularChart i x)) _
  have h : Orientation.map (Fin 3) T.toLinearEquiv standardOrientation =
    (ofFrames hB).orientation (A.regularChart i x) := map_coreFrame hτ
  have h1 := map_trans_eq (isRotation_section P x hτ).map_toIsometry h
  unfold chartFrame
  exact h1

/-- The frames at the free points of the charts. -/
theorem isFramed_ofFrames : (ofFrames hB).IsFramed hB (chartFrame hB) where
  isPullback _ := isPullback_frameProduct hB (map_chartFrame hB) (exists_frame_ofFrames hB)
  transition_eq _ _ := chartFrame_transition hB

end InstantonWeb.SO3Connection

end
