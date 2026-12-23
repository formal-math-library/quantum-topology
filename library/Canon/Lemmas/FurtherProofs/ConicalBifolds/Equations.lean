/-
Conical bifolds along smooth surfaces are given by local equations.
-/
import Canon.Lemmas.GaugeAnalysis.WebAtlas.Signs
import Canon.Lemmas.Manifold.LocalDiffeomorphAtInjOn
import Canon.Lemmas.FurtherProofs.ConicalBifolds.DoubleCover
import Canon.Lemmas.FurtherProofs.ConicalBifolds.LocalIso
import Canon.Lemmas.FurtherProofs.Orbifold.Atlas.RootEquation

/-!
# Local equations of conical bifolds

Along a smooth surface a bifold in normal coordinates is a double cover, which is branched along the
surface.  The functions on the manifold which have square roots in the charts are local equations of
the surface.

## Main result

* `FurtherProofs.ConicalBifolds.exists_isEquationSystem`
-/

open scoped Manifold ContDiff Topology
open Set Function Filter InstantonWeb Module

namespace FurtherProofs.ConicalBifolds

open Orbifold

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] {S : Set M} {A : BifoldAtlas n I M S}

section Frame

variable {i : A.Index} {φ q : Coord n → Coord n} {ψ : Coord n → M} (h0 : φ 0 ∈ A.domain i)
  (hφ : IsLocalDiffeomorphAt 𝓘(ℝ, Coord n) 𝓘(ℝ, Coord n) ∞ φ 0)
  (hψ : IsLocalDiffeomorphAt 𝓘(ℝ, Coord n) I ∞ ψ 0)
  (hq : IsSquareAcross {k ∈ A.axes i | φ 0 k = 0} q)
  (e : ∀ᶠ v in 𝓝 0, A.chart i (φ v) = ψ (q v))
include h0 hψ hq e

/-- Normal coordinates of a bifold as a frame. -/
private theorem exists_isFrame :
    ∃ D, IsFrame {k ∈ A.axes i | φ 0 k = 0} q φ hφ.localInverse D := by
  set J : Finset (Fin n) := {k ∈ A.axes i | φ 0 k = 0}
  have hg0 : hφ.localInverse (φ 0) = 0 := hφ.localInverse_left_inv hφ.localInverse_mem_target
  have hgc := hφ.localInverse_contMDiffAt.continuousAt
  have hφg : ∀ᶠ y in 𝓝 (φ 0), φ (hφ.localInverse y) = y := hφ.localInverse_eventuallyEq_right
  have hqt := tendsto_square hq
  have hd := hφ.contMDiffAt.continuousAt.eventually ((A.isOpen_domain i).mem_nhds h0)
  obtain ⟨W, hW, hi⟩ := hψ.exists_injOn
  let D : Coord n ≃L[ℝ] Coord n := hφ.mfderivToContinuousLinearEquiv (by simp)
  have hD : HasFDerivAt φ (D : Coord n →L[ℝ] Coord n) 0 :=
    (hφ.contMDiffAt.mdifferentiableAt (by simp)).hasMFDerivAt.hasFDerivAt
  have hsA {s : Fin n → ℤˣ} (hs : s ∈ signGroup J) : s ∈ signGroup (A.axes i) :=
    ⟨fun k hk => hs.1 k fun h => hk (Finset.mem_filter.1 h).1, hs.2⟩
  have key : ∀ᶠ y in 𝓝 (φ 0), y ∈ A.domain i ∧ q (hφ.localInverse y) ∈ W ∧
      A.chart i y = ψ (q (hφ.localInverse y)) := by
    have h1 := hgc.tendsto
    rw [hg0] at h1
    filter_upwards [(A.isOpen_domain i).mem_nhds h0, hφg, h1.eventually e,
      (hqt.comp h1).eventually hW] with y h2 h3 h4 h5
    rw [h3] at h4
    exact ⟨h2, h5, h4⟩
  refine ⟨D, hq, ?_, hD, .of_local_left_inverse hgc (hg0.symm ▸ hD) hφg, hg0,
    fun k hk => (Finset.mem_filter.1 hk).2, ?_, _, inter_mem (inter_mem e hd) (hqt hW),
    fun v hv v' hv' h => ?_⟩
  · obtain ⟨Ψ, hΨ0, hΨ⟩ := hψ
    filter_upwards [eventually_contMDiffAt_of_isLocalDiffeomorphAt hφ, hd,
      (e.and (hqt (Ψ.open_source.mem_nhds hΨ0))).eventually_nhds] with v h1 h2 h3
    have h4 {u} (h : A.chart i (φ u) = ψ (q u) ∧ q u ∈ Ψ.source) : A.chart i (φ u) = Ψ (q u) :=
      h.1.trans (hΨ h.2)
    have h5 : ContinuousAt (Ψ.symm ∘ A.chart i ∘ φ) v := by
      refine ContinuousAt.comp (Ψ.symm.contMDiffOn.continuousOn.continuousAt
        (Ψ.open_target.mem_nhds ?_)) (ContinuousAt.comp
        ((A.continuousOn_chart i).continuousAt ((A.isOpen_domain i).mem_nhds h2)) h1.continuousAt)
      rw [comp_apply, h4 h3.self_of_nhds]
      exact Ψ.map_source h3.self_of_nhds.2
    refine h5.congr ?_
    filter_upwards [h3] with u h6
    rw [comp_apply, comp_apply, h4 h6]
    exact Ψ.left_inv h6.2
  · refine eventually_all.2 fun s => ?_
    by_cases hs : s ∈ signGroup J
    · have h1 : signAct s (φ 0) = φ 0 := by
        ext k
        by_cases hk : k ∈ J
        · simp [signAct, (Finset.mem_filter.1 hk).2]
        · simp [signAct, hs.1 k hk]
      have h2 := (GaugeAnalysis.contDiff_signAct s).continuous.tendsto (φ 0)
      rw [h1] at h2
      filter_upwards [key, h2.eventually key] with y h3 h4 _
      refine hi h4.2.1 h3.2.1 ?_
      rw [← h4.2.2, ← h3.2.2, eq_comm, A.chart_eq_iff i _ h3.1 _ h4.1]
      exact ⟨s, hsA hs, rfl⟩
    · exact .of_forall fun y h => absurd h hs
  · have h1 := (hv.1.1.trans (congrArg ψ h)).trans hv'.1.1.symm
    obtain ⟨s, -, h2⟩ := (A.chart_eq_iff i _ hv.1.2 _ hv'.1.2).1 h1
    exact ⟨s, h2⟩

end Frame

/-- Near a point on a smooth surface a conical chart is a branched double cover. -/
private theorem exists_isRootAt {p : M} (hp : p ∈ S) (hA : A.IsConicalAt p) {w : M → ℂ}
    (hw : ∀ᶠ y in 𝓝 p, ContMDiffAt I 𝓘(ℝ, ℂ) ∞ w y ∧ (w y = 0 ↔ y ∈ S))
    (hs : Surjective (mfderiv I 𝓘(ℝ, ℂ) w p)) :
    ∃ i, ∃ x ∈ A.domain i, A.chart i x = p ∧ ∃ (f : M → ℂ) (r : Coord n → ℂ), f p = 0 ∧
      (∀ᶠ y in 𝓝 p, ContMDiffAt I 𝓘(ℝ, ℂ) ∞ f y ∧
        Surjective (mfderiv I 𝓘(ℝ, ℂ) f y)) ∧
      ∀ᶠ y in 𝓝 x, IsRootAt 𝓘(ℝ, Coord n) I (A.chart i) f r y := by
  obtain ⟨i, φ, ψ, q, h0, hp0, hφ, hψ, hq, e⟩ := hA
  obtain ⟨D, hF⟩ := exists_isFrame h0 hφ hψ hq e
  set J : Finset (Fin n) := {k ∈ A.axes i | φ 0 k = 0}
  have hψ0 : ψ 0 = p := by rw [← hp0, e.self_of_nhds, square_zero hq]
  have hJ : 1 < J.card := by
    have h1 : ¬ IsFree (A.axes i) (φ 0) := (A.chart_mem_iff i _ h0).1 (hp0.symm ▸ hp)
    rw [GaugeAnalysis.WebAtlas.isFree_iff] at h1
    push Not at h1
    obtain ⟨a, ha, b, hb, ha0, hb0, hab⟩ := h1
    exact Finset.one_lt_card.2
      ⟨a, Finset.mem_filter.2 ⟨ha, ha0⟩, b, Finset.mem_filter.2 ⟨hb, hb0⟩, hab⟩
  rw [← hψ0] at hw hs
  have h1 := hw.self_of_nhds.1
  have h2 : ContDiffAt ℝ ∞ (w ∘ ψ) 0 := contMDiffAt_iff_contDiffAt.1 (h1.comp 0 hψ.contMDiffAt)
  have h3 : Surjective (fderiv ℝ (w ∘ ψ) 0) := by
    have h4 := mfderiv_comp 0 (h1.mdifferentiableAt (by simp)) (hψ.mdifferentiableAt (by simp))
    rw [← mfderiv_eq_fderiv, h4]
    exact hs.comp (hψ.mfderivToContinuousLinearEquiv (by simp)).surjective
  have hg := hφ.localInverse_contMDiffAt.continuousAt.tendsto
  rw [hφ.localInverse_left_inv hφ.localInverse_mem_target] at hg
  have h4 : J.card = 2 := by
    refine le_antisymm (hF.card_le_two (h2.of_le (by norm_cast)) hJ ?_ h3
      ((Finset.card_filter_le _ _).trans (A.card_axes i))) hJ
    have h5 := (A.isOpen_domain i).mem_nhds h0
    have h6 := ((A.continuousOn_chart i).continuousAt h5).tendsto
    rw [hp0, ← hψ0] at h6
    filter_upwards [h5, hφ.localInverse_eventuallyEq_right, hg.eventually e, h6.eventually hw]
      with y hy h7 h8 h9 k hk l hl hkl hk0 hl0
    rw [comp_apply, ← h8]
    refine (congrArg (fun z => w (A.chart i z)) h7).trans (h9.2.2 ((A.chart_mem_iff i y hy).2 ?_))
    rw [GaugeAnalysis.WebAtlas.isFree_iff]
    exact fun h => hkl (h k (Finset.mem_filter.1 hk).1 l (Finset.mem_filter.1 hl).1 hk0 hl0)
  obtain ⟨f, r, hf0, hf, hfs, hr⟩ := hF.exists_isRootAt h4
  obtain ⟨Ψ, hΨ0, hΨ⟩ := id hψ
  refine ⟨i, φ 0, h0, hp0, f ∘ Ψ.symm, r ∘ hφ.localInverse, ?_, ?_, ?_⟩
  · rw [← hψ0, hΨ hΨ0]
    exact (congrArg f (Ψ.left_inv hΨ0)).trans hf0
  · have h5 : p ∈ Ψ.target := by
      rw [← hψ0, hΨ hΨ0]
      exact Ψ.map_source hΨ0
    filter_upwards [Ψ.open_target.mem_nhds h5] with y hy
    have h6 := Ψ.symm.isLocalDiffeomorphAt _ _ _ hy
    have h7 := hf.contMDiff.contMDiffAt (x := Ψ.symm y)
    refine ⟨h7.comp y h6.contMDiffAt, ?_⟩
    rw [mfderiv_comp y (h7.mdifferentiableAt (by simp)) (h6.mdifferentiableAt (by simp)),
      mfderiv_eq_fderiv]
    exact (hfs _).comp (h6.mfderivToContinuousLinearEquiv (by simp)).surjective
  · have h5 : ∀ᶠ v in 𝓝 0, IsRootAt 𝓘(ℝ, Coord n) I (A.chart i ∘ φ) (f ∘ Ψ.symm) r v := by
      have h6 := tendsto_square hq
      filter_upwards [hr, e.eventually_nhds,
        (h6.eventually_mem (Ψ.open_source.mem_nhds hΨ0)).eventually_nhds] with v h7 h8 h9
      refine IsRootAt.congr (IsRootAt.postcomp (f := f ∘ Ψ.symm) { h7 with eventually_sq := ?_ }
        ⟨Ψ, h9.self_of_nhds, hΨ⟩) h8
      filter_upwards [h7.eventually_sq, h9] with u h10 h11
      rw [h10, comp_apply, comp_apply, hΨ h11]
      exact (congrArg f (Ψ.left_inv h11)).symm
    filter_upwards [hg.eventually h5, hφ.localInverse_eventuallyEq_right.eventually_nhds,
      hφ.localInverse.open_source.mem_nhds hφ.localInverse_mem_source] with y h6 h7 h8
    exact (h6.comp (hφ.localInverse.isLocalDiffeomorphAt _ _ _ h8)).congr
      (h7.mono fun z hz => congrArg (A.chart i) hz.symm)

/-- Near a point on a smooth surface a conical bifold is given by a local equation. -/
theorem exists_equation {p : M} (hp : p ∈ S) (hA : A.IsConicalAt p) {w : M → ℂ}
    (hw : ∀ᶠ y in 𝓝 p, ContMDiffAt I 𝓘(ℝ, ℂ) ∞ w y ∧ (w y = 0 ↔ y ∈ S))
    (hs : Surjective (mfderiv I 𝓘(ℝ, ℂ) w p)) :
    ∃ (U : Set M) (f : M → ℂ), IsOpen U ∧ p ∈ U ∧ f p = 0 ∧
      (∀ y ∈ U, ContMDiffAt I 𝓘(ℝ, ℂ) ∞ f y ∧ Surjective (mfderiv I 𝓘(ℝ, ℂ) f y)) ∧
        ∀ j, ∀ z ∈ A.domain j, A.chart j z ∈ U →
          ∃ r, IsRootAt 𝓘(ℝ, Coord n) I (A.chart j) f r z := by
  obtain ⟨i, x, hx, hxp, f, r, hf0, hf, hr⟩ := exists_isRootAt hp hA hw hs
  obtain ⟨V, hV, hVo, hxV⟩ := eventually_nhds_iff.1 (hr.and ((A.isOpen_domain i).mem_nhds hx))
  obtain ⟨O, hO, hOo, hpO⟩ := eventually_nhds_iff.1 hf
  refine ⟨O ∩ A.chart i '' V, f, hOo.inter (A.isOpen_image i V hVo fun y hy => (hV y hy).2),
    ⟨hpO, x, hxV, hxp⟩, hf0, fun y hy => hO y hy.1, fun j z hz hzU => ?_⟩
  obtain ⟨-, y, hy, e⟩ := hzU
  obtain ⟨ψ, hψz, hψ, h⟩ := BifoldAtlas.exists_isLocalDiffeomorphAt hz (hV y hy).2 e.symm
  exact ⟨_, ((hψz.symm ▸ (hV y hy).1).comp hψ).congr (h.mono fun _ h => h.symm)⟩

/-- A bifold with normal coordinates has the dimension of the manifold. -/
theorem _root_.InstantonWeb.BifoldAtlas.IsConicalAt.finrank_eq {p : M} (hA : A.IsConicalAt p) :
    finrank ℝ (Coord n) = finrank ℝ E := by
  obtain ⟨_, _, _, _, _, _, _, hψ, -⟩ := hA
  exact (hψ.mfderivToContinuousLinearEquiv (by simp)).toLinearEquiv.finrank_eq

variable [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M]

/-- **A conical bifold along a smooth surface** is a double cover, branched along the surface: there
are local equations which have square roots in the charts.  The surface may have singular points in
a closed set `C`. -/
theorem exists_isEquationSystem {C : Set M} (hC : IsClosed C) (hS : ∀ p ∈ S \ C, ∃ w : M → ℂ,
      (∀ᶠ y in 𝓝 p, ContMDiffAt I 𝓘(ℝ, ℂ) ∞ w y ∧ (w y = 0 ↔ y ∈ S)) ∧
        Surjective (mfderiv I 𝓘(ℝ, ℂ) w p)) (hA : ∀ p ∈ S \ C, A.IsConicalAt p) :
    ∃ (U : ↥(S \ C) → Set M) (f : ↥(S \ C) → M → ℂ), Manifold.IsEquationSystem I S U f ∧
      (∀ p, ↑p ∈ U p) ∧ ∀ p i, ∀ x ∈ A.domain i, A.chart i x ∈ U p →
        ∃ r, IsRootAt 𝓘(ℝ, Coord n) I (A.chart i) (f p) r x := by
  choose w hw hs using fun p : ↥(S \ C) => hS p p.2
  choose U f hU hpU hf0 hf hr using fun p : ↥(S \ C) =>
    exists_equation p.2.1 (hA p p.2) (hw p) (hs p)
  have hE (p : ↥(S \ C)) := (hA p p.2).finrank_eq
  have hfU {p : ↥(S \ C)} {y : M} (hy : y ∈ U p) :
      ∀ᶠ y in 𝓝 y, ContMDiffAt I 𝓘(ℝ, ℂ) ∞ (f p) y := by
    filter_upwards [(hU p).mem_nhds hy] with y hy using (hf p y hy).1
  refine ⟨fun p => U p \ C, f, ⟨fun p => (hU p).sdiff hC,
    fun p y hy => (hf p y hy.1).1.contMDiffWithinAt, fun {p y} hy => ?_,
    fun {p y} hy _ => (hf p y hy.1).2, fun {p q y} hp hq => ?_⟩, fun p => ⟨hpU p, p.2.2⟩,
    fun p i x hx hy => hr p i x hx hy.1⟩
  · -- the charts are injective near the regular points only
    obtain ⟨i, x, hx, rfl⟩ := A.exists_chart y
    obtain ⟨r, hr'⟩ := hr p i x hx hy.1
    rw [← not_iff_not, ← ne_eq, ← hr'.exists_injOn_iff (hE p) (hfU hy.1) fun _ => (hf p _ hy.1).2]
    refine ⟨fun h hyS => ?_, fun h => (BifoldAtlas.isLocalDiffeomorphAt_chart
      ⟨hx, not_not.1 (mt (A.chart_mem_iff i x hx).2 h)⟩).exists_injOn⟩
    obtain ⟨r', hr''⟩ := hr ⟨_, hyS, hy.2⟩ i x hx (hpU ⟨_, hyS, hy.2⟩)
    exact (hr''.exists_injOn_iff (hE p) (hfU (hpU ⟨_, hyS, hy.2⟩)) fun _ =>
      (hf ⟨_, hyS, hy.2⟩ _ (hpU _)).2).1 h (hf0 ⟨_, hyS, hy.2⟩)
  · obtain ⟨i, x, hx, rfl⟩ := A.exists_chart y
    obtain ⟨r, hr'⟩ := hr p i x hx hp.1
    obtain ⟨r', hr''⟩ := hr q i x hx hq.1
    exact hr''.isConformalAt hr' (hE p) (hfU hq.1) (fun _ => (hf q _ hq.1).2) (hfU hp.1)
      fun _ => (hf p _ hp.1).2

end FurtherProofs.ConicalBifolds
