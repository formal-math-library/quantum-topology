/-
Bifolds whose charts come near each point from a given bifold.
-/
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Canon.InstantonFloer.Webs.FloerComplex
import Canon.Lemmas.GaugeAnalysis.BifoldSigns
import Canon.Lemmas.Manifold.LocalDiffeomorphMapNhds

/-!
# Bifolds with given charts

A family of charts of a space is a bifold atlas if near each point all its members come from charts
of one bifold.  If these bifolds are oriented and have metrics which agree with given Gram matrices,
then the atlas is oriented and has a metric with these Gram matrices.

## Main definitions

* `FurtherProofs.FoamMaps.IsBifoldChart`: charts of bifolds.
* `FurtherProofs.FoamMaps.LocalChart`: charts which come from a given bifold.
* `FurtherProofs.FoamMaps.IsChartSystem.atlas`, `FurtherProofs.FoamMaps.IsChartSystem.metric`:
  the bifold and its metric.
-/

open scoped Manifold ContDiff Matrix Topology
open Set Filter Function InstantonWeb GaugeAnalysis

noncomputable section

namespace FurtherProofs.FoamMaps

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W]
  [ChartedSpace H W] {S S₁ : Set W} {A : BifoldAtlas n I W S₁} {g : BifoldMetric A} {j : W → W}

variable (I S) in
/-- The map `c` on the set `D` is a chart of a bifold on the pair `(W, S)`, with the even sign
changes of the axes in `T` as its group. -/
structure IsBifoldChart (T : Finset (Fin n)) (D : Set (Coord n)) (c : Coord n → W) : Prop where
  card_axes : T.card ≤ 4
  isOpen_domain : IsOpen D
  stable_domain : ∀ s ∈ signGroup T, MapsTo (signAct s) D D
  continuousOn : ContinuousOn c D
  isOpen_image : ∀ U, IsOpen U → U ⊆ D → IsOpen (c '' U)
  eq_iff : ∀ x ∈ D, ∀ y ∈ D, c x = c y ↔ ∃ s ∈ signGroup T, y = signAct s x
  mem_iff : ∀ x ∈ D, c x ∈ S ↔ ¬ IsFree T x
  contMDiffAt : ∀ x ∈ D, IsFree T x → ContMDiffAt 𝓘(ℝ, Coord n) I ∞ c x
  bijective_mfderiv : ∀ x ∈ D, IsFree T x → Bijective (mfderiv 𝓘(ℝ, Coord n) I c x)

/-- A part of a chart of a bifold, followed by a map to a manifold which is an injective local
diffeomorphism on its image, is a chart. -/
theorem isBifoldChart_of_injOn {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*}
    [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H' M] {S' : Set M} {f : W → M} (A : BifoldAtlas n I W S₁) (i : A.Index)
    {D : Set (Coord n)} (hD : IsOpen D) (hDA : D ⊆ A.domain i)
    (hs : ∀ s ∈ signGroup (A.axes i), MapsTo (signAct s) D D) (hf : InjOn f (A.chart i '' D))
    (hf' : ∀ x ∈ D, IsLocalDiffeomorphAt I I' ∞ f (A.chart i x))
    (hS : ∀ x ∈ D, f (A.chart i x) ∈ S' ↔ A.chart i x ∈ S₁) :
    IsBifoldChart I' S' (A.axes i) D (f ∘ A.chart i) where
  card_axes := A.card_axes i
  isOpen_domain := hD
  stable_domain := hs
  continuousOn x hx := (hf' x hx).contMDiffAt.continuousAt.comp_continuousWithinAt
    (((A.continuousOn_chart i).mono hDA) x hx)
  isOpen_image U hU hUD := by
    refine isOpen_iff_mem_nhds.2 ?_
    rintro _ ⟨x, hx, rfl⟩
    rw [image_comp, Function.comp_apply, ← (hf' x (hUD hx)).map_nhds_eq']
    exact image_mem_map ((A.isOpen_image i U hU (hUD.trans hDA)).mem_nhds ⟨x, hx, rfl⟩)
  eq_iff x hx y hy := (hf.eq_iff ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩).trans
    (A.chart_eq_iff i x (hDA hx) y (hDA hy))
  mem_iff x hx := (hS x hx).trans (A.chart_mem_iff i x (hDA hx))
  contMDiffAt x hx hf := (hf' x hx).contMDiffAt.comp x (A.contMDiffAt_chart i x (hDA hx) hf)
  bijective_mfderiv x hx hf := by
    have h1 : Bijective (mfderiv I I' f (A.chart i x)) := by
      rw [← (hf' x hx).mfderivToContinuousLinearEquiv_coe (by simp)]
      exact ((hf' x hx).mfderivToContinuousLinearEquiv (by simp)).bijective
    rw [mfderiv_comp x ((hf' x hx).mdifferentiableAt (by simp))
      ((A.contMDiffAt_chart i x (hDA hx) hf).mdifferentiableAt (by simp))]
    exact h1.comp (A.bijective_mfderiv i x (hDA hx) hf)

/-- A part of a chart of a bifold, followed by an injective local diffeomorphism, is a chart. -/
theorem isBifoldChart (A : BifoldAtlas n I W S₁) (i : A.Index) {D : Set (Coord n)} (hD : IsOpen D)
    (hDA : D ⊆ A.domain i) (hs : ∀ s ∈ signGroup (A.axes i), MapsTo (signAct s) D D)
    (hj : Injective j) (hj' : IsLocalDiffeomorph I I ∞ j)
    (hS : ∀ x ∈ D, j (A.chart i x) ∈ S ↔ A.chart i x ∈ S₁) :
    IsBifoldChart I S (A.axes i) D (j ∘ A.chart i) :=
  isBifoldChart_of_injOn A i hD hDA hs hj.injOn (fun _ _ => hj' _) hS

variable (g j) in
/-- Near `x` the map `c` on the set `D`, with the Gram matrices `G`, is a chart of the bifold of the
metric `g` in other positive coordinates, followed by `j`. -/
structure LocalChart (D : Set (Coord n)) (c : Coord n → W)
    (G : Coord n → Matrix (Fin n) (Fin n) ℝ) (x : Coord n) where
  /-- The chart of the given bifold. -/
  index : A.Index
  /-- The change of coordinates. -/
  map : OpenPartialHomeomorph (Coord n) (Coord n)
  mem_source : x ∈ map.source
  source_subset : map.source ⊆ D
  target_subset : map.target ⊆ A.domain index
  contDiffOn_map : ContDiffOn ℝ ∞ map map.source
  contDiffOn_symm : ContDiffOn ℝ ∞ map.symm map.target
  chart_eq {y : Coord n} : y ∈ map.source → c y = j (A.chart index (map y))
  det_pos : 0 < (jacobian map x).det
  gram_eq : (jacobian map x)ᵀ * g.gram index (map x) * jacobian map x = G x

namespace LocalChart

variable {D D' : Set (Coord n)} {c c' : Coord n → W}
  {G G' : Coord n → Matrix (Fin n) (Fin n) ℝ}

/-- A part of a chart of the given bifold. -/
def ofSubset (i : A.Index) (hD : IsOpen D) (hDA : D ⊆ A.domain i)
    (hc : ∀ y ∈ D, c y = j (A.chart i y)) {x : Coord n} (hx : x ∈ D) (hG : g.gram i x = G x) :
    LocalChart g j D c G x where
  index := i
  map := .ofSet D hD
  mem_source := hx
  source_subset := subset_rfl
  target_subset := hDA
  contDiffOn_map := contDiffOn_id
  contDiffOn_symm := contDiffOn_id
  chart_eq := hc _
  det_pos := by simp [jacobian_id]
  gram_eq := by simp [jacobian_id, hG]

/-- Two such charts are joined by changes of charts. -/
theorem exists_lift {x y : Coord n} (P : LocalChart g j D c G x) (Q : LocalChart g j D' c' G' y)
    (hj : Injective j) (h : c x = c' y) :
    ∃ (U : Set (Coord n)) (ψ : Coord n → Coord n), IsOpen U ∧ x ∈ U ∧ U ⊆ D ∧ ψ x = y ∧
      MapsTo ψ U D' ∧ ContDiffOn ℝ ∞ ψ U ∧ ∀ r ∈ U, c' (ψ r) = c r := by
  obtain ⟨V, θ, hV, hxV, -, hθ, hm, hs, hc⟩ := A.exists_lift P.index Q.index (P.map x)
    (P.target_subset (P.map.map_source P.mem_source)) (Q.map y)
    (Q.target_subset (Q.map.map_source Q.mem_source))
    (hj ((P.chart_eq P.mem_source).symm.trans (h.trans (Q.chart_eq Q.mem_source))))
  have hV' : IsOpen (V ∩ θ ⁻¹' Q.map.target) :=
    hs.continuousOn.isOpen_inter_preimage hV Q.map.open_target
  refine ⟨P.map.source ∩ P.map ⁻¹' (V ∩ θ ⁻¹' Q.map.target), fun r => Q.map.symm (θ (P.map r)),
    P.map.isOpen_inter_preimage hV', ⟨P.mem_source, hxV, ?_⟩, fun r hr => P.source_subset hr.1, ?_,
    fun r hr => Q.source_subset (Q.map.map_target hr.2.2), ?_, fun r hr => ?_⟩
  · rw [mem_preimage, hθ]
    exact Q.map.map_source Q.mem_source
  · beta_reduce
    rw [hθ, Q.map.left_inv Q.mem_source]
  · exact Q.contDiffOn_symm.comp (hs.comp (P.contDiffOn_map.mono inter_subset_left)
      fun r hr => hr.2.1) fun r hr => hr.2.2
  · rw [Q.chart_eq (Q.map.map_target hr.2.2), Q.map.right_inv hr.2.2, hc _ hr.2.1, P.chart_eq hr.1]

/-- Changes between two such charts preserve the orientation and the Gram matrices. -/
theorem jacobian_lift {U : Set (Coord n)} {ψ : Coord n → Coord n} {r : Coord n}
    (P : LocalChart g j D c G r) (Q : LocalChart g j D' c' G' (ψ r)) (hj : Injective j)
    (hA : A.IsOriented) (hU : IsOpen U) (hr : r ∈ U) (hψ : ContDiffOn ℝ ∞ ψ U)
    (h : ∀ q ∈ U, c' (ψ q) = c q) :
    0 < (jacobian ψ r).det ∧ (jacobian ψ r)ᵀ * G' (ψ r) * jacobian ψ r = G r := by
  have hV : IsOpen (U ∩ ψ ⁻¹' Q.map.source) :=
    hψ.continuousOn.isOpen_inter_preimage hU Q.map.open_source
  have hl : A.IsLift P.index Q.index (P.map.target ∩ P.map.symm ⁻¹' (U ∩ ψ ⁻¹' Q.map.source))
      fun q => Q.map (ψ (P.map.symm q)) := by
    refine ⟨P.map.symm.isOpen_inter_preimage hV, fun q hq => P.target_subset hq.1,
      fun q hq => Q.target_subset (Q.map.map_source hq.2.2), ?_, fun q hq => hj ?_⟩
    · exact Q.contDiffOn_map.comp (hψ.comp (P.contDiffOn_symm.mono inter_subset_left)
        fun q hq => hq.2.1) fun q hq => hq.2.2
    · rw [← Q.chart_eq hq.2.2, h _ hq.2.1, P.chart_eq (P.map.map_target hq.1),
        P.map.right_inv hq.1]
  have hm : P.map r ∈ P.map.target ∩ P.map.symm ⁻¹' (U ∩ ψ ⁻¹' Q.map.source) := by
    refine ⟨P.map.map_source P.mem_source, ?_⟩
    rw [mem_preimage, P.map.left_inv P.mem_source]
    exact ⟨hr, Q.mem_source⟩
  have hP : DifferentiableAt ℝ P.map r :=
    (P.contDiffOn_map.contDiffAt (P.map.open_source.mem_nhds P.mem_source)).differentiableAt
      (by simp)
  have hQ : DifferentiableAt ℝ Q.map (ψ r) :=
    (Q.contDiffOn_map.contDiffAt (Q.map.open_source.mem_nhds Q.mem_source)).differentiableAt
      (by simp)
  have hd : DifferentiableAt ℝ ψ r := (hψ.contDiffAt (hU.mem_nhds hr)).differentiableAt (by simp)
  have he : (fun q => Q.map (ψ (P.map.symm q))) ∘ P.map =ᶠ[𝓝 r] Q.map ∘ ψ := by
    filter_upwards [P.map.open_source.mem_nhds P.mem_source] with q hq
    simp [P.map.left_inv hq]
  have key : jacobian (fun q => Q.map (ψ (P.map.symm q))) (P.map r) * jacobian P.map r =
      jacobian Q.map (ψ r) * jacobian ψ r := by
    rw [← jacobian_comp ((hl.2.2.2.1.contDiffAt (hl.1.mem_nhds hm)).differentiableAt (by simp)) hP,
      ← jacobian_comp hQ hd]
    simp only [jacobian, he.fderiv_eq]
  constructor
  · have h1 := congrArg Matrix.det key
    rw [Matrix.det_mul, Matrix.det_mul] at h1
    exact pos_of_mul_pos_right (h1 ▸ mul_pos (hA _ _ _ _ hl _ hm) P.det_pos) Q.det_pos.le
  · have h1 := g.gram_lift _ _ _ _ hl _ hm
    beta_reduce at h1
    rw [P.map.left_inv P.mem_source] at h1
    have h2 (X Y Z : Matrix (Fin n) (Fin n) ℝ) :
        Yᵀ * (Xᵀ * Z * X) * Y = (X * Y)ᵀ * Z * (X * Y) := by
      simp only [Matrix.transpose_mul, Matrix.mul_assoc]
    rw [← P.gram_eq, ← h1, ← Q.gram_eq, h2, h2, key]

end LocalChart

variable (I S) in
/-- The charts `c` with the Gram matrices `G` cover the space, and near each point they all come
from one oriented bifold with a metric. -/
structure IsChartSystem {ι : Type} (T : ι → Finset (Fin n)) (D : ι → Set (Coord n))
    (c : ι → Coord n → W) (G : ι → Coord n → Matrix (Fin n) (Fin n) ℝ) : Prop where
  isBifoldChart (i : ι) : IsBifoldChart I S (T i) (D i) (c i)
  exists_chart (p : W) : ∃ i, ∃ x ∈ D i, c i x = p
  contDiffOn_gram (i : ι) (μ ν : Fin n) : ContDiffOn ℝ ∞ (fun x => G i x μ ν) (D i)
  posDef_gram (i : ι) {x : Coord n} : x ∈ D i → (G i x).PosDef
  exists_model (p : W) : ∃ (R : Set W) (A : BifoldAtlas n I W R) (g : BifoldMetric A) (j : W → W),
    A.IsOriented ∧ Injective j ∧ ∀ i, ∀ x ∈ D i, c i x = p →
      Nonempty (LocalChart g j (D i) (c i) (G i) x)

namespace IsChartSystem

variable {ι : Type} {T : ι → Finset (Fin n)} {D : ι → Set (Coord n)} {c : ι → Coord n → W}
  {G : ι → Coord n → Matrix (Fin n) (Fin n) ℝ} (h : IsChartSystem I S T D c G)

/-- **The bifold with given charts.** -/
def atlas : BifoldAtlas n I W S where
  Index := ι
  axes := T
  card_axes i := (h.isBifoldChart i).card_axes
  domain := D
  isOpen_domain i := (h.isBifoldChart i).isOpen_domain
  stable_domain i := (h.isBifoldChart i).stable_domain
  chart := c
  continuousOn_chart i := (h.isBifoldChart i).continuousOn
  isOpen_image i := (h.isBifoldChart i).isOpen_image
  chart_eq_iff i := (h.isBifoldChart i).eq_iff
  chart_mem_iff i := (h.isBifoldChart i).mem_iff
  exists_chart := h.exists_chart
  contMDiffAt_chart i := (h.isBifoldChart i).contMDiffAt
  bijective_mfderiv i := (h.isBifoldChart i).bijective_mfderiv
  exists_lift i k x hx y hy e := by
    obtain ⟨R, A, g, j, -, hj, hl⟩ := h.exists_model (c i x)
    obtain ⟨P⟩ := hl i x hx rfl
    obtain ⟨Q⟩ := hl k y hy e.symm
    exact P.exists_lift Q hj e

theorem jacobian_lift {i k : ι} {U : Set (Coord n)} {ψ : Coord n → Coord n}
    (hl : h.atlas.IsLift i k U ψ) {r : Coord n} (hr : r ∈ U) :
    0 < (jacobian ψ r).det ∧ (jacobian ψ r)ᵀ * G k (ψ r) * jacobian ψ r = G i r := by
  obtain ⟨R, A, g, j, hA, hj, hm⟩ := h.exists_model (c i r)
  obtain ⟨P⟩ := hm i r (hl.2.1 hr) rfl
  obtain ⟨Q⟩ := hm k (ψ r) (hl.2.2.1 hr) (hl.2.2.2.2 r hr)
  exact P.jacobian_lift Q hj hA hl.1 hr hl.2.2.2.1 hl.2.2.2.2

theorem isOriented : h.atlas.IsOriented := fun _ _ _ _ hl _ hr => (h.jacobian_lift hl hr).1

/-- The metric with the given Gram matrices. -/
def metric : BifoldMetric h.atlas where
  gram := G
  contDiffOn_gram := h.contDiffOn_gram
  posDef_gram i _ := h.posDef_gram i
  gram_lift _ _ _ _ hl _ hr := (h.jacobian_lift hl hr).2

end IsChartSystem

end FurtherProofs.FoamMaps
