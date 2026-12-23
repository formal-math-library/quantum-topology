/-
Other metrics on one side of a sum along a thin tube about a circle.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.GluedFamily
import Canon.Lemmas.FurtherProofs.InstantonKnot.Metrics.Identification
import Canon.Lemmas.FurtherProofs.InstantonKnot.Metrics.Relative
import Canon.Lemmas.FurtherProofs.InstantonKnot.ShortArcs.LatitudePath

/-!
# Other metrics on the side of the projective plane

A cylinder and the projective plane are joined along a circle of latitude.  If the metric of the sum
is changed on a compact part of the side of the plane, then the sum still has two sides, and the
metric of the plane is changed in the same way.

## Main results

* `FurtherProofs.InstantonKnot.MetricFrame.IsIdentification.exists_stretch`: a metric which is
  changed in the same way as a given one.
* `FurtherProofs.InstantonKnot.LatitudeSum.exists_isSplit`: the two sides.
-/

open scoped Manifold ContDiff
open Set Manifold Kirby
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot

open Circuit

/-- A change of the metric with compact support in one part of a manifold is carried to an isometric
part of another manifold. -/
theorem MetricFrame.IsIdentification.exists_stretch {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {E' : Type*} [NormedAddCommGroup E']
    [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
    {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I' ∞ N] [T2Space N] {n : ℕ}
    {T : MetricFrame I M n} {T' : MetricFrame I' N n} {j : OpenPartialHomeomorph N M}
    (h : T'.IsIdentification T j) (G : T.Stretch) {K : Set M} (hK : IsCompact K)
    (hKj : K ⊆ j.target) (hG : ∀ x ∉ K, G.toFun x = 1) :
    ∃ G' : T'.Stretch, ∀ x ∈ j.source, G.toFun (j x) = G'.toFun x := by
  classical
  have hC : IsClosed (j.symm '' K) :=
    (hK.image_of_continuousOn (j.continuousOn_symm.mono hKj)).isClosed
  have hCj {x : N} (hx : x ∈ j.symm '' K) : x ∈ j.source := by
    obtain ⟨y, hy, rfl⟩ := hx
    exact j.map_target (hKj hy)
  let g (x : N) : Matrix (Fin n) (Fin n) ℝ := if x ∈ j.symm '' K then G.toFun (j x) else 1
  have h1 {x : N} (hx : x ∈ j.source) : g x = G.toFun (j x) := by
    by_cases hxK : x ∈ j.symm '' K
    · exact if_pos hxK
    · exact (if_neg hxK).trans (hG _ fun hy => hxK ⟨j x, hy, j.left_inv hx⟩).symm
  refine ⟨⟨g, fun x => ?_, fun k i m x hx => ContMDiffAt.contMDiffWithinAt ?_⟩, fun x hx =>
    (h1 hx).symm⟩
  · by_cases hxK : x ∈ j.symm '' K
    · rw [h1 (hCj hxK)]
      exact G.det_pos _
    · rw [show g x = 1 from if_neg hxK, Matrix.det_one]
      exact one_pos
  by_cases hxK : x ∈ j.symm '' K
  · refine ((h.symm.contMDiffAt_turned (isSmoothFamily_const (P := ℝ) G) (l := 0) (hCj hxK) hx i
      m).comp x (contMDiffAt_const.prodMk contMDiffAt_id)).congr_of_eventuallyEq ?_
    filter_upwards [j.open_source.mem_nhds (hCj hxK)] with y hy
    rw [h1 hy]
    rfl
  · refine (contMDiffAt_const (c := (1 : Matrix (Fin n) (Fin n) ℝ) i m)).congr_of_eventuallyEq ?_
    filter_upwards [hC.isOpen_compl.mem_nhds hxK] with y hy
    rw [show g y = 1 from if_neg hy, mul_one, T'.turn_mul_transpose]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] {T : MetricFrame I M 4} {F : QuaternionBundle T} {N : SliceDatum (𝓡 3)}
  {W : F.Cobordism (fun _ : Fin 1 => N) fun _ : Fin 1 => N}

namespace LatitudeSum

variable (D : LatitudeSum W) {j : Fin 3} {K : Set M}

/-- **The metric on the side of the plane may be changed** off the tube. -/
theorem exists_isSplit {r : ℝ} (hr : 0 < r) (s c : ℝ) (hK : IsCompact K) (hKD : K ⊆ D.affinePart j)
    {G : T.Stretch} (hG : ∀ x ∉ K, G.toFun x = (D.metric s).toFun x) :
    ∃ (T' : MetricFrame (𝓡 4) ProjectivePlane 4) (F' : QuaternionBundle T')
      (Q' : (ProjectivePlane → FormSpace) → ProjectivePlane → FormSpace),
      D.sum.IsSplit W G (D.partialTerm r s c) F' Q' := by
  have hS := D.isSplit hr s
  have hS' := D.isSplit_fixedTerm s
  have hw : D.sum.radius 0 ≤ 4 * D.width := by
    have h1 := D.sum.radius_pos
    have h2 := D.sum.strictMono_radius (show (0 : Fin 3) < 2 by decide)
    linarith [D.radius_lt]
  have hKS : K ⊆ D.sum.inner.target := fun x hx => by
    obtain ⟨p, ⟨hp, -⟩, rfl⟩ := hKD hx
    refine D.sum.inner.map_source ?_
    rw [D.sum.source_inner]
    exact fun ⟨v, hv, hvp⟩ => hp ⟨v, le_trans hv hw, hvp⟩
  obtain ⟨H, hH⟩ := hS.isIdentification_inner.toIsIdentification.exists_stretch
    ((D.metric s).relative G) hK hKS fun x hx => (D.metric s).relative_toFun_eq_one G (hG x hx)
  have hA' {A : M → FormSpace} {B : ProjectivePlane → FormSpace} {p : ProjectivePlane}
      (hp : p ∈ D.sum.inner.source) (h : G.components A (D.sum.inner p) = B p) :
      (D.metric s).components A (D.sum.inner p) = H.inv.components B p := by
    have h1 : H.components ((D.metric s).components A ∘ D.sum.inner) p = B p := by
      rw [← h, ← (D.metric s).relative_components G, MetricFrame.Stretch.components,
        MetricFrame.Stretch.components, hH p hp]
      rfl
    refine (congrFun (H.components_inv ((D.metric s).components A ∘ D.sum.inner)) p).symm.trans ?_
    exact congrArg (fun b : FormSpace => WithLp.toLp 2 fun i => ∑ m, H.inv.toFun p i m • b m) h1
  refine ⟨_, (D.side s).stretch H, fun B p => c • D.sideTerm r s (H.inv.components B) p,
    { isIdentification_outer := hS.isIdentification_outer
      isIdentification_inner := ?_
      metric_eq_one := fun {q} hq => ?_
      exists_endAt_eq := hS.exists_endAt_eq
      term_outer := fun {A B q} hA hB h hq => ?_
      term_inner := fun {A B p} hA hB h hp => ?_
      term_eq_zero := fun {A x} hA h hx => ?_
      sliceTerm_eq_zero := hS.sliceTerm_eq_zero
      majorant_congr := hS.majorant_congr }⟩
  · have h1 := (hS.isIdentification_inner.stretch hH).trans
      (F.toMetricBundle.isIdentification_relative (D.metric s) G)
    rwa [OpenPartialHomeomorph.trans_refl] at h1
  · rw [hG _ fun hx => D.sum.outer_notMem hq (hKS hx), hS.metric_eq_one hq]
  · rw [partialTerm, hS.term_outer hA hB h hq, hS'.term_outer hA hB h hq, sub_self, smul_zero,
      add_zero]
  · have hB' : (D.side s).IsConnection (H.inv.components B) := by
      rw [← (D.side s).isConnection_components H, H.components_components_inv]
      exact hB
    have h1 (p) (hp : p ∉ latitudeMap (1 / 2) '' {v | ‖v.2‖ ≤ D.sum.radius 2}) :
        (D.metric s).components A (D.sum.inner p) = H.inv.components B p := by
      refine hA' ?_ (h p hp)
      rw [D.sum.source_inner]
      exact fun ⟨v, hv, hvp⟩ =>
        hp ⟨v, le_trans hv (D.sum.strictMono_radius.monotone (Fin.zero_le _)), hvp⟩
    rw [partialTerm, hS.term_inner hA hB' h1 hp, hS'.term_inner hA hB' h1 hp, sub_zero, zero_add]
    rfl
  · rw [partialTerm, hS.term_eq_zero hA h hx, hS'.term_eq_zero hA h hx, sub_self, smul_zero,
      add_zero]

end LatitudeSum

end FurtherProofs.InstantonKnot
