/-
Maps of orbifolds and bundles which are given over a dense set.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.FrameDet
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Extend
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.LiftMatrix
import Canon.Lemmas.FurtherProofs.Orbifold.Uniformized

/-!
# Maps of orbifolds and bundles which are given over a dense set

A partial homeomorphism of orbifolds which lifts to the manifolds keeps the orientation if it does
so over a dense set.

Let isometries of the fibres of two bundles over orbifolds be given over a dense set.  If they
extend near each point to isomorphisms of the bundles over the manifolds, then they extend to an
isomorphism of the bundles over the orbifolds.

## Main results

* `FurtherProofs.Orbifold.MetricFrame.isPositive_of_dense`: orientations.
* `FurtherProofs.Orbifold.MetricBundle.isCoveredLift_of_dense`,
  `FurtherProofs.Orbifold.MetricBundle.exists_isCovered_of_dense`: isomorphisms of bundles.
* `FurtherProofs.Orbifold.QuaternionBundle.map_mul_of_dense`: products.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace I X]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {X' : Type*}
  [TopologicalSpace X'] [OrbifoldSpace I' X'] {n : ℕ} {T : MetricFrame I X n}
  {T' : MetricFrame I' X' n} {j : OpenPartialHomeomorph X' X} {D : Set X'}

/-- **The orientation is kept** if it is kept over a dense set. -/
theorem MetricFrame.isPositive_of_dense (hD : Dense (proj ⁻¹' D : Set (Cover I' X')))
    (h : ∀ x ∈ j.source, ∃ e, OrbifoldSpace.IsLift j x e ∧
      ∀ y ∈ e.source, proj y ∈ D → 0 < (T'.cover.derivMatrix T.cover e y).det) :
    T'.IsPositive T j := isPositive_of_det_pos fun x hx => by
  obtain ⟨e, he, h1⟩ := h x hx
  refine ⟨e, he, (he.det_derivMatrix_ne_zero T' T he.lift_mem_source).symm.lt_of_le ?_⟩
  have hc := InstantonKnot.MetricFrame.continuousAt_det_derivMatrix (T := T.cover) (T' := T'.cover)
    he.contMDiffOn he.contMDiffOn_symm he.lift_mem_source
  by_contra! h2
  obtain ⟨y, hyD, hy, hye⟩ := ((mem_closure_iff_frequently.1 (hD (lift x))).and_eventually
    ((hc.eventually (gt_mem_nhds h2)).and (e.open_source.mem_nhds he.lift_mem_source))).exists
  exact (h1 y hye hyD).not_gt hy

namespace MetricBundle

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {F : MetricBundle T V}
  {F' : MetricBundle T' V} {U : X' → V ≃ₗᵢ[ℝ] V}

/-- The isometries `W` are an isomorphism of the bundles over the manifolds, over the lift `e` of
`j` near `x`, and they are `U` over `D`. -/
private structure IsPart (F' : MetricBundle T' V) (F : MetricBundle T V)
    (j : OpenPartialHomeomorph X' X) (D : Set X') (U : X' → V ≃ₗᵢ[ℝ] V) (x : X')
    (e : OpenPartialHomeomorph (Cover I' X') (Cover I X)) (W : Cover I' X' → V ≃ₗᵢ[ℝ] V) : Prop
    extends OrbifoldSpace.IsLift j x e where
  isCovered : F'.cover.IsCovered F.cover e W
  apply_eq {y : Cover I' X'} : y ∈ e.source → proj y ∈ D → W y = U (proj y)

/-- At regular points the isomorphism does not depend on the lift. -/
private theorem IsPart.eq_of_regular (hD : Dense (proj ⁻¹' D : Set (Cover I' X'))) {x : X'}
    {e e₁ : OpenPartialHomeomorph (Cover I' X') (Cover I X)} {W W₁ : Cover I' X' → V ≃ₗᵢ[ℝ] V}
    {y : Cover I' X'} (h : IsPart F' F j D U x e W) (h₁ : IsPart F' F j D U (proj y) e₁ W₁)
    (hy : y ∈ e.source) (hr : y ∈ regular) : W y = W₁ (lift (proj y)) := by
  set y₀ := lift (I := I') (proj y)
  set m := base y
  set m' := base (e y)
  set k := T.cover.index (e₁ y₀)
  set l := T'.cover.index y₀
  have hk : e₁ y₀ ∈ T.cover.source k := T.cover.mem_source_index _
  have hl : y₀ ∈ T'.cover.source l := T'.cover.mem_source_index _
  have hm : y₀ ∈ (move m).source := lift_mem_source y
  have hmy : move m y₀ = y := move_base y
  have he₁ : e₁ y₀ = lift (proj (e y)) :=
    h₁.apply_lift.trans (congrArg lift (h.proj_apply hy).symm)
  have hm' : e₁ y₀ ∈ (move m').source := he₁ ▸ lift_mem_source (e y)
  have hmy' : move m' (e₁ y₀) = e y := he₁ ▸ move_base (e y)
  have hr₀ : y₀ ∈ regular := lift_mem_regular_iff.2 hr
  have hr' : e₁ y₀ ∈ regular := (h₁.mem_regular_iff h₁.lift_mem_source).2 hr₀
  have h1 : Tendsto (move m) (𝓝 y₀) (𝓝 y) := by
    have h2 := ((move m).continuousAt hm).tendsto
    rwa [hmy] at h2
  have h2 : Tendsto e₁ (𝓝 y₀) (𝓝 (e₁ y₀)) := e₁.continuousAt h₁.lift_mem_source
  -- the isomorphisms in gauges which correspond
  have h3 : Tendsto (F'.cover.readMap F.cover e W (T.carry m' k) (T'.carry m l) ∘ move m) (𝓝 y₀)
      (𝓝 (F'.cover.readMap F.cover e W (T.carry m' k) (T'.carry m l) y)) :=
    (h.isCovered _ _ y hy (hmy' ▸ T.mem_source_carry hm' hk)
      (hmy ▸ T'.mem_source_carry hm hl)).continuousAt.tendsto.comp h1
  have h4 := tendsto_nhds_unique_of_frequently_eq h3
    (h₁.isCovered k l y₀ h₁.lift_mem_source hk hl).continuousAt.tendsto <| by
      refine (mem_closure_iff_frequently.1 (hD y₀)).mp ?_
      filter_upwards [(move m).open_source.mem_nhds hm, isOpen_regular.mem_nhds hr₀,
        (T'.cover.isOpen_source l).mem_nhds hl, e₁.open_source.mem_nhds h₁.lift_mem_source,
        h1.eventually (e.open_source.mem_nhds hy),
        h2.eventually ((T.cover.isOpen_source k).mem_nhds hk),
        h2.eventually ((move m').open_source.mem_nhds hm'),
        h2.eventually (isOpen_regular.mem_nhds hr'),
        h.comp_move_eventuallyEq hy hr h₁.toIsLift] with z hz hzr hzl hz₁ hze hzk hz' hzr' hzm hzD
      have h5 : W (move m z) = W₁ z := by
        rw [h.apply_eq hze (by rwa [proj_move m hz]), proj_move m hz, h₁.apply_eq hz₁ hzD]
      have h6 : F.cover.turn (T.carry m' k) (e (move m z)) = F.cover.turn k (e₁ z) :=
        (congrArg _ hzm).trans (F.turn_carry ⟨hz', .inl hzr'⟩ hzk)
      simp only [Function.comp_apply, InstantonKnot.MetricBundle.readMap, h5, h6,
        F'.turn_carry ⟨hz, .inl hzr⟩ hzl]
  refine LinearIsometryEquiv.ext fun v => ?_
  have h5 := DFunLike.congr_fun h4 (F'.cover.turn l y₀ v)
  have h6 : F'.cover.turn (T'.carry m l) y = F'.cover.turn l y₀ :=
    (congrArg _ hmy.symm).trans (F'.turn_carry ⟨hm, .inl hr₀⟩ hl)
  have h7 : F.cover.turn (T.carry m' k) (e y) = F.cover.turn k (e₁ y₀) :=
    (congrArg _ hmy'.symm).trans (F.turn_carry ⟨hm', .inl hr'⟩ hk)
  refine (F.cover.turn k (e₁ y₀)).injective ?_
  simpa [InstantonKnot.MetricBundle.readMap, h6, h7] using h5

/-- **Isomorphisms given over a dense set** extend with their extensions near each point. -/
theorem isCoveredLift_of_dense (hD : Dense (proj ⁻¹' D : Set (Cover I' X')))
    {e : ∀ x ∈ j.source, OpenPartialHomeomorph (Cover I' X') (Cover I X)}
    {W : X' → Cover I' X' → V ≃ₗᵢ[ℝ] V} (h : ∀ x hx, OrbifoldSpace.IsLift j x (e x hx) ∧
      F'.cover.IsCovered F.cover (e x hx) (W x) ∧
        ∀ y ∈ (e x hx).source, proj y ∈ D → W x y = U (proj y)) {x : X'} (hx : x ∈ j.source) :
    F'.IsCoveredLift F j (fun x => W x (lift x)) x (e x hx) (W x) := by
  have h1 {x : X'} (hx : x ∈ j.source) : IsPart F' F j D U x (e x hx) (W x) :=
    ⟨(h x hx).1, (h x hx).2.1, fun hy => (h x hx).2.2 _ hy⟩
  refine ⟨(h x hx).1, (h x hx).2.1, fun {y} hy hy' => ?_⟩
  rcases hy' with rfl | hr
  · rw [proj_lift]
  · exact (h1 hx).eq_of_regular hD (h1 ((h1 hx).proj_mem_source hy)) hy hr

/-- **Isomorphisms given over a dense set** extend, if they do so near each point. -/
theorem exists_isCovered_of_dense (hD : Dense (proj ⁻¹' D : Set (Cover I' X')))
    (h : ∀ x ∈ j.source, ∃ e W, OrbifoldSpace.IsLift j x e ∧ F'.cover.IsCovered F.cover e W ∧
      ∀ y ∈ e.source, proj y ∈ D → W y = U (proj y)) :
    ∃ U', (∀ x ∈ j.source, x ∈ D → U' x = U x) ∧ F'.IsCovered F j U' := by
  choose! e W h using h
  refine ⟨fun x => W x (lift x), fun x hx hxD => ?_, fun x hx =>
    ⟨_, _, isCoveredLift_of_dense hD h hx⟩⟩
  refine ((h x hx).2.2 _ (h x hx).1.lift_mem_source (by rwa [proj_lift])).trans ?_
  rw [proj_lift]

end MetricBundle

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] in
/-- Isomorphisms of bundles over manifolds respect products if they do so on a dense set. -/
private theorem map_mul_of_dense {M N : Type*} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I' ∞ N]
    {T : InstantonKnot.MetricFrame I M n} {T' : InstantonKnot.MetricFrame I' N n}
    {F : InstantonKnot.QuaternionBundle T} {F' : InstantonKnot.QuaternionBundle T'}
    {e : OpenPartialHomeomorph N M} {W : N → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {D : Set N} {y : N}
    (h : F'.IsCovered F.toMetricBundle e W) (hD : Dense D)
    (hW : ∀ z ∈ e.source, z ∈ D → ∀ p q, W z (p * q) = W z p * W z q) (hy : y ∈ e.source)
    (p q : ℍ[ℝ]) : W y (p * q) = W y p * W y q := by
  set k := T.index (e y)
  set l := T'.index y
  let f (p : ℍ[ℝ]) (z : N) : ℍ[ℝ] := F.turn k (e z) (W z ((F'.turn l z).symm p))
  have hf (p : ℍ[ℝ]) : ContinuousAt (f p) y := (h k l y hy (T.mem_source_index _)
    (T'.mem_source_index _)).continuousAt.clm_apply continuousAt_const
  have hf' (p : ℍ[ℝ]) : f (F'.turn l y p) y = F.turn k (e y) (W y p) :=
    congrArg (fun q => F.turn k (e y) (W y q)) ((F'.turn l y).symm_apply_apply p)
  have h1 (z : N) (p q : ℍ[ℝ]) : (F'.turn l z).symm (p * q) =
      (F'.turn l z).symm p * (F'.turn l z).symm q :=
    (F'.turn l z).injective (by simp [F'.turn_mul])
  have h2 (p q : ℍ[ℝ]) : f (p * q) y = f p y * f q y := by
    refine tendsto_nhds_unique_of_frequently_eq (hf _) ((hf p).mul (hf q))
      (((mem_closure_iff_frequently.1 (hD y)).and_eventually
        (e.open_source.mem_nhds hy)).mono fun z hz => ?_)
    show F.turn k (e z) _ = F.turn k (e z) _ * F.turn k (e z) _
    rw [h1, hW z hz.2 hz.1, F.turn_mul]
  refine (F.turn k (e y)).injective ?_
  rw [F.turn_mul, ← hf', ← hf', ← hf', ← h2, F'.turn_mul]

/-- **Isomorphisms respect products** if they do so over a dense set. -/
theorem QuaternionBundle.map_mul_of_dense [I'.Boundaryless] {F : QuaternionBundle T}
    {F' : QuaternionBundle T'} {U : X' → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
    (hD : Dense (proj ⁻¹' D : Set (Cover I' X')))
    (h : F'.toMetricBundle.IsCovered F.toMetricBundle j U)
    (hU : ∀ x ∈ j.source, x ∈ D → ∀ p q, U x (p * q) = U x p * U x q) {x : X'} (hx : x ∈ j.source)
    (p q : ℍ[ℝ]) : U x (p * q) = U x p * U x q := by
  obtain ⟨e, W, he⟩ := h x hx
  have h1 := Orbifold.map_mul_of_dense (F := F.onCover) (F' := F'.onCover) he.isCovered
    (hD.inter_of_isOpen_right dense_regular isOpen_regular) (fun z hz hzD p q => by
      rw [he.apply_eq hz (.inr hzD.2), hU _ (he.proj_mem_source hz) hzD.1]) he.lift_mem_source p q
  rwa [he.apply_eq he.lift_mem_source (mem_insert _ _), proj_lift] at h1

end FurtherProofs.Orbifold
