/-
Metrics of the links of a cube with given frames.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.GivenRotations
import Canon.Lemmas.FurtherProofs.SingularCube.GivenMetrics

/-!
# Metrics of the links of a cube with given frames

The links of a cube have metrics which depend on the pictures only in the balls.  For the links
which do not show the picture `2` the frames of these metrics may be given off the links by
matrices, if these depend on the pictures only in smaller balls.

## Main result

* `FurtherProofs.SingularCube.exists_linkFrames_of_isGivenOver`
-/

open scoped Manifold ContDiff Matrix MeasureTheory Topology
open Set Manifold Function Metric

noncomputable section

namespace FurtherProofs.SingularCube

open Orbifold OrbifoldSpace

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y] {N : ℕ} {Q : SaddleEquations}
  {L : (Fin N → Fin 3) → Set Y} {φ : Fin N → EuclideanSpace ℝ (Fin 3) → Y}

/-- The points of a ground depend smoothly on those of the manifold over it. -/
private theorem mdifferentiableAt_point (G : Ground Y) {y : Cover (𝓡 3) G.Space}
    (hy : y ∈ regular) : MDifferentiableAt (𝓡 3) (𝓡 3) (G.point ∘ proj) y := by
  by_contra h
  have h1 := G.det_pos hy
  have h2 : G.frame.cover.derivMatrix G.base (G.point ∘ proj) y = 0 :=
    G.base.eq_of_sum_smul_frame_eq (x := (G.point ∘ proj) y) fun i =>
      (InstantonKnot.MetricFrame.mfderiv_frame_eq_sum G.frame.cover G.base _ y i).symm.trans (by
        rw [mfderiv_zero_of_not_mdifferentiableAt h]
        simp)
  rw [h2, Matrix.det_zero] at h1
  exact h1.false

/-- **Metrics of all links of a cube with given frames.**  Let the given metrics `A` have frames
which are given by matrices `R` along maps `χ` over open sets `W` off the links, and let these
depend on the pictures only in the sets `K i`, too.  Then there are metrics as before with these
frames. -/
theorem exists_linkFrames_of_isGivenOver (G : Ground Y) (h : IsSaddleCube L φ)
    (Z : CubeEquations Q L φ) (hG : ∀ i, Disjoint (closure G.region) (φ i '' closedBall 0 2))
    (hZ : ∀ v k, ∀ y ∈ G.link.source k ∩ closure G.region,
      IsConformalAt (𝓡 3) (Z.equation v) (G.link.equation k) y)
    {K : Fin N → Set Y} (hK : ∀ i, IsClosed (K i)) (hKφ : ∀ i, K i ⊆ φ i '' ball 0 1)
    {A : ∀ v, MetricFrame (𝓡 3) (ConeManifold (Z.cone v)) 3}
    {S₀ : InstantonKnot.MetricFrame (𝓡 3) Y 3} {R : (Fin N → Fin 3) → Y → Matrix (Fin 3) (Fin 3) ℝ}
    {χ : (Fin N → Fin 3) → Y → Y} {W : (Fin N → Fin 3) → Set Y}
    (hA : ∀ v, (∀ i, v i ≠ 2) →
      (A v).IsPositiveOver G.base ∧ G.frame.IsIsometry (A v) (G.part _) ∧
        (A v).IsGivenOver S₀ (R v) (χ v) (W v) ∧
          G.frame.IsGivenOver S₀ (R v) (χ v ∘ G.point) (G.point ⁻¹' (G.region ∩ W v)))
    (hW : ∀ v, (∀ i, v i ≠ 2) → ContMDiff (𝓡 3) (𝓡 3) ∞ (χ v) ∧ IsOpen (W v) ∧
      Disjoint (W v) (Z.cone v).zeros ∧ ∀ y ∈ W v, IsUnit (R v (χ v y)))
    (hAA : ∀ v w, (∀ i, v i ≠ 2) → (∀ i, w i ≠ 2) → ∀ {O : Set Y} (hO : IsOpen O),
      (∀ y ∈ O, ∀ i, y ∈ K i → v i = w i) → (A v).IsIsometry (A w)
        ((ConeManifold.change (Z.cone v) (Z.cone w)).toOpenPartialHomeomorph.restrOpen O hO) ∧
          ∀ y ∈ O, χ v y = χ w y ∧ R v (χ v y) = R w (χ w y) ∧ (y ∈ W v ↔ y ∈ W w)) :
    ∃ S : ∀ v, MetricFrame (𝓡 3) (ConeManifold (Z.cone v)) 3,
      (∀ v, (S v).IsPositiveOver G.base ∧
        (∀ x, G.point x ∈ G.region → G.frame.AgreesAt (S v) G.point x) ∧
        ∀ w y, (∀ i, y ∈ φ i '' closedBall 0 1 → v i = w i) →
          (S v).AgreesAt (S w) (ConeManifold.change _ _) y) ∧
      ∀ v, (∀ i, v i ≠ 2) →
        (A v).IsIsometry (S v) (.refl _) ∧ (S v).IsGivenOver S₀ (R v) (χ v) (W v) := by
  classical
  obtain ⟨S, hS, hS'⟩ := exists_linkFrames_of_isIsometry G h Z hG hZ hK hKφ
    (fun v hv => ⟨(hA v hv).1, (hA v hv).2.1⟩) fun v w hv hw O hO hy => (hAA v w hv hw hO hy).1
  have hB (i) : IsClosed (φ i '' closedBall 0 1) :=
    ((isCompact_closedBall _ _).image (h.isLocalDiffeomorph i).contMDiff.continuous).isClosed
  -- the rotations for the links without the picture `2`
  choose U hU hm hAU _ using fun v hv => (hS' v hv).exists_regauge
  let r (v) : ConeManifold (Z.cone v) → Y := χ v
  have hχ (v hv) (y : Cover (𝓡 3) (ConeManifold (Z.cone v))) (_ : y ∈ regular) :
      MDifferentiableAt (𝓡 3) (𝓡 3) (r v ∘ proj) y :=
    ((hW v hv).1.mdifferentiable (by simp) _).comp y
      ((ConeManifold.contMDiff_proj (D := Z.cone v) y).mdifferentiableAt (by simp))
  have hg (v hv) : ((S v).regauge (U v hv) (hU v hv) (hm v hv)).IsGivenOver S₀ (R v) (r v) (W v) :=
    fun y hy hyW => (hA v hv).2.2.1.of_isIdentification (hχ v hv) (hAU v hv).symm
      (fun _ _ => rfl) y hy ⟨trivial, hyW⟩
  have hreg (v) (hv : ∀ i, v i ≠ 2) (z : ConeManifold (Z.cone v)) (hz : z ∈ W v) :
      (lift z : Cover (𝓡 3) (ConeManifold (Z.cone v))) ∈ regular := by
    rw [ConeManifold.mem_regular_iff, proj_lift]
    exact (hW v hv).2.2.1.notMem_of_mem_left hz
  -- they are equal where the links show the same pictures
  have hUU (v w hv hw) (z : Y) (hz : ∀ i, z ∈ φ i '' closedBall 0 1 → v i = w i) :
      (z ∈ W v ↔ z ∈ W w) ∧ (z ∈ W v → U v hv z = U w hw z) := by
    have hO : IsOpen (⋃ i ∈ {i | v i ≠ w i}, K i)ᶜ :=
      ((toFinite {i | v i ≠ w i}).isClosed_biUnion fun i _ => hK i).isOpen_compl
    have h1 := (hAA v w hv hw hO fun y hy i hi => by_contra fun hvw =>
      hy (mem_biUnion (show i ∈ {i | v i ≠ w i} from hvw) hi)).2
    have hzO : z ∈ (⋃ i ∈ {i | v i ≠ w i}, K i)ᶜ := fun hz' => by
      obtain ⟨i, hi, hzi⟩ := mem_iUnion₂.1 hz'
      exact hi (hz i (image_mono ball_subset_closedBall (hKφ i hzi)))
    obtain ⟨h2, h3, h4⟩ := h1 z hzO
    refine ⟨h4, fun hzW => ?_⟩
    refine MetricFrame.IsGivenOver.regauge_eq (hg v hv) (hreg v hv z hzW) hzW
      ((hW v hv).2.2.2 z hzW) (hχ w hw) ((hS v).2.2 w z hz) (h4.1 hzW) ?_ ?_ (hg w hw) (hm w hw)
    · filter_upwards [hO.mem_nhds hzO] with y hy using (h1 y hy).1
    · exact h3.trans (congrArg (R w) h2.symm)
  -- no rotations over the ground
  have hU1 (v hv) (x : G.Space) (hx : G.point x ∈ G.region) (hxW : G.point x ∈ W v) :
      U v hv (G.point x) = 1 := by
    let q : G.Space ≃ₜ ConeManifold (Z.cone v) := G.point
    have h1 : G.frame.AgreesAt (S v) q x := (hS v).2.1 x hx
    have h2 : q.symm (q x) = x := q.symm_apply_apply x
    have h3 (y : Cover (𝓡 3) G.Space) (hy : y ∈ regular) :
        MDifferentiableAt (𝓡 3) (𝓡 3) ((χ v ∘ G.point) ∘ proj) y :=
      ((hW v hv).1.mdifferentiable (by simp) _).comp y (mdifferentiableAt_point G hy)
    exact MetricFrame.IsGivenOver.regauge_eq_one (r := χ v ∘ G.point) (r' := r v) (hg v hv)
      (hreg v hv (q x) hxW) hxW ((hW v hv).2.2.2 _ hxW) h3 h1.symm
        ((congrArg (· ∈ G.point ⁻¹' (G.region ∩ W v)) h2).mpr ⟨hx, hxW⟩)
          (.of_forall fun y => congrArg (χ v) (q.apply_symm_apply y).symm) rfl (hA v hv).2.2.2
  -- the rotations for all links
  let o (v : Fin N → Fin 3) (i : Fin N) : Fin 3 := if v i = 2 then 0 else v i
  have ho (v i) : o v i ≠ 2 := by
    by_cases hi : v i = 2 <;> simp [o, hi]
  let D (v : Fin N → Fin 3) : Set Y := (⋃ i ∈ {i | v i = 2}, φ i '' closedBall 0 1) ∪ (W (o v))ᶜ
  have hD (v) : IsClosed (D v) := ((toFinite {i | v i = 2}).isClosed_biUnion fun i _ => hB i).union
    (hW _ (ho v)).2.1.isClosed_compl
  let V (v) : ConeManifold (Z.cone v) → Matrix (Fin 3) (Fin 3) ℝ := fun z : Y =>
    if z ∈ D v then 1 else U (o v) (ho v) z
  have hV (v z) : V v z ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
    by_cases hz : z ∈ D v
    · exact (congrArg (· ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) (if_pos hz)).mpr (one_mem _)
    · exact (congrArg (· ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) (if_neg hz)).mpr (hU _ _ _)
  have hVm (v) (i l : Fin 3) : Measurable[borel (ConeManifold (Z.cone v))] fun z => V v z i l := by
    have h1 : (fun z => V v z i l) = fun z : Y =>
        if z ∈ D v then (1 : Matrix (Fin 3) (Fin 3) ℝ) i l else U (o v) (ho v) z i l := by
      funext z
      by_cases hz : z ∈ D v
      · exact (congrArg (fun A : Matrix (Fin 3) (Fin 3) ℝ => A i l) (if_pos hz)).trans
          (if_pos hz).symm
      · exact (congrArg (fun A : Matrix (Fin 3) (Fin 3) ℝ => A i l) (if_neg hz)).trans
          (if_neg hz).symm
    rw [h1]
    borelize Y
    exact Measurable.ite (hD v).measurableSet measurable_const (hm _ _ i l)
  have hVV (v w) (y : Y) (hy : ∀ i, y ∈ φ i '' closedBall 0 1 → v i = w i) :
      ∀ᶠ z : Y in 𝓝 y, V w z = V v z := by
    have hO : IsOpen (⋃ i ∈ {i | y ∉ φ i '' closedBall 0 1}, φ i '' closedBall 0 1)ᶜ :=
      ((toFinite _).isClosed_biUnion fun i _ => hB i).isOpen_compl
    filter_upwards [hO.mem_nhds (by simp)] with z hz
    have h1 (i) (hi : z ∈ φ i '' closedBall 0 1) : v i = w i :=
      hy i (by_contra fun h => hz (mem_biUnion h hi))
    have h2 := hUU (o v) (o w) (ho v) (ho w) z fun i hi => by simp only [o, h1 i hi]
    have h3 : z ∈ ⋃ i ∈ {i | v i = 2}, φ i '' closedBall 0 1 ↔
        z ∈ ⋃ i ∈ {i | w i = 2}, φ i '' closedBall 0 1 := by
      simp only [mem_iUnion, exists_prop]
      exact exists_congr fun i => and_congr_left fun hi => by
        rw [mem_ofPred_eq, mem_ofPred_eq, h1 i hi]
    have h4 : z ∈ D v ↔ z ∈ D w := or_congr h3 (not_congr h2.1)
    by_cases hzD : z ∈ D v
    · exact (if_pos (h4.1 hzD)).trans (if_pos hzD).symm
    · exact (if_neg (mt h4.2 hzD)).trans ((h2.2 (by_contra fun h => hzD (.inr h))).symm.trans
        (if_neg hzD).symm)
  refine ⟨fun v => (S v).regauge (V v) (hV v) (hVm v), fun v => ⟨fun y hy => ?_, fun x hx => ?_,
    fun w y hy => ((hS v).2.2 w y hy).regauge (hV v) (hVm v) (hV w) (hVm w) (hVV v w y hy)⟩,
      fun v hv => ⟨?_, fun y hy hyW => ?_⟩⟩
  · refine (congrArg (0 < Matrix.det ·) (MetricFrame.derivMatrix_regauge (hV v) (hVm v) _ y)).mpr ?_
    rw [Matrix.det_mul, (Matrix.mem_specialOrthogonalGroup_iff.1 (hV v _)).2, one_mul]
    exact (hS v).1 y hy
  · refine ((hS v).2.1 x hx).regauge_right (hV v) (hVm v) ?_
    filter_upwards [(G.isOpen_region.preimage G.point.continuous).mem_nhds hx] with z hz
    by_cases hzD : G.point z ∈ D v
    · exact if_pos hzD
    · exact (if_neg hzD).trans (hU1 _ (ho v) z hz (by_contra fun h => hzD (.inr h)))
  · simpa using (hS' v hv).trans (MetricFrame.isIsometry_regauge (hV v) (hVm v))
  · have h1 (u) (hu : ∀ i, u i ≠ 2) (h : u = v) (z : Y) : U u hu z = U v hv z := by
      subst h
      rfl
    have h2 : o v = v := funext fun i => if_neg (hv i)
    have h3 : V v (proj y) = U v hv (proj y) := by
      refine (if_neg fun hyD => ?_).trans (h1 _ _ h2 _)
      obtain hyD | hyD := hyD
      · obtain ⟨i, hi, -⟩ := mem_iUnion₂.1 hyD
        exact hv i hi
      · exact hyD (h2.symm ▸ hyW)
    refine (MetricFrame.derivMatrix_regauge (hV v) (hVm v) _ y).trans ?_
    rw [h3]
    exact (MetricFrame.derivMatrix_regauge (hU v hv) (hm v hv) _ y).symm.trans (hg v hv y hy hyW)

end FurtherProofs.SingularCube
