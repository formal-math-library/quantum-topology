/-
Orbifolds over a manifold whose metric is given by Gram matrices.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.CylinderMatrix
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.DenseIsometry
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.PositiveOver
import Canon.Lemmas.FurtherProofs.SingularCobordism.LiftedFrame
import Canon.Lemmas.FurtherProofs.SingularCobordism.Orbifold
import Canon.Lemmas.FurtherProofs.SingularCube.Geometry.FrameStructure

/-!
# Orbifolds over Riemannian manifolds given by Gram matrices

A metric on a manifold is given by its Gram matrices in a frame, also if it is only defined off a
submanifold of codimension two.  The metric of an orbifold over the manifold is this one if the
matrices make the frames of the orbifold orthonormal over a dense set.  So two orbifolds with the
same Gram matrices are isometric.

## Main definition

* `FurtherProofs.Orbifold.MetricFrame.IsOrthonormalOver`

## Main results

* `FurtherProofs.Orbifold.MetricFrame.IsOrthonormalOver.isIsometry`
* `FurtherProofs.Orbifold.IsSphere.isOrthonormalOver`,
  `FurtherProofs.Orbifold.IsCobordism.isOrthonormalOver`: the metrics of singular connections.
-/

open scoped Manifold ContDiff Quaternion Matrix Topology
open Set SingularInstanton
open Metric (sphere)

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace ConeManifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace I X]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {X' : Type*}
  [TopologicalSpace X'] [OrbifoldSpace I' X']
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {K : Type*} [TopologicalSpace K]
  {J : ModelWithCorners ℝ F K} {M : Type*} [TopologicalSpace M] [ChartedSpace K M]
  [IsManifold J ∞ M] {n : ℕ}

namespace MetricFrame

/-- At the regular points in `O` the frames of the orbifold go to orthonormal frames of the metric
on the manifold `M` with the Gram matrices `G` in the frame `S`. -/
def IsOrthonormalOver (T : MetricFrame I X n) (S : InstantonKnot.MetricFrame J M n)
    (G : M → Matrix (Fin n) (Fin n) ℝ) (r : X → M) (O : Set X) : Prop :=
  ∀ y ∈ (regular : Set (Cover I X)), proj y ∈ O →
    T.cover.derivMatrix S (r ∘ proj) y * G (r (proj y)) *
      (T.cover.derivMatrix S (r ∘ proj) y)ᵀ = 1

variable {T : MetricFrame I X n} {T' : MetricFrame I' X' n} {S : InstantonKnot.MetricFrame J M n}
  {G : M → Matrix (Fin n) (Fin n) ℝ} {r : X → M} {r' : X' → M} {O : Set X} {O' : Set X'}
  {j : OpenPartialHomeomorph X' X}

omit [TopologicalSpace M] in
private theorem eventuallyEq_over (hjr : ∀ x ∈ j.source, r (j x) = r' x) {x : X'}
    {e : OpenPartialHomeomorph (Cover I' X') (Cover I X)} (he : OrbifoldSpace.IsLift j x e)
    {y : Cover I' X'} (hy : y ∈ e.source) : r' ∘ proj =ᶠ[𝓝 y] (r ∘ proj) ∘ e := by
  filter_upwards [e.open_source.mem_nhds hy] with z hz
  rw [Function.comp_apply, Function.comp_apply, Function.comp_apply, he.proj_apply hz,
    hjr _ (he.proj_mem_source hz)]

/-- The Gram matrix of a frame after a map of the orbifolds. -/
private theorem IsOrthonormalOver.mul_mul_transpose (h : T.IsOrthonormalOver S G r O)
    (hr : ∀ y ∈ (regular : Set (Cover I X)), MDifferentiableAt I J (r ∘ proj) y)
    (hjr : ∀ x ∈ j.source, r (j x) = r' x) {x : X'}
    {e : OpenPartialHomeomorph (Cover I' X') (Cover I X)} (he : OrbifoldSpace.IsLift j x e)
    {y : Cover I' X'} (hy : y ∈ e.source) (hy' : y ∈ regular) (hO : j (proj y) ∈ O) :
    T'.cover.derivMatrix S (r' ∘ proj) y * G (r' (proj y)) *
      (T'.cover.derivMatrix S (r' ∘ proj) y)ᵀ =
        T'.cover.derivMatrix T.cover e y * (T'.cover.derivMatrix T.cover e y)ᵀ := by
  have hey : e y ∈ regular := (he.mem_regular_iff hy).2 hy'
  have h1 := h (e y) hey (by rwa [he.proj_apply hy])
  rw [InstantonKnot.MetricFrame.derivMatrix_congr (eventuallyEq_over hjr he hy),
    InstantonKnot.MetricFrame.derivMatrix_comp (T' := T.cover) (hr _ hey)
      ((he.contMDiffAt hy).mdifferentiableAt (by simp)), ← hjr _ (he.proj_mem_source hy),
    ← he.proj_apply hy, Matrix.transpose_mul, ← Matrix.mul_assoc,
    Matrix.mul_assoc (T'.cover.derivMatrix T.cover e y),
    Matrix.mul_assoc (T'.cover.derivMatrix T.cover e y), h1, mul_one]

/-- **Orbifolds with the same Gram matrices** are isometric. -/
theorem IsOrthonormalOver.isIsometry [I'.Boundaryless] (h : T.IsOrthonormalOver S G r O)
    (h' : T'.IsOrthonormalOver S G r' O')
    (hr : ∀ y ∈ (regular : Set (Cover I X)), MDifferentiableAt I J (r ∘ proj) y)
    (hj : T'.IsPositive T j) (hjr : ∀ x ∈ j.source, r (j x) = r' x)
    (hd : proj ⁻¹' j.source ⊆ closure {y : Cover I' X' | proj y ∈ O' ∧ j (proj y) ∈ O}) :
    T'.IsIsometry T j := fun x hx => by
  obtain ⟨e, he, -⟩ := hj x hx
  refine ⟨e, he, InstantonKnot.MetricFrame.isIsometry_of_dense
    (D := regular ∩ {y | proj y ∈ O' ∧ j (proj y) ∈ O} ∪ (proj ⁻¹' j.source)ᶜ)
    (dense_iff_inter_open.2 fun U hU hU' => ?_) he.contMDiffOn he.contMDiffOn_symm fun y hy =>
      ⟨_, ?_, InstantonKnot.MetricFrame.mfderiv_frame_eq_sum T'.cover T.cover e y⟩⟩
  · by_cases h1 : (U ∩ (proj ⁻¹' j.source)ᶜ).Nonempty
    · exact h1.mono (inter_subset_inter_right _ subset_union_right)
    · obtain ⟨y, hyU, hy⟩ := dense_regular.inter_open_nonempty U hU hU'
      have hyj : proj y ∈ j.source := by_contra fun h2 => h1 ⟨y, hyU, h2⟩
      obtain ⟨z, hz, hzD⟩ := mem_closure_iff.1 (hd hyj) _ (hU.inter isOpen_regular) ⟨hyU, hy⟩
      exact ⟨z, hz.1, .inl ⟨hz.2, hzD⟩⟩
  · obtain ⟨hr', hO', hO⟩ := hy.2.resolve_right (not_not_intro (he.proj_mem_source hy.1))
    have h1 := (h.mul_mul_transpose hr hjr he hy.1 hr' hO).symm.trans (h' y hr' hO')
    have h2 := congrArg Matrix.det h1
    rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h2
    exact Matrix.mem_specialOrthogonalGroup_iff.2 ⟨(Matrix.mem_orthogonalGroup_iff _ _).2 h1,
      by nlinarith [hj.det_pos he hy.1]⟩

/-- Isometric orbifolds have the same Gram matrices. -/
theorem IsOrthonormalOver.of_isIsometry (h : T.IsOrthonormalOver S G r O)
    (hr : ∀ y ∈ (regular : Set (Cover I X)), MDifferentiableAt I J (r ∘ proj) y)
    (hj : T'.IsIsometry T j) (hjr : ∀ x ∈ j.source, r (j x) = r' x) :
    T'.IsOrthonormalOver S G r' (j.source ∩ j ⁻¹' O) := fun y hy hO => by
  obtain ⟨e, he, h1⟩ := hj (proj y) hO.1
  set c := lift (I := I') (proj y)
  set m := move (base y)
  have hc : c ∈ e.source := he.lift_mem_source
  have hcr : c ∈ regular := lift_mem_regular_iff.2 hy
  have hm : y ∈ m.target := move_base y ▸ m.map_source (lift_mem_source y)
  have hmy : m.symm y = c := by
    conv_lhs => rw [← move_base y]
    exact m.left_inv (lift_mem_source y)
  have h2 : MDifferentiableAt I' J (r' ∘ proj) c :=
    ((hr _ ((he.mem_regular_iff hc).2 hcr)).comp _ ((he.contMDiffAt hc).mdifferentiableAt
      (by simp))).congr_of_eventuallyEq (eventuallyEq_over hjr he hc)
  have h3 : r' ∘ proj =ᶠ[𝓝 y] (r' ∘ proj) ∘ m.symm := by
    filter_upwards [m.open_target.mem_nhds hm] with z hz
    exact congrArg r' ((congrArg proj (m.right_inv hz)).symm.trans
      (proj_move (base y) (m.map_target hz)))
  have h4 : MDifferentiableAt I' J (r' ∘ proj) y := (MDifferentiableAt.comp y (hmy.symm ▸ h2)
    (((contMDiffOn_move_symm (base y)).contMDiffAt (m.open_target.mem_nhds hm)).mdifferentiableAt
      (by simp))).congr_of_eventuallyEq h3
  have h5 := T'.derivMatrix_move S (isMatched_base y) ((move_base y).symm ▸ h4)
  rw [move_base] at h5
  obtain ⟨B, hB, h6⟩ := h1.exists_turn _ hc
  have h7 := h.mul_mul_transpose (T' := T') hr hjr he hc hcr (by rw [proj_lift]; exact hO.2)
  rw [T.cover.eq_of_sum_smul_frame_eq fun i =>
    (InstantonKnot.MetricFrame.mfderiv_frame_eq_sum T'.cover T.cover e c i).symm.trans (h6 i),
    (Matrix.mem_orthogonalGroup_iff _ _).1 (Matrix.mem_specialOrthogonalGroup_iff.1 hB).1,
    proj_lift] at h7
  rwa [h5]

/-- The Gram matrices of a cylinder. -/
theorem IsOrthonormalOver.cylinder {T : MetricFrame I X 3} {S : InstantonKnot.MetricFrame J M 3}
    {G : M → Matrix (Fin 3) (Fin 3) ℝ} (h : T.IsOrthonormalOver S G r O)
    (hr : ∀ y ∈ (regular : Set (Cover I X)), MDifferentiableAt I J (r ∘ proj) y) :
    T.cylinder.IsOrthonormalOver S.cylinder (fun p => productGram (G p.2)) (Prod.map id r)
      (univ ×ˢ O) := fun y hy hO => by
  have h1 : T.cylinder.cover.derivMatrix S.cylinder (Prod.map id r ∘ proj) y =
      productGram (T.cover.derivMatrix S (r ∘ proj) y.2) := by
    refine (InstantonKnot.MetricFrame.derivMatrix_prodMap T.cover S (p := y) (hr y.2 hy.2)).trans ?_
    ext i l
    refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun l => ?_) l <;> rfl
  rw [h1, SingularCube.transpose_productGram, ← SingularCube.productGram_mul,
    ← SingularCube.productGram_mul]
  exact (congrArg productGram (h y.2 hy.2 hO.2)).trans SingularCube.productGram_one

end MetricFrame

/-- The metric of the 3-sphere with cone angle `π` along a link. -/
theorem IsSphere.isOrthonormalOver {ζ : SimpleFunction} {V : Set ℍ[ℝ]} {A : Form} {G R : Gram}
    {T : MetricFrame (𝓡 3) (ConeSphere ζ) 3} {F : QuaternionBundle T}
    (hF : IsSphere V G A R F fun x => x.1) :
    T.IsOrthonormalOver sphereFrame (fun y => G (toQuaternion y)) (toConeSphere ζ).symm
      {x | x.1 ∈ V} := fun y _ hy => by
  have h1 : toQuaternion ((toConeSphere ζ).symm (proj y)) = (proj y).1 :=
    congrArg Subtype.val ((toConeSphere ζ).apply_symm_apply (proj y))
  refine Eq.trans ?_ (hF.isReading.mul_mul_transpose hy)
  exact congrArg₂ (fun B q => B * G q * Bᵀ) (hF.derivMatrix_eq hy) h1

section Cobordism

variable {D : ConeStructure (𝓘(ℝ, ℝ).prod (𝓡 3)) (ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
  {T : MetricFrame 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) (ConeManifold D) 4}
  {F : QuaternionBundle T} {W : ℝ → Set ℍ[ℝ]} {G R : Gram4} {A : PairPath}
  (hF : IsCobordism W G A R F
    fun q : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => (q.1, toQuaternion q.2))
include hF

/-- The frames over the complement of surface and sheet. -/
theorem IsCobordism.derivMatrix_eq {y : Cover 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) (ConeManifold D)}
    (hy : toQuaternion (toManifold y).2 ∈ W (toManifold y).1) :
    T.cover.derivMatrix sphereFrame.cylinder toManifold y =
      R (toManifold y).1 (toQuaternion (toManifold y).2) := by
  refine sphereFrame.cylinder.eq_of_sum_smul_frame_eq (x := toManifold y) fun μ => ?_
  refine sub_eq_zero.1 (eq_zero_of_mfderiv_cylinderPoint ((map_sub _ _ _).trans
    (sub_eq_zero.2 (Eq.trans ?_ (mfderiv_cylinderPoint_sum_frame _ _).symm))))
  exact (congrArg _ (InstantonKnot.MetricFrame.mfderiv_frame_eq_sum T.cover _ _ y μ).symm).trans
    ((mfderiv_comp_apply (I' := 𝓘(ℝ, ℝ).prod (𝓡 3)) y
      (contMDiff_cylinderPoint.mdifferentiable (by simp) _)
      (contMDiff_toManifold.mdifferentiable (by simp) y) _).symm.trans
      (hF.isReading.mfderiv_frame μ hy))

/-- The metric of the product of the line and the 3-sphere with cone angle `π` along a surface. -/
theorem IsCobordism.isOrthonormalOver :
    T.IsOrthonormalOver sphereFrame.cylinder (fun p => G p.1 (toQuaternion p.2)) (fun p => p)
      {p : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 | toQuaternion p.2 ∈ W p.1} :=
  fun _ _ hy => (congrArg (fun B => B * G _ _ * Bᵀ) (hF.derivMatrix_eq hy)).trans
    (hF.isReading.mul_mul_transpose hy)

end Cobordism

end FurtherProofs.Orbifold
