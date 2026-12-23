/-
Local positive orthonormal frames of a Riemannian three-manifold and their changes.
-/
import Canon.Lemmas.Manifold.MetricChartFrame

/-!
# Changes of local frames

Every point of an oriented Riemannian three-manifold has a smooth positive orthonormal frame over
the source of its chart.  Two such frames differ by a smooth family of rotation matrices.

* `GaugeAnalysis.HomologySphereFrame.IsFrame`: such frames.
* `GaugeAnalysis.HomologySphereFrame.exists_isFrame`: they exist.
* `GaugeAnalysis.HomologySphereFrame.IsFrame.mulVec_coord`: the change of coordinates.
-/

open Bundle Matrix Module Set
open scoped Manifold ContDiff Topology

noncomputable section

namespace GaugeAnalysis.HomologySphereFrame

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]
  (g : ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
    (fun x : M => TangentSpace (𝓡 3) x))

/-- Vector fields form a smooth positive orthonormal frame on `U`. -/
structure IsFrame (o : Manifold.Orientation (𝓡 3) M) (U : Set M)
    (e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x) : Prop where
  /-- The fields are smooth. -/
  smooth : ∀ k, ContMDiffOn (𝓡 3) (𝓡 3).tangent ∞
    (fun x => (⟨x, e k x⟩ : TangentBundle (𝓡 3) M)) U
  /-- They form positive orthonormal bases. -/
  basis : ∀ x ∈ U, ∃ b : Basis (Fin 3) ℝ (TangentSpace (𝓡 3) x),
    (∀ k, b k = e k x) ∧ (∀ k l, g.inner x (b k) (b l) = if k = l then 1 else 0) ∧
      (b.reindex (finCongr finrank_euclideanSpace_fin.symm)).orientation = o.toFun x

/-- The coordinates of a tangent vector in an orthonormal frame. -/
def coord (e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x) (x : M) (v : TangentSpace (𝓡 3) x) :
    Fin 3 → ℝ :=
  fun k => g.inner x (e k x) v

/-- The matrix of the change between two frames. -/
def change (e e' : Fin 3 → (x : M) → TangentSpace (𝓡 3) x) (x : M) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun k l => g.inner x (e k x) (e' l x)

variable {g} {o : Manifold.Orientation (𝓡 3) M}

/-- **Every point has a frame**, over the source of its chart. -/
theorem exists_isFrame (g : ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
      (fun x : M => TangentSpace (𝓡 3) x)) (o : Manifold.Orientation (𝓡 3) M) (x₀ : M) :
    ∃ e, IsFrame g o (chartAt (EuclideanSpace ℝ (Fin 3)) x₀).source e := by
  obtain ⟨q, hq, hB⟩ := Manifold.exists_orthonormal_frame_inChart g x₀ o
  let φ := extChartAt (𝓡 3) x₀
  let e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x := fun k x =>
    tangentCoordChange (𝓡 3) x₀ x x (q k (φ x))
  refine ⟨e, fun k => ?_, fun x hx => ?_⟩
  · refine ((trivializationAt (EuclideanSpace ℝ (Fin 3))
      (TangentSpace (𝓡 3)) x₀).contMDiffOn_section_baseSet_iff).2 ?_
    refine (((hq k).contMDiffOn).comp (contMDiffOn_extChartAt (I := 𝓡 3) (x := x₀))
      fun x hx => φ.map_source (by rwa [extChartAt_source])).congr fun x hx => ?_
    have hs : x ∈ φ.source := by rw [extChartAt_source]; exact hx
    exact (tangentCoordChange_comp ⟨⟨hs, mem_extChartAt_source x⟩, hs⟩).trans
      (tangentCoordChange_self hs)
  · have hs : x ∈ φ.source := by rwa [extChartAt_source]
    have hleft : φ.symm (φ x) = x := φ.left_inv hs
    have key : ∀ y, y = x → (∃ B : Basis (Fin 3) ℝ (TangentSpace (𝓡 3) y),
        (∀ i, B i = tangentCoordChange (𝓡 3) x₀ y y (q i (φ x))) ∧
          (∀ i j, g.inner y (B i) (B j) = if i = j then 1 else 0) ∧
          (B.reindex (finCongr finrank_euclideanSpace_fin.symm)).orientation = o.toFun y) →
        ∃ b : Basis (Fin 3) ℝ (TangentSpace (𝓡 3) x),
          (∀ k, b k = e k x) ∧ (∀ k l, g.inner x (b k) (b l) = if k = l then 1 else 0) ∧
            (b.reindex (finCongr finrank_euclideanSpace_fin.symm)).orientation = o.toFun x := by
      rintro y rfl h
      exact h
    exact key _ hleft (hB _ (φ.map_source hs))

variable {U U' U'' : Set M} {e e' e'' : Fin 3 → (x : M) → TangentSpace (𝓡 3) x}

/-- The coordinates in an orthonormal basis are scalar products. -/
theorem inner_eq_repr {x : M} {b : Basis (Fin 3) ℝ (TangentSpace (𝓡 3) x)}
    (hb : ∀ k l, g.inner x (b k) (b l) = if k = l then 1 else 0) (v : TangentSpace (𝓡 3) x)
    (k : Fin 3) : g.inner x (b k) v = b.repr v k := by
  conv_lhs => rw [← b.sum_repr v]
  rw [map_sum]
  simp [map_smul, hb]

/-- The coordinates change by the matrix of the change. -/
theorem IsFrame.mulVec_coord (he' : IsFrame g o U' e') {x : M} (hx : x ∈ U')
    (e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x) (v : TangentSpace (𝓡 3) x) :
    change g e e' x *ᵥ coord g e' x v = coord g e x v := by
  obtain ⟨b, hb, ho, -⟩ := he'.basis x hx
  have hv : ∀ l, coord g e' x v l = b.repr v l := fun l => by
    rw [coord, ← hb, inner_eq_repr ho]
  funext k
  simp only [mulVec, dotProduct, change, Matrix.of_apply, hv]
  conv_rhs => rw [coord, ← b.sum_repr v]
  simp [map_sum, hb, mul_comm]

/-- Changes compose. -/
theorem IsFrame.change_mul (he' : IsFrame g o U' e') {x : M} (hx : x ∈ U')
    (e e'' : Fin 3 → (x : M) → TangentSpace (𝓡 3) x) :
    change g e e' x * change g e' e'' x = change g e e'' x := by
  ext k m
  exact congrFun (he'.mulVec_coord hx e (e'' m x)) k

/-- The change from a frame to itself is the identity. -/
theorem IsFrame.change_self (he : IsFrame g o U e) {x : M} (hx : x ∈ U) : change g e e x = 1 := by
  obtain ⟨b, hb, ho, -⟩ := he.basis x hx
  ext k l
  simp [change, ← hb, ho, Matrix.one_apply]

/-- The change between two frames is orthogonal. -/
theorem IsFrame.change_mul_transpose (he : IsFrame g o U e) (he' : IsFrame g o U' e') {x : M}
    (hx : x ∈ U) (hx' : x ∈ U') : change g e e' x * (change g e e' x)ᵀ = 1 := by
  have h : (change g e e' x)ᵀ = change g e' e x := by
    ext k l
    exact g.symm _ _ _
  rw [h, he'.change_mul hx', he.change_self hx]

/-- The change between two positive frames has determinant one. -/
theorem IsFrame.det_change (he : IsFrame g o U e) (he' : IsFrame g o U' e') {x : M}
    (hx : x ∈ U) (hx' : x ∈ U') : (change g e e' x).det = 1 := by
  obtain ⟨b, hb, ho, hp⟩ := he.basis x hx
  obtain ⟨c, hc, hoc, hcp⟩ := he'.basis x hx'
  have heq : change g e e' x = b.toMatrix c := by
    ext k l
    rw [Basis.toMatrix_apply, hc]
    rw [change, Matrix.of_apply, ← hb, inner_eq_repr ho]
  have hpos : 0 < (change g e e' x).det := by
    rw [heq, ← Basis.det_apply]
    have h := hp.trans hcp.symm
    rw [Basis.orientation_reindex, Basis.orientation_reindex,
      (_root_.Orientation.reindex ℝ _ _).injective.eq_iff, Basis.orientation_eq_iff_det_pos] at h
    exact h
  have hsq : (change g e e' x).det * (change g e e' x).det = 1 := by
    conv_lhs => arg 2; rw [← Matrix.det_transpose]
    rw [← Matrix.det_mul, he.change_mul_transpose he' hx hx', Matrix.det_one]
  nlinarith

/-- The change between two frames is smooth. -/
theorem IsFrame.contMDiffOn_change (he : IsFrame g o U e) (he' : IsFrame g o U' e') :
    ContMDiffOn (𝓡 3) 𝓘(ℝ, Fin 3 → Fin 3 → ℝ) ∞ (fun x k l => change g e e' x k l) (U ∩ U') := by
  let _ : RiemannianBundle (fun y : M => TangentSpace (𝓡 3) y) := ⟨g.toRiemannianMetric⟩
  have : IsContMDiffRiemannianBundle (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
      (fun y : M => TangentSpace (𝓡 3) y) := ⟨g.inner, g.contMDiff, fun _ _ _ => rfl⟩
  refine contMDiffOn_pi_space.2 fun k => contMDiffOn_pi_space.2 fun l => ?_
  exact ((he.smooth k).mono inter_subset_left).inner_bundle ((he'.smooth l).mono inter_subset_right)

/-- The coordinates are smooth on the tangent bundle. -/
theorem IsFrame.continuousOn_coord (he : IsFrame g o U e) :
    ContinuousOn (fun p : TangentBundle (𝓡 3) M => coord g e p.proj p.2)
      (TotalSpace.proj ⁻¹' U) := by
  let _ : RiemannianBundle (fun y : M => TangentSpace (𝓡 3) y) := ⟨g.toRiemannianMetric⟩
  have : IsContMDiffRiemannianBundle (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
      (fun y : M => TangentSpace (𝓡 3) y) := ⟨g.inner, g.contMDiff, fun _ _ _ => rfl⟩
  exact continuousOn_pi.2 fun k => (((he.smooth k).comp (Bundle.contMDiff_proj _).contMDiffOn
    fun p hp => hp).inner_bundle contMDiffOn_id).continuousOn

end GaugeAnalysis.HomologySphereFrame

end
