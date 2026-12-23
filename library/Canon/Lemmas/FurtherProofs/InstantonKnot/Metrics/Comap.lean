/-
Riemannian metrics carried back along diffeomorphisms, as positive matrices.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.BundleMap
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Gram
import Canon.Lemmas.FurtherProofs.InstantonKnot.Holonomy.Value
import Canon.Lemmas.FurtherProofs.InstantonKnot.Metrics.Family

/-!
# Metrics carried back along diffeomorphisms

A diffeomorphism which keeps the orientation carries a Riemannian metric on the second manifold back
to the first one.  In the frames of the first manifold it is given by positive symmetric matrices,
and the orthonormal frames correspond up to rotations.  Diffeomorphisms and metrics may depend on
parameters.

## Main definitions

* `FurtherProofs.InstantonKnot.MetricFrame.derivMatrix`: the derivative of a map in the frames.
* `FurtherProofs.InstantonKnot.MetricFrame.Stretch.comap`: the metric.

## Main results

* `FurtherProofs.InstantonKnot.MetricFrame.contMDiffAt_derivMatrix`: the derivatives of a smooth
  family of maps.
* `FurtherProofs.InstantonKnot.MetricFrame.Stretch.comapTurn_mem`: the frames correspond up to
  rotations.
* `FurtherProofs.InstantonKnot.MetricFrame.Stretch.comap_eq`: where the map is the identity the
  metric does not change.
* `FurtherProofs.InstantonKnot.MetricFrame.IsSmoothFamily.comap`: smooth families of metrics.
-/

open scoped Manifold ContDiff Topology Matrix MatrixOrder
open Set Manifold Filter

noncomputable section

namespace FurtherProofs.InstantonKnot.MetricFrame

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  [IsManifold I' ∞ N] {n : ℕ} {T : MetricFrame I M n} {T' : MetricFrame I' N n}
  {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- The matrix of the derivative of the map `r` in the frames. -/
def derivMatrix (T' : MetricFrame I' N n) (T : MetricFrame I M n) (r : N → M) (x : N) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => T.coeff j (r x) (mfderiv I' I r x (T'.frame i x))

theorem mfderiv_frame_eq_sum (T' : MetricFrame I' N n) (T : MetricFrame I M n) (r : N → M) (x : N)
    (i : Fin n) :
    mfderiv I' I r x (T'.frame i x) = ∑ j, T'.derivMatrix T r x i j • T.frame j (r x) :=
  (T.sum_coeff_smul _ _).symm

/-- The derivative in two gauges. -/
private theorem coeff_mfderiv_gauge {r : N → M} {k : T.Index} (m : T'.Index) {x : N}
    (hk : r x ∈ T.source k) (i p : Fin n) :
    (T.isLocalFrameOn k).coeff p (r x) (mfderiv I' I r x (∑ l, T'.turn m x i l • T'.frame l x)) =
      (T'.turn m x * T'.derivMatrix T r x * (T.turn k (r x))ᵀ) i p := by
  have h1 (j : Fin n) : T.coeff j (r x) (mfderiv I' I r x (∑ l, T'.turn m x i l • T'.frame l x)) =
      (T'.turn m x * T'.derivMatrix T r x) i j := by
    rw [map_sum, map_sum]
    exact Finset.sum_congr rfl fun l _ => by rw [map_smul, map_smul]; rfl
  rw [T.coeff_gauge hk, Matrix.mul_apply]
  exact Finset.sum_congr rfl fun j _ => by rw [h1, mul_comm]; rfl

variable {r : P → N → M}

section

variable (hr : ContMDiff (𝓘(ℝ, P).prod I') I ∞ fun q : P × N => r q.1 q.2)
include hr

/-- The derivatives of a smooth family of maps along a smooth vector field. -/
private theorem contMDiffAt_mfderiv_apply {v : (x : N) → TangentSpace I' x} {S : Set N}
    (hS : IsOpen S)
    (hv : ContMDiffOn I' I'.tangent ∞ (fun x => (⟨x, v x⟩ : TangentBundle I' N)) S) {q : P × N}
    (hq : q.2 ∈ S) : ContMDiffAt (𝓘(ℝ, P).prod I') I.tangent ∞
      (fun q : P × N => (⟨r q.1 q.2, mfderiv I' I (r q.1) q.2 (v q.2)⟩ : TangentBundle I M)) q := by
  have hX : ContMDiffAt (𝓘(ℝ, P).prod I') (𝓘(ℝ, P).prod I').tangent ∞
      (fun z : P × N => (⟨z, ((0, v z.2) : P × E')⟩ : TangentBundle (𝓘(ℝ, P).prod I') (P × N)))
      q := by
    have h1 : ContMDiff 𝓘(ℝ, P) 𝓘(ℝ, P).tangent ∞
        fun p : P => (⟨p, 0⟩ : TangentBundle 𝓘(ℝ, P) P) :=
      contMDiff_vectorSpace_iff_contDiff.2 (contDiff_const (c := (0 : P)))
    exact contMDiff_equivTangentBundleProd_symm.contMDiffAt.comp q
      ((h1.comp contMDiff_fst).contMDiffAt.prodMk
        ((hv.contMDiffAt (hS.mem_nhds hq)).comp q contMDiffAt_snd))
  refine ((hr.contMDiff_tangentMap (m := ∞) le_rfl).contMDiffAt.comp q hX).congr_of_eventuallyEq
    (.of_forall fun z => ?_)
  have h := mfderiv_prod_eq_add_apply (v := ((0, v z.2) : P × E'))
    (hr.mdifferentiableAt (x := z) (by simp))
  refine Bundle.TotalSpace.ext rfl (heq_of_eq ?_)
  refine Eq.trans ?_ h.symm
  exact ((congrArg (· + _) (map_zero _)).trans (zero_add _)).symm

/-- **The derivatives of a smooth family of maps** are smooth in the gauges. -/
theorem contMDiffAt_derivMatrix [FiniteDimensional ℝ E] {k : T.Index} {m : T'.Index} {q : P × N}
    (hk : r q.1 q.2 ∈ T.source k) (hm : q.2 ∈ T'.source m) (i p : Fin n) :
    ContMDiffAt (𝓘(ℝ, P).prod I') 𝓘(ℝ, ℝ) ∞ (fun q => (T'.turn m q.2 *
      T'.derivMatrix T (r q.1) q.2 * (T.turn k (r q.1 q.2))ᵀ) i p) q := by
  refine (contMDiffAt_coeff_comp (T.isLocalFrameOn k) (T.isOpen_source k)
    (q := fun q : P × N => r q.1 q.2) hk (contMDiffAt_mfderiv_apply hr (T'.isOpen_source m)
      ((T'.isLocalFrameOn m).contMDiffOn i) hm) p).congr_of_eventuallyEq ?_
  filter_upwards [hr.continuous.continuousAt.preimage_mem_nhds ((T.isOpen_source k).mem_nhds hk)]
    with z hz
  exact (coeff_mfderiv_gauge m hz i p).symm

end

/-- The orthonormal frames of the metric `G` which are carried back along `r`. -/
def Stretch.comapMatrix (G : T.Stretch) (T' : MetricFrame I' N n) (r : N → M) (x : N) :
    Matrix (Fin n) (Fin n) ℝ := G.toFun (r x) * (T'.derivMatrix T r x)⁻¹

private theorem det_comapMatrix_pos {G : T.Stretch} {r : N → M} {x : N}
    (h0 : 0 < (T'.derivMatrix T r x).det) : 0 < (G.comapMatrix T' r x).det := by
  rw [Stretch.comapMatrix, Matrix.det_mul, Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
  exact mul_pos (G.det_pos _) (inv_pos.2 h0)

private theorem posDef_transpose_mul {A : Matrix (Fin n) (Fin n) ℝ} (hA : 0 < A.det) :
    (Aᵀ * A).PosDef := by
  simpa using Matrix.PosDef.conjTranspose_mul_self A
    (Matrix.mulVec_injective_iff_isUnit.2 ((Matrix.isUnit_iff_isUnit_det _).2 hA.ne'.isUnit))

/-- The matrices of the metrics which are carried back are smooth. -/
private theorem contMDiffOn_gram [FiniteDimensional ℝ E]
    (hr : ContMDiff (𝓘(ℝ, P).prod I') I ∞ fun q : P × N => r q.1 q.2) {G : P → T.Stretch}
    (hG : IsSmoothFamily G) (h0 : ∀ p x, 0 < (T'.derivMatrix T (r p) x).det) (m : T'.Index)
    (i j : Fin n) : ContMDiffOn (𝓘(ℝ, P).prod I') 𝓘(ℝ, ℝ) ∞ (fun q : P × N => (T'.turn m q.2 *
      (((G q.1).comapMatrix T' (r q.1) q.2)ᵀ * (G q.1).comapMatrix T' (r q.1) q.2) *
        (T'.turn m q.2)ᵀ) i j) (univ ×ˢ T'.source m) := by
  rintro q ⟨-, hm⟩
  refine ContMDiffAt.contMDiffWithinAt ?_
  have hk := T.mem_source_index (r q.1 q.2)
  set k := T.index (r q.1 q.2)
  let K (z : P × N) : Matrix (Fin n) (Fin n) ℝ :=
    T'.turn m z.2 * T'.derivMatrix T (r z.1) z.2 * (T.turn k (r z.1 z.2))ᵀ
  have hKd (z : P × N) : (K z).det = (T'.derivMatrix T (r z.1) z.2).det := by
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose,
      (Matrix.mem_specialOrthogonalGroup_iff.1 (T'.turn_mem m _)).2,
      (Matrix.mem_specialOrthogonalGroup_iff.1 (T.turn_mem k _)).2, one_mul, mul_one]
  let W (z : P × N) : Matrix (Fin n) (Fin n) ℝ := (G z.1).turned k (r z.1 z.2) * (K z)⁻¹
  have hW (z : P × N) : T'.turn m z.2 *
      (((G z.1).comapMatrix T' (r z.1) z.2)ᵀ * (G z.1).comapMatrix T' (r z.1) z.2) *
        (T'.turn m z.2)ᵀ = (W z)ᵀ * W z := by
    have h1 := transpose_mul_of_mem (T.turn_mem k (r z.1 z.2))
    have h2 : (K z)⁻¹ = T.turn k (r z.1 z.2) * (T'.derivMatrix T (r z.1) z.2)⁻¹ *
        (T'.turn m z.2)ᵀ := by
      rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, Matrix.inv_eq_left_inv (T.turn_mul_transpose k _),
        Matrix.inv_eq_left_inv (transpose_mul_of_mem (T'.turn_mem m _)), Matrix.mul_assoc]
    have h3 : W z = T.turn k (r z.1 z.2) * (G z.1).comapMatrix T' (r z.1) z.2 *
        (T'.turn m z.2)ᵀ := by
      calc W z = T.turn k (r z.1 z.2) * (G z.1).toFun (r z.1 z.2) *
            ((T.turn k (r z.1 z.2))ᵀ * T.turn k (r z.1 z.2)) * (T'.derivMatrix T (r z.1) z.2)⁻¹ *
              (T'.turn m z.2)ᵀ := by
            simp only [W, h2, Stretch.turned, Matrix.mul_assoc]
        _ = _ := by
            rw [h1, mul_one]
            simp only [Stretch.comapMatrix, Matrix.mul_assoc]
    calc _ = T'.turn m z.2 * ((G z.1).comapMatrix T' (r z.1) z.2)ᵀ *
          ((T.turn k (r z.1 z.2))ᵀ * T.turn k (r z.1 z.2)) *
            (G z.1).comapMatrix T' (r z.1) z.2 * (T'.turn m z.2)ᵀ := by
          rw [h1, mul_one]
          simp only [Matrix.mul_assoc]
      _ = _ := by
          rw [h3]
          simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
  have hK (a b : Fin n) : ContMDiffAt (𝓘(ℝ, P).prod I') 𝓘(ℝ, ℝ) ∞ (fun z => (K z)⁻¹ a b) q :=
    ContDiffAt.comp_contMDiffAt (f := fun z : P × N => fun a b => K z a b)
      ((PropertyP.contDiffOn_matrix_inv_apply
        (A := fun A : Fin n → Fin n → ℝ => Matrix.of A) (s := {A | (Matrix.of A).det ≠ 0})
        (fun a b => (contDiff_apply_apply ℝ ℝ a b).contDiffOn) (fun A hA => hA) a b).contDiffAt
          ((isOpen_ne.preimage continuous_id.matrix_det).mem_nhds (by
            show (K q).det ≠ 0
            rw [hKd]
            exact (h0 _ _).ne')))
      (contMDiffAt_pi_space.2 fun a => contMDiffAt_pi_space.2 fun b =>
        contMDiffAt_derivMatrix hr hk hm a b)
  have hGt (a b : Fin n) : ContMDiffAt (𝓘(ℝ, P).prod I') 𝓘(ℝ, ℝ) ∞
      (fun z : P × N => (G z.1).turned k (r z.1 z.2) a b) q :=
    ((hG k a b).contMDiffAt ((isOpen_univ.prod (T.isOpen_source k)).mem_nhds ⟨mem_univ _, hk⟩)).comp
      (f := fun z : P × N => (z.1, r z.1 z.2)) q (contMDiffAt_fst.prodMk hr.contMDiffAt)
  have hWs (a b : Fin n) : ContMDiffAt (𝓘(ℝ, P).prod I') 𝓘(ℝ, ℝ) ∞ (fun z => W z a b) q := by
    simp only [W, Matrix.mul_apply]
    exact contMDiffAt_finsetSum fun c _ => (hGt a c).mul (hK c b)
  exact (contMDiffAt_finsetSum (t := Finset.univ) fun c _ =>
    (hWs c i).mul (hWs c j)).congr_of_eventuallyEq
      (.of_forall fun z => congrFun (congrFun (hW z) i) j)

variable [FiniteDimensional ℝ E]

/-- **The metric `G`, carried back** along a map whose derivatives keep the orientation. -/
def Stretch.comap (G : T.Stretch) {r : N → M} (hr : ContMDiff I' I ∞ r)
    (h0 : ∀ x, 0 < (T'.derivMatrix T r x).det) : T'.Stretch :=
  .ofGram T' (fun x => (G.comapMatrix T' r x)ᵀ * G.comapMatrix T' r x)
    (fun x => posDef_transpose_mul (det_comapMatrix_pos (h0 x))) fun m i j =>
      (contMDiffOn_gram (P := ℝ) (r := fun _ => r) (hr.comp contMDiff_snd)
        (isSmoothFamily_const G) (fun _ => h0) m i j).comp (f := fun x : N => ((0 : ℝ), x))
          (contMDiff_const.prodMk contMDiff_id).contMDiffOn fun _ hx => ⟨mem_univ _, hx⟩

section

variable (G : T.Stretch) {r : N → M} (hr : ContMDiff I' I ∞ r)
  (h0 : ∀ x, 0 < (T'.derivMatrix T r x).det)

theorem Stretch.posDef_comap (x : N) : ((G.comap hr h0).toFun x).PosDef :=
  posDef_sqrt (posDef_transpose_mul (det_comapMatrix_pos (h0 x)))

/-- The rotations by which the frames of the two metrics correspond. -/
def Stretch.comapTurn (x : N) : Matrix (Fin n) (Fin n) ℝ :=
  (G.comap hr h0).toFun x * T'.derivMatrix T r x * (G.toFun (r x))⁻¹

theorem Stretch.comap_mul_derivMatrix (x : N) : (G.comap hr h0).toFun x * T'.derivMatrix T r x =
    G.comapTurn hr h0 x * G.toFun (r x) := by
  rw [comapTurn, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (G.det_pos _).ne'.isUnit, mul_one]

/-- **The frames of the two metrics correspond up to rotations.** -/
theorem Stretch.comapTurn_mem (x : N) :
    G.comapTurn hr h0 x ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ := by
  set C := G.comapMatrix T' r x with hC
  set G' := (G.comap hr h0).toFun x with hG'
  have hd : 0 < C.det := det_comapMatrix_pos (h0 x)
  have hp : (Cᵀ * C).PosDef := posDef_transpose_mul hd
  have h1 : G' * G' = Cᵀ * C := CFC.sqrt_mul_sqrt_self _ hp.posSemidef.nonneg
  have h2 : G'ᵀ = G' := by simpa using (G.posDef_comap hr h0 x).isHermitian.eq
  have h3 : G.comapTurn hr h0 x = G' * C⁻¹ := by
    rw [comapTurn, ← hG', hC, comapMatrix, Matrix.mul_inv_rev,
      Matrix.nonsing_inv_nonsing_inv _ (h0 x).ne'.isUnit, Matrix.mul_assoc]
  refine Matrix.mem_specialOrthogonalGroup_iff.2
    ⟨(Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).2 ?_, ?_⟩
  · calc (G.comapTurn hr h0 x)ᵀ * G.comapTurn hr h0 x = (C⁻¹)ᵀ * (G' * G') * C⁻¹ := by
          rw [h3, Matrix.transpose_mul, h2]
          simp only [Matrix.mul_assoc]
      _ = (C * C⁻¹)ᵀ * (C * C⁻¹) := by
          rw [h1, Matrix.transpose_mul]
          simp only [Matrix.mul_assoc]
      _ = 1 := by rw [Matrix.mul_nonsing_inv _ hd.ne'.isUnit, Matrix.transpose_one, one_mul]
  · have h4 := congrArg Matrix.det h1
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose] at h4
    have h5 : G'.det = C.det := by
      have := (G.comap hr h0).det_pos x
      nlinarith
    rw [h3, Matrix.det_mul, Matrix.det_nonsing_inv, Ring.inverse_eq_inv', h5,
      mul_inv_cancel₀ hd.ne']

end

/-- **Smooth families of metrics**, carried back along smooth families of maps. -/
theorem IsSmoothFamily.comap {G : P → T.Stretch} (hG : IsSmoothFamily G)
    (hr : ContMDiff (𝓘(ℝ, P).prod I') I ∞ fun q : P × N => r q.1 q.2)
    (hr' : ∀ p, ContMDiff I' I ∞ (r p)) (h0 : ∀ p x, 0 < (T'.derivMatrix T (r p) x).det) :
    IsSmoothFamily fun p => (G p).comap (hr' p) (h0 p) := fun m i j => by
  have hp (q : P × N) := posDef_transpose_mul (det_comapMatrix_pos (G := G q.1) (h0 q.1 q.2))
  refine (contMDiffOn_sqrt (fun a b => contMDiffOn_gram hr hG h0 m a b) (fun q _ => ?_) i j).congr
    fun q _ => by
      rw [sqrt_conj (T'.turn_mem m q.2) (hp q)]
      rfl
  have h := T'.turn_mem m q.2
  simpa using (hp q).mul_mul_conjTranspose_same (B := T'.turn m q.2)
    (Matrix.vecMul_injective_iff_isUnit.2 (IsUnit.of_mul_eq_one_right _ (transpose_mul_of_mem h)))

section

variable {r : M → M} {x : M} (hrx : r =ᶠ[𝓝 x] id)
include hrx

omit [FiniteDimensional ℝ E] in
/-- Where a map is the identity its derivative is, too. -/
theorem derivMatrix_eq_one : T.derivMatrix T r x = 1 := by
  refine T.eq_of_sum_smul_frame_eq (x := x) fun i => ?_
  have h1 := mfderiv_frame_eq_sum T T r x i
  have h2 : (mfderiv I I r x (T.frame i x) : E) = T.frame i x := by
    rw [hrx.mfderiv_eq]
    exact congrArg (fun L : E →L[ℝ] E => L (T.frame i x)) (mfderiv_id (I := I) (x := x))
  rw [h2, hrx.eq_of_nhds] at h1
  refine h1.symm.trans ?_
  simp [Matrix.one_apply]

/-- Where the map is the identity the metric does not change. -/
theorem Stretch.comap_eq (G : T.Stretch) (hr : ContMDiff I I ∞ r)
    (h0 : ∀ x, 0 < (T.derivMatrix T r x).det) (hG : (G.toFun x).PosDef) :
    (G.comap hr h0).toFun x = G.toFun x := by
  have h1 : G.comapMatrix T r x = G.toFun x := by
    rw [comapMatrix, derivMatrix_eq_one hrx, inv_one, mul_one, hrx.eq_of_nhds, id]
  show CFC.sqrt ((G.comapMatrix T r x)ᵀ * G.comapMatrix T r x) = _
  have h2 : (G.toFun x)ᵀ = G.toFun x := by simpa using hG.isHermitian.eq
  rw [h1, h2]
  exact CFC.sqrt_unique rfl hG.posSemidef.nonneg

end

end FurtherProofs.InstantonKnot.MetricFrame
