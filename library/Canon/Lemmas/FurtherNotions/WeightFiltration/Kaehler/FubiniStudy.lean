/-
The Fubini–Study metric of a smooth projective variety.
-/
import Canon.Lemmas.FurtherNotions.WeightFiltration.Kaehler.ComponentMap
import Canon.Lemmas.FurtherNotions.WeightFiltration.Kaehler.Idempotent
import Canon.Lemmas.FurtherNotions.WeightFiltration.Kaehler.Projection

/-!
# The Fubini–Study metric

The orthogonal projections along the two members of a pair of subspaces immerse a smooth projective
variety in an algebra with a trace, and the induced metric is a Kähler metric.

## Main definitions

* `FurtherNotions.WeightFiltration.orthProjection W`: the orthogonal projection with kernel `W`.

## Main results

* `FurtherNotions.WeightFiltration.exists_isKahler`: a component of a smooth projective variety has a
  Kähler metric.
-/

open Bundle Module Module.Grassmannian Set Topology Filter
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherNotions.WeightFiltration

attribute [local instance] Grassmannian.classicalTopology

/-- The linear map from `ℂ^n` to `ℂ^c` with given rows. -/
def rowMap (n c : ℕ) : (Fin c → Fin n → ℂ) →L[ℂ]
    EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin c) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun A => LinearMap.toContinuousLinearMap
        { toFun := fun x => WithLp.toLp 2 fun i => rowForm A i x.ofLp
          map_add' := fun x y => by ext; simp
          map_smul' := fun k x => by ext; simp }
      map_add' := fun A B => by
        ext x i
        simp [rowForm_apply, add_mul, Finset.sum_add_distrib]
      map_smul' := fun k A => by
        ext x i
        simp [rowForm_apply, Finset.mul_sum, mul_assoc] }

variable {n c : ℕ} {W : Grassmannian ℂ (Fin n → ℂ) c} {A : Fin c → Fin n → ℂ}

/-- The linear map whose rows are a coframe is onto. -/
theorem surjective_rowMap (h : W.IsCoframe (rowForm A)) : Function.Surjective (rowMap n c A) :=
  fun y => by
    obtain ⟨x, hx⟩ := h.pi_surjective y.ofLp
    exact ⟨WithLp.toLp 2 x, PiLp.ext fun i => congrFun hx i⟩

/-- Every point of the Grassmannian has rows that are a coframe. -/
theorem exists_isCoframe_rowForm (W : Grassmannian ℂ (Fin n → ℂ) c) :
    ∃ A : Fin c → Fin n → ℂ, W.IsCoframe (rowForm A) := by
  obtain ⟨_, σ, -, h, -, hσ⟩ := exists_section_coframe W
  exact ⟨σ W, (rowForm_eq_rowForms (σ W)).symm ▸ hσ _ h⟩

/-- The orthogonal projection with kernel `W`. -/
def orthProjection (W : Grassmannian ℂ (Fin n → ℂ) c) :
    EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n) :=
  kerProjection (rowMap n c (exists_isCoframe_rowForm W).choose)

/-- The orthogonal projection with kernel `W` can be computed from any rows that are a coframe of
`W`. -/
theorem orthProjection_eq (h : W.IsCoframe (rowForm A)) :
    orthProjection W = kerProjection (rowMap n c A) := by
  have key : ∀ B : Fin c → Fin n → ℂ, W.IsCoframe (rowForm B) → ∀ x,
      x ∈ LinearMap.ker (rowMap n c B).toLinearMap ↔ x.ofLp ∈ W.toSubmodule := fun B hB x => by
    rw [hB.mem_iff]
    exact ⟨fun hx i => congrArg (fun y : EuclideanSpace ℂ (Fin c) => y i) hx,
      fun hx => PiLp.ext hx⟩
  have hK : LinearMap.ker (rowMap n c (exists_isCoframe_rowForm W).choose).toLinearMap =
      LinearMap.ker (rowMap n c A).toLinearMap := Submodule.ext fun x =>
    (key _ (exists_isCoframe_rowForm W).choose_spec x).trans (key A h x).symm
  rw [orthProjection, kerProjection, kerProjection]
  congr 2

variable {X : SmoothProjectiveVariety} {c : ConnectedComponents X.points}

/-- The two orthogonal projections of a point. -/
def projections (x : Component X c) :
    (EuclideanSpace ℂ (Fin X.dim) →L[ℂ] EuclideanSpace ℂ (Fin X.dim)) ×
      (EuclideanSpace ℂ (Fin X.dim) →L[ℂ] EuclideanSpace ℂ (Fin X.dim)) :=
  (orthProjection x.toPoint.1.1, orthProjection x.toPoint.1.2)

/-- The two orthogonal projections of a point are idempotent. -/
theorem projections_mul_self (x : Component X c) : projections x * projections x = projections x :=
  Prod.ext (kerProjection_mul_self _) (kerProjection_mul_self _)

/-- Holomorphic coframes of the points near `x`. -/
def chartRows (x : Component X c) : (Fin (componentDim X c) → ℂ) →
    Fin X.codimFst ⊕ Fin X.codimSnd → Fin X.dim → ℂ :=
  (isHolomorphicChart_complexChart x).exists_rows.choose

/-- The linear map with the first subspace of a point near `x` as its kernel. -/
def firstMap (x : Component X c) (ζ : EuclideanSpace ℝ (Fin (2 * componentDim X c))) :
    EuclideanSpace ℂ (Fin X.dim) →L[ℂ] EuclideanSpace ℂ (Fin X.codimFst) :=
  rowMap _ _ (chartRows x ((realCoordinates _).symm ζ) ∘ Sum.inl)

/-- The linear map with the second subspace of a point near `x` as its kernel. -/
def secondMap (x : Component X c) (ζ : EuclideanSpace ℝ (Fin (2 * componentDim X c))) :
    EuclideanSpace ℂ (Fin X.dim) →L[ℂ] EuclideanSpace ℂ (Fin X.codimSnd) :=
  rowMap _ _ (chartRows x ((realCoordinates _).symm ζ) ∘ Sum.inr)

variable {x : Component X c} {ζ : EuclideanSpace ℝ (Fin (2 * componentDim X c))}

/-- Complex coordinates of a point of the target of the real chart belong to the target of the
holomorphic chart. -/
theorem mem_complexChart_target (hζ : ζ ∈ (realChart x).target) :
    (realCoordinates _).symm ζ ∈ (complexChart x).target := by
  have h : realCoordinates _ (complexChart x ((realChart x).symm ζ).toPoint) = ζ :=
    (realChart x).right_inv hζ
  rw [← h, ContinuousLinearEquiv.symm_apply_apply]
  exact (complexChart x).map_source (mem_realChart_source.1 ((realChart x).map_target hζ))

/-- The rows given by the chart are rows of the point with these coordinates. -/
theorem isRows_chartRows (hζ : ζ ∈ (realChart x).target) :
    IsRows ((realChart x).symm ζ).toPoint.1 (chartRows x ((realCoordinates _).symm ζ)) := by
  rw [toPoint_realChart_symm x hζ]
  exact (isHolomorphicChart_complexChart x).exists_rows.choose_spec.2 _ (mem_complexChart_target hζ)

/-- The two orthogonal projections of a point near `x` are those along the kernels of the two linear
maps. -/
theorem projections_realChart_symm (hζ : ζ ∈ (realChart x).target) :
    projections ((realChart x).symm ζ) =
      (kerProjection (firstMap x ζ), kerProjection (secondMap x ζ)) :=
  Prod.ext (orthProjection_eq (isRows_chartRows hζ).1) (orthProjection_eq (isRows_chartRows hζ).2)

/-- The rows given by the chart depend holomorphically on the coordinates. -/
theorem differentiableAt_chartRows (hζ : ζ ∈ (realChart x).target) :
    DifferentiableAt ℂ (chartRows x) ((realCoordinates _).symm ζ) :=
  ((isHolomorphicChart_complexChart x).exists_rows.choose_spec.1 _
    (mem_complexChart_target hζ)).differentiableAt
      ((complexChart x).open_target.mem_nhds (mem_complexChart_target hζ))

/-- The first block of rows. -/
def firstRows (n a b : ℕ) : (Fin a ⊕ Fin b → Fin n → ℂ) →L[ℂ] Fin a → Fin n → ℂ :=
  ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (Sum.inl i)

/-- The second block of rows. -/
def secondRows (n a b : ℕ) : (Fin a ⊕ Fin b → Fin n → ℂ) →L[ℂ] Fin b → Fin n → ℂ :=
  ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (Sum.inr i)

/-- The derivative of a linear function of the coframes. -/
theorem hasFDerivAt_comp_chartRows {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G]
    (L : (Fin X.codimFst ⊕ Fin X.codimSnd → Fin X.dim → ℂ) →L[ℂ] G)
    (hζ : ζ ∈ (realChart x).target) :
    HasFDerivAt (fun ζ => L (chartRows x ((realCoordinates _).symm ζ)))
      (((L.comp (fderiv ℂ (chartRows x) ((realCoordinates _).symm ζ))).restrictScalars ℝ).comp
        ((realCoordinates (componentDim X c)).symm : _ →L[ℝ] _)) ζ :=
  ((L.hasFDerivAt.comp _ (differentiableAt_chartRows hζ).hasFDerivAt).restrictScalars ℝ).comp ζ
    (realCoordinates _).symm.hasFDerivAt

/-- A linear function of the coframes is smooth. -/
theorem contDiffAt_comp_chartRows {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G]
    (L : (Fin X.codimFst ⊕ Fin X.codimSnd → Fin X.dim → ℂ) →L[ℂ] G)
    (hζ : ζ ∈ (realChart x).target) :
    ContDiffAt ℝ ∞ (fun ζ => L (chartRows x ((realCoordinates _).symm ζ))) ζ := by
  have h : ContDiffAt ℂ ∞ (chartRows x) ((realCoordinates _).symm ζ) :=
    (StableMappingClass.Moduli.contDiffOn_of_differentiableOn (complexChart x).open_target
      (isHolomorphicChart_complexChart x).exists_rows.choose_spec.1).contDiffAt
        ((complexChart x).open_target.mem_nhds (mem_complexChart_target hζ))
  exact (((L.contDiff.contDiffAt).comp _ h).restrict_scalars ℝ).comp ζ
    (realCoordinates _).symm.contDiff.contDiffAt

/-- The linear map whose kernel is the first subspace is onto. -/
theorem surjective_firstMap (hζ : ζ ∈ (realChart x).target) :
    Function.Surjective (firstMap x ζ) :=
  surjective_rowMap (isRows_chartRows hζ).1

/-- The linear map whose kernel is the second subspace is onto. -/
theorem surjective_secondMap (hζ : ζ ∈ (realChart x).target) :
    Function.Surjective (secondMap x ζ) :=
  surjective_rowMap (isRows_chartRows hζ).2

/-- The projections depend smoothly on the point. -/
theorem contMDiff_projections :
    ContMDiff (𝓡 (2 * componentDim X c)) 𝓘(ℝ, (EuclideanSpace ℂ (Fin X.dim) →L[ℂ]
      EuclideanSpace ℂ (Fin X.dim)) × (EuclideanSpace ℂ (Fin X.dim) →L[ℂ]
        EuclideanSpace ℂ (Fin X.dim))) ∞ (projections : Component X c → _) := by
  intro x
  have hζ : realChart x x ∈ (realChart x).target :=
    (realChart x).map_source (mem_chart_source _ x)
  have h1 := (contDiffAt_kerProjection (surjective_firstMap hζ)).comp _
    (contDiffAt_comp_chartRows ((rowMap _ _).comp (firstRows _ _ _)) hζ)
  have h2 := (contDiffAt_kerProjection (surjective_secondMap hζ)).comp _
    (contDiffAt_comp_chartRows ((rowMap _ _).comp (secondRows _ _ _)) hζ)
  refine ((h1.prodMk h2).contMDiffAt.comp x
    (contMDiffAt_extChartAt (I := 𝓡 (2 * componentDim X c)))).congr_of_eventuallyEq ?_
  filter_upwards [(realChart x).open_source.mem_nhds (mem_chart_source _ x)] with y hy
  have h3 := projections_realChart_symm ((realChart x).map_source hy)
  rwa [(realChart x).left_inv hy] at h3

/-- The derivatives of the projections at a point. -/
theorem modelDeriv_projections (x : Component X c)
    (v : EuclideanSpace ℝ (Fin (2 * componentDim X c))) :
    modelDeriv projections x v =
      (fderiv ℝ (fun ζ => kerProjection (firstMap x ζ)) (realChart x x) v,
        fderiv ℝ (fun ζ => kerProjection (secondMap x ζ)) (realChart x x) v) := by
  have hζ : realChart x x ∈ (realChart x).target :=
    (realChart x).map_source (mem_chart_source _ x)
  have h1 := differentiableAt_kerProjection
    (hasFDerivAt_comp_chartRows ((rowMap _ _).comp (firstRows _ _ _)) hζ) (surjective_firstMap hζ)
  have h2 := differentiableAt_kerProjection
    (hasFDerivAt_comp_chartRows ((rowMap _ _).comp (secondRows _ _ _)) hζ) (surjective_secondMap hζ)
  have hev : projections ∘ (realChart x).symm =ᶠ[𝓝 (realChart x x)]
      fun ζ => (kerProjection (firstMap x ζ), kerProjection (secondMap x ζ)) := by
    filter_upwards [(realChart x).open_target.mem_nhds hζ] with ζ hζ
    exact projections_realChart_symm hζ
  have h3 : fderiv ℝ (projections ∘ (realChart x).symm) (realChart x x) = _ :=
    hev.fderiv_eq.trans (h1.hasFDerivAt.prodMk h2.hasFDerivAt).fderiv
  exact DFunLike.congr_fun h3 v

/-- Rows whose linear map factors through that of other rows are linear combinations of them. -/
theorem eq_sum_of_rowMap_eq {n c : ℕ} {A B : Fin c → Fin n → ℂ}
    {M : EuclideanSpace ℂ (Fin c) →L[ℂ] EuclideanSpace ℂ (Fin c)}
    (h : rowMap n c B = M ∘L rowMap n c A) (i : Fin c) (j : Fin n) :
    B i j = ∑ k, M (EuclideanSpace.single k 1) i * A k j := by
  have h1 : rowForm B i (Pi.single j 1) = M (rowMap n c A (WithLp.toLp 2 (Pi.single j 1))) i :=
    congrArg (fun y : EuclideanSpace ℂ (Fin c) => y i)
      (DFunLike.congr_fun h (WithLp.toLp 2 (Pi.single j 1)))
  have h2 : ∀ y : EuclideanSpace ℂ (Fin c), M y i =
      ∑ k, M (EuclideanSpace.single k 1) i * y k := fun y => by
    conv_lhs => rw [← (EuclideanSpace.basisFun (Fin c) ℂ).sum_repr y]
    simp [mul_comm]
  rw [rowForm_single, h2] at h1
  exact h1.trans (Finset.sum_congr rfl fun k _ => congrArg _ (rowForm_single A k j))

/-- The pair of projections is an immersion. -/
theorem eq_zero_of_modelDeriv_projections {v : EuclideanSpace ℝ (Fin (2 * componentDim X c))}
    (hv : modelDeriv projections x v = 0) : v = 0 := by
  rw [modelDeriv_projections] at hv
  have hζ : realChart x x ∈ (realChart x).target :=
    (realChart x).map_source (mem_chart_source _ x)
  obtain ⟨M₁, h₁⟩ := exists_eq_comp_of_fderiv_eq_zero
    (hasFDerivAt_comp_chartRows ((rowMap _ _).comp (firstRows _ _ _)) hζ) (surjective_firstMap hζ)
      (congrArg Prod.fst hv)
  obtain ⟨M₂, h₂⟩ := exists_eq_comp_of_fderiv_eq_zero
    (hasFDerivAt_comp_chartRows ((rowMap _ _).comp (secondRows _ _ _)) hζ) (surjective_secondMap hζ)
      (congrArg Prod.snd hv)
  set z := (realCoordinates _).symm (realChart x x)
  have hz := mem_complexChart_target hζ
  set u := (realCoordinates _).symm v with hu
  set A := chartRows x z
  have hA := isRows_chartRows hζ
  have hd := differentiableAt_chartRows hζ
  set B := fderiv ℂ (chartRows x) z u with hB
  have hBM : B = Sum.elim (fun i j => ∑ k, M₁ (EuclideanSpace.single k 1) i * A (Sum.inl k) j)
      fun i j => ∑ k, M₂ (EuclideanSpace.single k 1) i * A (Sum.inr k) j := by
    funext i j
    rcases i with i | i
    · exact eq_sum_of_rowMap_eq (B := B ∘ Sum.inl) (A := A ∘ Sum.inl) h₁ i j
    · exact eq_sum_of_rowMap_eq (B := B ∘ Sum.inr) (A := A ∘ Sum.inr) h₂ i j
  obtain ⟨w₁, hw₁⟩ := hA.1.exists_pluckerCoord_ne_zero
  obtain ⟨w₂, hw₂⟩ := hA.2.exists_pluckerCoord_ne_zero
  have hev := eventually_isRows_add_smul (w := Sum.elim w₁ w₂) hA ⟨hw₁, hw₂⟩
    (fun i k => M₁ (EuclideanSpace.single k 1) i, fun i k => M₂ (EuclideanSpace.single k 1) i)
  rw [← hBM] at hev
  obtain ⟨Q, hQ⟩ := (isHolomorphicChart_complexChart x).exists_coord
  have hx := mem_realChart_source.1 ((realChart x).map_target hζ)
  obtain ⟨hQd, -⟩ := hQ _ hx A hA
  have h0 : fderiv ℂ Q A B = 0 := by
    have hl : HasDerivAt (fun t : ℂ => A + t • B) B 0 := by
      simpa using ((hasDerivAt_id (0 : ℂ)).smul_const B).const_add A
    have hQA : HasFDerivAt Q (fderiv ℂ Q A) (A + (0 : ℂ) • B) := by
      simpa using hQd.hasFDerivAt
    refine (hQA.comp_hasDerivAt (0 : ℂ) hl).unique
      ((hasDerivAt_const (0 : ℂ) (complexChart x ((realChart x).symm (realChart x x)).toPoint)
        ).congr_of_eventuallyEq ?_)
    filter_upwards [hev] with t ht
    exact (hQ _ hx _ ht).2
  have h1 : fderiv ℂ Q A B = u := by
    have h2 : Q ∘ chartRows x =ᶠ[𝓝 z] id := by
      filter_upwards [(complexChart x).open_target.mem_nhds hz] with z' hz'
      have h3 := (isHolomorphicChart_complexChart x).exists_rows.choose_spec.2 z' hz'
      exact (hQ _ ((complexChart x).map_target hz') _ h3).2.trans ((complexChart x).right_inv hz')
    exact DFunLike.congr_fun ((hQd.hasFDerivAt.comp z hd.hasFDerivAt).unique
      ((hasFDerivAt_id z).congr_of_eventuallyEq h2)) u
  rw [h0, eq_comm, hu, map_eq_zero_iff _ (realCoordinates _).symm.injective] at h1
  exact h1

/-- The coordinates of `x` belong to the target of the chart around `x`. -/
theorem realChart_self_mem_target (x : Component X c) : realChart x x ∈ (realChart x).target :=
  (realChart x).map_source (mem_chart_source _ x)

/-- The two orthogonal projections of `x` are those along the kernels of the two linear maps at `x`.
-/
theorem projections_eq (x : Component X c) : projections x =
    (kerProjection (firstMap x (realChart x x)), kerProjection (secondMap x (realChart x x))) := by
  have h := projections_realChart_symm (realChart_self_mem_target x)
  rwa [(realChart x).left_inv (mem_chart_source _ x)] at h

/-- A complex linear map in real coordinates. -/
theorem restrictScalars_complexStructure {d : ℕ} {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℂ G] (L : (Fin d → ℂ) →L[ℂ] G) (v : EuclideanSpace ℝ (Fin (2 * d))) :
    ((L.restrictScalars ℝ).comp ((realCoordinates d).symm : _ →L[ℝ] _)) (complexStructure d v) =
      Complex.I • ((L.restrictScalars ℝ).comp ((realCoordinates d).symm : _ →L[ℝ] _)) v := by
  show L ((realCoordinates d).symm (complexStructure d v)) =
    Complex.I • L ((realCoordinates d).symm v)
  rw [complexStructure_apply, ContinuousLinearEquiv.symm_apply_apply, map_smul]

/-- The derivatives of the projections are complex linear on the images of the projections. -/
theorem projections_mul_modelDeriv (x : Component X c)
    (v : EuclideanSpace ℝ (Fin (2 * componentDim X c))) :
    projections x * modelDeriv projections x (complexStructure _ v) =
      Complex.I • (projections x * modelDeriv projections x v) := by
  have hζ := realChart_self_mem_target x
  rw [modelDeriv_projections, modelDeriv_projections, projections_eq]
  exact Prod.ext
    (kerProjection_comp_fderiv
      (hasFDerivAt_comp_chartRows ((rowMap _ _).comp (firstRows _ _ _)) hζ)
      (surjective_firstMap hζ) (restrictScalars_complexStructure _) v)
    (kerProjection_comp_fderiv
      (hasFDerivAt_comp_chartRows ((rowMap _ _).comp (secondRows _ _ _)) hζ)
      (surjective_secondMap hζ) (restrictScalars_complexStructure _) v)

/-- The derivatives of the projections are complex antilinear after the projections. -/
theorem modelDeriv_mul_projections (x : Component X c)
    (v : EuclideanSpace ℝ (Fin (2 * componentDim X c))) :
    modelDeriv projections x (complexStructure _ v) * projections x =
      -Complex.I • (modelDeriv projections x v * projections x) := by
  have hζ := realChart_self_mem_target x
  rw [modelDeriv_projections, modelDeriv_projections, projections_eq]
  exact Prod.ext
    (fderiv_comp_kerProjection
      (hasFDerivAt_comp_chartRows ((rowMap _ _).comp (firstRows _ _ _)) hζ)
      (surjective_firstMap hζ) (restrictScalars_complexStructure _) v)
    (fderiv_comp_kerProjection
      (hasFDerivAt_comp_chartRows ((rowMap _ _).comp (secondRows _ _ _)) hζ)
      (surjective_secondMap hζ) (restrictScalars_complexStructure _) v)

/-- The sum of the real parts of the traces. -/
def pairTrace (m : ℕ) : ((EuclideanSpace ℂ (Fin m) →L[ℂ] EuclideanSpace ℂ (Fin m)) ×
    (EuclideanSpace ℂ (Fin m) →L[ℂ] EuclideanSpace ℂ (Fin m))) →L[ℝ] ℝ :=
  (reTrace m).comp (ContinuousLinearMap.fst ℝ _ _) +
    (reTrace m).comp (ContinuousLinearMap.snd ℝ _ _)

/-- The sum of the real parts of the traces of a product does not depend on the order of the
factors. -/
theorem pairTrace_mul_comm {m : ℕ} (a b : (EuclideanSpace ℂ (Fin m) →L[ℂ]
    EuclideanSpace ℂ (Fin m)) × (EuclideanSpace ℂ (Fin m) →L[ℂ] EuclideanSpace ℂ (Fin m))) :
    pairTrace m (a * b) = pairTrace m (b * a) :=
  congrArg₂ (· + ·) (reTrace_mul_comm a.1 b.1) (reTrace_mul_comm a.2 b.2)

/-- The trace form is positive on the derivatives of the projections in nonzero directions. -/
theorem traceForm_modelDeriv_pos (x : Component X c)
    (v : EuclideanSpace ℝ (Fin (2 * componentDim X c))) (hv : v ≠ 0) :
    0 < traceForm (pairTrace X.dim) (modelDeriv projections x v) (modelDeriv projections x v) := by
  have hζ := realChart_self_mem_target x
  have ha := reTrace_mul_self_nonneg (adjoint_fderiv_kerProjection
    (hasFDerivAt_comp_chartRows ((rowMap _ _).comp (firstRows _ _ _)) hζ)
    (surjective_firstMap hζ) v)
  have hb := reTrace_mul_self_nonneg (adjoint_fderiv_kerProjection
    (hasFDerivAt_comp_chartRows ((rowMap _ _).comp (secondRows _ _ _)) hζ)
    (surjective_secondMap hζ) v)
  have hm := modelDeriv_projections x v
  rw [traceForm_apply, hm]
  refine lt_of_le_of_ne (add_nonneg ha.1 hb.1) fun h0 => hv ?_
  obtain ⟨ha0, hb0⟩ := (add_eq_zero_iff_of_nonneg ha.1 hb.1).1 h0.symm
  exact eq_zero_of_modelDeriv_projections (x := x) (hm.trans (Prod.ext (ha.2 ha0) (hb.2 hb0)))

/-- **The Fubini–Study metric**: every component of a smooth projective variety has a Kähler
metric. -/
theorem exists_isKahler (c : ConnectedComponents X.points) :
    ∃ g : ContMDiffRiemannianMetric (𝓡 (2 * componentDim X c)) ∞
        (EuclideanSpace ℝ (Fin (2 * componentDim X c)))
        (fun x : Component X c => TangentSpace (𝓡 (2 * componentDim X c)) x),
      IsKahler (complexStructure (componentDim X c)) g :=
  ⟨_, isKahler_inducedMetric (P := projections (X := X) (c := c)) complexStructure_complexStructure
    commutesWithCharts_complexStructure contMDiff_projections projections_mul_self
      pairTrace_mul_comm projections_mul_modelDeriv modelDeriv_mul_projections
        traceForm_modelDeriv_pos⟩

end FurtherNotions.WeightFiltration
