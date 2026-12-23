/-
The flow of a segment that ends at a flat form along the fibre.
-/
import Canon.Lemmas.Gauge.SeifertFlow.OperatorFormula.Affine
import Canon.Lemmas.Gauge.SeifertFlow.ScalarEnd.Shift
import Canon.Lemmas.SpectralFlow.StretchedEnd

/-!
# The end at a flat form

Let `Φ` be flat, with parallel values the space `U` and exact closed one-forms, and let `j` be a
skew map of the values commuting with `Φ`, injective on `U`. If the operators twisted by
`Φ + t η ⊗ j`, `0 < t ≤ 1`, have no invariant pairs, then for small fibres the segment from
`Φ + η ⊗ j` to `Φ` has the flow `dim U` if the integral of the curvature is positive, and zero
otherwise.

## Main results

* `Gauge.FibreData.exists_pos_flow_end`: the flow.
-/

open Module Set MeasureTheory
open scoped Manifold ContDiff Bundle RealInnerProductSpace

set_option maxSynthPendingDepth 3

noncomputable section

namespace Gauge.FibreData

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M]
  {g : Bundle.ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
    (fun x : M => TangentSpace (𝓡 3) x)}
  {o : Manifold.Orientation (𝓡 3) M} (D : FibreData g o)
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]

/-- A flat form with the parallel values `U` and exact closed one-forms, and a skew direction of
the values. -/
structure IsFlatEnd (Φ : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] (W →L[ℝ] W))
    (j : W →L[ℝ] W) (U : Submodule ℝ W) : Prop where
  /-- The form is skew. -/
  mem : Φ ∈ skewCoefficients (𝓡 3) M W
  /-- The form is flat. -/
  flat : ∀ x u v, twistedCurvature Φ x u v = 0
  /-- The direction is skew. -/
  skew : ∀ p q, ⟪j p, q⟫ + ⟪p, j q⟫ = 0
  /-- The direction commutes with the form. -/
  comm : ∀ x v w, Φ x v (j w) = j (Φ x v w)
  /-- The direction keeps the parallel values. -/
  map_mem : ∀ c ∈ U, j c ∈ U
  /-- The direction is injective on the parallel values. -/
  injective : ∀ c ∈ U, j c = 0 → c = 0
  /-- The values in `U` are parallel. -/
  parallel : ∀ c ∈ U, ∀ x v, Φ x v c = 0
  /-- Parallel functions have their values in `U`. -/
  parallel_mem : ∀ f : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 0]→L[ℝ] W,
    Manifold.IsSmoothForm (𝓡 3) f → twistedExtDeriv Φ f = 0 → ∃ c ∈ U, ∀ x, f x ![] = c
  /-- Closed one-forms are exact. -/
  exact : ∀ a : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] W, Manifold.IsSmoothForm (𝓡 3) a →
    twistedExtDeriv Φ a = 0 → ∃ f, Manifold.IsSmoothForm (𝓡 3) f ∧ a = twistedExtDeriv Φ f

variable {D} {Φ : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] (W →L[ℝ] W)} {j : W →L[ℝ] W}
  {U : Submodule ℝ W}

omit [T2Space M] [CompactSpace M] in
/-- The calculus of a flat form is flat. -/
theorem IsFlatEnd.d_d (hE : IsFlatEnd Φ j U)
    (hF : ∀ x v, twistedCurvature Φ x (D.field x) v = 0) (hΦ : Manifold.IsSmoothForm (𝓡 3) Φ)
    (f : valuedForms (𝓡 3) M W 0) :
    (D.circleCalculus hF hΦ).d 1 ((D.circleCalculus hF hΦ).d 0 f) = 0 := Subtype.ext <| by
  funext x
  obtain ⟨B, -, -, -⟩ := D.exists_frame finrank_euclideanSpace_fin x
  refine ext_two B fun i => (twistedExtDeriv_twice_zero hΦ f.2 x _ _).trans ?_
  rw [hE.flat]
  rfl

omit [T2Space M] [CompactSpace M] in
/-- The closed one-forms of the calculus at a flat end are exact. -/
theorem IsFlatEnd.exists_d_eq (hE : IsFlatEnd Φ j U)
    (hF : ∀ x v, twistedCurvature Φ x (D.field x) v = 0) (hΦ : Manifold.IsSmoothForm (𝓡 3) Φ)
    (a : valuedForms (𝓡 3) M W 1) (ha : (D.circleCalculus hF hΦ).d 1 a = 0) :
    ∃ f, (D.circleCalculus hF hΦ).d 0 f = a := by
  obtain ⟨f, hf, he⟩ := hE.exact a.1 a.2 (congrArg Subtype.val ha)
  exact ⟨⟨f, hf⟩, Subtype.ext he.symm⟩

omit [T2Space M] [CompactSpace M] in
/-- Parallel functions are constants in `U`. -/
theorem IsFlatEnd.exists_constantForm (hE : IsFlatEnd Φ j U)
    (hF : ∀ x v, twistedCurvature Φ x (D.field x) v = 0) (hΦ : Manifold.IsSmoothForm (𝓡 3) Φ)
    {f : valuedForms (𝓡 3) M W 0} (hf : (D.circleCalculus hF hΦ).d 0 f = 0) :
    ∃ c ∈ U, constantForm M c = f := by
  obtain ⟨c, hc, hfc⟩ := hE.parallel_mem f.1 f.2 (congrArg Subtype.val hf)
  exact ⟨c, hc, Subtype.ext (funext fun x => ext_zero
    ((constantForm_apply c x ![]).trans (hfc x).symm))⟩

/-- The invariant pairs have parallel coefficients. -/
theorem IsFlatEnd.exists_parallel (hE : IsFlatEnd Φ j U)
    (hF : ∀ x v, twistedCurvature Φ x (D.field x) v = 0) (hΦ : Manifold.IsSmoothForm (𝓡 3) Φ)
    (hC : (D.circleCalculus hF hΦ).IsStarInvariant)
    {v : valuedForms (𝓡 3) M W 1 × valuedForms (𝓡 3) M W 3}
    (hL : (D.circleCalculus hF hΦ).liePair v = 0)
    (hH : (D.circleCalculus hF hΦ).horizontalPart v = 0) :
    ∃ f h, (D.circleCalculus hF hΦ).d 0 f = 0 ∧ (D.circleCalculus hF hΦ).d 0 h = 0 ∧
      v = ((D.circleCalculus hF hΦ).wedge 0 f, (D.circleCalculus hF hΦ).star 0 3 h) := by
  let _ := (pairCharts g o W).normedAddCommGroup volume
  let _ := (pairCharts g o W).innerProductSpace volume
  refine CircleCalculus.exists_parallel hC (pairEquiv g o W) (hE.d_d hF hΦ) (hE.exists_d_eq hF hΦ)
    ?_ (D.isSymmetric_curvatureOp hF hΦ hE.mem)
    (fun a b ha hb => sectionInner_eq_zero_of_slots volume (congrArg Subtype.val ha)
      (congrArg Subtype.val hb)) hL hH
  have h := (D.regularOperator_stretchedOp_add_smul hF hΦ D.isStretched_one one_pos hE.mem
    0).isSymmetric
  rw [zero_smul, add_zero] at h
  exact h

/-- At a flat end the invariant pairs are the sections of the parallel values. -/
theorem IsFlatEnd.mem_sup (hE : IsFlatEnd Φ j U)
    (hF : ∀ x v, twistedCurvature Φ x (D.field x) v = 0) (hΦ : Manifold.IsSmoothForm (𝓡 3) Φ)
    (hC : (D.circleCalculus hF hΦ).IsStarInvariant) {p : (pairCharts g o W).SmoothSection}
    (hP : D.fibreOp hF hΦ p = 0) (hH : D.horizontalOp hF hΦ p = 0) :
    p ∈ U.map (D.topSection hF hΦ) ⊔ U.map (D.verticalSection hF hΦ) := by
  obtain ⟨f, h, hf, hh, he⟩ := hE.exists_parallel hF hΦ hC
    (D.liePair_eq_zero_of_fibreOp hF hΦ hP) (D.horizontalPart_eq_zero_of_horizontalOp hF hΦ hH)
  obtain ⟨c, hc, rfl⟩ := hE.exists_constantForm hF hΦ hf
  obtain ⟨c', hc', rfl⟩ := hE.exists_constantForm hF hΦ hh
  refine Submodule.mem_sup.mpr ⟨_, ⟨c', hc', rfl⟩, _, ⟨c, hc, rfl⟩, ?_⟩
  refine (pairEquiv g o W).injective (Eq.trans ?_ he.symm)
  refine ((pairEquiv g o W).map_add _ _).trans (Eq.trans
    (congrArg₂ (· + ·) (D.pairEquiv_topSection hF hΦ c') (D.pairEquiv_verticalSection hF hΦ c)) ?_)
  exact Prod.ext (zero_add _) (add_zero _)

omit [T2Space M] [CompactSpace M] in
/-- The parts on the sections of the parallel values. -/
theorem IsFlatEnd.parts (hE : IsFlatEnd Φ j U)
    (hF : ∀ x v, twistedCurvature Φ x (D.field x) v = 0) (hΦ : Manifold.IsSmoothForm (𝓡 3) Φ)
    (hC : (D.circleCalculus hF hΦ).IsStarInvariant) {p : (pairCharts g o W).SmoothSection}
    (hp : p ∈ U.map (D.topSection hF hΦ) ⊔ U.map (D.verticalSection hF hΦ)) :
    D.fibreOp hF hΦ p = 0 ∧ D.horizontalOp hF hΦ p = 0 := by
  have hd : ∀ c ∈ U, (D.circleCalculus hF hΦ).d 0 (constantForm M c) = 0 := fun c hc =>
    Subtype.ext (twistedExtDeriv_constantForm (hE.parallel c hc))
  have hv : ∀ c ∈ U, D.fibreOp hF hΦ (D.verticalSection hF hΦ c) = 0 ∧
      D.horizontalOp hF hΦ (D.verticalSection hF hΦ c) = 0 := fun c hc => by
    obtain ⟨h1, h2⟩ := CircleCalculus.parts_wedge (hd c hc)
    simp only [fibreOp, horizontalOp, LinearEquiv.conj_apply_apply, LinearEquiv.symm_symm,
      pairEquiv_verticalSection, LinearMap.comp_apply, h1, h2, map_zero, and_self]
  have ht : ∀ c ∈ U, D.fibreOp hF hΦ (D.topSection hF hΦ c) = 0 ∧
      D.horizontalOp hF hΦ (D.topSection hF hΦ c) = 0 := fun c hc => by
    obtain ⟨h1, h2⟩ := CircleCalculus.parts_star hC (hd c hc)
    simp only [fibreOp, horizontalOp, LinearEquiv.conj_apply_apply, LinearEquiv.symm_symm,
      pairEquiv_topSection, LinearMap.comp_apply, h1, h2, map_zero, and_self]
  obtain ⟨_, ⟨c', hc', rfl⟩, _, ⟨c, hc, rfl⟩, rfl⟩ := Submodule.mem_sup.mp hp
  simp only [map_add, (hv c hc).1, (hv c hc).2, (ht c' hc').1, (ht c' hc').2, add_zero, and_self]

/-- The hypotheses of a stretched end at a flat end. -/
theorem IsFlatEnd.isStretchedEnd [Nonempty M] (hE : IsFlatEnd Φ j U)
    (hF : ∀ x v, twistedCurvature Φ x (D.field x) v = 0) (hΦ : Manifold.IsSmoothForm (𝓡 3) Φ)
    (hC : (D.circleCalculus hF hΦ).IsStarInvariant) (hκ : densityIntegral g o D.curvature ≠ 0)
    (hfib : ∀ t ∈ Ioc (0 : ℝ) 1,
      ∀ (hFt : ∀ x v, twistedCurvature (Φ + t • D.verticalForm j) x (D.field x) v = 0)
        (hΨ : Manifold.IsSmoothForm (𝓡 3) (Φ + t • D.verticalForm j)) v,
        (D.circleCalculus hFt hΨ).liePair v = 0 → v = 0)
    {g' : Bundle.ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
      (fun x : M => TangentSpace (𝓡 3) x)} {δ : ℝ} (hg' : D.IsStretched g' δ) (hδ : 0 < δ)
    (hδ1 : δ < 1) :
    letI := (pairCharts g o W).normedAddCommGroup volume
    letI := (pairCharts g o W).innerProductSpace volume
    SpectralFlow.IsStretchedEnd (D.fibreOp hF hΦ) (D.horizontalOp hF hΦ) (D.curvatureOp hF hΦ)
      (D.directionOp hF hΦ j) (U.map (D.topSection hF hΦ)) (U.map (D.verticalSection hF hΦ))
      (if 0 < densityIntegral g o D.curvature then 1 else -1) := by
  let _ := (pairCharts g o W).normedAddCommGroup volume
  let _ := (pairCharts g o W).innerProductSpace volume
  have hmem : ∀ t : ℝ, Φ + t • D.verticalForm j ∈ skewCoefficients (𝓡 3) M W := fun t =>
    add_mem hE.mem (Submodule.smul_mem _ t (D.verticalForm_mem_skewCoefficients hE.skew))
  have hFt : ∀ t : ℝ, ∀ x v,
      twistedCurvature (Φ + t • D.verticalForm j) x (D.field x) v = 0 := fun t =>
    D.twistedCurvature_field hΦ hE.flat hE.comm t
  have hP := fun t : ℝ => (D.parts_shift hF hΦ j (hFt t) (hmem t).1 rfl).1
  exact
    { isOrtho := Submodule.isOrtho_iff_inner_eq.mpr fun a ⟨c, _, hc⟩ b ⟨c', _, hc'⟩ => by
        subst hc hc'
        rw [real_inner_comm]
        exact sectionInner_eq_zero_of_slots volume
          (congrArg Subtype.val (congrArg Prod.snd (D.pairEquiv_verticalSection hF hΦ c')))
          (congrArg Subtype.val (congrArg Prod.fst (D.pairEquiv_topSection hF hΦ c)))
      finrank_eq :=
        (Submodule.equivMapOfInjective _ (D.injective_verticalSection hF hΦ)
            U).finrank_eq.symm.trans
          (Submodule.equivMapOfInjective _ (D.injective_topSection hF hΦ) U).finrank_eq
      apply_eq_zero := fun p hp => hE.parts hF hΦ hC hp
      isSymmetric := D.isSymmetric_curvatureOp hF hΦ hE.mem
      apply_kernel := fun _ ⟨c, _, hc⟩ => hc ▸ D.curvatureOp_topSection hF hΦ c
      exists_bound := D.exists_norm_curvatureOp_le hF hΦ
      sign := D.exists_sign_curvatureOp hF hΦ U hκ
      apply_mem_right := fun _ ⟨c, hc, he⟩ =>
        he ▸ (D.directionOp_topSection hF hΦ j c).symm ▸
          neg_mem ⟨j c, hE.map_mem c hc, rfl⟩
      apply_mem_left := fun _ ⟨c, hc, he⟩ =>
        he ▸ ⟨j c, hE.map_mem c hc, (D.directionOp_verticalSection hF hΦ j c).symm⟩
      injective := fun _ ⟨c, hc, he⟩ h => by
        subst he
        rw [directionOp_topSection, neg_eq_zero,
          map_eq_zero_iff _ (D.injective_verticalSection hF hΦ)] at h
        rw [hE.injective c hc h, map_zero]
      exists_bound_direction :=
        D.exists_norm_directionOp_le hF hΦ j (hFt 1) (hmem 1).1 rfl rfl hC hE.mem (hmem 1)
      regular := fun t _ => D.regularOperator_parts hF hΦ j (hFt t) (hmem t).1 rfl hC (hmem t)
      orthogonal := fun t _ p =>
        D.inner_parts hF hΦ j (hFt t) (hmem t).1 rfl hC (hmem t) hg' hδ hδ1 p
      kernel := fun t ht p hp hp' => by
        rcases ht.1.eq_or_lt with h | htpos
        · rw [← h, zero_smul, add_zero] at hp
          exact hE.mem_sup hF hΦ hC hp hp'
        · have h3 : D.fibreOp (hFt t) (hmem t).1 p = 0 := by
            rw [hP t]
            exact hp
          have h4 : pairEquiv g o W p = 0 := hfib t ⟨htpos, ht.2⟩ (hFt t) (hmem t).1 _
            (D.liePair_eq_zero_of_fibreOp (hFt t) (hmem t).1 h3)
          rw [(pairEquiv g o W).map_eq_zero_iff.mp h4]
          exact zero_mem _ }

/-- **The flow at a flat end.** For small fibres the segment from `Φ + η ⊗ j` to `Φ` has the flow
`dim U` if the integral of the curvature is positive, and zero if it is negative. -/
theorem exists_pos_flow_end [Nonempty M] (hE : IsFlatEnd Φ j U)
    (h₀ : (D.circleCalculus (W := W) D.twistedCurvature_zero
      Manifold.isSmoothForm_zero).IsStarInvariant)
    (hκ : densityIntegral g o D.curvature ≠ 0)
    (hfib : ∀ t ∈ Ioc (0 : ℝ) 1,
      ∀ (hF : ∀ x v, twistedCurvature (Φ + t • D.verticalForm j) x (D.field x) v = 0)
        (hΨ : Manifold.IsSmoothForm (𝓡 3) (Φ + t • D.verticalForm j)) v,
        (D.circleCalculus hF hΨ).liePair v = 0 → v = 0) :
    ∃ ε₀, 0 < ε₀ ∧ ∀ ε ∈ Ioc (0 : ℝ) ε₀,
      ∀ g₂ : Bundle.ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
        (fun x : M => TangentSpace (𝓡 3) x), D.IsStretched g₂ ε →
      ∀ x y : skewCoefficients (𝓡 3) M W, x.1 = Φ + D.verticalForm j → y.1 = Φ →
        letI := (pairCharts g₂ o W).normedAddCommGroup volume
        letI := (pairCharts g₂ o W).innerProductSpace volume
        (pairRealisation g₂ o W).family.flow x y =
          if 0 < densityIntegral g o D.curvature then (finrank ℝ U : ℤ) else 0 := by
  let _ := (pairCharts g o W).normedAddCommGroup volume
  let _ := (pairCharts g o W).innerProductSpace volume
  by_cases hex : ∃ δ, 0 < δ ∧ δ < 1 ∧
      ∃ g' : Bundle.ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
        (fun x : M => TangentSpace (𝓡 3) x), D.IsStretched g' δ
  swap
  · exact ⟨1 / 2, by norm_num, fun ε hε g₂ hg₂ =>
      absurd ⟨ε, hε.1, by linarith [hε.2], g₂, hg₂⟩ hex⟩
  obtain ⟨δ, hδ, hδ1, g', hg'⟩ := hex
  have hΦ : Manifold.IsSmoothForm (𝓡 3) Φ := hE.mem.1
  have hF : ∀ x v, twistedCurvature Φ x (D.field x) v = 0 := fun x v => hE.flat x _ v
  have hC := D.isStarInvariant_of_zero hF hΦ h₀
  have hrank := (Submodule.equivMapOfInjective _ (D.injective_topSection hF hΦ) U).finrank_eq
  obtain ⟨ε₀, hε₀, hflow⟩ := (hE.isStretchedEnd hF hΦ hC hκ hfib hg' hδ hδ1).exists_pos_flow
    (by split_ifs <;> simp)
  refine ⟨ε₀, hε₀, fun ε hε g₂ hg₂ x y hx hy => ?_⟩
  let _ := (pairCharts g₂ o W).normedAddCommGroup volume
  let _ := (pairCharts g₂ o W).innerProductSpace volume
  have he : ∀ a b, ⟪D.stretchEquiv hF hΦ g₂ hε.1.ne' a, D.stretchEquiv hF hΦ g₂ hε.1.ne' b⟫ =
      ε * ⟪a, b⟫ := fun a b => D.sectionInner_stretchSection hF hΦ hg₂ hε.1 volume a b
  obtain ⟨w, hw⟩ : ∃ w : skewCoefficients (𝓡 3) M W, w.1 = D.verticalForm j :=
    ⟨⟨_, D.verticalForm_mem_skewCoefficients hE.skew⟩, rfl⟩
  have hxy : x = y + w := Subtype.ext (by rw [hx, Submodule.coe_add, hy, hw])
  have hval := hflow ε hε ((pairRealisation g₂ o W).family.comapSimilarity
    (D.stretchEquiv hF hΦ g₂ hε.1.ne') hε.1 he) y w fun t =>
      D.model_comapSimilarity hF hΦ j (D.twistedCurvature_field hΦ hE.flat hE.comm t)
        (hΦ.add ((D.isSmoothForm_verticalForm j).const_smul t)) rfl hg₂ hε.1 hC he (y + t • w)
        (by rw [Submodule.coe_add, Submodule.coe_smul, hy, hw])
  rw [SpectralFlow.AffineFamily.flow_comapSimilarity, ← hxy] at hval
  rw [hval, ← hrank]
  rcases hκ.lt_or_gt with h | h <;> simp [h, h.not_gt]
  norm_num

end Gauge.FibreData

end
