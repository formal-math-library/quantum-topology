/-
Two-forms of almost complex structures on the first piece of an excision cobordism.
-/
import Canon.Lemmas.FurtherProofs.Excision.DenseBody
import Canon.Lemmas.FurtherProofs.Orbifold.Official.FieldDual
import Canon.Lemmas.FurtherProofs.Orbifold.Official.FieldParts
import Canon.Lemmas.FurtherProofs.Orbifold.Official.FrameVectors
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.PlaneForms
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.SameParts

/-!
# Almost complex structures on the first piece

The almost complex structure of a standard excision cobordism carries the direction of the time to
positive multiples of the unit field of the slices, on the first piece.  So its two-form has the
same self-dual part as the two-form of this field, up to positive factors.

## Main results

* `FarTopology.Excision.TorusExcision.StandardCobordism.IsProductField.haveSamePartAt`
-/

open scoped Manifold ContDiff Matrix Quaternion Topology
open Set Filter InstantonWeb GaugeAnalysis
open FarTopology.Excision (ComplexField OrbifoldField)
open FarTopology.Excision.ParallelFrame (spinCLM)
open FurtherProofs.InstantonKnot (fieldForm formProduct formProduct_apply productMatrix)
open FurtherProofs.InstantonKnot.Official (root)
open FurtherProofs FurtherProofs.Orbifold FurtherProofs.Orbifold.Official
open FurtherProofs.Orbifold.OrbifoldSpace

noncomputable section

namespace FarTopology.Excision

/-- A multiple of one of the vectors gives the same multiple of the two-form. -/
private theorem planeForm_smul (v w : Fin 4 → ℝ) (c : ℝ) :
    planeForm v (c • w) = c • planeForm v w := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [planeForm] <;> ring

/-- The self-dual part of a simple two-form which is given in another frame. -/
private theorem exists_selfDual_eq {C G : Matrix (Fin 4) (Fin 4) ℝ} {v : Fin 4 → ℝ}
    {w : PiLp 2 fun _ : Fin 3 => ℝ} {s c : ℝ} (hC : 0 < C.det) (hs : 0 < s) (hc : 0 < c)
    (h : s • planeForm (Pi.single 0 1) v = C * G * Cᵀ)
    (hv : productMatrix (fieldForm w) *ᵥ (Pi.single 0 1 ᵥ* C) = c • v ᵥ* C) :
    ∃ r > (0 : ℝ), PropertyP.selfDual G = r • ⇑w := by
  have hu : IsUnit C := (Matrix.isUnit_iff_isUnit_det C).2 hC.ne'.isUnit
  set V : Fin 4 → ℝ := Pi.single 0 1 ᵥ* C
  have hV0 : 0 < V ⬝ᵥ V := by
    refine lt_of_le_of_ne (Finset.sum_nonneg fun i _ => mul_self_nonneg _) fun h0 => ?_
    have h1 : V = 0 := dotProduct_self_eq_zero.1 h0.symm
    exact hC.ne' (Matrix.det_eq_zero_of_row_eq_zero 0 fun j => by simpa [V] using congrFun h1 j)
  have h1 : s • planeForm V (v ᵥ* C) = C.det • G := by
    refine hu.mul_left_cancel (((Matrix.isUnit_transpose C).2 hu).mul_right_cancel ?_)
    rw [Matrix.mul_smul, Matrix.smul_mul, mul_planeForm_mul, Matrix.mul_smul, Matrix.smul_mul, ← h,
      smul_comm]
  refine ⟨C.det⁻¹ * s * c⁻¹ * (V ⬝ᵥ V), by positivity, funext fun i => ?_⟩
  have h2 : G = (C.det⁻¹ * s * c⁻¹) • planeForm V (productMatrix (fieldForm w) *ᵥ V) := by
    rw [hv, planeForm_smul, smul_smul, inv_mul_cancel_right₀ hc.ne', mul_smul, h1,
      inv_smul_smul₀ hC.ne']
  have h3 := selfDual_planeForm (v := V) w i
  rw [h2, Pi.smul_apply, smul_eq_mul, mul_assoc _ (V ⬝ᵥ V), ← h3]
  simp only [PropertyP.selfDual, Matrix.smul_apply, smul_eq_mul]
  ring

/-- The action on one-forms gives the almost complex structure on the vectors of the frame. -/
private theorem mul_frameMatrix {W : Type} [TopologicalSpace W]
    [ChartedSpace (EuclideanSpace ℝ (Fin 4)) W] [LindelofSpace W] [T2Space W] {K : Set W}
    {A : BifoldAtlas 4 (𝓡 4) W K} {g : BifoldMetric A} {J : ComplexField g} {x : Bifold A}
    {w : PiLp 2 fun _ : Fin 3 => ℝ} (ho : A.IsOriented) (hA : ∀ i, Convex ℝ (A.domain i))
    (h : ∀ u : FrameOneForm A, toForm g hA (J.oneFormI u) x =
      -formProduct ℍ[ℝ] (fieldForm w) (toForm g hA u x)) :
    J.toFun (liftIndex x) (liftCoord x) * frameMatrix g (lift x) =
      -(frameMatrix g (lift x) * productMatrix (fieldForm w)) := by
  have h1 (b : FrameOneForm A) (l : Fin 4) : toForm g hA b x l =
      ∑ μ, frameMatrix g (lift x) μ l • spinValue (b (liftIndex x) (liftCoord x) μ) := by
    rw [toForm_apply g ho hA, coordinates_frame_lift g hA ho]
    exact (map_sum spinCLM _ _).trans (Finset.sum_congr rfl fun μ _ => map_smul spinCLM _ _)
  let q : ℍ[ℝ] := ⟨0, 1, 0, 0⟩
  ext ν l
  let u : FrameOneForm A := fun _ _ μ => (Pi.single ν 1 : Fin 4 → ℝ) μ • skewOf q
  have h2 (μ : Fin 4) : spinValue (u (liftIndex x) (liftCoord x) μ) =
      (Pi.single ν 1 : Fin 4 → ℝ) μ • q :=
    (map_smul spinCLM _ _).trans (congrArg _ (spinValue_skewOf q))
  have h3 (μ : Fin 4) : spinValue (J.oneFormI u (liftIndex x) (liftCoord x) μ) =
      -∑ κ, J.toFun (liftIndex x) (liftCoord x) κ μ • (Pi.single ν 1 : Fin 4 → ℝ) κ • q :=
    (map_neg spinCLM _).trans (congrArg Neg.neg ((map_sum spinCLM _ _).trans
      (Finset.sum_congr rfl fun κ _ => (map_smul spinCLM _ _).trans (congrArg _ (h2 κ)))))
  have h4 (r : ℝ) : (r • q).imI = r := mul_one r
  have h5 (k : Fin 4) : productMatrix (fieldForm w) l k = -productMatrix (fieldForm w) k l := by
    rw [productMatrix_fieldForm]
    fin_cases k <;> fin_cases l <;> simp
  have h6 := congrArg (fun a : PiLp 2 fun _ : Fin 4 => ℍ[ℝ] => (a l).imI) (h u)
  simp only [PiLp.neg_apply, formProduct_apply, h1, h2, h3, ← Finset.sum_neg_distrib, smul_smul,
    ← Finset.sum_smul, ← neg_smul, h4, h5] at h6
  rw [← neg_inj, Matrix.mul_apply, Matrix.neg_apply, Matrix.mul_apply, neg_neg]
  simpa [Pi.single_apply, mul_comm] using h6

namespace TorusExcision.StandardCobordism

section Carried

variable {W Y : Type} [TopologicalSpace W] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) W]
  [LindelofSpace W] [T2Space W] [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [CompactSpace Y] [T2Space Y] {R : Set W} {K : Set Y} {A : BifoldAtlas 4 (𝓡 4) W R}
  {g : BifoldMetric A} {ho : A.IsOriented} {hA : ∀ i, Convex ℝ (A.domain i)}
  {A' : BifoldAtlas 3 (𝓡 3) Y K} {g' : BifoldMetric A'} {ho' : A'.IsOriented}
  {hA' : ∀ i, Convex ℝ (A'.domain i)} {f : ℝ × Y → W} {T : Set Y} {J : ComplexField g}
  {ξ : OrbifoldField g'}

/-- The almost complex structure and the field of the slices in the frames, along a lift. -/
private theorem IsProductField.IsCarriedAlong.vecMul_eq (hJ : IsProductField.IsCarriedAlong f T J ξ)
    {q : ℝ × Bifold A'} (hqT : (q.2 : Y) ∉ T) (hqK : (q.2 : Y) ∉ K)
    (hf : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 4) f (q.1, (q.2 : Y))) {x : Bifold A}
    (hx : (x : W) ∉ R) {l : ℝ × Over A' → Over A}
    (hl : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 4) l (q.1, lift q.2))
    (hlx : l (q.1, lift q.2) = lift x) (h : ∀ᶠ y in 𝓝 (q.1, (lift q.2 : Over A')),
      A.chart (l y).index (l y).coord = f (y.1, A'.chart y.2.index y.2.coord))
    {w : PiLp 2 fun _ : Fin 3 => ℝ} (hw : ∀ u : FrameOneForm A, toForm g hA (J.oneFormI u) x =
      -formProduct ℍ[ℝ] (fieldForm w) (toForm g hA u x)) :
    let C := (metricFrame g' ho' hA').cylinder.cover.derivMatrix (metricFrame g ho hA).cover l
      (q.1, lift q.2)
    ∃ r > (0 : ℝ), productMatrix (fieldForm w) *ᵥ (Pi.single 0 1 ᵥ* C) =
      r • (Fin.cons 0 fun j => -fieldValue hA' ξ q.2 j : Fin 4 → ℝ) ᵥ* C := by
  intro C
  have hx' : A.chart (Over.index (lift x)) (Over.coord (lift x)) = (x : W) :=
    (chart_coord _).trans (proj_lift (X := Bifold A) x)
  have hy : A'.chart (Over.index (lift q.2)) (Over.coord (lift q.2)) = (q.2 : Y) :=
    (chart_coord _).trans (proj_lift (X := Bifold A') q.2)
  have hzm := Over.coord_mem (lift x : Over A)
  have hym := Over.coord_mem (lift q.2 : Over A')
  have hyf : IsFree (A'.axes (Over.index (lift q.2))) (Over.coord (lift q.2)) :=
    not_not.1 fun h => hqK (hy ▸ (A'.chart_mem_iff _ _ hym).2 h)
  have hzf : IsFree (A.axes (Over.index (lift x))) (Over.coord (lift x)) :=
    not_not.1 fun h => hx (hx' ▸ (A.chart_mem_iff _ _ hzm).2 h)
  have h1 := mfderiv_chart_vecMul (g := g) (ho := ho) (hA := hA) (g' := g') (ho' := ho')
    (hA' := hA') hl hlx hf h ((A'.contMDiffAt_chart _ _ hym hyf).mdifferentiableAt (by simp))
    ((A.contMDiffAt_chart _ _ hzm hzf).mdifferentiableAt (by simp))
  have h2 (y : Y) (hy : A'.chart (Over.index (lift q.2)) (Over.coord (lift q.2)) = y)
      (hyT : y ∉ T) (hyK : y ∉ K)
      (hz : A.chart (Over.index (lift x)) (Over.coord (lift x)) = f (q.1, y)) (v : Coord 4)
      (hv : mfderiv 𝓘(ℝ, Coord 4) (𝓡 4) (A.chart (Over.index (lift x))) (Over.coord (lift x)) v =
        mfderiv (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 4) f (q.1, y) ((1 : ℝ), (0 : Coord 3))) :
      ∃ r > (0 : ℝ), mfderiv 𝓘(ℝ, Coord 4) (𝓡 4) (A.chart (Over.index (lift x)))
        (Over.coord (lift x))
        (WithLp.toLp 2 (J.toFun (Over.index (lift x)) (Over.coord (lift x)) *ᵥ ⇑v)) =
          r • mfderiv (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 4) f (q.1, y) ((0 : ℝ), (mfderiv 𝓘(ℝ, Coord 3) (𝓡 3)
            (A'.chart (Over.index (lift q.2))) (Over.coord (lift q.2))
              (ξ.toFun (Over.index (lift q.2)) (Over.coord (lift q.2))) : Coord 3)) := by
    subst hy
    exact hJ _ _ hzm _ _ hym q.1 hyT hyK hz v hv
  have hz : A.chart (Over.index (lift x)) (Over.coord (lift x)) = f (q.1, (q.2 : Y)) := by
    have h3 := h.self_of_nhds
    rwa [hlx, hy] at h3
  -- the directions of the time and of the field
  let L : Coord 3 →L[ℝ] Coord 3 := mfderiv 𝓘(ℝ, Coord 3) (𝓡 3)
    (A'.chart (Over.index (lift q.2))) (Over.coord (lift q.2))
  have h3 : (WithLp.toLp 2 (root (overMetric g') (Over.index (lift q.2)) (Over.coord (lift q.2)) *ᵥ
      fun j : Fin 3 => (Pi.single 0 1 : Fin 4 → ℝ) j.succ) : Coord 3) = 0 := by
    have h4 : (fun j : Fin 3 => (Pi.single 0 1 : Fin 4 → ℝ) j.succ) = 0 := funext fun j => by simp
    rw [h4, Matrix.mulVec_zero, WithLp.toLp_zero]
  obtain ⟨r, hr, h4⟩ := h2 _ hy hqT hqK hz _ ((h1 (Pi.single 0 1)).trans
    (congrArg (mfderiv (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 4) f (q.1, (q.2 : Y)))
      (Prod.ext rfl ((congrArg L h3).trans (map_zero L)))))
  have h5 := (h1 (Fin.cons 0 (fieldValue hA' ξ q.2))).trans
    (congrArg (fun v => (mfderiv (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 4) f (q.1, (q.2 : Y))
      ((0 : ℝ), L (WithLp.toLp 2 v)) : Coord 4)) (root_mulVec_fieldValue hA' ξ q.2))
  -- the same in the frames
  set V : Fin 4 → ℝ := Pi.single 0 1 ᵥ* C
  set c : Fin 4 → ℝ := Fin.cons 0 (fieldValue hA' ξ q.2)
  have h6 : J.toFun (liftIndex x) (liftCoord x) *ᵥ frameMatrix g (lift x) *ᵥ V =
      r • frameMatrix g (lift x) *ᵥ c ᵥ* C :=
    congrArg WithLp.ofLp ((A.bijective_mfderiv _ _ hzm hzf).1 (h4.trans ((congrArg (r • ·)
      h5.symm).trans (map_smul (mfderiv 𝓘(ℝ, Coord 4) (𝓡 4) (A.chart (Over.index (lift x)))
        (Over.coord (lift x))) r _).symm)))
  rw [Matrix.mulVec_mulVec, mul_frameMatrix ho hA hw, Matrix.neg_mulVec, ← Matrix.mulVec_mulVec,
    ← Matrix.mulVec_neg, ← Matrix.mulVec_smul] at h6
  have h7 : (Fin.cons 0 fun j => -fieldValue hA' ξ q.2 j : Fin 4 → ℝ) = -c := funext fun i =>
    Fin.cases neg_zero.symm (fun _ => rfl) i
  refine ⟨r, hr, ?_⟩
  rw [h7, Matrix.neg_vecMul, smul_neg, ← Matrix.mulVec_injective_of_isUnit
    ((Matrix.isUnit_iff_isUnit_det _).2 (det_frameMatrix_pos g (lift x)).ne'.isUnit) h6, neg_neg]

end Carried

variable {X X' : TwistedLink} {D : TorusExcision X X'} {S : D.StandardCobordism}
  [LindelofSpace S.W] {A : BifoldAtlas 4 (𝓡 4) S.W S.surface} {g : BifoldMetric A}
  {J : ComplexField g} {a : TwistedFloerData X (dualClasses D.tori)} {ho : A.IsOriented}
  {hA : ∀ i, Convex ℝ (A.domain i)} {hA' : ∀ i, Convex ℝ (a.atlas.domain i)} {E : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {Z : Type*} {β γ : Z → Matrix (Fin 4) (Fin 4) ℝ} [TopologicalSpace Z]
  [OrbifoldSpace I Z] {T₀ : MetricFrame I Z 4} {e : OpenPartialHomeomorph (Bifold A) Z}

/-- **On the first piece** the two-form `β` of the almost complex structure and a two-form which is
that of the field of the slices have the same self-dual parts. -/
theorem IsProductField.haveSamePartAt (hJ : S.IsProductField J a)
    (he : (metricFrame g ho hA).IsPositive T₀ e) (hβ : IsFieldFrom ho hA J T₀ e β)
    {q : ℝ × Bifold a.atlas} (hq : (q.2 : X.Y) ∉ X.link ∪ D.tori) (hqe : S.body q ∈ e.source)
    {k : OpenPartialHomeomorph (ℝ × Bifold a.atlas) Z} (hk : ∀ᶠ p in 𝓝 q, k p = e (S.body p))
    (hkT : (metricFrame a.metric a.bifold.isOriented hA').cylinder.IsPositive T₀ k)
    (hγ : IsPulledBackAt (metricFrame a.metric a.bifold.isOriented hA').cylinder T₀ k γ q
      (fieldDual hA' a.field q)) :
    HaveSamePartAt (metricFrame g ho hA) T₀ e β γ (S.body q) := by
  obtain ⟨b₁, ⟨f, hf, c₁, hc₁, h1⟩, hJb⟩ := hβ _ hqe
  obtain ⟨f', hf', c₂, hc₂, h2⟩ := hγ
  have hkq : k q = e (S.body q) := hk.self_of_nhds
  have hT : (q.2 : X.Y) ∉ D.tori := fun h => hq (Or.inr h)
  have hL : (q.2 : X.Y) ∉ X.link := fun h => hq (Or.inl h)
  set x : Bifold A := S.body q
  set T := metricFrame g ho hA
  set T' := (metricFrame a.metric a.bifold.isOriented hA').cylinder
  -- a lift of the first piece
  let l : Cover (𝓘(ℝ, ℝ).prod (𝓡 3)) (ℝ × Bifold a.atlas) → Over A := f.symm ∘ f'
  have hmem : f' (lift q) ∈ f.target := by
    rw [hf'.apply_lift, hkq, ← hf.apply_lift]
    exact f.map_source hf.lift_mem_source
  have hlx : l (lift q) = lift x := by
    show f.symm (f' (lift q)) = _
    rw [hf'.apply_lift, hkq, ← hf.apply_lift, f.left_inv hf.lift_mem_source]
  have hld : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 4) l (lift q) :=
    ((hf.contMDiffOn_symm.contMDiffAt (f.open_target.mem_nhds hmem)).comp _
      (hf'.contMDiffAt hf'.lift_mem_source)).mdifferentiableAt (by simp)
  set C := T'.cover.derivMatrix T.cover l (lift q)
  set B := T.cover.derivMatrix T₀.cover f (lift x)
  have hD : T'.cover.derivMatrix T₀.cover f' (lift q) = C * B := by
    have h3 := InstantonKnot.MetricFrame.derivMatrix_comp (T := T₀.cover) (T' := T.cover)
      (T'' := T'.cover) (f := l) (g := f) (x := lift q)
      (hlx ▸ (hf.contMDiffAt hf.lift_mem_source).mdifferentiableAt (by simp)) hld
    rw [hlx] at h3
    refine (InstantonKnot.MetricFrame.derivMatrix_congr ?_).trans h3
    filter_upwards [(f'.isOpen_inter_preimage f.open_target).mem_nhds
      ⟨hf'.lift_mem_source, hmem⟩] with y hy using (f.right_inv hy.2).symm
  have hB : 0 < B.det := he.det_pos hf hf.lift_mem_source
  have hC : 0 < C.det := by
    have h3 := hkT.det_pos hf' hf'.lift_mem_source
    rw [hD, Matrix.det_mul] at h3
    exact pos_of_mul_pos_left h3 hB.le
  obtain ⟨s, hs, h3⟩ : ∃ s > (0 : ℝ), productMatrix (fieldForm (WithLp.toLp 2
      (PropertyP.selfDual b₁))) *ᵥ (Pi.single 0 1 ᵥ* C) =
        s • (Fin.cons 0 fun j => -fieldValue hA' a.field q.2 j : Fin 4 → ℝ) ᵥ* C := by
    have hbody : IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 4) ∞ S.body (q.1, (q.2 : X.Y)) :=
      S.isLocalDiffeomorphOn_body ⟨_, ⟨trivial, hT⟩⟩
    refine hJ.1.vecMul_eq hT hL (hbody.contMDiffAt.mdifferentiableAt (by simp)) ?_ hld hlx ?_ hJb
    · rintro ⟨p, ⟨-, hp⟩, h4⟩
      exact hL (congrArg Prod.snd (S.injOn_body ⟨trivial,
        D.isCollarPair.notMem_coreTori_of_mem_link hp⟩ ⟨trivial, hT⟩ h4) ▸ hp)
    · have h4 := (continuous_proj (I := 𝓘(ℝ, ℝ).prod (𝓡 3)) (X := ℝ × Bifold a.atlas)).tendsto
        (lift q)
      rw [proj_lift] at h4
      filter_upwards [(f'.isOpen_inter_preimage f.open_target).mem_nhds
        ⟨hf'.lift_mem_source, hmem⟩, h4.eventually (hk.and
          (hbody.contMDiffAt.continuousAt.eventually (e.open_source.mem_nhds hqe)))] with y hy h5
      have h6 := hf.symm.proj_apply hy.2
      rw [hf'.proj_apply hy.1, h5.1, e.left_inv h5.2] at h6
      exact (chart_coord _).trans h6
  have h4 : fieldDual hA' a.field q =
      planeForm (Pi.single 0 1) (Fin.cons 0 fun j => -fieldValue hA' a.field q.2 j) := by
    refine (eq_planeForm (transpose_dualForm _) (dualForm_zero _)).trans (congrArg _ ?_)
    funext i
    fin_cases i <;> rfl
  obtain ⟨r, hr, h5⟩ := exists_selfDual_eq (G := B * γ (e x) * Bᵀ) hC hc₂ hs (by
    rw [← h4, h2, hD, hkq]
    simp only [Matrix.transpose_mul, Matrix.mul_assoc]) h3
  refine ⟨f, hf, r / c₁, div_pos hr hc₁, h5.trans ?_⟩
  rw [← h1]
  funext i
  simp only [PropertyP.selfDual, Pi.smul_apply, Matrix.smul_apply, smul_eq_mul]
  field_simp

end TorusExcision.StandardCobordism

end FarTopology.Excision
