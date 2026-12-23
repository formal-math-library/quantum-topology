/-
Images of two-forms under isotopies of a manifold over a bifold.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Orientation
import Canon.Lemmas.FurtherProofs.Orbifold.Official.ProductFields
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.ContinuousForms
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.PlaneForms
import Canon.Manifold.CompactIsotopy

/-!
# Two-forms and isotopies over bifolds

An isotopy of the line times a three-manifold which keeps the points over the singular set is not
smooth over a bifold in normal coordinates.  But the images of a two-form whose kernel contains the
direction of the time are a continuous path.

## Main result

* `FurtherProofs.Orbifold.Official.exists_isFormPath`
-/

open scoped Manifold ContDiff Topology Matrix
open Set Filter InstantonWeb
open FurtherProofs.InstantonKnot (cylinderTurn)

noncomputable section

namespace FurtherProofs.Orbifold.Official

open OrbifoldSpace

section Matrices

/-- The two-form of two vectors in another gauge. -/
private theorem mul_planeForm_transpose {P : Matrix (Fin 4) (Fin 4) ℝ}
    (hP : P ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ) (v w : Fin 4 → ℝ) :
    P * planeForm v w * Pᵀ = planeForm (P *ᵥ v) (P *ᵥ w) := by
  have h1 (v : Fin 4 → ℝ) : (P *ᵥ v) ᵥ* P = v := by
    rw [← Matrix.vecMul_transpose, Matrix.vecMul_vecMul, InstantonKnot.transpose_mul_of_mem hP,
      Matrix.vecMul_one]
  have h2 := mul_planeForm_mul (v := P *ᵥ v) (w := P *ᵥ w) P
  rwa [h1, h1, (Matrix.mem_specialOrthogonalGroup_iff.1 hP).2, one_smul] at h2

/-- A vector in the kernel of a two-form without time components. -/
private def spaceVector (a : Matrix (Fin 4) (Fin 4) ℝ) : Fin 4 → ℝ := ![0, a 2 3, a 3 1, a 1 2]

private theorem cylinderTurn_mulVec_single (P : Matrix (Fin 3) (Fin 3) ℝ) :
    cylinderTurn P *ᵥ Pi.single 0 1 = Pi.single 0 1 := by
  ext i
  cases i using Fin.cases <;> simp

private theorem cylinderTurn_mulVec_spaceVector {P : Matrix (Fin 3) (Fin 3) ℝ}
    (hP : P ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) {a : Matrix (Fin 4) (Fin 4) ℝ}
    (h : aᵀ = -a) (h0 : ∀ i, a 0 i = 0) : cylinderTurn P *ᵥ spaceVector a =
      spaceVector (cylinderTurn P * a * (cylinderTurn P)ᵀ) := by
  have h1 := mul_planeForm_transpose (InstantonKnot.cylinderTurn_mem hP) (Pi.single 0 1)
    (spaceVector a)
  rw [spaceVector, ← eq_planeForm h h0, cylinderTurn_mulVec_single] at h1
  rw [h1]
  refine funext (Fin.cases ?_ fun i => ?_)
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, spaceVector]
  · fin_cases i <;> simp [spaceVector, planeForm]

end Matrices

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [T2Space Y] [LindelofSpace Y] {K : Set Y} {A : BifoldAtlas 3 (𝓡 3) Y K}
  {T : MetricFrame 𝓘(ℝ, Coord 3) (Bifold A) 3} {α : ℝ × Bifold A → Matrix (Fin 4) (Fin 4) ℝ}

private theorem continuousAt_spaceVector (hα : T.cylinder.IsOrientingForm α)
    (h0 : ∀ q i, α q 0 i = 0) {k : T.cylinder.cover.Index} {z : ℝ × Over A}
    (hz : z ∈ T.cylinder.cover.source k) : ContinuousAt (fun z : ℝ × Over A =>
      T.cylinder.cover.turn k z *ᵥ spaceVector (α (z.1, proj z.2))) z := by
  have h1 := (InstantonKnot.MetricBundle.isSmoothAt_iff hz).1
    (InstantonKnot.MetricBundle.IsSmooth.isSmoothAt hα.isSmooth z)
  have h2 (i j : Fin 4) : ContinuousAt (fun z : ℝ × Over A => (T.cylinder.cover.turn k z *
      α (z.1, proj z.2) * (T.cylinder.cover.turn k z)ᵀ) i j) z := by
    have h2 : Continuous fun a : PiLp 2 fun _ : Fin 4 => PiLp 2 fun _ : Fin 4 => ℝ => a i j := by
      fun_prop
    refine (h2.continuousAt.comp h1.continuousAt).congr (.of_forall fun z => ?_)
    exact congrArg (fun a : PiLp 2 fun _ : Fin 4 => PiLp 2 fun _ : Fin 4 => ℝ => a i j)
      (MetricFrame.read_tensor (T := T.cylinder) k (fun z => α (proj z)) z)
  have h3 : ContinuousAt (fun z : ℝ × Over A => spaceVector (T.cylinder.cover.turn k z *
      α (z.1, proj z.2) * (T.cylinder.cover.turn k z)ᵀ)) z := continuousAt_pi.2 fun i => by
    fin_cases i
    exacts [continuousAt_const, h2 2 3, h2 3 1, h2 1 2]
  exact h3.congr (.of_forall fun z => (cylinderTurn_mulVec_spaceVector (T.cover.turn_mem k z.2)
    (hα.transpose_eq _) (h0 _)).symm)

/-- The image of a two-form without time components. -/
private def formImage (T : MetricFrame 𝓘(ℝ, Coord 3) (Bifold A) 3)
    (θ : (ℝ × Y) ≃ₘ⟮𝓘(ℝ, ℝ).prod (𝓡 3), 𝓘(ℝ, ℝ).prod (𝓡 3)⟯ (ℝ × Y))
    (α : ℝ × Bifold A → Matrix (Fin 4) (Fin 4) ℝ) (q : ℝ × Bifold A) : Matrix (Fin 4) (Fin 4) ℝ :=
  planeForm (pushField T.cylinder θ (fun _ => Pi.single 0 1) q)
    (pushField T.cylinder θ (fun q => spaceVector (α q)) q)

section Map

variable {θ : (ℝ × Y) ≃ₘ⟮𝓘(ℝ, ℝ).prod (𝓡 3), 𝓘(ℝ, ℝ).prod (𝓡 3)⟯ (ℝ × Y)}

private theorem formImage_eq (hα : T.cylinder.IsOrientingForm α) (h0 : ∀ q i, α q 0 i = 0)
    {q : ℝ × Bifold A} (h : ∀ w, pushField T.cylinder θ w q = w q) : formImage T θ α q = α q :=
  (congrArg₂ planeForm (h _) (h _)).trans (eq_planeForm (hα.transpose_eq q) (h0 q)).symm

variable [IsManifold (𝓡 3) ∞ Y] (hθK : ∀ q, q.2 ∈ K → θ q = q)
include hθK

/-- The two-form is the pull-back of its image, up to a factor. -/
private theorem exists_mul_formImage_mul {q : ℝ × Y} (hq : q.2 ∉ K) (hα : (α q)ᵀ = -α q)
    (h0 : ∀ i, α q 0 i = 0) : ∃ e, OrbifoldSpace.IsLift (I := 𝓘(ℝ, ℝ).prod 𝓘(ℝ, Coord 3))
      (I' := 𝓘(ℝ, ℝ).prod 𝓘(ℝ, Coord 3)) (productMap A θ) q e ∧
        let B := T.cylinder.cover.derivMatrix T.cylinder.cover e (q.1, lift (X := Bifold A) q.2)
        B * formImage T θ α (θ q) * Bᵀ = B.det • α q := by
  obtain ⟨e, he, h1⟩ := exists_pushField_eq hθK T.cylinder hq
  refine ⟨e, he, ?_⟩
  show _ * planeForm (pushField _ θ _ (θ q)) (pushField _ θ _ (θ q)) * _ = _
  rw [h1, h1, mul_planeForm_mul]
  exact congrArg _ (eq_planeForm hα h0).symm

private theorem formImage_ne_zero (hα : T.cylinder.IsOrientingForm α) (h0 : ∀ q i, α q 0 i = 0)
    (q : ℝ × Y) : formImage T θ α q ≠ 0 := by
  obtain ⟨p, rfl⟩ : ∃ p, θ p = q := ⟨_, θ.apply_symm_apply q⟩
  by_cases hp : p.2 ∈ K
  · rw [hθK p hp, formImage_eq hα h0 fun _ => pushField_of_mem hp]
    exact hα.ne_zero p
  · obtain ⟨e, he, h1⟩ := exists_mul_formImage_mul hθK (T := T) hp (hα.transpose_eq p) (h0 p)
    intro h
    simp only [h, Matrix.mul_zero, Matrix.zero_mul] at h1
    exact smul_ne_zero (he.det_derivMatrix_ne_zero T.cylinder T.cylinder he.lift_mem_source)
      (hα.ne_zero p) h1.symm

/-- **The orientation** is kept off the singular set. -/
private theorem isPositive_restrOpen {C : Set (ℝ × Y)} (hC : IsCompact C)
    (hθC : ∀ q ∉ C, θ q = q) {O : Set (Bifold A)} (hO : IsOpen O) (hOc : IsPreconnected O)
    (hOK : ∀ y ∈ O, (y : Y) ∉ K) {y : Bifold A} (hy : y ∈ O) : T.cylinder.IsPositive T.cylinder
      ((productMap A θ).restrOpen (univ ×ˢ O) (isOpen_univ.prod hO)) := by
  have hCo : IsOpen (X := ℝ × Bifold A) Cᶜ := hC.isClosed.isOpen_compl
  refine MetricFrame.isPositive_of_isPreconnected (fun x hx => ?_)
    ((congrArg IsPreconnected (univ_inter (univ ×ˢ O))).mpr (isPreconnected_univ.prod hOc)) hCo ?_
      (.of_forall fun x hx => ⟨.refl _, mem_univ _, ?_,
        (MetricBundle.trivial T.cylinder ℝ).isIdentification_refl.toIsIdentification.isPositive⟩)
  · obtain ⟨e, he, -⟩ := exists_pushField_eq hθK T.cylinder (hOK _ hx.2.2)
    exact (he.restrOpen (isOpen_univ.prod hO) hx.2).isLocalDiffeomorphAt
  · obtain ⟨t, ht⟩ := (ne_univ_iff_exists_notMem _).1 (hC.image continuous_fst).ne_univ
    exact ⟨(t, y), ⟨mem_univ _, mem_univ _, hy⟩, fun h => ht ⟨_, h, rfl⟩⟩
  · filter_upwards [hCo.mem_nhds hx.2] with z hz using (hθC z hz).symm

end Map

/-- **Images under isotopies** of a two-form without components in the direction of the time. -/
theorem exists_isFormPath [IsManifold (𝓡 3) ∞ Y] (hA : ∀ p ∈ K, A.IsConicalAt p)
    (hK : ∀ p ∈ K, ∃ f : Y → ℂ, (∀ᶠ y in 𝓝 p, ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ f y ∧
      (f y = 0 ↔ y ∈ K)) ∧ Function.Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℂ) f p))
    {α : ℝ × Bifold A → Matrix (Fin 4) (Fin 4) ℝ} (hα : T.cylinder.IsOrientingForm α)
    (h0 : ∀ q i, α q 0 i = 0)
    {Θ : ℝ → (ℝ × Y) ≃ₘ⟮𝓘(ℝ, ℝ).prod (𝓡 3), 𝓘(ℝ, ℝ).prod (𝓡 3)⟯ (ℝ × Y)}
    (hΘ : Manifold.IsCompactlySupportedIsotopy (𝓘(ℝ, ℝ).prod (𝓡 3)) Θ) {V : Set Y} (hV : IsOpen V)
    (hΘV : ∀ s q, q.2 ∈ K ∪ V → Θ s q = q) :
    ∃ (C : Set (ℝ × Bifold A)) (a : ℝ → ℝ × Bifold A → Matrix (Fin 4) (Fin 4) ℝ), IsCompact C ∧
      (∀ q ∈ C, (q.2 : Y) ∉ V) ∧ T.cylinder.IsFormPath C a ∧ a 0 = α ∧
      (∀ s, ∀ q ∉ C, a s q = α q) ∧ ∀ s ∈ Icc (0 : ℝ) 1, ∀ q : ℝ × Bifold A, (q.2 : Y) ∉ K →
        ∃ j : OpenPartialHomeomorph (ℝ × Bifold A) (ℝ × Bifold A), q ∈ j.source ∧
          (∀ p ∈ j.source, j p = Θ s p) ∧ T.cylinder.IsPositive T.cylinder j ∧
            IsPulledBackAt T.cylinder T.cylinder j (a s) q (α q) := by
  obtain ⟨hΘ, hΘ0, C₀, hC₀, hΘC⟩ := hΘ
  have hΘK (s : ℝ) (q : ℝ × Y) (hq : q.2 ∈ K) : Θ s q = q := hΘV s q (.inl hq)
  have ha (s : ℝ) (q : ℝ × Y) (hq : Θ s =ᶠ[𝓝 q] id) : formImage T (Θ s) α q = α q :=
    formImage_eq hα h0 (pushField_of_eventuallyEq (hΘK s) hq)
  have hC (s : ℝ) (q : ℝ × Y) (hq : q ∉ C₀ \ (Prod.snd ⁻¹' V)) : formImage T (Θ s) α q = α q := by
    refine ha s q ?_
    by_cases h : q ∈ C₀
    · filter_upwards [(hV.preimage continuous_snd).mem_nhds (not_not.1 fun h1 => hq ⟨h, h1⟩)]
        with y hy using hΘV s y (.inr hy)
    · filter_upwards [hC₀.isClosed.isOpen_compl.mem_nhds h] with y hy using hΘC s y hy
  refine ⟨C₀ \ (Prod.snd ⁻¹' V), fun s => formImage T (Θ s) α,
    hC₀.diff (hV.preimage continuous_snd), fun q hq => hq.2, ⟨fun {k s z} _ hz => ?_,
      fun _ _ => transpose_planeForm, fun _ _ => pfaffian_planeForm.ge,
        fun {s} q _ => formImage_ne_zero (hΘK s) hα h0 q, fun {s q} _ hq => ?_⟩,
          funext fun q => ha 0 q (hΘ0 ▸ .rfl), hC, fun s _ q hq => ?_⟩
  · have h1 := continuousWithinAt_pushField (R := T.cylinder) hA hK hΘ hΘK (s₀ := s)
      (w := fun _ => Pi.single 0 1) (fun k z _ => continuousAt_const.congr (.of_forall fun z =>
        (cylinderTurn_mulVec_single (T.cover.turn k z.2)).symm)) hz
    have h2 := continuousWithinAt_pushField (R := T.cylinder) hA hK hΘ hΘK (s₀ := s)
      (w := fun q => spaceVector (α q)) (fun k z hz => continuousAt_spaceVector hα h0 hz) hz
    have h3 (q : ℝ × ℝ × Over A) := mul_planeForm_transpose (T.cylinder.cover.turn_mem k q.2)
      (pushField T.cylinder (Θ q.1) (fun _ => Pi.single 0 1) (q.2.1, proj q.2.2))
      (pushField T.cylinder (Θ q.1) (fun q => spaceVector (α q)) (q.2.1, proj q.2.2))
    exact ((continuous_planeForm.continuousAt.comp_continuousWithinAt (h1.prodMk h2)).congr
      (fun q _ => h3 q) (h3 _)).mono (prod_mono (subset_univ _) fun z hz => hz.2)
  · show formImage T (Θ s) α q ∈ segment ℝ (formImage T (Θ 0) α q) (formImage T (Θ 1) α q)
    rw [hC s q hq, hC 0 q hq]
    exact left_mem_segment ℝ _ _
  · have h1 : proj '' (regular : Set (Over A)) ∈ 𝓝 q.2 := by
      have h1 := (isOpenMap_proj (I := 𝓘(ℝ, Coord 3)) (X := Bifold A)).image_mem_nhds
        (isOpen_regular.mem_nhds ((lift_mem_regular_iff_notMem q.2).2 hq))
      rwa [proj_lift] at h1
    have := ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 3)) Y
    obtain ⟨O, ⟨hO, hqO, hOc⟩, hOK⟩ :=
      (LocallyConnectedSpace.open_connected_basis (α := Y) q.2).mem_iff.1 h1
    have hj := isPositive_restrOpen (T := T) (hΘK s) hC₀ (hΘC s) hO hOc.isPreconnected
      (fun y hy => by
        obtain ⟨z, hz, rfl⟩ := hOK hy
        exact (lift_mem_regular_iff_notMem _).1 (lift_mem_regular_iff.2 hz)) hqO
    obtain ⟨e, he, h2⟩ := exists_mul_formImage_mul (hΘK s) (T := T) hq (hα.transpose_eq q) (h0 q)
    have h3 := he.restrOpen (isOpen_univ.prod hO) ⟨mem_univ _, hqO⟩
    exact ⟨(productMap A (Θ s)).restrOpen _ (isOpen_univ.prod hO),
      ⟨mem_univ _, mem_univ _, hqO⟩, fun _ _ => rfl, hj, _, h3, _,
        hj.det_pos h3 h3.lift_mem_source, h2.symm⟩

end FurtherProofs.Orbifold.Official
