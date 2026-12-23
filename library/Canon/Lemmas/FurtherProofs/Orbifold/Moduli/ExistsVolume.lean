/-
The volume of a space of regular solutions exists.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Moduli.InnerCoordinates
import Canon.Lemmas.FurtherProofs.InstantonKnot.Moduli.KernelBasis
import Canon.Lemmas.FurtherProofs.Orbifold.Equation.NearOperator
import Canon.Lemmas.FurtherProofs.Orbifold.Invariance.LevelNumber
import Canon.Lemmas.FurtherProofs.Orbifold.Moduli.KernelFrame

/-!
# The volume of a space of regular solutions
-/

open scoped Manifold ContDiff NNReal ENNReal RealInnerProductSpace Topology
open Set Manifold MeasureTheory Function Module Filter
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold

open FurtherProofs.InstantonKnot (ImaginaryForm exists_continuousOn_orthonormal_ker)

open FurtherProofs.InstantonKnot (exists_coordinates_of_isTranslateChart)

open FurtherProofs.InstantonKnot (exists_isometry_inner_eq imaginaryPart innerCoordinates)

open FurtherProofs.InstantonKnot (innerCoordinates_apply)

open FurtherProofs.InstantonKnot (toForm)

open FurtherProofs.InstantonKnot (toForm_imaginaryPart)

open OrbifoldSpace

namespace Perturbation

open FurtherProofs.InstantonKnot (ImaginaryForm exists_continuousOn_orthonormal_ker)

open FurtherProofs.InstantonKnot (exists_coordinates_of_isTranslateChart)

open FurtherProofs.InstantonKnot (exists_isometry_inner_eq imaginaryPart innerCoordinates)

open FurtherProofs.InstantonKnot (innerCoordinates_apply)

open FurtherProofs.InstantonKnot (toForm)

open FurtherProofs.InstantonKnot (toForm_imaginaryPart)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [MeasurableSpace M]
  [BorelSpace M] [T2Space M] [SigmaCompactSpace M] {T : MetricFrame I M 4} {F : QuaternionBundle T}
  {P : Perturbation F} {A : M → FormSpace}

/-- The value of the variation `i` in the basis of the tangent space. -/
def frameValue (P : Perturbation F) (k : ℕ) (A : M → FormSpace) (i : Fin k) :
    Lp (ImaginaryForm 4) 2 T.volume :=
  F.imaginaryForms.jetValue (F.imaginaryForms.smoothJet (P.problem.frameAt ((), A) k i).2)

omit [T2Space M] [SigmaCompactSpace M] in
/-- The product of a direction with a square integrable form. -/
theorem product_eq_inner (y : Unit × F.imaginaryForms.smoothSections) {w : M → FormSpace}
    {D : Lp (ImaginaryForm 4) 2 T.volume} (hD : (fun x => toForm (D x)) =ᵐ[T.volume] w) :
    P.problem.product () (Problem.direction y) ((), w) =
      ⟪F.imaginaryForms.jetValue (F.imaginaryForms.smoothJet y.2), D⟫ := by
  have h1 (a : M → FormSpace) : (1 : T.Stretch).components a = a := funext fun x =>
    PiLp.ext fun i => by
      have h : (1 : T.Stretch).toFun x = 1 := rfl
      simp [MetricFrame.Stretch.components_apply, h, Matrix.one_apply]
  have h2 : (T.stretch 1).volume = T.volume := by
    have h : (fun x => ENNReal.ofReal ((1 : T.Stretch).toFun x).det⁻¹) = 1 := funext fun x => by
      rw [show (1 : T.Stretch).toFun x = 1 from rfl]
      simp
    rw [MetricFrame.Stretch.volume_stretch, h, withDensity_one]
  have h3 : P.problem.product () (Problem.direction y) ((), w) =
      ⟪toEuclidean (0 : Unit), toEuclidean ()⟫ +
        ∫ x, ⟪(1 : T.Stretch).components (fun x => toForm (y.2.1 x)) x,
          (1 : T.Stretch).components w x⟫ ∂(T.stretch 1).volume := rfl
  rw [h3, map_zero, inner_zero_left, zero_add, h1, h1, h2, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [(MetricBundle.isJet_smoothJet y.2).fst_ae_eq, hD] with x h4 h5
  rw [← h5, toForm.inner_map_map]
  exact congrArg (⟪·, _⟫) h4.symm

/-- The regular connections at which the equation has the index `k`. -/
def IsRegularPoint (P : Perturbation F) (k : ℕ) (A : M → FormSpace) : Prop :=
  ∃ L, P.problem.IsLinearization ((), A) L ∧ L.IsFredholm ∧ L.toLinearMap.index = k ∧ Surjective L

variable {k : ℕ} (h : P.IsRegularPoint k A)
include h

omit [SigmaCompactSpace M] in
/-- Regular connections, in terms of the linearised equation. -/
theorem IsRegularPoint.isFredholm_sliceDeriv (hA : F.IsConnection A) (hb : ∃ K, ∀ x, ‖A x‖ ≤ K)
    {C : ℝ≥0} (hC : F.imaginaryForms.IsEmbedded C) :
    (P.sliceDeriv hA hb hC 0).IsFredholm ∧ Surjective (P.sliceDeriv hA hb hC 0) ∧
      finrank ℝ (P.sliceDeriv hA hb hC 0).ker = k := by
  obtain ⟨L, hL, hF, hi, hs⟩ := h
  let e := ContinuousLinearEquiv.uniqueProd ℝ F.imaginaryForms.jets Unit
  let f := ContinuousLinearEquiv.prodUnique ℝ (Lp (ImaginaryForm 4) 2 T.volume) Unit
  have h1 : P.sliceDeriv hA hb hC 0 =
      f.toContinuousLinearMap ∘L L ∘L e.symm.toContinuousLinearMap :=
    ContinuousLinearMap.ext fun J =>
      (congrArg Prod.fst (linearization_apply hL hA hb hC ((), J))).symm
  obtain ⟨h2, h3⟩ := FloerAnalysis.isFredholm_equiv_comp hF e.symm f
  have h4 : Surjective (f.toContinuousLinearMap ∘L L ∘L e.symm.toContinuousLinearMap) :=
    f.surjective.comp (hs.comp e.symm.surjective)
  rw [h1]
  have h5 := (LinearMap.index_of_surjective h4).symm.trans (h3.trans hi)
  exact ⟨h2, h4, by exact_mod_cast h5⟩

variable (hA : F.theory.IsField A) {C : ℝ≥0} (hC : F.imaginaryForms.IsEmbedded C)
include hA hC

omit [SigmaCompactSpace M] in
theorem IsRegularPoint.isFrameAt : P.problem.IsFrameAt ((), A) (P.problem.frameAt ((), A) k) :=
  let ⟨_, hL, hF, hi, hs⟩ := h
  isFrameAt_frameAt hA hC hL hF hs hi

omit [SigmaCompactSpace M] in
/-- The basis is orthonormal in `L²`. -/
theorem IsRegularPoint.orthonormal : Orthonormal ℝ (P.frameValue k A) :=
  orthonormal_iff_ite.2 fun i j =>
    (product_direction P _ _).symm.trans ((h.isFrameAt hA hC).product_eq i j)

omit [SigmaCompactSpace M] in
/-- It spans the values of the solutions of the linearised problem. -/
theorem IsRegularPoint.span_frameValue : Submodule.span ℝ (range (P.frameValue k A)) =
    (P.problem.linearization ((), A)).toLinearMap.ker.map
      (F.imaginaryForms.jetValue.toLinearMap ∘ₗ .snd ℝ Unit F.imaginaryForms.jets) := by
  have h0 := h.isFrameAt hA hC
  obtain ⟨L, hL, -⟩ := h
  have h1 := congrArg (Submodule.map (F.imaginaryForms.jetValue.toLinearMap ∘ₗ
    F.imaginaryForms.smoothJet ∘ₗ .snd ℝ Unit _)) h0.span_eq
  rw [Submodule.map_span, ← range_comp] at h1
  refine h1.trans (Submodule.ext fun w => ⟨?_, ?_⟩)
  · rintro ⟨y, hy, rfl⟩
    exact ⟨(y.1, F.imaginaryForms.smoothJet y.2), hy, rfl⟩
  · rintro ⟨⟨l, J⟩, hJ, rfl⟩
    have hJ' : P.problem.linearization ((), A) (l, J) = 0 := hJ
    rw [hL.linearization_eq] at hJ'
    obtain ⟨w, rfl⟩ := exists_smoothJet_eq hA.1 hA.2 hC
      (congrArg Prod.fst ((linearization_apply hL hA.1 hA.2 hC (l, J)).symm.trans hJ'))
    exact ⟨(l, w), hJ, rfl⟩

end Perturbation

namespace Perturbation

open FurtherProofs.InstantonKnot (ImaginaryForm exists_continuousOn_orthonormal_ker)

open FurtherProofs.InstantonKnot (exists_coordinates_of_isTranslateChart)

open FurtherProofs.InstantonKnot (exists_isometry_inner_eq imaginaryPart innerCoordinates)

open FurtherProofs.InstantonKnot (innerCoordinates_apply)

open FurtherProofs.InstantonKnot (toForm)

open FurtherProofs.InstantonKnot (toForm_imaginaryPart)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [MeasurableSpace M]
  [BorelSpace M] [T2Space M] [SigmaCompactSpace M] {T : MetricFrame I M 4} {F : QuaternionBundle T}
  {P : Perturbation F} {K : Set (Unit × (M → FormSpace))} [P.problem.IsInvariant K] {k : ℕ}

omit [P.problem.IsInvariant K] [SigmaCompactSpace M] [T2Space M] in
/-- The difference of two solutions at a finite distance. -/
theorem exists_ae_eq_sub {z w : P.problem.SolutionSpace K} (h : edist z w ≠ ⊤) :
    ∃ D : Lp (ImaginaryForm 4) 2 T.volume,
      (fun x => toForm (D x)) =ᵐ[T.volume] w.field - z.field := by
  have h1 := (le_max_right _ _).trans_lt ((Problem.SolutionSpace.edist_eq z w).ge.trans_lt h.lt_top)
  have hz := z.isSolution.isField.1
  have hw := w.isSolution.isField.1
  have h2 : MemLp (fun x => z.field x - w.field x) 2 T.volume :=
    ⟨(hz.1.sub hw.1).stronglyMeasurable.aestronglyMeasurable, (le_max_left _ _).trans_lt h1⟩
  have h3 : MemLp (fun x => imaginaryPart (w.field x - z.field x)) 2 T.volume := by
    refine (imaginaryPart.comp_memLp' h2).neg.ae_eq (ae_of_all _ fun x => ?_)
    show -imaginaryPart (z.field x - w.field x) = _
    rw [← map_neg, neg_sub]
  refine ⟨h3.toLp, ?_⟩
  filter_upwards [h3.coeFn_toLp] with x hx
  rw [hx]
  exact toForm_imaginaryPart fun i => by
    rw [PiLp.sub_apply, Quaternion.re_sub, hw.2, hz.2, sub_zero]

omit [P.problem.IsInvariant K] [T2Space M] [SigmaCompactSpace M] in
/-- The coordinates of solutions at a finite distance. -/
theorem coordinates_eq {z w : P.problem.SolutionSpace K} (h : edist z w ≠ ⊤) :
    Problem.coordinates k z w = WithLp.toLp 2 fun i =>
      ⟪P.frameValue k z.field i, F.theory.difference z.field w.field⟫ := by
  obtain ⟨D, hD⟩ := exists_ae_eq_sub h
  have h1 (i : Fin k) : P.problem.product () (Problem.direction
      (P.problem.frameAt ((), z.field) k i)) ((), w.field - z.field) =
        ⟪P.frameValue k z.field i, D⟫ := product_eq_inner _ hD
  have h2 : Problem.coordinates k z w = WithLp.toLp 2 fun i => P.problem.product ()
      (Problem.direction (P.problem.frameAt ((), z.field) k i)) ((), w.field - z.field) := rfl
  rw [h2, show F.theory.difference z.field w.field = D from Theory.difference_eq hD]
  simp only [h1]

variable (hreg : ∀ z : P.problem.SolutionSpace K, P.IsRegularPoint k z.field) {C : ℝ≥0}
  (hC : F.imaginaryForms.IsEmbedded C)
include hreg hC

variable {W : SliceSpaces F.theory Unit F.imaginaryForms.jets (Lp (ImaginaryForm 4) 2 T.volume)}
  (hW : ∀ a b, ⟪W.embedding () a, W.embedding () b⟫ = ⟪a, b⟫)
  (hS : P.problem.HasSlices W K F.boundedGaugeGroup fun z : P.problem.SolutionSpace K =>
      (z.parameter, z.field))
include hW hS

omit hW hS hreg [P.problem.IsInvariant K] [SigmaCompactSpace M] in
/-- The linearised equation depends continuously on the solution. -/
theorem continuous_sliceDeriv : Continuous fun z : P.problem.SolutionSpace K =>
    P.sliceDeriv z.isSolution.isField.1 z.isSolution.isField.2 hC 0 := by
  suffices h : LipschitzWith (P.linearBound C + 1) fun z : P.problem.SolutionSpace K =>
    P.sliceDeriv z.isSolution.isField.1 z.isSolution.isField.2 hC 0 from h.continuous
  intro y y'
  by_cases h : edist y y' = ⊤
  · rw [h, ENNReal.mul_top (by simp)]
    exact le_top
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ≥0, edist y y' = δ := ⟨_, (ENNReal.coe_toNNReal h).symm⟩
  have h1 : eLpNorm (fun x => y.field x - y'.field x) 4 T.volume ≤ δ := by
    rw [← hδ]
    exact ((le_max_right _ _).trans (le_max_right _ _)).trans
      (Problem.SolutionSpace.edist_eq y y').ge
  have h2 := norm_sliceDeriv_sub_le_of_near (P := P) y'.isSolution.isField.1 y.isSolution.isField.1
    y'.isSolution.isField.2 y.isSolution.isField.2 hC h1
  rw [hδ, edist_nndist, ← ENNReal.coe_mul, ENNReal.coe_le_coe, ← NNReal.coe_le_coe, coe_nndist,
    dist_eq_norm]
  refine h2.trans ?_
  rw [NNReal.coe_mul, NNReal.coe_add]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) δ.2

omit hW hS [P.problem.IsInvariant K] [SigmaCompactSpace M] in
/-- **Orthonormal bases of the tangent spaces** which depend continuously on the solution. -/
theorem exists_continuousOn_frameValue (z : P.problem.SolutionSpace K) : ∃ N ∈ 𝓝 z,
    ∃ e : P.problem.SolutionSpace K → Fin k → Lp (ImaginaryForm 4) 2 T.volume,
      ContinuousOn e N ∧ ∀ y ∈ N, Orthonormal ℝ (e y) ∧
        Submodule.span ℝ (range (e y)) = Submodule.span ℝ (range (P.frameValue k y.field)) := by
  let J := F.imaginaryForms.jetValue
  have hJ : Injective J := F.imaginaryForms.injective_jetValue
  let D (y : P.problem.SolutionSpace K) :=
    P.sliceDeriv y.isSolution.isField.1 y.isSolution.isField.2 hC 0
  have hD (y : P.problem.SolutionSpace K) : Surjective (D y) ∧ FiniteDimensional ℝ (D y).ker ∧
      finrank ℝ (D y).ker = k ∧
        (D y).ker.map J.toLinearMap = Submodule.span ℝ (range (P.frameValue k y.field)) := by
    have hy := y.isSolution.isField
    have h1 := (hreg y).span_frameValue hy hC
    obtain ⟨L, hL, hF, hi, hs⟩ := hreg y
    have h2 (v : Unit × F.imaginaryForms.jets) : L v = (D y v.2, ()) :=
      linearization_apply hL hy.1 hy.2 hC v
    have h3 (v : F.imaginaryForms.jets) : D y v = 0 ↔ L ((), v) = 0 :=
      ⟨fun h => (h2 ((), v)).trans (Prod.ext h rfl),
        fun h => congrArg Prod.fst ((h2 ((), v)).symm.trans h)⟩
    have hF' := hF.finite_ker
    let e : L.ker ≃ₗ[ℝ] (D y).ker :=
      { toFun v := ⟨v.1.2, (h3 _).2 v.2⟩
        map_add' _ _ := rfl
        map_smul' _ _ := rfl
        invFun v := ⟨((), v.1), (h3 _).1 v.2⟩
        left_inv _ := rfl
        right_inv _ := rfl }
    rw [LinearMap.index_of_surjective (f := L.toLinearMap) hs] at hi
    refine ⟨fun f => (hs (f, ())).imp' Prod.snd fun v hv =>
        congrArg Prod.fst ((h2 v).symm.trans hv),
      e.finiteDimensional, e.finrank_eq.symm.trans (by exact_mod_cast hi), ?_⟩
    rw [h1, hL.linearization_eq]
    refine Submodule.ext fun w => ⟨?_, ?_⟩
    · rintro ⟨v, hv, rfl⟩
      exact ⟨((), v), (h3 v).1 hv, rfl⟩
    · rintro ⟨v, hv, rfl⟩
      exact ⟨v.2, (h3 v.2).2 hv, rfl⟩
  have := (hD z).2.1
  obtain ⟨N, hN, e, he, heN⟩ := exists_continuousOn_orthonormal_ker (z₀ := z) (L := D)
    (g := fun _ => (innerSL ℝ).bilinearComp J J) (k := k) (continuous_sliceDeriv hC)
    continuous_const (fun _ v w => real_inner_comm (J w) (J v))
    (fun _ v _ hv => real_inner_self_pos.2 ((map_ne_zero_iff J hJ).2 hv)) (hD z).1 (hD z).2.2.1
  refine ⟨N, hN, fun y i => J (e y i), ?_, fun y hy => ⟨?_, ?_⟩⟩
  · exact continuousOn_pi.2 fun i => J.continuous.comp_continuousOn (continuousOn_pi.1 he i)
  · exact orthonormal_iff_ite.2 (heN y hy).2
  · rw [← (hD y).2.2.2, ← (heN y hy).1, Submodule.map_span, ← range_comp]
    rfl

omit hW hS [P.problem.IsInvariant K] [SigmaCompactSpace M] in
/-- The coordinates for any orthonormal basis of the tangent space, up to a rotation. -/
theorem exists_coordinates_eq {y : P.problem.SolutionSpace K}
    {u : Fin k → Lp (ImaginaryForm 4) 2 T.volume} (hu : Orthonormal ℝ u)
    (h : Submodule.span ℝ (range u) = Submodule.span ℝ (range (P.frameValue k y.field))) :
    ∃ R : EuclideanSpace ℝ (Fin k) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin k),
      ∀ y' : P.problem.SolutionSpace K, edist y y' ≠ ⊤ → Problem.coordinates k y y' =
        R (innerCoordinates u (F.theory.difference y.field y'.field)) := by
  obtain ⟨R, hR⟩ :=
    exists_isometry_inner_eq ((hreg y).orthonormal y.isSolution.isField hC) hu h.symm
  exact ⟨R, fun y' hy => (coordinates_eq hy).trans ((hR _).trans
    (congrArg R (innerCoordinates_apply u _).symm))⟩

omit hW hS in
/-- **Coordinates of the solutions in a slice** are linear up to a rotation. -/
theorem exists_coordinates_of_isSlice {z : P.problem.SolutionSpace K}
    {Ψ : Unit × F.imaginaryForms.jets → Lp (ImaginaryForm 4) 2 T.volume × Unit}
    {U : Set (Unit × F.imaginaryForms.jets)} (h : P.problem.IsSlice W F.boundedGaugeGroup
      (fun z : P.problem.SolutionSpace K => (z.parameter, z.field)) z Ψ U)
    {t : Unit × F.imaginaryForms.jets → P.problem.SolutionSpace K → Prop} (ht0 : t 0 z)
    (ht : ∀ x y y', t x y → t x y' → y = y') (ht' : t = fun x y =>
      F.theory.IsTranslate (z.parameter, z.field) (x.1, W.variation x.2) (y.parameter, y.field)) :
    ∃ N ∈ 𝓝 (0 : Unit × F.imaginaryForms.jets),
      ∃ q : Unit × F.imaginaryForms.jets → Unit × F.imaginaryForms.jets →L[ℝ]
        EuclideanSpace ℝ (Fin k), ContinuousOn q (N ∩ {x | Ψ x = 0}) ∧
        (∀ v, fderiv ℝ Ψ 0 v = 0 → q 0 v = 0 → v = 0) ∧
        ∀ x ∈ N, Ψ x = 0 → ∀ y, t x y → ∃ R : EuclideanSpace ℝ (Fin k) ≃ₗᵢ[ℝ] _,
          ∀ x' ∈ N, ∀ y', t x' y' → Problem.coordinates k y y' = R (q x (x' - x)) := by
  obtain ⟨N, hN, e, he, heN⟩ := exists_continuousOn_frameValue hreg hC z
  subst ht'
  refine exists_coordinates_of_isTranslateChart h.toIsTranslateChart ht0 ht
    (J := F.imaginaryForms.jetValue ∘L W.variation ∘L .snd ℝ Unit F.imaginaryForms.jets)
    (D := fun y y' => F.theory.difference y.field y'.field)
    (fun x y hxy => h.isPart.injective (Prod.ext rfl (F.imaginaryForms.injective_jetValue hxy)))
    (fun x x' y y' hy hy' => (Theory.IsTranslate.difference_eq hy hy').trans
      (congrArg F.theory.bundle.jetValue (map_sub W.variation x'.2 x.2).symm)) hN he
    (fun y hy => exists_coordinates_eq hreg hC (heN y hy).1 (heN y hy).2) fun v hv => ?_
  rw [(heN z (mem_of_mem_nhds hN)).2, (hreg z).span_frameValue z.isSolution.isField hC]
  exact ⟨(ContinuousLinearMap.id ℝ Unit).prodMap W.variation v,
    (h.isPart.apply_eq v).symm.trans ((congrArg _ hv).trans (map_zero _)), rfl⟩

end Perturbation

end FurtherProofs.Orbifold
