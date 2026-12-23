/-
The values of forms in oriented parametrisations of the solutions of a family.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Moduli.FamilyDirections
import Canon.Lemmas.FurtherProofs.InstantonKnot.Moduli.FamilyVolume
import Canon.Lemmas.FurtherProofs.InstantonKnot.Moduli.SmoothChart

/-!
# Forms in positive families of solutions

On a closed four-manifold the derivatives of a positive family of solutions are tangent vectors up
to gauge directions, and the family has the orientation of the tangent spaces.  So a form which
vanishes on gauge directions has the same values on the derivatives and for the volume.

## Main results

* `FurtherProofs.InstantonKnot.Family.Signs.IsPositiveFamily.isPositiveChart`
* `FurtherProofs.InstantonKnot.Family.Signs.IsPositiveFamily.exists_isDensityChart`
-/

open scoped Manifold ContDiff NNReal RealInnerProductSpace Quaternion
open Set Manifold MeasureTheory Function Module
open FurtherProofs.PropertyP (FormSpace)
open FurtherProofs.PropertyP.Invariance (OrbitSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot.Family

open Problem.SolutionSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M] {T : MetricFrame I M 4}
  {F : QuaternionBundle T} {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
  [FiniteDimensional ℝ Λ] {P : Family F Λ} {K : Set (Λ × (M → FormSpace))} {k : ℕ}
  {V : Set (EuclideanSpace ℝ (Fin k))}
  {γ : EuclideanSpace ℝ (Fin k) → (P.problem fun _ _ => ()).SolutionSpace K}

/-- A sign that is that of a number. -/
private theorem mul_abs_eq_of_mul_sign {a : ℤ} {d : ℝ} (h : a * SignType.sign d = 1) :
    a * |d| = d := by
  obtain hd | rfl | hd := lt_trichotomy d 0
  · obtain rfl : a = -1 := by
      rw [sign_neg hd] at h
      simpa [neg_eq_iff_eq_neg] using h
    rw [abs_of_neg hd]
    simp
  · simp
  · obtain rfl : a = 1 := by
      rw [sign_pos hd] at h
      simpa using h
    rw [abs_of_pos hd]
    simp

/-- The remainder of a vector is orthogonal to an orthonormal basis. -/
private theorem inner_sub_eq_zero {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    {f : Fin k → X} (hf : Orthonormal ℝ f) {u : X} (hu : u ∈ Submodule.span ℝ (range f)) (w : X) :
    ⟪u, w - ∑ i, innerCoordinates f w i • f i⟫ = 0 := by
  induction hu using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨i, rfl⟩ := hu
    rw [inner_sub_right, hf.inner_right_fintype, innerCoordinates_apply, sub_self]
  | zero => exact inner_zero_left _
  | add u v _ _ hu hv => rw [inner_add_left, hu, hv, add_zero]
  | smul a u _ hu => rw [real_inner_smul_left, hu, mul_zero]

/-- The orthogonal projection of a vector to the tangent space at a regular solution. -/
private theorem exists_tangentPart {C : ℝ≥0} (hC : F.imaginaryForms.IsEmbedded C)
    {z : Λ × (M → FormSpace)} (hz : (P.problem fun _ _ => ()).IsSolution z)
    (hreg : P.IsRegularPair k z) (x : Λ × Lp (ImaginaryForm 4) 2 T.volume) :
    ∃ B : Λ × F.imaginaryForms.smoothSections,
      B = ∑ i, innerCoordinates (P.frameVector k z) (P.pairMap z.1 x) i •
        (P.problem fun _ _ => ()).frameAt z k i ∧
      P.linearEquation z (jetMap F Λ B) = 0 ∧ ∀ y, P.linearEquation z y = 0 →
        P.product z.1 (valueMap F Λ y) (x - valueMap F Λ (jetMap F Λ B)) = 0 := by
  refine ⟨_, rfl, (hreg.span_jetMap hC hz).le ?_, fun y hy => ?_⟩
  · rw [map_sum]
    exact Submodule.sum_mem _ fun i _ => by
      rw [map_smul]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (mem_range_self i))
  · have h1 : P.pairMap z.1 (valueMap F Λ y) ∈ Submodule.span ℝ (range (P.frameVector k z)) :=
      (hreg.span_frameVector hC hz).ge ⟨y, hy, rfl⟩
    rw [← P.inner_pairMap, map_sub]
    simp only [map_sum, map_smul]
    exact inner_sub_eq_zero (hreg.orthonormal hC hz) h1 _

omit [I.Boundaryless] [T2Space M] [CompactSpace M] [FiniteDimensional ℝ Λ] in
/-- The derivatives of a family of solutions are imaginary. -/
private theorem toForm_imaginaryPart_variation (hV : IsOpen V)
    (hf : F.forms.IsSmoothFamily V fun s => (γ s).field) {s : EuclideanSpace ℝ (Fin k)} (hs : s ∈ V)
    (v : EuclideanSpace ℝ (Fin k)) (x : M) :
    toForm (imaginaryPart (InstantonKnot.variation (fun u => (γ u).field) s v x)) =
      InstantonKnot.variation (fun u => (γ u).field) s v x := by
  have h1 := (((hf.contDiffOn x).contDiffAt (hV.mem_nhds hs)).differentiableAt
    (by simp)).hasFDerivAt
  exact DFunLike.congr_fun (((toForm.toContinuousLinearMap ∘L imaginaryPart).hasFDerivAt.comp s
    h1).unique (h1.congr_of_eventuallyEq (.of_forall fun u =>
      toForm_imaginaryPart ((γ u).isSolution.isField.1.2 x)))) v

/-- **The derivatives of a smooth family of solutions** are tangent vectors up to gauge
directions. -/
private theorem exists_gaugePart (hV : IsOpen V)
    (hf : F.forms.IsSmoothFamily V fun s => (γ s).field)
    (hp : ContDiffOn ℝ ∞ (fun s => (γ s).parameter) V) {s : EuclideanSpace ℝ (Fin k)} (hs : s ∈ V)
    (hreg : P.IsRegularPair k ((γ s).parameter, (γ s).field)) {D : ℝ≥0}
    (hD : F.HasGap (γ s).field D) (v : EuclideanSpace ℝ (Fin k)) :
    ∃ ξ : M → ℍ[ℝ], F.IsSmooth ξ ∧ (∀ x, (ξ x).re = 0) ∧
      Problem.derivative γ s v = ∑ i, Problem.transition γ s v i • Problem.direction
        ((P.problem fun _ _ => ()).frameAt ((γ s).parameter, (γ s).field) k i) +
          (0, F.covForm (γ s).field ξ) := by
  obtain ⟨C, hC⟩ := F.imaginaryForms.exists_isEmbedded
  have hL := isLinearization_of_isSolution hC (γ s).isSolution
  obtain ⟨J', -, h1⟩ := exists_velocity_eq hV hf hp hs
  obtain ⟨h2, h3⟩ := h1 v
  obtain ⟨B, hB, hB0, hBy⟩ := exists_tangentPart hC (γ s).isSolution hreg
    (Problem.SolutionSpace.velocity γ s v)
  have hw := ae_linearization_velocity hV hf hp hs hL v h3
  have h4 : P.linearEquation ((γ s).parameter, (γ s).field)
      (fderiv ℝ (fun u => (γ u).parameter) s v - B.1, J' v - F.imaginaryForms.smoothJet B.2) =
        P.linearEquation _ (fderiv ℝ (fun u => (γ u).parameter) s v, J' v) :=
    (map_sub (P.linearEquation _) (_, J' v) (jetMap F Λ B)).trans (by rw [hB0, sub_zero])
  have h5 : (fderiv ℝ (fun u => (γ u).parameter) s v - B.1,
      F.imaginaryForms.jetValue (J' v - F.imaginaryForms.smoothJet B.2)) =
        Problem.SolutionSpace.velocity γ s v - valueMap F Λ (jetMap F Λ B) := by
    rw [h2]
    exact Prod.ext rfl (map_sub _ _ _)
  obtain ⟨h6, ξ, hξ, hξ0, h7⟩ := exists_eq_covForm (γ s).isSolution hD hL
    (l := fderiv ℝ (fun u => (γ u).parameter) s v - B.1)
    (J := J' v - F.imaginaryForms.smoothJet B.2) (h3.sub (MetricBundle.isJet_smoothJet B.2))
    (h4 ▸ hw) fun y hy => h5 ▸ hBy y hy
  refine ⟨ξ, hξ, hξ0, Eq.trans (b := Problem.direction B + (0, F.covForm (γ s).field ξ))
    (Prod.ext ((sub_eq_zero.1 h6).trans (add_zero _).symm) (funext fun x => ?_)) ?_⟩
  · refine (toForm_imaginaryPart_variation hV hf hs v x).symm.trans (sub_eq_iff_eq_add'.1 ?_)
    exact (map_sub toForm _ _).symm.trans (congrFun h7 x)
  · rw [hB, map_sum, Problem.transition, (hasFDerivAt_coordinates hV hf hp hs).fderiv]
    simp only [map_smul]
    rfl

variable [(P.problem fun _ _ => ()).IsInvariant K] {S : Set (M → FormSpace)} {o : P.Signs S}

/-- **Positive families** are parametrisations with the orientation of the tangent spaces. -/
theorem Signs.IsPositiveFamily.isPositiveChart
    (h : o.IsPositiveFamily (EuclideanSpace.basisFun (Fin k) ℝ).toBasis V γ)
    (hgap : ∀ s ∈ V, ∃ D, F.HasGap (γ s).field D) (hS : ∀ s ∈ V, (γ s).field ∈ S) :
    (P.problem fun _ _ => ()).IsPositiveChart o.sgn V γ := by
  obtain ⟨C, hC⟩ := F.imaginaryForms.exists_isEmbedded
  have hw (s) (hs : s ∈ V) : (P.framedOperator ((γ s).parameter, (γ s).field) fun i =>
      Problem.SolutionSpace.velocity γ s (EuclideanSpace.single i 1)).IsInvertible := by
    simpa using h.isInvertible s hs
  have hreg (s) (hs : s ∈ V) := isRegularPair_of_isInvertible (hw s hs)
  refine ⟨⟨h.isOrbitChart, h.isSmoothFamily, h.contDiffOn_parameter, fun s hs v =>
    (hgap s hs).elim fun D hD => exists_gaugePart h.isOpen h.isSmoothFamily h.contDiffOn_parameter
      hs (hreg s hs) hD v⟩, fun s hs => ?_⟩
  have h1 := (hreg s hs).sgn_framedOperator hC (γ s).isSolution o (hS s hs) (hw s hs)
  have h2 : o.sgn ((γ s).parameter, (γ s).field) (P.framedOperator ((γ s).parameter, (γ s).field)
      fun i => Problem.SolutionSpace.velocity γ s (EuclideanSpace.single i 1)) = 1 := by
    simpa using h.sgn_eq_one s hs
  rw [h2, ← (hasFDerivAt_coordinates h.isOpen h.isSmoothFamily h.contDiffOn_parameter hs).fderiv]
    at h1
  exact mul_abs_eq_of_mul_sign h1.symm

/-- **The official integral in a positive family of solutions.** -/
theorem Signs.IsPositiveFamily.exists_isDensityChart
    (hcov : ∀ z : (P.problem fun _ _ => ()).SolutionSpace K, ∃ V γ,
      o.IsPositiveFamily (EuclideanSpace.basisFun (Fin k) ℝ).toBasis V γ ∧ ∃ s ∈ V, γ s = z)
    (hgap : ∀ z : (P.problem fun _ _ => ()).SolutionSpace K, ∃ D, F.HasGap z.field D)
    (hS : ∀ z ∈ K, z.2 ∈ S)
    (h : o.IsPositiveFamily (EuclideanSpace.basisFun (Fin k) ℝ).toBasis V γ) :
    ∃ g, IsDensityChart ((P.problem fun _ _ => ()).volume K k) volume V
        (fun s => OrbitSpace.mk (γ s)) g ∧
      ∀ s ∈ V, ∀ Ω : PairForm Λ M FormSpace k,
        VanishesOnGauge F (γ s).field (Ω ((γ s).parameter, (γ s).field)) →
          g s * (P.problem fun _ _ => ()).value o.sgn Ω ((γ s).parameter, (γ s).field) =
            Ω ((γ s).parameter, (γ s).field) fun i =>
              Problem.derivative γ s (EuclideanSpace.single i 1) :=
  ⟨_, (isVolume_volume hcov hgap).2 V γ h.isOrbitChart, fun _ hs _ hΩ =>
    (h.isPositiveChart (fun s _ => hgap (γ s)) fun s _ => hS _ (γ s).mem).density_mul_value hs hΩ⟩

end FurtherProofs.InstantonKnot.Family
