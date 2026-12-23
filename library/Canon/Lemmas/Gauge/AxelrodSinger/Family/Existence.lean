/-
Polar families joining two polar kernels.
-/
import Canon.Lemmas.Gauge.AxelrodSinger.Family.Antisymmetrization
import Canon.Lemmas.Gauge.AxelrodSinger.Family.Primitive
import Canon.Lemmas.Gauge.AxelrodSinger.ParallelSection
import Canon.Gauge.FramedFlatBundle

/-!
# Polar families joining two polar kernels

Around an acyclic flat connection two polar kernels with zero contraction, for the two ends of a
smooth path of framings with connection data, are the ends of a polar family.  The variation of
the angular form along the path, cut off along a collar and transported, corrects the difference
of the kernels to a closed form with a value on the diagonal; a primitive of that form whose
diagonal part has zero contraction gives the family.

## Main results

* `Gauge.AxelrodSinger.exists_isPolarFamily_of_sections`: the family, given parallel sections.
* `Gauge.AxelrodSinger.exists_isPolarFamily`: the family of a framed flat bundle.

This file contains lemmas and auxiliary definitions only.
-/

open MulOpposite Set Filter Manifold Module
open scoped Manifold ContDiff Topology
open Manifold3.KKT (familyModel)

set_option maxSynthPendingDepth 3

noncomputable section

namespace Gauge.AxelrodSinger

/-- Three-space. -/
private abbrev E₃ : Type := EuclideanSpace ℝ (Fin 3)

/-- The model of pairs of points. -/
private abbrev I₂ : ModelWithCorners ℝ (E₃ × E₃) (ModelProd E₃ E₃) := (𝓡 3).prod (𝓡 3)

section General

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [LieGroup I ∞ G]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {P : PrincipalBundle G M} [ChartedSpace H' P.E]
  [IsManifold I' ∞ P.E]
  {hP : P.IsSmooth (𝓡 3) I I'} {Θ : P.flatConnections I I' hP}
  {L D : P.E → P.E → (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) [⋀^Fin 2]→L[ℝ]
    (E →L[ℝ] E →L[ℝ] ℝ)}
  {μ : P.E → P.E → (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) [⋀^Fin 1]→L[ℝ]
    (E →L[ℝ] E →L[ℝ] ℝ)}
  {T : P.E → P.E → (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) [⋀^Fin 0]→L[ℝ]
    (E →L[ℝ] E →L[ℝ] ℝ)}
  {θ : (z : ℝ × (M × M)) → TangentSpace familyModel z [⋀^Fin 2]→L[ℝ] ℝ}
  {ρ σ : P.E → EuclideanSpace ℝ (Fin 3) [⋀^Fin 2]→L[ℝ] (E →L[ℝ] E →L[ℝ] ℝ)}
  {β : P.E → EuclideanSpace ℝ (Fin 3) [⋀^Fin 1]→L[ℝ] (E →L[ℝ] E →L[ℝ] ℝ)}

omit [IsManifold (𝓡 3) ∞ M] in
theorem familyKernel_apply (t : ℝ) (p q : P.E) (v : Fin 2 → ℝ × E₃ × E₃) (ξ ζ : E) :
    familyKernel L D μ T θ t p q v ξ ζ = L p q (fun i => (v i).2) ξ ζ +
      t * D p q (fun i => (v i).2) ξ ζ +
      ((v 0).1 * μ p q ![(v 1).2] ξ ζ - (v 1).1 * μ p q ![(v 0).2] ξ ζ) -
      θ (t, (P.proj p, P.proj q)) v * T p q ![] ξ ζ := by
  show L p q (fun i => (v i).2) ξ ζ + t * D p q (fun i => (v i).2) ξ ζ +
    timeWedge (μ p q) v ξ ζ - θ (t, (P.proj p, P.proj q)) v * T p q ![] ξ ζ = _
  rw [timeWedge_apply]
  rfl

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] in
theorem familyDiagonal_apply (x : ℝ × P.E) (v : Fin 2 → ℝ × E₃) (ξ ζ : E) :
    familyDiagonal ρ σ β x v ξ ζ = ρ x.2 (fun i => (v i).2) ξ ζ +
      x.1 * σ x.2 (fun i => (v i).2) ξ ζ +
      ((v 0).1 * β x.2 ![(v 1).2] ξ ζ - (v 1).1 * β x.2 ![(v 0).2] ξ ζ) := by
  show ρ x.2 (fun i => (v i).2) ξ ζ + x.1 * σ x.2 (fun i => (v i).2) ξ ζ +
    timeWedge (β x.2) v ξ ζ = _
  rw [timeWedge_apply]
  rfl

omit [IsManifold (𝓡 3) ∞ M] in
/-- The slices of the form joining the kernels. -/
theorem familySlice_familyKernel (t : ℝ) (p q : P.E) :
    familySlice (familyKernel L D μ T θ) t p q = L p q + t • D p q -
      tensorPair T (Manifold.pullback ((𝓡 3).prod (𝓡 3)) familyModel (timeSlice t) θ) p q := by
  refine ContinuousAlternatingMap.ext fun w => ?_
  ext ξ ζ
  have hd : HasMFDerivAt I₂ familyModel (timeSlice t) (P.proj p, P.proj q) _ :=
    (hasMFDerivAt_const (I := I₂) (I' := 𝓘(ℝ, ℝ)) t (P.proj p, P.proj q)).prodMk
      (hasMFDerivAt_id (P.proj p, P.proj q))
  have hp : Manifold.pullback I₂ familyModel (timeSlice t) θ (P.proj p, P.proj q) w =
      θ (t, (P.proj p, P.proj q)) fun i => ((0 : ℝ), w i) :=
    (Manifold.pullback_apply (I := I₂) (timeSlice t) θ (P.proj p, P.proj q) w).trans
      (congrArg (θ (t, (P.proj p, P.proj q))) (funext fun i =>
        congrArg (fun L : E₃ × E₃ →L[ℝ] ℝ × (E₃ × E₃) => L (w i)) hd.mfderiv))
  show familyKernel L D μ T θ t p q (fun i => ((0 : ℝ), w i)) ξ ζ = _
  rw [familyKernel_apply]
  show L p q w ξ ζ + t * D p q w ξ ζ +
      ((0 : ℝ) * μ p q ![w 1] ξ ζ - (0 : ℝ) * μ p q ![w 0] ξ ζ) -
      θ (t, (P.proj p, P.proj q)) (fun i => ((0 : ℝ), w i)) * T p q ![] ξ ζ =
    L p q w ξ ζ + t * D p q w ξ ζ -
      Manifold.pullback I₂ familyModel (timeSlice t) θ (P.proj p, P.proj q) w * T p q ![] ξ ζ
  rw [hp]
  ring

variable [T2Space M] [CompactSpace M] [FiniteDimensional ℝ E]
  {o : Manifold.Orientation (𝓡 3) M} {B : LinearMap.BilinForm ℝ E}
  {τ : ℝ → (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p}
  {α : ℝ × M → ℝ × EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)}
  {hτ₀ : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞
    (fun i p => τ 0 p (EuclideanSpace.single i 1)) univ}
  {hτ₁ : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞
    (fun i p => τ 1 p (EuclideanSpace.single i 1)) univ}
  {L₀ L₁ : P.E → P.E → (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) [⋀^Fin 2]→L[ℝ]
    (E →L[ℝ] E →L[ℝ] ℝ)}
  {ρ₀ ρ₁ : P.E → EuclideanSpace ℝ (Fin 3) [⋀^Fin 2]→L[ℝ] (E →L[ℝ] E →L[ℝ] ℝ)}

/-- **Two polar kernels with zero contraction are joined by a polar family.** -/
theorem exists_isPolarFamily_of_sections
    (hsec : ∀ x : M, ∃ (U : Set M) (s : M → P.E), IsParallelSection Θ U s ∧ x ∈ U)
    (hΘ : IsAcyclic Θ)
    (hB : B.IsSymm ∧ (∀ x, x ≠ 0 → 0 < B x x) ∧ IsInvariantUnderAdjointAction I G B)
    (hd : IsFamilyData o τ α) (hα₀ : ∀ x v, α (0, x) (0, v) = frameConnectionVector hτ₀ x v)
    (hα₁ : ∀ x v, α (1, x) (0, v) = frameConnectionVector hτ₁ x v)
    (hL₀ : IsPolarKernel Θ B (τ 0) hτ₀ L₀ ρ₀) (hL₁ : IsPolarKernel Θ B (τ 1) hτ₁ L₁ ρ₁)
    (hz₀ : HasZeroContraction I G B ρ₀) (hz₁ : HasZeroContraction I G B ρ₁) :
    ∃ Ω ρ, IsPolarFamily Θ B τ α Ω ρ ∧
      ∀ p q, P.proj p ≠ P.proj q →
        familySlice Ω 0 p q = L₀ p q ∧ familySlice Ω 1 p q = L₁ p q := by
  obtain ⟨C⟩ := nonempty_collar hτ₀
  obtain ⟨χ, hχ, hχs, hχ1⟩ := exists_diagonalCutoff M
    ((Collar.isOpen_transportDomain (C := C) (Θ := Θ)).inter C.isOpen_near)
    fun y => ⟨Collar.mem_transportDomain_self hsec y, C.mem_near_self y⟩
  have hχT : tsupport χ ⊆ C.transportDomain Θ := hχs.trans inter_subset_left
  obtain ⟨θ, hθ, hθd, hθs, hθ0, hθv⟩ :=
    exists_familyPrimitive hd hτ₀ hα₀ C hχ (hχs.trans inter_subset_right) hχ1
  obtain ⟨T, hT, hTv⟩ := C.exists_invariantTransport (Θ := Θ) B hB.2.2
  obtain ⟨hD, hDd, hDv⟩ :=
    C.hasDiagonalValue_difference hd hsec hα₁ hL₀ hL₁ hT hTv hχT hθ hθd hθs hθv
  set D := L₁ - L₀ +
    tensorPair T (Manifold.pullback ((𝓡 3).prod (𝓡 3)) familyModel (timeSlice 1) θ)
  have hσe : ∀ (a : G) (p : P.E) (v : Fin 2 → EuclideanSpace ℝ (Fin 3)) (ξ ζ : E),
      (ρ₁ - ρ₀) (op a • p) v ξ ζ = (ρ₁ - ρ₀) p v (adjointMap I a ξ) (adjointMap I a ζ) :=
    fun a p v ξ ζ => congrArg₂ (· - ·) (hL₁.equivariant_rho a p v ξ ζ)
      (hL₀.equivariant_rho a p v ξ ζ)
  have hσz : HasZeroContraction I G B (ρ₁ - ρ₀) := fun b hb p v a => by
    show ∑ c, ∑ d, structureConstant I (G := G) B b a c d *
      (ρ₁ p v (b c) (b d) - ρ₀ p v (b c) (b d)) = 0
    simp only [mul_sub, Finset.sum_sub_distrib, hz₁ b hb p v a, hz₀ b hb p v a, sub_zero]
  obtain ⟨μ, β, hμ, hμd, hμv, hβ, hβd, hβz⟩ :=
    C.exists_primitive hsec hΘ hB hD hDd hσe hDv hσz
  refine ⟨familyAntisymm (familyKernel L₀ D μ T θ),
    diagonalAntisymm (familyDiagonal ρ₀ (ρ₁ - ρ₀) β), ?_, fun p q hne => ?_⟩
  · have hsc := fun (U W : Set M) (s t : M → P.E) (hs : IsParallelSection Θ U s)
        (ht : IsParallelSection Θ W t) =>
      C.familyKernel_smooth_closed hT hTv hχT hθ hθd hθs hL₀.isTwistedOn hL₀.isTwistedDerivOn hμ
        hμd hs ht
    refine isPolarFamily_familyAntisymm hd hτ₀ (fun x y => hB.1.eq x y)
      (fun t a b p q v ξ ζ => ?_) hsc (fun t a p v ξ ζ => ?_) (fun b hb x v a => ?_)
      fun U s hs ξ ζ x₀ => C.hasFaceValue_familyKernel hTv hL₀ hμ hμd hμv hβ hβd hθv hs ξ ζ x₀
        (hsc U U s s hs hs ξ ζ).1
    · refine (familyKernel_apply ..).trans (Eq.trans ?_ (familyKernel_apply ..).symm)
      rw [P.proj_smul, P.proj_smul]
      exact congrArg₂ (· - ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·)
          (hL₀.isTwistedOn.equivariant a b p q _ ξ ζ)
          (congrArg (t * ·) (hD.equivariant a b p q _ ξ ζ)))
        (congrArg₂ (· - ·) (congrArg ((v 0).1 * ·) (hμ.equivariant a b p q _ ξ ζ))
          (congrArg ((v 1).1 * ·) (hμ.equivariant a b p q _ ξ ζ))))
        (congrArg (θ (t, (P.proj p, P.proj q)) v * ·) (hT a b p q ![] ξ ζ))
    · refine (familyDiagonal_apply ..).trans (Eq.trans ?_ (familyDiagonal_apply ..).symm)
      exact congrArg₂ (· + ·) (congrArg₂ (· + ·) (hL₀.equivariant_rho a p _ ξ ζ)
          (congrArg (t * ·) (hσe a p _ ξ ζ)))
        (congrArg₂ (· - ·) (congrArg ((v 0).1 * ·) (hβ.equivariant a p _ ξ ζ))
          (congrArg ((v 1).1 * ·) (hβ.equivariant a p _ ξ ζ)))
    · simp only [familyDiagonal_apply, mul_add, mul_sub, Finset.sum_add_distrib,
        Finset.sum_sub_distrib, mul_left_comm _ x.1, mul_left_comm _ (v 0).1,
        mul_left_comm _ (v 1).1, ← Finset.mul_sum, hz₀ b hb, hσz b hb, hβz b hb, mul_zero,
        add_zero, sub_zero]
  · have h0 : ∀ p q, P.proj p ≠ P.proj q →
        familySlice (familyKernel L₀ D μ T θ) 0 p q = L₀ p q := fun p q h => by
      rw [familySlice_familyKernel, show (0 : ℝ) • D p q = 0 by ext v ξ ζ; exact zero_mul _,
        add_zero]
      refine sub_eq_self.2 ?_
      show (ContinuousLinearMap.toSpanSingleton ℝ (T p q ![])).compContinuousAlternatingMap
        (Manifold.pullback I₂ familyModel (timeSlice 0) θ (P.proj p, P.proj q)) = 0
      rw [hθ0 (P.proj p, P.proj q) h]
      ext v ξ ζ
      exact zero_mul _
    have h1 : ∀ p q, P.proj p ≠ P.proj q →
        familySlice (familyKernel L₀ D μ T θ) 1 p q = L₁ p q := fun p q h => by
      rw [familySlice_familyKernel, one_smul]
      show L₀ p q + (L₁ p q - L₀ p q + tensorPair T _ p q) - tensorPair T _ p q = _
      abel
    exact ⟨familySlice_familyAntisymm h0 hL₀.antisymm hne,
      familySlice_familyAntisymm h1 hL₁.antisymm hne⟩

end General

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {G : Type} [TopologicalSpace G] [T2Space G] [CompactSpace G] [ChartedSpace E G] [Group G]
  [LieGroup 𝓘(ℝ, E) ∞ G]

/-- **The polar family of a framed flat bundle**: around an acyclic flat connection two polar
kernels with zero contraction are joined along every family of data between their framings. -/
theorem exists_isPolarFamily (X : FramedFlatBundle 𝓘(ℝ, E) G) {B : LinearMap.BilinForm ℝ E}
    (hB : B.IsSymm ∧ (∀ x, x ≠ 0 → 0 < B x x) ∧ IsInvariantUnderAdjointAction 𝓘(ℝ, E) G B)
    (hΘ : IsAcyclic (hP := X.isSmooth) ⟨X.form, X.mem_connections, X.isFlat⟩)
    {τ : ℝ → (p : X.manifold.carrier) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p}
    {α : ℝ × X.manifold.carrier → ℝ × EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)}
    (hd : IsFamilyData X.manifold.orientation τ α)
    {τ₀ τ₁ : (p : X.manifold.carrier) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p}
    {hτ₀ : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞
      (fun i p => τ₀ p (EuclideanSpace.single i 1)) univ}
    {hτ₁ : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞
      (fun i p => τ₁ p (EuclideanSpace.single i 1)) univ}
    (h0 : τ 0 = τ₀) (h1 : τ 1 = τ₁)
    (hα₀ : ∀ x v, α (0, x) (0, v) = frameConnectionVector hτ₀ x v)
    (hα₁ : ∀ x v, α (1, x) (0, v) = frameConnectionVector hτ₁ x v)
    {L₀ L₁ : X.bundle.E → X.bundle.E → (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3))
      [⋀^Fin 2]→L[ℝ] (E →L[ℝ] E →L[ℝ] ℝ)}
    {ρ₀ ρ₁ : X.bundle.E → EuclideanSpace ℝ (Fin 3) [⋀^Fin 2]→L[ℝ] (E →L[ℝ] E →L[ℝ] ℝ)}
    (hL₀ : IsPolarKernel (hP := X.isSmooth) ⟨X.form, X.mem_connections, X.isFlat⟩ B τ₀ hτ₀
      L₀ ρ₀)
    (hL₁ : IsPolarKernel (hP := X.isSmooth) ⟨X.form, X.mem_connections, X.isFlat⟩ B τ₁ hτ₁
      L₁ ρ₁)
    (hz₀ : HasZeroContraction 𝓘(ℝ, E) G B ρ₀) (hz₁ : HasZeroContraction 𝓘(ℝ, E) G B ρ₁) :
    ∃ Ω ρ, IsPolarFamily (hP := X.isSmooth) ⟨X.form, X.mem_connections, X.isFlat⟩ B τ α Ω ρ ∧
      ∀ p q, X.bundle.proj p ≠ X.bundle.proj q →
        familySlice Ω 0 p q = L₀ p q ∧ familySlice Ω 1 p q = L₁ p q := by
  subst h0 h1
  refine exists_isPolarFamily_of_sections (fun x => ?_) hΘ hB hd hα₀ hα₁ hL₀ hL₁ hz₀ hz₁
  obtain ⟨p, rfl⟩ := X.bundle.surjective_proj x
  obtain ⟨U, s, -, hpU, hs, -⟩ := exists_isParallelSection (hP := X.isSmooth)
    ⟨X.form, X.mem_connections, X.isFlat⟩ p isOpen_univ (mem_univ _)
  exact ⟨U, s, hs, hpU⟩

end Gauge.AxelrodSinger

end
