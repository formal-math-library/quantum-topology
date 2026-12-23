/-
The orthogonal projection to the kernel of a surjective map depends smoothly on the map.
-/
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Orthogonal projections to kernels

For a surjective linear map `A` of a finite-dimensional Hermitian space the right inverse with
values orthogonal to the kernel, and the orthogonal projection to the kernel, are smooth functions
of `A`.

## Main results

* `SeidelSmith.exists_horizontalLift`: the orthogonal right inverses, smooth in the map.
* `SeidelSmith.contDiffAt_starProjection_ker`: the projection to the kernel is smooth in the map.
-/

open Function Topology ContinuousLinearMap
open scoped ContDiff InnerProductSpace InnerProduct

noncomputable section

namespace SeidelSmith

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]

/-- The adjoint is a smooth function of real variables. -/
theorem contDiff_adjoint {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace E] [CompleteSpace H] {n : WithTop ℕ∞} :
    ContDiff ℝ n fun A : E →L[ℂ] H => A† := by
  let L : (E →L[ℂ] H) →L[ℝ] (H →L[ℂ] E) :=
    { toFun := fun A => A†
      map_add' := fun A B => map_add _ A B
      map_smul' := fun r A => by
        simpa using (adjoint (𝕜 := ℂ) (E := E) (F := H)).map_smulₛₗ (r : ℂ) A
      cont := (adjoint (𝕜 := ℂ) (E := E) (F := H)).continuous }
  exact L.contDiff

/-- For a surjective map `A` to a Hermitian space, `A A†` is invertible. -/
theorem isInvertible_comp_adjoint {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace E] [FiniteDimensional ℂ H] [CompleteSpace H] {A : E →L[ℂ] H}
    (hA : Surjective A) : (A ∘L A†).IsInvertible := by
  have h : Injective (A ∘L A†) := by
    rw [coe_comp, self_comp_adjoint_injective_iff]
    refine (injective_iff_map_eq_zero _).2 fun w hw => ?_
    obtain ⟨v, rfl⟩ := hA w
    rw [← inner_self_eq_zero (𝕜 := ℂ), ← adjoint_inner_right, hw, inner_zero_right]
  exact ⟨(LinearEquiv.ofInjectiveEndo (A ∘L A† : H →ₗ[ℂ] H) h).toContinuousLinearEquiv, rfl⟩

/-- Composites of complex linear maps that depend smoothly on real parameters do so too. -/
theorem contDiffAt_comp_complex {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {V V' V'' : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedAddCommGroup V']
    [NormedSpace ℂ V'] [NormedAddCommGroup V''] [NormedSpace ℂ V''] {n : WithTop ℕ∞}
    {f : X → V' →L[ℂ] V''} {g : X → V →L[ℂ] V'} {x : X} (hf : ContDiffAt ℝ n f x)
    (hg : ContDiffAt ℝ n g x) : ContDiffAt ℝ n (fun y => f y ∘L g y) x :=
  ((contDiff_fst.clm_comp contDiff_snd : ContDiff ℂ n fun p : (V' →L[ℂ] V'') × (V →L[ℂ] V') =>
    p.1 ∘L p.2).restrict_scalars ℝ).contDiffAt.comp x (hf.prodMk hg)

variable [FiniteDimensional ℂ E] [FiniteDimensional ℂ W]

/-- **Horizontal lifts.**  Surjective maps have right inverses with values orthogonal to the
kernel that depend smoothly on the map. -/
theorem exists_horizontalLift : ∃ R : (E →L[ℂ] W) → (W →L[ℂ] E), ∀ A : E →L[ℂ] W, Surjective A →
    ContDiffAt ℝ ∞ R A ∧ (∀ w, A (R A w) = w) ∧ ∀ v, A v = 0 → ∀ w, ⟪v, R A w⟫_ℂ = 0 := by
  have := FiniteDimensional.complete ℂ E
  let e : W ≃L[ℂ] EuclideanSpace ℂ (Fin (Module.finrank ℂ W)) :=
    ContinuousLinearEquiv.ofFinrankEq (by simp)
  let B : (E →L[ℂ] W) → (E →L[ℂ] EuclideanSpace ℂ (Fin (Module.finrank ℂ W))) := fun A =>
    (e : W →L[ℂ] EuclideanSpace ℂ (Fin (Module.finrank ℂ W))) ∘L A
  refine ⟨fun A => (B A)† ∘L (B A ∘L (B A)†).inverse ∘L e, fun A hA => ?_⟩
  have hI : (B A ∘L (B A)†).IsInvertible := isInvertible_comp_adjoint (e.surjective.comp hA)
  have hB : ContDiffAt ℝ ∞ B A := contDiffAt_comp_complex contDiffAt_const contDiffAt_id
  have hB' : ContDiffAt ℝ ∞ (fun A => (B A)†) A := contDiff_adjoint.contDiffAt.comp A hB
  refine ⟨contDiffAt_comp_complex hB' (contDiffAt_comp_complex ?_ contDiffAt_const),
    fun w => e.injective ?_, fun v hv w => ?_⟩
  · exact ContDiffAt.comp (g := ContinuousLinearMap.inverse) A
      (hI.contDiffAt_map_inverse.restrict_scalars ℝ) (contDiffAt_comp_complex hB hB')
  · exact hI.self_apply_inverse (e w)
  · change ⟪v, adjoint (B A) ((B A ∘L (B A)†).inverse (e w))⟫_ℂ = 0
    rw [adjoint_inner_right]
    simp [B, hv]

/-- The surjective maps form an open set. -/
theorem isOpen_setOf_surjective : IsOpen {A : E →L[ℂ] W | Surjective A} := by
  obtain ⟨R, hR⟩ := exists_horizontalLift (E := E) (W := W)
  have := FiniteDimensional.complete ℂ W
  refine isOpen_iff_mem_nhds.2 fun A hA => ?_
  have hc : ContinuousAt (fun B : E →L[ℂ] W => B ∘L R A) A :=
    (continuous_id.clm_comp continuous_const).continuousAt
  have hu : A ∘L R A = 1 := ContinuousLinearMap.ext (hR A hA).2.1
  filter_upwards [hc.preimage_mem_nhds (by rw [hu]; exact Units.nhds 1)] with B hB
  obtain ⟨u, hu⟩ := hB
  refine fun w => ⟨R A (u⁻¹.1 w), ?_⟩
  have h := congrArg (fun L : W →L[ℂ] W => L w) u.mul_inv
  rw [hu] at h
  exact h

/-- The orthogonal projection to the kernel depends smoothly on a surjective map. -/
theorem contDiffAt_starProjection_ker {A : E →L[ℂ] W} (hA : Surjective A) :
    ContDiffAt ℝ ∞ (fun A : E →L[ℂ] W => A.ker.starProjection) A := by
  obtain ⟨R, hR⟩ := exists_horizontalLift (E := E) (W := W)
  have h : ∀ᶠ B in 𝓝 A, B.ker.starProjection = 1 - R B ∘L B := by
    filter_upwards [isOpen_setOf_surjective.mem_nhds hA] with B hB
    ext v
    refine (Submodule.eq_starProjection_of_mem_of_inner_eq_zero (K := B.ker) ?_ fun w hw => ?_)
    · simp [(hR B hB).2.1]
    · simpa [inner_eq_zero_symm] using (hR B hB).2.2 w hw (B v)
  exact (contDiffAt_const.sub
    (contDiffAt_comp_complex (hR A hA).1 contDiffAt_id)).congr_of_eventuallyEq h

end SeidelSmith
