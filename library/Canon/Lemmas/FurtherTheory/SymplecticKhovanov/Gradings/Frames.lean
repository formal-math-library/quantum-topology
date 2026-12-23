import Canon.Lemmas.Bordism.Higher.TangentSpace
import Canon.Lemmas.FurtherTheory.SymplecticKhovanov.Gradings.Phase
import Mathlib.Analysis.Normed.Ring.Units

/-!
# Continuous frames of kernels and of tangent spaces

The kernels of a continuous family of surjective linear maps have continuous frames near each
parameter.  So have the tangent spaces of a submanifold, which are kernels of the derivative of a
local equation.
-/

open Set Module EmbeddedKahler Filter Topology

namespace FurtherTheory.SymplecticKhovanov

section Kernels

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]

/-- The kernels of surjective linear maps that depend continuously on a parameter have continuous
frames. -/
theorem exists_frame_ker {X : Type*} [TopologicalSpace X] {A : X → E →L[ℝ] G} {x : X}
    (hA : ContinuousAt A x) (hx : Function.Surjective (A x)) {d : ℕ}
    (hd : finrank ℝ (LinearMap.ker (A x : E →ₗ[ℝ] G)) = d) :
    ∃ v : X → Fin d → E, ContinuousAt v x ∧ ∀ᶠ y in 𝓝 x, Function.Surjective (A y) ∧
      LinearIndependent ℝ (v y) ∧
        Submodule.span ℝ (range (v y)) = LinearMap.ker (A y : E →ₗ[ℝ] G) := by
  have : CompleteSpace G := FiniteDimensional.complete ℝ G
  obtain ⟨R', hR⟩ : ∃ R : G →L[ℝ] E, (A x).comp R = 1 := by
    obtain ⟨R, hR⟩ := (A x : E →ₗ[ℝ] G).exists_rightInverse_of_surjective
      (LinearMap.range_eq_top.2 hx)
    exact ⟨LinearMap.toContinuousLinearMap R,
      ContinuousLinearMap.ext fun g => LinearMap.congr_fun hR g⟩
  obtain ⟨B, hBy⟩ : ∃ B : X → G →L[ℝ] G, ∀ y, B y = (A y).comp R' := ⟨_, fun _ => rfl⟩
  have hBx : B x = 1 := (hBy x).trans hR
  have hB : ContinuousAt B x := (funext hBy : B = _) ▸ hA.clm_comp continuousAt_const
  have hinv : ContinuousAt (fun y => Ring.inverse (B y)) x := by
    have h1 : ContinuousAt Ring.inverse (B x) := by
      rw [hBx]
      exact NormedRing.inverse_continuousAt 1
    exact h1.comp hB
  have hunit : ∀ᶠ y in 𝓝 x, IsUnit (B y) :=
    hB.eventually (by rw [hBx]; exact Units.isOpen.mem_nhds isUnit_one)
  obtain ⟨b⟩ : Nonempty (Basis (Fin d) ℝ (LinearMap.ker (A x : E →ₗ[ℝ] G))) :=
    ⟨finBasisOfFinrankEq ℝ _ hd⟩
  let v : X → Fin d → E := fun y i => b i - R' (Ring.inverse (B y) (A y (b i)))
  have hv : ContinuousAt v x := continuousAt_pi.2 fun i => continuousAt_const.sub
    (R'.continuous.continuousAt.comp (hinv.clm_apply (hA.clm_apply continuousAt_const)))
  have hvx : v x = fun i => (b i : E) := funext fun i => by
    have : A x (b i) = 0 := (b i).2
    simp [v, this]
  have hli : LinearIndependent ℝ (v x) := by
    rw [hvx]
    exact b.linearIndependent.map' (Submodule.subtype _) (Submodule.ker_subtype _)
  refine ⟨v, hv, ?_⟩
  filter_upwards [hunit, hv.eventually (isOpen_setOfPred_linearIndependent.mem_nhds hli)]
    with y hy hl
  have hinvB : ∀ g, A y (R' (Ring.inverse (B y) g)) = g := fun g => by
    have h1 := congrArg (fun f : G →L[ℝ] G => f g) (Ring.mul_inverse_cancel _ hy)
    rw [hBy y] at h1 ⊢
    exact h1
  have hsurj : Function.Surjective (A y) := fun g =>
    ⟨R' (Ring.inverse (B y) g), hinvB g⟩
  have hker : ∀ i, v y i ∈ LinearMap.ker (A y : E →ₗ[ℝ] G) := fun i => by
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, map_sub, sub_eq_zero]
    exact (hinvB _).symm
  have hle : Submodule.span ℝ (range (v y)) ≤ LinearMap.ker (A y : E →ₗ[ℝ] G) :=
    Submodule.span_le.2 (range_subset_iff.2 hker)
  refine ⟨hsurj, hl, Submodule.eq_of_le_of_finrank_eq hle ?_⟩
  have h1 := (A x : E →ₗ[ℝ] G).finrank_range_add_finrank_ker
  have h2 := (A y : E →ₗ[ℝ] G).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.2 hx, finrank_top, hd] at h1
  rw [LinearMap.range_eq_top.2 hsurj, finrank_top] at h2
  rw [finrank_span_eq_card hl, Fintype.card_fin]
  omega

end Kernels

section Tangent

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] {d : ℕ}

/-- The tangent space of a submanifold is the kernel of the derivative of a local equation. -/
theorem tangent_eq_ker {L : Set E} {y : E} (hy : y ∈ L) {c : ℕ} {F : E → Fin c → ℝ}
    (hF : HigherBord.IsLocalEquation L y F) :
    tangent L y = LinearMap.ker (fderiv ℝ F y : E →ₗ[ℝ] Fin c → ℝ) := by
  have : CompleteSpace E := FiniteDimensional.complete ℂ E
  rw [tangent, ← HigherBord.coe_tangentSpace_eq_tangentConeAt hF hy, Submodule.span_eq,
    HigherBord.tangentSpace_eq_ker hF hy]

/-- The tangent spaces of a submanifold have continuous frames. -/
theorem exists_frame_tangent {L : Set E} (hL : HigherBord.IsSubmanifold d L) (x : L) :
    ∃ v : L → Fin d → E, ContinuousAt v x ∧ ∀ᶠ y : L in 𝓝 x, LinearIndependent ℝ (v y) ∧
      Submodule.span ℝ (range (v y)) = tangent L y := by
  have : FiniteDimensional ℝ E := FiniteDimensional.complexToReal E
  obtain ⟨c, F, hc, hF⟩ := hL x x.2
  obtain ⟨hF1, hF2, U, hU, hxU, hLU⟩ := id hF
  have hd : finrank ℝ (LinearMap.ker (fderiv ℝ F x : E →ₗ[ℝ] Fin c → ℝ)) = d := by
    have h1 := (fderiv ℝ F x : E →ₗ[ℝ] Fin c → ℝ).finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.2 hF2, finrank_top, finrank_fin_fun] at h1
    omega
  have hA : ContinuousAt (fun y : L => fderiv ℝ F y) x :=
    ((hF1.continuous_fderiv (by simp)).comp continuous_subtype_val).continuousAt
  obtain ⟨v, hv, h⟩ := exists_frame_ker hA hF2 hd
  refine ⟨v, hv, ?_⟩
  filter_upwards [h, continuous_subtype_val.continuousAt.eventually (hU.mem_nhds hxU)]
    with y hy hyU
  exact ⟨hy.2.1, hy.2.2.trans (tangent_eq_ker y.2 ⟨hF1, hy.1, U, hU, hyU, hLU⟩).symm⟩

end Tangent

end FurtherTheory.SymplecticKhovanov
