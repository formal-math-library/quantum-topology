/-
The sections of horizontal vacua along curves in a space of markings.
-/
import Canon.Lemmas.FurtherProofs.LaszloRoute.Restriction

/-!
# The sections of horizontal vacua

A connection in the Verlinde bundle whose covariant derivative multiplies the sections of horizontal
families of vacua with numbers multiplies the members of a frame with one number.

## Main definitions

* `LaszloRoute.MovesVacua`: the connections.

## Main results

* `LaszloRoute.MovesVacua.exists_hasDerivAt`: the members of a frame.
-/

noncomputable section

open Filter Topology Set
open scoped Manifold ContDiff MatrixGroups
open FurtherTheory.Faithful FlatConnection QuantumRep.SUn

namespace LaszloRoute

variable {g N : ℕ} {Q : QuantumModuli g N 0} {hN : 2 ≤ N} {k : ℕ+}
  {u : (SurfaceGroupExtension g →* SL(2, ℝ)) → (Fin g × Fin 2 → Matrix (Fin 2) (Fin 2) ℝ) →
    (IrrTotal Q → ℂ) →ₗ[ℂ] (IrrTotal Q → ℂ)}

/-- The covariant derivative of the operators `u` multiplies the sections of horizontal families of
vacua with numbers. -/
def MovesVacua (Q : QuantumModuli g N 0) (hN : 2 ≤ N) (k : ℕ+)
    (u : (SurfaceGroupExtension g →* SL(2, ℝ)) → (Fin g × Fin 2 → Matrix (Fin 2) (Fin 2) ℝ) →
      (IrrTotal Q → ℂ) →ₗ[ℂ] (IrrTotal Q → ℂ)) : Prop :=
  ∀ (c : ℝ → SurfaceGroupExtension g →* SL(2, ℝ)) (hc : IsSmoothMarkingCurve c) (W : Set ℝ)
    (κ : ℝ → Q.Total → List (RootFactor N) → ℂ), IsComparisonFamily Q hN c hc.1 W κ →
    ∀ (φ : ℝ → Module.Dual ℂ (vacuumModule hN k)) (s : ℝ → IrrTotal Q → ℂ),
      (∀ τ ∈ W, φ τ ∈ vacuaFibre hN k (mirrorMarking (c τ))) →
      (∀ v, ContDiffOn ℝ ∞ (fun τ => φ τ v) W) →
      (∀ τ ∈ W, s τ ∈ Q.verlindeFibre k (c τ) (hc.1 τ) ∧
        IsSectionOf hN k (c τ) (κ τ) (φ τ) (s τ)) →
      ∀ t ∈ W, IsHorizontalAt hN k (fun τ => mirrorMarking (c τ)) φ t →
        ∃ a : ℂ, ∀ p, HasDerivAt (fun τ => s τ p)
          (u (c t) (markingVelocity c t) (s t) p + a * s t p) t

variable {T : Type*} [NormedAddCommGroup T] [NormedSpace ℝ T] {W U : Set T}
  {h : T → SurfaceGroupExtension g →* SL(2, ℝ)} {hh : ∀ t, IsTeichmullerPoint (h t)}
  {κ : T → Q.Total → List (RootFactor N) → ℂ} {d : ℕ}
  {F : Fin d → T → Module.Dual ℂ (vacuumModule hN k)}

/-- Comparisons over a smaller set of parameters. -/
theorem IsComparisonFamily.mono (hκ : IsComparisonFamily Q hN h hh W κ) (hU : IsOpen U)
    (hUW : U ⊆ W) : IsComparisonFamily Q hN h hh U κ where
  isOpen := hU
  ne_zero y hy := hκ.ne_zero y (hUW hy)
  exists_section k V φ hV hVU := hκ.exists_section k V φ hV (hVU.trans hUW)

/-- Constant combinations of a frame are horizontal along straight lines. -/
theorem IsVacuumFrame.isHorizontalAt_line {K : ℕ}
    {F : Fin d → T → Module.Dual ℂ (vacuumModule hN K)} (hF : IsVacuumFrame hN K U h F)
    {γ : ℝ → T} {e : T} {t : ℝ}
    (hγ : ∀ τ, γ τ = γ t + (τ - t) • e) (ht : γ t ∈ U) {y : Fin d → ℂ} (hy : y ≠ 0) :
    IsHorizontalAt hN K (fun τ => h (γ τ)) (fun τ => ∑ i, y i • F i (γ τ)) t := by
  refine ⟨⟨?_, fun h0 => hy ?_⟩, ?_, fun v ℓ hv hℓ => ?_⟩
  · rw [← hF.span_eq _ ht]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  · exact funext (Fintype.linearIndependent_iff.1 (hF.linearIndependent _ ht) y h0)
  · obtain ⟨v, ℓ, _, -, -, h1⟩ := hF.exists_lift e
    obtain ⟨⟨h2, h3⟩, h4, -⟩ := h1 _ ht
    simp only [zero_smul, add_zero] at h2 h3
    refine ⟨v (γ t), ℓ (γ t), ⟨h2, fun x z hz => ?_⟩, h4⟩
    have h5 := h3 x z hz
    rw [← sub_self t] at h5
    simpa [← hγ] using h5.comp_sub_const t t
  · obtain ⟨a, ha⟩ := hF.hasDerivAt γ (by
      rw [funext hγ]
      fun_prop) t ht v ℓ hv hℓ
    refine ⟨a, fun u => ?_⟩
    have h1 := HasDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) => (ha i u).const_mul (y i)
    simpa only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, mul_add, id,
      Finset.sum_add_distrib, Finset.mul_sum, mul_left_comm a] using h1

/-- **The covariant derivative multiplies the sections of a frame of vacua with one number.** -/
theorem MovesVacua.exists_hasDerivAt [FiniteDimensional ℝ T] (hu : MovesVacua Q hN k u)
    (hκ : IsComparisonFamily Q hN h hh W κ)
    (hs : ∀ x i j, ContDiff ℝ ∞ fun t => (markedGenerator (h t) x).1 i j)
    (hF : IsVacuumFrame hN k U (fun t => mirrorMarking (h t)) F) {s : Fin d → T → IrrTotal Q → ℂ}
    (hsF : ∀ t ∈ W ∩ U, ∀ i, s i t ∈ Q.verlindeFibre k (h t) (hh t) ∧
      IsSectionOf hN k (h t) (κ t) (F i t) (s i t)) {γ : ℝ → T} {e : T} {t : ℝ}
    (hγ : ∀ τ, γ τ = γ t + (τ - t) • e) (ht : γ t ∈ W ∩ U)
    (hi : LinearIndependent ℂ fun i => s i (γ t)) :
    ∃ a : ℂ, ∀ i p, HasDerivAt (fun τ => s i (γ τ) p) (u (h (γ t))
      (markingVelocity (fun τ => h (γ τ)) t) (s i (γ t)) p + a * s i (γ t) p) t := by
  have hγs : ContDiff ℝ ∞ γ := by
    rw [funext hγ]
    fun_prop
  have hWU := hκ.isOpen.inter hF.isOpen
  have hκ' := (hκ.mono hWU inter_subset_left).comp_curve hs hγs
  -- the sections of combinations of the frame
  have key : ∀ y : Fin d → ℂ, y ≠ 0 → ∃ a : ℂ, ∀ p, HasDerivAt (fun τ => ∑ i, y i * s i (γ τ) p)
      (∑ i, y i * u (h (γ t)) (markingVelocity (fun τ => h (γ τ)) t) (s i (γ t)) p +
        a * ∑ i, y i * s i (γ t) p) t := by
    intro y hy
    have h1 : ∀ v, ContDiffOn ℝ ∞ (fun τ => (∑ i, y i • F i (γ τ)) v) (γ ⁻¹' (W ∩ U)) := fun v => by
      simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
      exact ContDiffOn.sum fun i _ => contDiffOn_const.mul
        ((hF.contDiffOn i v).comp hγs.contDiffOn fun τ hτ => hτ.2)
    have h2 : ∀ τ ∈ γ ⁻¹' (W ∩ U), IsSectionOf hN k (h (γ τ)) (κ (γ τ)) (∑ i, y i • F i (γ τ))
        (∑ i, y i • s i (γ τ)) := fun τ hτ => IsSectionOf.sum_smul (fun i => (hsF _ hτ i).2) y
    obtain ⟨a, ha⟩ := hu (fun τ => h (γ τ)) ⟨fun τ => hh _, fun x i j => (hs x i j).comp hγs⟩ _ _
      hκ' _ _ (fun τ hτ => hF.span_eq _ hτ.2 ▸ Submodule.sum_mem _ fun i _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)) h1 (fun τ hτ =>
          ⟨Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hsF _ hτ i).1, h2 τ hτ⟩) t ht
            (hF.isHorizontalAt_line hγ ht.2 hy)
    exact ⟨a, fun p => by simpa using ha p⟩
  have h1 : ∀ i, ∃ a : ℂ, ∀ p, HasDerivAt (fun τ => s i (γ τ) p) (u (h (γ t))
      (markingVelocity (fun τ => h (γ τ)) t) (s i (γ t)) p + a * s i (γ t) p) t := fun i => by
    simpa [Pi.single_apply] using key (Pi.single i 1) (by simp)
  choose a ha using h1
  rcases isEmpty_or_nonempty (Fin d) with hd | ⟨⟨i₀⟩⟩
  · exact ⟨0, fun i => isEmptyElim i⟩
  refine ⟨a i₀, fun i p => ?_⟩
  suffices h2 : a i = a i₀ from h2 ▸ ha i p
  by_contra hne
  have hii : i ≠ i₀ := fun h => hne (congrArg a h)
  obtain ⟨b, hb⟩ := key (Pi.single i 1 + Pi.single i₀ 1) fun h => by
    simpa [hii] using congrFun h i
  have h2 := Fintype.linearIndependent_iff.1 hi
    (Pi.single i (b - a i) + Pi.single i₀ (b - a i₀)) (funext fun p => ?_)
  · have h3 : b = a i := by simpa [hii, sub_eq_zero] using h2 i
    have h4 : b = a i₀ := by simpa [hii.symm, sub_eq_zero] using h2 i₀
    exact hne (h3.symm.trans h4)
  · have h3 := (hb p).unique (((ha i p).add (ha i₀ p)).congr_of_eventuallyEq (.of_forall fun τ => by
      simp [add_mul, Finset.sum_add_distrib, Pi.single_apply]))
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.add_apply, add_mul,
      Finset.sum_add_distrib, Pi.single_apply, ite_mul, zero_mul, one_mul, Finset.sum_ite_eq',
      Finset.mem_univ, if_true, Pi.zero_apply] at h3 ⊢
    linear_combination h3

end LaszloRoute

end
