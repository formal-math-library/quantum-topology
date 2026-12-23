/-
Limits of coupled operators whose terms move, in spaces that depend on a parameter.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.EndSigns
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.MovedPartners

/-!
# Coupled operators whose terms move, for a family of spaces

The limits of coupled operators form a path: first the term of the second operator moves, and then
the coupling is switched on.  If the space of values depends on a parameter, then so does this path.
If the coupled operators are partners, they stay partners with the first part of the path.

## Main definition

* `FurtherProofs.InstantonKnot.CoupledEnd.moved`: given couplings with a path of terms.

## Main results

* `FurtherProofs.InstantonKnot.continuous_movedPath_family`: **it depends continuously** on the
  parameter.
* `FurtherProofs.InstantonKnot.ArePartnerPaths.moved`: **partners stay partners.**
-/

open ContinuousLinearMap (adjoint)

noncomputable section

namespace FurtherProofs.InstantonKnot

universe u

variable {H K : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℝ K] {W : Type*} [TopologicalSpace W] {S : W → Type u}
  [∀ w, NormedAddCommGroup (S w)] [∀ w, InnerProductSpace ℝ (S w)] [∀ w, CompleteSpace (S w)]

/-- The couplings of `s`, followed by the map `Z`, while the term of the second operator moves along
the path `γ`. -/
def CoupledEnd.moved {S : Type u} [NormedAddCommGroup S] [InnerProductSpace ℝ S]
    (s : CoupledEnd H S) (Z : S →L[ℝ] K) {γ₀ γ₁ : K →L[ℝ] K} (γ : Path γ₀ γ₁) : MovedEnd H K where
  toCoupledEnd := s.changed Z γ₁
  start := γ₀
  terms := γ

/-- **The limits of coupled operators whose terms move depend continuously** on a parameter if this
is so for the terms, and if the first operator and the couplings do not change. -/
theorem continuous_movedPath_family {A : ∀ w, S w ≃L[ℝ] K} {s : ∀ w, MovedEnd H (S w)}
    {β : H →L[ℝ] H} {n : H →L[ℝ] K} {n' : K →L[ℝ] H} (h₁ : ∀ w, (s w).β₁ = β)
    (h₂ : Continuous fun y : W × unitInterval =>
      (A y.1).arrowCongr (A y.1) (adjoint ((s y.1).terms y.2)))
    (hn : ∀ w, A w ∘L (s w).n = n) (hn' : ∀ w, n' ∘L A w = adjoint (s w).n') (κ : ℝ) :
    Continuous fun y : W × unitInterval => (pairEquiv (.refl ℝ H) (A y.1)).arrowCongr
      (pairEquiv (.refl ℝ H) (A y.1)) ((s y.1).path κ y.2) := by
  let e (w : W) := (pairEquiv (.refl ℝ H) (A w)).arrowCongr (pairEquiv (.refl ℝ H) (A w))
  have he (w : W) : Continuous (e w) := (e w).continuous
  have h3 : Continuous fun w => (A w).arrowCongr (A w) (adjoint (s w).β₂) := by
    have h4 := h₂.comp (Continuous.prodMk_left (1 : unitInterval))
    exact h4.congr fun w => by simp
  have h4 := continuous_coupledPath_family (s := fun w => (s w).toCoupledEnd) h₁ h3 hn hn' κ
  have h5 : Continuous fun y : W × unitInterval => e y.1 ((s y.1).uncoupled y.2) := by
    have h6 (y : W × unitInterval) : e y.1 ((s y.1).uncoupled y.2) =
        termSum β ((A y.1).arrowCongr (A y.1) (adjoint ((s y.1).terms y.2))) := by
      rw [← h₁ y.1]
      rfl
    simp only [h6]
    exact continuous_termSum continuous_const h₂
  have h6 := Path.trans_continuous_family (fun w => ((s w).uncoupled).map (he w)) h5
    (fun w => ((s w).coupled κ).map (he w)) h4
  exact h6.congr fun y => (DFunLike.congr_fun
    (Path.map_trans (s y.1).uncoupled ((s y.1).coupled κ) (he y.1)) y.2).symm

section Partners

variable {S H' S' : Type u} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [CompleteSpace S]
  [NormedAddCommGroup H'] [InnerProductSpace ℝ H'] [CompleteSpace H'] [NormedAddCommGroup S']
  [InnerProductSpace ℝ S'] [CompleteSpace S'] {κ : ℝ}

private theorem isInvertible_moved {R : PathOperator H} {G : PathOperator S} {s : MovedEnd H S}
    (h₁ : (greenOperator R (.const ℝ s.β₁)).IsInvertible)
    (h₂ : ∀ z, (greenOperator G (.const ℝ (adjoint (s.terms z)))).IsInvertible)
    (h : ∀ z, (greenOperator (greenSum R G) (.const ℝ (s.toCoupledEnd.path κ z))).IsInvertible)
    (z : unitInterval) : (greenOperator (greenSum R G) (.const ℝ (s.path κ z))).IsInvertible := by
  obtain ⟨w, hw⟩ | ⟨w, hw⟩ := (Path.trans_range s.uncoupled (s.coupled κ)).subset ⟨z, rfl⟩
  · exact hw ▸ isInvertible_greenOperator_termSum h₁ (h₂ w)
  · exact hw ▸ h w

/-- **Partners stay partners** if the terms of the second operators move first. -/
theorem ArePartnerPaths.moved {R : PathOperator H} {G : PathOperator S} {R' : PathOperator H'}
    {G' : PathOperator S'} {J C : WithLp 2 (WithLp 2 (H × S) × WithLp 2 (H' × S')) →L[ℝ]
      WithLp 2 (WithLp 2 (H × S) × WithLp 2 (H' × S'))} {s : MovedEnd H S} {s' : MovedEnd H' S'}
    (h : ArePartnerPaths (greenSum R G) (greenSum R' G') J C (s.toCoupledEnd.path κ)
      (s'.toCoupledEnd.path κ))
    (h₁ : (greenOperator R (.const ℝ s.β₁)).IsInvertible)
    (h₂ : ∀ z, (greenOperator G (.const ℝ (adjoint (s.terms z)))).IsInvertible)
    (h₁' : (greenOperator R' (.const ℝ s'.β₁)).IsInvertible)
    (h₂' : ∀ z, (greenOperator G' (.const ℝ (adjoint (s'.terms z)))).IsInvertible) :
    ArePartnerPaths (greenSum R G) (greenSum R' G') J C (s.path κ) (s'.path κ) := by
  refine ⟨(s.path κ).continuous, (s'.path κ).continuous, isInvertible_moved h₁ h₂
    h.isInvertible_fst, isInvertible_moved h₁' h₂' h.isInvertible_snd, ?_⟩
  have h3 := h.isLinearBeside
  rw [CoupledEnd.path_one, CoupledEnd.path_one] at h3
  rwa [Path.target, Path.target]

end Partners

end FurtherProofs.InstantonKnot
