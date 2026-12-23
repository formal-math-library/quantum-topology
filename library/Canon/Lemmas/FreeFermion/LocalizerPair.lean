import Canon.Lemmas.FreeFermion.Estimate

/-!
# The pair of localizers of two families of coefficients
-/

namespace FreeFermion

open Matrix

variable {G : Symm} {X : Type} [TopologicalSpace X] {τ : G.ι → C(X, X)} {Y : Set X}
  {n : Type} [Fintype n] [DecidableEq n] {M N : ℕ}

/-- The block operator of coefficients, weights and a profile. -/
noncomputable def localizer (a : ℤ → X → Matrix n n ℂ) (w : X → Site M → Site M → ℝ)
    (δ : X → Site M → ℝ) (x : X) :
    Matrix ((n × Site M) ⊕ (n × Site M)) ((n × Site M) ⊕ (n × Site M)) ℂ :=
  fromBlocks (locMat a (w x) x) (posMat n (δ x)) (posMat n (δ x)) (-locMat a (w x) x)

/-- Continuous invariant weights and an odd continuous profile. -/
structure IsShape (τ : G.ι → C(X, X)) (w : X → Site M → Site M → ℝ) (δ : X → Site M → ℝ) :
    Prop where
  /-- Continuity of the weights. -/
  continuous_weight : ∀ i l, Continuous fun x => w x i l
  /-- Continuity of the profile. -/
  continuous_profile : ∀ i, Continuous fun x => δ x i
  /-- The weights are symmetric. -/
  weight : ∀ x, IsWeight (w x)
  /-- The profile is odd. -/
  odd : ∀ x r i, δ x (siteAct r i) = (r : ℤ) * δ x i
  /-- The weights are invariant. -/
  weight_invariant : ∀ j x, w (τ j x) = w x
  /-- The profile is invariant. -/
  profile_invariant : ∀ j x, δ (τ j x) = δ x

/-- The localizer is a Hamiltonian for the data with one generator more, if invertible. -/
lemma isHam_localizer {R : Rep G n} {e : G.ι → ℤˣ} {a : ℤ → X → Matrix n n ℂ}
    (ha : IsCoef R τ e N a) {w : X → Site M → Site M → ℝ} {δ : X → Site M → ℝ}
    (hs : IsShape τ w δ) (hu : ∀ x, IsUnit (localizer a w δ x)) :
    IsHam ((R.onSites e M).double e) (extAct e τ) (localizer a w δ) := by
  refine isHam_double ?_ ?_ (fun x => ha.isHermitian_locMat (hs.weight x) x)
    (fun x => isHermitian_posMat _) hu (fun i x => ?_) (fun i x => ?_)
  · exact continuous_matrix fun p q => (Complex.continuous_ofReal.comp
      (hs.continuous_weight _ _)).mul ((ha.continuous _).matrix_elem _ _)
  · exact Continuous.matrix_diagonal (continuous_pi fun p =>
      Complex.continuous_ofReal.comp (hs.continuous_profile p.2))
  · have := ha.equivAt_locMat (hs.weight x) i x
    rwa [show locMat a (w x) (τ i x) = locMat a (w (τ i x)) (τ i x) by rw [hs.weight_invariant]]
      at this
  · rw [hs.profile_invariant]
    exact posMat_equiv R e (hs.odd x) i

/-- Coefficients equal at a point give equal localizers there. -/
lemma localizer_congr {a a' : ℤ → X → Matrix n n ℂ} (w : X → Site M → Site M → ℝ)
    (δ : X → Site M → ℝ) {x : X} (h : ∀ d, a d x = a' d x) :
    localizer a w δ x = localizer a' w δ x := by
  simp only [localizer, locMat, h]

/-- The pair of localizers of two coefficient families agreeing on `Y`. -/
noncomputable def localizerPair (R : Rep G n) (e : G.ι → ℤˣ) (a a₀ : ℤ → X → Matrix n n ℂ)
    (w : X → Site M → Site M → ℝ) (δ : X → Site M → ℝ) (ha : IsCoef R τ e N a)
    (ha₀ : IsCoef R τ e N a₀) (heq : ∀ d, ∀ x ∈ Y, a d x = a₀ d x) (hs : IsShape τ w δ)
    (hu : ∀ x, IsUnit (localizer a w δ x)) (hu₀ : ∀ x, IsUnit (localizer a₀ w δ x)) :
    Data (G.ext e) (extAct e τ) Y ((n × Site M) ⊕ (n × Site M)) where
  rep := (R.onSites e M).double e
  H := localizer a w δ
  H₀ := localizer a₀ w δ
  ham := isHam_localizer ha hs hu
  ham₀ := isHam_localizer ha₀ hs hu₀
  eqOn x hx := localizer_congr w δ fun d => heq d x hx

end FreeFermion
