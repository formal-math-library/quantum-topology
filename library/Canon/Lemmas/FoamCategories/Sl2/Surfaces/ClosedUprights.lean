/-
The trace of an operator on the colourings of closed uprights that has symmetric values.
-/
import Canon.Lemmas.FoamCategories.Sl2.Surfaces.DotPolynomials
import Canon.Lemmas.FoamCategories.Sl2.Surfaces.Levels
import Canon.Lemmas.FoamCategories.Sl2.Surfaces.UprightTrace

/-!
# Closed uprights

When the uprights of a ladder are closed up to circles, a function on their colourings is a function
on the colourings of a web. If it has symmetric values between any foams, it is a polynomial in the
dots on the uprights, and so its trace is symmetric.

* `FoamCat.Sl2.IsClosedUp`: webs of closed uprights.
* `FoamCat.Sl2.IsClosedUp.exists_trace`: the trace of a function with symmetric values.
-/

open GlFoam GlFoam.Brick GlFoam.FoamBetween FloerLinks.ClassCyclic
open MvPolynomial (X)

noncomputable section

namespace FoamCat.Sl2

set_option maxSynthPendingDepth 3

variable {m : ℕ} {ℓ : Labels m} {O : ℤ × ℤ →₀ ℤ}

/-- The web of `O` is uprights with the labels `ℓ`, each closed up to a circle: every edge has the
colours of an upright, and the colourings are those of the uprights. -/
structure IsClosedUp (ℓ : Labels m) (O : ℤ × ℤ →₀ ℤ) : Prop where
  /-- Every edge has the colours of an upright. -/
  exists_mem_iff : ∀ e : Fin (web O).numEdges, ∃ j : Fin m, ∀ (o : HeightFamily O 2) (x : Fin 2),
    x ∈ familyColouring O o.1 e ↔ levelColouring m o.1 0 (finTwoEquiv x) j = true
  /-- The uprights have the labels `ℓ`. -/
  labels_eq : ∀ o : HeightFamily O 2, Colouring.labels (levelColouring m o.1 0) = ℓ
  /-- Every colouring of the uprights is one of the web. -/
  exists_eq : ∀ c : Colouring m, Colouring.labels c = ℓ →
    ∃ o : HeightFamily O 2, levelColouring m o.1 0 = c

variable {K : Type*} [Field K] {φ : MvPolynomial (Fin 2) ℤ →+* K}

/-- The polynomials in the dots on the edges are those in the dots on the uprights. -/
theorem IsClosedUp.exists_dotAlgebra (hO : IsClosedUp ℓ O) (h0 : φ (X 0) + φ (X 1) = 0)
    {P : (Fin (web O).numEdges → Finset (Fin 2)) → K} (hP : P ∈ dotPolynomials φ (web O)) :
    ∃ P' ∈ dotAlgebra (symmetricValues φ) (dotVar φ) ℓ, ∀ o : HeightFamily O 2,
      P (familyColouring O o.1) = P' (levelColouring m o.1 0) := by
  induction hP using Algebra.adjoin_induction with
  | mem P hP =>
    obtain ⟨e, rfl⟩ := hP
    obtain ⟨j, hj⟩ := hO.exists_mem_iff e
    have key : ∀ (k : Fin 3) (P' : Bool → K), (∀ p q : Bool, p.toNat + q.toNat = (k : ℕ) →
        ((if p then φ (X 0) else 0) + if q then φ (X 1) else 0) = P' q) → ℓ j = k →
        ∀ o : HeightFamily O 2, edgeDot φ e (familyColouring O o.1) =
          P' (levelColouring m o.1 0 true j) := fun k P' h hk o => by
      rw [← h _ _ (hk ▸ labels_eq_iff_toNat.1 (hO.labels_eq o) j)]
      refine ((congrArg (fun S => ∑ i ∈ S, φ (X i)) (Finset.univ_inter _).symm).trans
        (Finset.sum_ite_mem _ _ _).symm).trans ?_
      simp only [Fin.sum_univ_two, hj o]
      rfl
    match h : ℓ j with
    | 0 => exact ⟨0, zero_mem _, key 0 0 (fun p q h => by cases p <;> cases q <;> simp at h ⊢) h⟩
    | 1 =>
      exact ⟨_, neg_mem (Algebra.subset_adjoin ⟨j, h, rfl⟩), key 1 (-dotVar φ) (fun p q h => by
        cases p <;> cases q <;> simp [dotVar] at h ⊢ <;> rfl) h⟩
    | 2 => exact ⟨0, zero_mem _, key 2 0 (fun p q h => by
        cases p <;> cases q <;> simp [h0] at h ⊢) h⟩
  | algebraMap r => exact ⟨_, Subalgebra.algebraMap_mem _ r, fun _ => rfl⟩
  | add P Q _ _ hP hQ =>
    obtain ⟨P', hP', hP⟩ := hP
    obtain ⟨Q', hQ', hQ⟩ := hQ
    exact ⟨_, add_mem hP' hQ', fun o => congrArg₂ (· + ·) (hP o) (hQ o)⟩
  | mul P Q _ _ hP hQ =>
    obtain ⟨P', hP', hP⟩ := hP
    obtain ⟨Q', hQ', hQ⟩ := hQ
    exact ⟨_, mul_mem hP' hQ', fun o => congrArg₂ (· * ·) (hP o) (hQ o)⟩

/-- **The trace of a function with symmetric values** on the colourings of closed uprights is
symmetric. -/
theorem IsClosedUp.exists_trace (hO : IsClosedUp ℓ O) (h0 : φ (X 0) + φ (X 1) = 0)
    (hX : Transcendental ℤ (φ (X 0))) {D : Colouring m → K}
    (hD : ∀ (A : FoamBetween PlaneWeb.empty (web O)) (B : FoamBetween (web O) PlaneWeb.empty),
      ∃ s : SymPoly 2 ℤ, φ s.1 = ∑ o : HeightFamily O 2, specialValue φ
        (colourVector 2 A (familyColouring O o.1) * colourCovector 2 B (familyColouring O o.1)) *
          D (levelColouring m o.1 0)) :
    ∃ s : SymPoly 2 ℤ, φ s.1 = uprightTrace (dotVar φ) ℓ D := by
  have hφ := injective_of_transcendental h0 hX
  let f : (Fin (web O).numEdges → Finset (Fin 2)) → K :=
    Function.extend (fun o : HeightFamily O 2 => familyColouring O o.1)
      (fun o => D (levelColouring m o.1 0)) 0
  have hf : ∀ o : HeightFamily O 2, f (familyColouring O o.1) = D (levelColouring m o.1 0) :=
    fun o => Function.Injective.extend_apply (fun _ _ => familyColouring_injective) _ _ o
  obtain ⟨P, hP, h⟩ := exists_mem_dotPolynomials (f := f) (hasIntegralSplitting_web 2 O)
    (isClassCyclicOver_web_bot O) h0 hX fun A B => by
      obtain ⟨s, hs⟩ := hD A B
      refine ⟨s, hs.trans (Fintype.sum_of_injective
        (fun o : HeightFamily O 2 => familyColouring O o.1) (fun _ _ => familyColouring_injective)
        _ _ (fun γ hγ => ?_) fun o => ?_)⟩
      · rw [show f γ = 0 from Function.extend_apply' _ _ _ fun h => hγ h, mul_zero, zero_mul]
      · exact (congrArg₂ (· * ·) (specialValue_mul (colourVector_mem_specialisable hφ A _)
          (colourCovector_mem_specialisable hφ B _)) (hf o).symm).trans (mul_right_comm _ _ _)
  obtain ⟨P', hP', h'⟩ := hO.exists_dotAlgebra h0 hP
  have e : uprightTrace (dotVar φ) ℓ D = uprightTrace (dotVar φ) ℓ P' :=
    Finset.sum_congr rfl fun c hc => by
      obtain ⟨o, rfl⟩ := hO.exists_eq c (Finset.mem_filter.1 hc).2
      rw [← hf o, h _ o.2.isColouring, h' o]
  rw [e]
  have h₀ : dotVar φ false = -φ (X 0) := rfl
  have h₁ : dotVar φ true = -φ (X 1) := rfl
  refine uprightTrace_mem_of_mem_dotAlgebra (fun h => ?_) ?_ ?_ hP'
  · exact zero_ne_one (hφ (neg_injective h))
  · rw [h₀, h₁, ← neg_add, h0, neg_zero]
  · rw [h₁, eq_neg_of_add_eq_zero_right h0, neg_neg]
    exact sq_mem_symmetricValues h0

end FoamCat.Sl2
