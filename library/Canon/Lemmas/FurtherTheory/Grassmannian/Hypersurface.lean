/-
Hypersurfaces in a complex projective space.
-/
import Canon.Lemmas.Algebra.MvPolynomialFactors
import Canon.Lemmas.Grassmannian.Projector

/-!
# Projective hypersurfaces

The points of `G(1, ℂ^n) × G(0, ℂ^n)` are the kernels of the non-zero linear forms on `ℂ^n`, so
their coefficients are homogeneous coordinates and this is the projective space of dimension
`n - 1`.  A homogeneous polynomial has a closed set of zeros in it.

## Main definitions

* `FurtherTheory.hypersurface F`: the points at which the polynomial `F` vanishes.

## Main results

* `FurtherTheory.isZariskiClosedPair_hypersurface`.
-/

open Module MvPolynomial Module.Grassmannian

namespace FurtherTheory

variable {n : ℕ}

/-- The homogeneous coordinates of the kernel of a linear form: its coefficients. -/
def homogeneousCoord (φ : Fin 1 → Dual ℂ (Fin n → ℂ)) (j : Fin n) : ℂ :=
  φ 0 (Pi.single j 1)

/-- The points of the projective space at which a polynomial in the homogeneous coordinates
vanishes. -/
def hypersurface (F : MvPolynomial (Fin n) ℂ) :
    Set (Grassmannian ℂ (Fin n → ℂ) 1 × Grassmannian ℂ (Fin n → ℂ) 0) :=
  {W | ∀ φ, W.1.IsCoframe φ → eval (homogeneousCoord φ) F = 0}

theorem homogeneousCoord_eq_pluckerCoord (φ : Fin 1 → Dual ℂ (Fin n → ℂ)) (j : Fin n) :
    homogeneousCoord φ j = pluckerCoord φ fun _ => Pi.single j 1 := by
  simp [homogeneousCoord, pluckerCoord]

/-- Two coframes of a point have proportional homogeneous coordinates. -/
theorem exists_homogeneousCoord_eq_smul {W : Grassmannian ℂ (Fin n → ℂ) 1}
    {φ ψ : Fin 1 → Dual ℂ (Fin n → ℂ)} (hφ : W.IsCoframe φ) (hψ : W.IsCoframe ψ) :
    ∃ c : ℂ, homogeneousCoord ψ = c • homogeneousCoord φ := by
  obtain ⟨c, hc⟩ := hφ.pluckerCoord_proportional hψ
  exact ⟨c, funext fun j => by
    rw [Pi.smul_apply, smul_eq_mul, homogeneousCoord_eq_pluckerCoord,
      homogeneousCoord_eq_pluckerCoord, hc]⟩

/-- A homogeneous polynomial vanishes at a point as soon as it does for one coframe. -/
theorem mem_hypersurface_iff {F : MvPolynomial (Fin n) ℂ} {d : ℕ} (hF : F.IsHomogeneous d)
    {W : Grassmannian ℂ (Fin n → ℂ) 1 × Grassmannian ℂ (Fin n → ℂ) 0}
    {φ : Fin 1 → Dual ℂ (Fin n → ℂ)} (hφ : W.1.IsCoframe φ) :
    W ∈ hypersurface F ↔ eval (homogeneousCoord φ) F = 0 := by
  refine ⟨fun h => h φ hφ, fun h ψ hψ => ?_⟩
  obtain ⟨c, hc⟩ := exists_homogeneousCoord_eq_smul hφ hψ
  rw [hc, eval_smul_of_isHomogeneous hF, h, mul_zero]

/-- The zeros of a homogeneous polynomial are closed. -/
theorem isZariskiClosedPair_hypersurface {F : MvPolynomial (Fin n) ℂ} {d : ℕ}
    (hF : F.IsHomogeneous d) : IsZariskiClosedPair (hypersurface F) := by
  refine ⟨{rename (fun j => Sum.inl fun _ => Pi.single j 1) F}, fun W φ ψ hφ _ => ?_⟩
  rw [mem_hypersurface_iff hF hφ]
  simp only [Set.mem_singleton_iff, forall_eq, eval_rename]
  rw [show pairCoord φ ψ ∘ (fun j => Sum.inl fun _ => Pi.single j 1) = homogeneousCoord φ from
    funext fun j => (homogeneousCoord_eq_pluckerCoord φ j).symm]

end FurtherTheory
