/-
Every knot-filtered complex of a path with a knot complex is a knot complex.
-/
import Canon.HeegaardFloer.Holomorphic.KnotFiltered
import Canon.KnotFloer.MappingCone
import Canon.Lemmas.FloerAnalysis.Grid.MinusEntries

/-!
# The laws of a knot complex

Gradings and a differential that form the knot-filtered complex of a diagram and a path obey the
laws of a knot complex as soon as some do.  The differential is the count of discs in both cases,
and along a disc that counts the gradings change by its index and multiplicities.

## Main results

* `FurtherTheory.SurgeryCone.exists_knotComplex_of_isKnotFilteredComplex`: the laws.
-/

open Finsupp HeegaardFloer KnotFloer
open scoped Manifold

open Metric (sphere)

namespace FurtherTheory.SurgeryCone

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {a b : Fin d → Set S} {w z : S}
  {J : ℝ → ∀ x : SymmetricProductSpace S d,
    TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
  {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}

omit [Nonempty S] in
/-- The second basepoint of a diagram lies off its curves. -/
theorem notMem_of_isDiagramOf (h : IsKnotFilteredComplex.IsDiagramOf a b w z K) :
    (∀ k, z ∉ a k) ∧ ∀ k, z ∉ b k := by
  obtain ⟨H₁, H₂, α, β, ι, hK, -, ha, hb⟩ := h
  have hz : ι z ∉ Manifold3.circleSet α ∪ Manifold3.circleSet β :=
    (hK.isPointed.2.basepoint_mem 0).2
  exact ⟨fun k hk => hz (Or.inl (Set.mem_iUnion.2 ⟨k, (ha k).subset hk⟩)),
    fun k hk => hz (Or.inr (Set.mem_iUnion.2 ⟨k, (hb k).subset hk⟩))⟩

/-- **Every knot-filtered complex is a knot complex.**  When one knot complex is the knot-filtered
complex of a path, the gradings and the differential of every knot-filtered complex of the path are
those of a knot complex. -/
theorem exists_knotComplex_of_isKnotFilteredComplex {C₀ : KnotComplex ↥(torus a ∩ torus b)}
    {P₀ P : ℤ → AddSubgroup (↥(torus a ∩ torus b) →₀ MvPolynomial (Fin 1) (ZMod 2))}
    {F₀ F : ℤ → Submodule (ZMod 2) (↥(torus a ∩ torus b) →₀ MvPolynomial (Fin 1) (ZMod 2))}
    (h₀ : IsKnotFilteredComplex a b w z J K C₀.maslov C₀.alexander C₀.differential P₀ F₀)
    {M A : ↥(torus a ∩ torus b) → ℤ}
    {δ : (↥(torus a ∩ torus b) →₀ MvPolynomial (Fin 1) (ZMod 2)) →ₗ[MvPolynomial (Fin 1) (ZMod 2)]
      (↥(torus a ∩ torus b) →₀ MvPolynomial (Fin 1) (ZMod 2))}
    (h : IsKnotFilteredComplex a b w z J K M A δ P F) :
    ∃ C : KnotComplex ↥(torus a ∩ torus b),
      C.maslov = M ∧ C.alexander = A ∧ C.differential = δ := by
  have := C₀.finite_generator
  obtain ⟨hza, hzb⟩ := notMem_of_isDiagramOf h.diagram
  obtain rfl : δ = C₀.differential := h.differential_eq.trans h₀.differential_eq.symm
  have key : ∀ x y, ∀ m ∈ (C₀.differential (single x 1) y).support,
      M x - M y = C₀.maslov x - C₀.maslov y ∧ A x - A y = C₀.alexander x - C₀.alexander y := by
    intro x y m hm
    rw [MvPolynomial.mem_support_iff, h.differential_eq,
      FloerAnalysis.Grid.coeff_minusDifferential (M := M) fun x y φ μ n hμ hn => by
        simpa [maslovDifference] using h.relative.1 x y φ μ (n 0) hμ (hn 0)] at hm
    obtain ⟨φ, hφ, ⟨-, hk⟩, -⟩ :=
      FloerAnalysis.HatDifferential.exists_class_of_diskCount_ne_zero hm
    obtain ⟨n, hn⟩ := FloerAnalysis.CLS.exists_hasClassMultiplicity hza hzb φ
    have hw := (hk 0 _).2 rfl
    exact ⟨(h.relative.1 x y φ 1 _ hφ hw).trans (h₀.relative.1 x y φ 1 _ hφ hw).symm,
      (h.relative.2 x y φ _ n hw hn).trans (h₀.relative.2 x y φ _ n hw hn).symm⟩
  exact ⟨{ differential := C₀.differential, maslov := M, alexander := A,
           finite_generator := C₀.finite_generator, differential_sq := C₀.differential_sq,
           maslov_differential := fun x y m hm => by
             have := C₀.maslov_differential x y m hm
             have := (key x y m hm).1
             omega
           alexander_differential := fun x y m hm => by
             have := C₀.alexander_differential x y m hm
             have := (key x y m hm).2
             omega }, rfl, rfl, rfl⟩

end FurtherTheory.SurgeryCone
