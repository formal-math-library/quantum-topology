/-
Lemmas only: the normalised gradings of a doubly pointed diagram are unique.
-/
import Canon.Lemmas.FurtherTheory.KnotFloer.KnotComplexLaws
import Canon.Lemmas.FloerAnalysis.ALG.TopClass
import Canon.Lemmas.FloerAnalysis.CLS.Proofs.ClassesAtBasepoint
import Canon.Lemmas.FloerAnalysis.Grid.OneGeneratorTau
import Canon.Lemmas.FloerAnalysis.Grid.SurfaceDiagram
import Canon.Lemmas.LinkPoly.SymmetrizedAlexanderKnot

/-!
# Normalised gradings are unique

Any two generators of a doubly pointed diagram of a knot are joined by a class of disks, so two
Maslov gradings differ by a constant, and so do two Alexander gradings.  The homology of the sphere
in grading zero fixes the first constant, the Alexander polynomial the second.

## Main results

* `FurtherNotions.SignedKnotFloer.sub_eq_of_isRelativeGrading`: differences.
* `FurtherNotions.SignedKnotFloer.eq_of_isKnotFilteredComplex`: normalised gradings.
-/

open Set Function Finsupp HeegaardFloer FloerAnalysis
open scoped Manifold ContDiff LaurentPolynomial

noncomputable section

namespace FurtherNotions.SignedKnotFloer

/-- Of the gradings that differ by a constant one is normalised by the homology of the sphere. -/
theorem eq_zero_of_isSphereHomology {G : Type*} {D : (G →₀ ZMod 2) →ₗ[ZMod 2] (G →₀ ZMod 2)}
    {M : G → ℤ} (hD : ∀ x, ∀ y ∈ (D (single x 1)).support, M y = M x - 1) {c : ℤ}
    (h : IsKnotFilteredComplex.IsSphereHomology D M)
    (h' : IsKnotFilteredComplex.IsSphereHomology D fun x => M x + c) : c = 0 := by
  obtain ⟨v, hv, -, hnot, hall⟩ := h
  obtain ⟨v', hv', hdv', hnot', -⟩ := h'
  obtain ⟨u, hu⟩ := (hall v' hdv').resolve_left hnot'
  by_contra hc
  refine hnot ⟨-(u.filter fun x => M x = 0 + 1), ?_⟩
  have h₁ : v'.filter (fun x => M x = 0) = 0 := (filter_eq_zero_iff _ _).2 fun x hx => by
    by_contra hne
    have : M x + c = 0 := (mem_supported _ _).1 hv' (Finsupp.mem_support_iff.2 hne)
    omega
  have h₂ : v.filter (fun x => M x = 0) = v :=
    (filter_eq_self_iff _ _).2 fun x hx => (mem_supported _ _).1 hv (Finsupp.mem_support_iff.2 hx)
  rw [map_neg, map_filter_eq_filter_map hD, hu, filter_sub, h₁, h₂, zero_sub, neg_neg]

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] {d : ℕ}
  {a b : Fin d → Set S} {w z : S}
  {J : ℝ → ∀ x : SymmetricProductSpace S d,
    TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
  {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}

/-- **Differences.**  Relative gradings of a doubly pointed diagram of a knot have the same
differences. -/
theorem sub_eq_of_isRelativeGrading (hdiag : IsKnotFilteredComplex.IsDiagramOf a b w z K)
    {M A M' A' : ↥(torus a ∩ torus b) → ℤ}
    (h : IsKnotFilteredComplex.IsRelativeGrading SymmetricProductSpace.mk a b w z M A)
    (h' : IsKnotFilteredComplex.IsRelativeGrading SymmetricProductSpace.mk a b w z M' A')
    (x y : ↥(torus a ∩ torus b)) : M x - M y = M' x - M' y ∧ A x - A y = A' x - A' y := by
  obtain ⟨hza, hzb⟩ := FurtherTheory.SurgeryCone.notMem_of_isDiagramOf hdiag
  obtain ⟨H₁, H₂, α, β, ι, hknot, hc, ha, hb⟩ := hdiag
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have := Grid.subsingleton_torus_inter_zero a b
    rw [Subsingleton.elim x y]
    simp
  have hw : ι ∘ ![w] = ![ι w] := funext fun i => by rw [Subsingleton.elim i 0]; rfl
  have hz : ι ∘ ![z] = ![ι z] := funext fun i => by rw [Subsingleton.elim i 0]; rfl
  rw [← hw] at hc hknot
  rw [← hz] at hknot
  obtain ⟨la, lb, -, hl, -⟩ := PointedDiagram.exists_lifts_of_isComplex hc
  have hι := hc.complexStructure.isEmbedding.injective
  obtain rfl : a = range ∘ la := funext fun k => by
    rw [ha, show α k = ι ∘ la k from funext fun u => ((hl k u).1).symm, range_comp,
      preimage_image_eq _ hι]
    rfl
  obtain rfl : b = range ∘ lb := funext fun k => by
    rw [hb, show β k = ι ∘ lb k from funext fun u => ((hl k u).2).symm, range_comp,
      preimage_image_eq _ hι]
    rfl
  let D := PointedDiagram.ofComplex (w' := ![w]) hc hd hl fun _ => rfl
  have hK := Grid.isKnotDiagramOf_ofComplex hc hd hl (fun _ => rfl) hknot
  obtain ⟨φ, f, -, μ, hf, hμ, -⟩ :=
    PointedDiagram.exists_class_of_isKnotDiagramOf (D := D) hK x y
  obtain ⟨m, hm⟩ := CLS.exists_hasClassMultiplicity hza hzb φ
  have hn := (hf w (D.w_notMem (0 : Fin 1)) _).2 rfl
  exact ⟨(h.1 x y φ μ _ hμ hn).trans (h'.1 x y φ μ _ hμ hn).symm,
    (h.2 x y φ _ _ hn hm).trans (h'.2 x y φ _ _ hn hm).symm⟩

/-- A coefficient of a sum of multiples of the basis elements vanishes with its own term. -/
theorem finsum_single_apply_eq_zero {G k : Type*} [Semiring k] {f : G → k} {x : G} (h : f x = 0) :
    (∑ᶠ y, single y (f y)) x = 0 :=
  finsum_induction (fun v : G →₀ k => v x = 0) rfl (fun u v hu hv => by simp [hu, hv]) fun y => by
    by_cases hy : y = x
    · rw [hy, h]
      simp
    · exact single_eq_of_ne (Ne.symm hy)

/-- Of the Alexander gradings that differ by a constant one has the normalised Alexander
polynomial. -/
theorem eq_zero_of_isNormalizedAlexanderPolynomial {G : Type*} {M A : G → ℤ} {c : ℤ}
    (h : Alexander.IsNormalizedAlexanderPolynomial ↥K.complement
      (IsKnotFilteredComplex.eulerSum M A))
    (h' : Alexander.IsNormalizedAlexanderPolynomial ↥K.complement
      (IsKnotFilteredComplex.eulerSum M fun x => A x + c)) : c = 0 := by
  set Δ := IsKnotFilteredComplex.eulerSum M A
  have hmul : IsKnotFilteredComplex.eulerSum M (fun x => A x + c) = LaurentPolynomial.T c * Δ := by
    refine Eq.trans (finsum_congr fun x => ?_)
      ((AddAut.mulLeft (LaurentPolynomial.isUnit_T (R := ℤ) c).unit).map_finsum _).symm
    change ((M x).negOnePow : ℤ) • LaurentPolynomial.T (A x + c) =
      LaurentPolynomial.T c * (((M x).negOnePow : ℤ) • LaurentPolynomial.T (A x))
    rw [add_comm, LaurentPolynomial.T_add, mul_smul_comm]
  have hΔ : Δ ≠ 0 := fun h0 => by
    have := h.2.2
    rw [h0] at this
    simp at this
  have h1 := (Alexander.existsUnique_isNormalizedAlexanderPolynomial_complement K).unique h h'
  rw [hmul] at h1
  have h2 : LaurentPolynomial.T c = (1 : ℤ[T;T⁻¹]) :=
    mul_right_cancel₀ hΔ (by rw [← h1, one_mul])
  have h3 := congrArg (fun p : ℤ[T;T⁻¹] => p.coeff 0) (h2.trans LaurentPolynomial.T_zero.symm)
  simpa using h3

/-- **Normalised gradings are unique.** -/
theorem eq_of_isKnotFilteredComplex {M A M' A' : ↥(torus a ∩ torus b) → ℤ}
    {δ δ' : (↥(torus a ∩ torus b) →₀ MvPolynomial (Fin 1) (ZMod 2)) →ₗ[MvPolynomial (Fin 1)
      (ZMod 2)] (↥(torus a ∩ torus b) →₀ MvPolynomial (Fin 1) (ZMod 2))}
    {P P' : ℤ → AddSubgroup (↥(torus a ∩ torus b) →₀ MvPolynomial (Fin 1) (ZMod 2))}
    {F F' : ℤ → Submodule (ZMod 2) (↥(torus a ∩ torus b) →₀ MvPolynomial (Fin 1) (ZMod 2))}
    (h : IsKnotFilteredComplex a b w z J K M A δ P F)
    (h' : IsKnotFilteredComplex a b w z J K M' A' δ' P' F') : M = M' ∧ A = A' := by
  have hsub := sub_eq_of_isRelativeGrading h.diagram h.relative h'.relative
  obtain ⟨x₀⟩ : Nonempty ↥(torus a ∩ torus b) := by
    obtain ⟨c, -, -, hc, -⟩ := h.hat_homology
    by_contra hne
    have : IsEmpty ↥(torus.model SymmetricProductSpace.mk a ∩
      torus.model SymmetricProductSpace.mk b) := not_nonempty_iff.1 hne
    exact hc ⟨0, Subsingleton.elim _ _⟩
  have hM' : M' = fun x => M x + (M' x₀ - M x₀) := funext fun x => by
    have := (hsub x x₀).1
    omega
  have hA' : A' = fun x => A x + (A' x₀ - A x₀) := funext fun x => by
    have := (hsub x x₀).2
    omega
  have hM : M = M' := by
    have hS := h'.hat_homology
    rw [hM'] at hS
    have h0 := eq_zero_of_isSphereHomology (fun x y hy => ?_) h.hat_homology hS
    · rw [hM', h0]
      simp
    rw [Finsupp.mem_support_iff, IsKnotFilteredComplex.hatDifferential, linearCombination_single,
      one_smul] at hy
    obtain ⟨φ, hφ, hn, -⟩ := HatDifferential.exists_class_of_diskCount_ne_zero
      (mt (finsum_single_apply_eq_zero (f := fun y : ↥(torus a ∩ torus b) =>
        diskCount SymmetricProductSpace.mk a b J (x : SymmetricProductSpace S d) y fun φ =>
          HasClassMultiplicity SymmetricProductSpace.mk a b w φ 0)) hy)
    have := h.relative.1 x y φ 1 0 hφ hn
    omega
  refine ⟨hM, ?_⟩
  have hE := h'.euler
  rw [← hM, hA'] at hE
  rw [hA', eq_zero_of_isNormalizedAlexanderPolynomial h.euler hE]
  simp

end FurtherNotions.SignedKnotFloer

end
