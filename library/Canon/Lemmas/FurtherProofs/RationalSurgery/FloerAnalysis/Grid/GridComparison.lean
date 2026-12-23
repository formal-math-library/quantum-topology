/-
The tilde complex of a grid diagram against the hat complexes of doubly pointed diagrams.
-/
import Canon.Algebra.Module.GradedModule.GradedTensor
import Canon.FloerAnalysis.TensorV
import Canon.Lemmas.FloerAnalysis.Grid.HatComplexTilde
import Canon.Lemmas.FloerAnalysis.Grid.TorusAdmissible
import Canon.Lemmas.FloerAnalysis.Grid.TorusNice
import Canon.Lemmas.FloerAnalysis.TR.PathSpace.Taming
import Canon.Lemmas.GridConcordance.Symmetry.Presentation
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.Grid.TorusKnotDiagram

/-!
# A grid diagram against the doubly pointed diagrams of its knot

If `G₀` presents the knot `K`, the torus diagram of the transpose `G` of `G₀` is an admissible nice
diagram of `K` with one pair of basepoints in every column.  So, given the index formula, the
counts in nice diagrams and the effect of extra pairs of basepoints, the filtered tilde complex
of `G` is, up to shifts, the hat complex of any doubly pointed diagram of `K` tensored with a
power of `V` (Manolescu, Ozsváth and Sarkar, Corollary 3.4).  The grid invariant `τ` of `G` is
that of `G₀`, as reversing the knot keeps the filtered complex.

## Main results

* `FloerAnalysis.Grid.exists_gridComparison`: the comparison.
-/

noncomputable section

namespace FurtherProofs.RationalSurgery.FloerAnalysis.Grid

open _root_.FloerAnalysis _root_.FloerAnalysis.Grid
open Set HeegaardFloer
open _root_.Grid (Diagram)
open GridConcordance (wPower shiftComplex tildeComplex)
open scoped Manifold ContDiff

variable {n : ℕ} {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}

/-- The finite set of the centres of the squares with an `X`, as the points of a family. -/
theorem finite_range_squareCentre_toFinset (G : Diagram n) :
    (Set.finite_range fun i => squareCentre n i (G.X i)).toFinset = blackPoints G := by
  classical
  ext p
  simp [blackPoints]

/-- Some path has a property that holds for a generic path. -/
theorem exists_of_holdsForGenericPath {D : PointedDiagram} (A : NearlySymmetricData D)
    {P : (ℝ → ∀ x : SymmetricProductSpace D.Surface D.d,
      TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x) → Prop}
    (h : A.HoldsForGenericPath P) : ∃ J, P J := by
  obtain ⟨t, -, hd, hP⟩ := h
  obtain ⟨K, hK⟩ := A.exists_isNearlySymmetric
  have : Nonempty (nearlySymmetricPaths SymmetricProductSpace.mk A.nearDiagonal A.metric
      {F | IsNearlySymmetric (range ∘ D.lower) (range ∘ D.upper) A.marked A.nearDiagonal
        A.metric F}) := ⟨⟨fun _ => K, hK.2, fun _ _ => hK⟩⟩
  obtain ⟨J, hJ⟩ := hd.nonempty
  exact ⟨_, hP J hJ⟩

/-- Two properties that hold for generic paths hold together for some path. -/
theorem exists_and_of_holdsForGenericPath {D : PointedDiagram} (A : NearlySymmetricData D)
    {P Q : (ℝ → ∀ x : SymmetricProductSpace D.Surface D.d,
      TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x) → Prop}
    (hP : A.HoldsForGenericPath P) (hQ : A.HoldsForGenericPath Q) : ∃ J, P J ∧ Q J := by
  obtain ⟨J, hJ⟩ := exists_of_holdsForGenericPath A
    (A.holdsForGenericPath_forall (P := fun b : Bool => if b then P else Q) fun b => by
      cases b <;> assumption)
  exact ⟨J, by simpa using hJ true, by simpa using hJ false⟩

/-- A subquotient without classes has every element of the cycles among the boundaries. -/
theorem mem_of_subsingleton_subquotient {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    {A B : Submodule R M} (h : Subsingleton (Submodule.subquotient A B)) {x : M} (hx : x ∈ A) :
    x ∈ B := by
  have : (⟨x, hx⟩ : A) ∈ B.comap A.subtype := by
    rw [← Submodule.Quotient.mk_eq_zero]
    exact Subsingleton.elim _ _
  exact this

/-- A complex with trivial homology in a degree has every cycle of that degree as a boundary. -/
theorem mem_range_of_subsingleton_degreeHomology {C : GridConcordance.FilteredComplex} {d : ℤ}
    (h : Subsingleton (degreeHomology C d)) {c : C.Generator →₀ ZMod 2} (hc : c ∈ C.grading d)
    (hd : C.d c = 0) : c ∈ LinearMap.range C.d :=
  LinearMap.map_le_range (mem_of_subsingleton_subquotient (A := C.grading d ⊓ LinearMap.ker C.d)
    (B := (C.grading (d + 1)).map C.d) h ⟨hc, hd⟩)

/-- **The comparison.**  For a presentation `G₀` of `K` with transpose `G`, and every admissible
doubly pointed diagram of `K`, generic paths give copies of the hat complex whose cycles in
non-zero degrees bound and to which the tilde complex of `G` is equivalent, up to shifts, after
tensoring with a power of `V`. -/
theorem exists_gridComparison {m : ℕ} {G₀ : Diagram (m + 1)} (hG : G₀.Presents K)
    (hindex : ∀ (D : PointedDiagram) (x y : D.Generator)
      (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1),
      (∃! μ : ℤ, IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ μ) ∧
        (∃ f : D.Surface → ℤ, FloerAnalysis.IsDomain (range ∘ D.lower) (range ∘ D.upper) φ f) ∧
        ∀ (μ : ℤ) (f : D.Surface → ℤ),
          IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ μ →
          FloerAnalysis.IsDomain (range ∘ D.lower) (range ∘ D.upper) φ f →
            (μ : ℚ) = eulerMeasure (range ∘ D.lower) (range ∘ D.upper) f +
              pointMeasure (range ∘ D.lower) (range ∘ D.upper) f x.1 +
              pointMeasure (range ∘ D.lower) (range ∘ D.upper) f y.1)
    (hnice : ∀ (D : PointedDiagram) (A : AnalyticData D),
      Manifold3.IsNiceDiagram (univ : Set D.Surface) D.lower D.upper (range D.w) →
      A.HoldsForGenericPath fun J => ∀ (x y : D.Generator)
        (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1),
        IsWFree (range ∘ D.lower) (range ∘ D.upper) D.w φ →
        IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ 1 →
          (∀ f, FloerAnalysis.IsDomain (range ∘ D.lower) (range ∘ D.upper) φ f →
              (IsPolygonDomain (range ∘ D.lower) (range ∘ D.upper) 1 x.1 y.1 f ∨
                IsPolygonDomain (range ∘ D.lower) (range ∘ D.upper) 2 x.1 y.1 f) →
            (¬ (D.genus = 2 ∧ D.k = 1) →
              Odd (unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.lower))
                (torus (range ∘ D.upper)) x.1 y.1 φ).ncard) ∧
            Odd (⋃ (ψ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
                x.1 y.1) (_ : FloerAnalysis.IsDomain (range ∘ D.lower) (range ∘ D.upper) ψ f),
              unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.lower))
                (torus (range ∘ D.upper)) x.1 y.1 ψ).ncard) ∧
          ((¬ ∃ f, FloerAnalysis.IsDomain (range ∘ D.lower) (range ∘ D.upper) φ f ∧
              (IsPolygonDomain (range ∘ D.lower) (range ∘ D.upper) 1 x.1 y.1 f ∨
                IsPolygonDomain (range ∘ D.lower) (range ∘ D.upper) 2 x.1 y.1 f)) →
            moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.lower))
              (torus (range ∘ D.upper)) x.1 y.1 φ = ∅))
    (hBP : ∀ (D : PointedDiagram) (z : Fin D.k → D.Surface),
      D.IsKnotDiagramOf (Manifold.sphereOrientation 3) z K → D.IsAdmissible →
      ∀ (data : AnalyticData D) (D' : PointedDiagram), D'.k = 1 →
      ∀ z' : Fin D'.k → D'.Surface,
      D'.IsKnotDiagramOf (Manifold.sphereOrientation 3) z' K → D'.IsAdmissible →
      ∀ data' : AnalyticData D',
      ∃ P P', data.HoldsForGenericPath P ∧ data'.HoldsForGenericPath P' ∧
        ∀ J J', P J → P' J' →
          (∃ C, IsHatComplex D J (Set.finite_range z).toFinset C) ∧
          (∃ C', IsHatComplex D' J' (Set.finite_range z').toFinset C' ∧
            Nonempty (degreeHomology C' 0 ≃ₗ[ZMod 2] ZMod 2) ∧
            ∀ e, e ≠ 0 → Subsingleton (degreeHomology C' e)) ∧
          ∀ C C', IsHatComplex D J (Set.finite_range z).toFinset C →
            IsHatComplex D' J' (Set.finite_range z').toFinset C' →
            Nonempty (degreeHomology C' 0 ≃ₗ[ZMod 2] ZMod 2) →
            ∃ μ a : ℤ,
              C.Equivalent (shift (C'.tensor (vPower (D.k - 1))) μ a) ∧
              (∀ e s : ℤ, Nonempty (associatedGradedHomology C (e + μ) (s + a) ≃ₗ[ZMod 2]
                GradedModule.GradedTensor (ZMod 2)
                  (fun p : ℤ × ℤ => associatedGradedHomology C' p.1 p.2)
                  (fun p : ℤ × ℤ => HeegaardFloer.vSpacePower (fun _ : Fin 1 => D.k - 1) p.1
                    fun _ => (p.2 : ℚ)) (e, s))) ∧
              ∀ e : ℤ, Nonempty (degreeHomology C (e + μ) ≃ₗ[ZMod 2]
                degreeHomology (vPower (D.k - 1)) e)) :
    G₀.transpose.Presents K.reverse ∧
      ∀ (D : PointedDiagram) (z : Fin D.k → D.Surface), D.k = 1 →
        D.IsKnotDiagramOf (Manifold.sphereOrientation 3) z K → D.IsAdmissible →
        ∀ data : AnalyticData D, data.HoldsForGenericPath fun J =>
          ∃ (C : GridConcordance.FilteredComplex) (μ κ : ℤ),
            IsHatComplex D J (Set.finite_range z).toFinset C ∧
            (∀ d : ℤ, d ≠ 0 → ∀ c ∈ C.grading d, C.d c = 0 → c ∈ LinearMap.range C.d) ∧
            (tildeComplex G₀.transpose).Equivalent
              (shiftComplex (C.tensor (wPower m)) μ κ) := by
  refine ⟨GridConcordance.presents_transpose hG, fun D z hk hD hadm data => ?_⟩
  have hn : m + 1 ≠ 0 := Nat.succ_ne_zero m
  obtain ⟨A, -⟩ := exists_analyticData G₀.transpose hn
  obtain ⟨P, P', hP, hP', hrun⟩ := hBP (torusDiagram G₀.transpose hn)
    (fun i => squareCentre (m + 1) i (G₀.transpose.X i)) (isKnotDiagramOf_torusDiagram hn hG)
    (isAdmissible_torusDiagram _ hn) A D hk z hD hadm data
  obtain ⟨J₀, hJ₀, hcount⟩ := exists_and_of_holdsForGenericPath A.toNearlySymmetricData hP
    (hnice (torusDiagram G₀.transpose hn) A (isNiceDiagram_torusDiagram _ hn))
  obtain ⟨t, ht, htd, hPt⟩ := hP'
  refine ⟨t, ht, htd, fun J hJ => ?_⟩
  obtain ⟨-, ⟨C', hC', h0, hne⟩, heq⟩ := hrun J₀ J.1 hJ₀ (hPt J hJ)
  have hG' : IsHatComplex (torusDiagram G₀.transpose hn) J₀
      (Set.finite_range fun i => squareCentre (m + 1) i (G₀.transpose.X i)).toFinset
      (tildeComplex G₀.transpose) := by
    rw [finite_range_squareCentre_toFinset]
    exact isHatComplex_tildeComplex _ hn (hindex (torusDiagram G₀.transpose hn)) hcount
  obtain ⟨μ, κ, he, -⟩ := heq _ C' hG' hC' h0
  exact ⟨C', μ, κ, hC', fun d hd c hc hdc =>
    mem_range_of_subsingleton_degreeHomology (hne d hd) hc hdc, he⟩

end FurtherProofs.RationalSurgery.FloerAnalysis.Grid
