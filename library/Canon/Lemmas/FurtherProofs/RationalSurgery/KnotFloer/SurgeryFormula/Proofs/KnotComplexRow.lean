/-
The row of the knot complex of a diagram of a knot in the three-sphere.
-/
import Canon.FloerAnalysis.ComplexStructureIndependence.Proofs
import Canon.FloerAnalysis.CountsInNiceDiagrams.Proofs
import Canon.Lemmas.FloerAnalysis.Grid.OneBasepoint
import Canon.Lemmas.FloerAnalysis.SURG.KnotRow
import Canon.Lemmas.KnotFloer.SurgeryFormula.SwapNormalisation
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.Grid.Proofs.Agreement
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.Grid.Proofs.KnotHatModel
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.MINUS.Proofs.GenericGoodPaths
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.MINUS.Proofs.SquareZeroPath
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.SURG.Proofs.ColumnRowRank
import Canon.Lemmas.FurtherProofs.RationalSurgery.Grid.PresentationExists

/-!
# The row of the knot complex of a diagram

With its basepoints exchanged a doubly pointed diagram of a knot is one of the reversed knot, and
its hat complex is the row of the knot complex, the levels negated and the Maslov grading moved by
twice the level.  The comparison with grid diagrams makes it, up to shifts, a model of the hat
complex of the reversed knot, hence of the knot, and the bigraded symmetry removes the shifts: so
the row is a sphere line.

## Main results

* `KnotFloer.SurgeryFormula.isKnotDiagram_reverse`: the basepoints exchanged.
* `KnotFloer.SurgeryFormula.holdsForGenericPath_hasSphereRow`: the row for generic paths.
-/

open Set HeegaardFloer FloerAnalysis FurtherProofs.RationalSurgery.FloerAnalysis
open GridConcordance (IsHatKnotComplex shiftComplex)
open scoped Manifold ContDiff ENNReal
open Metric (sphere)

noncomputable section

namespace FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

open _root_.KnotFloer _root_.KnotFloer.SurgeryFormula
open FurtherProofs.RationalSurgery

/-- With the two families of basepoints exchanged a diagram of a knot is one of its reverse. -/
theorem isKnotDiagram_reverse {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [T2Space M] {g k : ℕ} {H₁ H₂ : Set M}
    {α β : Fin (g + k - 1) → Circle → M} {w z : Fin k → M} {K : Knot.Link I M 1}
    (h : Manifold3.IsKnotDiagram g k H₁ H₂ α β w z K) :
    Manifold3.IsKnotDiagram g k H₁ H₂ α β z w K.reverse where
  isPointed := h.isPointed.symm
  crosses i := by
    obtain ⟨s, t, ε, hε, hs, ht, hu⟩ := h.crosses i
    refine ⟨-t, -s, ε, hε, by simpa using ht, by simpa using hs, fun u hu' => ?_⟩
    obtain ⟨h₁, h₂, h₃, h₄⟩ := hu u hu'
    simp only [Knot.Link.reverse_apply, neg_sub, neg_add_rev, neg_neg]
    exact ⟨by simpa [sub_eq_add_neg, add_comm] using h₄,
      by simpa [sub_eq_add_neg, add_comm] using h₃,
      by simpa [sub_eq_add_neg, add_comm] using h₂,
      by simpa [sub_eq_add_neg, add_comm] using h₁⟩
  disjoint_basepoints := h.disjoint_basepoints.symm
  carrier_inter := by rw [Knot.Link.carrier_reverse, h.carrier_inter, union_comm]
  lower_arcs := by simpa only [Knot.Link.carrier_reverse] using h.lower_arcs
  upper_arcs := by simpa only [Knot.Link.carrier_reverse] using h.upper_arcs

variable {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}

/-- The diagram with the second basepoint as basepoint is one of the reversed knot, with the
first basepoint as the second. -/
theorem isKnotDiagramOf_secondPointed {D : PointedDiagram} {z : Fin D.k → D.Surface}
    (h : D.IsKnotDiagramOf (Manifold.sphereOrientation 3) z K) :
    (Surgery.secondPointed h).IsKnotDiagramOf (Manifold.sphereOrientation 3) D.w K.reverse := by
  obtain ⟨H₁, H₂, ι, hc, hK⟩ := id h
  exact ⟨H₁, H₂, ι, { hc with isPointed := hK.isPointed.2 }, isKnotDiagram_reverse hK⟩

variable
  (hBP : ∀ (K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (D : PointedDiagram) (z : Fin D.k → D.Surface),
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
              degreeHomology (vPower (D.k - 1)) e))

include hBP in
/-- **The row of a knot complex is a sphere line.**  Given the effect of extra pairs of
basepoints, for a generic path of a doubly pointed diagram of a knot in
the three-sphere every complex with the minus differential and relative gradings whose column is a
model of the hat complex of the knot has a sphere class in its row. -/
theorem holdsForGenericPath_hasSphereRow {D : PointedDiagram} (hk : D.k = 1)
    {z : Fin D.k → D.Surface} (hK : D.IsKnotDiagramOf (Manifold.sphereOrientation 3) z K)
    (A : AnalyticData D) (i₀ : Fin D.k) :
    A.HoldsForGenericPath fun J => ∀ C : KnotComplex D.Generator,
      C.differential =
        minusDifferential (range ∘ D.lower) (range ∘ D.upper) (fun _ : Fin 1 => D.w i₀) J →
      IsKnotFilteredComplex.IsRelativeGrading SymmetricProductSpace.mk (range ∘ D.lower)
        (range ∘ D.upper) (D.w i₀) (z i₀) C.maslov C.alexander →
      IsHatKnotComplex K (knotColumn C) → HasSphereRow C := by
  classical
  have : Subsingleton (Fin D.k) := by rw [hk]; infer_instance
  have : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
  obtain ⟨H₁, H₂, ι, hc, -⟩ := id hK
  have hD : D.IsDiagramOf (Manifold.sphereOrientation 3) := ⟨H₁, H₂, ι, hc⟩
  have hnull := fun f hf => hD.eq_zero_of_forall_isNull hk Diag.isNull_sphere_three (φ := f) hf
  -- the diagram with the basepoints exchanged and its hat complex
  let Q := Surgery.secondPointed hK
  have hQ : Q.IsKnotDiagramOf (Manifold.sphereOrientation 3) D.w K.reverse :=
    isKnotDiagramOf_secondPointed hK
  have : Subsingleton (Fin Q.k) := ‹Subsingleton (Fin D.k)›
  let A₀ : NearlySymmetricData Q := ⟨A.marked, A.nearDiagonal, A.metric,
    A.isData, A.meetsEveryRegion⟩
  obtain ⟨n, G, -, hG⟩ := Grid.Diagram.exists_presents_of_smooth le_rfl K.reverse
  obtain ⟨m, rfl⟩ := hG.exists_add_two
  obtain ⟨C₀, h₀⟩ := FloerAnalysis.Grid.exists_isHatKnotComplex hG
  obtain ⟨hG', hcmp⟩ := FloerAnalysis.Grid.exists_gridComparison hG
    (fun D x y φ => existsUnique_isMaslovIndex_and_index_formula_proved D x y φ)
    counts_in_nice_diagrams_polygonDomain
    (hBP K.reverse)
  obtain ⟨U, hU, hUd, hUP⟩ := A.holdsForGenericPath_forall (ι := Bool)
    (P := fun b J => cond b (DoublyPointed.IsGood ⟨D, i₀, hk, z i₀⟩ A J)
      (∃ C : GridConcordance.FilteredComplex,
        IsHatComplex Q J (Set.finite_range D.w).toFinset C ∧ IsHatKnotComplex K.reverse C))
    fun b => by
      cases b
      · exact FloerAnalysis.Grid.holdsForGenericPath_exists_isHatKnotComplex hG' hcmp
          (fun D D' e he hD A A' z hz =>
            areEquivalentForGenericPaths_of_offCurves D D' e he hD A A' z hz)
          h₀ Q hk D.w hQ A₀ A.disjoint_closure
      · exact DoublyPointed.holdsForGenericPath_isGood ⟨D, i₀, hk, z i₀⟩ A
  refine ⟨U, hU, hUd, fun J hJ C hC hrel hcol => ?_⟩
  obtain ⟨hpath, hreg⟩ : DoublyPointed.IsGood ⟨D, i₀, hk, z i₀⟩ A J.1 := hUP J hJ true
  obtain ⟨C₂, hC₂, h₂⟩ := hUP J hJ false
  rw [FloerAnalysis.Grid.finite_range_toFinset_eq (D := Q) i₀ D.w] at hC₂
  have h₂' : IsHatKnotComplex K C₂ := by simpa using h₂.reverse
  obtain ⟨e, hm, hl, hd⟩ := hC₂
  obtain ⟨hM, hA⟩ := FloerAnalysis.Grid.relative_gradings_of_isHatComplex (D := Q) i₀ e hm hl
  have : Finite D.Generator := D.finite_generator
  -- multiplicities of classes
  have hwoff : D.w i₀ ∈ offCurves (range ∘ D.lower) (range ∘ D.upper) := D.w_notMem i₀
  have hzoff : z i₀ ∈ offCurves (range ∘ D.lower) (range ∘ D.upper) := Q.w_notMem i₀
  -- the gradings of the copy are those of the row up to constants
  have hdiff : ∀ x y : D.Generator,
      (C₂.maslov (e.symm x) - C₂.maslov (e.symm y) = C.swap.maslov x - C.swap.maslov y) ∧
        C₂.level (e.symm x) - C₂.level (e.symm y) = C.swap.alexander x - C.swap.alexander y := by
    intro x y
    obtain ⟨φ, c, hc⟩ := FloerAnalysis.Grid.exists_class_multiplicity_of_isDiagramOf hD x y
    obtain ⟨μ, hμ, -⟩ := DiagramClasses.existsUnique_hasClassMaslovIndex D.isCurveFamily_lower
      D.isCurveFamily_upper D.crosses φ
    obtain ⟨f, hf⟩ := exists_isDomain φ
    have hnz := (hf _ hzoff (f (z i₀))).2 rfl
    have h1 : C₂.maslov (e.symm x) - C₂.maslov (e.symm y) = μ - 2 * f (z i₀) := by
      simpa [maslovDifference] using hM x y φ μ (fun _ => f (z i₀)) hμ fun _ => hnz
    have h2 : C₂.level (e.symm x) - C₂.level (e.symm y) = c - f (z i₀) := by
      have h := hA x y φ 0 (fun _ => f (z i₀)) (fun _ => c) (fun _ _ => hnz) fun _ _ => hc i₀
      simp [alexanderDifference, Finset.filter_true_of_mem] at h
      exact_mod_cast h
    have h3 := hrel.1 x y φ μ c hμ (hc i₀)
    have h4 := hrel.2 x y φ c (f (z i₀)) (hc i₀) hnz
    change _ = (C.maslov x - 2 * C.alexander x) - (C.maslov y - 2 * C.alexander y) ∧
      _ = -C.alexander x - -C.alexander y
    omega
  obtain ⟨μ, κ, hμκ⟩ : ∃ μ κ : ℤ, ∀ x : D.Generator,
      C.swap.maslov x + μ = C₂.maslov (e.symm x) ∧
        C.swap.alexander x + κ = C₂.level (e.symm x) := by
    rcases isEmpty_or_nonempty D.Generator with h | ⟨⟨x₀⟩⟩
    · exact ⟨0, 0, fun x => h.elim x⟩
    refine ⟨C₂.maslov (e.symm x₀) - C.swap.maslov x₀, C₂.level (e.symm x₀) - C.swap.alexander x₀,
      fun x => ?_⟩
    have := hdiff x x₀
    omega
  refine hasSphereRow_of_isHatKnotComplex C (μ := μ) (κ := κ) hcol h₂'
    (GridConcordance.equivalent_of_entries (C := C₂) (C' := shiftComplex (knotColumn C.swap) μ κ)
      (e : C₂.Generator ≃ D.Generator)
      (fun x => ((hμκ (e x)).1).trans (congrArg C₂.maslov (e.symm_apply_apply x)))
      (fun x => ((hμκ (e x)).2).trans (congrArg C₂.level (e.symm_apply_apply x))) fun x y => ?_)
  -- the entries along the line `j = 0`
  refine Eq.trans ?_ (hd x y).symm
  refine (DFunLike.congr_fun (LinearMap.congr_fun (knotColumn_d C.swap) (Finsupp.single (e x) 1))
    (e y)).trans ((constantPart_swap_differential_single_apply C (e x) (e y)).trans ?_)
  rw [hC, ← zero_sub (C.alexander (e x)), ← zero_sub (C.alexander (e y))]
  refine Eq.trans ?_ (congrArg (fun d => d (Finsupp.single (e x) 1) (e y))
    (FloerAnalysis.Grid.hatDifferential_eq_one (D := Q) (J := J.1) i₀)).symm
  have : Finite ↥(torus.model SymmetricProductSpace.mk (range ∘ D.lower) ∩
      torus.model SymmetricProductSpace.mk (range ∘ D.upper)) := D.finite_generator
  refine Surgery.infinityDifferential_row_eq SymmetricProductSpace.mk _ _ _ _ J.1 C.alexander 0
    (e x) (e y) ?_ ?_
  · refine A.finite_indexOneDiscs_of_isMinusRegular (p := 3) (by norm_num) ENNReal.ofNat_ne_top
      hpath hreg i₀ (M := C.maslov) (fun x y φ μ n hμ hn => ?_) hnull (e x) (e y)
    exact (hrel.1 x y φ μ n hμ hn).symm
  · intro φ _ ⟨⟨_, u, hu, rfl⟩⟩
    obtain ⟨f, hf⟩ := exists_isDomain φ
    refine ⟨f (D.w i₀), f (z i₀), GLUA.isClassMultiplicity_nonneg A.toNearlySymmetricData hpath hu
      hwoff ((hf _ hwoff _).2 rfl), hf _ hwoff, hf _ hzoff, ?_⟩
    exact (hrel.2 (e x) (e y) φ _ _ ((hf _ hwoff _).2 rfl) ((hf _ hzoff _).2 rfl)).symm

end FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula
