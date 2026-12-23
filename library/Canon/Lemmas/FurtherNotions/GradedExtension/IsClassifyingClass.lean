/-
The classification of extensions by their classifying classes.
-/
import Canon.Lemmas.AlgebraicTopology.KanRealization.ClassAlongEdge
import Canon.Lemmas.FurtherNotions.GradedExtension.ChartAlongEdge
import Canon.Lemmas.FurtherNotions.GradedExtension.ComponentChart
import Canon.FurtherTheorems.ExtensionMap

/-!
# Extensions and their classifying classes

* `FurtherNotions.GradedExtension.isCharted_extensionMap`: an extension has a chart over the data of the
  map of nerves built from its homogeneous components.
* `FurtherNotions.GradedExtension.exists_equiv_isClassifyingClass`: extensions up to equivalence are the
  pointed homotopy classes of maps of classifying spaces, an extension standing for the class that
  classifies it.
-/

noncomputable section

universe w

open CategoryTheory MonoidalCategory TensorCat TensorCat.BimodClass TensorCat.GradedExtension
  FurtherTheorems

open AlgebraicTopology (PointedHomotopyClasses nerveClassifyingSpace)

namespace FurtherNotions.GradedExtension

variable {k : Type w} [Field k] {C : FinTensorCat.{w, w, w + 1} k} {G : Type (w + 2)} [Group G]

/-- An extension has a chart over the map of nerves built from its components. -/
theorem isCharted_extensionMap (E : GradedExtension C G) : IsCharted E (extensionMap E) := by
  let K := componentComparisons E (J := SingleObj G) (fun f => (f : G)⁻¹)
    fun f g => mul_inv_rev (g : G) f
  have h : K.data.toMap = extensionMap E := by
    ext ⟨⟨n⟩⟩ σ
    exact Simplex.ext' (fun _ _ _ => rfl) (fun _ _ => HEq.rfl) fun _ _ _ =>
      heq_of_eq (BimodClass.AssocIso.ext' (assocIso_componentComparison E _ _ _ _))
  rw [IsCharted, ← h, NerveData.ofMap_toMap]
  exact ⟨K.chart⟩

/-- The classification of extensions sends an extension to the class that classifies every extension
over whose map of nerves it has a chart. -/
theorem exists_equiv_isCharted [IsAlgClosed k] [Finite G] (hC : IsFusion k C.carrier) :
    ∃ e : Quot (@GradedExtension.IsEquivalent k _ C G _) ≃
        PointedHomotopyClasses (nerveClassifyingSpace G) (brauerPicardSpace C),
      ∀ E E', IsCharted E (extensionMap E') → ∀ c,
        e (Quot.mk _ E) = c ↔ IsClassifyingClass E' c := by
  have : Simple (𝟙_ C.carrier) := hC.simple_unit
  have : SSet.KanComplex (brauerPicardSSet C) := kanComplex_brauerPicardSSet C
  obtain ⟨e, he⟩ := exists_equiv_pointedHomotopyClasses (G := G) hC
  refine ⟨e, fun E E' h => SSet.eq_iff_exists_homotopy_along (T := IsCharted E)
    (P := fun s => (s.edge 0 1 (Fin.zero_le 1)).1.IsEquivalent (FinBimodCat.regular C))
    (fun _ => .of_homotopy) (he E) h
    ((exists_edge_δ_eq (brauerPicardPresentation C) _ (brauerPicardVertex C)
      (brauerPicardClass k C).unit).imp fun s h => ⟨h.1, h.2.1, ?_⟩)⟩
  exact (congrArg (fun M => M.1.IsEquivalent (FinBimodCat.regular C)) h.2.2).mpr
    ⟨𝟙 (FinBimodCat.regular C), inferInstanceAs (𝟭 C.carrier).IsEquivalence⟩

/-- **The classification of extensions by classes of maps of classifying spaces**: extensions up to
equivalence are the pointed homotopy classes, an extension standing for the class that classifies
it. -/
theorem exists_equiv_isClassifyingClass [IsAlgClosed k] [Finite G] (hC : IsFusion k C.carrier) :
    ∃ e : Quot (@GradedExtension.IsEquivalent k _ C G _) ≃
        PointedHomotopyClasses (nerveClassifyingSpace G) (brauerPicardSpace C),
      ∀ E c, e (Quot.mk _ E) = c ↔ IsClassifyingClass E c :=
  (exists_equiv_isCharted hC).imp fun _ he E => he E E (isCharted_extensionMap E)

end FurtherNotions.GradedExtension

end
