/-
Maps of classifying spaces up to free homotopy do not tell an extension from its conjugates.
-/
import Canon.Lemmas.FurtherNotions.GradedExtension.ClassifyingMap
import Canon.Lemmas.FurtherNotions.GradedExtension.ShiftedCylinder

/-!
# Conjugate extensions

* `FurtherTheorems.exists_common_homotopy`: maps of nerves built from an extension and from the
  extension with conjugated degrees are homotopic to one based map, by homotopies that move the base
  point along edges.
-/

noncomputable section

universe w

namespace FurtherTheorems

open AlgebraicTopology CategoryTheory Opposite FurtherNotions.GradedExtension Simplicial SSet TensorCat
  TensorCat.BimodClass

variable {k : Type w} [Field k] {C : FinTensorCat.{w, w, w + 1} k} {G : Type (w + 2)} [Group G]

/-- The map of nerves `φ` is homotopic to the based map `f`, and the base point moves along an
edge. -/
abbrev MovesAlongEdge (φ : nerve (SingleObj G) ⟶ brauerPicardSSet C)
    (f : nerveClassifyingSpace G ⟶ brauerPicardSpace C) : Prop :=
  let ψ : (nerveClassifyingSpace G).right ⟶ (brauerPicardSpace C).right := SSet.toTop.map φ
  ∃ (e : (brauerPicardSSet C) _⦋1⦌) (H : ψ.hom.Homotopy f.right.hom),
    ∀ t, H (t, (nerveClassifyingSpace G).pt) =
      simplexMap e (stdSimplexHomeomorphUnitInterval.symm t)

/-- Maps of nerves built from an extension and from the extension with conjugated degrees are
homotopic to the same based map. -/
theorem exists_common_homotopy {E : GradedExtension C G} (g : G)
    {φ φ' : nerve (SingleObj G) ⟶ brauerPicardSSet C} (h : IsCharted E φ)
    (h' : IsCharted (E.reindex (MulAut.conj g)) φ') :
    ∃ f : nerveClassifyingSpace G ⟶ brauerPicardSpace C,
      MovesAlongEdge φ f ∧ MovesAlongEdge φ' f := by
  obtain ⟨ψ, hψ, ⟨L⟩⟩ := exists_isCharted E
  obtain ⟨K⟩ := h
  obtain ⟨K'⟩ := h'
  let f : nerveClassifyingSpace G ⟶ brauerPicardSpace C :=
    Under.homMk (SSet.toTop.map ψ) (by
      ext
      exact (toTop_map_realizationPoint _ _).trans (congrArg realizationPoint hψ))
  have hd : ∀ {a b c : SingleObj G} (x : a ⟶ b) (y : b ⟶ c),
      (x ≫ y : G)⁻¹ = (x : G)⁻¹ * (y : G)⁻¹ := fun x y => mul_inv_rev (y : G) x
  refine ⟨f, ?_, ?_⟩
  · obtain ⟨e, H, -, hH⟩ := exists_homotopy_of_degrees (φ₀ := φ) (φ₁ := ψ) hd (fun _ => 1)
      (fun _ => (mul_one _).trans (one_mul _).symm) K L (SingleObj.star G)
    exact ⟨e, H, hH⟩
  · let L' : (E.reindex (MulAut.conj g)).Chart (J := SingleObj G)
        (fun x => MulAut.conj g (x : G)⁻¹) (NerveData.ofMap ψ) :=
      chartReindex L (MulAut.conj g) (𝟭 _) fun _ => rfl
    obtain ⟨e, H, -, hH⟩ := exists_homotopy_of_degrees (φ₀ := φ') (φ₁ := ψ) hd (fun _ => g⁻¹)
      (fun x => by
        change (x : G)⁻¹ * g⁻¹ = g⁻¹ * (g * (x : G)⁻¹ * g⁻¹)
        group) K' L' (SingleObj.star G)
    exact ⟨e, H, hH⟩

end FurtherTheorems

end
