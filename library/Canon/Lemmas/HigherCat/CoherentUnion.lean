import Canon.Lemmas.HigherCat.CoherentExhaust
import Canon.Lemmas.HigherCat.HomotopyPullbackComparison
import Canon.Lemmas.HigherCat.HomotopyPullbackPasting

/-!
# Subdiagrams that determine coherent transformations

A subdiagram `U` of a diagram of sets `V` generates it for a diagram of spaces `G` when homotopy
coherent transformations from `V` to `G` are determined, up to homotopy, by their restrictions to
`U`.  For a diagram of Kan complexes this passes to unions.

## Main definitions and results

* `HigherCat.coherentNat.Generates G U V`
* `HigherCat.coherentNat.Generates.sup`: unions.
-/

open CategoryTheory Simplicial HomotopicalAlgebra SSet.modelCategoryQuillen

universe u

namespace HigherCat.coherentNat

variable {D : Type} [SmallCategory D] {G : D ⥤ SSet.{u}} {P : D ⥤ Type u}

/-- Restriction along an isomorphism of diagrams of sets is an isomorphism. -/
theorem isIso_res {S T : D ⥤ Type u} (α : S ⟶ T) [IsIso α] : IsIso (res α G) :=
  ⟨res (inv α) G, by
    rw [← precomp_comp, ← Functor.whiskerRight_comp, IsIso.inv_hom_id, Functor.whiskerRight_id']
    exact precomp_id _ G, by
    rw [← precomp_comp, ← Functor.whiskerRight_comp, IsIso.hom_inv_id, Functor.whiskerRight_id']
    exact precomp_id _ G⟩

/-- The square of restrictions of a union is a homotopy pullback square. -/
theorem isHomotopyPullback_res_sup (hG : ∀ d, SSet.KanComplex (G.obj d)) (U V : Subfunctor P) :
    IsHomotopyPullback (res (Subfunctor.homOfLe (le_sup_left : U ≤ U ⊔ V)) G)
      (res (Subfunctor.homOfLe (le_sup_right : V ≤ U ⊔ V)) G)
      (res (Subfunctor.homOfLe (inf_le_left : U ⊓ V ≤ U)) G)
      (res (Subfunctor.homOfLe (inf_le_right : U ⊓ V ≤ V)) G) := by
  have hK : ∀ F : D ⥤ SSet.{u}, SSet.KanComplex (coherentNat F G) := fun F =>
    coherentNat.kanComplex_of_kanComplex hG
  have := hK (U.toFunctor ⋙ discrete)
  have := hK (V.toFunctor ⋙ discrete)
  have := hK ((U ⊓ V).toFunctor ⋙ discrete)
  have := mono_whiskerRight_discrete (Subfunctor.homOfLe (inf_le_left : U ⊓ V ≤ U))
    fun d x y h => Subtype.ext (congrArg Subtype.val h :)
  have := fibration_precomp_of_mono
    (Functor.whiskerRight (Subfunctor.homOfLe (inf_le_left : U ⊓ V ≤ U)) discrete) hG
  exact CobordismSingularities.Pullback.isHomotopyPullback_of_isPullback_of_fibration_left
    (isPullback_res_sup U V)

/-- The subdiagram `U` **generates** the larger subdiagram `V` for `G`: restriction of homotopy
coherent transformations into `G` from `V` to `U` is a weak equivalence. -/
def Generates (G : D ⥤ SSet.{u}) (U V : Subfunctor P) : Prop :=
  ∃ h : U ≤ V, IsWeakEquivalence (res (Subfunctor.homOfLe h) G)

namespace Generates

variable {U V W A A' B B' : Subfunctor P}

theorem of_eq (h : U = V) : Generates G U V :=
  h ▸ ⟨le_rfl, isWeakEquivalence_id _⟩

theorem trans (h : Generates G U V) (h' : Generates G V W) : Generates G U W :=
  ⟨h.1.trans h'.1, h'.2.comp h.2⟩

/-- If a part of `V` generates both `V` and `W`, then `V` generates `W`. -/
theorem of_trans (h : Generates G U V) (h' : Generates G U W) (hVW : V ≤ W) : Generates G V W :=
  ⟨hVW, IsWeakEquivalence.of_comp_right h.2 h'.2⟩

/-- A subdiagram generates everything when restriction to it is a weak equivalence. -/
theorem top_iff : Generates G U ⊤ ↔ IsWeakEquivalence (res U.ι G) := by
  have := isIso_res (G := G) (⊤ : Subfunctor P).ι
  have h := isWeakEquivalence_of_isIso (res (⊤ : Subfunctor P).ι G)
  exact ⟨fun hU => h.comp hU.2, fun hU => ⟨le_top, IsWeakEquivalence.of_comp_left h hU⟩⟩

/-- If `A` generates `A'`, `B` generates `B'` and their intersection generates that of `A'` and
`B'`, then their union generates that of `A'` and `B'`. -/
theorem sup (hG : ∀ d, SSet.KanComplex (G.obj d)) (hA : Generates G A A') (hB : Generates G B B')
    (hAB : Generates G (A ⊓ B) (A' ⊓ B')) : Generates G (A ⊔ B) (A' ⊔ B') :=
  ⟨sup_le_sup hA.1 hB.1, (isHomotopyPullback_res_sup hG A' B').isWeakEquivalence_of_map
    (isHomotopyPullback_res_sup hG A B) hA.2 hB.2 hAB.2 rfl rfl rfl rfl⟩

end Generates

end HigherCat.coherentNat
