import Canon.Lemmas.IntegralTransform.BaseChange.Colimits

/-!
# Retracts of colimit cocones

In a quasicategory, a cocone on a diagram that has a colimit is a colimit cocone as soon as it is,
in the homotopy category, a retract of a colimit cocone on another diagram of the same shape.

## Main results

* `InfinityCat.IsColimitCocone.of_retract`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory

noncomputable section

namespace InfinityCat

open MapEdge (cls mapVertex)

variable {K C : SSet.{u}} [Quasicategory C] {p p' : K ⟶ C}

/-- **A retract of a colimit cocone is a colimit cocone**, when its diagram has a colimit. -/
theorem IsColimitCocone.of_retract {h c c' : K ⊗ Δ[1] ⟶ C} {z a a' : C _⦋0⦌}
    (hh : IsColimitCocone h z) (h₀ : ι₀ ≫ h = p) (h₁ : ι₁ ≫ h = SSet.const z)
    (hc' : IsColimitCocone c' a') (c'₀ : ι₀ ≫ c' = p') (c'₁ : ι₁ ≫ c' = SSet.const a')
    (c₀ : ι₀ ≫ c = p) (c₁ : ι₁ ≫ c = SSet.const a)
    (i : Truncated.HomotopyCategory.mk
        (V := (truncation 2).obj (SimplicialCategory.sHom K C)) (mapVertex p) ⟶
      Truncated.HomotopyCategory.mk (mapVertex p'))
    (r : Truncated.HomotopyCategory.mk
        (V := (truncation 2).obj (SimplicialCategory.sHom K C)) (mapVertex p') ⟶
      Truncated.HomotopyCategory.mk (mapVertex p))
    (hir : i ≫ r = 𝟙 _) (s : Edge a a') (π : Edge a' a)
    (hi : i ≫ cls c' c'₀ c'₁ = cls c c₀ c₁ ≫ constCls K s)
    (hr : r ≫ cls c c₀ c₁ = cls c' c'₀ c'₁ ≫ constCls K π)
    (hsπ : Truncated.HomotopyCategory.homMk s.toTruncated ≫
      Truncated.HomotopyCategory.homMk π.toTruncated = 𝟙 _) :
    IsColimitCocone c a := by
  obtain ⟨u, hu⟩ := hh.exists_cls_comp_constCls_eq h₀ h₁ (cls c c₀ c₁)
  obtain ⟨t, ht⟩ := hc'.exists_cls_comp_constCls_eq c'₀ c'₁ (r ≫ cls h h₀ h₁)
  obtain ⟨v, hv, hv'⟩ := exists_constCls_comp_eq K s t
  obtain ⟨w, hw, hw'⟩ := exists_constCls_comp_eq K u v
  obtain ⟨n, hn, hn'⟩ := exists_constCls_comp_eq K t u
  have ew : Truncated.HomotopyCategory.homMk w.toTruncated =
      Truncated.HomotopyCategory.homMk (Edge.id z).toTruncated := by
    refine hh.homMk_eq_of_cls_comp_eq h₀ h₁ w (Edge.id z) ?_
    rw [constCls_id, Category.comp_id, ← hw', ← Category.assoc, hu, ← hv', ← Category.assoc, ← hi,
      Category.assoc, ht, ← Category.assoc, hir, Category.id_comp]
  have en : Truncated.HomotopyCategory.homMk n.toTruncated =
      Truncated.HomotopyCategory.homMk π.toTruncated := by
    refine hc'.homMk_eq_of_cls_comp_eq c'₀ c'₁ n π ?_
    rw [← hn', ← Category.assoc, ht, Category.assoc, hu, hr]
  have hu₁ : IsIso (Truncated.HomotopyCategory.homMk u.toTruncated) := by
    refine ⟨Truncated.HomotopyCategory.homMk v.toTruncated,
      hw.trans (ew.trans (Truncated.HomotopyCategory.homMk_id _)), ?_⟩
    rw [← hv, Category.assoc, hn, en, hsπ]
  obtain ⟨I⟩ := SSet.nonempty_invStruct_of_isIso_homMk _ hu₁
  exact hh.of_cls_comp_constCls_eq h₀ h₁ c₀ c₁ u
    ⟨I.inv, I.inv, ⟨I.homInvId⟩, ⟨I.invHomId⟩⟩ hu

end InfinityCat
