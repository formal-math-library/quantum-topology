import Canon.Lemmas.InfinityCat.RelativeLocalization.Comparison
import Canon.Lemmas.InfinityCat.Straightening.Edges

/-!
# Preservation of coCartesian edges is tested on lifts at representatives

A map over the nerve of a category `D` from a coCartesian fibration to an inner fibration preserves
coCartesian edges as soon as, at a representative of every isomorphism class of objects of its source, every morphism
of `D` has a coCartesian lift with coCartesian image.  Two coCartesian edges over one morphism
with one source differ by an invertible edge, and coCartesian edges compose.

## Main results

* `InfinityCat.isCoCartesianEdge_app_of_same_source`.
* `InfinityCat.isCoCartesianEdge_app_of_representatives`.
-/

universe v u

open CategoryTheory Simplicial Opposite SSet

namespace InfinityCat

variable {D : Type (max v u)} [Category.{v} D] {X Y : SSet.{max v u}} {p : X ⟶ nerve D} {q : Y ⟶ nerve D}
  {T : X ⟶ Y}

/-- A map over the base sends an edge to a coCartesian edge if it does so for a coCartesian edge
with the same source and image. -/
theorem isCoCartesianEdge_app_of_same_source (hp : IsCoCartesianFibration p) (hq : InnerFibration q)
    {e w : X _⦋1⦌} (he : IsCoCartesianEdge p e) (hw : IsCoCartesianEdge p w)
    (hs : X.δ 1 e = X.δ 1 w) (hbase : p.app _ w = p.app _ e)
    (hTw : IsCoCartesianEdge q (T.app _ w)) : IsCoCartesianEdge q (T.app _ e) := by
  have := hp.1
  obtain ⟨σ, h₂, h₁, hσ⟩ := hw.exists_two_simplex e hs ((nerve D).σ 1 (p.app _ w))
    (δ_comp_σ_succ_apply 1 _) ((δ_comp_σ_self_apply 1 _).trans hbase)
  have hc : IsCoCartesianEdge p (X.δ 0 σ) :=
    Straightening.isCoCartesianEdge_second hp σ (h₂.symm ▸ hw) (h₁.symm ▸ he)
  have hdeg : p.app _ (X.δ 0 σ) = (nerve D).σ 0 ((nerve D).δ 0 (p.app _ w)) := by
    rw [δ_naturality_apply, hσ]
    exact δ_comp_σ_of_le_apply (n := 0) (i := 0) (j := 0) le_rfl _
  obtain ⟨I⟩ := hc.invStruct_of_degenerate hdeg
  have hT₀ : IsCoCartesianEdge q (T.app _ (X.δ 0 σ)) :=
    isCoCartesianEdge_of_isInvertibleEdge hq (Edge.mk' (T.app _ (X.δ 0 σ)))
      (LocalizationExistence.isInvertibleEdge_app T ⟨I⟩)
  have h := IsCoCartesianEdge.long_of_triangle hq (T.app _ σ)
    (by rwa [← δ_naturality_apply, h₂]) (by rwa [← δ_naturality_apply])
  rwa [← δ_naturality_apply, h₁] at h

/-- **Preservation of coCartesian edges is tested on lifts at representatives.** -/
theorem isCoCartesianEdge_app_of_representatives [Quasicategory X]
    (hp : IsCoCartesianFibration p)
    (hq : InnerFibration q) (P : X _⦋0⦌ → Prop)
    (hP : ∀ x, ∃ a, P a ∧ X.VertexIso x a)
    (hlift : ∀ a, P a → ∀ {j : D} (f : nerveEquiv (p.app _ a) ⟶ j), ∃ e₀ : X _⦋1⦌,
      X.δ 1 e₀ = a ∧ p.app _ e₀ = ComposableArrows.mk₁ f ∧ IsCoCartesianEdge p e₀ ∧
        IsCoCartesianEdge q (T.app _ e₀))
    {e : X _⦋1⦌} (he : IsCoCartesianEdge p e) : IsCoCartesianEdge q (T.app _ e) := by
  obtain ⟨a, ha, ⟨i⟩⟩ := hP (X.δ 1 e)
  obtain ⟨g, hg⟩ := exists_isInvertibleEdge_of_iso i
  let β : nerveEquiv (p.app _ (X.δ 1 e)) ⟶ nerveEquiv (p.app _ a) := nerve.homEquiv (g.map p)
  have : IsIso β := (isInvertibleEdge_iff_isIso_homEquiv _).1 (hg.map p)
  let f : nerveEquiv (p.app _ (X.δ 1 e)) ⟶ nerveEquiv (p.app _ (X.δ 0 e)) :=
    nerve.homEquiv ((Edge.mk' e).map p)
  obtain ⟨e₀, h₀s, h₀p, h₀c, h₀T⟩ := hlift a ha (inv β ≫ f)
  have hgi : X.IsInvertibleEdge g.edge := by
    obtain ⟨g', l', ⟨c⟩, ⟨c'⟩⟩ := hg
    exact isInvertibleEdge_of_left_right g c c'
  obtain ⟨t, h₂, h₀, ht⟩ := exists_two_simplex_of_innerFibration hp.1 g.edge e₀
    (g.tgt_eq.trans h₀s.symm) (ComposableArrows.mk₂ β (inv β ≫ f))
    ((nerve.δ₂_mk₂_eq β (inv β ≫ f)).trans (app_eq_mk₁_homEquiv p g).symm)
    ((nerve.δ₀_mk₂_eq β (inv β ≫ f)).trans h₀p.symm)
  have hwc : IsCoCartesianEdge p (X.δ 1 t) := IsCoCartesianEdge.long_of_triangle hp.1 t
    (h₂.symm ▸ isCoCartesianEdge_of_isInvertibleEdge hp.1 g hgi) (h₀.symm ▸ h₀c)
  have hwT : IsCoCartesianEdge q (T.app _ (X.δ 1 t)) := by
    rw [δ_naturality_apply]
    refine IsCoCartesianEdge.long_of_triangle hq (T.app _ t) ?_ ?_
    · rw [← δ_naturality_apply, h₂]
      exact isCoCartesianEdge_of_isInvertibleEdge hq (g.map T)
        (LocalizationExistence.isInvertibleEdge_app T hgi)
    · rwa [← δ_naturality_apply, h₀]
  refine isCoCartesianEdge_app_of_same_source hp hq he hwc ?_ ?_ hwT
  · exact ((SSet.δ_comp_δ_self_apply (S := X) (i := (1 : Fin 2)) t).trans
      ((congrArg (X.δ 1) h₂).trans g.src_eq)).symm
  · refine (δ_naturality_apply p 1 t).trans ?_
    rw [ht, nerve.δ₁_mk₂_eq, IsIso.hom_inv_id_assoc]
    exact (app_eq_mk₁_homEquiv p (Edge.mk' e)).symm

end InfinityCat
