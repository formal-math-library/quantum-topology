import Canon.Lemmas.InfinityCat.CoCartesianQuasicategoryBase
import Canon.Lemmas.InfinityCat.EdgeSubcomplexHomotopy

/-!
# Naturally equivalent maps and coCartesian edges

Naturally equivalent maps to the source of an inner fibration send the same edges to coCartesian
edges, even if the equivalence does not lie over the base.

## Main results

* `InfinityCat.AreNaturallyEquivalent.isCoCartesianEdge_app`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory

namespace InfinityCat

/-- Naturally equivalent maps send the same edges to coCartesian edges. -/
theorem AreNaturallyEquivalent.isCoCartesianEdge_app {K X S : SSet.{u}} [Quasicategory X]
    [Quasicategory S] {p : X ⟶ S} (hp : InnerFibration p) {f g : K ⟶ X}
    (h : AreNaturallyEquivalent f g) {e : K _⦋1⦌} (he : IsCoCartesianEdge p (f.app _ e)) :
    IsCoCartesianEdge p (g.app _ e) := by
  obtain ⟨H, H₀, H₁, hH⟩ := h
  have key := MapEdge.edgeClass_component_natural H H₀ H₁ (Edge.mk' e)
  have hc : ∀ k, X.IsInvertibleEdge (MapEdge.component H H₀ H₁ k).edge := fun k => by
    obtain ⟨I⟩ := (hH k).nonempty_invStruct
    exact ⟨I.ofEq rfl⟩
  have comp {x y z : X _⦋0⦌} {a : Edge x y} {b : Edge y z} {c : Edge x z}
      (w : edgeClass a ≫ edgeClass b = edgeClass c) (ha : IsCoCartesianEdge p a.edge)
      (hb : IsCoCartesianEdge p b.edge) : IsCoCartesianEdge p c.edge := by
    obtain ⟨t⟩ := (TwoCells.nonempty_compStruct_iff a b c).2 w
    have := IsCoCartesianEdge.long_of_triangle hp t.simplex (t.d₂.symm ▸ ha) (t.d₀.symm ▸ hb)
    rwa [t.d₁] at this
  have := (isInvertibleEdge_iff_isIso_homMk _).1 (hc (K.δ 1 e))
  obtain ⟨r, hr⟩ := TwoCells.exists_homMk_eq (inv (edgeClass (MapEdge.component H H₀ H₁ (K.δ 1 e))))
  obtain ⟨d, hd⟩ := TwoCells.exists_homMk_eq (edgeClass ((Edge.mk' e).map f) ≫
    edgeClass (MapEdge.component H H₀ H₁ (K.δ 0 e)))
  have h₂ : IsCoCartesianEdge p r.edge := isCoCartesianEdge_of_isInvertibleEdge hp _
    ((isInvertibleEdge_iff_isIso_homMk r).2 (by rw [hr]; infer_instance))
  refine comp (a := r) (b := d) (c := (Edge.mk' e).map g) ?_ h₂
    (comp hd.symm he (isCoCartesianEdge_of_isInvertibleEdge hp _ (hc _)))
  exact (congrArg₂ (· ≫ ·) hr (hd.trans key)).trans (IsIso.inv_hom_id_assoc _ _)

end InfinityCat
