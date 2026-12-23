import Canon.HigherCat.SegalSpace
import Canon.Lemmas.HigherCat.DiscreteMapSpace

/-!
# Composites and degenerate arrows in a simplicial space with discrete levels

For a simplicial set `Y`, the homotopy classes of arrows from `x` to `y` of the simplicial space
with discrete levels `Y ⋙ discrete` are the edges of `Y` from `x` to `y`. In these terms, one
class is a composite of two others exactly when the three edges bound a `2`-simplex, and the
arrows of a class lie in the path component of a degenerate arrow exactly when its edge is
degenerate. For the nerve of a category: the edge of an endomorphism is degenerate exactly when
the endomorphism is an identity.

## Main results

* `HigherCat.isComposite_mk_edgePoint_iff`: composites of classes and `2`-simplices.
* `HigherCat.mapπ₀_fst_mk_edgePoint_mem_range_iff`: classes of degenerate arrows.
* `HigherCat.exists_edge_compStruct_edgeMk_iff`: in a nerve, two arrows have a composite with a
  degenerate edge exactly when they compose to an identity.
-/

universe v u

open CategoryTheory Simplicial Opposite

namespace HigherCat

section arrows

variable (Y : SSet.{u}) {x y z : Y _⦋0⦌}

/-- In the simplicial space with discrete levels of `Y`, the class of the edge `e₀₂` is a
composite of the classes of the edges `e₀₁` and `e₁₂` exactly when the three edges bound a
`2`-simplex of `Y`. -/
theorem isComposite_mk_edgePoint_iff (e₀₁ : Y.Edge x y) (e₁₂ : Y.Edge y z) (e₀₂ : Y.Edge x z) :
    IsComposite (Y ⋙ discrete) (SSet.π₀.mk (edgePoint e₀₁)) (SSet.π₀.mk (edgePoint e₁₂))
        (SSet.π₀.mk (edgePoint e₀₂)) ↔
      Nonempty (SSet.Edge.CompStruct e₀₁ e₁₂ e₀₂) :=
  exists_π₀_mk_app_hoPullback_map_eq_iff e₀₁ e₁₂ e₀₂ _ _ _ _ _ _ _ _ _

/-- In the simplicial space with discrete levels of `Y`, the arrows in the class of an edge `w`
lie in the path component of a degenerate arrow exactly when `w` is a degenerate edge. -/
theorem mapπ₀_fst_mk_edgePoint_mem_range_iff (w : Y.Edge x y) :
    SSet.mapπ₀ (hoPullback.fst (arrowEnds Y) (pairPoint x y)) (SSet.π₀.mk (edgePoint w)) ∈
        Set.range (SSet.mapπ₀ (SimplicialObject.σ (Y ⋙ discrete) (0 : Fin 1))) ↔
      w.edge ∈ Set.range (Y.σ (0 : Fin 1)) := by
  rw [SSet.mapπ₀_mk, fst_edgePoint]
  constructor
  · rintro ⟨c, hc⟩
    induction c with | _ v
    rw [SSet.mapπ₀_mk] at hc
    exact ⟨v, congrArg (π₀DiscreteEquiv _) hc⟩
  · rintro ⟨v, hv⟩
    exact ⟨SSet.π₀.mk v, (SSet.mapπ₀_mk _ _).trans (congrArg SSet.π₀.mk hv)⟩

/-- A property of classes of arrows from `x` to `y` holds for the class of some point of the
space of arrows exactly when it holds for the class of some edge of `Y` from `x` to `y`. -/
theorem exists_vertex_hoPullback_arrowEnds_iff
    (P : SSet.π₀ (hoPullback (arrowEnds Y) (pairPoint x y)) → Prop) :
    (∃ β : (hoPullback (arrowEnds Y) (pairPoint x y)) _⦋0⦌, P (SSet.π₀.mk β)) ↔
      ∃ g : Y.Edge x y, P (SSet.π₀.mk (edgePoint g)) :=
  (SSet.π₀.mk_surjective.exists (p := P)).symm.trans
    (bijective_π₀_mk_edgePoint x y).surjective.exists

/-- A property of classes of arrows from `x` to `y` holds for some class exactly when it holds
for the class of some edge of `Y` from `x` to `y`. -/
theorem exists_π₀_hoPullback_arrowEnds_iff
    (P : SSet.π₀ (hoPullback (arrowEnds Y) (pairPoint x y)) → Prop) :
    (∃ w, P w) ↔ ∃ g : Y.Edge x y, P (SSet.π₀.mk (edgePoint g)) :=
  (bijective_π₀_mk_edgePoint x y).surjective.exists

end arrows

section nerve

variable {C : Type u} [Category.{v} C]

/-- In the nerve of a category, the edge of an endomorphism is degenerate exactly when the
endomorphism is an identity arrow. -/
theorem edgeMk_edge_mem_range_σ_iff {a : C} (h : a ⟶ a) :
    (nerve.edgeMk h).edge ∈ Set.range ((nerve C).σ (0 : Fin 1)) ↔ h = 𝟙 a := by
  constructor
  · rintro ⟨v, hv⟩
    obtain ⟨c, rfl⟩ := nerveEquiv.symm.surjective v
    rw [nerve.σ_zero_nerveEquiv_symm, nerve.edgeMk_edge] at hv
    obtain ⟨e, he⟩ := exists_eq_eqToHom_of_mk₁_id_eq h hv
    simpa using he
  · rintro rfl
    exact ⟨nerveEquiv.symm a, nerve.σ_zero_nerveEquiv_symm a⟩

/-- In the nerve of a category, the edges of `f : a ⟶ b` and `g : b ⟶ a` have a composite edge
that is degenerate exactly when `f ≫ g` is the identity of `a`. -/
theorem exists_edge_compStruct_edgeMk_iff {a b : C} (f : a ⟶ b) (g : b ⟶ a) :
    (∃ w : (nerve C).Edge (nerveEquiv.symm a) (nerveEquiv.symm a),
        Nonempty (SSet.Edge.CompStruct (nerve.edgeMk f) (nerve.edgeMk g) w) ∧
          w.edge ∈ Set.range ((nerve C).σ (0 : Fin 1))) ↔
      f ≫ g = 𝟙 a := by
  refine nerve.edgeMk_surjective.exists.trans ⟨?_, fun h => ⟨𝟙 a, ?_, ?_⟩⟩
  · rintro ⟨h, hc, hd⟩
    exact ((nerve.nonempty_compStruct_iff f g h).1 hc).trans
      ((edgeMk_edge_mem_range_σ_iff h).1 hd)
  · exact (nerve.nonempty_compStruct_iff f g (𝟙 a)).2 h
  · exact (edgeMk_edge_mem_range_σ_iff (𝟙 a)).2 rfl

end nerve

end HigherCat
