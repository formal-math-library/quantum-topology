import Canon.Lemmas.InfinityCat.MarkedDescent.ContravariantNerveInitial

/-!
# Values of the contravariant relative nerve at vertices

The value of a vertex at its index follows maps of diagrams and cones, and an edge over an
identity is an edge between the values of its ends.

## Main results

* `InfinityCat.relativeContravariantNerve.app_firstValue_map`,
  `InfinityCat.relativeContravariantNerve.desc_firstValue`.
* `InfinityCat.relativeContravariantNerve.exists_edge_value`.
* `InfinityCat.relativeContravariantNerve.isStronglyInitial_firstValue_inclusion`.
-/

universe u

open CategoryTheory SSet Simplicial Opposite

noncomputable section

namespace InfinityCat.relativeContravariantNerve

variable {I : Type u} [SmallCategory I] {P Q : Iᵒᵖ ⥤ SSet.{u}} {K : SSet.{u}}

/-- The value at the index follows a map of diagrams. -/
theorem app_firstValue_map (α : P ⟶ Q) {k : SimplexCategory} (t : ContravariantNerveSimplex P k)
    {j : I} (h : t.chain.obj 0 = j) :
    (α.app (op j)).app (op k) (firstValue t h) =
      firstValue (show ContravariantNerveSimplex Q k from (map (𝟭 I) α).app (op k) t) (j := j) h :=
  ConcreteCategory.congr_hom (NatTrans.congr_app (α.naturality (eqToHom h.symm).op) (op k))
    (t.family k (𝟙 k))

/-- The image of the value at the index is the image of the vertex. -/
theorem desc_firstValue (ε : P ⟶ (Functor.const Iᵒᵖ).obj K) {k : SimplexCategory}
    (t : ContravariantNerveSimplex P k) {j : I} (h : t.chain.obj 0 = j) :
    (ε.app (op j)).app (op k) (firstValue t h) =
      (desc ε).app (op k) (show (relativeContravariantNerve P).obj (op k) from t) :=
  ConcreteCategory.congr_hom (NatTrans.congr_app (ε.naturality (eqToHom h.symm).op) (op k))
    (t.family k (𝟙 k))

/-- The value of an included strongly initial vertex is strongly initial. -/
theorem isStronglyInitial_firstValue_inclusion (i : I) {z : (P.obj (op i)) _⦋0⦌}
    (hz : IsStronglyInitial z) {j : I} (t : ContravariantNerveSimplex P ⦋0⦌)
    (ht : t = (inclusion P i).app _ z) (h : t.chain.obj 0 = j) :
    IsStronglyInitial (firstValue t h) := by
  subst ht
  obtain rfl : i = j := h
  rw [firstValue_inclusion _ _ rfl, eqToHom_refl, op_id, P.map_id]
  exact hz

/-- An edge over the identity of an index is an edge between the values of its ends. -/
theorem exists_edge_value (ε : P ⟶ (Functor.const Iᵒᵖ).obj K)
    (σ : ContravariantNerveSimplex P ⦋1⦌) {j : I} (hσ : σ.chain = (Functor.const _).obj j)
    (t₀ t₁ : ContravariantNerveSimplex P ⦋0⦌)
    (ht₀ : t₀ = (relativeContravariantNerve P).map (SimplexCategory.δ 1).op σ)
    (ht₁ : t₁ = (relativeContravariantNerve P).map (SimplexCategory.δ 0).op σ)
    (h₀ : t₀.chain.obj 0 = j) (h₁ : t₁.chain.obj 0 = j) :
    ∃ E : Edge (firstValue t₀ h₀) (firstValue t₁ h₁), (ε.app (op j)).app _ E.edge =
      (desc ε).app _ (show (relativeContravariantNerve P) _⦋1⦌ from σ) := by
  obtain ⟨c, fam, hfam⟩ := σ
  dsimp only at hσ
  subst hσ
  subst ht₀ ht₁
  have key : ∀ (a : Fin 2) (t : ContravariantNerveSimplex P ⦋0⦌)
      (_ : t = (relativeContravariantNerve P).map (SimplexCategory.δ a).op
        ({ chain := _, family := fam, compat := hfam } : ContravariantNerveSimplex P ⦋1⦌))
      (h : t.chain.obj 0 = j), firstValue t h = (P.obj (op j)).δ a (fam ⦋1⦌ (𝟙 _)) := by
    intro a t ht h
    subst ht
    refine Eq.trans ?_ (hfam ⦋1⦌ ⦋0⦌ (SimplexCategory.δ a) (𝟙 _))
    refine eq_of_heq ((firstValue_heq _ _).trans ?_)
    refine HEq.trans (b := fam ⦋0⦌ (SimplexCategory.δ a ≫ 𝟙 _)) ?_ (heq_of_eq ?_)
    · exact congr_arg_heq (fam ⦋0⦌)
        ((Category.id_comp _).trans (Category.comp_id (SimplexCategory.δ a)).symm)
    · exact (congrArg (fun φ => φ.app (op ⦋0⦌) (fam ⦋0⦌ (SimplexCategory.δ a ≫ 𝟙 _)))
        (P.map_id (op j))).symm
  exact ⟨Edge.mk (fam ⦋1⦌ (𝟙 _)) (key 1 _ rfl _).symm (key 0 _ rfl _).symm, rfl⟩

end InfinityCat.relativeContravariantNerve

end
