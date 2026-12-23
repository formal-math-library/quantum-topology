import Canon.CobordismLurie.RecursiveAdjoints.Proofs.HomStep
import Canon.Lemmas.CategoryTheory.Bicategory.ConjugateLoop
import Canon.Lemmas.HigherCat.Proofs.AdjointClasses
import Canon.Lemmas.StatementNotions.HomotopyBicategory.Products

/-!
# Adjoint 2-morphisms of a homotopy 2-category

A 2-morphism of the homotopy 2-category of an n-fold Segal space with `n ≥ 3` is a component of
1-morphisms between two arrows, so it may have a right adjoint. In a complete space these right
adjoints are unique, compose and commute with whiskering. It follows that an adjunction whose unit
and counit have right adjoints can be reversed.

## Main definitions

* `HigherCat.AreAdjointComponents`: components of arrows whose classes are adjoint.
* `HigherCat.cellAdjoints`: adjoint 2-morphisms.

## Main results

* `CobordismGeneral.Values.AdjointRelation.exists_reversed`: the reversed adjunction.
-/

universe w v u

open CategoryTheory HigherCat HigherCat.NUpleSimplicialSpace CobordismLurie StatementNotions
open CobordismLurie.LabelledSimplex CobordismLurie.IsSegalDiagram FieldTheoryResults
open StatementNotions.HomotopyOneCategory (AreAdjoint)
open scoped CategoryTheory.Prod CategoryTheory.Bicategory

namespace CobordismGeneral.Values.AdjointRelation

variable {B : Type u} [Bicategory.{w, v} B] {a b : B} {f : a ⟶ b} {g g' : b ⟶ a}

/-- Two right adjoints are isomorphic compatibly with the units and the counits. -/
theorem exists_iso_adjoints (adj : f ⊣ g) (adj' : f ⊣ g') : ∃ θ : g ≅ g',
    adj.unit ≫ f ◁ θ.hom = adj'.unit ∧ θ.inv ▷ f ≫ adj.counit = adj'.counit := by
  let θ : g ≅ g' := Bicategory.conjugateIsoEquiv adj adj' (Iso.refl f)
  have h := Bicategory.Adjunction.conjugateEquiv_counit adj adj' (𝟙 f)
  rw [Bicategory.whiskerLeft_id, Category.id_comp] at h
  refine ⟨θ, (Bicategory.Adjunction.unit_conjugateEquiv adj adj' (𝟙 f)).trans (by simp), ?_⟩
  rw [← h]
  exact Bicategory.inv_hom_whiskerRight_assoc θ f adj'.counit

/-- An invariant of 2-morphisms that does not change under isomorphisms before and after them
takes one value at the units, and one at the counits, of all adjunctions of a 1-morphism. -/
theorem invariant_unit_eq {T : Sort*} (cl : ∀ ⦃a b : B⦄ ⦃f g : a ⟶ b⦄, (f ⟶ g) → T)
    (hl : ∀ ⦃a b : B⦄ ⦃f f' g : a ⟶ b⦄ (i : f ≅ f') (τ : f' ⟶ g), cl (i.hom ≫ τ) = cl τ)
    (hr : ∀ ⦃a b : B⦄ ⦃f g g' : a ⟶ b⦄ (τ : f ⟶ g) (i : g ≅ g'), cl (τ ≫ i.hom) = cl τ)
    (adj : f ⊣ g) (adj' : f ⊣ g') :
    cl adj.unit = cl adj'.unit ∧ cl adj.counit = cl adj'.counit := by
  obtain ⟨θ, e, e'⟩ := exists_iso_adjoints adj adj'
  rw [← e, ← e']
  exact ⟨(hr _ (Bicategory.whiskerLeftIso f θ)).symm,
    (hl (Bicategory.whiskerRightIso θ.symm f) _).symm⟩

/-- **Reversed adjunctions.** If the unit and the counit of one adjunction of `f` have right
adjoints, then so do those of any other, and they are the counit and the unit of an adjunction. -/
theorem exists_reversed (R : AdjointRelation B) (adj : f ⊣ g) (hη : ∃ η, R.rel adj.unit η)
    (hε : ∃ ε, R.rel adj.counit ε) (adj' : f ⊣ g') :
    ∃ k : g' ⊣ f, R.rel adj'.unit k.counit ∧ R.rel adj'.counit k.unit := by
  obtain ⟨η, hη⟩ := hη
  obtain ⟨ε, hε⟩ := hε
  obtain ⟨θ, e, e'⟩ := exists_iso_adjoints adj adj'
  have k₁ := R.comp hη (R.whiskerLeft f (R.iso θ))
  have k₂ := R.comp (R.whiskerRight f (R.iso θ.symm)) hε
  rw [e] at k₁
  rw [Iso.symm_hom, e'] at k₂
  obtain ⟨k, hu, hc⟩ := R.exists_adjunction adj' k₁ k₂
  exact ⟨k, hc ▸ k₁, hu ▸ k₂⟩

end CobordismGeneral.Values.AdjointRelation

noncomputable section

namespace HigherCat

section Components

variable {n : ℕ} {W W' : NUpleSimplicialSpace.{u} (n + 2)} (hW : IsNFoldSegal W)
  (hW' : IsNFoldSegal W') {h : IsSegalSpace W.zeroSlice} {h' : IsSegalSpace W'.zeroSlice}

/-- Two components of arrows are adjoint when their classes in the homotopy 2-category are. -/
def AreAdjointComponents {a b : FirstHoCat W h} (α : a ⟶ b) (β : b ⟶ a) : Prop :=
  AreAdjoint (B := HomotopyBicategory W hW) ((componentFunctor hW h).map α)
    ((componentFunctor hW h).map β)

variable {hW}

/-- This means that arrows in the components are adjoint. -/
theorem areAdjointComponents_iff {a b : FirstHoCat W h}
    {f : (⟨a.obj⟩ : HomotopyBicategory W hW) ⟶ ⟨b.obj⟩}
    {g : (⟨b.obj⟩ : HomotopyBicategory W hW) ⟶ ⟨a.obj⟩} {α : a ⟶ b} {β : b ⟶ a}
    (hf : component (h := h) (HomotopyBicategory.Hom.arrow f) = α)
    (hg : component (h := h) (HomotopyBicategory.Hom.arrow g) = β) :
    AreAdjointComponents hW α β ↔ Nonempty (f ⊣ g) := by
  subst hf hg
  exact HomotopyOneCategory.areAdjoint_homMk_iff (f := f) (g := g)

/-- The component of the image of a 1-morphism. -/
theorem component_map (φ : W ⟶ W') {a b : HomotopyBicategory W hW} (f : a ⟶ b) :
    component (h := h') (HomotopyBicategory.Hom.arrow
      ((homotopyBicategoryMap (hX := hW) (hY := hW') φ).map f)) =
      (FirstHoCat.map (h := h) (h' := h') φ).map (component (HomotopyBicategory.Hom.arrow f)) :=
  (SSet.mapπ₀_mk _ _).symm

namespace AreAdjointComponents

variable {a b c a' b' : FirstHoCat W h}

theorem congr {α α' : a ⟶ b} {β β' : b ⟶ a} (k : AreAdjointComponents hW α β) (e : α' = α)
    (e' : β' = β) : AreAdjointComponents hW α' β' :=
  e ▸ e' ▸ k

/-- An isomorphism and its inverse are adjoint. -/
theorem of_iso (i : a ≅ b) : AreAdjointComponents hW i.hom i.inv :=
  HomotopyOneCategory.areAdjoint_iso ((componentFunctor hW h).mapIso i)

/-- Adjoint components compose. -/
theorem comp {α : a ⟶ b} {β : b ⟶ a} {α' : b ⟶ c} {β' : c ⟶ b}
    (k : AreAdjointComponents hW α β) (k' : AreAdjointComponents hW α' β') :
    AreAdjointComponents hW (α ≫ α') (β' ≫ β) :=
  AreAdjoint.congr (AreAdjoint.comp k k') ((componentFunctor hW h).map_comp α α')
    ((componentFunctor hW h).map_comp β' β)

/-- Adjoint components may be moved along isomorphisms of their ends. -/
theorem conj {α : a ⟶ b} {β : b ⟶ a} (k : AreAdjointComponents hW α β) (i : a' ≅ a)
    (j : b' ≅ b) : AreAdjointComponents hW (i.hom ≫ α ≫ j.inv) (j.hom ≫ β ≫ i.inv) := by
  rw [← Category.assoc j.hom]
  exact (of_iso i).comp (k.comp (of_iso j.symm))

/-- In a complete space a component has at most one right adjoint. -/
theorem unique (hc : IsCompleteNFoldSegal W) {α : a ⟶ b} {β β' : b ⟶ a}
    (k : AreAdjointComponents hW α β) (k' : AreAdjointComponents hW α β') : β = β' :=
  have := isEquivalence_componentFunctor (hW := hW) (h := h) hc
  (componentFunctor hW h).map_injective (AreAdjoint.unique k k')

/-- Maps preserve adjoint components. -/
theorem map (φ : W ⟶ W') {α : a ⟶ b} {β : b ⟶ a} (k : AreAdjointComponents hW α β) :
    AreAdjointComponents hW' ((FirstHoCat.map (h := h) (h' := h') φ).map α)
      ((FirstHoCat.map (h := h) (h' := h') φ).map β) := by
  obtain ⟨f, rfl⟩ := exists_component_arrow_eq (hW := hW) α
  obtain ⟨g, rfl⟩ := exists_component_arrow_eq (hW := hW) β
  obtain ⟨adj⟩ := (areAdjointComponents_iff rfl rfl).1 k
  exact (areAdjointComponents_iff (component_map hW' φ f) (component_map hW' φ g)).2
    ⟨(homotopyBicategoryMap (hX := hW) (hY := hW') φ).mapAdjunction adj⟩

/-- Components are adjoint when their images are, under two maps that are together a weak
equivalence to the product. -/
theorem of_pair {Y : Fin 2 → NUpleSimplicialSpace.{u} (n + 2)} {hY : ∀ i, IsNFoldSegal (Y i)}
    {hY' : ∀ i, IsSegalSpace (Y i).zeroSlice} (φ : ∀ i, W ⟶ Y i)
    (hφ : ∀ K, IsWeakEquivalence (Limits.Pi.lift fun i => (φ i).app K)) {α : a ⟶ b} {β : b ⟶ a}
    (k : ∀ i, AreAdjointComponents (hY i) ((FirstHoCat.map (h := h) (h' := hY' i) (φ i)).map α)
      ((FirstHoCat.map (h := h) (h' := hY' i) (φ i)).map β)) : AreAdjointComponents hW α β := by
  obtain ⟨f, rfl⟩ := exists_component_arrow_eq (hW := hW) α
  obtain ⟨g, rfl⟩ := exists_component_arrow_eq (hW := hW) β
  refine (areAdjointComponents_iff rfl rfl).2 ?_
  have k' (i : Fin 2) : Nonempty ((homotopyBicategoryMap (hX := hW) (hY := hY i) (φ i)).map f ⊣
      (homotopyBicategoryMap (hX := hW) (hY := hY i) (φ i)).map g) :=
    (areAdjointComponents_iff (component_map (hY i) (φ i) f) (component_map (hY i) (φ i) g)).1 (k i)
  let F := homotopyBicategoryMap (hX := hW) (hY := hY 0) (φ 0)
  let G := homotopyBicategoryMap (hX := hW) (hY := hY 1) (φ 1)
  have hE (x y : HomotopyBicategory W hW) : ((F.pairing G).mapFunctor x y).IsEquivalence :=
    Published2.GammaTensor.isEquivalence_prod' _ (isEquivalence_pi'_mapFunctor φ hφ x y)
  have := fun x y => (hE x y).full
  have := fun x y => (hE x y).faithful
  obtain ⟨a₀⟩ := k' 0
  obtain ⟨a₁⟩ := k' 1
  exact HomotopyBicategory.nonempty_adjunction_of_map (F.pairing G) ⟨a₀.prod a₁⟩

end AreAdjointComponents

end Components

section Relation

variable {n : ℕ} {X : NUpleSimplicialSpace.{u} (n + 1 + 2)} (hX : IsNFoldSegal X)

/-- 2-morphisms over three objects are adjoint when their short edges are. -/
theorem areAdjointComponents_of_edges {a b c : X.Obj}
    {p q : level (simplexDiagram hX).toFunctor (triple a b c)} {α : p ⟶ q} {β : q ⟶ p}
    (k : AreAdjointComponents (n := n) (isNFoldSegal_simplexSpace hX (pair a b).vert)
      ((pr (simplexDiagram hX).toFunctor (edge₀₁ a b c)).map α)
      ((pr (simplexDiagram hX).toFunctor (edge₀₁ a b c)).map β))
    (k' : AreAdjointComponents (n := n) (isNFoldSegal_simplexSpace hX (pair b c).vert)
      ((pr (simplexDiagram hX).toFunctor (edge₁₂ a b c)).map α)
      ((pr (simplexDiagram hX).toFunctor (edge₁₂ a b c)).map β)) :
    AreAdjointComponents (n := n) (isNFoldSegal_simplexSpace hX (triple a b c).vert) α β :=
  have h (i : Fin 2) : AreAdjointComponents (n := n) (isNFoldSegal_simplexSpace hX
      (pair ((triple a b c).vert i.castSucc) ((triple a b c).vert i.succ)).vert)
      ((pr (simplexDiagram hX).toFunctor ((triple a b c).spineEdge i)).map α)
      ((pr (simplexDiagram hX).toFunctor ((triple a b c).spineEdge i)).map β) :=
    i.cases k fun j => j.cases k' finZeroElim
  AreAdjointComponents.of_pair (fun i : Fin 2 => simplexMap X ((triple a b c).spineEdge i))
    (isWeakEquivalence_spine hX 2 (triple a b c).vert) h

/-- Horizontal composites of adjoint 2-morphisms are adjoint. -/
theorem areAdjointComponents_compFunctor_map {a b c : X.Obj}
    {p p' : level (simplexDiagram hX).toFunctor (pair a b)}
    {q q' : level (simplexDiagram hX).toFunctor (pair b c)}
    {α : p ⟶ p'} {β : p' ⟶ p} {α' : q ⟶ q'} {β' : q' ⟶ q}
    (k : AreAdjointComponents (n := n) (isNFoldSegal_simplexSpace hX (pair a b).vert) α β)
    (k' : AreAdjointComponents (n := n) (isNFoldSegal_simplexSpace hX (pair b c).vert) α' β') :
    AreAdjointComponents (n := n) (isNFoldSegal_simplexSpace hX (pair a c).vert)
      (((isSegalDiagram_simplexDiagram hX).compFunctor a b c).map (α ×ₘ α'))
      (((isSegalDiagram_simplexDiagram hX).compFunctor a b c).map (β ×ₘ β')) := by
  let P := (simplexDiagram hX).toFunctor
  have := (isSegalDiagram_simplexDiagram hX).isEquivalence_pairFunctor a b c
  let E := (pairFunctor P a b c).asEquivalence
  refine AreAdjointComponents.map (hW := isNFoldSegal_simplexSpace hX (triple a b c).vert)
    (isNFoldSegal_simplexSpace hX (pair a c).vert) (simplexMap X (edge₀₂ a b c))
    (α := E.inverse.map (α ×ₘ α')) (β := E.inverse.map (β ×ₘ β')) ?_
  have e := E.fun_inv_map _ _ (α ×ₘ α')
  have e' := E.fun_inv_map _ _ (β ×ₘ β')
  let i := E.counitIso.app (p, q)
  let j := E.counitIso.app (p', q')
  exact areAdjointComponents_of_edges hX
    ((k.conj ((CategoryTheory.Prod.fst _ _).mapIso i)
      ((CategoryTheory.Prod.fst _ _).mapIso j)).congr
        (α' := (pr P (edge₀₁ a b c)).map (E.inverse.map (α ×ₘ α')))
        (β' := (pr P (edge₀₁ a b c)).map (E.inverse.map (β ×ₘ β')))
        (congrArg Prod.fst e) (congrArg Prod.fst e'))
    ((k'.conj ((CategoryTheory.Prod.snd _ _).mapIso i)
      ((CategoryTheory.Prod.snd _ _).mapIso j)).congr
        (α' := (pr P (edge₁₂ a b c)).map (E.inverse.map (α ×ₘ α')))
        (β' := (pr P (edge₁₂ a b c)).map (E.inverse.map (β ×ₘ β')))
        (congrArg Prod.snd e) (congrArg Prod.snd e'))

variable {hX}

/-- **Adjoint 2-morphisms** of the homotopy 2-category of a complete n-fold Segal space, `n ≥ 3`:
components of 1-morphisms between arrows whose classes are adjoint. -/
def cellAdjoints (hc : IsCompleteNFoldSegal X) :
    CobordismGeneral.Values.AdjointRelation (HomotopyBicategory (n := n + 1) X hX) where
  rel {a b} _ _ α β :=
    AreAdjointComponents (n := n) (isNFoldSegal_simplexSpace hX (pair a.obj b.obj).vert) α β
  unique {a b} _ _ _ _ _ k k' := AreAdjointComponents.unique
    (RecursiveAdjoints.isCompleteNFoldSegal_homSpace (N := n + 2) hc a.obj b.obj) k k'
  iso e := AreAdjointComponents.of_iso e
  comp k k' := k.comp k'
  whiskerLeft f _ _ _ _ k :=
    areAdjointComponents_compFunctor_map hX (AreAdjointComponents.of_iso (Iso.refl f)) k
  whiskerRight h _ _ k :=
    areAdjointComponents_compFunctor_map hX k (AreAdjointComponents.of_iso (Iso.refl h))

end Relation

section Arrows

variable {n : ℕ} {X : NUpleSimplicialSpace.{u} (n + 1 + 2)} {hX : IsNFoldSegal X}
  {a b : HomotopyBicategory (n := n + 1) X hX} {f g : a ⟶ b}

/-- A 1-morphism from `a` to `b` as an object of the homotopy 2-category of arrows. -/
def arrowPoint (f : a ⟶ b) : HomotopyBicategory (n := n) (simplexSpace X ![a.obj, b.obj])
    (isNFoldSegal_simplexSpace hX _) :=
  ⟨FirstHoCat.obj f⟩

/-- The 2-morphism given by a 1-morphism between arrows. -/
def arrowCell (w : arrowPoint f ⟶ arrowPoint g) : f ⟶ g :=
  (component (h := isSegalSpace_simplexSpace hX _) (HomotopyBicategory.Hom.arrow w) :)

/-- Every 2-morphism is of this form. -/
theorem exists_arrowCell_eq (α : f ⟶ g) : ∃ w : arrowPoint f ⟶ arrowPoint g, arrowCell w = α :=
  (exists_component_arrow_eq (n := n) (W := simplexSpace X ![a.obj, b.obj])
    (hW := isNFoldSegal_simplexSpace hX _) (h := isSegalSpace_simplexSpace hX _) α :)

/-- The 2-morphisms of two 1-morphisms between arrows are adjoint when these are. -/
theorem cellAdjoints_rel_iff (hc : IsCompleteNFoldSegal X) {w : arrowPoint f ⟶ arrowPoint g}
    {v : arrowPoint g ⟶ arrowPoint f} :
    (cellAdjoints (hX := hX) hc).rel (arrowCell w) (arrowCell v) ↔ Nonempty (w ⊣ v) :=
  areAdjointComponents_iff (n := n) (W := simplexSpace X ![a.obj, b.obj])
    (h := isSegalSpace_simplexSpace hX _) (hW := isNFoldSegal_simplexSpace hX _) (a := f) (b := g)
    (f := w) (g := v) (α := arrowCell w) (β := arrowCell v) rfl rfl

end Arrows

end HigherCat
