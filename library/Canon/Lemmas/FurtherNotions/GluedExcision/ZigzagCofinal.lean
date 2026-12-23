import Canon.Lemmas.FurtherTheory.ProductTensor.InvertibleEnds
import Canon.Lemmas.FoundationalLemmas.Cofinal.OppositeCommas
import Canon.Lemmas.FoundationalLemmas.SiftedComplete.CofinalRestriction

/-!
# Colimits over ordered sets that are joined by zigzags

An ordered set whose identity is joined to a constant map by two comparisons of monotone maps has
a weakly contractible nerve.  So a monotone map `f` of ordered sets has a cofinal nerve as soon as
for each `b` the set of the `a` with `b ≤ f a` has such a contraction.

Colimit cocones restrict along cofinal maps, and along the two ends of a transformation that the
cocone inverts they are colimit cocones together.

## Main results

* `FurtherNotions.GluedExcision.isLeftCofinal_nerveMap_of_zigzag`
* `FurtherNotions.GluedExcision.isColimitCocone_ends_iff_of_inverts`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
  InfinityCat

namespace FurtherNotions.GluedExcision

/-- An ordered set whose identity is joined to a constant map by two comparisons of monotone maps
has a weakly contractible nerve. -/
theorem isWeakEquivalence_nerve_of_zigzag {K : Type u} [Preorder K] {c : K → K} (hc : Monotone c)
    {k : K} (h : (∀ a, a ≤ c a ∧ k ≤ c a) ∨ ∀ a, c a ≤ a ∧ c a ≤ k) :
    HigherCat.IsWeakEquivalence (stdSimplex.isTerminalObj₀.from (nerve K)) := by
  have key : ∀ {f g : K → K} (hf : Monotone f) (hg : Monotone g), (∀ a, f a ≤ g a) →
      HigherCat.HomotopyClass.mk (nerveMap hf.functor) =
        HigherCat.HomotopyClass.mk (nerveMap hg.functor) := fun hf hg hfg =>
    HigherCat.homotopyClass_nerveMap_eq
      { app := fun a => homOfLE (hfg a)
        naturality := fun _ _ _ => Subsingleton.elim _ _ }
  have e : HigherCat.HomotopyClass.mk (nerveMap (monotone_const (c := k) : Monotone _).functor) =
      HigherCat.HomotopyClass.mk (nerveMap (monotone_id (α := K)).functor) := by
    obtain h | h := h
    · exact (key monotone_const hc fun a => (h a).2).trans
        (key monotone_id hc fun a => (h a).1).symm
    · exact (key hc monotone_const fun a => (h a).2).symm.trans
        (key hc monotone_id fun a => (h a).1)
  refine HigherCat.isWeakEquivalence_of_homotopyInverse _ (SSet.const (nerveEquiv.symm k)) ?_
    (congrArg _ (stdSimplex.isTerminalObj₀.hom_ext _ _))
  refine Eq.trans (congrArg HigherCat.HomotopyClass.mk ?_) e
  exact SSet.hom_ext fun n => ConcreteCategory.hom_ext _ _ fun _ =>
    CategoryTheory.Functor.ext (fun _ => rfl) fun _ _ _ => Subsingleton.elim _ _

/-- A monotone map `f` has a cofinal nerve as soon as for each `b` the set of the `a` with
`b ≤ f a` is contracted to one of its members by a zigzag. -/
theorem isLeftCofinal_nerveMap_of_zigzag {A B : Type u} [Preorder A] [Preorder B] {f : A → B}
    (hf : Monotone f) (h : ∀ b, ∃ (c : {a // b ≤ f a} → {a // b ≤ f a}) (k : {a // b ≤ f a}),
      Monotone c ∧ ((∀ a, a ≤ c a ∧ k ≤ c a) ∨ ∀ a, c a ≤ a ∧ c a ≤ k)) :
    IsLeftCofinal (nerveMap hf.functor) := by
  refine FoundationalLemmas.Cofinal.isLeftCofinal_nerveMap_of_isWeakEquivalence _ fun b => ?_
  obtain ⟨c, k, hc, hck⟩ := h b
  let F : StructuredArrow b hf.functor ⥤ {a // b ≤ f a} :=
    { obj := fun X => ⟨X.right, leOfHom X.hom⟩
      map := fun g => homOfLE (leOfHom g.right) }
  have : F.Faithful := ⟨fun _ => StructuredArrow.hom_ext _ _ (Subsingleton.elim _ _)⟩
  have : F.Full := ⟨fun g => ⟨StructuredArrow.homMk (homOfLE (leOfHom g)) (Subsingleton.elim _ _),
    Subsingleton.elim _ _⟩⟩
  have : F.EssSurj := ⟨fun a => ⟨StructuredArrow.mk (Y := a.1) (homOfLE a.2), ⟨Iso.refl _⟩⟩⟩
  have : F.IsEquivalence := { }
  exact FoundationalLemmas.Cofinal.isWeakEquivalence_nerve_of_equivalence F.asEquivalence
    (isWeakEquivalence_nerve_of_zigzag hc hck)

variable {K D W : SSet.{u}} [Quasicategory W]

/-- If the diagram of a cocone inverts a transformation, the cocone restricts to colimit cocones
along the two ends of the transformation together. -/
theorem isColimitCocone_ends_iff_of_inverts {h : D ⊗ Δ[1] ⟶ W} {x : W _⦋0⦌}
    (hx : ι₁ ≫ h = SSet.const x) {T : K ⊗ Δ[1] ⟶ D}
    (hT : IsInvertibleTransformation (T ≫ ι₀ ≫ h)) :
    IsColimitCocone ((ι₀ ≫ T) ▷ Δ[1] ≫ h) x ↔ IsColimitCocone ((ι₁ ≫ T) ▷ Δ[1] ≫ h) x := by
  let σ : (K ⊗ Δ[1]) ⊗ Δ[1] ⟶ (K ⊗ Δ[1]) ⊗ Δ[1] :=
    CartesianMonoidalCategory.lift
      (CartesianMonoidalCategory.lift (fst _ _ ≫ fst _ _) (snd _ _)) (fst _ _ ≫ snd _ _)
  have h₀ : ι₀ ≫ σ = ι₀ ▷ Δ[1] := by
    ext n x <;> rfl
  have h₁ : ι₁ ≫ σ = ι₁ ▷ Δ[1] := by
    ext n x <;> rfl
  have key := FurtherTheory.isColimitCocone_ends_iff (H := σ ≫ T ▷ Δ[1] ≫ h) (e := Edge.id x)
    (fun k => ?_) ?_ ?_
  · rw [reassoc_of% h₀, reassoc_of% h₁] at key
    rwa [comp_whiskerRight_assoc, comp_whiskerRight_assoc]
  · obtain ⟨k, t⟩ := k
    obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective t
    fin_cases i
    · refine isInvertibleEdge_of_edge_eq ?_ (hT k)
      refine congrArg SSet.yonedaEquiv (?_ : CartesianMonoidalCategory.lift (SSet.const k) (𝟙 _) ≫
        T ≫ ι₀ ≫ h = _)
      rw [← ι₀_comp_assoc]
      rfl
    · refine isInvertibleEdge_of_edge_eq ?_ (isInvertibleEdge_id x)
      refine (SSet.const_app_edge x (SSet.yonedaEquiv (𝟙 _))).symm.trans (congrArg SSet.yonedaEquiv
        (?_ : SSet.const x = _))
      rw [← comp_const (CartesianMonoidalCategory.lift (SSet.const k) (𝟙 Δ[1]) ≫ T), ← hx,
        Category.assoc, ← ι₁_comp_assoc]
      rfl
  · exact isInvertibleEdge_id x
  · have e : SSet.yonedaEquiv.symm (Edge.id x).edge = SSet.const x :=
      SSet.yonedaEquiv.injective ((Equiv.apply_symm_apply _ _).trans
        (SSet.const_app_edge x (SSet.yonedaEquiv (𝟙 _))).symm)
    rw [constEdge, e, comp_const, ← comp_const T, ← hx, ← ι₁_comp_assoc]
    rfl

end FurtherNotions.GluedExcision
