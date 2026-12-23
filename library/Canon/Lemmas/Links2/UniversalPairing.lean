import Mathlib.CategoryTheory.Comma.StructuredArrow.Basic
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic

/-!
# Evaluations of duals are universal

A morphism `e : x ⊗ y ⟶ 𝟙` is the evaluation of an exact pairing exactly when `x` has a dual and `e`
is universal: every morphism `x ⊗ z ⟶ 𝟙` factors through `e` by exactly one morphism `z ⟶ y`.

## Main results

* `CategoryTheory.CostructuredArrow.nonempty_isUniversal_iff`: being universal in terms of elements.
* `CategoryTheory.CostructuredArrow.nonempty_isUniversal_of_iso`: being universal goes along
  isomorphisms of functors.
* `CategoryTheory.exists_evaluation_eq_iff`: evaluations are the universal morphisms out of an
  object with a dual.
-/

universe v v' u u'

namespace CategoryTheory

open MonoidalCategory

section Universal

variable {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]

/-- A morphism `f : F x ⟶ a` is universal from `F` to `a` exactly when every morphism `F z ⟶ a`
factors through `f` by the image of exactly one morphism `z ⟶ x`. -/
theorem CostructuredArrow.nonempty_isUniversal_iff {F : C ⥤ D} {a : D} {x : C} (f : F.obj x ⟶ a) :
    Nonempty (CostructuredArrow.mk f).IsUniversal ↔
      ∀ (z : C) (g : F.obj z ⟶ a), ∃! l : z ⟶ x, F.map l ≫ f = g := by
  refine ⟨fun ⟨h⟩ z g => h.existsUnique (CostructuredArrow.mk g), fun h => ?_⟩
  choose l hl hu using h
  exact ⟨Limits.IsTerminal.ofUniqueHom
    (fun g => CostructuredArrow.homMk (l g.left g.hom) (hl g.left g.hom))
    fun g m => CostructuredArrow.hom_ext _ _ (hu g.left g.hom m.left (CostructuredArrow.w m))⟩

/-- Being universal goes along isomorphisms of functors and of their targets. -/
theorem CostructuredArrow.nonempty_isUniversal_of_iso {F G : C ⥤ D} (i : F ≅ G) {a b : D}
    (j : a ≅ b) {x : C} {f : F.obj x ⟶ a} {g : G.obj x ⟶ b} (h : f ≫ j.hom = i.hom.app x ≫ g)
    (hf : Nonempty (CostructuredArrow.mk f).IsUniversal) :
    Nonempty (CostructuredArrow.mk g).IsUniversal := by
  rw [CostructuredArrow.nonempty_isUniversal_iff] at hf ⊢
  intro z k
  have key : ∀ l : z ⟶ x, F.map l ≫ f = i.hom.app z ≫ k ≫ j.inv ↔ G.map l ≫ g = k := fun l => by
    rw [← Category.assoc, Iso.eq_comp_inv, Category.assoc, h, i.hom.naturality_assoc, cancel_epi]
  exact (existsUnique_congr key).1 (hf z _)

/-- Let `P` be an equivalence from `E` to the pairs of objects of `C`.  Whether the morphism
`G (x, y) ⟶ u` that a morphism `M t ⟶ u'` gives is universal, where `(x, y) = P t`, does not depend
on the functor `G` with `P ⋙ G ≅ M`. -/
theorem CostructuredArrow.nonempty_isUniversal_of_equivalence {E : Type*} [Category* E]
    {P : E ⥤ C × C} [P.IsEquivalence] {G G' : C × C ⥤ D} {M : E ⥤ D} (τ : P ⋙ G ≅ M)
    (τ' : P ⋙ G' ≅ M) {u u' v : D} (ε : u ≅ v) (ε' : u' ≅ v) {t : E} (e : M.obj t ⟶ v)
    (h : Nonempty (CostructuredArrow.mk (S := Prod.sectR (P.obj t).1 C ⋙ G) (Y := (P.obj t).2)
      (τ.hom.app t ≫ e ≫ ε.inv)).IsUniversal) :
    Nonempty (CostructuredArrow.mk (S := Prod.sectR (P.obj t).1 C ⋙ G') (Y := (P.obj t).2)
      (τ'.hom.app t ≫ e ≫ ε'.inv)).IsUniversal := by
  let W := (Functor.whiskeringLeft E (C × C) D).obj P
  let ν : G ≅ G' := W.preimageIso (τ ≪≫ τ'.symm)
  have hν : ν.hom.app (P.obj t) = τ.hom.app t ≫ τ'.inv.app t :=
    congrArg (fun η => NatTrans.app η t) (W.map_preimage (τ ≪≫ τ'.symm).hom)
  have key : ∀ {a a' b : D} (i : a ≅ b) (i' : a' ≅ b) (f : b ⟶ v),
      (i.hom ≫ f ≫ ε.inv) ≫ ε.hom ≫ ε'.inv = (i.hom ≫ i'.inv) ≫ i'.hom ≫ f ≫ ε'.inv := by
    simp
  exact nonempty_isUniversal_of_iso (Functor.isoWhiskerLeft _ ν) (ε ≪≫ ε'.symm)
    ((key (τ.app t) (τ'.app t) e).trans (congrArg (· ≫ _) hν.symm)) h

end Universal

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- A morphism `x ⊗ y ⟶ u` is universal for the functor `x ⊗ -` exactly when it is for the
restriction of the tensor product to the pairs with first entry `x`. -/
theorem nonempty_isUniversal_tensorLeft_iff {x y u : C} (e : x ⊗ y ⟶ u) :
    Nonempty (CostructuredArrow.mk (S := tensorLeft x) (Y := y) e).IsUniversal ↔
      Nonempty (CostructuredArrow.mk (S := Prod.sectR x C ⋙ tensor C) (Y := y) e).IsUniversal := by
  let i : tensorLeft x ≅ Prod.sectR x C ⋙ tensor C := NatIso.ofComponents (fun _ => Iso.refl _)
    fun f => (Category.comp_id _).trans ((id_tensorHom x f).symm.trans (Category.id_comp _).symm)
  have h : e ≫ (Iso.refl u).hom = 𝟙 (x ⊗ y) ≫ e := by simp
  exact ⟨CostructuredArrow.nonempty_isUniversal_of_iso i (Iso.refl u) h,
    CostructuredArrow.nonempty_isUniversal_of_iso i.symm (Iso.refl u) h⟩

/-- The evaluation `x ⊗ y ⟶ 𝟙` of an exact pairing is universal. -/
theorem nonempty_isUniversal_evaluation (x y : C) [ExactPairing y x] :
    Nonempty (CostructuredArrow.mk (S := tensorLeft x) (Y := y) (ε_ y x)).IsUniversal := by
  rw [CostructuredArrow.nonempty_isUniversal_iff]
  intro z g
  have key : ∀ l : z ⟶ y, x ◁ l ≫ ε_ y x = g ↔ l = tensorLeftHomEquiv z y x (𝟙_ C) g ≫ (ρ_ y).hom :=
    fun l => by
      have e : tensorLeftHomEquiv z y x (𝟙_ C) (x ◁ l ≫ ε_ y x) = l ≫ (ρ_ y).inv :=
        @tensorLeftHomEquiv_whiskerLeft_comp_evaluation C _ _ z x { leftDual := y } l
      rw [← (tensorLeftHomEquiv z y x (𝟙_ C)).injective.eq_iff, e, Iso.comp_inv_eq]
  exact ⟨_, (key _).2 rfl, fun l => (key l).1⟩

/-- A morphism `x ⊗ y ⟶ 𝟙` is the evaluation of an exact pairing exactly when `x` has a dual and the
morphism is universal. -/
theorem exists_evaluation_eq_iff {x y : C} (e : x ⊗ y ⟶ 𝟙_ C) :
    (∃ _ : ExactPairing y x, ε_ y x = e) ↔ Nonempty (HasLeftDual x) ∧
      Nonempty (CostructuredArrow.mk (S := tensorLeft x) (Y := y) e).IsUniversal := by
  constructor
  · rintro ⟨p, rfl⟩
    exact ⟨⟨{ leftDual := y }⟩, nonempty_isUniversal_evaluation x y⟩
  · rintro ⟨⟨d⟩, ⟨h⟩⟩
    obtain ⟨h'⟩ := nonempty_isUniversal_evaluation x d.leftDual
    let i := h.uniqueUpToIso h'
    let j : y ≅ d.leftDual := (CostructuredArrow.proj _ _).mapIso i
    exact ⟨exactPairingCongrLeft j, CostructuredArrow.w i.hom⟩

/-- Carried along isomorphisms, the evaluation of an exact pairing is one. -/
private theorem exists_evaluation_eq_of_iso {x x' y y' : C} (i : x ≅ x') (j : y ≅ y')
    {e : x ⊗ y ⟶ 𝟙_ C} {e' : x' ⊗ y' ⟶ 𝟙_ C} (h : (i.hom ⊗ₘ j.hom) ≫ e' = e)
    (p : ∃ _ : ExactPairing y' x', ε_ y' x' = e') : ∃ _ : ExactPairing y x, ε_ y x = e := by
  obtain ⟨p, rfl⟩ := p
  refine ⟨exactPairingCongr j i, Eq.trans ?_ h⟩
  rw [tensorHom_def', Category.assoc]
  rfl

/-- Carried along isomorphisms, a morphism is the evaluation of an exact pairing exactly when it was
one. -/
theorem exists_evaluation_eq_congr {x x' y y' : C} (i : x ≅ x') (j : y ≅ y') {e : x ⊗ y ⟶ 𝟙_ C}
    {e' : x' ⊗ y' ⟶ 𝟙_ C} (h : (i.hom ⊗ₘ j.hom) ≫ e' = e) :
    (∃ _ : ExactPairing y x, ε_ y x = e) ↔ ∃ _ : ExactPairing y' x', ε_ y' x' = e' :=
  ⟨exists_evaluation_eq_of_iso i.symm j.symm ((i ⊗ᵢ j).inv_comp_eq.2 h.symm),
    exists_evaluation_eq_of_iso i j h⟩

/-- An isomorphism of two objects goes with exactly one isomorphism of their duals that respects the
evaluations. -/
theorem existsUnique_iso_evaluation {x x' y y' : C} [ExactPairing y x] [ExactPairing y' x']
    (i : x ≅ x') : ∃! j : y ≅ y', (i.hom ⊗ₘ j.hom) ≫ ε_ y' x' = ε_ y x := by
  let q : ExactPairing y' x := exactPairingCongrRight i
  obtain ⟨h⟩ := nonempty_isUniversal_evaluation x y
  obtain ⟨h'⟩ := @nonempty_isUniversal_evaluation C _ _ x y' q
  have key : ∀ k : y ⟶ y', (i.hom ⊗ₘ k) ≫ ε_ y' x' = x ◁ k ≫ q.evaluation' := fun k => by
    rw [tensorHom_def', Category.assoc]
    rfl
  refine ⟨(CostructuredArrow.proj _ _).mapIso (h.uniqueUpToIso h'),
    (key _).trans (CostructuredArrow.w (h.uniqueUpToIso h').hom), fun k hk => Iso.ext ?_⟩
  exact h'.hom_ext
    (((key _).symm.trans hk).trans (CostructuredArrow.w (h.uniqueUpToIso h').hom).symm)

end CategoryTheory
