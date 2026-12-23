import Canon.Lemmas.FoamCategories.Indization.Preadditive
import Canon.Lemmas.FoamCategories.Kirby.ColourExtension.Additive

/-!
# Additivity of the extension to ind-objects

A functor of tuples of ind-objects that preserves filtered colimits in each variable is additive
in each variable as soon as its restriction to tuples of representables is. Between additive
categories with finite biproducts, additive in each variable is the same as preserving finite
coproducts in each variable.

## Main results

* `FoamCat.AdditiveInEach.of_piYoneda`: additivity passes to the extension.
* `FoamCat.additiveInEach_of_preservesFiniteCoproducts`: preservation of finite sums gives it.
-/

noncomputable section

universe v u v' u'

open CategoryTheory CategoryTheory.Limits

attribute [local instance] FoamCat.Indization.preadditive

namespace FoamCat

variable {r : ℕ} {A : Type u} [Category.{v} A] [Preadditive A]
  {E : Type u'} [Category.{v'} E] [Preadditive E]

omit [Preadditive A] in
/-- Two morphisms from a representable factor through one representable. -/
theorem exists_common_factor {a : A} {X : Ind A} (f g : Ind.yoneda.obj a ⟶ X) :
    ∃ (b : A) (u v : a ⟶ b) (ι : Ind.yoneda.obj b ⟶ X),
      Ind.yoneda.map u ≫ ι = f ∧ Ind.yoneda.map v ≫ ι = g := by
  let P := X.presentation
  let c := colimit.cocone (P.F ⋙ Ind.yoneda)
  let e := Ind.colimitPresentationCompYoneda X
  obtain ⟨j, f', hf⟩ := Indization.exists_hom_stage (colimit.isColimit (P.F ⋙ Ind.yoneda)) (f ≫ e.inv)
  obtain ⟨l, g', hg⟩ := Indization.exists_hom_stage (colimit.isColimit (P.F ⋙ Ind.yoneda)) (g ≫ e.inv)
  let s := IsFiltered.max j l
  refine ⟨P.F.obj s, Ind.yoneda.preimage (f' ≫ Ind.yoneda.map (P.F.map (IsFiltered.leftToMax j l))),
    Ind.yoneda.preimage (g' ≫ Ind.yoneda.map (P.F.map (IsFiltered.rightToMax j l))),
    c.ι.app s ≫ e.hom, ?_, ?_⟩
  · rw [Functor.map_preimage, ← Category.assoc, Category.assoc f']
    erw [c.w (IsFiltered.leftToMax j l)]
    erw [hf]
    rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  · rw [Functor.map_preimage, ← Category.assoc, Category.assoc g']
    erw [c.w (IsFiltered.rightToMax j l)]
    erw [hg]
    rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- Precomposing changes one entry of an update. -/
theorem comp_update {C : Type*} [Category C] {W X Y : Fin r → C} (η : W ⟶ X) (f : X ⟶ Y)
    (i : Fin r) (x : X i ⟶ Y i) :
    η ≫ (Function.update f i x : X ⟶ Y) = Function.update (η ≫ f) i (η i ≫ x) := by
  funext j
  rcases eq_or_ne j i with rfl | h
  · exact (congrArg (η j ≫ ·) (Function.update_self j x f)).trans
      (Function.update_self (f := (η ≫ f)) j _).symm
  · exact (congrArg (η j ≫ ·) (Function.update_of_ne h x f)).trans
      (Function.update_of_ne h _ (η ≫ f)).symm

/-- Additivity in each entry passes from tuples of representables to tuples of ind-objects. -/
theorem AdditiveInEach.of_piYoneda {G : (Fin r → A) ⥤ E} (hG : AdditiveInEach G)
    {Ψ : (Fin r → Ind A) ⥤ E}
    (hΨ : ∀ i Y, PreservesFilteredColimitsOfSize.{v, v}
      (Prod.sectR Y (Ind A) ⋙ colourInsert i ⋙ Ψ))
    (e : Indization.piYoneda (Fin r) A ⋙ Ψ ≅ G) : AdditiveInEach Ψ := by
  suffices ∀ (S : Finset (Fin r)) ⦃X Y : Fin r → Ind A⦄,
      (∀ j ∉ S, ∃ a, Nonempty (Ind.yoneda.obj a ≅ X j)) →
      ∀ (f : X ⟶ Y) i (g h : X i ⟶ Y i), Ψ.map (Function.update f i (g + h)) =
        Ψ.map (Function.update f i g) + Ψ.map (Function.update f i h) from
    fun X Y => this Finset.univ fun j hj => absurd (Finset.mem_univ j) hj
  intro S
  induction S using Finset.induction with
  | empty =>
    intro X Y hX f i g h
    choose a ha using fun j => hX j (Finset.notMem_empty j)
    let K := Indization.piYoneda (Fin r) A
    let η : K.obj a ⟶ X := fun j => (ha j).some.hom
    let ηinv : X ⟶ K.obj a := fun j => (ha j).some.inv
    have hη : ηinv ≫ η = 𝟙 X := funext fun j => (ha j).some.inv_hom_id
    have base : ∀ (f : K.obj a ⟶ Y) (g h : K.obj a i ⟶ Y i),
        Ψ.map (Function.update f i (g + h)) =
          Ψ.map (Function.update f i g) + Ψ.map (Function.update f i h) := by
      intro f g h
      choose b u v ι hu hv using fun j =>
        exists_common_factor (Function.update f i g j) (Function.update f i h j)
      let ιt : K.obj b ⟶ Y := fun j => ι j
      have hstage : ∀ (x : a i ⟶ b i) (y : K.obj a i ⟶ Y i), Ind.yoneda.map x ≫ ι i = y →
          Function.update f i y = K.map (Function.update u i x) ≫ ιt := by
        intro x y hy
        funext j
        rcases eq_or_ne j i with rfl | hj
        · change Function.update f j y j = Ind.yoneda.map (Function.update u j x j) ≫ ι j
          rw [Function.update_self, Function.update_self, hy]
        · change Function.update f i y j = Ind.yoneda.map (Function.update u i x j) ≫ ι j
          rw [Function.update_of_ne hj, Function.update_of_ne hj, hu j,
            Function.update_of_ne hj]
      have hval : ∀ x, Ψ.map (K.map x) = e.hom.app a ≫ G.map x ≫ e.inv.app b := fun x =>
        (NatIso.naturality_2 e x).symm
      have := Indization.yoneda_additive (A := A)
      rw [hstage (u i + v i) (g + h) (by
          rw [Functor.map_add, Preadditive.add_comp, hu i, hv i, Function.update_self,
            Function.update_self]
          rfl),
        hstage (u i) g ((hu i).trans (Function.update_self ..)),
        hstage (v i) h ((hv i).trans (Function.update_self ..))]
      simp only [Functor.map_comp, hval, hG u i (u i) (v i), Preadditive.add_comp,
        Preadditive.comp_add]
    have hsplit : ∀ x : X i ⟶ Y i, (Function.update f i x : X ⟶ Y) =
        ηinv ≫ (Function.update (η ≫ f) i (η i ≫ x) : K.obj a ⟶ Y) := by
      intro x
      rw [← comp_update, ← Category.assoc, hη, Category.id_comp]
    rw [hsplit, hsplit g, hsplit h, Preadditive.comp_add, Functor.map_comp, base,
      Preadditive.comp_add, ← Functor.map_comp, ← Functor.map_comp]
  | insert l S _ ih =>
    intro X Y hX f i g h
    let rest : {j : Fin r // j ≠ l} → Ind A := fun j => X j
    let L := Prod.sectR rest (Ind A) ⋙ colourInsert l
    let P := (X l).presentation
    let e' : L.obj (colimit (P.F ⋙ Ind.yoneda)) ≅ X :=
      L.mapIso (Ind.colimitPresentationCompYoneda (X l)) ≪≫ colourInsertRestrictIso l X
    have := hΨ l rest
    have hc := isColimitOfPreserves (Prod.sectR rest (Ind A) ⋙ colourInsert l ⋙ Ψ)
      (colimit.isColimit (P.F ⋙ Ind.yoneda))
    rw [← cancel_epi (Ψ.map e'.hom)]
    refine hc.hom_ext fun q => ?_
    let η : L.obj (Ind.yoneda.obj (P.F.obj q)) ⟶ X :=
      L.map (colimit.ι (P.F ⋙ Ind.yoneda) q) ≫ e'.hom
    have hq : ∀ j ∉ S, ∃ a, Nonempty (Ind.yoneda.obj a ≅ L.obj (Ind.yoneda.obj (P.F.obj q)) j) := by
      intro j hj
      rcases eq_or_ne j l with rfl | hne
      · exact ⟨P.F.obj q, ⟨((colourInsertSelfIso j rest).app _).symm⟩⟩
      · obtain ⟨a, ⟨ea⟩⟩ := hX j (by simp [hne, hj])
        exact ⟨a, ⟨ea ≪≫ ((colourInsertOtherIso l rest j hne).app _).symm⟩⟩
    change Ψ.map (L.map _) ≫ Ψ.map e'.hom ≫ _ = Ψ.map (L.map _) ≫ Ψ.map e'.hom ≫ _
    rw [← Category.assoc, ← Category.assoc, ← Functor.map_comp]
    change Ψ.map η ≫ _ = Ψ.map η ≫ _
    rw [Preadditive.comp_add, ← Functor.map_comp, ← Functor.map_comp, ← Functor.map_comp,
      comp_update, comp_update, comp_update, Preadditive.comp_add]
    exact ih hq (η ≫ f) i _ _

/-- Preservation of finite sums in each variable gives additivity in each entry. -/
theorem additiveInEach_of_preservesFiniteCoproducts {C : Type u} [Category.{v} C] [Preadditive C]
    [HasFiniteBiproducts C] [HasFiniteBiproducts E] {Ψ : (Fin r → C) ⥤ E}
    (hΨ : ∀ i Y, PreservesFiniteCoproducts (Prod.sectR Y C ⋙ colourInsert i ⋙ Ψ)) :
    AdditiveInEach Ψ :=
  additiveInEach_of_lines fun i Y => by
    have := hΨ i Y
    have := hasBinaryBiproducts_of_finite_biproducts C
    have := hasBinaryBiproducts_of_finite_biproducts E
    let L := Prod.sectR Y C ⋙ colourInsert i ⋙ Ψ
    have : PreservesBinaryBiproducts L :=
      preservesBinaryBiproducts_of_preservesBinaryCoproducts L
    exact Functor.additive_of_preservesBinaryBiproducts L

end FoamCat
