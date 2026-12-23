import Canon.FoamCategories.Kirby.ColouredExtension
import Canon.Lemmas.FoamCategories.Indization.Extension
import Mathlib.CategoryTheory.Limits.Connected

/-!
# Functors of ind-objects that preserve filtered colimits in each variable

Such a functor is the extension of its restriction to tuples of representables, so a natural
transformation out of it is the same as one out of the restriction.

## Main results

* `FoamCat.preservesFilteredColimits_colourInsert`: the extension preserves filtered colimits in
  each variable.
* `FoamCat.isPointwiseLeftKanExtensionOfPreserves`: the converse.
-/

noncomputable section

universe v u v' u'

open CategoryTheory CategoryTheory.Limits

namespace FoamCat

variable {C : Type u} [Category.{v} C] {r : ℕ} (i : Fin r)

/-- The inserted place holds the inserted entry. -/
def colourInsertEvalSelf :
    colourInsert (C := C) i ⋙ Pi.eval (fun _ : Fin r => C) i ≅ CategoryTheory.Prod.snd _ _ :=
  eqToIso (by
    change (if h : i = i then CategoryTheory.Prod.snd ({l : Fin r // l ≠ i} → C) C
      else CategoryTheory.Prod.fst ({l : Fin r // l ≠ i} → C) C ⋙
        Pi.eval (fun _ => C) ⟨i, h⟩) = _
    rw [dif_pos rfl])

/-- Every other place holds its own entry. -/
def colourInsertEvalOther (j : Fin r) (h : j ≠ i) :
    colourInsert (C := C) i ⋙ Pi.eval (fun _ : Fin r => C) j ≅
      CategoryTheory.Prod.fst _ _ ⋙ Pi.eval (fun _ => C) ⟨j, h⟩ :=
  eqToIso (by
    change (if h : j = i then CategoryTheory.Prod.snd ({l : Fin r // l ≠ i} → C) C
      else CategoryTheory.Prod.fst ({l : Fin r // l ≠ i} → C) C ⋙
        Pi.eval (fun _ => C) ⟨j, h⟩) = _
    rw [dif_neg h])

/-- The inserted place varies. -/
def colourInsertSelfIso (Y : {j : Fin r // j ≠ i} → C) :
    (Prod.sectR Y C ⋙ colourInsert i) ⋙ Pi.eval (fun _ : Fin r => C) i ≅ 𝟭 C :=
  Functor.isoWhiskerLeft (Prod.sectR Y C) (colourInsertEvalSelf i)

/-- The other places stay. -/
def colourInsertOtherIso (Y : {j : Fin r // j ≠ i} → C) (j : Fin r) (h : j ≠ i) :
    (Prod.sectR Y C ⋙ colourInsert i) ⋙ Pi.eval (fun _ : Fin r => C) j ≅
      (Functor.const C).obj (Y ⟨j, h⟩) :=
  Functor.isoWhiskerLeft (Prod.sectR Y C) (colourInsertEvalOther i j h)

/-- A tuple is put together from one entry and the others. -/
def colourInsertRestrictIso (X : Fin r → C) :
    (colourInsert i).obj (fun j : {j // j ≠ i} => X j, X i) ≅ X :=
  Pi.isoMk fun j =>
    if h : j = i then by subst h; exact (colourInsertEvalSelf j).app (fun l => X l.1, X j)
    else (colourInsertEvalOther i j h).app (fun l => X l.1, X i)

/-- A tuple of morphisms is put together from one entry and the others. -/
theorem colourInsertRestrictIso_naturality {X X' : Fin r → C} (f : X ⟶ X') :
    (colourInsert i).map ((fun j : {j // j ≠ i} => f j, f i) :
        ((fun j : {j // j ≠ i} => X j), X i) ⟶ ((fun j : {j // j ≠ i} => X' j), X' i)) ≫
        (colourInsertRestrictIso i X').hom = (colourInsertRestrictIso i X).hom ≫ f := by
  funext j
  change _ ≫ Iso.hom (dite (j = i) _ _) = Iso.hom (dite (j = i) _ _) ≫ f j
  rcases eq_or_ne j i with rfl | h
  · erw [dif_pos rfl, dif_pos rfl]
    exact (colourInsertEvalSelf j).hom.naturality _
  · erw [dif_neg h, dif_neg h]
    exact (colourInsertEvalOther i j h).hom.naturality _

variable {A : Type u} [Category.{v} A]

attribute [local instance] IsFiltered.isConnected in
/-- In one variable, a componentwise filtered colimit. -/
theorem preservesFilteredColimits_eval (Y : {j : Fin r // j ≠ i} → Ind A) (j : Fin r) :
    PreservesFilteredColimitsOfSize.{v, v}
      ((Prod.sectR Y (Ind A) ⋙ colourInsert i) ⋙ Pi.eval (fun _ : Fin r => Ind A) j) where
  preserves_filtered_colimits J _ _ := by
    rcases eq_or_ne j i with rfl | h
    · exact preservesColimitsOfShape_of_natIso (colourInsertSelfIso j Y).symm
    · have : PreservesColimitsOfShape J ((Functor.const (Ind A)).obj (Y ⟨j, h⟩)) :=
        ⟨fun {_} => ⟨fun _ => ⟨(isColimitConstCocone J (Y ⟨j, h⟩)).ofIsoColimit
          (Cocone.ext (Iso.refl _) fun _ => Category.comp_id _)⟩⟩⟩
      exact preservesColimitsOfShape_of_natIso (colourInsertOtherIso i Y j h).symm

variable {E : Type u'} [Category.{v'} E]

/-- A pointwise extension preserves filtered colimits in each variable. -/
theorem preservesFilteredColimits_colourInsert {F : (Fin r → A) ⥤ E}
    {Ψ : (Fin r → Ind A) ⥤ E} {α : F ⟶ Indization.piYoneda (Fin r) A ⋙ Ψ}
    (hΨ : (Functor.LeftExtension.mk Ψ α).IsPointwiseLeftKanExtension) (i : Fin r)
    (Y : {j : Fin r // j ≠ i} → Ind A) :
    PreservesFilteredColimitsOfSize.{v, v} (Prod.sectR Y (Ind A) ⋙ colourInsert i ⋙ Ψ) where
  preserves_filtered_colimits J _ _ := ⟨fun {K} => ⟨fun {c} hc => by
    have := preservesFilteredColimits_eval i Y
    obtain ⟨h⟩ := Indization.preservesColimit_of_isPointwiseLeftKanExtension hΨ
      (K ⋙ Prod.sectR Y (Ind A) ⋙ colourInsert i)
      (c := (Prod.sectR Y (Ind A) ⋙ colourInsert i).mapCocone c)
      fun j => isColimitOfPreserves
        ((Prod.sectR Y (Ind A) ⋙ colourInsert i) ⋙ Pi.eval (fun _ : Fin r => Ind A) j) hc
    exact ⟨h⟩⟩⟩

omit [Category.{v} A] in
/-- A transformation that is invertible on a colimit diagram is invertible on the colimit. -/
theorem isIso_app_of_isColimit {B : Type*} [Category B] {J : Type*} [Category J] {K : J ⥤ B}
    {c : Cocone K} {G H : B ⥤ E} (γ : G ⟶ H) (hG : IsColimit (G.mapCocone c))
    (hH : IsColimit (H.mapCocone c)) (h : ∀ j, IsIso (γ.app (K.obj j))) : IsIso (γ.app c.pt) := by
  let t : Cocone (K ⋙ H) :=
    { pt := G.obj c.pt
      ι :=
        { app := fun j => inv (γ.app (K.obj j)) ≫ G.map (c.ι.app j)
          naturality := fun a b f => by
            change H.map (K.map f) ≫ inv (γ.app (K.obj b)) ≫ G.map (c.ι.app b) =
              (inv (γ.app (K.obj a)) ≫ G.map (c.ι.app a)) ≫ 𝟙 _
            rw [Category.comp_id, IsIso.eq_inv_comp, ← γ.naturality_assoc,
              IsIso.hom_inv_id_assoc, ← G.map_comp, c.w] } }
  refine ⟨hH.desc t, hG.hom_ext fun j => ?_, hH.hom_ext fun j => ?_⟩
  · change G.map (c.ι.app j) ≫ γ.app c.pt ≫ hH.desc t = G.map (c.ι.app j) ≫ 𝟙 _
    have := hH.fac t j
    rw [Category.comp_id, ← Category.assoc]
    erw [γ.naturality]
    refine (Category.assoc _ _ _).trans ((congrArg (γ.app _ ≫ ·) this).trans ?_)
    exact IsIso.hom_inv_id_assoc _ _
  · change H.map (c.ι.app j) ≫ hH.desc t ≫ γ.app c.pt = H.map (c.ι.app j) ≫ 𝟙 _
    rw [← Category.assoc]
    refine (congrArg (· ≫ γ.app c.pt) (hH.fac t j)).trans ?_
    rw [Category.comp_id, Category.assoc, γ.naturality, IsIso.inv_hom_id_assoc]

variable [HasFilteredColimitsOfSize.{v, v} E]

/-- A functor that preserves filtered colimits in each variable is the extension of its
restriction to tuples of representables. -/
def isPointwiseLeftKanExtensionOfPreserves (Ψ : (Fin r → Ind A) ⥤ E)
    (hΨ : ∀ i Y, PreservesFilteredColimitsOfSize.{v, v}
      (Prod.sectR Y (Ind A) ⋙ colourInsert i ⋙ Ψ)) :
    (Functor.LeftExtension.mk Ψ
      (𝟙 (Indization.piYoneda (Fin r) A ⋙ Ψ))).IsPointwiseLeftKanExtension := by
  let K := Indization.piYoneda (Fin r) A
  let Ψ₀ := K.pointwiseLeftKanExtension (K ⋙ Ψ)
  let unit := K.pointwiseLeftKanExtensionUnit (K ⋙ Ψ)
  let h₀ := K.pointwiseLeftKanExtensionIsPointwiseLeftKanExtension (K ⋙ Ψ)
  let φ := h₀.homFrom (Functor.LeftExtension.mk Ψ (𝟙 (K ⋙ Ψ)))
  have key : ∀ (S : Finset (Fin r)) (X : Fin r → Ind A),
      (∀ j ∉ S, ∃ a, Nonempty (Ind.yoneda.obj a ≅ X j)) → IsIso (φ.right.app X) := by
    intro S
    induction S using Finset.induction with
    | empty =>
      intro X hX
      choose a ha using fun j => hX j (Finset.notMem_empty j)
      have e : K.obj a ≅ X := Pi.isoMk fun j => (ha j).some
      refine (NatTrans.isIso_app_iff_of_iso φ.right e).1 ?_
      have : IsIso (unit.app a) := (h₀ _).isIso_hom_app
      have w : unit.app a ≫ φ.right.app (K.obj a) = 𝟙 _ :=
        congrArg (fun t : K ⋙ Ψ ⟶ K ⋙ Ψ => t.app a) (StructuredArrow.w φ)
      have : IsIso (unit.app a ≫ φ.right.app (K.obj a)) := by rw [w]; exact IsIso.id _
      exact IsIso.of_isIso_comp_left (unit.app a) _
    | insert i S _ ih =>
      intro X hX
      let L := Prod.sectR (fun j : {j // j ≠ i} => X j) (Ind A) ⋙ colourInsert i
      refine (NatTrans.isIso_app_iff_of_iso φ.right (colourInsertRestrictIso i X)).1 ?_
      let P := (X i).presentation
      let c := colimit.cocone (P.F ⋙ Ind.yoneda)
      have hL₀ := preservesFilteredColimits_colourInsert h₀ i fun j => X j
      have hL := hΨ i fun j => X j
      have : PreservesColimitsOfShape P.I (L ⋙ Ψ₀) := hL₀.preserves_filtered_colimits P.I
      have : PreservesColimitsOfShape P.I (L ⋙ Ψ) := hL.preserves_filtered_colimits P.I
      refine (NatTrans.isIso_app_iff_of_iso (Functor.whiskerLeft L φ.right)
        (Ind.colimitPresentationCompYoneda (X i))).1 ?_
      refine isIso_app_of_isColimit (c := c) _
        (isColimitOfPreserves (L ⋙ Ψ₀) (colimit.isColimit _))
        (isColimitOfPreserves (L ⋙ Ψ) (colimit.isColimit _)) fun k => ih _ fun j hj => ?_
      rcases eq_or_ne j i with rfl | hne
      · exact ⟨P.F.obj k, ⟨((colourInsertSelfIso j (fun l => X l)).app _).symm⟩⟩
      · obtain ⟨a, ⟨e⟩⟩ := hX j (by simp [hne, hj])
        exact ⟨a, ⟨e ≪≫ ((colourInsertOtherIso i (fun j => X j) j hne).app _).symm⟩⟩
  have : IsIso φ.right := by
    have := fun X => key Finset.univ X (fun j hj => absurd (Finset.mem_univ j) hj)
    exact NatIso.isIso_of_isIso_app _
  exact Functor.LeftExtension.isPointwiseLeftKanExtensionEquivOfIso
    (StructuredArrow.isoMk (asIso φ.right) (StructuredArrow.w φ)) h₀

end FoamCat
