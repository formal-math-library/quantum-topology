import Canon.Lemmas.FurtherProofs.CatC.Proofs.FoldMembers
import Canon.Lemmas.FurtherProofs.CatC.Proofs.ScalarAction

/-!
# Products of 1-morphisms out of the unit are linear in each factor

Every object of a bicategory of 2-vector spaces is a retract of the unit. So products of
1-morphisms out of the unit are retracts of composites with endomorphisms of the unit, and
composition is linear.

## Main results

* `FurtherProofs.CatC.IsFold.exists_retract`: objects over families of 2-vector spaces are
  retracts of the unit.
* `FurtherProofs.CatC.IsFold.exists_linear`: the product of the members of a family of
  1-morphisms out of the unit is linear in each.
-/

open CategoryTheory Bicategory

namespace FurtherProofs.CatC

section Retract

variable {C D : Type*} [Category* C] [Category* D]

/-- A fully faithful functor reflects retracts. -/
noncomputable def retractOfMap (F : C ⥤ D) [F.Full] [F.Faithful] {x y : C}
    (r : Retract (F.obj x) (F.obj y)) : Retract x y where
  i := F.preimage r.i
  r := F.preimage r.r
  retract := F.map_injective (by simp)

/-- A retract of a linear functor is linear. -/
theorem exists_linear_of_retract [Preadditive C] [Linear ℂ C] [Preadditive D] [Linear ℂ D]
    {F G : C ⥤ D} (r : Retract F G) [G.Additive] [G.Linear ℂ] : ∃ _ : F.Additive, F.Linear ℂ := by
  have h : ∀ {x y : C} (f : x ⟶ y), F.map f = r.i.app x ≫ G.map f ≫ r.r.app y := fun f => by
    rw [r.r.naturality, ← NatTrans.comp_app_assoc, r.retract, NatTrans.id_app, Category.id_comp]
  exact ⟨⟨fun {x y f g} => by
    rw [h, h, h, G.map_add, Preadditive.add_comp, Preadditive.comp_add]⟩, ⟨fun f z => by
    rw [h, h, G.map_smul, Linear.smul_comp, Linear.comp_smul]⟩⟩

universe w v u

variable {B : Type u} [Bicategory.{w, v} B]

/-- If `𝟙 a` is a retract of `f`, then the morphisms to `a` are retracts of their composites with
`f`. -/
def retractPostcomp (e : B) {a : B} {f : a ⟶ a} (r : Retract (𝟙 a) f) :
    Retract (𝟭 (e ⟶ a)) (postcomp e f) where
  i :=
    { app := fun u => (ρ_ u).inv ≫ u ◁ r.i
      naturality := fun u v φ => by
        change φ ≫ (ρ_ v).inv ≫ v ◁ r.i = ((ρ_ u).inv ≫ u ◁ r.i) ≫ φ ▷ f
        rw [rightUnitor_inv_naturality_assoc, ← whisker_exchange, Category.assoc] }
  r :=
    { app := fun u => u ◁ r.r ≫ (ρ_ u).hom
      naturality := fun u v φ => by
        change φ ▷ f ≫ v ◁ r.r ≫ (ρ_ v).hom = (u ◁ r.r ≫ (ρ_ u).hom) ≫ φ
        rw [← whisker_exchange_assoc, rightUnitor_naturality, Category.assoc] }
  retract := by
    ext u
    change ((ρ_ u).inv ≫ u ◁ r.i) ≫ u ◁ r.r ≫ (ρ_ u).hom = 𝟙 u
    rw [Category.assoc, ← whiskerLeft_comp_assoc, r.retract]
    simp

end Retract

namespace IsFold

variable {B C : Type} [Bicategory.{0, 0} B] [Bicategory.{0, 0} C] {e : B} {e' : C}
  [Preadditive (e' ⟶ e')] [Linear ℂ (e' ⟶ e')] {ι : Type} {S : Set ι} {R : ι → B → C → Prop}
  {P : ∀ j, HomFunctor B C (R j)} {T : B → C → Prop} {G : HomFunctor B C T}

/-- Objects over families of 2-vector spaces are retracts of the unit. -/
theorem exists_retract (h : IsFold e e' S P G) (hC : IsTwoVect e') {y : B} {y₁ : ι → C}
    (hy : ∀ j, R j y (y₁ j)) : ∃ (i : e ⟶ y) (p : y ⟶ e), Nonempty (Retract (𝟙 y) (p ≫ i)) := by
  choose i p r using fun j => hC.exists_retract (y₁ j)
  obtain ⟨i', hi⟩ := h.exists_iso h.unit hy i
  obtain ⟨p', hp⟩ := h.exists_iso hy h.unit p
  refine ⟨i', p', ?_⟩
  have := h.isEquivalence hy hy
  let k j : Retract (((P j).functor (hy j) (hy j)).obj (𝟙 y))
      (((P j).functor (hy j) (hy j)).obj (p' ≫ i')) :=
    (((Retract.ofIso ((P j).idIso (hy j))).trans (r j).some).trans (.ofIso
      (whiskerRightIso (hp j).some.symm _ ≪≫ whiskerLeftIso _ (hi j).some.symm))).trans
        (.ofIso ((P j).compIso (hy j) (h.unit j) (hy j) p' i'))
  exact ⟨retractOfMap (Functor.pi' fun j => (P j).functor (hy j) (hy j))
    ⟨fun j => (k j).i, fun j => (k j).r, funext fun j => (k j).retract⟩⟩

/-- **The product of the members** of a family of 1-morphisms out of the unit is linear in each. -/
theorem exists_linear (h : IsFold e e' S P G) (hC : IsTwoVect e') {y : B} {y₁ : ι → C} {y' : C}
    (hy : ∀ j, R j y (y₁ j)) (hy' : T y y') [∀ j, Preadditive (e' ⟶ y₁ j)]
    [∀ j, Linear ℂ (e' ⟶ y₁ j)] [Preadditive (e' ⟶ y')] [Linear ℂ (e' ⟶ y')]
    (hs : ∀ j (u : e' ⟶ y₁ j) (z : ℂ), z • 𝟙 u = scalar u z)
    (hs' : ∀ (u : e' ⟶ y') (z : ℂ), z • 𝟙 u = scalar u z) {j : ι} (hj : j ∈ S) {X : Type}
    [SmallCategory X] [Preadditive X] [Linear ℂ X] (Φ : X ⥤ (e ⟶ y))
    (hΦ : ∃ _ : (Φ ⋙ (P j).functor (h.unit j) (hy j)).Additive,
      (Φ ⋙ (P j).functor (h.unit j) (hy j)).Linear ℂ)
    (hΦ' : ∀ i ≠ j, ∃ c, Nonempty (Φ ⋙ (P i).functor (h.unit i) (hy i) ≅
      (Functor.const X).obj c)) :
    ∃ _ : (Φ ⋙ G.functor h.fold_unit hy').Additive, (Φ ⋙ G.functor h.fold_unit hy').Linear ℂ := by
  classical
  obtain ⟨i, p, ⟨r⟩⟩ := h.exists_retract hC hy
  obtain ⟨I, ⟨I₁⟩, I₂, ⟨I₃⟩⟩ := h.exists_slot j hj
  choose c hc using hΦ'
  obtain ⟨v, hv⟩ := h.exists_iso h.unit h.unit fun i => if hi : i = j then 𝟙 e' else
    c i hi ≫ ((P i).functor (hy i) (h.unit i)).obj p
  let H := (Φ ⋙ (P j).functor (h.unit j) (hy j)) ⋙
    postcomp e' (((P j).functor (hy j) (h.unit j)).obj p)
  -- the composites with `p` are those of the member at `j` with a fixed endomorphism
  obtain ⟨k⟩ : Nonempty (Φ ⋙ postcomp e p ≅ H ⋙ I ⋙ postcomp e v) := by
    refine h.nonempty_iso h.unit h.unit fun i => ?_
    have k₁ : (Φ ⋙ postcomp e p) ⋙ (P i).functor (h.unit i) (h.unit i) ≅
        (Φ ⋙ (P i).functor (h.unit i) (hy i)) ⋙
          postcomp e' (((P i).functor (hy i) (h.unit i)).obj p) :=
      Functor.isoWhiskerLeft Φ ((P i).postcompIso (h.unit i) (hy i) (h.unit i) p).symm
    have k₂ : (H ⋙ I ⋙ postcomp e v) ⋙ (P i).functor (h.unit i) (h.unit i) ≅
        H ⋙ (I ⋙ (P i).functor (h.unit i) (h.unit i)) ⋙
          postcomp e' (((P i).functor (h.unit i) (h.unit i)).obj v) :=
      Functor.isoWhiskerLeft (H ⋙ I) ((P i).postcompIso (h.unit i) (h.unit i) (h.unit i) v).symm
    obtain ⟨k₃⟩ := hv i
    by_cases hi : i = j
    · subst hi
      rw [dif_pos rfl] at k₃
      exact ⟨k₁ ≪≫ (k₂ ≪≫ Functor.isoWhiskerLeft H (NatIso.hcomp I₁
        ((postcomposing e' _ _).mapIso k₃ ≪≫ rightUnitorNatIso _ _))).symm⟩
    · rw [dif_neg hi] at k₃
      exact ⟨k₁ ≪≫ Functor.isoWhiskerRight (hc i hi).some _ ≪≫ Functor.constComp _ _ _ ≪≫
        (k₂ ≪≫ Functor.isoWhiskerLeft H (Functor.isoWhiskerRight (I₂ i hi).some _ ≪≫
          Functor.constComp _ _ _) ≪≫ (Functor.const X).mapIso (λ_ _ ≪≫ k₃)).symm⟩
  obtain ⟨_, _⟩ := hΦ
  obtain ⟨_, _⟩ := hC.exists_linear_postcomp (hs j) hC.smul_id
    (((P j).functor (hy j) (h.unit j)).obj p)
  obtain ⟨_, _⟩ := hC.exists_linear_postcomp hC.smul_id hC.smul_id
    ((G.functor h.fold_unit h.fold_unit).obj v)
  obtain ⟨_, _⟩ := hC.exists_linear_postcomp hC.smul_id hs' ((G.functor h.fold_unit hy').obj i)
  -- so the product is a retract of composites with fixed morphisms
  let K := postcomp e' ((G.functor h.fold_unit hy').obj i)
  have k₁ : (Φ ⋙ postcomp e (p ≫ i)) ⋙ G.functor h.fold_unit hy' ≅
      ((Φ ⋙ postcomp e p) ⋙ G.functor h.fold_unit h.fold_unit) ⋙ K :=
    Functor.isoWhiskerRight (Functor.isoWhiskerLeft Φ (associatorNatIsoLeft e p i).symm) _ ≪≫
      Functor.isoWhiskerLeft (Φ ⋙ postcomp e p) (G.postcompIso h.fold_unit h.fold_unit hy' i).symm
  have k₂ : (H ⋙ I ⋙ postcomp e v) ⋙ G.functor h.fold_unit h.fold_unit ≅
      H ⋙ postcomp e' ((G.functor h.fold_unit h.fold_unit).obj v) :=
    Functor.isoWhiskerLeft (H ⋙ I)
      (G.postcompIso h.fold_unit h.fold_unit h.fold_unit v).symm ≪≫
        Functor.isoWhiskerLeft H (Functor.isoWhiskerRight I₃ _)
  exact exists_linear_of_retract (((retractPostcomp e r).map ((Functor.whiskeringLeft _ _ _).obj Φ ⋙
    (Functor.whiskeringRight _ _ _).obj (G.functor h.fold_unit hy'))).trans
      (.ofIso (k₁ ≪≫ Functor.isoWhiskerRight (Functor.isoWhiskerRight k _ ≪≫ k₂) K)))

end IsFold

end FurtherProofs.CatC
