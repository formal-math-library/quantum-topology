/-
Linear Gray categories that are related by a map of families.
-/
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Frames.MapLifts

/-!
# The relation of a map of 2-categories with an action

A map of families that is fully faithful on 2-morphisms relates classes of strict 2-functors.

## Main definitions

* `ActedFamily.Map.relation F P' P`: the relation between two classes of strict 2-functors.
-/

universe w u

open CategoryTheory Bicategory HigherFusion

namespace FurtherProofs.MultifusionClassification

open Cells

namespace ActedFamily.Map

variable {k : Type w} [Field k] {ι κ : Type} {S S' : Type u} [Quiver.{u} S] [Quiver.{u} S']
  {M : ActedFamily.{w, u} k ι S} {M' : ActedFamily.{w, u} k κ S'} {f : κ → ι} {σ : S ⥤q S'}
  {F : Map M M' f σ} {i j l : κ}

section

variable {U' V' W' : M'.Fun i j} {U V W : M.Fun (f i) (f j)} (hU : F.FunOver U' U)
  (hV : F.FunOver V' V) (hW : F.FunOver W' W) {T₁' T₂' T₃' : Trans U' V'} {T₁ T₂ T₃ : Trans U V}
  (h₁ : F.TransOver T₁' T₁) (h₂ : F.TransOver T₂' T₂)

include hU hV h₁ h₂ in
/-- Modifications correspond if their components do. -/
theorem modificationOver_iff {Γ' : T₁' ⟶ T₂'} {Γ : T₁ ⟶ T₂} : F.ModificationOver Γ' Γ ↔
    ∀ x, component Γ' (F.obj x) ≍ ((F.fn i).map _ _).map (component Γ x) :=
  forall_congr' fun x => ⟨fun h => heq_of_cell (hU.obj x) (hV.obj x) (h₁.app x) (h₂.app x) h,
    fun h => cell_heq (hU.obj x) (hV.obj x) (h₁.app x) (h₂.app x) h⟩

include hU hV h₁ h₂ in
/-- Sums correspond. -/
theorem ModificationOver.add {Γ' Δ' : T₁' ⟶ T₂'} {Γ Δ : T₁ ⟶ T₂} (h : F.ModificationOver Γ' Γ)
    (h' : F.ModificationOver Δ' Δ) : F.ModificationOver (Γ' + Δ') (Γ + Δ) := by
  rw [modificationOver_iff hU hV h₁ h₂] at h h' ⊢
  intro x
  have := ((F.fn i).linear (U.obj x) (V.obj x)).1
  exact (heq_add (hU.obj x) (hV.obj x) (h₁.app x) (h₂.app x) (h x) (h' x)).trans
    (heq_of_eq (((F.fn i).map _ _).map_add (f := component Γ x) (g := component Δ x)).symm)

include hU hV h₁ h₂ in
/-- Multiples correspond. -/
theorem ModificationOver.smul (c : k) {Γ' : T₁' ⟶ T₂'} {Γ : T₁ ⟶ T₂}
    (h : F.ModificationOver Γ' Γ) : F.ModificationOver (c • Γ') (c • Γ) := by
  rw [modificationOver_iff hU hV h₁ h₂] at h ⊢
  intro x
  have := ((F.fn i).linear (U.obj x) (V.obj x)).1
  have := ((F.fn i).linear (U.obj x) (V.obj x)).2
  exact (heq_smul (hU.obj x) (hV.obj x) (h₁.app x) (h₂.app x) c (h x)).trans
    (heq_of_eq (((F.fn i).map _ _).map_smul c (component Γ x)).symm)

/-- Identities correspond. -/
theorem modificationOver_id (T' : Trans U' V') (T : Trans U V) :
    F.ModificationOver (𝟙 T') (𝟙 T) := fun x =>
  (cell_id (T'.app (F.obj x))).trans ((map_one (mapFun (F.fn i))).symm.trans
    (congrArg _ (cell_id (T.app x)).symm))

/-- Composites correspond. -/
theorem ModificationOver.comp {Γ' : T₁' ⟶ T₂'} {Γ : T₁ ⟶ T₂} {Δ' : T₂' ⟶ T₃'} {Δ : T₂ ⟶ T₃}
    (h : F.ModificationOver Γ' Γ) (h' : F.ModificationOver Δ' Δ) :
    F.ModificationOver (Γ' ≫ Δ') (Γ ≫ Δ) := fun x =>
  (cell_comp (component Γ' _) (component Δ' _)).trans ((congrArg₂ (· * ·) (h x) (h' x)).trans
    ((map_mul _ _ _).symm.trans (congrArg _ (cell_comp (component Γ x) (component Δ x)).symm)))

include hU hV in
/-- Whiskerings on the left correspond. -/
theorem ModificationOver.whiskerLeft {T' : Trans U' V'} {T : Trans U V} (hT : F.TransOver T' T)
    {S₁' S₂' : Trans V' W'} {S₁ S₂ : Trans V W} {Γ' : S₁' ⟶ S₂'} {Γ : S₁ ⟶ S₂}
    (h : F.ModificationOver Γ' Γ) :
    F.ModificationOver (ActedFamily.whiskerLeft T' Γ') (ActedFamily.whiskerLeft T Γ) := fun x => by
  refine (left_cell _ _).symm.trans (Eq.trans ?_
    (congrArg (mapFun (F.fn i)) (left_cell (T.app x) (component Γ x))))
  rw [mapFun_left, h x]
  exact DFunLike.congr_fun (left_heq (hU.obj x) (hV.obj x) (hT.app x)) _

include hV hW in
/-- Whiskerings on the right correspond. -/
theorem ModificationOver.whiskerRight {Γ' : T₁' ⟶ T₂'} {Γ : T₁ ⟶ T₂}
    (h : F.ModificationOver Γ' Γ) {T' : Trans V' W'} {T : Trans V W} (hT : F.TransOver T' T) :
    F.ModificationOver (ActedFamily.whiskerRight Γ' T') (ActedFamily.whiskerRight Γ T) :=
  fun x => by
    refine (right_cell _ _).symm.trans (Eq.trans ?_
      (congrArg (mapFun (F.fn i)) (right_cell (T.app x) (component Γ x))))
    rw [mapFun_right, h x]
    exact DFunLike.congr_fun (right_heq (hV.obj x) (hW.obj x) (hT.app x)) _

/-- Images under 2-functors correspond. -/
theorem ModificationOver.under {U₀' : M'.Fun l i} {U₀ : M.Fun (f l) (f i)} (h₀ : F.FunOver U₀' U₀)
    {Γ' : T₁' ⟶ T₂'} {Γ : T₁ ⟶ T₂} (h : F.ModificationOver Γ' Γ) :
    F.ModificationOver (mapUnder U₀' Γ') (mapUnder U₀ Γ) := fun x =>
  (congrArg (mapFun U₀'.fn) (h x)).trans (h₀.mapFun _)

/-- Restrictions along 2-functors correspond. -/
theorem ModificationOver.after {U₀' : M'.Fun j l} {U₀ : M.Fun (f j) (f l)} (h₀ : F.FunOver U₀' U₀)
    {Γ' : T₁' ⟶ T₂'} {Γ : T₁ ⟶ T₂} (h : F.ModificationOver Γ' Γ) :
    F.ModificationOver (mapAfter Γ' U₀') (mapAfter Γ U₀) := fun x =>
  (cell_component_congr Γ' (h₀.obj x)).trans (h _)

end

/-- Interchanges correspond. -/
theorem modificationOver_cross {U' V' : M'.Fun i j} {U V : M.Fun (f i) (f j)}
    {U₁' V₁' : M'.Fun j l} {U₁ V₁ : M.Fun (f j) (f l)} (h₁ : F.FunOver U₁' U₁)
    (h₁' : F.FunOver V₁' V₁) {T' : Trans U' V'} {T : Trans U V} {T₁' : Trans U₁' V₁'}
    {T₁ : Trans U₁ V₁} (h : F.TransOver T' T) (h' : F.TransOver T₁' T₁) :
    F.ModificationOver (Trans.cross T' T₁').hom (Trans.cross T T₁).hom := fun x =>
  (T'.cell_nat_heq (h₁.obj x) (h₁'.obj x) (h'.app x)).trans (h.nat _)

variable (F) in
/-- **The relation** between two classes of strict 2-functors. -/
def relation (P' : M'.FunctorClass) (P : M.FunctorClass)
    (hF : ∀ i x y, ((F.fn i).map x y).Full) (hF' : ∀ i x y, ((F.fn i).map x y).Faithful) :
    GrayRelation P'.gray (P.gray.reindex f) where
  P := F.predicates P' P
  unit i := funOver_id i
  tensor a b := a.mem.comp b.mem
  one_id a := transOver_id a.mem
  one_comp {_ _ a b c} f g := f.mem.comp a.mem b.mem c.mem g.mem
  one_left a b c f := f.mem.under a.mem b.mem c.mem
  one_right a _ _ f := f.mem.after a.mem
  exists_two {_ _ a b} f g θ := exists_modificationOver a.mem b.mem (hF _) (hF' _) f.mem g.mem θ
  eq_of_two h h' := h.eq (hF' _) h'
  two_add {_ _ a b f g} _ _ _ _ h h' := h.add a.mem b.mem f.mem g.mem h'
  two_smul {_ _ a b f g} c _ _ h := h.smul a.mem b.mem f.mem g.mem c
  two_id f := modificationOver_id f.fst f.snd
  two_comp h h' := h.comp h'
  two_whiskerLeft {_ _ a b _} f _ _ _ _ h := h.whiskerLeft a.mem b.mem f.mem
  two_whiskerRight {_ _ _ b c} _ _ _ _ h g := h.whiskerRight b.mem c.mem g.mem
  two_left a _ _ _ _ _ _ h := h.under a.mem
  two_right a _ _ _ _ _ _ h := h.after a.mem
  two_interchange {_ _ _ _ _ b b'} f g := modificationOver_cross b.mem b'.mem f.mem g.mem

end ActedFamily.Map

end FurtherProofs.MultifusionClassification
