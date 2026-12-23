import Canon.HigherFusion.Ribbon.Proofs.RaisedCells
import Canon.HigherFusion.Ribbon.Proofs.TurnLift
import Canon.HigherFusion.Ribbon.Proofs.TurnSplitStep
import Canon.Lemmas.HigherFusion.Ribbon.Delooping.GridSplitting

/-!
# Morphisms of sections from cells with one gap

A morphism between two sections with values in the grids of a braided category is determined by
its components on the cells with one gap.  A natural family of such components is that of a
morphism as soon as, at the cells over a point with one height, some morphism of values agrees with
the family along every operator from a cell with one gap.

## Main definitions

* `HigherFusion.PseudoSection.carry`: a morphism of values carried along an arrow.
* `HigherFusion.GapFamily φ ψ`: the natural families on the cells with one gap.
* `HigherFusion.GapFamily.Extends`: a morphism of values agrees with the family.

## Main results

* `HigherFusion.GapFamily.exists_of_keepsSquares`, `HigherFusion.GapFamily.existsUnique_hom`.
* `HigherFusion.GapFamily.Extends.exists_lower`: extensions descend along split steps.
-/

universe w v u

open CategoryTheory MonoidalCategory Opposite HigherBord HigherCat

noncomputable section

namespace HigherFusion

namespace PseudoSection

variable {D : Type} [SmallCategory D] {P : D ⥤ Type w} {K : D ⥤ Cat.{v, u}}
  (φ ψ : PseudoSection P K)

/-- A morphism between the values of two sections at an element, carried along an arrow. -/
def carry {d d' : D} (f : d ⟶ d') {x : P.obj d} (T : φ.obj x ⟶ ψ.obj x) :
    φ.obj (P.map f x) ⟶ ψ.obj (P.map f x) :=
  (φ.iso f x).inv ≫ (K.map f).toFunctor.map T ≫ (ψ.iso f x).hom

variable {φ ψ}

/-- The isomorphism along the arrow goes to the one of the second section. -/
theorem iso_comp_carry {d d' : D} (f : d ⟶ d') {x : P.obj d} (T : φ.obj x ⟶ ψ.obj x) :
    (φ.iso f x).hom ≫ φ.carry ψ f T = (K.map f).toFunctor.map T ≫ (ψ.iso f x).hom :=
  (φ.iso f x).hom_inv_id_assoc _

/-- Morphisms with equal images are carried to equal morphisms, and conversely. -/
theorem carry_eq_iff {d d' : D} (f : d ⟶ d') {x : P.obj d} {T T' : φ.obj x ⟶ ψ.obj x} :
    φ.carry ψ f T = φ.carry ψ f T' ↔
      (K.map f).toFunctor.map T = (K.map f).toFunctor.map T' :=
  ⟨fun h => (cancel_mono (ψ.iso f x).hom).1 ((cancel_epi (φ.iso f x).inv).1 h),
    fun h => by rw [carry, carry, h]⟩

/-- Carrying at equal elements, along equal arrows, gives conjugates. -/
theorem carry_congr {d d' : D} {f f' : d ⟶ d'} (hf : f = f') {x x' : P.obj d} (hx : x = x')
    {T : φ.obj x ⟶ ψ.obj x} {T' : φ.obj x' ⟶ ψ.obj x'} (hT : Conjugate T T') :
    Conjugate (φ.carry ψ f T) (φ.carry ψ f' T') := by
  subst hf hx
  exact Conjugate.of_eq (congrArg _ hT.eq)

/-- The isomorphism along a composite, up to the equality of the ends. -/
theorem iso_comp_conjugate (φ : PseudoSection P K) {d d' d'' : D} (f : d ⟶ d') (g : d' ⟶ d'')
    (x : P.obj d) : Conjugate (φ.iso (f ≫ g) x).hom
      ((K.map g).toFunctor.map (φ.iso f x).hom ≫ (φ.iso g (P.map f x)).hom) := by
  rw [φ.iso_comp]
  exact ⟨_, _, by rw [Category.assoc]⟩

/-- Carrying along a composite is carrying twice. -/
theorem carry_comp {d d' d'' : D} (f : d ⟶ d') (g : d' ⟶ d'') {x : P.obj d}
    (T : φ.obj x ⟶ ψ.obj x) :
    Conjugate (φ.carry ψ (f ≫ g) T) (φ.carry ψ g (φ.carry ψ f T)) := by
  refine Conjugate.cancel_iso_left (φ.iso (f ≫ g) x) (φ.iso_comp_conjugate f g x) ?_
  rw [iso_comp_carry, Category.assoc, iso_comp_carry, ← Functor.map_comp_assoc, iso_comp_carry,
    (K.map g).toFunctor.map_comp, Category.assoc]
  exact Conjugate.comp ⟨_, _, Functor.congr_hom (congrArg Cat.Hom.toFunctor (K.map_comp f g)) T⟩
    (ψ.iso_comp_conjugate f g x)

/-- Carrying along an identity changes nothing. -/
theorem carry_id {d : D} {x : P.obj d} (T : φ.obj x ⟶ ψ.obj x) :
    Conjugate (φ.carry ψ (𝟙 d) T) T := by
  have hiso : ∀ χ : PseudoSection P K, Conjugate (χ.iso (𝟙 d) x).hom (𝟙 (χ.obj x)) := fun χ => by
    rw [χ.iso_id]
    exact ⟨by simp, by simp, by simp⟩
  refine Conjugate.cancel_iso_left (φ.iso (𝟙 d) x) (hiso φ) ?_
  rw [iso_comp_carry]
  exact (Conjugate.comp ⟨_, _, Functor.congr_hom (congrArg Cat.Hom.toFunctor (K.map_id d)) T⟩
    (hiso ψ)).trans (Conjugate.of_eq ((Category.comp_id _).trans (Category.id_comp _).symm))

/-- Around a commutative square of arrows the carried morphisms agree. -/
theorem carry_square {d d₁ d₂ d' : D} {f : d ⟶ d₁} {g : d₁ ⟶ d'} {f' : d ⟶ d₂} {g' : d₂ ⟶ d'}
    (h : f ≫ g = f' ≫ g') {x : P.obj d} (T : φ.obj x ⟶ ψ.obj x) :
    Conjugate (φ.carry ψ g (φ.carry ψ f T)) (φ.carry ψ g' (φ.carry ψ f' T)) :=
  (carry_comp f g T).symm.trans ((carry_congr h rfl (Conjugate.refl T)).trans (carry_comp f' g' T))

/-- The components of a morphism are carried to its components. -/
theorem carry_app (F : φ ⟶ ψ) {d d' : D} (f : d ⟶ d') (x : P.obj d) :
    φ.carry ψ f (Hom.app F x) = Hom.app F (P.map f x) :=
  (cancel_epi (φ.iso f x).hom).1 ((iso_comp_carry f _).trans (F.naturality f x).symm)

/-- Composites are carried to composites. -/
theorem carry_comp_hom {χ : PseudoSection P K} {d d' : D} (f : d ⟶ d') {x : P.obj d}
    (T : φ.obj x ⟶ ψ.obj x) (S : ψ.obj x ⟶ χ.obj x) :
    φ.carry χ f (T ≫ S) = φ.carry ψ f T ≫ ψ.carry χ f S := by
  simp [carry]

/-- Conjugate morphisms are carried to conjugates by sections with conjugate isomorphisms. -/
theorem carry_conjugate {Q : D ⥤ Type w} {φ' ψ' : PseudoSection Q K} {d d' : D} (f : d ⟶ d')
    {x : P.obj d} {x' : Q.obj d} (hφ : Conjugate (φ'.iso f x').hom (φ.iso f x).hom)
    (hψ : Conjugate (ψ'.iso f x').hom (ψ.iso f x).hom)
    {T : φ.obj x ⟶ ψ.obj x} {T' : φ'.obj x' ⟶ ψ'.obj x'} (hT : Conjugate T' T) :
    Conjugate (φ'.carry ψ' f T') (φ.carry ψ f T) := by
  refine Conjugate.cancel_iso_left (φ'.iso f x') hφ ?_
  rw [iso_comp_carry, iso_comp_carry]
  exact (Conjugate.map _ hT).comp hψ

/-- Carrying commutes with maps of the diagrams of values. -/
theorem carry_postcomp {K' : D ⥤ Cat.{v, u}} (η : K ⟶ K') {d d' : D} (f : d ⟶ d') {x : P.obj d}
    (T : φ.obj x ⟶ ψ.obj x) :
    ((postcomp η).obj φ).carry ((postcomp η).obj ψ) f ((η.app d).toFunctor.map T) =
      (η.app d').toFunctor.map (φ.carry ψ f T) := by
  change (eqToIso (map_obj_app_obj η f _) ≪≫ (η.app d').toFunctor.mapIso (φ.iso f x)).inv ≫
    (K'.map f).toFunctor.map ((η.app d).toFunctor.map T) ≫
      (eqToIso (map_obj_app_obj η f _) ≪≫ (η.app d').toFunctor.mapIso (ψ.iso f x)).hom = _
  rw [map_map_app_map]
  simp [carry]

end PseudoSection

variable {E : Type} [SmallCategory E] [MonoidalCategory E] [BraidedCategory E]
  {P : BoxCellᵒᵖ ⥤ Type}

/-- A family of morphisms between the values of two sections at the elements over cells with one
gap, natural in the operators that are the identity on the indices of the first two directions. -/
structure GapFamily (φ ψ : PseudoSection P (cellGroupoids E)) where
  /-- The morphism at an element. -/
  app : ∀ {c : BoxCell} (_ : HasOneGap c) (y : P.obj (op c)), φ.obj y ⟶ ψ.obj y
  /-- It is carried to the morphism at the restricted element. -/
  carry_app : ∀ {c c' : BoxCell} (hc : HasOneGap c) (hc' : HasOneGap c') (v : c' ⟶ c)
    (_ : ∀ i : Fin 3, i ≠ 2 → ∀ j, (v.1.2 i j : ℕ) = j) (y : P.obj (op c)),
      φ.carry ψ v.op (app hc y) = app hc' (P.map v.op y)

namespace GapFamily

variable {φ ψ : PseudoSection P (cellGroupoids E)} (C : GapFamily φ ψ) {e : BoxCell}

/-- A morphism of values agrees with the family along every operator from a cell with one gap and
one height. -/
def Extends {x : P.obj (op e)} (T : φ.obj x ⟶ ψ.obj x) : Prop :=
  ∀ ⦃c : BoxCell⦄ (hc : c.cell.len = ![1, 1, 0]) (u : c ⟶ e),
    φ.carry ψ u.op T = C.app (hasOneGap_of_len hc) (P.map u.op x)

/-- The morphisms of the family at equal elements. -/
theorem app_congr {c : BoxCell} (hc : HasOneGap c) {y y' : P.obj (op c)} (h : y = y') :
    Conjugate (C.app hc y) (C.app hc y') := by
  subst h
  exact Conjugate.refl _

/-- Along a composite a morphism agrees with the family when the carried one does. -/
theorem carry_eq_app_comp_iff {c e' : BoxCell} (hc : HasOneGap c) (u : c ⟶ e') (w : e' ⟶ e)
    {x : P.obj (op e)} {T : φ.obj x ⟶ ψ.obj x} :
    φ.carry ψ (u ≫ w).op T = C.app hc (P.map (u ≫ w).op x) ↔
      φ.carry ψ u.op (φ.carry ψ w.op T) = C.app hc (P.map u.op (P.map w.op x)) := by
  have h := PseudoSection.carry_comp w.op u.op T
  have h' := C.app_congr hc (P.map_comp_apply w.op u.op x)
  exact ⟨fun ha => Conjugate.eq (h.symm.trans ((Conjugate.of_eq ha).trans h')),
    fun hb => Conjugate.eq (h.trans ((Conjugate.of_eq hb).trans h'.symm))⟩

variable {C}

/-- Morphisms of values that agree along the operators round the unit squares are equal. -/
theorem carry_ext {x : P.obj (op e)} {T T' : φ.obj x ⟶ ψ.obj x}
    (h : ∀ ⦃c : BoxCell⦄, c.cell.len = ![1, 1, 0] → ∀ u : c ⟶ e, KeepsSquares u →
      φ.carry ψ u.op T = φ.carry ψ u.op T') : T = T' :=
  hom_ext_squarePart e fun r s t => (PseudoSection.carry_eq_iff _).1
    (h (c := (squarePart e r s t).param (OrderHom.const (Fin 1) (0 : Fin (e.cell.dim + 1)))) rfl _
      (keepsSquares_squarePartOperator e r s t))

variable (C) in
/-- Some morphism of values agrees with the family along all operators that carry unit squares to
unit squares. -/
theorem exists_of_keepsSquares (x : P.obj (op e)) :
    ∃ T : φ.obj x ⟶ ψ.obj x, ∀ ⦃c : BoxCell⦄ (hc : HasOneGap c) (u : c ⟶ e), KeepsSquares u →
      φ.carry ψ u.op T = C.app hc (P.map u.op x) := by
  obtain ⟨T, hT⟩ := exists_map_gapPartOperator (z := φ.obj x) (z' := ψ.obj x) fun r s =>
    (φ.iso (gapPartOperator e r s).op x).hom ≫
      C.app (hasOneGap_gapPart e r s) (P.map (gapPartOperator e r s).op x) ≫
        (ψ.iso (gapPartOperator e r s).op x).inv
  refine ⟨T, fun c hc u hu => ?_⟩
  obtain ⟨r, s, v, hv, rfl⟩ := exists_toGapPart hc hu
  rw [C.carry_eq_app_comp_iff]
  have h : φ.carry ψ (gapPartOperator e r s).op T =
      C.app (hasOneGap_gapPart e r s) (P.map (gapPartOperator e r s).op x) := by
    rw [PseudoSection.carry, hT r s]
    simp
  rw [h]
  exact C.carry_app _ hc v hv _

/-- **At most one morphism agrees with the family.** -/
theorem Extends.unique {x : P.obj (op e)} {T T' : φ.obj x ⟶ ψ.obj x} (h : C.Extends T)
    (h' : C.Extends T') : T = T' :=
  carry_ext fun _ hc u _ => (h hc u).trans (h' hc u).symm

/-- **Extensions descend along split steps**: from the upper height of a cell with two heights to
the lower one. -/
theorem Extends.exists_lower {B : ℝ} (h : ∀ s, (e.cell.I 2).b 0 s < B) (hl : e.cell.len 2 = 0)
    {x : P.obj (op (e.withUpper B h))}
    (hmono : ∀ ⦃t t'⦄ (l : t ⟶ t'), IsSplitMono ((ψ.obj x).of.map l))
    {T : φ.obj (P.map (e.upperOperator B h).op x) ⟶ ψ.obj (P.map (e.upperOperator B h).op x)}
    (hT : C.Extends T) :
    ∃ T' : φ.obj (P.map (e.lowerOperator B h hl).op x) ⟶
      ψ.obj (P.map (e.lowerOperator B h hl).op x), C.Extends T' := by
  obtain ⟨S, hS⟩ := C.exists_of_keepsSquares x
  have hup : φ.carry ψ (e.upperOperator B h).op S = T := carry_ext fun c hc u hu =>
    ((C.carry_eq_app_comp_iff (hasOneGap_of_len hc) u (e.upperOperator B h)).1
      (hS (hasOneGap_of_len hc) (u ≫ e.upperOperator B h)
        (hu.comp (keepsSquares_of_index (BoxCell.index_upperOperator h))))).trans (hT hc u).symm
  refine ⟨φ.carry ψ (e.lowerOperator B h hl).op S, fun c hc u => ?_⟩
  have hcl : c.cell.len 2 = 0 := congrFun hc 2
  have hcB := BoxCell.forall_lt_of_hom hl h u
  let u₂ : c.withUpper B hcB ⟶ e.withUpper B h := BoxCell.withUpperMap u hcB hl
  have hc2 : HasOneGap (c.withUpper B hcB) := fun i hi => by
    fin_cases i
    exacts [congrFun hc 0, congrFun hc 1, absurd rfl hi]
  have hc1 : (c.upper B).cell.len = ![1, 1, 0] := funext fun i => by
    fin_cases i
    exacts [congrFun hc 0, congrFun hc 1, rfl]
  have hop : u₂.op ≫ (c.upperOperator B hcB).op =
      (e.upperOperator B h).op ≫ (BoxCell.upperMap (B := B) u).op :=
    congrArg Quiver.Hom.op (BoxCell.upperMap_comp_upperOperator u hcB hl).symm
  have hop₀ : u₂.op ≫ (c.lowerOperator B hcB hcl).op = (e.lowerOperator B h hl).op ≫ u.op :=
    congrArg Quiver.Hom.op (BoxCell.lowerOperator_comp_withUpperMap u hcB hl hcl)
  have h1 : φ.carry ψ (c.upperOperator B hcB).op (φ.carry ψ u₂.op S) =
      C.app (hasOneGap_of_len hc1) (P.map (c.upperOperator B hcB).op (P.map u₂.op x)) :=
    Conjugate.eq ((PseudoSection.carry_square hop S).trans ((Conjugate.of_eq
      ((congrArg (φ.carry ψ _) hup).trans (hT hc1 (BoxCell.upperMap u)))).trans
        (C.app_congr _ (map_square_apply P hop x).symm)))
  have hSC : φ.carry ψ u₂.op S = C.app hc2 (P.map u₂.op x) := hom_ext_upper hcB
    (gridDiagram.isSplitMono_of_hom (ψ.iso u₂.op x).hom
      (gridDiagram.isSplitMono_map (BoxCell.toIndex.map u₂).op hmono))
    ((PseudoSection.carry_eq_iff _).1 (h1.trans (C.carry_app hc2 (hasOneGap_of_len hc1) _
      (BoxCell.index_upperOperator hcB) _).symm))
  exact Conjugate.eq ((PseudoSection.carry_square hop₀ S).symm.trans ((Conjugate.of_eq
    ((congrArg (φ.carry ψ _) hSC).trans (C.carry_app hc2 (hasOneGap_of_len hc) _
      (BoxCell.index_lowerOperator hcB hcl) _))).trans
        (C.app_congr _ (map_square_apply P hop₀ x))))

variable (C)

/-- **The family is that of exactly one morphism of sections** as soon as morphisms agree with it at
the cells over a point with one height. -/
theorem existsUnique_hom (h : ∀ ⦃d : BoxCell⦄, d.cell.dim = 0 → d.cell.len 2 = 0 →
    ∀ x : P.obj (op d), ∃ T : φ.obj x ⟶ ψ.obj x, C.Extends T) :
    ∃! F : φ ⟶ ψ, ∀ ⦃c : BoxCell⦄ (hc : HasOneGap c) (y : P.obj (op c)),
      PseudoSection.Hom.app F y = C.app hc y := by
  choose A hA using fun (e : BoxCell) (x : P.obj (op e)) => C.exists_of_keepsSquares x
  have hunique : ∀ {e : BoxCell} {x : P.obj (op e)} {T : φ.obj x ⟶ ψ.obj x}, C.Extends T →
      T = A e x := fun {e x T} hT => carry_ext fun c hc u hu =>
    (hT hc u).trans (hA e x (hasOneGap_of_len hc) u hu).symm
  have hpull : ∀ {e e' : BoxCell} (w : e' ⟶ e), KeepsSquares w → ∀ x : P.obj (op e),
      φ.carry ψ w.op (A e x) = A e' (P.map w.op x) := fun {e e'} w hw x =>
    carry_ext fun c hc u hu => ((C.carry_eq_app_comp_iff (hasOneGap_of_len hc) u w).1
      (hA e x _ (u ≫ w) (hu.comp hw))).trans (hA e' _ _ u hu).symm
  have hext : ∀ (e : BoxCell) (x : P.obj (op e)), C.Extends (A e x) := fun e x c hc u => by
    let r := restrictOperator c.cell (OrderHom.const (Fin 1) (0 : Fin (c.cell.dim + 1)))
    have hc' : HasOneGap (c.param (OrderHom.const (Fin 1) (0 : Fin (c.cell.dim + 1)))) :=
      hasOneGap_of_len hc
    have key : φ.carry ψ (r ≫ u).op (A e x) = C.app hc' (P.map (r ≫ u).op x) := by
      obtain ⟨k, t, v, hv⟩ := exists_toLevelCell (c := c.param (OrderHom.const (Fin 1)
        (0 : Fin (c.cell.dim + 1)))) rfl (congrFun hc 2) (r ≫ u)
      rw [← hv]
      refine (C.carry_eq_app_comp_iff hc' v _).2 ?_
      rw [hpull _ (keepsSquares_levelCellOperator e k t) x]
      obtain ⟨T, hT⟩ := h rfl rfl (P.map (levelCellOperator e k t).op x)
      rw [← hunique hT]
      exact hT (c := c.param (OrderHom.const (Fin 1) (0 : Fin (c.cell.dim + 1)))) hc v
    exact PseudoSection.map_injective_of_id ((gridDiagram E).map_id (op (BoxCell.toIndex.obj c)))
      ((PseudoSection.carry_eq_iff r.op).1 (((C.carry_eq_app_comp_iff hc' r u).1 key).trans
        (C.carry_app (hasOneGap_of_len hc) hc' r (fun _ _ _ => rfl) _).symm))
  have hgap : ∀ ⦃c : BoxCell⦄ (hc : HasOneGap c) (y : P.obj (op c)), A c y = C.app hc y :=
    fun c hc y => Conjugate.eq ((PseudoSection.carry_id _).symm.trans ((Conjugate.of_eq
      (hA c y hc (𝟙 c) (keepsSquares_of_index fun _ _ _ => rfl))).trans
        (C.app_congr hc (P.map_id_apply _ y))))
  refine ⟨{ app := fun {d} x => A d.unop x, naturality := fun {d d'} f x => ?_ },
    fun c hc y => hgap hc y, fun F hF => ?_⟩
  · have hf : φ.carry ψ f (A d.unop x) = A d'.unop (P.map f x) := hunique fun c hc u =>
      (C.carry_eq_app_comp_iff (hasOneGap_of_len hc) u f.unop).1 (hext d.unop x hc (u ≫ f.unop))
    exact (congrArg ((φ.iso f x).hom ≫ ·) hf.symm).trans (PseudoSection.iso_comp_carry f _)
  · refine PseudoSection.hom_ext fun {d} x => hunique fun c hc u => ?_
    exact (PseudoSection.carry_app F u.op x).trans (hF (hasOneGap_of_len hc) _)

end GapFamily

end HigherFusion

end
