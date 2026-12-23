import Canon.Lemmas.InfinityCat.NFinOperad
import Canon.Lemmas.LanglandsTheory.FactorisationOperad.ColouredOperad

/-!
# The coloured operad of Hecke actions

The colours are those of the factorisation operad, a scalar colour and a module colour for each
number of labels.  In an operation a module behaves as a colour of Hecke kind with one label, which
comes before all others, and a scalar as a colour of base kind; the labels of the inputs of a module
also go to the labels of the module.

## Main definitions

* `LanglandsTheory.HeckeActions.Colour`: the colours.
* `LanglandsTheory.HeckeActions.colouredOperad`: the coloured operad.
-/

universe w

open CategoryTheory InfinityCat LanglandsStatement
open ColoredOperad.Tensor (fiber)

namespace LanglandsTheory.HeckeActions

/-- The colours of the operad of Hecke actions: those of the factorisation operad, the scalar colour
and a module colour for each number of labels. -/
inductive Colour : Type w
  /-- A colour of the factorisation operad. -/
  | point (c : FactorisationColour.{w})
  /-- The scalar colour. -/
  | scalar
  /-- The module colour with `m` labels. -/
  | module (m : ℕ)

namespace Colour

/-- The number of labels of a colour. -/
def size : Colour.{w} → ℕ
  | point c => c.size + 1
  | scalar => 0
  | module m => m

/-- The labels of a colour. -/
abbrev Label (c : Colour.{w}) : Type := Fin c.size

/-- The colour of the factorisation operad in whose place a colour stands in an operation. -/
def shape : Colour.{w} → FactorisationColour.{w}
  | point c => c
  | scalar => .whole 0 false
  | module _ => .whole 0 true

/-- The labels of a colour as labels of its shape; those of a module are not told apart. -/
def toShape : (c : Colour.{w}) → c.Label → c.shape.Label
  | point _ => id
  | scalar => fun l => Fin.elim0 l
  | module _ => fun _ => (0 : Fin 1)

/-- Whether a colour belongs to the factorisation operad, is the scalar colour, or, if nothing is
given, is a module colour. -/
def kind : Colour.{w} → Option Bool
  | point _ => some true
  | scalar => some false
  | module _ => none

lemma cluster_of_kind {c : Colour.{w}} (h : c.kind = none) (l l' : c.shape.Label) :
    c.shape.cluster l l' := by
  rcases c with c | _ | m
  · exact nomatch h
  · exact nomatch h
  · trivial

lemma isHecke_of_kind {c : Colour.{w}} (h : c.kind = none) : c.shape.isHecke = true := by
  rcases c with c | _ | m
  · exact nomatch h
  · exact nomatch h
  · rfl

end Colour

/-- An operation from a family of colours to a colour: an operation of the factorisation operad on
their shapes with maps of all labels.  Colours that are no modules only have inputs of their own
kind; a module has one module among its inputs, which comes first. -/
@[ext]
structure Operation {I : Type} (x : I → Colour.{w}) (y : Colour.{w}) where
  /-- The operation on shapes. -/
  shape : FactorisationOperad.Operation (fun i => (x i).shape) y.shape
  /-- The maps of labels. -/
  label : ∀ i, (x i).Label → y.Label
  /-- The maps of labels agree with those of shapes. -/
  toShape_label : ∀ i l, y.toShape (label i l) = shape.label i ((x i).toShape l)
  /-- The inputs of a colour that is no module are of its kind. -/
  kind_eq : y.kind ≠ none → ∀ i, (x i).kind = y.kind
  /-- Exactly one input of a module is a module. -/
  existsUnique_module : y.kind = none → ∃! i, (x i).kind = none
  /-- The module comes before the other inputs of Hecke kind. -/
  module_before : ∀ k i i', (x i).kind = none → (x i').shape.isHecke = true → i ≠ i' →
    shape.before k i i'

namespace Operation

/-- The output of an operation with a module among its inputs is a module. -/
lemma kind_of_input {I : Type} {x : I → Colour.{w}} {y : Colour.{w}} (φ : Operation x y) {i : I}
    (h : (x i).kind = none) : y.kind = none :=
  by_contra fun hy => hy ((φ.kind_eq hy i).symm.trans h)

/-- The operation with its inputs numbered in another way. -/
def relabel {I I' : Type} {x : I' → Colour.{w}} {y : Colour.{w}} (e : I ≃ I')
    (φ : Operation x y) : Operation (x ∘ e) y where
  shape := φ.shape.relabel e
  label i := φ.label (e i)
  toShape_label i := φ.toShape_label (e i)
  kind_eq h i := φ.kind_eq h (e i)
  existsUnique_module h := (e.existsUnique_congr_left (p := fun i => (x (e i)).kind = none)).2 (by
    simpa using φ.existsUnique_module h)
  module_before k i i' h h' hne := φ.module_before k (e i) (e i') h h' (e.injective.ne hne)

/-- The identity operation of a colour. -/
def id (y : Colour.{w}) : Operation (fun _ : PUnit => y) y where
  shape := .id y.shape
  label _ l := l
  toShape_label _ _ := rfl
  kind_eq _ _ := rfl
  existsUnique_module h := ⟨⟨⟩, h, fun _ _ => rfl⟩
  module_before _ _ _ _ _ h := absurd rfl h

/-- The composite of operations. -/
def comp {J : Type} {I : J → Type} {x : ∀ j, I j → Colour.{w}} {y : J → Colour.{w}}
    {z : Colour.{w}} (φ : ∀ j, Operation (x j) (y j)) (ω : Operation y z) :
    Operation (fun p : Σ j, I j => x p.1 p.2) z where
  shape := .comp (fun j => (φ j).shape) ω.shape
  label p l := ω.label p.1 ((φ p.1).label p.2 l)
  toShape_label p l :=
    (ω.toShape_label p.1 _).trans (congrArg _ ((φ p.1).toShape_label p.2 l))
  kind_eq h p :=
    have hj := ω.kind_eq h p.1
    ((φ p.1).kind_eq (hj ▸ h) p.2).trans hj
  existsUnique_module h := by
    obtain ⟨j, hj, huj⟩ := ω.existsUnique_module h
    obtain ⟨i, hi, hui⟩ := (φ j).existsUnique_module hj
    refine ⟨⟨j, i⟩, hi, fun ⟨j', i'⟩ h' => ?_⟩
    obtain rfl := huj j' ((φ j').kind_of_input h')
    rw [hui i' h']
  module_before k p q h h' hne := by
    obtain ⟨j, i⟩ := p
    obtain ⟨j', i'⟩ := q
    have hj := (φ j).kind_of_input h
    have hz := ω.kind_of_input hj
    refine ⟨⟨Colour.isHecke_of_kind h, 0, Colour.cluster_of_kind hz _ _⟩,
      ⟨h', 0, Colour.cluster_of_kind hz _ _⟩, ?_⟩
    by_cases e : j = j'
    · subst e
      exact .right _ _ ⟨0, Colour.cluster_of_kind hz _ _,
        (φ j).module_before 0 i i' h h' fun e => hne (congrArg _ e)⟩
    · exact .left _ _ (ω.module_before k j j' hj ((φ j').shape.isHecke_of_input h') e)

end Operation

/-- The coloured operad of Hecke actions. -/
def colouredOperad : ColoredOperad.{w, 0} where
  Color := Colour.{w}
  Mul _ _ x y := Operation x y
  str :=
    { relabel := fun e φ => φ.relabel e
      id := Operation.id
      comp := fun φ ω => Operation.comp φ ω
      relabel_refl := fun _ => rfl
      relabel_trans := fun _ _ _ => rfl
      id_comp := fun ω => Operation.ext
        (FactorisationOperad.colouredOperad.str.id_comp ω.shape) rfl
      comp_id := fun φ => Operation.ext
        (FactorisationOperad.colouredOperad.str.comp_id φ.shape) rfl
      comp_assoc := fun φ χ ω => Operation.ext (FactorisationOperad.colouredOperad.str.comp_assoc
        (fun k j => (φ k j).shape) (fun k => (χ k).shape) ω.shape) rfl
      comp_relabel_outer := fun e φ ω => Operation.ext
        (FactorisationOperad.colouredOperad.str.comp_relabel_outer e
          (fun j => (φ j).shape) ω.shape) rfl
      comp_relabel_inner := fun e φ ω => Operation.ext
        (FactorisationOperad.colouredOperad.str.comp_relabel_inner e
          (fun j => (φ j).shape) ω.shape) rfl }

/-! ### Operations with given labels -/

lemma toShape_surjective {c : Colour.{w}} (h : c.kind = some true) :
    Function.Surjective c.toShape := by
  rcases c with c | _ | m
  · exact fun l => ⟨l, rfl⟩
  · exact nomatch h
  · exact nomatch h

lemma subsingleton_shape {c : Colour.{w}} (h : c.kind ≠ some true) :
    Subsingleton c.shape.Label := by
  rcases c with c | _ | m
  · exact absurd rfl h
  · exact inferInstanceAs (Subsingleton (Fin 1))
  · exact inferInstanceAs (Subsingleton (Fin 1))

namespace Operation

variable {I : Type} {x : I → Colour.{w}} {y : Colour.{w}}

/-- The maps of labels determine those of shapes. -/
lemma shape_label_congr {φ ψ : Operation x y} (h : ∀ i l, φ.label i l = ψ.label i l) (i : I)
    (l : (x i).shape.Label) : φ.shape.label i l = ψ.shape.label i l := by
  by_cases hy : y.kind = some true
  · obtain ⟨l, rfl⟩ := toShape_surjective ((φ.kind_eq (by simp [hy]) i).trans hy) l
    rw [← φ.toShape_label, ← ψ.toShape_label, h]
  · exact (subsingleton_shape hy).elim _ _

/-- Operations are equal when they have the same labels and the order of one is that of the other,
of which one direction is enough. -/
lemma ext_of {φ ψ : Operation x y} (hl : ∀ i l, φ.label i l = ψ.label i l)
    (ho : ∀ k i i', φ.shape.before k i i' → ψ.shape.before k i i') : φ = ψ := by
  have hs : φ.shape.label = ψ.shape.label := funext fun i => funext (shape_label_congr hl i)
  refine Operation.ext (FactorisationOperad.Operation.ext hs (funext fun k => funext fun i =>
    funext fun i' => propext ⟨ho k i i', fun h => ?_⟩)) (funext fun i => funext (hl i))
  obtain ⟨hi, hi'⟩ := ψ.shape.meets_of_before k i i' h
  rw [← hs] at hi hi'
  refine (φ.shape.before_total k i i' hi hi' ?_).resolve_right fun h' =>
    ψ.shape.acyclic i (.tail (.single ⟨k, h⟩) ⟨k, ho k i' i h'⟩)
  rintro rfl
  exact ψ.shape.acyclic i (.single ⟨k, h⟩)

end Operation

/-! ### Its category of operators -/

section Tensor

variable {S T U : ColoredOperad.Tensor colouredOperad.{w}}

lemma base_ext {m n : ℕ} {b c : FinPointed.of m ⟶ FinPointed.of n}
    (h : ∀ i, b.hom.toFun (some i) = c.hom.toFun (some i)) : b = c := by
  rw [← FinPtd.toFinPointed_ofFinPointed_map.{0} b, ← FinPtd.toFinPointed_ofFinPointed_map.{0} c]
  exact congrArg _ (funext h)

/-- Maps of tuples are equal when they have the same positions and labels and the order of one is
that of the other. -/
lemma tensor_hom_ext {f g : S ⟶ T}
    (hb : ∀ i, f.base.hom.toFun (some i) = g.base.hom.toFun (some i))
    (hl : ∀ q i h h' l, Operation.label (f.mul q) ⟨i, h⟩ l = Operation.label (g.mul q) ⟨i, h'⟩ l)
    (ho : ∀ q k i i' h₁ h₁' h₂ h₂', (Operation.shape (f.mul q)).before k ⟨i, h₁⟩ ⟨i', h₁'⟩ →
      (Operation.shape (g.mul q)).before k ⟨i, h₂⟩ ⟨i', h₂'⟩) : f = g := by
  obtain ⟨b, φ⟩ := f
  obtain ⟨b', ψ⟩ := g
  obtain rfl : b = b' := base_ext hb
  exact congrArg (ColoredOperad.Tensor.Hom.mk b) (funext fun q => Operation.ext_of
    (fun i l => hl q i.1 i.2 i.2 l) fun k i i' => ho q k i.1 i'.1 i.2 i'.2 i.2 i'.2)

/-- A map of tuples is a composite when its labels are, and inputs in its order lie over inputs in
the order of the second map, or over one input and are in the order of the first map. -/
lemma eq_comp {e : S ⟶ U} {f : S ⟶ T} {g : T ⟶ U}
    (hb : ∀ i, e.base.hom.toFun (some i) = g.base.hom.toFun (f.base.hom.toFun (some i)))
    (hl : ∀ q (p : fiber g.base q) (i : fiber f.base p.1) h l,
      Operation.label (e.mul q) ⟨i.1, h⟩ l =
        Operation.label (g.mul q) p (Operation.label (f.mul p.1) i l))
    (ho : ∀ q k (p p' : fiber g.base q) (i : fiber f.base p.1) (i' : fiber f.base p'.1) h h',
      (Operation.shape (e.mul q)).before k ⟨i.1, h⟩ ⟨i'.1, h'⟩ →
        (Operation.shape (g.mul q)).before k p p' ∨ p.1 = p'.1 ∧ ∃ n h',
          (Colour.shape (U.color q)).cluster ((Operation.shape (g.mul q)).label p n) k ∧
            (Operation.shape (f.mul p.1)).before n i ⟨i'.1, h'⟩) : e = f ≫ g := by
  obtain ⟨b, φ⟩ := e
  obtain rfl : b = f.base ≫ g.base := base_ext hb
  refine congrArg (ColoredOperad.Tensor.Hom.mk _) (funext fun q => ?_)
  let E := ColoredOperad.Tensor.compFiberEquiv f.base g.base q
  have hq : ∀ i l, Operation.label (φ q) i l =
      Operation.label (ColoredOperad.Tensor.Hom.mul (f ≫ g) q) i l := fun i l =>
    hl q (E i).1 (E i).2 i.2 l
  refine Operation.ext_of hq fun k i i' h => ?_
  obtain ⟨⟨hi, n, hn⟩, hi', n', hn'⟩ := (φ q).shape.meets_of_before k i i' h
  rw [Operation.shape_label_congr hq] at hn hn'
  refine ⟨⟨hi, n, hn⟩, ⟨hi', n', hn'⟩, ?_⟩
  have key : ∀ (p p' : fiber g.base q) (i : fiber f.base p.1) (i' : fiber f.base p'.1),
      ((Operation.shape (g.mul q)).before k p p' ∨ p.1 = p'.1 ∧ ∃ n h',
          (Colour.shape (U.color q)).cluster ((Operation.shape (g.mul q)).label p n) k ∧
            (Operation.shape (f.mul p.1)).before n i ⟨i'.1, h'⟩) →
        FactorisationOperad.Operation.compLex
          (fun j : fiber g.base q => Operation.shape (f.mul j.1)) (Operation.shape (g.mul q)) k
          ⟨p, i⟩ ⟨p', i'⟩ := by
    rintro p p' i i' (h | ⟨e, n, h', hn, h⟩)
    · exact .left _ _ h
    · obtain rfl : p = p' := Subtype.ext e
      exact .right _ _ ⟨n, hn, h⟩
  exact key _ _ _ _ (ho q k (E i).1 (E i').1 (E i).2 (E i').2 i.2 i'.2 h)

end Tensor

/-! ### Renumbering a tuple -/

section Renumber

/-- The operation with one input, which is the output. -/
def single {I : Type} (e : I ≃ PUnit) {x : I → Colour.{w}} {y : Colour.{w}} (h : x = fun _ => y) :
    Operation x y :=
  cast (congrArg (fun x => Operation x y) h.symm) ((Operation.id y).relabel e)

lemma single_spec {I : Type} (e : I ≃ PUnit) {x : I → Colour.{w}} {y : Colour.{w}}
    (h : x = fun _ => y) : (∀ i l, ((single e h).label i l).val = l.val) ∧
      ∀ k i i', ¬ (single e h).shape.before k i i' := by
  subst h
  exact ⟨fun _ _ => rfl, fun _ _ _ h => h⟩

variable {S T : ColoredOperad.Tensor colouredOperad.{w}}

/-- A bijection of positions has one position over each. -/
def fiberEquiv (e : Fin S.len ≃ Fin T.len) (j : Fin T.len) :
    fiber (FinPointed.ofPartial fun i => some (e i)) j ≃ PUnit where
  toFun _ := ⟨⟩
  invFun _ := ⟨e.symm j, congrArg some (e.apply_symm_apply j)⟩
  left_inv i := Subtype.ext (e.eq_symm_apply.2 (Option.some_injective _ i.2)).symm
  right_inv _ := rfl

lemma color_fiber (e : Fin S.len ≃ Fin T.len) (h : ∀ i, S.color i = T.color (e i))
    {j : Fin T.len} : (fun i : fiber (FinPointed.ofPartial fun i => some (e i)) j => S.color i.1) =
      fun _ => T.color j :=
  funext fun i => (h i.1).trans (congrArg T.color (Option.some_injective _ i.2))

/-- The map that renumbers a tuple of colours. -/
def renumber (e : Fin S.len ≃ Fin T.len) (h : ∀ i, S.color i = T.color (e i)) : S ⟶ T :=
  ColoredOperad.Tensor.Hom.mk (FinPointed.ofPartial fun i => some (e i)) fun j =>
    single (fiberEquiv e j) (color_fiber e h)

lemma renumber_spec (e : Fin S.len ≃ Fin T.len) (h : ∀ i, S.color i = T.color (e i))
    (j : Fin T.len) : (∀ i l, (Operation.label ((renumber e h).mul j) i l).val = l.val) ∧
      ∀ k i i', ¬ (Operation.shape ((renumber e h).mul j)).before k i i' :=
  single_spec (fiberEquiv e j) (color_fiber e h)

lemma renumber_refl : renumber (.refl _) (fun _ => rfl) = 𝟙 S := by
  refine (Category.comp_id _).symm.trans (eq_comp (e := 𝟙 S) (g := 𝟙 S) (fun _ => rfl) ?_ ?_).symm
  · rintro q ⟨p, hp⟩ ⟨i, hi⟩ h l
    obtain rfl : i = p := Option.some_injective _ hi
    exact congrArg (Operation.label (ColoredOperad.Tensor.Hom.mul (𝟙 S) q) ⟨i, hp⟩)
      (Fin.ext ((renumber_spec (.refl _) (fun _ => rfl) i).1 ⟨i, hi⟩ l).symm)
  · rintro q k ⟨p, hp⟩ ⟨p', hp'⟩ ⟨i, hi⟩ ⟨i', hi'⟩ h h' hb
    obtain rfl : i = p := Option.some_injective _ hi
    obtain rfl : i' = p' := Option.some_injective _ hi'
    exact Or.inl hb

lemma renumber_comp_symm (e : Fin S.len ≃ Fin T.len) (h : ∀ i, S.color i = T.color (e i))
    (h' : ∀ i, T.color i = S.color (e.symm i)) : renumber e h ≫ renumber e.symm h' = 𝟙 S := by
  refine (eq_comp (fun i => ?_) (fun q p i _ l => ?_) fun q k p p' i i' _ _ hb => ?_).symm.trans
    renumber_refl
  · exact congrArg some (e.symm_apply_apply i).symm
  · exact Fin.ext (((renumber_spec _ _ q).1 _ l).trans
      (((renumber_spec e.symm h' q).1 p _).trans ((renumber_spec e h p.1).1 i l)).symm)
  · exact absurd hb ((renumber_spec _ _ _).2 _ _ _)

/-- Tuples with the same colours in another order are isomorphic. -/
def renumberIso (e : Fin S.len ≃ Fin T.len) (h : ∀ i, S.color i = T.color (e i)) : S ≅ T where
  hom := renumber e h
  inv := renumber e.symm fun i => ((h _).trans (congrArg T.color (e.apply_symm_apply i))).symm
  hom_inv_id := renumber_comp_symm e h _
  inv_hom_id := renumber_comp_symm e.symm _ h

end Renumber

end LanglandsTheory.HeckeActions
