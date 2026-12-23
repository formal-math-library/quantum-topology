/-
Bends of pairs under a pair.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.BasedGroupoid
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.BirthsAlong

/-!
# Bends of pairs under a pair

Bends, morphisms before and automorphisms after a morphism from the object of a fixed pair.

## Main definitions

* `FurtherProofs.FloerNaturality.BendTheory.Arrow.bend`: bends;
* `FurtherProofs.FloerNaturality.BendTheory.Arrow.pre`: a morphism before;
* `FurtherProofs.FloerNaturality.BendTheory.Arrow.act`: a family of automorphisms after.
-/

noncomputable section

open CategoryTheory Set Canon

universe u v

namespace FurtherProofs.FloerNaturality.BendTheory

open BasedSurface

variable {C : Type u} [Category.{v} C] {T : BendTheory C} {F₀ F F' : BasedSurface} {P : T.Pair F₀}

namespace Arrow

/-- A bend. -/
def bend (K : Cut F) (e : K.Dual) (x : T.Arrow P K.base) : T.Arrow P F :=
  ⟨T.bend K e x.pair, x.hom ≫ (T.bendIso K e x.pair).hom⟩

/-- A family of automorphisms after a morphism. -/
def act (θ : ∀ (F : BasedSurface) (P : T.Pair F), Aut (T.obj P)) (x : T.Arrow P F) : T.Arrow P F :=
  ⟨x.pair, x.hom ≫ (θ F x.pair).hom⟩

/-- A morphism before the morphism. -/
def pre {F₁ : BasedSurface} {Q : T.Pair F₁} (a : T.obj Q ⟶ T.obj P) (x : T.Arrow P F) :
    T.Arrow Q F :=
  ⟨x.pair, a ≫ x.hom⟩

section Pre

variable {F₁ F₂ : BasedSurface} {Q : T.Pair F₁} {R : T.Pair F₂} (a : T.obj Q ⟶ T.obj P)

/-- Two morphisms before the morphism. -/
theorem pre_pre (b : T.obj R ⟶ T.obj Q) (x : T.Arrow P F) : (x.pre a).pre b = x.pre (b ≫ a) :=
  congrArg (fun c => (⟨x.pair, c⟩ : T.Arrow R F)) (Category.assoc _ _ _).symm

/-- A morphism before the image under a diffeomorphism. -/
theorem pre_move (g : Diffeo F F') (x : T.Arrow P F) : (x.pre a).move g = (x.move g).pre a :=
  congrArg (fun c => (⟨T.move g x.pair, c⟩ : T.Arrow Q F')) (Category.assoc _ _ _)

/-- A morphism before a bend. -/
theorem pre_bend (K : Cut F) (e : K.Dual) (x : T.Arrow P K.base) :
    (x.pre a).bend K e = (x.bend K e).pre a :=
  congrArg (fun c => (⟨T.bend K e x.pair, c⟩ : T.Arrow Q F)) (Category.assoc _ _ _)

/-- A morphism before a family of automorphisms. -/
theorem pre_act (θ : ∀ (F : BasedSurface) (P : T.Pair F), Aut (T.obj P)) (x : T.Arrow P F) :
    (x.pre a).act θ = (x.act θ).pre a :=
  congrArg (fun c => (⟨x.pair, c⟩ : T.Arrow Q F)) (Category.assoc _ _ _)

/-- Every pair under `P` comes from the pair itself. -/
theorem pre_refl (x : T.Arrow P F) : (refl x.pair).pre x.hom = x :=
  congrArg (fun c => (⟨x.pair, c⟩ : T.Arrow P F)) (Category.comp_id _)

end Pre

/-- **Bends are natural.** -/
theorem move_bend {K : Cut F} {K' : Cut F'} {g : Diffeo F F'} {h : Diffeo K.base K'.base}
    (hK : K.Induces K' g h) {e : K.Dual} {e' : K'.Dual} (he : g '' e.curve.range = e'.curve.range)
    (x : T.Arrow P K.base) : (x.bend K e).move g = (x.move h).bend K' e' := by
  refine ext (T.move_bend hK he x.pair) ?_
  have h1 := congrArg Iso.hom (T.bendIso_map hK he rfl (T.move_bend hK he x.pair))
  simp only [Iso.trans_hom] at h1
  simp only [move, bend, Category.assoc]
  rw [T.map_comp_eqToHom g (T.move_bend hK he x.pair), h1]

/-- Morphisms are kept apart by bends. -/
theorem eq_of_bend {K : Cut F} {e : K.Dual} {x y : T.Arrow P K.base} (hp : x.pair = y.pair)
    (h : x.bend K e = y.bend K e) : x = y := by
  obtain ⟨Q, a⟩ := x
  obtain ⟨Q', b⟩ := y
  obtain rfl : Q = Q' := hp
  have h1 : a ≫ (T.bendIso K e Q).hom = b ≫ (T.bendIso K e Q).hom := by injection h
  rw [cancel_mono] at h1
  rw [h1]

/-- Morphisms are kept apart by diffeomorphisms. -/
theorem eq_of_move {g : Diffeo F F'} {x y : T.Arrow P F} (h : x.move g = y.move g) : x = y := by
  have h1 : ∀ z : T.Arrow P F, (z.move g).move g.symm = z := fun z => by
    rw [← move_trans, g.self_trans_symm]
    exact move_of_isTrivial (Diffeo.isTrivial_of_apply_eq _ fun _ => rfl) z
  rw [← h1 x, h, h1]

instance (P : T.Pair F) : IsIso (refl P).hom :=
  inferInstanceAs (IsIso (𝟙 (T.obj P)))

instance (g : Diffeo F F') (x : T.Arrow P F) [IsIso x.hom] : IsIso (x.move g).hom :=
  inferInstanceAs (IsIso (x.hom ≫ (T.map g rfl).hom))

instance (K : Cut F) (e : K.Dual) (x : T.Arrow P K.base) [IsIso x.hom] : IsIso (x.bend K e).hom :=
  inferInstanceAs (IsIso (x.hom ≫ (T.bendIso K e x.pair).hom))

variable (θ θ' : ∀ (F : BasedSurface) (P : T.Pair F), Aut (T.obj P))

/-- A family of automorphisms acts before the pair itself. -/
theorem act_eq (x : T.Arrow P F) : x.act θ = (refl x.pair).pre (x.hom ≫ (θ F x.pair).hom) :=
  congrArg (fun c => (⟨x.pair, c⟩ : T.Arrow P F)) (Category.comp_id _).symm

/-- Products act one after the other. -/
theorem act_mul (x : T.Arrow P F) : x.act (θ * θ') = (x.act θ').act θ := by
  refine congrArg (fun a => (⟨x.pair, a⟩ : T.Arrow P F)) ?_
  exact (Category.assoc _ _ _).symm

/-- The unit acts trivially. -/
theorem act_one (x : T.Arrow P F) : x.act 1 = x :=
  congrArg (fun a => (⟨x.pair, a⟩ : T.Arrow P F)) (Category.comp_id _)

instance (x : T.Arrow P F) [IsIso x.hom] : IsIso (x.act θ).hom :=
  IsIso.comp_isIso' ‹_› (Iso.isIso_hom (X := T.obj x.pair) (θ F x.pair))

/-- Isomorphisms to equal pairs differ by an automorphism. -/
theorem exists_eq_pre {x y : T.Arrow P F} (h : x.pair = y.pair) [IsIso x.hom] [IsIso y.hom] :
    ∃ a : Aut (T.obj P), x = y.pre a.hom := by
  obtain ⟨Q, a⟩ := x
  obtain ⟨Q', b⟩ := y
  obtain rfl : Q = Q' := h
  have : IsIso a := ‹IsIso (Arrow.hom ⟨Q, a⟩)›
  have : IsIso b := ‹IsIso (Arrow.hom ⟨Q, b⟩)›
  refine ⟨(asIso a ≪≫ (asIso b).symm : T.obj P ≅ T.obj P), ?_⟩
  refine congrArg (fun a => (⟨Q, a⟩ : T.Arrow P F)) ?_
  show a = (a ≫ inv b) ≫ b
  simp

end Arrow

end FurtherProofs.FloerNaturality.BendTheory

end
