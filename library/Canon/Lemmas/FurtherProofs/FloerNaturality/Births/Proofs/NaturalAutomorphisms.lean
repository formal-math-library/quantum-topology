/-
Natural automorphisms of the objects of a theory of bends.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.BentArrows
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.HandleSquares
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.SmallHandle

/-!
# Natural automorphisms

Families of automorphisms of the objects of all pairs that commute with diffeomorphisms form a
group. Every bend carries such an automorphism of the new pair back to one of the old pair, and all
bends give the same one.

## Main definitions

* `FurtherProofs.FloerNaturality.BendTheory.naturalAut`: the group of natural automorphisms;
* `FurtherProofs.FloerNaturality.BendTheory.shift`: natural automorphisms carried back by bends.
-/

noncomputable section

open CategoryTheory Set Canon
open scoped Manifold ContDiff

universe u v

namespace FurtherProofs.FloerNaturality.BendTheory

open BasedSurface

variable {C : Type u} [Category.{v} C] {T : BendTheory C} {F₀ F F' : BasedSurface} {P : T.Pair F₀}

variable (T) in
/-- The families of automorphisms that commute with diffeomorphisms. -/
def naturalAut : Subgroup (∀ (F : BasedSurface) (P : T.Pair F), Aut (T.obj P)) where
  carrier := {θ | ∀ {F₀ F F' : BasedSurface} {P : T.Pair F₀} (g : Diffeo F F') (x : T.Arrow P F),
    (x.act θ).move g = (x.move g).act θ}
  mul_mem' hθ hθ' _ _ _ _ g x := by rw [Arrow.act_mul, hθ, hθ', Arrow.act_mul]
  one_mem' g x := by rw [Arrow.act_one, Arrow.act_one]
  inv_mem' {θ} hθ _ _ _ _ g x := by
    have h : ∀ {F₀ F : BasedSurface} {P : T.Pair F₀} (x : T.Arrow P F), (x.act θ).act θ⁻¹ = x :=
      fun x => by rw [← Arrow.act_mul, inv_mul_cancel, Arrow.act_one]
    have h' : (x.act θ⁻¹).act θ = x := by rw [← Arrow.act_mul, mul_inv_cancel, Arrow.act_one]
    rw [← h ((x.act θ⁻¹).move g), ← hθ, h']

/-- **Natural automorphisms are carried back by bends.** -/
theorem exists_shift (θ : T.naturalAut) :
    ∃ θ' : T.naturalAut, ∀ {F₀ F : BasedSurface} {P : T.Pair F₀} (K : Cut F) (e : K.Dual)
      (x : T.Arrow P K.base), (x.act θ').bend K e = (x.bend K e).act θ := by
  have h1 : ∀ (F : BasedSurface) (P : T.Pair F), ∃ a : Aut (T.obj P), ∀ {F' : BasedSurface}
      (K : Cut F') (e : K.Dual) (j : Diffeo F K.base), (((Arrow.refl P).move j).bend K e).act θ =
        (((Arrow.refl P).move j).bend K e).pre a.hom := by
    intro F P
    obtain ⟨F₂, K₀, e₀, h, -⟩ := exists_smallHandle F isOpen_univ ⟨F.point, trivial⟩
    obtain ⟨a, ha⟩ := Arrow.exists_eq_pre (x := (((Arrow.refl P).move h.symm).bend K₀ e₀).act θ)
      (y := ((Arrow.refl P).move h.symm).bend K₀ e₀) rfl
    refine ⟨a, fun {F'} K e j => ?_⟩
    obtain ⟨g, f, hK, he, hf⟩ := Cut.exists_induces_isotopic e₀ e (h.trans j) isOpen_univ
      isPreconnected_univ (subset_univ _) (subset_univ _)
    have h2 : (((Arrow.refl P).move h.symm).bend K₀ e₀).move g =
        ((Arrow.refl P).move j).bend K e := by
      have h3 : h.symm.trans ((h.trans j).trans f) = j.trans f := Diffeo.ext fun x =>
        congrArg (fun y => f (j y)) (h.toDiffeomorph.apply_symm_apply x)
      rw [Arrow.move_bend hK he, ← Arrow.move_trans, h3, Arrow.move_trans, Arrow.move_of_isTrivial
        (Diffeo.isTrivial_of_isIsotopicToIdIn hf fun h => h.2 rfl)]
    have h3 := congrArg (Arrow.move g) ha
    rw [θ.2, h2] at h3
    rw [h3, Arrow.pre_move, h2]
  choose a ha using h1
  have h2 : ∀ {F₀ F F' : BasedSurface} {P : T.Pair F₀} (K : Cut F') (e : K.Dual)
      (j : Diffeo F K.base) (x : T.Arrow P F),
        ((x.act a).move j).bend K e = ((x.move j).bend K e).act θ :=
    fun K e j x => by
    have h3 := congrArg (Arrow.pre x.hom) (ha _ x.pair K e j)
    rw [Arrow.pre_pre, ← Arrow.pre_act, ← Arrow.pre_bend, ← Arrow.pre_move, Arrow.pre_refl,
      ← Arrow.pre_bend, ← Arrow.pre_move, ← Arrow.act_eq] at h3
    exact h3.symm
  refine ⟨⟨a, fun {F₀ F F' P} g x => ?_⟩, fun K e x => ?_⟩
  · obtain ⟨F₂, K, e, h, -⟩ := exists_smallHandle F' isOpen_univ ⟨F'.point, trivial⟩
    refine Arrow.eq_of_move (g := h.symm) (Arrow.eq_of_bend (K := K) (e := e) rfl ?_)
    rw [← Arrow.move_trans, h2, h2, Arrow.move_trans]
  · have h3 := h2 K e (Diffeo.refl K.base) x
    have h4 := Diffeo.isTrivial_of_apply_eq (Diffeo.refl K.base) fun _ => rfl
    rwa [Arrow.move_of_isTrivial h4, Arrow.move_of_isTrivial h4] at h3

/-- Natural automorphisms that agree on one surface of every diffeomorphism type are equal. -/
theorem naturalAut_ext {θ θ' : T.naturalAut} (h : ∀ F : BasedSurface, ∃ (F' : BasedSurface)
    (_ : Diffeo F F'), ∀ {F₀ : BasedSurface} {P : T.Pair F₀} (x : T.Arrow P F'),
      x.act θ = x.act θ') : θ = θ' := by
  refine Subtype.ext (funext₂ fun F P => ?_)
  obtain ⟨F', j, hj⟩ := h F
  have h1 := hj ((Arrow.refl P).move j)
  rw [← θ.2, ← θ'.2] at h1
  have h2 := Arrow.eq_of_move h1
  have h3 : 𝟙 (T.obj P) ≫ (θ.1 F P).hom = 𝟙 (T.obj P) ≫ (θ'.1 F P).hom := by injection h2
  rw [Category.id_comp, Category.id_comp] at h3
  exact Iso.ext h3

/-- Natural automorphisms that agree before every bend are equal. -/
theorem naturalAut_ext_of_bend {θ θ' : T.naturalAut} (h : ∀ {F₀ F : BasedSurface} {P : T.Pair F₀}
    (K : Cut F) (e : K.Dual) (x : T.Arrow P K.base), (x.act θ).bend K e = (x.act θ').bend K e) :
    θ = θ' := naturalAut_ext fun F => by
  obtain ⟨F₂, K, e, j, -⟩ := exists_smallHandle F isOpen_univ ⟨F.point, trivial⟩
  exact ⟨_, j.symm, fun x => Arrow.eq_of_bend rfl (h K e x)⟩

/-- Natural automorphisms carried back by bends. -/
def shift : T.naturalAut →* T.naturalAut :=
  MonoidHom.mk' (fun θ => (exists_shift θ).choose) fun θ θ' =>
    naturalAut_ext_of_bend fun K e x => by
      rw [(exists_shift (θ * θ')).choose_spec, Subgroup.coe_mul, Subgroup.coe_mul, Arrow.act_mul,
        Arrow.act_mul, (exists_shift θ).choose_spec, (exists_shift θ').choose_spec]

/-- Bends carry natural automorphisms back. -/
theorem act_shift_bend (θ : T.naturalAut) (K : Cut F) (e : K.Dual) (x : T.Arrow P K.base) :
    (x.act (shift θ)).bend K e = (x.bend K e).act θ :=
  (exists_shift θ).choose_spec K e x

end FurtherProofs.FloerNaturality.BendTheory

end
