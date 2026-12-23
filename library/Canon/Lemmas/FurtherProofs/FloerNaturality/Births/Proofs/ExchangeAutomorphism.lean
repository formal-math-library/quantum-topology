/-
The automorphism that measures if two disjoint bends commute.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.Bodies
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.CarriedDuals
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.HandleSystems
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.NaturalAutomorphisms

/-!
# The exchange automorphism

Two disjoint bends in both orders differ by an automorphism of the object of the first pair. All
squares of handles over a surface give the same one, it is natural for diffeomorphisms, its square
is the identity, and it commutes with the natural automorphisms that are carried back by two bends.

## Main results

* `FurtherProofs.FloerNaturality.BendTheory.exists_exchange`: the exchange automorphism.
-/

noncomputable section

open CategoryTheory Set Canon
open scoped Manifold ContDiff

universe u v

namespace FurtherProofs.FloerNaturality

open BasedSurface

/-- There is a square of handles over every surface. -/
theorem exists_handleSquare (F : BasedSurface) :
    ∃ S : HandleSquare, Nonempty (Diffeo F S.L'.base) := by
  obtain ⟨F', K, e, hg, hc, hd⟩ := exists_handles F 2
  have h01 := hd (show (0 : Fin 2) ≠ 1 by decide)
  have h10 := hd (show (1 : Fin 2) ≠ 0 by decide)
  obtain ⟨L', L, h, hs⟩ := Cut.exists_isSquare h01.1 (by
    convert hc using 2
    ext x
    simp [Fin.exists_fin_two])
  obtain ⟨d, hed⟩ := (e 0).exists_isCarried h01.2.1 h01.1 hs.image_curve.symm
  obtain ⟨d', hed'⟩ := (e 1).exists_isCarried h10.2.1 h10.1 hs.image_curve'.symm
  refine ⟨⟨hs, hed, hed', h01.2.2⟩, ?_⟩
  obtain ⟨g, hg'⟩ := F.exists_isSurfaceOfType
  obtain ⟨h1, h2⟩ := (K 0).cap.isSurfaceOfType_surface (hg g hg') (K 0).isConnected
  obtain ⟨h3, h4⟩ := L'.cap.isSurfaceOfType_surface h2 L'.isConnected
  exact nonempty_diffeo hg' h4

variable {F₀ F F' : BasedSurface} {C : Type u} [Category.{v} C]

namespace BendTheory

variable {T : BendTheory C} {P : T.Pair F₀}

namespace Arrow

/-- The two bends of a square of handles in the first order. -/
def first (S : HandleSquare) (x : T.Arrow P S.L'.base) : T.Arrow P S.top :=
  (x.bend S.L' S.d').bend S.K S.e

/-- The two bends of a square of handles in the second order. -/
def second (S : HandleSquare) (x : T.Arrow P S.L'.base) : T.Arrow P S.top :=
  ((x.move S.h).bend S.L S.d).bend S.K' S.e'

instance (S : HandleSquare) (x : T.Arrow P S.L'.base) [IsIso x.hom] : IsIso (x.first S).hom :=
  inferInstanceAs (IsIso ((x.bend S.L' S.d').bend S.K S.e).hom)

instance (S : HandleSquare) (x : T.Arrow P S.L'.base) [IsIso x.hom] : IsIso (x.second S).hom :=
  inferInstanceAs (IsIso (((x.move S.h).bend S.L S.d).bend S.K' S.e').hom)

/-- A diffeomorphism carries the bends of one square to those of another in both orders. -/
theorem exists_move (S S' : HandleSquare) (j : Diffeo S.L'.base S'.L'.base) :
    ∃ g : Diffeo S.top S'.top, ∀ {F₀ : BasedSurface} {P : T.Pair F₀} (x : T.Arrow P S.L'.base),
      (x.first S).move g = (x.move j).first S' ∧ (x.second S).move g = (x.move j).second S' := by
  obtain ⟨g, k, k', f, hf, hK, hL', hK', hL, he, he', hd, hd'⟩ := S.exists_diffeo S' j
  have h1 : S.h.trans (S.h.symm.trans ((j.trans f).trans S'.h)) = (j.trans f).trans S'.h :=
    Diffeo.ext fun x => congrArg (fun y => S'.h (f (j y))) (S.h.toDiffeomorph.symm_apply_apply x)
  refine ⟨g, fun x => ⟨?_, ?_⟩⟩
  · rw [first, move_bend hK he, move_bend hL' hd', move_trans, move_of_isTrivial hf, first]
  · rw [second, move_bend hK' he', move_bend hL hd, ← move_trans, h1, move_trans, move_trans,
      move_of_isTrivial hf, second]

/-- Morphisms are kept apart by the second order. -/
theorem eq_of_second {S : HandleSquare} {x y : T.Arrow P S.L'.base} (hp : x.pair = y.pair)
    (h : x.second S = y.second S) : x = y := by
  refine eq_of_move (g := S.h) (eq_of_bend (K := S.L) (e := S.d) (congrArg (T.move S.h) hp)
    (eq_of_bend (K := S.K') (e := S.e') ?_ h))
  exact congrArg (fun Q => T.bend S.L S.d (T.move S.h Q)) hp

end Arrow

variable (T) in
/-- **The exchange automorphism.** Disjoint bends in both orders differ by a natural automorphism
of the first object. -/
theorem exists_exchange : ∃ ε : T.naturalAut, ∀ (S : HandleSquare) {F₀ : BasedSurface}
    {P : T.Pair F₀} (x : T.Arrow P S.L'.base), x.first S = (x.act ε).second S := by
  have h1 : ∀ (F : BasedSurface) (P : T.Pair F), ∃ a : Aut (T.obj P), ∀ (S : HandleSquare)
      (j : Diffeo F S.L'.base),
        ((Arrow.refl P).move j).first S = (((Arrow.refl P).move j).second S).pre a.hom := by
    intro F P
    obtain ⟨S₀, ⟨j₀⟩⟩ := exists_handleSquare F
    obtain ⟨a, ha⟩ := Arrow.exists_eq_pre (x := ((Arrow.refl P).move j₀).first S₀)
      (y := ((Arrow.refl P).move j₀).second S₀)
      (T.bend_bend S₀.isSquare S₀.isCarried S₀.isCarried' S₀.disjoint _)
    refine ⟨a, fun S j => ?_⟩
    obtain ⟨g, hg⟩ := Arrow.exists_move (T := T) S₀ S (j₀.symm.trans j)
    have h2 : ((Arrow.refl P).move j₀).move (j₀.symm.trans j) = (Arrow.refl P).move j := by
      rw [← Arrow.move_trans]
      exact congrArg (Arrow.move · (Arrow.refl P))
        (Diffeo.ext fun x => congrArg j (j₀.toDiffeomorph.symm_apply_apply x))
    have h3 := congrArg (Arrow.move g) ha
    rw [(hg _).1, h2] at h3
    rw [h3, Arrow.pre_move, (hg _).2, h2]
  choose a ha using h1
  have h2 : ∀ {F₀ F : BasedSurface} {P : T.Pair F₀} (S : HandleSquare) (j : Diffeo F S.L'.base)
      (x : T.Arrow P F), (x.move j).first S = ((x.act a).move j).second S := fun S j x => by
    have h3 := congrArg (Arrow.pre x.hom) (ha _ x.pair S j)
    rwa [Arrow.pre_pre, Arrow.first, Arrow.second, ← Arrow.pre_bend, ← Arrow.pre_bend,
      ← Arrow.pre_move, Arrow.pre_refl, ← Arrow.pre_bend, ← Arrow.pre_bend, ← Arrow.pre_move,
      ← Arrow.pre_move, ← Arrow.act_eq] at h3
  refine ⟨⟨a, fun {F₀ F F' P} g x => ?_⟩, fun S {F₀ P} x => ?_⟩
  · obtain ⟨S, ⟨j⟩⟩ := exists_handleSquare F'
    refine Arrow.eq_of_move (g := j) (Arrow.eq_of_second (S := S) rfl ?_)
    rw [← h2, ← Arrow.move_trans, ← h2, Arrow.move_trans]
  · have h3 := h2 S (Diffeo.refl S.L'.base) x
    have h4 := Diffeo.isTrivial_of_apply_eq (Diffeo.refl S.L'.base) fun _ => rfl
    rwa [Arrow.move_of_isTrivial h4, Arrow.move_of_isTrivial h4] at h3

end BendTheory

/-- The two handles of a square in the other order. -/
def HandleSquare.swap (S : HandleSquare) : HandleSquare :=
  ⟨S.isSquare.symm, S.isCarried', S.isCarried, S.disjoint.symm⟩

namespace BendTheory

variable {T : BendTheory C} {ε : T.naturalAut} (hε : ∀ (S : HandleSquare) {F₀ : BasedSurface}
  {P : T.Pair F₀} (x : T.Arrow P S.L'.base), x.first S = (x.act ε).second S)
include hε

omit hε in
/-- Natural automorphisms that agree before the second order of every square are equal. -/
theorem naturalAut_ext_of_second {θ θ' : T.naturalAut} (h : ∀ (S : HandleSquare)
    {F₀ : BasedSurface} {P : T.Pair F₀} (x : T.Arrow P S.L'.base),
      (x.act θ).second S = (x.act θ').second S) : θ = θ' := naturalAut_ext fun F => by
  obtain ⟨S, ⟨j⟩⟩ := exists_handleSquare F
  exact ⟨_, j, fun x => Arrow.eq_of_second rfl (h S x)⟩

/-- The exchange automorphism is an involution. -/
theorem exchange_mul_self : ε * ε = 1 := naturalAut_ext_of_second fun S {F₀ P} x => by
  have h1 : ∀ y : T.Arrow P S.L'.base, (y.move S.h).second S.swap = y.first S := fun y => by
    show (((y.move S.h).move S.h.symm).bend S.L' S.d').bend S.K S.e = y.first S
    rw [← Arrow.move_trans, Diffeo.self_trans_symm,
      Arrow.move_of_isTrivial (Diffeo.isTrivial_of_apply_eq _ fun _ => rfl), Arrow.first]
  rw [Subgroup.coe_mul, Arrow.act_mul, ← hε, ← h1, ε.2, Subgroup.coe_one, Arrow.act_one]
  exact (hε S.swap (x.move S.h)).symm

/-- The exchange automorphism commutes with the natural automorphisms that two bends carry back. -/
theorem exchange_commute (θ : T.naturalAut) : Commute ε (shift (shift θ)) :=
  naturalAut_ext_of_second fun S {F₀ P} x => by
    rw [Subgroup.coe_mul, Subgroup.coe_mul, Arrow.act_mul, Arrow.act_mul, ← hε, Arrow.first,
      act_shift_bend, act_shift_bend, Arrow.second, (shift (shift θ)).2, act_shift_bend,
      act_shift_bend]
    exact congrArg (Arrow.act θ) (hε S x)

end BendTheory

end FurtherProofs.FloerNaturality

end
