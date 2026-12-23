/-
Composites and inverses of isotopies of link diagrams.
-/
import Canon.Lemmas.Links3.Khovanov.IsotopyMap

/-!
# Composites and inverses of isotopies of link diagrams

Isotopies of link diagrams can be composed and inverted, and so can their chain maps.

## Main definitions

* `Published3.Khovanov.CodeIsotopy.trans`, `Published3.Khovanov.CodeIsotopy.symm`: one isotopy after
  another, and an isotopy made backwards.

## Main results

* `Published3.Khovanov.isotopyMap_trans`, `Published3.Khovanov.isotopyMap_symm`: their chain maps.
-/

namespace KhovanovB.CubeRelabel

variable {n m k : ℕ}

/-- The sign of a state under one reordering after another. -/
theorem reorderSign_trans (π : Fin n ≃ Fin m) (π' : Fin m ≃ Fin k) (s : Fin n → Bool) :
    reorderSign (π.trans π') s = reorderSign π s * reorderSign π' (relabelState π s) := by
  suffices H : ∀ B : Finset (Fin n), reorderSign (π.trans π') (fun c => decide (c ∈ B)) =
      reorderSign π (fun c => decide (c ∈ B)) *
        reorderSign π' (relabelState π fun c => decide (c ∈ B)) by
    simpa using H (Finset.univ.filter fun c => s c = true)
  intro B
  induction B using Finset.induction_on with
  | empty => simp [reorderSign, inversions]
  | insert c B hc ih =>
    set t : Fin n → Bool := fun c => decide (c ∈ B)
    have hs : (fun c' : Fin n => decide (c' ∈ insert c B)) = Function.update t c true := by
      funext c'
      by_cases h : c' = c <;> simp [t, h]
    have hc' : t c = false := decide_eq_false hc
    have h : relabelState (π.trans π') t = relabelState π' (relabelState π t) := rfl
    rw [hs, reorderSign_update _ _ _ hc', reorderSign_update _ _ _ hc', relabelState_update,
      reorderSign_update π' _ (π c) (by simpa using hc'), ih, h, Equiv.trans_apply]
    linear_combination (-reorderSign π t * reorderSign π' (relabelState π t) *
      CubeCommutes.edgeSign t c *
        CubeCommutes.edgeSign (relabelState π' (relabelState π t)) (π' (π c))) *
          edgeSign_mul_self (relabelState π t) (π c)

/-- The inverse of a reordering of the crossings has the same signs. -/
theorem reorderSign_symm (π : Fin n ≃ Fin m) (s : Fin n → Bool) :
    reorderSign π.symm (relabelState π s) = reorderSign π s := by
  change reorderSign π.symm (fun k => s (π.symm k)) = _
  refine congrArg ((-1 : ℤ) ^ ·) (Finset.card_equiv
    ((Equiv.prodComm _ _).trans (π.symm.prodCongr π.symm)) fun p => ?_)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.trans_apply,
    Equiv.prodComm_apply, Equiv.prodCongr_apply, Prod.map_fst, Prod.map_snd, Prod.fst_swap,
    Prod.snd_swap, Equiv.apply_symm_apply]
  tauto

end KhovanovB.CubeRelabel

namespace Published3.Khovanov

open Diagram KhovanovB CubeRelabel

universe u

variable {R : Type u} [CommRing R] {D D' D'' : PD}

namespace CodeIsotopy

/-- One isotopy after another. -/
def trans (φ : CodeIsotopy D D') (ψ : CodeIsotopy D' D'') : CodeIsotopy D D'' where
  crossing := φ.crossing.trans ψ.crossing
  turn c := φ.turn c + ψ.turn (φ.crossing c)
  loop := φ.loop.trans ψ.loop
  edge_eq := (φ.isIsoVia.trans ψ.isIsoVia).2.1
  isOver_eq := (φ.isIsoVia.trans ψ.isIsoVia).2.2

/-- An isotopy made backwards. -/
def symm (φ : CodeIsotopy D D') : CodeIsotopy D' D where
  crossing := φ.crossing.symm
  turn c := -φ.turn (φ.crossing.symm c)
  loop := φ.loop.symm
  edge_eq := φ.isIsoVia.symm.2.1
  isOver_eq := φ.isIsoVia.symm.2.2

theorem carries_carry (φ : CodeIsotopy D D') (S : EnhancedState D) : φ.Carries S (φ.carry S) :=
  φ.carries_iff.2 rfl

theorem carry_trans (φ : CodeIsotopy D D') (ψ : CodeIsotopy D' D'') (S : EnhancedState D) :
    (φ.trans ψ).carry S = ψ.carry (φ.carry S) := by
  have h := φ.carries_carry S
  have h' := ψ.carries_carry (φ.carry S)
  refine (φ.trans ψ).carries_iff.1 ⟨fun c => (h'.1 _).trans (h.1 c), fun c i => ?_,
    fun l => (h'.2.2 _).trans (h.2.2 l)⟩
  refine (congrArg (fun j => (ψ.carry (φ.carry S)).labelAt (.inl (_, j))) ?_).trans
    ((h'.2.1 _ _).trans (h.2.1 c i))
  exact (add_assoc _ _ _).symm

theorem carry_symm (φ : CodeIsotopy D D') (S : EnhancedState D) :
    φ.symm.carry (φ.carry S) = S := by
  have h := φ.carries_carry S
  refine φ.symm.carries_iff.1 ⟨fun c => ?_, fun c i => ?_, fun l => ?_⟩
  · exact (h.1 _).symm.trans (congrArg _ (φ.crossing.apply_symm_apply c))
  · refine (h.2.1 _ _).symm.trans (congrArg ((φ.carry S).labelAt ∘ .inl) ?_)
    exact Prod.ext (φ.crossing.apply_symm_apply c) (neg_add_cancel_right _ _)
  · exact (h.2.2 _).symm.trans (congrArg ((φ.carry S).labelAt ∘ .inr) (φ.loop.apply_symm_apply l))

end CodeIsotopy

theorem isotopyMap_trans (φ : CodeIsotopy D D') (ψ : CodeIsotopy D' D'')
    (z : EnhancedState D → R) : isotopyMap R (φ.trans ψ) z = isotopyMap R ψ (isotopyMap R φ z) := by
  funext S
  obtain ⟨S, rfl⟩ := (φ.trans ψ).carry.surjective S
  rw [isotopyMap_apply_carry, φ.carry_trans, isotopyMap_apply_carry, isotopyMap_apply_carry,
    mul_assoc, ← Int.cast_mul]
  exact congrArg (fun n : ℤ => z S * n) (reorderSign_trans φ.crossing ψ.crossing S.state)

theorem isotopyMap_symm (φ : CodeIsotopy D D') (z : EnhancedState D → R) :
    isotopyMap R φ.symm (isotopyMap R φ z) = z := by
  funext S
  have h : reorderSign φ.symm.crossing (φ.carry S).state = reorderSign φ.crossing S.state :=
    reorderSign_symm φ.crossing S.state
  rw [← φ.carry_symm S, isotopyMap_apply_carry, isotopyMap_apply_carry, φ.carry_symm, h,
    mul_reorderSign_mul_reorderSign]

end Published3.Khovanov
