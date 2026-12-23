import Canon.Bridge.Proofs.Braid.Group
import Canon.Other.Proofs.Lemmas.Braid.Word.Invariance
import Canon.Published3.Braid.HurwitzAction

/-!
# The passage of colours through a braid is the Hurwitz action

Elements of a group that colour the strands of a braid pass its crossings by
`Canon.BraidWord.colourAction`. Taken on the inverses of the colours, this is the Hurwitz action of
the braid group for the conjugation of the group.

## Main results

In the namespace `Published3.Links.HurwitzAction`:

* `letterEquiv_eq`: the passage through one crossing is a Hurwitz move or its inverse.
* `colourAction_eq`: the passage through a braid is the Hurwitz action.
-/

namespace Published3.Links.HurwitzAction

open Canon.BraidWord

variable {n : ℕ} {G : Type*} [Group G]

/-- **Hurwitz moves.** On the inverses of the colours, the passage of colours through a negative
crossing is the Hurwitz move at its place, and through a positive crossing the inverse move. -/
theorem letterEquiv_eq (i : Fin (n - 1)) (x : Fin n → G) :
    letterEquiv (i, false) x = (hurwitzMove (Quandle.Conj G) i x⁻¹ : Fin n → G)⁻¹ ∧
      letterEquiv (i, true) x = ((hurwitzMove (Quandle.Conj G) i)⁻¹ x⁻¹ : Fin n → G)⁻¹ := by
  have h : letterEquiv (G := G) (i, false) =
      ((Equiv.inv (Fin n → G)).trans (hurwitzMove (Quandle.Conj G) i)).trans
        (Equiv.inv (Fin n → G)) := by
    ext x k
    show letterColour (i, false) x k = (hurwitzMove (Quandle.Conj G) i x⁻¹ k : G)⁻¹
    simp only [letterColour, hurwitzMove, Equiv.coe_fn_mk, Fin.ext_iff, Canon.BraidGroup.left,
      Canon.BraidGroup.right, Bool.false_eq_true, if_false]
    split_ifs <;> simp [Quandle.conj_act_eq_conj, mul_assoc]
  exact ⟨DFunLike.congr_fun h x, DFunLike.congr_fun (congrArg Equiv.symm h) x⟩

/-- **The Hurwitz action.** On the inverses of the colours, the passage of colours through a braid
is the Hurwitz action for the conjugation of the group. -/
theorem colourAction_eq (β : Braid.BraidGroup n) (x : Fin n → G) :
    colourAction (Bridge.Braid.groupEquiv n β) x =
      (hurwitzAction n (Quandle.Conj G) β x⁻¹ : Fin n → G)⁻¹ := by
  have h : colourAction.comp (Bridge.Braid.groupEquiv n).toMonoidHom =
      (Equiv.inv (Fin n → G)).permCongrHom.toMonoidHom.comp
        (hurwitzAction n (Quandle.Conj G)) :=
    Braid.BraidGroup.hom_ext fun i => Equiv.ext fun x => by
      have h₁ : colourAction (Bridge.Braid.groupEquiv n (Braid.BraidGroup.σ i)) =
          letterEquiv (G := G) (i, false) := by
        rw [Bridge.Braid.groupEquiv_σ, colourAction, Canon.BraidGroup.lift_σ]
        rfl
      have h₂ : hurwitzAction n (Quandle.Conj G) (Braid.BraidGroup.σ i) = hurwitzMove _ i :=
        Braid.BraidGroup.lift_σ ..
      exact (DFunLike.congr_fun h₁ x).trans ((letterEquiv_eq i x).1.trans
        (congrArg (fun e : Equiv.Perm (Fin n → Quandle.Conj G) => (e x⁻¹ : Fin n → G)⁻¹) h₂.symm))
  exact DFunLike.congr_fun (DFunLike.congr_fun h β) x

end Published3.Links.HurwitzAction
