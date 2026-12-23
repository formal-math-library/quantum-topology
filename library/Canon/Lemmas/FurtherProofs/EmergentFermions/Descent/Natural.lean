import Canon.Lemmas.FurtherProofs.EmergentFermions.Cocycle.NaturalCocycle

/-!
# Natural cocycles on a supergroup

A natural cocycle at a trivialisation of the twist of a supergroup is invariant, and its class is
the pullback of one of the point.
-/

open CategoryTheory Opposite HigherFusion StatementNotions StatementNotions.Supercocycle

namespace FurtherProofs.EmergentFermions.NaturalCocycle

variable (Φ : NaturalCocycle)

/-- Two maps of superspaces whose values are those of a natural cocycle have the same class. -/
theorem mk_eq_mk_of_val {X : Superspace.{0}}
    {f g : (Superspace.mapSpace X supercohomologySpace).obj (op (SimplexCategory.mk 0))}
    (hf : ∀ {c : SimplexCategoryᵒᵖ} p, value (c := c) f p = Φ.val (value f p).parity)
    (hg : ∀ {c : SimplexCategoryᵒᵖ} p, value (c := c) g p = Φ.val (value g p).parity) :
    SSet.π₀.mk f = SSet.π₀.mk g := by
  refine mk_eq_mk ![f, g]
    (fun w x => Φ.val fun i j => if w i = 0 then (x 0).parity i j else (x 1).parity i j)
    (fun φ w x => Φ.val_comp φ fun i j => if w i = 0 then (x 0).parity i j else (x 1).parity i j)
    (fun p w x => ?_) hf hg
  refine Eq.trans (congrArg Φ.val ?_) (Φ.val_translate p _)
  funext i j
  split_ifs <;> rfl

variable {S : FiniteSupergroup.{0}} {γ : S.carrier → S.carrier → ZMod 2}
  (hγ : ∀ p q g a b, γ (move S p g a) (move S q g b) = γ a b + (p + q))

include hγ

/-- The value of a natural cocycle on a supergroup is invariant. -/
theorem isInvariant : IsInvariant (move S) (Φ.val γ) where
  pullback_act v p g := by
    rw [← Φ.val_comp, ← Φ.val_comp, ← Φ.val_translate]
    exact congrArg Φ.val (funext fun i => funext fun j => hγ (p i) (p j) g (v i) (v j))

/-- The class of a natural cocycle on a supergroup is one of the point. -/
theorem mk_cls_eq_zero :
    (QuotientAddGroup.mk (Φ.isInvariant hγ).cls : SupercohomologyModPoint S) = 0 := by
  refine (QuotientAddGroup.eq_zero_iff _).2 ⟨Φ.cls _, ?_⟩
  refine Φ.mk_eq_mk_of_val (fun p => ?_) fun p => ?_
  · exact congrArg Φ.val (Φ.parity_eq _).symm
  · refine (Φ.val_comp _ _).symm.trans (congrArg Φ.val ?_)
    exact (congrArg (fun γ i j => γ (vertexElement p.2 i) (vertexElement p.2 j))
      (Φ.parity_eq γ)).symm

end FurtherProofs.EmergentFermions.NaturalCocycle
