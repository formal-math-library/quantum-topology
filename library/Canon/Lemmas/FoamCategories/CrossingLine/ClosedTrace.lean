/-
The trace of the open middle ring over the closed one.
-/
import Canon.Lemmas.FoamCategories.CrossingLine.ClosedColours
import Canon.Lemmas.FoamCategories.CrossingLine.CutSource

/-!
# Splitting the two unions of rungs

The ring of the seven alphabets has dual bases over that of `l`, `m`, `m'` and the two unions,
by the traces of two split alphabets.

## Main results

* `FoamCat.hasDualBases_closedHom`: **the trace**.
-/

open MvPolynomial

noncomputable section

namespace FoamCat

variable (K : Type) [Field K] [CharZero K] {q n p t c s s' : ℕ}

/-- **The trace of the two unions of rungs.** -/
theorem hasDualBases_closedHom (hp : c + t = p) (hp' : s' + s = p) :
    HasDualBases (closedHom K q n p t c s s').toRingHom := by
  subst hp
  let e₁ : (Fin q ⊕ Fin n ⊕ Fin n ⊕ Fin (c + t)) ⊕ Fin (c + t) ≃
      Σ i, Fin (closedColour q n (c + t) i) :=
    { toFun := Sum.elim
        (Sum.elim (fun i => ⟨0, i⟩) (Sum.elim (fun i => ⟨1, i⟩)
          (Sum.elim (fun i => ⟨2, i⟩) fun i => ⟨4, i⟩))) fun i => ⟨3, i⟩
      invFun := fun x => match x with
        | ⟨0, i⟩ => .inl (.inl i)
        | ⟨1, i⟩ => .inl (.inr (.inl i))
        | ⟨2, i⟩ => .inl (.inr (.inr (.inl i)))
        | ⟨3, i⟩ => .inr i
        | ⟨4, i⟩ => .inl (.inr (.inr (.inr i)))
      left_inv := by rintro ((i | i | i | i) | i) <;> rfl
      right_inv := by rintro ⟨j, i⟩; fin_cases j <;> rfl }
  let e₂ : (Fin q ⊕ Fin n ⊕ Fin n ⊕ Fin (c + t)) ⊕ (Fin c ⊕ Fin t) ≃
      (Fin q ⊕ Fin n ⊕ Fin n ⊕ (Fin c ⊕ Fin t)) ⊕ Fin (s' + s) :=
    { toFun := Sum.elim
        (Sum.elim (fun i => .inl (.inl i)) (Sum.elim (fun i => .inl (.inr (.inl i)))
          (Sum.elim (fun i => .inl (.inr (.inr (.inl i)))) fun i => .inr (finCongr hp'.symm i))))
        fun i => .inl (.inr (.inr (.inr i)))
      invFun := Sum.elim
        (Sum.elim (fun i => .inl (.inl i)) (Sum.elim (fun i => .inl (.inr (.inl i)))
          (Sum.elim (fun i => .inl (.inr (.inr (.inl i)))) .inr)))
        fun i => .inl (.inr (.inr (.inr (finCongr hp' i))))
      left_inv := by rintro ((i | i | i | i) | i) <;> simp
      right_inv := by rintro ((i | i | i | i) | i) <;> simp }
  let e₃ : (Fin q ⊕ Fin n ⊕ Fin n ⊕ (Fin c ⊕ Fin t)) ⊕ (Fin s' ⊕ Fin s) ≃
      Σ i, Fin (openColour q n t c s s' i) :=
    { toFun := Sum.elim
        (Sum.elim (fun i => ⟨0, i⟩) (Sum.elim (fun i => ⟨1, i⟩)
          (Sum.elim (fun i => ⟨2, i⟩) (Sum.elim (fun i => ⟨4, i⟩) fun i => ⟨3, i⟩))))
        (Sum.elim (fun i => ⟨6, i⟩) fun i => ⟨5, i⟩)
      invFun := fun x => match x with
        | ⟨0, i⟩ => .inl (.inl i)
        | ⟨1, i⟩ => .inl (.inr (.inl i))
        | ⟨2, i⟩ => .inl (.inr (.inr (.inl i)))
        | ⟨3, i⟩ => .inl (.inr (.inr (.inr (.inr i))))
        | ⟨4, i⟩ => .inl (.inr (.inr (.inr (.inl i))))
        | ⟨5, i⟩ => .inr (.inr i)
        | ⟨6, i⟩ => .inr (.inl i)
      left_inv := by rintro ((i | i | i | i | i) | i | i) <;> rfl
      right_inv := by rintro ⟨j, i⟩; fin_cases j <;> rfl }
  have hren : ∀ {σ τ : Type} (f : σ ≃ τ),
      HasDualBases (renameEquiv K f).toAlgHom.toRingHom := fun f =>
    HasDualBases.of_bijective (renameEquiv K f).bijective
  have hu : ∀ (ρ : Type) (α β : ℕ), HasDualBases (unionLast K ρ α β).toRingHom := fun ρ α β =>
    (hasDualBases_unionHom α β).adjoin (fun y => unionLast_X_inl y) fun x => by simp [unionLast]
  have e : closedHom K q n (c + t) t c s s' =
      (((renameEquiv K e₃).toAlgHom.comp (unionLast K _ s' s)).comp
        ((renameEquiv K e₂).toAlgHom.comp (unionLast K _ c t))).comp
          (renameEquiv K e₁.symm).toAlgHom := by
    refine algHom_ext fun x => ?_
    obtain ⟨x, rfl⟩ := e₁.surjective x
    show closedHom K q n (c + t) t c s s' (X (e₁ x)) = rename e₃ (unionLast K _ s' s
      (rename e₂ (unionLast K _ c t (rename e₁.symm (X (e₁ x))))))
    rw [rename_X, Equiv.symm_apply_apply, closedHom, aeval_X]
    rcases x with (i | i | i | i) | i
    · rw [unionLast_X_inl, rename_X, show e₂ (.inl (.inl i)) = .inl (.inl i) from rfl,
        unionLast_X_inl, rename_X]
      rfl
    · rw [unionLast_X_inl, rename_X,
        show e₂ (.inl (.inr (.inl i))) = .inl (.inr (.inl i)) from rfl, unionLast_X_inl, rename_X]
      rfl
    · rw [unionLast_X_inl, rename_X,
        show e₂ (.inl (.inr (.inr (.inl i)))) = .inl (.inr (.inr (.inl i))) from rfl,
        unionLast_X_inl, rename_X]
      rfl
    · rw [unionLast_X_inl, rename_X,
        show e₂ (.inl (.inr (.inr (.inr i)))) = .inr (finCongr hp'.symm i) from rfl,
        rename_unionLast_X_inr (h := e₃)]
      rfl
    · rw [rename_unionLast_X_inr (h := e₂)]
      refine Eq.trans ?_ (congrFun (map_unionAlphabet
        ((rename e₃).comp (unionLast K _ s' s)).toRingHom _ _) i).symm
      show unionAlphabet _ _ _ i = unionAlphabet _ _ _ i
      congr 1 <;> funext j <;>
        simp only [Function.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
          AlgHom.comp_apply]
      · rw [show e₂ (.inr (.inl j)) = .inl (.inr (.inr (.inr (.inl j)))) from rfl, unionLast_X_inl,
          rename_X]
        rfl
      · rw [show e₂ (.inr (.inr j)) = .inl (.inr (.inr (.inr (.inr j)))) from rfl, unionLast_X_inl,
          rename_X]
        rfl
  rw [e]
  exact (((hren e₃).comp (hu _ _ _)).comp ((hren e₂).comp (hu _ _ _))).comp (hren e₁.symm)

end FoamCat
