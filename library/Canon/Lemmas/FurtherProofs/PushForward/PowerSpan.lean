/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherProofs.PushForward.PowerMultiples
import Canon.Lemmas.FurtherProofs.PushForward.RepMultiples
import Canon.Lemmas.FurtherProofs.PushForward.TrivialFactor

/-!
# Exterior products span

The representation ring of a power of a compact group is spanned by exterior products of classes of
the group.  So exterior products of twisted classes span, if the powers of one class generate.

## Main results

* `FurtherProofs.PushForward.mem_closure_character_eq_prod`: the representation ring of a power.
* `FurtherProofs.PushForward.surjective_powerMap`: exterior products span.
-/

noncomputable section

open scoped TensorProduct

namespace FurtherProofs.PushForward

open KTheory KTheory.ConjugationTwisting KTheory.CompactOperatorBundle

attribute [local instance high] CompactOperatorBundle.pullbackFramesAction

variable {G : Type*} [Group G] [TopologicalSpace G]

/-- Every class of representations is a difference of two representations. -/
theorem exists_eq_repClass_sub (r : equivariantK0 (1 : G →* (ℂ →ₐ[ℂ] ℂ))) :
    ∃ (k m : ℕ) (V : G →* Matrix (Fin k) (Fin k) ℂ) (hV : Continuous V)
      (W : G →* Matrix (Fin m) (Fin m) ℂ) (hW : Continuous W),
      r = repClass V hV - repClass W hW := by
  obtain ⟨n, m, ρ, hρ, e, he, heq, π, hπ, rfl⟩ := exists_eq_idemClass_sub_free r
  obtain ⟨k, ρ', hρ', heqv, -⟩ := exists_idemEquiv_free (q := (1 : G →* G))
    (χ := fun _ => (1 : ℂ)) hρ he (intertwines_trivial_iff.1 heq)
  exact ⟨k, m, ρ', hρ', π, hπ, congrArg (· - _)
    (idemClass_congr hρ hρ' he IsIdempotentElem.one heq intertwines_one heqv)⟩

variable [IsTopologicalGroup G] [CompactSpace G] [T2Space G]

/-- **The representation ring of a power** is spanned by exterior products. -/
theorem mem_closure_character_eq_prod (k : ℕ)
    (r : equivariantK0 (1 : (Fin k → G) →* (ℂ →ₐ[ℂ] ℂ))) :
    r ∈ AddSubgroup.closure {r' | ∃ s : Fin k → equivariantK0 (1 : G →* (ℂ →ₐ[ℂ] ℂ)),
      ∀ t, equivariantK0.character t r' = ∏ i, equivariantK0.character (t i) (s i)} := by
  induction k with
  | zero =>
    obtain ⟨k, m, V, hV, W, hW, rfl⟩ := exists_eq_repClass_sub r
    have h : repClass V hV - repClass W hW = ((k : ℤ) - m) • repOne (Fin 0 → G) := by
      refine equivariantK0.eq_of_character_eq fun t => ?_
      rw [Subsingleton.elim t 1, map_sub, map_zsmul, character_repOne, repClass, repClass,
        equivariantK0.character_idemClass_one, equivariantK0.character_idemClass_one]
      simp
    rw [h]
    refine zsmul_mem (AddSubgroup.subset_closure ?_) _
    exact ⟨isEmptyElim, fun t => (character_repOne t).trans (by simp)⟩
  | succ k ih =>
    let p := powerHom G (Fin.castSucc (n := k))
    let q := factorHom G (Fin.last k)
    have hpq : Function.Bijective fun u : Fin (k + 1) → G => (p u, q u) :=
      ⟨fun u v h => funext fun i => i.lastCases (congrArg Prod.snd h)
        fun i => congrFun (congrArg Prod.fst h) i,
        fun w => ⟨Fin.snoc w.1 w.2, Prod.ext
          (funext fun i => Fin.snoc_castSucc (α := fun _ => G) w.2 w.1 i)
          (Fin.snoc_last (α := fun _ => G) w.2 w.1)⟩⟩
    refine (AddSubgroup.closure_le _).2 ?_ (mem_closure_repAct_restrictMap p q hpq
      (σ := (1 : (Fin (k + 1) → G) →* (ℂ →ₐ[ℂ] ℂ))) (σ₁ := (1 : (Fin k → G) →* (ℂ →ₐ[ℂ] ℂ)))
      AlgEquiv.refl (fun _ _ => rfl) r)
    rintro _ ⟨m, V, hV, w, rfl⟩
    refine AddSubgroup.closure_induction (p := fun w _ => repAct _ (restrictMap _ _ w) ∈ _)
      (fun w hw => AddSubgroup.subset_closure ?_) ?_ (fun x y _ _ hx hy => ?_) (fun x _ hx => ?_)
      (ih w)
    · obtain ⟨s, hs⟩ := hw
      refine ⟨Fin.snoc s (repClass V hV), fun t => ?_⟩
      have h₁ : equivariantK0.character t (repClass (V.comp q.toMonoidHom)
          (hV.comp (map_continuous q))) = equivariantK0.character (q t) (repClass V hV) := by
        rw [repClass, repClass, equivariantK0.character_idemClass_one,
          equivariantK0.character_idemClass_one]
        rfl
      refine (character_repAct _ _ _).trans ((congrArg₂ (· * ·) h₁
        ((equivariantK0.character_restrictMap (map_continuous p) t w).trans (hs _))).trans ?_)
      rw [Fin.prod_univ_castSucc, mul_comm]
      simp only [Fin.snoc_castSucc, Fin.snoc_last]
      rfl
    · rw [map_zero, map_zero]
      exact zero_mem _
    · rw [map_add, map_add]
      exact add_mem hx hy
    · rw [map_neg, map_neg]
      exact neg_mem hx

variable {H P : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [Nontrivial H] [TopologicalSpace P] [MulAction G P]
  {τ : CompactOperatorBundle G (Conjugation G) H P} {d : ℕ}

/-- **Exterior products span**, if the powers of one class generate. -/
theorem surjective_powerMap {T : PowerSystem τ d}
    {Ψ : ∀ k, (⨂[ℤ]^k (τ.TwistedKDegree d)) →ₗ[ℤ] T.CirclesK k}
    (hΨ : ∀ k x z, T.IsPowerClass k x z ↔ z = Ψ k (PiTensorProduct.tprod ℤ x))
    {x₁ : τ.TwistedKDegree d} (h : ∀ k (x : T.CirclesK k), ∃ r, x.val =
      repAct r (Ψ k (PiTensorProduct.tprod ℤ fun _ => x₁)).val) (k : ℕ) :
    Function.Surjective (Ψ k) := by
  let E := Ψ k (PiTensorProduct.tprod ℤ fun _ => x₁)
  let S : AddSubgroup (equivariantK0 (1 : (Fin k → G) →* (ℂ →ₐ[ℂ] ℂ))) :=
    (((T.twisting k).twistedK.subtype.comp (Ψ k).toAddMonoidHom).range).comap (repAct.flip E.val)
  have key : ∀ r, ∃ w, (Ψ k w).val = repAct r E.val := fun r => by
    refine (AddSubgroup.closure_le S).2 (fun r hr => ?_) (mem_closure_character_eq_prod k r)
    obtain ⟨s, hs⟩ := hr
    let y : Fin k → τ.TwistedKDegree d := fun i =>
      ⟨repAct (s i) x₁.val, repAct_mem_twistedK x₁.2 (s i)⟩
    obtain ⟨r', hr', hc⟩ := exists_repAct_power T (x := y) (fun _ => rfl) ((hΨ k y _).2 rfl)
      ((hΨ k _ E).2 rfl)
    exact ⟨_, hr'.trans (congrArg (fun r => repAct r E.val)
      (equivariantK0.eq_of_character_eq fun t => (hc t).trans (hs t).symm))⟩
  intro x
  obtain ⟨r, hr⟩ := h k x
  obtain ⟨w, hw⟩ := key r
  exact ⟨w, Subtype.ext (hw.trans hr.symm)⟩

end FurtherProofs.PushForward
