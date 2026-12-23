/-
Generators of a free factor.
-/
import Canon.Lemmas.GroupTheory.FreeGroupHopfian
import Mathlib.Tactic.Ring

/-!
# Generators of a free factor

Let `E` be a free group of rank `2g + 2` and the free product of a group `G` and a free group of rank two.
If `2g` elements of `G` are a part of a free basis of `E`, they generate `G`.  This follows by counting
the homomorphisms to finite groups, as `G` is residually finite.
-/

open Function

namespace FreeGroup

variable {G E : Type*} [Group G] [Group E] {g : ℕ}

/-- The elements of a free factor that are a part of a free basis of the right size generate the
factor. -/
theorem surjective_lift_of_freeFactor (e : FreeGroup (Fin (g + 1) ⊕ Fin (g + 1)) ≃* E) {j : G →* E}
    (hj : Injective j) {a b : E}
    (h : ∀ (m : ℕ) (f : G →* Equiv.Perm (Fin m)) (x y : Equiv.Perm (Fin m)),
      ∃! k : E →* Equiv.Perm (Fin m), k.comp j = f ∧ k a = x ∧ k b = y)
    {c : Fin g ⊕ Fin g → G} (hc : ∀ s, j (c s) = e (.of (s.map Fin.castSucc Fin.castSucc))) :
    Surjective (lift c) := by
  let p : G →* FreeGroup (Fin g ⊕ Fin g) := ((lift (Sum.elim (Fin.lastCases 1 fun i => .of (.inl i))
    (Fin.lastCases 1 fun i => .of (.inr i)))).comp e.symm.toMonoidHom).comp j
  have hp : ∀ x, p (lift c x) = x := fun x => by
    refine DFunLike.congr_fun (f := p.comp (lift c)) (g := MonoidHom.id _) (ext_hom _ _ fun s => ?_) x
    simp only [p, MonoidHom.comp_apply, lift_apply_of, hc]
    rcases s with s | s <;> simp
  have hinj : Injective p := by
    refine (injective_iff_map_eq_one p).2 fun γ hγ => by_contra fun hne => ?_
    obtain ⟨m, q, hq⟩ := exists_perm_ne_one (w := e.symm (j γ)) (by simpa using hj.ne hne)
    let Q := Equiv.Perm (Fin m)
    have h1 : Bijective fun k : E →* Q => (k.comp j, k a, k b) := by
      refine ⟨fun k k' hk => ?_, fun ⟨f, x, y⟩ => ?_⟩
      · obtain ⟨e1, e2⟩ := Prod.ext_iff.1 hk
        obtain ⟨e2, e3⟩ := Prod.ext_iff.1 e2
        exact (h m _ _ _).unique ⟨rfl, rfl, rfl⟩ ⟨e1.symm, e2.symm, e3.symm⟩
      · obtain ⟨k, ⟨e1, e2, e3⟩, -⟩ := h m f x y
        exact ⟨k, Prod.ext e1 (Prod.ext e2 e3)⟩
    have h2 : Nat.card (E →* Q) = Nat.card Q ^ (2 * g + 2) := by
      rw [Nat.card_congr (e.monoidHomCongrLeftEquiv.symm.trans lift.symm), Nat.card_fun]
      simp
      ring_nf
    have h3 : Nat.card (FreeGroup (Fin g ⊕ Fin g) →* Q) = Nat.card Q ^ (2 * g) := by
      rw [Nat.card_congr lift.symm, Nat.card_fun]
      simp
      ring_nf
    have h4 : Nat.card (G →* Q) = Nat.card Q ^ (2 * g) := by
      rw [Nat.card_congr (.ofBijective _ h1), Nat.card_prod, Nat.card_prod] at h2
      have := Nat.card_pos (α := Q)
      refine Nat.eq_of_mul_eq_mul_right (mul_pos this this) (h2.trans ?_)
      ring
    have : Finite (G →* Q) := Nat.finite_of_card_ne_zero (h4 ▸ (pow_pos Nat.card_pos _).ne')
    have h5 : Bijective fun f : FreeGroup (Fin g ⊕ Fin g) →* Q => f.comp p :=
      Injective.bijective_of_nat_card_le
        (fun f f' hf => (MonoidHom.cancel_right fun x => ⟨_, hp x⟩).1 hf) (h4.trans h3.symm).le
    obtain ⟨f, hf⟩ := h5.2 ((q.comp e.symm.toMonoidHom).comp j)
    refine hq ((DFunLike.congr_fun hf γ).symm.trans ?_)
    simp [hγ]
  exact fun γ => ⟨p γ, hinj (hp _)⟩

end FreeGroup
