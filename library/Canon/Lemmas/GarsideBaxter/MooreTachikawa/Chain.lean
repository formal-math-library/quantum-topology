/-
Chains of trinions.
-/
import Canon.Lemmas.GarsideBaxter.MooreTachikawa.Trinion
import Canon.Lemmas.GarsideBaxter.MooreTachikawa.JoinAssoc
import Mathlib.GroupTheory.Perm.Sign

/-!
# Chains of trinions

The algebra of a chain of `n - 2` trinions has `n` legs; for `n ≤ 2` trinions are capped.  It is
symmetric in all its legs.

## Main definitions

* `GarsideBaxter.MooreTachikawa.Trinion.chain D n`: the chain with `n` legs.

## Main results

* `GarsideBaxter.MooreTachikawa.Trinion.chain_symm`: chains are symmetric.
-/

noncomputable section

open RightComodule TensorProduct
open HamiltonianAlgebra (isomorphic_iff)

namespace GarsideBaxter.MooreTachikawa

variable {G : ComplexAlgebraicGroup} {α α' β β' γ γ' : Type}

/-- Relabelling twice is relabelling along the composite. -/
theorem reindex_reindex (X : HamiltonianAlgebra fun _ : α ↦ G) (σ : β ≃ α) (τ : γ ≃ β) :
    ((X.reindex σ).reindex τ).Isomorphic (X.reindex (τ.trans σ)) :=
  isomorphic_iff.2 ⟨AlgEquiv.refl, fun _ _ ↦ rfl, fun _ _ _ ↦ rfl, fun _ _ ↦ rfl⟩

/-- Relabelling along the identity changes nothing. -/
theorem reindex_refl (X : HamiltonianAlgebra fun _ : α ↦ G) :
    X.Isomorphic (X.reindex (Equiv.refl α)) :=
  isomorphic_iff.2 ⟨AlgEquiv.refl, fun _ _ ↦ rfl, fun _ _ _ ↦ rfl, fun _ _ ↦ rfl⟩

/-- Isomorphic algebras stay isomorphic when relabelled. -/
theorem isomorphic_reindex {X X' : HamiltonianAlgebra fun _ : α ↦ G} (h : X.Isomorphic X')
    (σ : β ≃ α) : (X.reindex σ).Isomorphic (X'.reindex σ) := by
  obtain ⟨f, hf, hact, hmom⟩ := isomorphic_iff.1 h
  exact isomorphic_iff.2 ⟨f, hf, fun i ↦ hact (σ i), fun i ↦ hmom (σ i)⟩

/-- Symmetries of the factors permute the legs of a join. -/
theorem IsJoin.symm {θ : GroupInvolution G} {X : HamiltonianAlgebra fun _ : α ↦ G}
    {Y : HamiltonianAlgebra fun _ : β ↦ G}
    {Z : HamiltonianAlgebra fun _ : γ ↦ G} {a : α} {b : β} {e : γ → α ⊕ β}
    (h : IsJoin θ X Y a b e Z) {σ : Equiv.Perm α} {τ : Equiv.Perm β} (ρ : Equiv.Perm γ)
    (hX : X.Isomorphic (X.reindex σ)) (hY : Y.Isomorphic (Y.reindex τ)) (ha : σ a = a)
    (hb : τ b = b) (he : ∀ c, (e c).map σ τ = e (ρ c)) : Z.Isomorphic (Z.reindex ρ) := by
  refine h.isomorphic ?_
  have h' := ((h.reindex ρ).reindex_left (e' := fun c ↦ (e c).map id τ) ha fun c ↦ ?_).reindex_right
    (b' := b) (e' := e) hb fun c ↦ rfl
  · exact h'.of_isomorphic_source hX hY
  · rw [Sum.map_map, Function.comp_id, Function.id_comp]
    exact he c

/-- The legs of a chain extended by a trinion: all but the last two are old. -/
def chainLegs (m : ℕ) : Fin (m + 2) → Fin (m + 1) ⊕ Fin 3 :=
  Fin.lastCases (Sum.inr 2) (Fin.lastCases (Sum.inr 1) fun x ↦ Sum.inl x.castSucc)

/-- The last leg is the last of the new trinion. -/
@[simp]
theorem chainLegs_last (m : ℕ) : chainLegs m (Fin.last (m + 1)) = Sum.inr 2 := by
  simp [chainLegs]

/-- The leg before the last is the middle one of the new trinion. -/
@[simp]
theorem chainLegs_castSucc_last (m : ℕ) :
    chainLegs m (Fin.last m).castSucc = Sum.inr 1 := by
  simp [chainLegs]

/-- The other legs are old. -/
@[simp]
theorem chainLegs_castSucc_castSucc (m : ℕ) (x : Fin m) :
    chainLegs m x.castSucc.castSucc = Sum.inl x.castSucc := by
  simp [chainLegs]

/-- The legs of an extended chain form a pairing. -/
theorem isJoinPairing_chainLegs (m : ℕ) :
    IsJoinPairing (Fin.last m) (0 : Fin 3) (chainLegs m) := by
  refine IsJoinPairing.of_injective (fun x y hxy ↦ ?_) (fun c ↦ ?_) (by simp)
  · induction x using Fin.lastCases with
    | last =>
      induction y using Fin.lastCases with
      | last => rfl
      | cast y => induction y using Fin.lastCases <;> simp at hxy
    | cast x =>
      induction y using Fin.lastCases with
      | last => induction x using Fin.lastCases <;> simp at hxy
      | cast y =>
        induction x using Fin.lastCases <;> induction y using Fin.lastCases <;> simp_all
  · induction c using Fin.lastCases with
    | last => simp
    | cast c =>
      induction c using Fin.lastCases with
      | last => simp
      | cast c => simp [(Fin.castSucc_lt_last c).ne]

/-- The legs of a capped trinion. -/
def cappedLegs : Fin 2 → Fin 3 ⊕ Unit := ![Sum.inl 0, Sum.inl 1]

/-- The legs of a capped trinion form a pairing. -/
theorem isJoinPairing_cappedLegs : IsJoinPairing (2 : Fin 3) () cappedLegs := by
  refine IsJoinPairing.of_injective (fun x y hxy ↦ ?_) (fun c ↦ ?_) (by simp)
  · fin_cases x <;> fin_cases y <;> simp_all [cappedLegs]
  · fin_cases c <;> simp [cappedLegs]

/-- Two caps leave no leg. -/
theorem isJoinPairing_caps : IsJoinPairing () () (Fin.elim0 : Fin 0 → Unit ⊕ Unit) :=
  IsJoinPairing.of_injective (fun x ↦ x.elim0) (fun c ↦ c.elim0) (by simp)

namespace Trinion

variable (D : Trinion G) [Algebra.Smooth ℂ G.functions]

/-- The chain of trinions with `n` legs, capped for `n ≤ 2`. -/
def chain : (n : ℕ) → HamiltonianAlgebra fun _ : Fin n ↦ G
  | 0 =>
    (exists_isJoin D.involution D.cap D.cap (a := ()) (b := ())
      isJoinPairing_caps.injective).choose
  | 1 => D.cap.reindex finOneEquiv
  | 2 => (exists_isJoin D.involution D.pants D.cap isJoinPairing_cappedLegs.injective).choose
  | 3 => D.pants
  | n + 4 =>
    (exists_isJoin D.involution (chain (n + 3)) D.pants
      (isJoinPairing_chainLegs (n + 2)).injective).choose

/-- The defining join of the chain without legs. -/
theorem isJoin_chain_zero : IsJoin D.involution D.cap D.cap () () Fin.elim0 (D.chain 0) := by
  rw [chain]
  exact (exists_isJoin D.involution D.cap D.cap isJoinPairing_caps.injective).choose_spec

/-- The defining join of the chain with two legs. -/
theorem isJoin_chain_two : IsJoin D.involution D.pants D.cap 2 () cappedLegs (D.chain 2) := by
  rw [chain]
  exact (exists_isJoin D.involution D.pants D.cap isJoinPairing_cappedLegs.injective).choose_spec

/-- The defining join of the longer chains. -/
theorem isJoin_chain_succ (n : ℕ) :
    IsJoin D.involution (D.chain (n + 3)) D.pants (Fin.last (n + 2)) 0 (chainLegs (n + 2))
      (D.chain (n + 4)) := by
  conv => arg 7; rw [chain]
  exact (exists_isJoin D.involution (D.chain (n + 3)) D.pants
    (isJoinPairing_chainLegs (n + 2)).injective).choose_spec

/-- Chains are reduced. -/
theorem isReduced_chain : ∀ n, IsReduced (D.chain n).carrier
  | 0 => IsTwistedContraction.isReduced D.isJoin_chain_zero
  | 1 => by rw [chain]; exact D.isReduced_cap
  | 2 => IsTwistedContraction.isReduced D.isJoin_chain_two
  | 3 => by rw [chain]; exact D.isReduced_pants
  | n + 4 => IsContraction.isReduced (D.isJoin_chain_succ n)

variable {μ : G.functions →ₗ[ℂ] ℂ}

/-- Chains are of finite type. -/
theorem finiteType_chain (hμ : IsNormalizedIntegral μ) :
    ∀ n, Algebra.FiniteType ℂ (D.chain n).carrier
  | 0 =>
    have := D.finiteType_cap
    have := finiteType_prod (X := D.cap) (Y := D.cap)
    IsTwistedContraction.finiteType hμ (injective_pairs isJoinPairing_caps.injective)
      D.isJoin_chain_zero
  | 1 => by rw [chain]; exact D.finiteType_cap
  | 2 =>
    have := D.finiteType_cap
    have := D.finiteType_pants
    have := finiteType_prod (X := D.pants) (Y := D.cap)
    IsTwistedContraction.finiteType hμ (injective_pairs isJoinPairing_cappedLegs.injective)
      D.isJoin_chain_two
  | 3 => by rw [chain]; exact D.finiteType_pants
  | n + 4 =>
    have := finiteType_chain hμ (n + 3)
    have := D.finiteType_pants
    have := finiteType_prod (X := D.chain (n + 3)) (Y := D.pants)
    IsTwistedContraction.finiteType hμ (injective_pairs (isJoinPairing_chainLegs (n + 2)).injective)
      (D.isJoin_chain_succ n)

/-- The legs of a chain extended by two trinions at once. -/
def twoStepLegs (m : ℕ) : Fin (m + 3) → Fin (m + 1) ⊕ Fin 4 :=
  Fin.lastCases (Sum.inr 3) (Fin.lastCases (Sum.inr 2)
    (Fin.lastCases (Sum.inr 1) fun x ↦ Sum.inl x.castSucc))

/-- The middle swap at the end of a chain. -/
theorem chain_swap (hμ : IsNormalizedIntegral μ) (n : ℕ) :
    (D.chain (n + 4)).Isomorphic ((D.chain (n + 4)).reindex
      (Equiv.swap (Fin.last (n + 1)).castSucc.castSucc (Fin.last (n + 2)).castSucc)) := by
  rcases n with _ | k
  · have h := D.isJoin_chain_succ 0
    rw [chain] at h
    have he : chainLegs 2 = ![Sum.inl 0, Sum.inl 1, Sum.inr 1, Sum.inr 2] := by decide
    exact D.pants_swap _ (he ▸ h)
  have := D.finiteType_pants
  have := D.isReduced_pants
  have := D.finiteType_chain hμ (k + 3)
  have := D.isReduced_chain (k + 3)
  have hV : IsJoin D.involution D.pants D.pants 2 0 (chainLegs 2) (D.chain 4) := by
    have := D.isJoin_chain_succ 0
    rwa [chain] at this
  have hpair : IsJoinPairing (Fin.last (k + 2)) (0 : Fin 4) (twoStepLegs (k + 2)) := by
    refine IsJoinPairing.of_injective (fun x y hxy ↦ ?_) (fun c ↦ ?_) (by simp)
    · have key : ∀ x, Sum.elim Fin.val (fun t : Fin 4 ↦ k + 1 + (t : ℕ)) (twoStepLegs (k + 2) x) =
          (x : ℕ) := fun x ↦ by
        induction x using Fin.lastCases with
        | last => simp [twoStepLegs]
        | cast x =>
          induction x using Fin.lastCases with
          | last => simp [twoStepLegs]
          | cast x => induction x using Fin.lastCases <;> simp [twoStepLegs]
      exact Fin.ext ((key x).symm.trans ((congrArg _ hxy).trans (key y)))
    · induction c using Fin.lastCases with
      | last => simp [twoStepLegs]
      | cast c =>
        induction c using Fin.lastCases with
        | last => simp [twoStepLegs]
        | cast c =>
          induction c using Fin.lastCases with
          | last => simp [twoStepLegs]
          | cast c => simp [twoStepLegs, (Fin.castSucc_lt_last c).ne]
  obtain ⟨Q, hQ⟩ := exists_isJoin D.involution (D.chain (k + 3)) (D.chain 4) hpair.injective
  have hiso := IsJoin.assoc (d := (0 : Fin 3)) (v := (0 : Fin 4)) (b := (0 : Fin 3))
    (c := (2 : Fin 3)) hμ (D.isJoin_chain_succ k) (D.isJoin_chain_succ (k + 1)) hV hQ
    (chainLegs_last (k + 2)) (by decide) (isJoinPairing_chainLegs (k + 2)).injective
    (isJoinPairing_chainLegs (k + 3)).injective (isJoinPairing_chainLegs 2).injective
    hpair.injective fun x ↦ ?_
  · refine (hQ.of_isomorphic (isomorphic_symm hiso)).symm (σ := Equiv.refl _)
      (τ := Equiv.swap 1 2) _ (reindex_refl _) ?_ rfl (by decide) fun c ↦ ?_
    · exact D.pants_swap _ (by
        have he : chainLegs 2 = ![Sum.inl 0, Sum.inl 1, Sum.inr 1, Sum.inr 2] := by decide
        exact he ▸ hV)
    · induction c using Fin.lastCases with
      | last =>
        rw [Equiv.swap_apply_of_ne_of_ne] <;> simp [twoStepLegs, Fin.ext_iff]
        decide
      | cast c =>
        induction c using Fin.lastCases with
        | last => rw [Equiv.swap_apply_right]; simp [twoStepLegs]
        | cast c =>
          induction c using Fin.lastCases with
          | last => rw [Equiv.swap_apply_left]; simp [twoStepLegs]
          | cast c =>
            have := c.isLt
            rw [Equiv.swap_apply_of_ne_of_ne] <;>
              simp [twoStepLegs, Fin.ext_iff] <;> omega
  · induction x using Fin.lastCases with
    | last => simp [twoStepLegs]; decide
    | cast x =>
      induction x using Fin.lastCases with
      | last => simp [twoStepLegs]; decide
      | cast x =>
        induction x using Fin.lastCases with
        | last => simp [twoStepLegs]; decide
        | cast x => simp [twoStepLegs]

/-- Chains are symmetric. -/
theorem chain_symm (hμ : IsNormalizedIntegral μ) :
    ∀ n (σ : Equiv.Perm (Fin n)), (D.chain n).Isomorphic ((D.chain n).reindex σ)
  | 0, σ => Subsingleton.elim (Equiv.refl _) σ ▸ reindex_refl _
  | 1, σ => Subsingleton.elim (Equiv.refl _) σ ▸ reindex_refl _
  | 2, σ => by
    obtain rfl | rfl : σ = Equiv.refl _ ∨ σ = Equiv.swap 0 1 := by revert σ; decide
    · exact reindex_refl _
    · refine D.isJoin_chain_two.symm (σ := Equiv.swap 0 1) (τ := Equiv.refl _) _
        (D.pants_symm _) (reindex_refl _) (by decide) rfl fun c ↦ ?_
      fin_cases c <;> rfl
  | 3, σ => by rw [chain]; exact D.pants_symm σ
  | n + 4, σ => by
    let S : Submonoid (Equiv.Perm (Fin (n + 4))) :=
      { carrier := {τ | (D.chain (n + 4)).Isomorphic ((D.chain (n + 4)).reindex τ)}
        one_mem' := reindex_refl _
        mul_mem' := fun {τ τ'} hτ hτ' ↦ isomorphic_trans hτ'
          (isomorphic_trans (isomorphic_reindex hτ τ') (reindex_reindex _ τ τ')) }
    suffices h : ∀ i : Fin (n + 3), Equiv.swap i.castSucc i.succ ∈ S by
      have hle : Submonoid.closure
          (Set.range fun i : Fin (n + 3) ↦ Equiv.swap i.castSucc i.succ) ≤ S :=
        Submonoid.closure_le.2 (Set.range_subset_iff.2 h)
      rw [Equiv.Perm.mclosure_swap_castSucc_succ] at hle
      exact hle (Submonoid.mem_top σ)
    intro i
    induction i using Fin.lastCases with
    | last =>
      refine (D.isJoin_chain_succ n).symm (σ := Equiv.refl _) (τ := Equiv.swap 1 2) _
        (reindex_refl _) (D.pants_symm _) rfl (by decide) fun c ↦ ?_
      induction c using Fin.lastCases with
      | last =>
        rw [show (Fin.last (n + 2)).succ = Fin.last (n + 3) from Fin.succ_last _,
          Equiv.swap_apply_right]
        simp
      | cast c =>
        induction c using Fin.lastCases with
        | last =>
          rw [Equiv.swap_apply_left, show (Fin.last (n + 2)).succ = Fin.last (n + 3) from
            Fin.succ_last _]
          simp
        | cast c =>
          have := c.isLt
          rw [Equiv.swap_apply_of_ne_of_ne] <;> simp [Fin.ext_iff] <;>
            omega
    | cast i =>
      induction i using Fin.lastCases with
      | last =>
        rw [show (Fin.last (n + 1)).castSucc.succ = (Fin.last (n + 2)).castSucc from
          Fin.ext rfl]
        exact D.chain_swap hμ n
      | cast i =>
        have := i.isLt
        refine (D.isJoin_chain_succ n).symm
          (σ := Equiv.swap i.castSucc.castSucc i.succ.castSucc)
          (τ := Equiv.refl _) _ (chain_symm hμ (n + 3) _) (reindex_refl _) ?_ rfl fun c ↦ ?_
        · exact Equiv.swap_apply_of_ne_of_ne (by simp [Fin.ext_iff]; omega)
            (by simp [Fin.ext_iff]; omega)
        induction c using Fin.lastCases with
        | last => rw [Equiv.swap_apply_of_ne_of_ne (a := _) (b := _)] <;>
            simp [Fin.ext_iff] <;> omega
        | cast c =>
          induction c using Fin.lastCases with
          | last => rw [Equiv.swap_apply_of_ne_of_ne] <;> simp [Fin.ext_iff] <;> omega
          | cast c =>
            have hρ : Equiv.swap i.castSucc.castSucc.castSucc i.castSucc.castSucc.succ
                c.castSucc.castSucc =
                (Equiv.swap i.castSucc i.succ c).castSucc.castSucc :=
              (((Fin.castSucc_injective _).comp (Fin.castSucc_injective _)).map_swap
                i.castSucc i.succ c).symm
            rw [hρ, chainLegs_castSucc_castSucc, chainLegs_castSucc_castSucc, Sum.map_inl,
              (Fin.castSucc_injective (n + 2)).map_swap i.castSucc i.succ c]

end Trinion

end GarsideBaxter.MooreTachikawa
