import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FiniteTypeFoundations.JohnsonKernel.Words

/-!
# Conjugations modulo the surface word

An automorphism `α` fixing the surface word realises the word `w` when it is the conjugation by
`w` modulo the normal closure of the surface word.  The words realised in a subgroup form a
subgroup, stable under the stabiliser if the subgroup is normal.  In genus at least two every
word is realised; and if a normal subgroup holds the twists about the curves that bound the first
handle and all but the last handle, then it realises every product of commutators.
-/

open scoped commutatorElement

open QuotientGroup (mk)

namespace FurtherProofs.DInvariant.FiniteTypeFoundations.JohnsonKernel

open FurtherProofs.DInvariant.Surface.Johnson (wordStabilizer genA genB autOfImages)

open FurtherProofs.DInvariant.FiniteTypeFoundations.MoritaCore (Aut Vec cl)
open _root_.FiniteTypeFoundations.MoritaCore (quadraticLift freeClass)

variable {g n : ℕ}

variable (g) in
/-- The normal closure of the surface word. -/
@[reducible] def wordClosure : Subgroup (FreeGroup (Fin g ⊕ Fin g)) :=
  Subgroup.normalClosure {Surface.surfaceRelator g}

/-- The automorphism is the conjugation by `w` modulo the normal closure of the surface word. -/
def Realises (α : wordStabilizer g) (w : FreeGroup (Fin g ⊕ Fin g)) : Prop :=
  ∀ z, (w * z * w⁻¹)⁻¹ * (α : Aut g) z ∈ wordClosure g

/-- Realisation as an equation in the surface group. -/
theorem realises_iff {α : wordStabilizer g} {w : FreeGroup (Fin g ⊕ Fin g)} :
    Realises α w ↔
      ∀ z, (mk ((α : Aut g) z) : _ ⧸ wordClosure g) = mk w * mk z * (mk w)⁻¹ := by
  simp only [Realises, ← QuotientGroup.mk_mul, ← QuotientGroup.mk_inv]
  exact forall_congr' fun z => (QuotientGroup.eq.symm.trans eq_comm)

/-- It suffices to check realisation on the generators. -/
theorem realises_of_gen {α : wordStabilizer g} {w : FreeGroup (Fin g ⊕ Fin g)}
    (h : ∀ a, (mk ((α : Aut g) (FreeGroup.of a)) : _ ⧸ wordClosure g) =
      mk w * mk (FreeGroup.of a) * (mk w)⁻¹) : Realises α w :=
  realises_iff.2 fun z => DFunLike.congr_fun
    (FreeGroup.ext_hom ((QuotientGroup.mk' (wordClosure g)).comp (α : Aut g).toMonoidHom)
      ((MulAut.conj (mk w : _ ⧸ wordClosure g)).toMonoidHom.comp (QuotientGroup.mk' _))
      fun a => h a) z

/-- An automorphism fixing the surface word is defined on the surface group. -/
theorem mk_apply_congr (β : wordStabilizer g) {x y : FreeGroup (Fin g ⊕ Fin g)}
    (h : (mk x : _ ⧸ wordClosure g) = mk y) :
    (mk ((β : Aut g) x) : _ ⧸ wordClosure g) = mk ((β : Aut g) y) := by
  have hle : wordClosure g ≤ (wordClosure g).comap (β : Aut g).toMonoidHom :=
    Subgroup.normalClosure_le_normal (Set.singleton_subset_iff.2 (by
      rw [SetLike.mem_coe, Subgroup.mem_comap, MulEquiv.coe_toMonoidHom,
        show (β : Aut g) (Surface.surfaceRelator g) = Surface.surfaceRelator g from β.2]
      exact Subgroup.subset_normalClosure rfl))
  rw [QuotientGroup.eq] at h ⊢
  simpa using hle h

/-- **The words realised in a subgroup.** -/
def realisedWords (S : Subgroup (wordStabilizer g)) : Subgroup (FreeGroup (Fin g ⊕ Fin g)) where
  carrier := {w | ∃ α ∈ S, Realises α w}
  one_mem' := ⟨1, one_mem _, realises_iff.2 fun z => by simp⟩
  mul_mem' := fun {v w} ⟨α, hα, hv⟩ ⟨β, hβ, hw⟩ => ⟨α * β, mul_mem hα hβ, realises_iff.2 fun z => by
    have h1 := mk_apply_congr α (x := (β : Aut g) z) (y := w * z * w⁻¹)
      (by rw [realises_iff.1 hw z]; rfl)
    rw [Subgroup.coe_mul, MulAut.mul_apply, h1, realises_iff.1 hv]
    simp [mul_assoc]⟩
  inv_mem' := fun {w} ⟨α, hα, hw⟩ => ⟨α⁻¹, inv_mem hα, realises_iff.2 fun z => by
    have h1 := realises_iff.1 hw ((α : Aut g)⁻¹ z)
    rw [MulAut.apply_inv_self] at h1
    rw [InvMemClass.coe_inv, h1, QuotientGroup.mk_inv]
    group⟩

/-- An element that conjugates a subgroup into itself maps the words realised in it to
themselves. -/
theorem apply_mem_realisedWords_of_conj {S : Subgroup (wordStabilizer g)} {β : wordStabilizer g}
    (hβ : ∀ α ∈ S, β * α * β⁻¹ ∈ S) {w : FreeGroup (Fin g ⊕ Fin g)}
    (hw : w ∈ realisedWords S) : (β : Aut g) w ∈ realisedWords S := by
  obtain ⟨α, hα, hw⟩ := hw
  refine ⟨β * α * β⁻¹, hβ α hα, realises_iff.2 fun z => ?_⟩
  simp only [Subgroup.coe_mul, InvMemClass.coe_inv, MulAut.mul_apply]
  rw [mk_apply_congr β (y := w * (β : Aut g)⁻¹ z * w⁻¹) (realises_iff.1 hw _), map_mul, map_mul,
    map_inv, MulAut.apply_inv_self]
  rfl

/-- The images of the generators under the push of the loop `a 0` or its inverse. -/
def pushImages (n : ℕ) (e : Bool) : Fin (n + 1) ⊕ Fin (n + 1) →
    FreeGroup (Fin (n + 1) ⊕ Fin (n + 1)) :=
  let Y := genB 0 * (genA 0)⁻¹ * (genB 0)⁻¹ *
    FreeGroup.map (behind n) (Surface.surfaceRelator n)
  let q := if e then Y else Y⁻¹
  Sum.elim (fun j => if j = 0 then genA j else q * genA j * q⁻¹)
    (fun j => if j = 0 then q * genB j else q * genB j * q⁻¹)

/-- A lift that conjugates the handles behind the first conjugates their words. -/
theorem lift_pushImages_map (e : Bool) (u : FreeGroup (Fin n ⊕ Fin n)) :
    FreeGroup.lift (pushImages n e) (FreeGroup.map (behind n) u) =
      MulAut.conj (pushImages n e (.inr 0) * (genB 0)⁻¹) (FreeGroup.map (behind n) u) := by
  refine DFunLike.congr_fun (f := (FreeGroup.lift (pushImages n e)).comp
    (FreeGroup.map (behind n))) (g := (MulAut.conj _).toMonoidHom.comp
      (FreeGroup.map (behind n))) (FreeGroup.ext_hom _ _ fun a => ?_) u
  rcases a with i | i <;> cases e <;>
    simp [pushImages, behind, Fin.succ_ne_zero, genA, genB, mul_assoc]

/-- The two tables of the push are inverse to each other. -/
theorem lift_pushImages (e : Bool) (x : Fin (n + 1) ⊕ Fin (n + 1)) :
    FreeGroup.lift (pushImages n e) (pushImages n (!e) x) = FreeGroup.of x := by
  have hC := lift_pushImages_map (n := n) e (Surface.surfaceRelator n)
  rcases x with j | j <;> by_cases hj : j = 0 <;> cases e <;>
    simp [pushImages, genA, genB, hj, map_mul, map_inv, MulAut.conj_apply] at hC ⊢ <;>
    simp [hC] <;> group

/-- The push of the loop `a 0`: the handles behind the first are conjugated by a word equal to
`(a 0)⁻¹` in the surface group. -/
def handlePush (n : ℕ) : wordStabilizer (n + 1) :=
  ⟨autOfImages (pushImages n true) (pushImages n false)
      (fun x => lift_pushImages false x) (fun x => lift_pushImages true x), by
    rw [MulAction.mem_stabilizer_iff, MulAut.smul_def]
    show FreeGroup.lift (pushImages n true) _ = _
    rw [surfaceRelator_succ, map_mul, lift_pushImages_map, map_commutatorElement]
    simp [pushImages, genA, genB, commutatorElement_def]
    group⟩

/-- The push realises `(a 0)⁻¹` after the twist `alpha 0`. -/
theorem realises_handlePush (n : ℕ) : Realises (handlePush n * alpha 0) (genA 0)⁻¹ := by
  have hz : (mk (Surface.surfaceRelator (n + 1)) : _ ⧸ wordClosure (n + 1)) = 1 :=
    (QuotientGroup.eq_one_iff _).2 (Subgroup.subset_normalClosure rfl)
  have hC : (mk (FreeGroup.map (behind n) (Surface.surfaceRelator n)) : _ ⧸ wordClosure (n + 1)) =
      mk (genB 0) * mk (genA 0) * (mk (genB 0))⁻¹ * (mk (genA 0))⁻¹ := by
    have h := (congrArg (QuotientGroup.mk' (wordClosure (n + 1)))
      (surfaceRelator_succ (n := n))).symm.trans hz
    rw [map_mul, map_commutatorElement, mul_eq_one_iff_inv_eq, commutatorElement_inv,
      commutatorElement_def] at h
    exact h.symm
  refine realises_of_gen fun a => ?_
  rcases a with j | j <;> by_cases hj : j = 0
  all_goals simp [handlePush, pushImages, hj, alpha_beta_gen, genA, genB] at hC ⊢
  all_goals simp [hC, mul_assoc]

end FurtherProofs.DInvariant.FiniteTypeFoundations.JohnsonKernel
