/-
The framed local system of a framed representation, given by words in its values.
-/
import Canon.Lemmas.FockGoncharov.ModuliStack.Represents

/-!
# Systems given by words

Every framed representation of the group of a punctured surface is that of a framed local system
whose transports and flags are words in the values at the generators.  The words do not depend on
the representation.

## Main statements

* `FockGoncharov.PunctureGenerators.exists_words`: the words.
-/

open CategoryTheory Matrix FundamentalGroup ComparisonTheorems.FramedModuli
open scoped MatrixGroups

noncomputable section

namespace FockGoncharov.PunctureGenerators

universe u

variable {M : Type u} [TopologicalSpace M] {P : Finset M} {x₀ : ↥((P : Set M)ᶜ)} {g n : ℕ}
  (S : PunctureGenerators P x₀ g n)

/-- A word in the generators for each element of the fundamental group. -/
def word (c : FundamentalGroup ↥((P : Set M)ᶜ) x₀) : FreeGroup (Fin g ⊕ Fin g ⊕ Fin n) :=
  Function.surjInv S.surjective_lift c

/-- The value of a homomorphism is the word in its values at the generators. -/
theorem map_eq_lift_word {G : Type*} [Group G] (f : FundamentalGroup ↥((P : Set M)ᶜ) x₀ →* G)
    {u : Fin g ⊕ Fin g ⊕ Fin n → G} (hα : ∀ i, f (S.α i) = u (.inl i))
    (hβ : ∀ i, f (S.β i) = u (.inr (.inl i))) (hγ : ∀ j, f (S.γ j) = u (.inr (.inr j)))
    (c : FundamentalGroup ↥((P : Set M)ᶜ) x₀) : f c = FreeGroup.lift u (S.word c) := by
  have h : f.comp (FreeGroup.lift (Sum.elim S.α (Sum.elim S.β S.γ))) = FreeGroup.lift u :=
    FreeGroup.ext_hom _ _ fun y => by rcases y with i | i | j <;> simp [hα, hβ, hγ]
  rw [← h, MonoidHom.comp_apply]
  exact congrArg f (Function.surjInv_eq S.surjective_lift c).symm

/-- The values of a framed representation are given by the words in matrices of its values at the
generators. -/
theorem hom_eq_mk_lift_word {m : ℕ} {K : Type} [Field K] (r : PunctureRepresentation K S.toDiscs m)
    {u : Fin g ⊕ Fin g ⊕ Fin n → GL (Fin m) K}
    (hα : ∀ i, (S.toPoint r).α i = MatrixAut.conj (u (.inl i)))
    (hβ : ∀ i, (S.toPoint r).β i = MatrixAut.conj (u (.inr (.inl i))))
    (hγ : ∀ j, (S.toPoint r).γ j = MatrixAut.conj (u (.inr (.inr j))))
    (c : FundamentalGroup ↥((P : Set M)ᶜ) x₀) :
    r.hom c = ProjGenLinGroup.mk (FreeGroup.lift u (S.word c)) := by
  rw [S.map_eq_lift_word r.hom (u := fun y => ProjGenLinGroup.mk (u y))
    (fun i => MatrixAut.bijective_ofProj.1 (hα i)) (fun i => MatrixAut.bijective_ofProj.1 (hβ i))
    fun j => MatrixAut.bijective_ofProj.1 (hγ j)]
  exact DFunLike.congr_fun (FreeGroup.ext_hom (FreeGroup.lift fun y => ProjGenLinGroup.mk (u y))
    (ProjGenLinGroup.mk.comp (FreeGroup.lift u)) fun y => by simp) _

variable [PathConnectedSpace ↥((P : Set M)ᶜ)]

/-- The word of a path: that of the loop which runs from the base point to its start, along it, and
back. -/
def pathWord ⦃a b : ↥((P : Set M)ᶜ)⦄ (γ : Path a b) : FreeGroup (Fin g ⊕ Fin g ⊕ Fin n) :=
  S.word (fromPath ⟦way x₀ x₀⟧ * fromPath ⟦((way x₀ a).trans γ).trans (way x₀ b).symm⟧ *
    (fromPath ⟦way x₀ x₀⟧)⁻¹)

open Classical in
/-- The word of the flag of a puncture at a point: that of a path to the point through the disc. -/
def flagWord (z : ↥((P : Set M)ᶜ)) (j : Fin n) : FreeGroup (Fin g ⊕ Fin g ⊕ Fin n) :=
  if h : (z : M) ∈ S.toDiscs.disc (S.puncture j) then
    S.pathWord ((S.toDiscs.arc (S.puncture j)).trans (S.toDiscs.joined _ z h).choose) else 1

/-- **Every framed representation has a system given by words** in its values at the generators, the
same words for all representations over all fields. -/
theorem exists_words :
    ∃ (w : ∀ ⦃a b : ↥((P : Set M)ᶜ)⦄, Path a b → FreeGroup (Fin g ⊕ Fin g ⊕ Fin n))
      (v : ↥((P : Set M)ᶜ) → Fin n → FreeGroup (Fin g ⊕ Fin g ⊕ Fin n)),
      ∀ {m : ℕ} {K : Type} [Field K] (r : FramedRepresentation (MatrixAut m K)
        (MatrixAut.borel m K) g n (some : Fin n → Option (Fin n)))
        (u : Fin g ⊕ Fin g ⊕ Fin n → GL (Fin m) K) (d : Fin n → GL (Fin m) K),
        (∀ i, r.α i = MatrixAut.conj (u (.inl i))) →
        (∀ i, r.β i = MatrixAut.conj (u (.inr (.inl i)))) →
        (∀ j, r.γ j = MatrixAut.conj (u (.inr (.inr j)))) →
        (∀ j, r.flag j = (MatrixAut.conj (d j) : MatrixAut m K)) →
        ∃ L : FramedLocalSystem K m P, S.Represents L r ∧
          (∀ a b (γ : Path a b), transport L.localSystem γ =
            ProjGenLinGroup.mk (FreeGroup.lift u (w γ))) ∧
          ∀ j z, L.flag (S.puncture j) z = (FreeGroup.lift u (v z j) * d j : GL (Fin m) K) := by
  refine ⟨S.pathWord, S.flagWord, fun {m K} _ r u d hα hβ hγ hd => ?_⟩
  obtain ⟨r, rfl⟩ := S.bijective_toPoint.2 r
  let τ : ↥((P : Set M)ᶜ) → PGL(m, K) := fun _ => r.hom (fromPath ⟦way x₀ x₀⟧)
  have hτ : PunctureRepresentation.twist r.hom τ = 1 := mul_inv_cancel _
  have htr : ∀ a b (γ : Path a b), transport (r.system τ).localSystem γ =
      ProjGenLinGroup.mk (FreeGroup.lift u (S.pathWord γ)) := fun a b γ => by
    refine (PunctureRepresentation.transport_systemOf r.hom τ γ).trans ?_
    rw [pathWord, ← S.hom_eq_mk_lift_word r hα hβ hγ, map_mul, map_mul, map_inv]
  have hflag : ∀ j, r.flag (S.puncture j) = (d j : Flag K m) := fun j =>
    MatrixAut.bijective_ofFlag.1 (hd j)
  refine ⟨r.system τ, S.represents_iff.2 ⟨r, ?_, rfl⟩, htr, fun j z => ?_⟩
  · have h := r.isOf_system τ
    rwa [hτ, one_smul] at h
  · have e : PunctureRepresentation.twist r.hom τ • r.flag (S.puncture j) = (d j : Flag K m) := by
      rw [hτ, one_smul, hflag]
    by_cases h : (z : M) ∈ S.toDiscs.disc (S.puncture j)
    · refine (dif_pos h).trans ((congrArg (_ • ·) e).trans ?_)
      rw [flagWord, dif_pos h]
      exact congrArg (· • (d j : Flag K m)) (htr _ _ _)
    · refine (dif_neg h).trans (e.trans ?_)
      rw [flagWord, dif_neg h, map_one, one_mul]

end FockGoncharov.PunctureGenerators
