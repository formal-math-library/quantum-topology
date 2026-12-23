/-
The number of solutions does not depend on the order of the insertions.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Count.Analysis
import Canon.Lemmas.FurtherProofs.PropertyP.Count.Number
import Canon.Lemmas.FurtherProofs.PropertyP.Count.Reindex

/-!
# The order of the insertions

## Main results

* `FurtherProofs.PropertyP.IsCountData.reindex`: data for another order of the places.
* `FurtherProofs.PropertyP.number_perm`: the number of solutions.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold

noncomputable section

namespace FurtherProofs.PropertyP

/-- A permutation of a list is given by an equivalence of the indices. -/
theorem exists_equiv_of_perm {α : Type*} {l l' : List α} (h : l.Perm l') :
    ∃ σ : Fin l'.length ≃ Fin l.length, ∀ i, l'.get i = l.get (σ i) := by
  induction h with
  | nil => exact ⟨.refl _, fun i => i.elim0⟩
  | cons a _ ih =>
    obtain ⟨σ, hσ⟩ := ih
    exact ⟨(finSuccEquiv _).trans (σ.optionCongr.trans (finSuccEquiv _).symm), fun i =>
      Fin.cases rfl (fun i => by simpa using hσ i) i⟩
  | swap a b l =>
    exact ⟨Equiv.swap 0 1, fun i => Fin.cases (by simp) (fun i => Fin.cases (by simp) (fun i => by
      rw [Equiv.swap_apply_of_ne_of_ne (by simp) (by simp [Fin.ext_iff])]; simp) i) i⟩
  | trans _ _ ih ih' =>
    obtain ⟨σ, hσ⟩ := ih
    obtain ⟨σ', hσ'⟩ := ih'
    exact ⟨σ'.trans σ, fun i => (hσ' i).trans (hσ _)⟩

variable {X : TwistedSpace} {l l' : List (Place X.toPiece)} {κ : Type} [Fintype κ]
  {P : Perturbation (I := 𝓡 4) X.frame pairTwist}
  {C : Insertions X.frame (Fin 2 → ℤˣ) (Fin l.length) κ ℂ} {A₀ : Fin 4 → X → ℍ[ℝ]}

/-- **Data for another order of the places.** -/
theorem IsCountData.reindex (h : IsCountData X l P C A₀) (σ : Fin l'.length ≃ Fin l.length)
    (hσ : ∀ i, l'.get i = l.get (σ i)) : IsCountData X l' P (C.reindex σ) A₀ where
  hasCompactDomain := h.hasCompactDomain
  exists_isSlicedBy := h.exists_isSlicedBy
  isAdmissible := h.isAdmissible.reindex σ
  isAt :=
  { smul_mem_region := fun i => h.isAt.smul_mem_region (σ i)
    smul_mem_domain := fun i => h.isAt.smul_mem_domain (σ i)
    domain_subset := fun i => hσ i ▸ h.isAt.domain_subset (σ i)
    zeros_subset := fun i => hσ i ▸ h.isAt.zeros_subset (σ i)
    apply_smul := fun i => h.isAt.apply_smul (σ i)
    isCompact := fun i => hσ i ▸ h.isAt.isCompact (σ i)
    disjoint_domain := fun hij => h.isAt.disjoint_domain (σ.injective.ne hij)
    disjoint_region := fun hij => h.isAt.disjoint_region (σ.injective.ne hij) }
  exists_isFreePart := by
    obtain ⟨W, hW, hCW⟩ := h.exists_isFreePart
    exact ⟨W, hW, fun i => hCW (σ i)⟩
  isInGeneralPosition := h.isInGeneralPosition.reindex σ
  isTrivialFarOut := h.isTrivialFarOut
  exists_index_eq := by
    obtain ⟨D, hD, hind⟩ := h.exists_index_eq
    exact ⟨D, hD, by rw [hind, ← Fintype.card_fin l.length, ← Fintype.card_fin l'.length,
      Fintype.card_congr σ]⟩

theorem IsCount.perm {N : ℤ} (h : IsCount X l N) (hl : l.Perm l') : IsCount X l' N := by
  obtain ⟨κ, _, P, C, A₀, h, rfl⟩ := h
  obtain ⟨σ, hσ⟩ := exists_equiv_of_perm hl
  obtain ⟨K₀, hK₀⟩ := X.exists_isEmbedded
  obtain ⟨N, hN⟩ := X.exists_structureFunction_le
  exact ⟨κ, ‹_›, P, C.reindex σ, A₀, h.reindex σ hσ, insertionCount_reindex σ X.isTwist hK₀
    X.denseRange_smoothJet h.isAdmissible X.isComplexField h.hasCompactDomain X.isExhaustion hN
      h.isTrivialFarOut.exists_norm_le⟩

open scoped Classical in
/-- **The number of solutions does not depend on the order of the insertions.** -/
theorem number_perm (hl : l.Perm l') : number X l = number X l' :=
  congrArg (fun p : ℤ → Prop => if h : ∃ N, p N then h.choose else 0)
    (funext fun _ => propext ⟨fun h => h.perm hl, fun h => h.perm hl.symm⟩ :
      IsCount X l = IsCount X l')

end FurtherProofs.PropertyP
