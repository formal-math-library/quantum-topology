import Canon.Lemmas.Hyperbolic.CuspBound
import Canon.Lemmas.Hyperbolic.LiftedHolonomy
import Canon.Published3.Hyperbolic.NormalisedCusp

/-!
# Normalised cusps in terms of matrix entries

The matrices that fix infinity are the upper triangular ones, and the translation by `w` is the
action of the matrix `(1 w; 0 1)` and of its negative. This gives the condition that a subgroup of
`SL(2, ℂ)` has a normalised cusp in terms of matrix entries.

## Main result

* `Published3.Hyperbolic.hasNormalisedCusp_iff_entries`
-/

namespace Published3.Hyperbolic

open _root_.Hyperbolic Matrix
open scoped MatrixGroups OnePoint

variable {Γ : Subgroup SL(2, ℂ)} {τ : ℂ} {g : SL(2, ℂ)}

/-- A matrix fixes infinity exactly when its lower left entry vanishes. -/
theorem moebiusAtInfinity_infty_eq_iff : moebiusAtInfinity g ∞ = ∞ ↔ g 1 0 = 0 := by
  classical
  exact OnePoint.smul_infty_eq_self_iff

/-- A matrix acts as the translation by `w` exactly when it is `(1 w; 0 1)` up to sign. -/
theorem forall_smul_eq_shift_iff (w : ℂ) :
    (∀ p : UpperHalfSpace, g • p = UpperHalfSpace.shift w p) ↔
      g = translationMatrix w ∨ g = -translationMatrix w := by
  refine ⟨fun h => eq_or_eq_neg_of_moebius_eq ?_, ?_⟩
  · rw [moebius_translationMatrix]
    exact IsometryEquiv.ext h
  · rintro (rfl | rfl) p
    · exact congrArg (fun e : UpperHalfSpace ≃ᵢ UpperHalfSpace => e p) (moebius_translationMatrix w)
    · exact congrArg (fun e : UpperHalfSpace ≃ᵢ UpperHalfSpace => e p)
        ((moebius_neg _).trans (moebius_translationMatrix w))

/-- A translation belongs to the translation lattice at infinity exactly when its matrix belongs to
the group up to sign. -/
theorem mem_translationLattice_one_iff (w : ℂ) : w ∈ translationLattice (Γ.map moebius) 1 ↔
    translationMatrix w ∈ Γ ∨ -translationMatrix w ∈ Γ := by
  have h (A : SL(2, ℂ)) : (∀ p, moebius A ((1 : SL(2, ℂ)) • p) =
      (1 : SL(2, ℂ)) • UpperHalfSpace.shift w p) ↔
        A = translationMatrix w ∨ A = -translationMatrix w := by
    simp only [one_smul]
    exact forall_smul_eq_shift_iff w
  constructor
  · rintro ⟨_, ⟨A, hA, rfl⟩, hp⟩
    rcases (h A).1 hp with rfl | rfl
    exacts [.inl hA, .inr hA]
  · rintro (hA | hA)
    exacts [⟨_, ⟨_, hA, rfl⟩, (h _).2 (.inl rfl)⟩, ⟨_, ⟨_, hA, rfl⟩, (h _).2 (.inr rfl)⟩]

/-- In terms of matrix entries: the matrices `(1 1; 0 1)` and `(1 τ; 0 1)` lie in the group up to
sign, and every matrix `(a b; 0 d)` in the group has `a = d = 1` or `a = d = -1`, and `b` in the
lattice. -/
theorem hasNormalisedCusp_iff_entries : HasNormalisedCusp Γ τ ↔ τ.im ≠ 0 ∧
    (translationMatrix 1 ∈ Γ ∨ -translationMatrix 1 ∈ Γ) ∧
    (translationMatrix τ ∈ Γ ∨ -translationMatrix τ ∈ Γ) ∧
    ∀ g ∈ Γ, g 1 0 = 0 → (g 0 0 = 1 ∧ g 1 1 = 1 ∨ g 0 0 = -1 ∧ g 1 1 = -1) ∧
      g 0 1 ∈ AddSubgroup.closure {1, τ} := by
  simp only [← mem_translationLattice_one_iff]
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, h2 ▸ AddSubgroup.subset_closure (by simp),
      h2 ▸ AddSubgroup.subset_closure (by simp), fun g hg h0 => ?_⟩
    obtain ⟨w, hw⟩ := h3 g hg (moebiusAtInfinity_infty_eq_iff.2 h0)
    rw [forall_smul_eq_shift_iff] at hw
    rw [← h2]
    rcases hw with rfl | rfl
    · exact ⟨.inl ⟨rfl, rfl⟩, (mem_translationLattice_one_iff w).2 (.inl hg)⟩
    · exact ⟨.inr ⟨rfl, rfl⟩, neg_mem ((mem_translationLattice_one_iff w).2 (.inr hg))⟩
  · rintro ⟨h1, h2, h2', h3⟩
    refine ⟨h1, le_antisymm (fun w hw => ?_) ((AddSubgroup.closure_le _).2 ?_), fun g hg h0 => ?_⟩
    · rcases (mem_translationLattice_one_iff w).1 hw with h | h
      exacts [(h3 _ h rfl).2, neg_mem_iff.1 (h3 _ h neg_zero).2]
    · rintro _ (rfl | rfl)
      exacts [h2, h2']
    · rw [moebiusAtInfinity_infty_eq_iff] at h0
      obtain ⟨⟨h4, h5⟩ | ⟨h4, h5⟩, -⟩ := h3 g hg h0
      · refine ⟨g 0 1, (forall_smul_eq_shift_iff _).2 (.inl ?_)⟩
        ext i j
        fin_cases i <;> fin_cases j
        exacts [h4, rfl, h0, h5]
      · refine ⟨-g 0 1, (forall_smul_eq_shift_iff _).2 (.inr ?_)⟩
        ext i j
        fin_cases i <;> fin_cases j
        exacts [h4, (neg_neg _).symm, h0.trans neg_zero.symm, h5]

end Published3.Hyperbolic
