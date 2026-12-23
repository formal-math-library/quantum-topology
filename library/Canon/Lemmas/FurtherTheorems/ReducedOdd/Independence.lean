/-
The reduced odd Khovanov homology is determined by the unreduced one.
-/
import Canon.Lemmas.Khovanov.Odd.EulerChar
import Canon.Lemmas.FurtherTheorems.ReducedOdd.Cancellation
import Canon.Lemmas.FurtherTheorems.ReducedOdd.Reduction

/-!
# Independence of reduced odd Khovanov homology

The odd Khovanov groups of a diagram that is not empty are sums of two reduced ones, with quantum
degrees that differ by two.  Finitely generated abelian groups can be cancelled, so, from the
highest degree downwards, the unreduced groups determine the reduced ones
(`FurtherTheorems.ReducedOdd.nonempty_reduced_addEquiv`).
-/

noncomputable section

namespace FurtherTheorems.ReducedOdd

open Diagram OddKhovanov KhovanovOdd KhovanovB

variable {D D' : PD}

/-- The homology of the kernel of the contraction, in a bidegree of the unreduced complex. -/
abbrev KernelHomology (D : PD) (o : D.Orientation) (a : Arrows D) (ε : Edge D → ℤˣ) (i j : ℤ) :
    Type :=
  Subquotient (differential ℤ a ε)
    (chainPiece ℤ D o (i - 1) j ⊓ LinearMap.ker (chainContraction ℤ D))
    (chainPiece ℤ D o i j ⊓ LinearMap.ker (chainContraction ℤ D))

/-- These groups are finitely generated. -/
instance finite_kernelHomology (o : D.Orientation) (a : Arrows D) (ε : Edge D → ℤˣ) (i j : ℤ) :
    Module.Finite ℤ (KernelHomology D o a ε i j) := by
  have := finite_chainGroup D
  have hN : IsNoetherian ℤ (∀ s, CircleExterior ℤ D s) :=
    isNoetherian_of_isNoetherianRing_of_finite ℤ _
  have : Module.Finite ℤ ↥(LinearMap.ker (differential ℤ a ε) ⊓
      (chainPiece ℤ D o i j ⊓ LinearMap.ker (chainContraction ℤ D))) :=
    Module.Finite.iff_fg.2 (hN.noetherian _)
  exact Module.Finite.of_surjective (Submodule.mkQ _) (Submodule.mkQ_surjective _)

/-- There are no chains of large quantum degree. -/
theorem exists_chainPiece_eq_bot (R : Type*) [CommRing R] (o : D.Orientation) :
    ∃ N : ℤ, ∀ i j : ℤ, N < j → chainPiece R D o i j = ⊥ := by
  obtain ⟨N, hN⟩ := (Set.finite_range fun x : EnhancedState D =>
    x.qDegree + ((Finset.univ.filter fun c => D.sign o c = 1).card : ℤ) -
      2 * ((Finset.univ.filter fun c => D.sign o c = -1).card : ℤ)).bddAbove
  refine ⟨N, fun i j hj => eq_bot_iff.2 fun f hf => ?_⟩
  rw [mem_chainPiece_iff] at hf
  rw [Submodule.mem_bot]
  refine (chainBasis R D).ext_elem_iff.2 fun x => ?_
  rw [map_zero, Finsupp.zero_apply]
  by_contra hne
  have h1 := (hf x hne).2
  have h2 := hN ⟨x, rfl⟩
  simp only at h2
  omega

/-- **The unreduced groups determine the reduced ones.** -/
theorem nonempty_reduced_addEquiv (p : D.Dart ⊕ Fin D.loops) (p' : D'.Dart ⊕ Fin D'.loops)
    {o : D.Orientation} {o' : D'.Orientation} {a : Arrows D} {a' : Arrows D'}
    {ε : Edge D → ℤˣ} {ε' : Edge D' → ℤˣ}
    (h : ∀ i j, Nonempty (homology ℤ D o a ε i j ≃+ homology ℤ D' o' a' ε' i j)) (i j : ℤ) :
    Nonempty (KernelHomology D o a ε i j ≃+ KernelHomology D' o' a' ε' i j) := by
  obtain ⟨N, hN⟩ := exists_chainPiece_eq_bot ℤ o
  obtain ⟨N', hN'⟩ := exists_chainPiece_eq_bot ℤ o'
  have main : ∀ (n : ℕ) (j : ℤ), max N N' - 2 * n < j →
      Nonempty (KernelHomology D o a ε i j ≃+ KernelHomology D' o' a' ε' i j) := by
    intro n
    induction n with
    | zero =>
      intro j hj
      have h0 : Subsingleton (KernelHomology D o a ε i j) := by
        have : Subsingleton ↥(LinearMap.ker (differential ℤ a ε) ⊓
            (chainPiece ℤ D o i j ⊓ LinearMap.ker (chainContraction ℤ D))) := by
          rw [hN i j (by have := le_max_left N N'; push_cast at hj; omega), bot_inf_eq, inf_bot_eq]
          infer_instance
        exact (Submodule.mkQ_surjective _).subsingleton
      have h0' : Subsingleton (KernelHomology D' o' a' ε' i j) := by
        have : Subsingleton ↥(LinearMap.ker (differential ℤ a' ε') ⊓
            (chainPiece ℤ D' o' i j ⊓ LinearMap.ker (chainContraction ℤ D'))) := by
          rw [hN' i j (by have := le_max_right N N'; push_cast at hj; omega), bot_inf_eq,
            inf_bot_eq]
          infer_instance
        exact (Submodule.mkQ_surjective _).subsingleton
      exact ⟨(0 : KernelHomology D o a ε i j →+ KernelHomology D' o' a' ε' i j).toAddEquiv 0
        (Subsingleton.elim _ _) (Subsingleton.elim _ _)⟩
    | succ n ih =>
      intro j hj
      obtain ⟨e⟩ := h i j
      obtain ⟨e₁⟩ := nonempty_homology_equiv_prod (R := ℤ) p o a ε i (j := j) rfl
      obtain ⟨e₂⟩ := nonempty_homology_equiv_prod (R := ℤ) p' o' a' ε' i (j := j) rfl
      obtain ⟨e₃⟩ := ih (j + 2) (by push_cast at hj; omega)
      exact nonempty_addEquiv_of_prod (e₁.symm.toAddEquiv.trans (e.trans (e₂.toAddEquiv.trans
        ((AddEquiv.refl _).prodCongr e₃.symm))))
  exact main (max N N' - j + 1).toNat j (by omega)

end FurtherTheorems.ReducedOdd
