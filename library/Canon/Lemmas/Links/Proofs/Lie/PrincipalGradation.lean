import Canon.Lemmas.Lie.TrigonometricRMatrix.TripleOperator
import Canon.Published.Lie.PrincipalGradation

/-!
# The grading of a semisimple Lie algebra by heights in two versions

The grading `LieAlgebra.BelavinDrinfeld.heightPart` of a complex semisimple Lie algebra is by the
heights modulo `N`. The principal gradation `Published.Lie.principalGradation`, over any field of
characteristic zero, is by the heights themselves.
-/

namespace Published.Links.PrincipalGradation

open LieAlgebra LieAlgebra.IsKilling

variable {g : Type*} [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g] [IsKilling ℂ g]
  {H : LieSubalgebra ℂ g} [H.IsCartanSubalgebra]

/-- **The principal gradation.** The part `LieAlgebra.BelavinDrinfeld.heightPart` of degree `n`
modulo `N` is the sum of the components `Published.Lie.principalGradation` whose degrees are
congruent to `n` modulo `N`. -/
theorem heightPart_eq_principalGradation (b : (rootSystem H).Base) (N : ℕ) (n : ℤ) :
    BelavinDrinfeld.heightPart b N n =
      ⨆ (d : ℤ) (_ : (N : ℤ) ∣ d - n), Published.Lie.principalGradation b d := by
  refine le_antisymm (sup_le (iSup_le fun h x hx => ?_) (iSup_le fun β x hx => ?_))
    (iSup₂_le fun d hd => sup_le (iSup_le fun h x hx => ?_) (iSup₂_le fun β hβ x hx => ?_))
  · exact Submodule.mem_iSup_of_mem 0 (Submodule.mem_iSup_of_mem (by simpa using h)
      (Submodule.mem_sup_left (Submodule.mem_iSup_of_mem rfl hx)))
  · exact Submodule.mem_iSup_of_mem (b.height β.1) (Submodule.mem_iSup_of_mem β.2
      (Submodule.mem_sup_right (Submodule.mem_iSup_of_mem β.1 (Submodule.mem_iSup_of_mem rfl hx))))
  · subst h
    exact Submodule.mem_sup_left (Submodule.mem_iSup_of_mem (by simpa using hd) hx)
  · exact Submodule.mem_sup_right (Submodule.mem_iSup_of_mem ⟨β, hβ ▸ hd⟩ hx)

end Published.Links.PrincipalGradation
