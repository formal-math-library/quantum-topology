/-
Distant crossings commute.
-/
import Canon.Lemmas.FloerLinks.Webster.BraidingSurjective
import Canon.Lemmas.FloerLinks.Webster.Moves.BraidingProductIso

/-!
# Distant crossings commute

Two crossings without a common strand, in either order, give derived tensoring with the bimodule
of the product of the two transpositions. So the functors of the two diagrams of the exchange of
distant crossings agree, given reduced products of the bimodules and resolutions in `C↑`.

## Main results

* `FloerLinks.Webster.isBraidingFunctor_of_two_crossings`: the functor of two crossings.
* `FloerLinks.Webster.functorsAgree_crossing_crossing`: distant crossings commute.
-/

universe u v

open CategoryTheory

noncomputable section

namespace FloerLinks.Webster

open FoamCat.Webster KLR KLR.CupCap QuantumGroup KLR.WStendhalDiagram

variable {I : Type u} [Fintype I] [DecidableEq I] {C : CartanDatum I} {k : Type v} [Field k]
  {Q : I → I → MvPolynomial (Fin 2) k} [Fact (IsParameterPolynomials C Q)] {w : List I} {D : ℕ}
  [NeZero D] {n : ℕ}

/-- Transpositions without a common place commute. -/
theorem crossingPerm_mul_comm {i j : Fin (n - 1)} (hij : (i : ℕ) + 2 ≤ j) :
    crossingPerm i * crossingPerm j = crossingPerm j * crossingPerm i := by
  refine Equiv.ext fun y => ?_
  simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_def, Fin.ext_iff]
  split_ifs <;> simp [KLRAlgebra.lo_val, KLRAlgebra.hi_val] at * <;> omega

/-- The functor of two crossings whose inversions add up is that of their product. -/
theorem isBraidingFunctor_of_two_crossings (hprod : HasReducedProducts k Q)
    (hres : ∀ {m : ℕ} (ls : Fin m → I → ℕ) (ν : Multiset I), HasUpperResolutions C Q D ls ν)
    (r : Fin n → (I → ℕ) × Bool) (a b : Fin (n - 1))
    (hlen : inversions (crossingPerm b * crossingPerm a) =
      inversions (crossingPerm a) + inversions (crossingPerm b))
    {Φ : Cat C Q D (labels C w r) ⥤
      Cat C Q D (labels C w ((r ∘ ⇑(crossingPerm a)⁻¹) ∘ ⇑(crossingPerm b)⁻¹))}
    (h : IsDiagramFunctor C D Q w (.positive r a (.positive _ b (.nil _))) Φ) :
    ∃ Φ' : Cat C Q D (labels C w r) ⥤
        Cat C Q D (labels C w r ∘ ⇑(crossingPerm b * crossingPerm a)⁻¹),
      IsBraidingFunctor C D Q (labels C w r) (crossingPerm b * crossingPerm a) Φ' ∧
        Nonempty (Φ ≅ Φ') := by
  obtain ⟨Φ₁, Φ₂, h₁, h₂, ⟨e⟩⟩ := splitsFirst h
  obtain ⟨Φ₃, Φ₄, h₃, h₄, ⟨e'⟩⟩ := splitsFirst h₂
  obtain ⟨e''⟩ := splitsFirst h₄
  exact ⟨Φ₁ ⋙ Φ₃,
    IsBraidingFunctor.comp hlen hprod (fun ν => hres _ ν) (fun ν => hres _ ν)
      (isBraidingFunctor_of_isPositiveCrossing h₁) (isBraidingFunctor_of_isPositiveCrossing h₃),
    ⟨e ≪≫ Functor.isoWhiskerLeft Φ₁
      (e' ≪≫ Functor.isoWhiskerLeft Φ₃ e'' ≪≫ Functor.rightUnitor Φ₃)⟩⟩

/-- **Distant crossings commute.** -/
theorem functorsAgree_crossing_crossing (hprod : HasReducedProducts k Q)
    (hres : ∀ {m : ℕ} (ls : Fin m → I → ℕ) (ν : Multiset I), HasUpperResolutions C Q D ls ν)
    (r : Fin n → (I → ℕ) × Bool) (i j : Fin (n - 1)) (hij : (i : ℕ) + 2 ≤ j) :
    FunctorsAgree C Q w D (.positive r j (.positive _ i (.nil _)))
      (.positive r i (.positive _ j (.nil _))) := by
  intro hr hs Φ Φ' hΦ hΦ'
  obtain ⟨Ψ, hΨ, ⟨e⟩⟩ := isBraidingFunctor_of_two_crossings hprod hres r j i
    (inversions_redSwap_mul (Or.inr hij)) hΦ
  obtain ⟨Ψ', hΨ', ⟨e'⟩⟩ := isBraidingFunctor_of_two_crossings hprod hres r i j
    (inversions_redSwap_mul (Or.inl hij)) hΦ'
  obtain ⟨c⟩ := hΨ.nonempty_iso_cast (crossingPerm_mul_comm hij) hΨ'
    (congrArg (labels C w) hs) (congrArg (labels C w) hr)
  exact ⟨Functor.isoWhiskerRight e _ ≪≫ c ≪≫ Functor.isoWhiskerLeft _ e'.symm⟩

end FloerLinks.Webster

end
