/-
The third move for crossings.
-/
import Canon.Lemmas.FloerLinks.Webster.Moves.CrossingExchange

/-!
# The braid move

Three crossings of neighbouring strands in either order give derived tensoring with the bimodule
of the transposition of the outer two strands, so the two sides of the third move agree, given
reduced products of the bimodules and resolutions in `C↑`.

## Main results

* `FloerLinks.Webster.isBraidingFunctor_of_three_crossings`: the functor of three crossings.
* `FloerLinks.Webster.functorsAgree_braid`: the third move.
-/

universe u v

open CategoryTheory

noncomputable section

namespace FloerLinks.Webster

open FoamCat.Webster KLR KLR.CupCap QuantumGroup KLR.WStendhalDiagram

variable {I : Type u} [Fintype I] [DecidableEq I] {C : CartanDatum I} {k : Type v} [Field k]
  {Q : I → I → MvPolynomial (Fin 2) k} [Fact (IsParameterPolynomials C Q)] {w : List I} {D : ℕ}
  [NeZero D] {n : ℕ}

/-- Neighbouring transpositions have two inversions. -/
theorem inversions_crossingPerm_mul_adjacent {i j : Fin (n - 1)}
    (hij : (j : ℕ) = i + 1 ∨ (i : ℕ) = j + 1) :
    inversions (crossingPerm j * crossingPerm i) =
      inversions (crossingPerm i) + inversions (crossingPerm j) := by
  have h1 : inversions (crossingPerm i) = 1 := inversions_redSwap i
  have h2 : inversions (crossingPerm j) = 1 := inversions_redSwap j
  rw [h1, h2, inversions, Finset.card_eq_two]
  rcases hij with h | h
  · refine ⟨(KLRAlgebra.lo i, KLRAlgebra.hi i), (KLRAlgebra.lo i, KLRAlgebra.hi j),
      fun e => ?_, Finset.ext fun ⟨x, y⟩ => ?_⟩
    · have := congrArg (fun p : Fin n × Fin n => (p.2 : ℕ)) e
      simp only [KLRAlgebra.hi_val] at this
      omega
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, Prod.mk.injEq, Equiv.Perm.mul_apply, Equiv.swap_apply_def, Fin.lt_def,
      Fin.ext_iff, KLRAlgebra.lo_val, KLRAlgebra.hi_val]
    split_ifs <;> simp [KLRAlgebra.lo_val, KLRAlgebra.hi_val] at * <;> omega
  · refine ⟨(KLRAlgebra.lo i, KLRAlgebra.hi i), (KLRAlgebra.lo j, KLRAlgebra.hi i),
      fun e => ?_, Finset.ext fun ⟨x, y⟩ => ?_⟩
    · have := congrArg (fun p : Fin n × Fin n => (p.1 : ℕ)) e
      simp only [KLRAlgebra.lo_val] at this
      omega
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, Prod.mk.injEq, Equiv.Perm.mul_apply, Equiv.swap_apply_def, Fin.lt_def,
      Fin.ext_iff, KLRAlgebra.lo_val, KLRAlgebra.hi_val]
    split_ifs <;> simp [KLRAlgebra.lo_val, KLRAlgebra.hi_val] at * <;> omega

/-- The transposition of the outer two of three neighbouring places, from the lower pair. -/
theorem crossingPerm_mul_mul_left {i j : Fin (n - 1)} (hij : (j : ℕ) = i + 1) :
    crossingPerm i * (crossingPerm j * crossingPerm i) =
      Equiv.swap (KLRAlgebra.lo i) (KLRAlgebra.hi j) := by
  have e : KLRAlgebra.lo j = KLRAlgebra.hi i := Fin.ext hij
  rw [← mul_assoc, crossingPerm, crossingPerm, e,
    Equiv.swap_comm (KLRAlgebra.hi i) (KLRAlgebra.hi j),
    Equiv.swap_comm (KLRAlgebra.lo i) (KLRAlgebra.hi i)]
  exact (Equiv.swap_mul_swap_mul_swap (x := KLRAlgebra.hi j) (y := KLRAlgebra.hi i)
    (z := KLRAlgebra.lo i) (fun h => by have := congrArg Fin.val h; simp at this; omega)
    (fun h => by have := congrArg Fin.val h; simp at this; omega))

/-- The transposition of the outer two of three neighbouring places, from the upper pair. -/
theorem crossingPerm_mul_mul_right {i j : Fin (n - 1)} (hij : (j : ℕ) = i + 1) :
    crossingPerm j * (crossingPerm i * crossingPerm j) =
      Equiv.swap (KLRAlgebra.lo i) (KLRAlgebra.hi j) := by
  have e : KLRAlgebra.lo j = KLRAlgebra.hi i := Fin.ext hij
  rw [← mul_assoc, crossingPerm, crossingPerm, e]
  refine Eq.trans ?_ (Equiv.swap_comm _ _)
  exact Equiv.swap_mul_swap_mul_swap (x := KLRAlgebra.lo i) (y := KLRAlgebra.hi i)
    (z := KLRAlgebra.hi j) (fun h => by have := congrArg Fin.val h; simp at this)
    (fun h => by have := congrArg Fin.val h; simp at this; omega)

/-- The braid relation of neighbouring transpositions. -/
theorem crossingPerm_braid {i j : Fin (n - 1)} (hij : (j : ℕ) = i + 1) :
    crossingPerm i * (crossingPerm j * crossingPerm i) =
      crossingPerm j * (crossingPerm i * crossingPerm j) :=
  (crossingPerm_mul_mul_left hij).trans (crossingPerm_mul_mul_right hij).symm

/-- The transposition of two places with one between has three inversions. -/
theorem inversions_swap_outer {i j : Fin (n - 1)} (hij : (j : ℕ) = i + 1) :
    inversions (Equiv.swap (KLRAlgebra.lo i) (KLRAlgebra.hi j)) = 3 := by
  rw [inversions, Finset.card_eq_three]
  refine ⟨(KLRAlgebra.lo i, KLRAlgebra.hi i), (KLRAlgebra.lo i, KLRAlgebra.hi j),
    (KLRAlgebra.lo j, KLRAlgebra.hi j), ?_, ?_, ?_, Finset.ext fun ⟨x, y⟩ => ?_⟩
  iterate 3
    simp only [ne_eq, Prod.mk.injEq, Fin.ext_iff, KLRAlgebra.lo_val, KLRAlgebra.hi_val]
    omega
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_singleton, Prod.mk.injEq, Equiv.swap_apply_def, Fin.lt_def,
    Fin.ext_iff, KLRAlgebra.lo_val, KLRAlgebra.hi_val]
  split_ifs <;> simp [KLRAlgebra.lo_val, KLRAlgebra.hi_val] at * <;> omega

/-- Three crossings of three neighbouring strands have three inversions. -/
theorem inversions_crossingPerm_mul_mul {i j : Fin (n - 1)}
    (hij : (j : ℕ) = i + 1 ∨ (i : ℕ) = j + 1) :
    inversions (crossingPerm i * (crossingPerm j * crossingPerm i)) =
      inversions (crossingPerm j * crossingPerm i) + inversions (crossingPerm i) := by
  have h1 : inversions (crossingPerm i) = 1 := inversions_redSwap i
  have h2 : inversions (crossingPerm j) = 1 := inversions_redSwap j
  rw [inversions_crossingPerm_mul_adjacent hij, h1, h2]
  rcases hij with h | h
  · rw [crossingPerm_mul_mul_left h, inversions_swap_outer h]
  · rw [crossingPerm_mul_mul_right h, inversions_swap_outer h]

/-- The functor of three crossings of three neighbouring strands is that of their product. -/
theorem isBraidingFunctor_of_three_crossings (hprod : HasReducedProducts k Q)
    (hres : ∀ {m : ℕ} (ls : Fin m → I → ℕ) (ν : Multiset I), HasUpperResolutions C Q D ls ν)
    (r : Fin n → (I → ℕ) × Bool) (a b : Fin (n - 1)) (hab : (b : ℕ) = a + 1 ∨ (a : ℕ) = b + 1)
    {Φ : Cat C Q D (labels C w r) ⥤ Cat C Q D (labels C w
      (((r ∘ ⇑(crossingPerm a)⁻¹) ∘ ⇑(crossingPerm b)⁻¹) ∘ ⇑(crossingPerm a)⁻¹))}
    (h : IsDiagramFunctor C D Q w (.positive r a (.positive _ b (.positive _ a (.nil _)))) Φ) :
    ∃ Φ' : Cat C Q D (labels C w r) ⥤ Cat C Q D
        (labels C w r ∘ ⇑(crossingPerm a * (crossingPerm b * crossingPerm a))⁻¹),
      IsBraidingFunctor C D Q (labels C w r)
          (crossingPerm a * (crossingPerm b * crossingPerm a)) Φ' ∧
        Nonempty (Φ ≅ Φ') := by
  obtain ⟨Φ₁, Φ₂, h₁, h₂, ⟨e⟩⟩ := splitsFirst h
  obtain ⟨Φ₃, Φ₄, h₃, h₄, ⟨e'⟩⟩ := splitsFirst h₂
  obtain ⟨Φ₅, Φ₆, h₅, h₆, ⟨e''⟩⟩ := splitsFirst h₄
  obtain ⟨e₀⟩ := splitsFirst h₆
  exact ⟨(Φ₁ ⋙ Φ₃) ⋙ Φ₅,
    IsBraidingFunctor.comp (inversions_crossingPerm_mul_mul hab) hprod (fun ν => hres _ ν)
      (fun ν => hres _ ν)
      (IsBraidingFunctor.comp (inversions_crossingPerm_mul_adjacent hab) hprod
        (fun ν => hres _ ν) (fun ν => hres _ ν) (isBraidingFunctor_of_isPositiveCrossing h₁)
        (isBraidingFunctor_of_isPositiveCrossing h₃))
      (isBraidingFunctor_of_isPositiveCrossing h₅),
    ⟨e ≪≫ Functor.isoWhiskerLeft Φ₁ (e' ≪≫ Functor.isoWhiskerLeft Φ₃
      (e'' ≪≫ Functor.isoWhiskerLeft Φ₅ e₀ ≪≫ Functor.rightUnitor Φ₅)) ≪≫
        (Functor.associator Φ₁ Φ₃ Φ₅).symm⟩⟩

/-- **The third move.** -/
theorem functorsAgree_braid (hprod : HasReducedProducts k Q)
    (hres : ∀ {m : ℕ} (ls : Fin m → I → ℕ) (ν : Multiset I), HasUpperResolutions C Q D ls ν)
    (r : Fin n → (I → ℕ) × Bool) (i j : Fin (n - 1)) (hij : (j : ℕ) = i + 1) :
    FunctorsAgree C Q w D (.positive r i (.positive _ j (.positive _ i (.nil _))))
      (.positive r j (.positive _ i (.positive _ j (.nil _)))) := by
  intro hr hs Φ Φ' hΦ hΦ'
  obtain ⟨Ψ, hΨ, ⟨e⟩⟩ := isBraidingFunctor_of_three_crossings hprod hres r i j (Or.inl hij) hΦ
  obtain ⟨Ψ', hΨ', ⟨e'⟩⟩ :=
    isBraidingFunctor_of_three_crossings hprod hres r j i (Or.inr hij) hΦ'
  obtain ⟨c⟩ := hΨ.nonempty_iso_cast (crossingPerm_braid hij) hΨ'
    (congrArg (labels C w) hs) (congrArg (labels C w) hr)
  exact ⟨Functor.isoWhiskerRight e _ ≪≫ c ≪≫ Functor.isoWhiskerLeft _ e'.symm⟩

end FloerLinks.Webster

end
