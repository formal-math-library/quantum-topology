/-
The powers of a generating 1-morphism of the Kac–Moody 2-category as sums of divided powers.
-/
import Canon.KacMoody.IdempotentCompletion
import Canon.Lemmas.KacMoody.DividedPowerClasses
import Canon.Lemmas.KacMoody.DividedPowerObject

/-!
# Powers as sums of divided powers

In the completed 2-category of Khovanov and Lauda the `n`-th power of a generating 1-morphism is
the direct sum of shifts of its `n`-th divided power, as often as the quantum factorial `[n]!`
says.

## Main results

* `KacMoody.U.nonempty_dividedPower_replicate_iso`: **the decomposition** of a power.
-/

universe u v w

open CategoryTheory CategoryTheory.Bicategory CategoryTheory.Limits

namespace KacMoody.U

variable {I : Type u} {X : Type v} [AddCommGroup X]
  (k : Type w) [CommRing k] (α : I → X) (h : I → X →+ ℤ)
  (Q : I → I → MvPolynomial (Fin 2) k) (c : X → I → kˣ) [Fact (IsBubbleCompatible α h Q c)]
  (C : QuantumGroup.CartanDatum I) (hα : ∀ i j, h i (α j) = C.cartan i j) (hQ0 : ∀ i, Q i i = 0)
  (hQ : ∀ i j, i ≠ j → MvPolynomial.IsWeightedHomogeneous ![C.pairing i i, C.pairing j j]
    (Q i j) (-(2 * C.pairing i j)))

/-- The word of `n` equal letters is the direct sum of shifts of its `n`-th divided power; the
generating function of the degrees `d j` is `∏ j < n, (1 + q + ⋯ + q ^ j)`. -/
theorem exists_shiftObj_iso_biproduct (e : ℤˣ) (i : I) (n : ℕ) (lam mu : X)
    (hw : lam + QuantumGroup.Udot.wtDiv α [(e, i, n)] = mu) :
    letI := grading k α h Q c C hα hQ0 hQ
    ∃ (ι : Type) (_ : Fintype ι) (d : ι → ℕ),
      (∀ q : LaurentPolynomial ℤ,
        ∑ j, q ^ d j = ∏ j ∈ Finset.range n, ∑ s ∈ Finset.range (j + 1), q ^ s) ∧
      Nonempty (Shifted.shiftObj (word k α h Q c [(e, i, n)] lam mu hw) 0 ≅
        ⨁ fun j => divPowObj k α h Q c C hα hQ0 hQ [(e, i, n)] lam mu hw
          ((2 * (d j : ℤ) - (n.choose 2 : ℕ)) * (C.d i : ℤ))) := by
  let _ := grading k α h Q c C hα hQ0 hQ
  have hR : ∀ lam x y, coreRel (Ex := LeftGen I X) k α Q lam x y ⊆
      coreRel k α Q lam x y ∪ extendedRel k α h c lam x y := fun _ _ _ => Set.subset_union_left
  have hhom : ∀ lam x y ρ, ρ ∈ coreRel k α Q lam x y ∪ extendedRel k α h c lam x y →
      ρ ∈ PresentedBicategory.cells k (act α) (Gen.reg leftReg) (Gen.dom leftDom)
        (Gen.cod leftCod) lam x y →
      ∃ m, ρ ∈ PresentedBicategory.PreCell.homogeneousPart k (Gen.deg C h (leftDeg C h)) m :=
    fun lam x y _ hρ _ => hρ.elim (coreRel_homogeneous (leftDeg C h) hα
      (isHomogeneous_of_isWeightedHomogeneous C hQ) hQ0 lam x y)
      (extendedRel_homogeneous hα c lam x y)
  have hs (d : ℕ) : divShift C [(e, i, n)] + (2 * (d : ℤ) - (n.choose 2 : ℕ)) * (C.d i : ℤ) =
      0 - ((n.choose 2 : ℕ) - (d : ℤ)) * (2 * (C.d i : ℤ)) := by
    rw [show divShift C [(e, i, n)] = -((C.d i : ℤ) * (n.choose 2 : ℕ)) by simp [divShift]]
    ring
  obtain rfl | rfl := Int.units_eq_one_or e
  · obtain ⟨ι, _, d, hd, -, hiso⟩ := exists_classOfShiftedIdem_divHom_single (regEx := leftReg)
      (domEx := leftDom) (codEx := leftCod) i n lam mu hw Q hR hQ0 C (leftDeg C h) hα hhom
    exact ⟨ι, inferInstance, d, hd _, hiso 0 _ fun j => hs (d j)⟩
  · obtain ⟨ι, _, d, hd, -, hiso⟩ := exists_classOfShiftedIdem_divHom_single_down
      (regEx := leftReg) (domEx := leftDom) (codEx := leftCod) i n lam mu hw Q hR hQ0 C
      (leftDeg C h) hα hhom
    exact ⟨ι, inferInstance, d, hd _, hiso 0 _ fun j => hs (d j)⟩

/-- **The powers of a generating 1-morphism.** In the completed 2-category the `n`-th power of
`E_i 1_λ` (sign `1`) or `F_i 1_λ` (sign `-1`) is the direct sum of the `n`-th divided power taken
`[n]_i!` times: of its shifts by the integers `m j`, whose generating function is the quantum
factorial. -/
theorem nonempty_dividedPower_replicate_iso (e : ℤˣ) (i : I) (n : ℕ) (lam mu : X)
    (hw' : lam + QuantumGroup.Udot.wtDiv α (List.replicate n (e, i, 1)) = mu)
    (hw : lam + QuantumGroup.Udot.wtDiv α [(e, i, n)] = mu) :
    ∃ (ι : Type) (_ : Fintype ι) (m : ι → ℤ),
      (∑ j, LaurentPolynomial.T (m j) : LaurentPolynomial ℤ) =
        ∏ j ∈ Finset.range n, ∑ s ∈ Finset.range (j + 1),
          LaurentPolynomial.T ((2 * (s : ℤ) - (j : ℤ)) * (C.d i : ℤ)) ∧
      Nonempty ((dividedPower k α h Q c C hα hQ0 hQ (List.replicate n (e, i, 1)) lam mu hw' :
          completedHom k α h Q c C hα hQ0 hQ lam mu) ≅
        ⨁ fun j => ((completedShift k α h Q c C hα hQ0 hQ lam mu (m j)).obj
          (dividedPower k α h Q c C hα hQ0 hQ [(e, i, n)] lam mu hw) :
            completedHom k α h Q c C hα hQ0 hQ lam mu)) := by
  obtain ⟨ι, _, d, hd, hiso⟩ :=
    exists_shiftObj_iso_biproduct k α h Q c C hα hQ0 hQ e i n lam mu hw
  refine ⟨ι, inferInstance, fun j => (2 * (d j : ℤ) - (n.choose 2 : ℕ)) * (C.d i : ℤ),
    sum_T_eq_prod_quantum _ n d (hd _), ?_⟩
  let _ := grading k α h Q c C hα hQ0 hQ
  have h1 : ∀ s ∈ List.replicate n (e, i, 1), s.2.2 ≤ 1 :=
    fun s hs => (List.eq_of_mem_replicate hs).symm ▸ le_rfl
  have i₁ := SplitGrothendieck.nonempty_karOfIdem_iso_of_eq (B := U k α h Q c)
    (f := word k α h Q c (List.replicate n (e, i, 1)) lam mu hw')
    ((add_zero _).trans (divShift_eq_zero_of_le_one C _ h1))
    (divIdem_eq_id_of_le_one _ h1 lam mu hw') (divIdem_comp_self k α h Q c hQ0 _ lam mu hw')
    (divIdem_mem_deg k α h Q c C hα hQ0 hQ _ lam mu hw') (Category.id_comp _) (Grading.id_mem _)
  have i₂ := nonempty_karOfIdem_id_iso_of_eq (B := U k α h Q c)
    (divHom_replicate_eq e i n lam mu hw' hw) 0
  have h2 := dividedPower_eq_divPowObj (c := c) C hα hQ0 hQ (List.replicate n (e, i, 1)) lam mu hw'
  have h3 := fun j => translate_dividedPower (c := c) C hα hQ0 hQ [(e, i, n)] lam mu hw
    ((2 * (d j : ℤ) - (n.choose 2 : ℕ)) * (C.d i : ℤ))
  exact ⟨eqToIso h2 ≪≫ i₁.some ≪≫ i₂.some ≪≫ hiso.some ≪≫
    biproduct.mapIso fun j => eqToIso (h3 j).symm⟩

end KacMoody.U
