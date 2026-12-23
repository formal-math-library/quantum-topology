/-
The wheeling maps of a doubled colour and the halved strut.
-/
import Canon.Lemmas.Jacobi.Parallel.Symmetrization
import Canon.Lemmas.Jacobi.Parallel.WheelingDoubling
import Canon.Lemmas.Jacobi.Wheeling.AllColours
import Canon.Lemmas.Jacobi.Wheeling.WheelsCabling
import Canon.Lemmas.Jacobi.Wheeling.WheelsLinear

/-!
# The wheeling maps of a doubled colour

The wheeling map at either colour of a doubled open diagram is the double of the wheeling map. The
wheels element is fixed by the wheeling map, and the wheeling map of `exp (⌢ / 2)` is
`Ω exp (⌢ / 2)`. So the parallels of `χ (∂_Ω ∂_Ω exp (⌢ / 2))` are the wheeled symmetrisation of
`exp ((x + y)² / 2)`.

## Main results

* `Jacobi.wheeledSymmetrization_doubledColours`: parallels and the two wheeling maps.
* `Jacobi.wheelingMap_component_wheelsElement`: `∂_Ω Ω = Ω`.
* `Jacobi.wheelingMap_halfStrutPower`: `∂_Ω exp (⌢ / 2) = Ω exp (⌢ / 2)`.
-/

noncomputable section

namespace Jacobi

open TangleSpace TangleDiagram

variable {K : Type*} [Field K] [CharZero K]

/-- The wheeling map at either colour of a doubled diagram. -/
theorem wheelingMap_doubling {S : Type} [DecidableEq S] {κ : S → SiteKind} {x y : S}
    (hx : κ x = SiteKind.asterisk) (hy : κ y = SiteKind.asterisk) (hxy : x ≠ y) (s : S)
    (hs : s = x ∨ s = y) (hs' : κ s = SiteKind.asterisk ∨ κ s = SiteKind.circledAsterisk)
    (D : TangleDiagram S) (hD : D.legs y = []) :
    wheelingMap K s hs' (doubling κ x y hx hy (of K κ D)) =
      doubling κ x y hx hy (wheelingMap K x (Or.inl hx) (of K κ D)) := by
  classical
  have hfix : legFree κ y (Or.inl hy) (of K κ D) = of K κ D := by
    rw [legFree_of, if_pos (by rw [TangleDiagram.numLegs, hD]; rfl)]
  have hle : doubling κ x y hx hy (of K κ D) ∈ legsLE K κ s (D.numLegs x) := by
    rw [doubling_of]
    refine Submodule.sum_mem _ fun T _ => of_mem_legsLE K κ s _ ?_
    change (D.recolourLegs x y T s).length ≤ (D.legs x).length
    rw [recolourLegs, movedLegs]
    rcases hs with rfl | rfl
    · rw [if_neg hxy, List.append_nil]
      exact List.length_filter_le _ _
    · rw [hD, List.filter_nil, List.nil_append, if_pos rfl]
      exact List.length_filter_le _ _
  rw [wheelingMap_eq_diffOpUpTo K s hs' hle,
    wheelingMap_eq_diffOpUpTo K x (Or.inl hx) (of_mem_legsLE K κ x D le_rfl),
    diffOpUpTo_apply, diffOpUpTo_apply, LinearMap.sum_apply, LinearMap.sum_apply, map_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  have h := diffOp_doubling κ hx hy hxy s hs hs'
    (GradedCompletion.component _ d (wheelsElement K)) (of K κ D)
  rwa [hfix] at h

/-- The wheeling map at either colour commutes with doubling open diagrams. -/
theorem wheelingMap_doubledColours (s : Colour 2) (u : OpenSpace K) :
    wheelingMap K s (Or.inl rfl) (doubledColours K u) =
      doubledColours K (wheelingMap K () (Or.inl rfl) u) := by
  induction u using induction_on with
  | h0 => simp only [map_zero]
  | hadd a b ha hb => simp only [map_add, ha, hb]
  | hsmul r a ha => simp only [map_smul, ha]
  | hof D =>
    have hE := embedSites_of K (fun _ : Unit => SiteKind.asterisk) (colourKinds 2)
      (isPartialInv_const_unit (0 : Colour 2)) (fun _ => rfl) D
    simp only [doubledColours, LinearMap.comp_apply]
    rw [embedSites_wheelingMap (fun _ : Unit => SiteKind.asterisk) (colourKinds 2)
      (isPartialInv_const_unit (0 : Colour 2)) (fun _ => rfl) () (Or.inl rfl) (Or.inl rfl)]
    erw [hE]
    refine wheelingMap_doubling (x := (0 : Colour 2)) (y := 1) rfl rfl (by decide) s ?_ _ _ rfl
    rcases Fin.exists_fin_two.1 ⟨s, rfl⟩ with h | h
    · exact Or.inl h
    · exact Or.inr h

/-- The wheeled symmetrisation of a doubled diagram is the parallel of a symmetrisation. -/
theorem wheeledSymmetrization_doubledColours (u : OpenSpace K) :
    wheeledSymmetrization K 2 (doubledColours K u) =
      parallelStrands K 2
        (symmetrizationAt K () (fun _ => SiteKind.asterisk) (fun _ => SiteKind.interval)
          (Or.inl ⟨rfl, rfl⟩) (fun t ht => absurd (Subsingleton.elim t ()) ht)
          (wheelingMap K () (Or.inl rfl) (wheelingMap K () (Or.inl rfl) u))) := by
  rw [parallelStrands_symmetrizationAt]
  rw [wheeledSymmetrization, LinearMap.comp_apply]
  refine congrArg _ ?_
  change wheelingMap K (0 : Colour 2) (Or.inl rfl)
    (wheelingMap K (1 : Colour 2) (Or.inl rfl) (doubledColours K u)) = _
  rw [wheelingMap_doubledColours, wheelingMap_doubledColours]

/-- **The wheeling map fixes the wheels element.** -/
theorem wheelingMap_component_wheelsElement (d : ℕ) :
    wheelingMap K () (Or.inl rfl) (GradedCompletion.component _ d (wheelsElement K)) =
      GradedCompletion.component _ d (wheelsElement K) := by
  have hle : GradedCompletion.component _ d (wheelsElement K) ∈
      legsLE K (fun _ : Unit => SiteKind.asterisk) () d :=
    map_mem_of_mem_legSpan LinearMap.id _
      (fun D hD => of_mem_legsLE K _ () D (le_of_eq hD))
      (component_wheelsElement_mem_legSpan d)
  rw [wheelingMap_eq_diffOpUpTo K () (Or.inl rfl) hle, diffOpUpTo_apply, LinearMap.sum_apply,
    Finset.sum_range_succ', component_zero_wheelsElement, diffOp_one_eq_id, LinearMap.id_apply]
  refine add_eq_right.2 (Finset.sum_eq_zero fun j _ => ?_)
  have h0 := map_mem_of_mem_legSpan
    ((diffOp K () (Or.inl rfl)).flip (GradedCompletion.component _ d (wheelsElement K))) ⊥
    (fun C hC => by
      have : Nonempty C.L := by
        rcases h : C.legs () with _ | ⟨l, -⟩
        · simp [TangleDiagram.numLegs, h] at hC
        · exact ⟨l⟩
      rw [Submodule.mem_bot, LinearMap.flip_apply]
      exact diffOp_of_component_wheelsElement_eq_zero K C d)
    (component_wheelsElement_mem_legSpan (k := K) (j + 1))
  exact (Submodule.mem_bot K).1 h0

variable (K) in
/-- The term of degree `d` of `exp (⌢ / 2)`. -/
def halfStrutPower (d : ℕ) : OpenSpace K :=
  ((2 : K) ^ d * d.factorial)⁻¹ • (of K _ SmallDiagram.strut : OpenSpace K) ^ d

/-- **The wheeling map of `exp (⌢ / 2)`** is `Ω exp (⌢ / 2)`. -/
theorem wheelingMap_halfStrutPower (d : ℕ) :
    wheelingMap K () (Or.inl rfl) (halfStrutPower K d) =
      ∑ p ∈ Finset.antidiagonal d,
        GradedCompletion.component _ p.1 (wheelsElement K) * halfStrutPower K p.2 := by
  rw [halfStrutPower, map_smul, wheelingMap_strut_pow, Finset.smul_sum,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => GradedCompletion.component _ i (wheelsElement K) * halfStrutPower K j)]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjd : j ≤ d := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
  rw [halfStrutPower, mul_smul_comm, smul_smul, mul_comm (GradedCompletion.component _ j _)]
  congr 1
  have h1 : (d.factorial : K) = d.choose j * j.factorial * (d - j).factorial := by
    exact_mod_cast (Nat.choose_mul_factorial_mul_factorial hjd).symm
  have h2 : (2 : K) ^ d = 2 ^ j * 2 ^ (d - j) := by rw [← pow_add, Nat.add_sub_cancel' hjd]
  have hc : (d.choose j : K) ≠ 0 := Nat.cast_ne_zero.2 (Nat.choose_pos hjd).ne'
  push_cast
  have hj' : (j.factorial : K) ≠ 0 := Nat.cast_ne_zero.2 j.factorial_ne_zero
  rw [h1, h2]
  field_simp

end Jacobi

end
