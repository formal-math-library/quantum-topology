/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KhovanovRozansky.Rasmussen.Bigrading
import Canon.Lemmas.KhovanovRozansky.Rasmussen.CardPart

/-!
# The third grading of Rasmussen's complex

The differential `d₊` lowers the exterior degree by one, so its homology `H⁺` is graded by it as
well, and the filtration of each bidegree is the one of this grading.

## Main definitions

* `KhovanovRozansky.Rasmussen.gradedPiece`: the classes of the cycles of `d₊` of given homological,
  quantum and exterior degree.

## Main results

* `KhovanovRozansky.Rasmussen.isInternal_gradedPiece`: `H⁺` is triply graded.
* `KhovanovRozansky.Rasmussen.filtration_eq_iSup_gradedPiece`: the filtration is that of the
  grading.
-/

noncomputable section

namespace KhovanovRozansky
namespace Rasmussen

variable (n : ℕ) {m : ℕ} (w : List (Fin (m - 1) × Bool))

/-- The projection of the cube of resolutions onto the exterior degree `c`. -/
def cardProj (c : ℕ) : CubeSpace w (MvPolynomial (Mark w) ℚ) →ₗ[ℚ]
    CubeSpace w (MvPolynomial (Mark w) ℚ) :=
  LinearMap.pi fun ε => (cardPart c).restrictScalars ℚ ∘ₗ LinearMap.proj ε

/-- The coefficients of the projection onto an exterior degree. -/
theorem cardProj_apply (c : ℕ) (z : CubeSpace w (MvPolynomial (Mark w) ℚ)) (ε I) :
    cardProj w c z ε I = if I.card = c then z ε I else 0 :=
  cardPart_apply c (z ε) I

/-- The differential `d₊` lowers the exterior degree by one. -/
theorem dPlusPoly_cardProj_succ (c : ℕ) (z : CubeSpace w (MvPolynomial (Mark w) ℚ)) :
    dPlusPoly n w (cardProj w (c + 1) z) = cardProj w c (dPlusPoly n w z) :=
  funext fun ε => contract_cardPart _ c (z ε)

/-- The differential `d₊` vanishes in exterior degree zero. -/
theorem dPlusPoly_cardProj_zero (z : CubeSpace w (MvPolynomial (Mark w) ℚ)) :
    dPlusPoly n w (cardProj w 0 z) = 0 :=
  funext fun ε => contract_cardPart_zero _ (z ε)

/-- The component of a cycle of `d₊` in an exterior degree is a cycle. -/
theorem cardProj_mem_ker (c : ℕ) (z : ↥(LinearMap.ker (dPlusPoly n w))) :
    cardProj w c z ∈ LinearMap.ker (dPlusPoly n w) := by
  rw [LinearMap.mem_ker]
  cases c with
  | zero => exact dPlusPoly_cardProj_zero n w _
  | succ c => rw [dPlusPoly_cardProj_succ, LinearMap.mem_ker.1 z.2, map_zero]

/-- The projection of the cycles of `d₊` onto an exterior degree. -/
def cardProjCycles (c : ℕ) :
    ↥(LinearMap.ker (dPlusPoly n w)) →ₗ[ℚ] ↥(LinearMap.ker (dPlusPoly n w)) :=
  ((cardProj w c).domRestrict _).codRestrict _ (cardProj_mem_ker n w c)

/-- The projection of `H⁺` onto an exterior degree. -/
def homologyPlusCard (c : ℕ) : homologyPlus n w →ₗ[ℚ] homologyPlus n w :=
  Submodule.liftQ _ (cycleClass n w ∘ₗ cardProjCycles n w c) fun z hz => by
    obtain ⟨u, hu⟩ := hz
    refine (cycleClass_eq_zero_iff n w _).2 ⟨cardProj w (c + 1) u, ?_⟩
    rw [dPlusPoly_cardProj_succ, hu]
    rfl

/-- The projection of `H⁺` onto an exterior degree on classes. -/
theorem homologyPlusCard_cycleClass (c : ℕ) (z : ↥(LinearMap.ker (dPlusPoly n w))) :
    homologyPlusCard n w c (cycleClass n w z) = cycleClass n w (cardProjCycles n w c z) :=
  rfl

/-- **The pieces of the triple grading of `H⁺`**: the classes of the cycles of `d₊` of homological
degree `i`, quantum degree `j` and exterior degree `c`, so of `a`-exponent `writhe w + m - 2 c`. -/
def gradedPiece (i j : ℤ) (c : ℕ) : Submodule ℚ (homologyPlus n w) :=
  ((cubePiece n w i j (2 * c - writhe w - m) ⊓ LinearMap.eqLocus (cardProj w c) .id).submoduleOf
    (LinearMap.ker (dPlusPoly n w))).map (cycleClass n w)

/-- The pieces consist of the classes of the homogeneous cycles. -/
theorem mem_gradedPiece_iff {i j : ℤ} {c : ℕ} {y : homologyPlus n w} :
    y ∈ gradedPiece n w i j c ↔ ∃ z : ↥(LinearMap.ker (dPlusPoly n w)),
      ((z : CubeSpace w _) ∈ cubePiece n w i j (2 * c - writhe w - m) ∧ cardProj w c z = z) ∧
        cycleClass n w z = y :=
  Iff.rfl

/-- A piece lies in the step of the filtration of its `a`-exponent. -/
theorem gradedPiece_le_filtration (i j : ℤ) (c : ℕ) :
    gradedPiece n w i j c ≤ filtration n w i j (2 * c - writhe w - m) := by
  rintro y ⟨z, hz, rfl⟩
  exact (mem_filtration_iff n w _ _ _ _).2 ⟨z, hz.1, rfl⟩

/-- The component of a cycle of a bidegree in an exterior degree. -/
theorem cycleClass_cardProjCycles_mem {i j p : ℤ} {z : ↥(LinearMap.ker (dPlusPoly n w))}
    (hz : (z : CubeSpace w _) ∈ cubePiece n w i j p) (c : ℕ) :
    cycleClass n w (cardProjCycles n w c z) ∈
      ⨆ _ : p ≤ 2 * (c : ℤ) - writhe w - m, gradedPiece n w i j c := by
  rw [mem_cubePiece_iff] at hz
  by_cases hp : p ≤ 2 * (c : ℤ) - writhe w - m
  · rw [iSup_pos hp]
    refine (mem_gradedPiece_iff n w).2 ⟨_, ⟨(mem_cubePiece_iff n w _ _ _ _).2 fun ε I => ?_, ?_⟩,
      rfl⟩
    · show (_ → MatrixFactorization.HasDegree (cardProj w c z ε I) _) ∧ (_ → cardProj w c z ε I = 0)
      rw [cardProj_apply]
      split_ifs with h
      · subst h
        exact ⟨fun h => (hz ε I).1 ⟨h.1, hp⟩, fun h => (hz ε I).2 fun h' => h ⟨h'.1, le_rfl⟩⟩
      · exact ⟨fun _ => MatrixFactorization.HasDegree.zero _, fun _ => rfl⟩
    · refine funext fun ε => funext fun I => ?_
      show cardProj w c (cardProj w c z) ε I = cardProj w c z ε I
      simp only [cardProj_apply]
      split_ifs <;> rfl
  · have : cardProjCycles n w c z = 0 := Subtype.ext (funext fun ε => funext fun I =>
      (cardProj_apply w c z ε I).trans (by
        split_ifs with h
        exacts [(hz ε I).2 fun h' => hp (h ▸ h'.2), rfl]))
    rw [this, map_zero]
    exact zero_mem _

/-- A cycle of `d₊` is the sum of its components in the exterior degrees. -/
theorem sum_cardProjCycles (z : ↥(LinearMap.ker (dPlusPoly n w))) :
    ∑ c ∈ Finset.range (Fintype.card (Mark w) + 1), cardProjCycles n w c z = z := by
  refine Subtype.ext (funext fun ε => funext fun I => ?_)
  rw [AddSubmonoidClass.coe_finsetSum, Finset.sum_apply, Finset.sum_apply]
  refine (Finset.sum_congr rfl fun c _ => cardProj_apply w c z ε I).trans ?_
  rw [Finset.sum_ite_eq, if_pos (Finset.mem_range.2 (Nat.lt_succ_of_le (Finset.card_le_univ I)))]

/-- **The filtration of Rasmussen's complex is that of the third grading of `H⁺`**: its step `p` in
a bidegree is the sum of the pieces whose `a`-exponent `writhe w + m - 2 c` is at most `-p`. -/
theorem filtration_eq_iSup_gradedPiece (i j p : ℤ) : filtration n w i j p =
    ⨆ (c : ℕ) (_ : p ≤ 2 * (c : ℤ) - writhe w - m), gradedPiece n w i j c := by
  refine le_antisymm ?_ (iSup₂_le fun c hc =>
    (gradedPiece_le_filtration n w i j c).trans (filtration_antitone n w i j hc))
  intro y hy
  obtain ⟨z, hz, rfl⟩ := (mem_filtration_iff n w i j p y).1 hy
  rw [← sum_cardProjCycles n w z, map_sum]
  exact Submodule.sum_mem _ fun c _ =>
    Submodule.mem_iSup_of_mem c (cycleClass_cardProjCycles_mem n w hz c)

/-- The projection of `H⁺` onto an exterior degree fixes it and kills the others. -/
theorem homologyPlusCard_of_mem {i j : ℤ} {c c' : ℕ} {y : homologyPlus n w}
    (hy : y ∈ gradedPiece n w i j c') :
    homologyPlusCard n w c y = if c' = c then y else 0 := by
  obtain ⟨z, ⟨-, hz⟩, rfl⟩ := (mem_gradedPiece_iff n w).1 hy
  rw [homologyPlusCard_cycleClass]
  split_ifs with h
  · subst h
    exact congrArg (cycleClass n w) (Subtype.ext hz)
  · rw [show cardProjCycles n w c z = 0 from Subtype.ext (funext fun ε => funext fun I => ?_),
      map_zero]
    refine (cardProj_apply w c z ε I).trans (ite_eq_right_iff.2 fun hI => ?_)
    rw [← hz, cardProj_apply, if_neg fun h' => h (h'.symm.trans hI)]

/-- **`H⁺` is triply graded**: it is the internal direct sum of the pieces of homological degree
`i`, quantum degree `j` and exterior degree `c`. -/
theorem isInternal_gradedPiece :
    DirectSum.IsInternal fun q : ℤ × ℤ × ℕ => gradedPiece n w q.1 q.2.1 q.2.2 := by
  classical
  refine DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top (fun q => ?_) ?_
  · rw [Submodule.disjoint_def]
    intro y hy hy'
    let P := homologyPlusCard n w q.2.2 ∘ₗ homologyPlusProj n w q.1 q.2.1
    have h1 : P y = y := by
      rw [LinearMap.comp_apply,
        homologyPlusProj_of_mem n w (gradedPiece_le_filtration n w _ _ _ hy), if_pos ⟨rfl, rfl⟩,
        homologyPlusCard_of_mem n w hy, if_pos rfl]
    have h2 : ⨆ (q') (_ : q' ≠ q), gradedPiece n w (q' : ℤ × ℤ × ℕ).1 q'.2.1 q'.2.2 ≤
        LinearMap.ker P := iSup₂_le fun q' hq' x hx => by
      rw [LinearMap.mem_ker, LinearMap.comp_apply,
        homologyPlusProj_of_mem n w (gradedPiece_le_filtration n w _ _ _ hx)]
      split_ifs with h
      · rw [homologyPlusCard_of_mem n w hx, if_neg fun h' =>
          hq' (Prod.ext h.1 (Prod.ext h.2 h'))]
      · exact map_zero _
    rw [← h1]
    exact h2 hy'
  · rw [eq_top_iff, ← (isInternal_iSup_filtration n w).submodule_iSup_eq_top]
    refine iSup_le fun q => iSup_le fun p => ?_
    rw [filtration_eq_iSup_gradedPiece]
    exact iSup₂_le fun c _ => le_iSup (fun q : ℤ × ℤ × ℕ => gradedPiece n w q.1 q.2.1 q.2.2)
      (q.1, q.2, c)

end Rasmussen
end KhovanovRozansky
