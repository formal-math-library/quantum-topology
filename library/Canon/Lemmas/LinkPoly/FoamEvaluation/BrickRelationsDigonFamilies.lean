/-
Dual families pass from digons to their merges.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.BrickRelationsDigon
import Canon.Lemmas.LinkPoly.FoamEvaluation.BrickRelationsSwitchFamilies
import Canon.Lemmas.LinkPoly.FoamEvaluation.BrickWebLegs
import Canon.Lemmas.LinkPoly.FoamEvaluation.GradedFamiliesBijection

/-!
# The digon relation

The merged height differs from that of a digon at the middle brick by one unit, moved by one of the
`m + 1` changing pigments.  The foams of this step, decorated by the powers `t ≤ m` of the variable
of that pigment, have degrees `2 t - m` and colour matrices without kernel, so the web of the digon
is the sum of `m + 1` shifted copies of the merged web.

* `GlFoam.Brick.eq_of_isStep_mergeEquiv`: the steps of a digon.
* `GlFoam.Brick.sum_stepEuler_mergeEquiv`: their Euler characteristics add up to `m`.
* `GlFoam.Brick.hasUnimodularRelation_merged`: the relation.
* `GlFoam.Brick.hasDualFamilies_merge`, `GlFoam.Brick.hasIntegralSplitting_merge`: dual families and
  integral splittings of a digon give those of its merge.
-/

namespace GlFoam

set_option maxSynthPendingDepth 3

namespace Brick

open FoamBetween MvPolynomial
open LaurentPolynomial (T)

variable {N : ℕ} {H : ℤ × ℤ →₀ ℤ} {i j δ : ℤ} {m : ℕ}

/-- A family of a digon and the merged one differ by a step at the middle brick. -/
theorem isStep_mergeEquiv (hc : CanMerge H i j δ m)
    (x : Σ h : HeightFamily (merged H i j) N, ↥(changing h.1 (i, j + 1) (i, j))) :
    IsStep (i, j + 1) x.1.1 (mergeEquiv hc x).1 ∨ IsStep (i, j + 1) (mergeEquiv hc x).1 x.1.1 := by
  rcases hc.sign with e | e
  · refine Or.inr fun a => ⟨fun r hr => ?_, ?_⟩
    · simp [Finsupp.single_eq_of_ne hr]
    · simp only [mergeEquiv_apply, Finsupp.add_apply, Finsupp.single_eq_same, e]
      split_ifs <;> omega
  · refine Or.inl fun a => ⟨fun r hr => ?_, ?_⟩
    · simp [Finsupp.single_eq_of_ne hr]
    · simp only [mergeEquiv_apply, Finsupp.add_apply, Finsupp.single_eq_same, e]
      split_ifs <;> omega

/-- The steps of a digon only join a family with those that merge to it. -/
theorem eq_of_isStep_mergeEquiv (hc : CanMerge H i j δ m) {γ : HeightFamily (merged H i j) N}
    (x : Σ h : HeightFamily (merged H i j) N, ↥(changing h.1 (i, j + 1) (i, j)))
    (hs : IsStep (i, j + 1) γ.1 (mergeEquiv hc x).1 ∨
      IsStep (i, j + 1) (mergeEquiv hc x).1 γ.1) : x.1 = γ := by
  have hoff : ∀ a r, r ≠ (i, j + 1) → x.1.1 a r = γ.1 a r := fun a r hr => by
    have e := hs.elim (fun hs => (hs a).1 r hr) fun hs => ((hs a).1 r hr).symm
    simpa [Finsupp.single_eq_of_ne hr] using e
  refine Subtype.ext (funext fun a => Finsupp.ext fun r => ?_)
  by_cases hr : r = (i, j + 1)
  · rw [hr, ← x.1.merged_level a, ← γ.merged_level a]
    exact hoff a _ (by simp)
  · exact hoff a r hr

/-- Only the last pigment moves in a step of a digon. -/
theorem mergeEquiv_middle_eq_iff (hc : CanMerge H i j δ m)
    (x : Σ h : HeightFamily (merged H i j) N, ↥(changing h.1 (i, j + 1) (i, j))) (a : Fin N) :
    (mergeEquiv hc x).1 a (i, j + 1) = x.1.1 a (i, j + 1) ↔ a ≠ x.2.1 := by
  have : δ ≠ 0 := by rcases hc.sign with rfl | rfl <;> simp
  by_cases h : a = x.2.1 <;> simp [h, this]

/-- The Euler characteristics of a step of a digon add up to `m`. -/
theorem sum_stepEuler_mergeEquiv (hc : CanMerge H i j δ m)
    (x : Σ h : HeightFamily (merged H i j) N, ↥(changing h.1 (i, j + 1) (i, j))) :
    ∑ y ∈ pigmentPairs N, stepEuler (i, j + 1) x.1.1 (mergeEquiv hc x).1 y.1 y.2 = m := by
  classical
  rw [sum_pairs_stepEuler _ _ _ {x.2.1} fun a => by
      rw [mergeEquiv_middle_eq_iff, Finset.mem_singleton],
    Finset.sum_singleton, ← sum_legCount_merged hc x.1 x.2.2,
    ← Finset.sum_erase Finset.univ (a := x.2.1) (by simp [stepEuler])]
  refine Finset.sum_congr rfl fun a ha => ?_
  simp only [stepEuler, mergeEquiv_middle_eq_iff, Finset.ne_of_mem_erase ha, ne_eq, not_true,
    not_false_eq_true, iff_true, if_false, legCount_sub_comm (x.1.1 x.2.1) (x.1.1 a)]

/-- The decoration of a step of a digon is the power of the variable of the last pigment. -/
theorem stepPower_mergeEquiv (hc : CanMerge H i j δ m)
    (x : Σ h : HeightFamily (merged H i j) N, ↥(changing h.1 (i, j + 1) (i, j))) (t : ℕ) :
    stepPower (i, j + 1) x.1.1 (mergeEquiv hc x).1 t =
      algebraMap (MvPolynomial (Fin N) ℤ) _ (X x.2.1) ^ t := by
  have hS : (Finset.univ.filter fun a =>
      (mergeEquiv hc x).1 a (i, j + 1) ≠ x.1.1 a (i, j + 1)) = {x.2.1} :=
    Finset.ext fun a => by
      rw [Finset.mem_filter, Finset.mem_singleton, ne_eq, mergeEquiv_middle_eq_iff]
      simp
  rw [stepPower, hS, Finset.prod_singleton]

/-- A vector on the families of a digon that all weighted powers annihilate is zero, for
coefficients in any domain. -/
theorem eq_zero_of_merge_rows {k L : Type*} [CommRing k] [IsDomain k] [Field L]
    (φ : MvPolynomial (Fin N) k →+* L) (hφ : Function.Injective φ) (hc : CanMerge H i j δ m)
    (w : HeightFamily (merged H i j) N → HeightFamily H N → L)
    (hw : ∀ γ a, ¬ (IsStep (i, j + 1) γ.1 a.1 ∨ IsStep (i, j + 1) a.1 γ.1) → w γ a = 0)
    (hne : ∀ x, w x.1 (mergeEquiv hc x) ≠ 0)
    (y : HeightFamily H N → L)
    (h : ∀ (t : Fin (m + 1)) γ,
      ∑ a, w γ a * specialValue (coefficientHom φ) (stepPower (i, j + 1) γ.1 a.1 t) * y a = 0) :
    y = 0 := by
  classical
  funext a
  obtain ⟨⟨γ, c⟩, rfl⟩ := (mergeEquiv hc).surjective a
  refine congrFun (eq_zero_of_digon_rows φ hφ (γ.2.card_changing hc)
    (fun c => w γ (mergeEquiv hc ⟨γ, c⟩)) (fun c => hne ⟨γ, c⟩)
    (fun c => y (mergeEquiv hc ⟨γ, c⟩)) fun t => ?_) c
  refine Eq.trans ?_ (h t γ)
  rw [← (mergeEquiv hc).sum_comp, Fintype.sum_sigma, Finset.sum_eq_single γ]
  · exact Finset.sum_congr rfl fun c _ => by
      rw [stepPower_mergeEquiv hc ⟨γ, c⟩ t, specialValue_pow (algebraMap_mem_specialisable _ _),
        specialValue_algebraMap, coefficientHom_X]
  · intro γ' _ hγ'
    refine Finset.sum_eq_zero fun c _ => ?_
    rw [hw γ _ fun hs => hγ' (eq_of_isStep_mergeEquiv hc ⟨γ', c⟩ hs), zero_mul, zero_mul]
  · exact fun hγ => absurd (Finset.mem_univ γ) hγ

/-- **The digon relation**: the web of a digon is `m + 1` shifted copies of the merged web. -/
theorem hasUnimodularRelation_merged (hS : HasStepFoams N) (hc : CanMerge H i j δ m)
    (fz : ∀ a : HeightFamily H N, IsFillable (Γ := web H) (familyColouring H a.1))
    (γ₀ : HeightFamily (merged H i j) N) :
    HasUnimodularRelation N (web H) (fun _ : Fin (m + 1) => web (merged H i j))
      fun t => 2 * (t : ℤ) - m := by
  classical
  have hH : H = merged H i j + Finsupp.single (i, j + 1) ((1 : ℕ) : ℤ) ∨
      merged H i j = H + Finsupp.single (i, j + 1) ((1 : ℕ) : ℤ) := by
    rw [merged, copyValue, hc.second, Nat.cast_one]
    rcases hc.sign with rfl | rfl
    · exact Or.inr rfl
    · left
      rw [add_assoc, ← Finsupp.single_add, neg_add_cancel, Finsupp.single_zero, add_zero]
  obtain ⟨W, hW⟩ := hS (merged H i j) H (i, j + 1) 1 one_pos hH
  obtain ⟨W', hW'⟩ := hS H (merged H i j) (i, j + 1) 1 one_pos hH.symm
  have hex : ∀ γ : HeightFamily (merged H i j) N, ∃ c, c ∈ changing γ.1 (i, j + 1) (i, j) :=
    fun γ => Finset.card_pos.1 (by rw [γ.2.card_changing hc]; omega)
  have fm : ∀ γ : HeightFamily (merged H i j) N,
      IsFillable (Γ := web (merged H i j)) (familyColouring (merged H i j) γ.1) := fun γ => by
    obtain ⟨c, hcc⟩ := hex γ
    exact hW'.isFillable hW (isStep_mergeEquiv hc ⟨γ, c, hcc⟩).symm (fz _)
  obtain ⟨w, hM, hsq, h0⟩ := hW.exists_weights fm fz
  obtain ⟨w', hM', hsq', h0'⟩ := hW'.exists_weights fz fm
  have hdeg : ∀ t, (W t).toDecoratedFoam.degree N = 2 * (t : ℤ) - m ∧
      (W' t).toDecoratedFoam.degree N = 2 * (t : ℤ) - m := fun t => by
    obtain ⟨c, hcc⟩ := hex γ₀
    have hs := isStep_mergeEquiv hc ⟨γ₀, c, hcc⟩
    have hsum := sum_stepEuler_mergeEquiv hc ⟨γ₀, c, hcc⟩
    constructor
    · rw [hW.degree_eq t _ _ hs (fm _) (fz _), hsum, Nat.cast_one, one_mul]
    · rw [hW'.degree_eq t _ _ hs.symm (fz _) (fm _), Nat.cast_one, one_mul]
      have hoff : ∀ a r, r ≠ (i, j + 1) →
          (mergeEquiv hc ⟨γ₀, c, hcc⟩).1 a r = γ₀.1 a r := fun a r hr => by
        simp [Finsupp.single_eq_of_ne hr]
      simp only [stepEuler_comm hoff, hsum]
  refine ⟨?_, fun t => W t, fun t => W' (m - t), fun t => hW.isHomogeneous _,
    fun t => hW'.isHomogeneous _, fun t => (hdeg _).1, fun t => ?_, fun k _ _ L _ φ hφ x hx => ?_⟩
  · rw [moyEvaluation_merged hc, Finset.mul_sum,
      Fin.sum_univ_eq_sum_range fun t : ℕ =>
        T (2 * (t : ℤ) - m) * (web (merged H i j)).moyEvaluation N]
    rcases hc.sign with rfl | rfl
    · simp only [one_mul, mul_comm]
    · rw [← Finset.sum_range_reflect fun t : ℕ =>
        T (2 * (t : ℤ) - m) * (web (merged H i j)).moyEvaluation N]
      refine Finset.sum_congr rfl fun t ht => ?_
      have := Finset.mem_range.1 ht
      rw [mul_comm]
      congr 2
      omega
  · beta_reduce
    rw [(hdeg _).2]
    have := t.2
    omega
  have hX := injective_coefficientHom_X hφ
  have hz : specialValue (coefficientHom φ) (0 : RatFunInt N) = 0 :=
    (specialiseHom (coefficientHom φ)).map_zero
  have hv := fun b a => specialValue_weight hX W fun t => hM t b a
  have hv' := fun a b => specialValue_weight hX W' fun t => hM' t a b
  have um := fun γ => isSpecialUnit_webSquare hX (fm γ)
  have uz := fun a => isSpecialUnit_webSquare hX (fz a)
  refine ⟨fun he => ?_, fun he => ?_⟩
  · refine eq_zero_of_families x hx (eq_zero_of_merge_rows φ hφ hc
      (fun γ a => specialValue (coefficientHom φ) (w γ a))
      (fun γ a hs => (congrArg _ (h0 γ a hs)).trans hz) (fun z => (IsSpecialUnit.of_sq (hv _ _).1
        (um _) (isSpecialUnit_stepSquare hX _ _ _) (uz _)
        (hsq _ _ (isStep_mergeEquiv hc z))).2) _ fun t γ => ?_)
    rw [← (sum_mul_of_families hx (fun γ' => specialValue (coefficientHom φ)
      (colourMatrix N (W t) (familyColouring (merged H i j) γ.1) γ')) _
      fun a => (hv γ a).2 t).1]
    exact he t _ γ.2.isColouring
  · refine eq_zero_of_families x hx (eq_zero_of_merge_rows φ hφ hc
      (fun γ a => specialValue (coefficientHom φ) (w' a γ))
      (fun γ a hs => (congrArg _ (h0' a γ fun h => hs h.symm)).trans hz)
      (fun z => (IsSpecialUnit.of_sq (hv' _ _).1 (uz _) (isSpecialUnit_stepSquare hX _ _ _) (um _)
        (hsq' _ _ (isStep_mergeEquiv hc z).symm)).2) _ fun t γ => ?_)
    rw [← (sum_mul_of_families hx (fun γ' => specialValue (coefficientHom φ)
      (colourMatrix N (W' t) γ' (familyColouring (merged H i j) γ.1))) _
      fun a => ((hv' a γ).2 t).trans (by rw [stepPower_comm (i, j + 1) γ.1 a.1])).2]
    have := t.2
    simpa [show m - (m - (t : ℕ)) = t by omega] using he ⟨m - t, by omega⟩ _ γ.2.isColouring

/-- **Dual families of a digon give those of its merge.** -/
theorem hasDualFamilies_merge (hS : HasStepFoams N) (hc : CanMerge H i j δ m)
    (hQ : HasDualFamilies N (web H)) : HasDualFamilies N (web (merged H i j)) := by
  by_cases hγ : Nonempty (HeightFamily (merged H i j) N)
  · have h := (hasUnimodularRelation_merged hS hc (fun a => hQ.isFillable a.2.isColouring)
      hγ.some).hasFoamRelation.comp (Equiv.sumEmpty (Fin (m + 1)) Empty)
    refine HasFoamRelation.hasDualFamilies_summand (ι := Empty) (κ := Fin (m + 1))
      (Γs := Empty.elim) (s := Empty.elim) (t := fun t => 2 * (t : ℤ) - m) ?_ hQ fun l => l.elim
    convert h using 1 <;> funext x <;> rcases x with x | x <;> first | rfl | exact x.elim
  · refine hasDualFamilies_of_isEmpty fun γ hc' => hγ ?_
    obtain ⟨h, -⟩ := exists_familyColouring_eq hc'
    exact ⟨h⟩

/-- **A splitting of a digon gives one of its merge.** -/
theorem hasIntegralSplitting_merge (hS : HasStepFoams N) (hc : CanMerge H i j δ m)
    (hQ : HasIntegralSplitting N (web H)) : HasIntegralSplitting N (web (merged H i j)) := by
  by_cases hγ : Nonempty (HeightFamily (merged H i j) N)
  · exact (hasUnimodularRelation_merged hS hc (fun a => hQ.isFillable a.2.isColouring)
      hγ.some).hasIntegralSplitting_summand hQ 0
  · refine HasIntegralSplitting.of_isEmpty fun γ hc' => hγ ?_
    obtain ⟨h, -⟩ := exists_familyColouring_eq hc'
    exact ⟨h⟩

end Brick

end GlFoam
