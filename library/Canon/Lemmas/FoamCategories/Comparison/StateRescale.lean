/-
Scalars and signs at the steps of complexes of tuples of states.
-/
import Canon.Lemmas.FoamCategories.Comparison.CrossingFamilies
import Canon.Lemmas.FoamCategories.Comparison.MappedStates

/-!
# States with scalars at the steps

A step changes the state of one place by one degree.  Units at the steps that are products of
units depending on the states of that place and signs of the places before it in another order
are quotients of units at the tuples, so they do not change the homology.

* `FoamCat.ColouredKR.exists_tupleUnits`: **units at tuples of graded states**.
* `FoamCat.ColouredKR.MappedPlace.exists_stateUnits`: units at the states of a place.
* `FoamCat.ColouredKR.exists_splitTerms_rescale`: **units at the steps absorbed**.
-/

noncomputable section

namespace FoamCat.ColouredKR

open MvPolynomial CategoryTheory

variable {k P : Type} {colP : P → ℕ}

/-- Units on the states of a place with prescribed quotients at the steps. -/
theorem MappedPlace.exists_stateUnits {τ : Type} [CommRing k] {G : Type*} [CommGroup G] :
    ∀ (p : MappedPlace k τ colP) (u : p.State → p.State → G),
      ∃ ν : p.State → G, ∀ t t', p.degree t' = p.degree t + 1 → ν t' = u t t' * ν t
  | .inl _, _ => ⟨fun _ => 1, fun t t' h => absurd h (by simp [MappedPlace.degree])⟩
  | .inr ⟨a, b, positive, φ, hφ⟩, u => by
    obtain ⟨ν, hν⟩ := ColouredKR.exists_stateUnits positive u
    refine ⟨ν, fun t t' h => hν t t' ?_⟩
    simp only [MappedPlace.degree, Place.degree, stateDegree, CrossingStep, signOf] at h ⊢
    cases positive <;> simp only [Bool.false_eq_true, if_false, if_true] at h ⊢ <;> omega

/-- The signs of two orders at a raised place differ by the change of the sum over their
inversions. -/
theorem cast_inversions_update {m : ℕ} {π : Fin m → ℕ} (hπ : Function.Injective π)
    (d : Fin m → ZMod 2) (i : Fin m) :
    (∑ b, ∑ a, if a < b ∧ π b < π a then
        (d a + if a = i then 1 else 0) * (d b + if b = i then 1 else 0) else 0) =
      (∑ b, ∑ a, if a < b ∧ π b < π a then d a * d b else 0) +
        ((∑ a ∈ Finset.univ.filter (fun a => π a < π i), d a) +
          ∑ a ∈ Finset.univ.filter (· < i), d a) := by
  have h : ∀ a b, (if a < b ∧ π b < π a then
      (d a + if a = i then 1 else 0) * (d b + if b = i then 1 else 0) else 0) =
      (if a < b ∧ π b < π a then d a * d b else 0) +
        ((if b = i then (if a < b ∧ π b < π a then d a else 0) else 0) +
          if a = i then (if a < b ∧ π b < π a then d b else 0) else 0) := by
    intro a b
    by_cases hab : a < b ∧ π b < π a
    · rcases eq_or_ne b i with rfl | hb
      · simp [hab, hab.1.ne]
        ring
      · simp [hab, hb]
        split <;> ring
    · simp [hab]
  simp only [h, Finset.sum_add_distrib, Finset.sum_filter]
  rw [Finset.sum_comm (f := fun b a => if a = i then _ else _)]
  simp only [Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq', Finset.mem_univ,
    if_true, ← Finset.sum_add_distrib]
  refine congrArg Finset.univ.sum (funext fun a => congrArg _ ?_)
  rcases lt_trichotomy a i with ha | rfl | ha
  · rcases lt_or_gt_of_ne (hπ.ne ha.ne) with hp | hp <;>
      simp [ha, hp, ha.not_gt, hp.not_gt, CharTwo.add_self_eq_zero]
  · simp
  · rcases lt_or_gt_of_ne (hπ.ne ha.ne') with hp | hp <;>
      simp [ha, hp, ha.not_gt, hp.not_gt]

/-- The signs of even and odd integers, as units of a ring. -/
theorem negOnePow_congr_cast {a b : ℤ} (h : (a : ZMod 2) = b) : a.negOnePow = b.negOnePow := by
  rw [Int.negOnePow_eq_iff, even_iff_two_dvd]
  refine (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).1 ?_
  rw [Int.cast_sub, h, sub_self]

variable [CommRing k] {m : ℕ}

/-- **Units at tuples of graded states.**  If at each place units with prescribed quotients at
the steps of one degree exist, there are units at the tuples with quotients at the steps given by
units of the changed place and the signs of the places before it in two orders. -/
theorem exists_tupleUnits {S : Fin m → Type} (deg : ∀ l, S l → ℤ)
    (u : ∀ l, S l → S l → kˣ)
    (hν : ∀ l, ∃ ν : S l → kˣ, ∀ t t', deg l t' = deg l t + 1 → ν t' = u l t t' * ν t)
    {π : Fin m → ℕ} (hπ : Function.Injective π) :
    ∃ μ : (∀ l, S l) → kˣ, ∀ τ τ' : ∀ l, S l, ∀ i, (∀ l ≠ i, τ' l = τ l) →
      deg i (τ' i) = deg i (τ i) + 1 →
        μ τ' = u i (τ i) (τ' i) * Units.map (Int.castRingHom k).toMonoidHom
          (Int.negOnePow ((∑ l ∈ Finset.univ.filter (fun l => π l < π i), deg l (τ l)) +
            ∑ l ∈ Finset.univ.filter (· < i), deg l (τ l))) * μ τ := by
  classical
  choose ν hν using hν
  let Q : (∀ l, S l) → ℤ := fun τ => ∑ b, ∑ a, if a < b ∧ π b < π a then
    deg a (τ a) * deg b (τ b) else 0
  refine ⟨fun τ => (∏ l, ν l (τ l)) *
    Units.map (Int.castRingHom k).toMonoidHom (Q τ).negOnePow, fun τ τ' i hl hi => ?_⟩
  have hd : ∀ l, ((deg l (τ' l) : ℤ) : ZMod 2) =
      (deg l (τ l) : ZMod 2) + if l = i then 1 else 0 := fun l => by
    rcases eq_or_ne l i with rfl | h
    · simp [hi]
    · simp [hl l h, h]
  have hQ : (Q τ').negOnePow = Int.negOnePow
      ((∑ l ∈ Finset.univ.filter (fun l => π l < π i), deg l (τ l)) +
        ∑ l ∈ Finset.univ.filter (· < i), deg l (τ l)) * (Q τ).negOnePow := by
    rw [← Int.negOnePow_add]
    refine negOnePow_congr_cast ?_
    simp only [Q, Int.cast_add, Int.cast_sum, apply_ite (Int.cast : ℤ → ZMod 2), Int.cast_mul,
      Int.cast_zero, hd]
    rw [cast_inversions_update hπ, add_comm]
  have hP : ∏ l, ν l (τ' l) = u i (τ i) (τ' i) * ∏ l, ν l (τ l) := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), hν i _ _ hi, mul_assoc,
      Finset.prod_congr rfl fun l h => by rw [hl l (Finset.ne_of_mem_erase h)],
      Finset.mul_prod_erase _ (fun l => ν l (τ l)) (Finset.mem_univ i)]
  simp only [hP, hQ, map_mul]
  exact mul_mul_mul_comm _ _ _ _

/-- **Units at the steps absorbed.**  The differential of the terms of tuples of states matters
only up to units at the tuples. -/
theorem exists_splitTerms_rescale {σ : Type} {wt : σ → ℤ} {F : Fin m → Factor k σ}
    {S : Fin m → Type} [∀ l, Fintype (S l)] {P : ∀ l, StateSplit (F l) (S l)}
    (hG : ∀ l, (F l).IsDeltaGraded wt) (μ : (∀ l, S l) → kˣ)
    (c : (∀ l, S l) → (∀ l, S l) → k)
    (hc : ∀ s s' : ∀ l, S l, ∀ i, (∀ l ≠ i, s' l = s l) →
      (P i).degree (s' i) = (P i).degree (s i) + 1 → (μ s' : k) = c s s' * μ s)
    (K : CochainComplex (ModuleCat.{0} k) ℤ) (ε : ZMod 2) (j : ℤ)
    (e : ∀ i, K.X i ≃ₗ[k] ∀ s, homologyPart (splitTerms P s) wt
      (ε + ∑ l, (P l).parityShift) (i + ∑ l, -(P l).degree (s l))
      (j + ∑ l, -(P l).qShift (s l)))
    (he : ∀ i i', i + 1 = i' → ∀ (y : K.X i) (x : ∀ s, Total (splitTerms P s)),
      (∀ s, (e i y s : Total (splitTerms P s) ⧸ boundaryPart (splitTerms P s)) =
        Submodule.Quotient.mk (x s)) →
      ∀ s', (e i' (K.d i i' y) s' : Total (splitTerms P s') ⧸ boundaryPart (splitTerms P s')) =
        Submodule.Quotient.mk (∑ s, c s s' • splitStep P s s' (x s))) :
    ∃ e' : ∀ i, K.X i ≃ₗ[k] ∀ s, homologyPart (splitTerms P s) wt
        (ε + ∑ l, (P l).parityShift) (i + ∑ l, -(P l).degree (s l))
        (j + ∑ l, -(P l).qShift (s l)),
      ∀ i i', i + 1 = i' → ∀ (y : K.X i) (x : ∀ s, Total (splitTerms P s)),
        (∀ s, (e' i y s : Total (splitTerms P s) ⧸ boundaryPart (splitTerms P s)) =
          Submodule.Quotient.mk (x s)) →
        ∀ s', (e' i' (K.d i i' y) s' :
            Total (splitTerms P s') ⧸ boundaryPart (splitTerms P s')) =
          Submodule.Quotient.mk (∑ s, splitStep P s s' (x s)) := by
  classical
  refine ⟨fun i => (e i).trans (LinearEquiv.piCongrRight fun s =>
    LinearEquiv.smulOfUnit (μ s)⁻¹), fun i i' hi y x hx s' => ?_⟩
  have h := he i i' hi y (fun s => (μ s : k) • x s) (fun s => by
    rw [Submodule.Quotient.mk_smul, ← hx s]
    exact (smul_inv_smul (μ s) _).symm) s'
  show ((μ s')⁻¹ : kˣ).val • (e i' (K.d i i' y) s' :
      Total (splitTerms P s') ⧸ boundaryPart (splitTerms P s')) = _
  rw [h, ← Submodule.Quotient.mk_smul, Finset.smul_sum]
  refine congrArg _ (Finset.sum_congr rfl fun s _ => ?_)
  by_cases hs : ∃ i, (∀ l ≠ i, s' l = s l) ∧ (P i).degree (s' i) = (P i).degree (s i) + 1
  · obtain ⟨l, hl, hl'⟩ := hs
    rw [LinearMap.map_smul_of_tower, smul_smul, smul_smul, mul_assoc, ← hc s s' l hl hl',
      Units.inv_mul, one_smul]
  · simp only [splitStep_eq_zero hG hs, LinearMap.zero_apply, smul_zero]

end FoamCat.ColouredKR

end
