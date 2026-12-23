/-
The order of the Alexander module of a closed braid with loop words of all cycles killed.
-/
import Canon.Lemmas.Alexander.LinkAbelianization
import Canon.Lemmas.Alexander.McMullen.BorderedMinors
import Canon.Lemmas.Lescop.CycleRows
import Canon.Lemmas.RingTheory.FittingMultiple
import Canon.Lemmas.RingTheory.MatrixElementaryIdeal

/-!
# Killing the parallels of all components of a closed braid

Let a group be presented by the Artin relators of a braid word and the loop words of one strand in
each cycle, as the group of a surgery on the closure is, and let `pr` be a homomorphism onto a
commutative group `H`.  The rows of the relators at these strands may be replaced by those of the
loop words, which gives a square matrix with null vectors on both sides.  So, when `ℤ[H]` has two
relatively prime elements `h - 1`, the order of the Alexander module times the numbers `1 - τ` of
all cycles and `τ - 1` at the last strand is the principal cofactor of the relators.

## Main results

* `Lescop.associated_order_mul_eq_adjugate_of_closed`: for a group ring with two relatively
  prime `h - 1`; `…_of_two_le_finrank`: for `H` free of rank at least two.
* `Lescop.associated_order_mul_eq_adjugate_of_forall_eq`: for `ℤ`, all generators having one
  value `± 1`.
-/

open AddMonoidAlgebra Alexander Burau
open scoped BigOperators Matrix

noncomputable section

namespace Lescop

section Matrix

variable {R : Type*} [CommRing R] {α S : Type*} [Fintype α] [DecidableEq α] [Fintype S]
  {J : Matrix α α R} {f : S → α} {v : S → α → R} {z : S → R} {u : S → α → R}

/-- Replacing the rows keeps the span of all rows. -/
theorem span_range_replaceRows (hf : Function.Injective f)
    (hv : ∀ i, z i • v i = ∑ j, u i j • J j) (hu : ∀ i, IsUnit (u i (f i)))
    (huf : ∀ i i', i ≠ i' → u i (f i') = 0) :
    Submodule.span R (Set.range (replaceRows J f v)) =
      Submodule.span R (Set.range J ∪ Set.range v) := by
  classical
  have hQf : ∀ i, replaceRows J f v (f i) = v i := fun i => hf.extend_apply v J i
  have hQne : ∀ r, (∀ i, f i ≠ r) → replaceRows J f v r = J r := fun r h =>
    Function.extend_apply' v J r fun ⟨i, hi⟩ => h i hi
  refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)
  · rintro _ ⟨r, rfl⟩
    by_cases h : ∃ i, f i = r
    · obtain ⟨i, rfl⟩ := h
      exact Submodule.subset_span (Or.inr ⟨i, (hQf i).symm⟩)
    · exact Submodule.subset_span (Or.inl ⟨r, (hQne r fun i hi => h ⟨i, hi⟩).symm⟩)
  · have hoff : ∀ r, (∀ i, f i ≠ r) → J r ∈ Submodule.span R (Set.range (replaceRows J f v)) :=
      fun r h => Submodule.subset_span ⟨r, hQne r h⟩
    have hmem : ∀ i, v i ∈ Submodule.span R (Set.range (replaceRows J f v)) :=
      fun i => Submodule.subset_span ⟨f i, hQf i⟩
    rintro _ (⟨r, rfl⟩ | ⟨i, rfl⟩)
    · by_cases h : ∃ i, f i = r
      · obtain ⟨i, rfl⟩ := h
        obtain ⟨c, hc⟩ := hu i
        have h1 := hv i
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (f i)), ← hc, ← sub_eq_iff_eq_add] at h1
        rw [SetLike.mem_coe, show J (f i) = (↑c⁻¹ : R) • ((c : R) • J (f i)) by
          rw [smul_smul, Units.inv_mul, one_smul], ← h1]
        refine Submodule.smul_mem _ _ (Submodule.sub_mem _ (Submodule.smul_mem _ _ (hmem i))
          (Submodule.sum_mem _ fun j hj => ?_))
        by_cases h' : ∃ i', f i' = j
        · obtain ⟨i', rfl⟩ := h'
          rw [huf i i' fun e => (Finset.mem_erase.1 hj).1 (e ▸ rfl), zero_smul]
          exact Submodule.zero_mem _
        · exact Submodule.smul_mem _ _ (hoff j fun i' hi => h' ⟨i', hi⟩)
      · exact hoff r fun i hi => h ⟨i, hi⟩
    · exact hmem i

/-- A left null vector with units at the replaced rows gives one of the matrix with the rows
replaced, with the multipliers times units at these rows. -/
theorem exists_vecMul_replaceRows_eq_zero (hf : Function.Injective f)
    (hv : ∀ i, z i • v i = ∑ j, u i j • J j) (hu : ∀ i, IsUnit (u i (f i)))
    (huf : ∀ i i', i ≠ i' → u i (f i') = 0) {ν : α → R} (hν : ν ᵥ* J = 0)
    (hνf : ∀ i, IsUnit (ν (f i))) :
    ∃ y, y ᵥ* replaceRows J f v = 0 ∧ ∀ i, Associated (y (f i)) (z i) := by
  classical
  choose c hc using hu
  set a : S → R := fun i => ν (f i) * ((c i)⁻¹ : Rˣ) with ha
  set x : α → R := fun r => ν r - ∑ i, a i * u i r with hx
  refine ⟨Function.extend f (fun i => a i * z i) x, ?_, fun i => ?_⟩
  · have hxf : ∀ i, x (f i) = 0 := fun i => by
      rw [hx]
      dsimp only
      rw [Finset.sum_eq_single i (fun i' _ h => by rw [huf i' i h, mul_zero]) (by simp), ha]
      dsimp only
      rw [← hc i, mul_assoc, Units.inv_mul, mul_one, sub_self]
    have hrow : ∀ r, Function.extend f (fun i => a i * z i) x r • replaceRows J f v r =
        x r • J r + ∑ i, if f i = r then (a i * z i) • v i else 0 := fun r => by
      by_cases h : ∃ i, f i = r
      · obtain ⟨i, rfl⟩ := h
        rw [hf.extend_apply, show replaceRows J f v (f i) = v i from hf.extend_apply v J i, hxf,
          zero_smul, zero_add, Finset.sum_eq_single i
            (fun i' _ h => if_neg fun e => h (hf e)) (by simp), if_pos rfl]
      · rw [Function.extend_apply' _ _ _ h, show replaceRows J f v r = J r from
          Function.extend_apply' v J r h, Finset.sum_eq_zero fun i _ => if_neg fun e => h ⟨i, e⟩,
          add_zero]
    have hsum : ∀ (y : α → R) (M : Matrix α α R), y ᵥ* M = ∑ r, y r • M r := fun y M => by
      funext t
      simp [Matrix.vecMul, dotProduct, Finset.sum_apply]
    rw [hsum, Finset.sum_congr rfl fun r _ => hrow r, Finset.sum_add_distrib, Finset.sum_comm]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true]
    have h1 : ∀ r, x r • J r = ν r • J r - ∑ i, a i • u i r • J r := fun r => by
      rw [hx]
      simp only [sub_smul, Finset.sum_smul, smul_smul]
    have h2 : ∀ i, (a i * z i) • v i = ∑ r, a i • u i r • J r := fun i => by
      rw [← smul_smul, hv, Finset.smul_sum]
    rw [Finset.sum_congr rfl fun r _ => h1 r, Finset.sum_congr rfl fun i _ => h2 i,
      Finset.sum_sub_distrib, Finset.sum_comm (f := fun r i => a i • u i r • J r), sub_add_cancel,
      ← hsum, hν]
  · rw [hf.extend_apply, mul_comm (a i)]
    exact associated_mul_unit_left _ _ ((hνf i).mul (Units.isUnit _))

end Matrix

section Cofactors

variable {R : Type*} [CommRing R] [IsDomain R] [IsGCDMonoid R]

/-- An element that divides the multiples of another by a family, the ideal of which has two
relatively prime elements, divides the other. -/
theorem dvd_of_forall_dvd_mul {ι : Type*} {x : ι → R} {p q : R}
    (hp : p ∈ Ideal.span (Set.range x)) (hq : q ∈ Ideal.span (Set.range x))
    (hpq : IsRelPrime p q) {a c : R} (h : ∀ i, a ∣ x i * c) : a ∣ c := by
  have hI : ∀ e ∈ Ideal.span (Set.range x), a ∣ e * c := fun e he =>
    Submodule.span_induction (p := fun e _ => a ∣ e * c)
      (by rintro _ ⟨i, rfl⟩; exact h i) (by simp)
      (fun _ _ _ _ h1 h2 => by rw [add_mul]; exact dvd_add h1 h2)
      (fun d _ _ h1 => by rw [smul_eq_mul, mul_assoc]; exact h1.mul_left d) he
  exact Ideal.mem_span_singleton.1 (Ideal.le_span_singleton_of_isRelPrime
    (I := Ideal.span {c}) (I' := Ideal.span {a}) hpq
    (fun e he => by
      obtain ⟨d, rfl⟩ := Ideal.mem_span_singleton.1 he
      exact Ideal.mem_span_singleton.2 (by rw [← mul_assoc]; exact (hI _ hp).mul_right d))
    (fun e he => by
      obtain ⟨d, rfl⟩ := Ideal.mem_span_singleton.1 he
      exact Ideal.mem_span_singleton.2 (by rw [← mul_assoc]; exact (hI _ hq).mul_right d))
    le_rfl (Ideal.mem_span_singleton_self c))

/-- **The cofactors of a matrix with null vectors.**  If the null vectors agree up to units at
some places and the entries there span an ideal with two relatively prime elements, the cofactors
are the products of the entries times a greatest common divisor of the minors. -/
theorem exists_gcd_minors {k : ℕ} {ι : Type*} {Q : Matrix (Fin (k + 1)) (Fin (k + 1)) R}
    {s y : Fin (k + 1) → R} {f : ι → Fin (k + 1)} (hs : Q.mulVec s = 0) (hy : y ᵥ* Q = 0)
    (hys : ∀ i, Associated (y (f i)) (s (f i))) {p q : R}
    (hp : p ∈ Ideal.span (Set.range fun i => s (f i)))
    (hq : q ∈ Ideal.span (Set.range fun i => s (f i))) (hpq : IsRelPrime p q) :
    ∃ δ, (∀ j l, Q.adjugate j l = s j * y l * δ) ∧ Q.elementaryIdeal 1 ≤ Ideal.span {δ} ∧
      ∀ e, Q.elementaryIdeal 1 ≤ Ideal.span {e} → e ∣ δ := by
  obtain ⟨i₀, hi₀⟩ : ∃ i, s (f i) ≠ 0 := by
    by_contra! h
    have h0 : ∀ {t}, t ∈ Ideal.span (Set.range fun i => s (f i)) → t = 0 := fun {t} ht =>
      Ideal.mem_bot.1 (Ideal.span_le.2 (by rintro _ ⟨i, rfl⟩; exact h i) ht)
    rw [h0 hp, h0 hq, isRelPrime_zero_left] at hpq
    exact not_isUnit_zero hpq
  have hy₀ : y (f i₀) ≠ 0 := fun h => hi₀ (associated_zero_iff_eq_zero _ |>.1 (h ▸ hys i₀).symm)
  have hdrop : ∀ {a c : R}, (∀ i i', a ∣ s (f i) * y (f i') * c) → a ∣ c := fun {a c} h =>
    dvd_of_forall_dvd_mul hp hq hpq fun i => dvd_of_forall_dvd_mul hp hq hpq fun i' => by
      refine ((hys i').mul_right (s (f i) * c)).dvd_iff_dvd_right.1 ?_
      have e : y (f i') * (s (f i) * c) = s (f i) * y (f i') * c := by ring
      rw [e]
      exact h i i'
  obtain ⟨δ, hδ, hminor⟩ := Matrix.exists_dvd_all_minors hs hy hi₀ hy₀
    (fun x h => hdrop fun i i' => h (f i) (f i')) (fun x h => hdrop fun i i' => h (f i) (f i'))
  have hcross : ∀ j l, Q.adjugate j l = s j * y l * δ := fun j l => by
    refine mul_left_cancel₀ (mul_ne_zero hi₀ hy₀) ?_
    rw [Matrix.mul_adjugate_eq_mul_adjugate_diag hs hy hi₀ hy₀, hδ]
    ring
  refine ⟨δ, hcross, Matrix.elementaryIdeal_le_of_forall _ _ _ fun t ht a b => ?_,
    fun e he => hdrop fun i i' => ?_⟩
  · refine Ideal.mem_span_singleton.2 (hminor t ?_ a b)
    rw [Fintype.card_fin] at ht ⊢
    omega
  · rw [← hcross]
    refine Ideal.mem_span_singleton.1 (he ?_)
    rw [Matrix.adjugate_fin_succ_eq_det_submatrix]
    exact Ideal.mul_mem_left _ _ (Matrix.det_submatrix_mem_elementaryIdeal_of_eq (by simp) Q _ _)

end Cofactors

variable {H : Type*} [AddCommGroup H]

/-- A monomial of the group generated by some exponents, less one, lies in the ideal of theirs. -/
theorem single_sub_one_mem_span {ι : Type*} (b : ι → H) {h : H}
    (hh : h ∈ AddSubgroup.closure (Set.range b)) :
    (single h 1 - 1 : AddMonoidAlgebra ℤ H) ∈
      Ideal.span (Set.range fun i => (single (b i) 1 - 1 : AddMonoidAlgebra ℤ H)) := by
  induction hh using AddSubgroup.closure_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    exact Ideal.subset_span ⟨i, rfl⟩
  | zero => simp [← one_def]
  | add x y _ _ hx hy =>
    rw [show (single (x + y) 1 - 1 : AddMonoidAlgebra ℤ H) =
      single x 1 * (single y 1 - 1) + (single x 1 - 1) by
      rw [mul_sub, mul_one, single_mul_single, one_mul]; abel]
    exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ hy) hx
  | neg x _ hx =>
    rw [show (single (-x) 1 - 1 : AddMonoidAlgebra ℤ H) = -single (-x) 1 * (single x 1 - 1) by
      rw [neg_mul, mul_sub, mul_one, single_mul_single, one_mul, neg_add_cancel, ← one_def]
      abel]
    exact Ideal.mul_mem_left _ _ hx

variable {N m : ℕ} {w : List (Fin (N + 1 - 1) × Bool)} {f : Fin m → Fin (N + 1)}
  {G : Type*} [Group G] {π : FreeGroup (Fin (N + 1)) →* G} {pr : G →* Multiplicative H}

/-- The values at one strand in each cycle generate the values of a homomorphism that is trivial
on the relators. -/
theorem apply_mem_closure {χ : FreeGroup (Fin (N + 1)) →* Multiplicative H}
    (hχ : ∀ k, χ (Braid.artinRelator w k) = 1)
    (hall : ∀ p, ∃ i, (Braid.strandPerm w).SameCycle (f i) p) (x : FreeGroup (Fin (N + 1))) :
    (χ x).toAdd ∈ AddSubgroup.closure (Set.range fun i => (χ (FreeGroup.of (f i))).toAdd) := by
  induction x using FreeGroup.induction_on with
  | C1 => simp
  | of p =>
    obtain ⟨i, hi⟩ := hall p
    obtain ⟨j, hj⟩ := hi.exists_nat_pow_eq
    rw [← hj, Equiv.Perm.coe_pow, apply_iterate_strandPerm hχ]
    exact AddSubgroup.subset_closure ⟨i, rfl⟩
  | inv_of p hp => simpa using hp
  | mul p q hp hq => simpa using add_mem hp hq

/-- **The order of the Alexander module with all parallels killed.**  The group is presented by
the Artin relators and the loop words at one strand in each cycle.  Then the order times the
numbers `1 - τᵢ` and `τ - 1` at the last strand is the principal cofactor of the relators, up to
a unit. -/
theorem associated_order_mul_eq_adjugate_of_closed [IsDomain (AddMonoidAlgebra ℤ H)]
    [IsGCDMonoid (AddMonoidAlgebra ℤ H)] [IsNoetherianRing (AddMonoidAlgebra ℤ H)]
    (hf : ∀ i i', (Braid.strandPerm w).SameCycle (f i) (f i') → i = i')
    (hall : ∀ p, ∃ i, (Braid.strandPerm w).SameCycle (f i) p) (hπ : Function.Surjective π)
    (hker : π.ker = Subgroup.normalClosure
      (Set.range (Sum.elim (Braid.artinRelator w) fun i => Dichromatic.loopWord w (f i))))
    (hpr : Function.Surjective pr) {h₁ h₂ : H}
    (hrel : IsRelPrime (single h₁ 1 - 1 : AddMonoidAlgebra ℤ H) (single h₂ 1 - 1))
    {Δ : AddMonoidAlgebra ℤ H}
    (hΔ : Module.IsOrderB (AddMonoidAlgebra ℤ H) (MultiModule pr hpr) Δ) :
    Associated
      ((∏ i, (1 - single (pr (π (FreeGroup.of (f i)))).toAdd (1 : ℤ))) * Δ *
        (single (pr (π (FreeGroup.of (Fin.last N)))).toAdd 1 - 1))
      ((multiMatrix (Braid.artinRelator w) (pr.comp π)).adjugate (Fin.last N) (Fin.last N)) := by
  classical
  set χ : FreeGroup (Fin (N + 1)) →* Multiplicative H := pr.comp π with hχdef
  set J := multiMatrix (Braid.artinRelator w) χ with hJ
  set r := Sum.elim (Braid.artinRelator w) fun i => Dichromatic.loopWord w (f i)
  have hr := comp_relator_eq_one r π pr hker
  have hχ : ∀ k, χ (Braid.artinRelator w k) = 1 := fun k => hr (Sum.inl k)
  have hB : ∀ i, χ (Dichromatic.loopWord w (f i)) = 1 := fun i => hr (Sum.inr i)
  have hinj : Function.Injective f := fun i i' h => hf i i' (h ▸ Equiv.Perm.SameCycle.refl _ _)
  let v := fun i => multiRow χ (Dichromatic.loopWord w (f i))
  let z : Fin m → AddMonoidAlgebra ℤ H := fun i =>
    1 - single (χ (FreeGroup.of (f i))).toAdd (1 : ℤ)
  have hv : ∀ i, z i • v i = ∑ j, loopCoeff w χ (f i) j • J j := fun i =>
    smul_multiRow_loopWord hχ (f i) (hB i)
  have hu : ∀ i, IsUnit (loopCoeff w χ (f i) (f i)) := fun i => by
    rw [loopCoeff_self]
    exact (Burau.monomialUnit _).isUnit
  have huf : ∀ i i', i ≠ i' → loopCoeff w χ (f i) (f i') = 0 := fun i i' h =>
    loopCoeff_eq_zero fun h' => h (hf i i' h')
  -- a left null vector of the relators with units as entries
  let ν : Fin (N + 1) → AddMonoidAlgebra ℤ H := fun k =>
    multiRow χ (Braid.initialProd (N + 1) (N + 1)) k *
      -single (χ (FreeGroup.of k)).toAdd (1 : ℤ)
  have hν : Matrix.vecMul ν J = 0 := by
    rw [hJ, multiMatrix_artinRelator, ← Matrix.vecMul_vecMul,
      show Matrix.vecMul ν (Matrix.diagonal fun k => -single (-(χ (FreeGroup.of k)).toAdd) (1 : ℤ))
        = multiRow χ (Braid.initialProd (N + 1) (N + 1)) from funext fun k => by
          rw [Matrix.vecMul_diagonal, mul_assoc, neg_mul_neg, single_mul_single, add_neg_cancel,
            mul_one, ← one_def, mul_one]]
    exact multiRow_initialProd_vecMul_one_sub_foxMatrix w χ hχ
  have hνu : ∀ k, IsUnit (ν k) := fun k => by
    show IsUnit (multiRow χ (Braid.initialProd (N + 1) (N + 1)) k * _)
    rw [multiRow_initialProd _ k k.isLt]
    exact (Burau.monomialUnit _).isUnit.mul (Burau.monomialUnit _).isUnit.neg
  -- the square matrix, with its two null vectors
  set Q := replaceRows J f v with hQ
  obtain ⟨y, hy, hyf⟩ :=
    exists_vecMul_replaceRows_eq_zero hinj hv hu huf hν fun i => hνu (f i)
  set s := augVec χ with hs
  have hJs : J.mulVec s = 0 := multiMatrix_mulVec_augVec χ _ hχ
  have hQs : Q.mulVec s = 0 := by
    funext p
    show Q p ⬝ᵥ s = 0
    by_cases h : ∃ i, f i = p
    · obtain ⟨i, rfl⟩ := h
      rw [hQ, show replaceRows J f v (f i) = v i from hinj.extend_apply v J i,
        multiRow_dotProduct_augVec, hB i, toAdd_one, ← one_def, sub_self]
    · rw [hQ, show replaceRows J f v p = J p from Function.extend_apply' v J p h]
      exact congrFun hJs p
  have hQspan : Submodule.span (AddMonoidAlgebra ℤ H) (Set.range Q) =
      Submodule.span (AddMonoidAlgebra ℤ H) (Set.range (multiMatrix r χ)) := by
    rw [hQ, span_range_replaceRows hinj hv hu huf]
    congr 1
    ext x
    constructor
    · rintro (⟨k, rfl⟩ | ⟨i, rfl⟩)
      · exact ⟨Sum.inl k, rfl⟩
      · exact ⟨Sum.inr i, rfl⟩
    · rintro ⟨(k | i), rfl⟩
      · exact Or.inl ⟨k, rfl⟩
      · exact Or.inr ⟨i, rfl⟩
  have hE : Q.elementaryIdeal 1 = (multiMatrix r χ).elementaryIdeal 1 :=
    Matrix.elementaryIdeal_eq_of_linearEquiv _ _ (Submodule.quotEquivOfEq _ _ hQspan) 1
  -- the classes of the cycles generate, so their `τ - 1` have no common divisor but units
  have hmem : ∀ h, (single h 1 - 1 : AddMonoidAlgebra ℤ H) ∈
      Ideal.span (Set.range fun i => s (f i)) := fun h => by
    obtain ⟨x, hx⟩ := (hpr.comp hπ) (Multiplicative.ofAdd h)
    have h' : (χ x).toAdd = h := congrArg Multiplicative.toAdd hx
    exact h' ▸ single_sub_one_mem_span _ (apply_mem_closure hχ hall x)
  have hys : ∀ i, Associated (y (f i)) (s (f i)) := fun i => (hyf i).trans <| by
    show Associated (1 - _) (single _ 1 - 1)
    rw [← neg_sub]
    exact (Associated.refl _).neg_left
  obtain ⟨δ, hcross, hδle, hdvd⟩ :=
    exists_gcd_minors hQs hy hys (hmem h₁) (hmem h₂) hrel
  have hord : Module.IsOrderB (AddMonoidAlgebra ℤ H) (MultiModule pr hpr) δ := by
    obtain ⟨g₁, hg₁⟩ := (hpr.comp hπ) (Multiplicative.ofAdd h₁)
    obtain ⟨g₂, hg₂⟩ := (hpr.comp hπ) (Multiplicative.ofAdd h₂)
    refine (isOrder_multiModule_iff_of_isRelPrime r π pr hπ hker hpr g₁ g₂ ?_ δ).2 ?_
    · rw [Function.comp_apply] at hg₁ hg₂
      rwa [hg₁, hg₂]
    · rw [← hχdef, ← hE]
      exact ⟨hδle, hdvd⟩
  obtain ⟨i₀, -⟩ := hall 0
  -- back to the cofactor of the relators
  set K := f i₀
  let f' : {i // i ≠ i₀} → Fin (N + 1) := fun i => f i
  have hdet := associated_det_replaceRows (J := J) (f := f') (v := fun i => v i)
    (z := fun i => z i) (u := fun i => loopCoeff w χ (f i)) (K := K)
    (fun a b h => Subtype.ext (hinj h)) (fun i => fun e => i.2 (hinj e)) (fun i => hv i)
    (fun i => hu i) (fun i i' h => huf i i' fun e => h (Subtype.ext e))
    (fun i => huf i i₀ i.2) (Pi.single (Fin.last N) 1)
  have hrows : (replaceRows J f' fun i => v i).updateRow K (Pi.single (Fin.last N) 1) =
      Q.updateRow K (Pi.single (Fin.last N) 1) := by
    refine Matrix.ext fun p q => ?_
    rcases eq_or_ne p K with rfl | hp
    · simp
    rw [Matrix.updateRow_ne hp, Matrix.updateRow_ne hp]
    by_cases h : ∃ i, f i = p
    · obtain ⟨i, rfl⟩ := h
      have hi : i ≠ i₀ := fun e => hp (congrArg f e)
      exact congrFun (((show Function.Injective f' from fun a b h => Subtype.ext (hinj h))
        |>.extend_apply (fun i => v i) J ⟨i, hi⟩).trans (hinj.extend_apply v J i).symm) q
    · exact congrFun ((Function.extend_apply' (fun i : {i // i ≠ i₀} => v i) J p
        fun ⟨i, hi⟩ => h ⟨i, hi⟩).trans (Function.extend_apply' v J p h).symm) q
  rw [hrows, ← Matrix.adjugate_apply, ← Matrix.adjugate_apply, hcross] at hdet
  have hJK : Associated (J.adjugate (Fin.last N) K) (J.adjugate (Fin.last N) (Fin.last N)) := by
    have h := det_updateRow_mul J.transpose (s := ν)
      (by rw [Matrix.mulVec_transpose]; exact hν) (Pi.single K 1) (Fin.last N) (Fin.last N)
    rw [← Matrix.adjugate_apply, single_dotProduct, one_mul, ← Matrix.adjugate_transpose,
      Matrix.transpose_apply, Matrix.transpose_apply] at h
    exact (associated_mul_unit_right _ _ (hνu _)).trans
      (h ▸ associated_unit_mul_left _ _ (hνu K))
  refine Associated.trans ?_ (hdet.trans hJK)
  have hprod : (∏ i, z i) = (∏ i : {i // i ≠ i₀}, z i) * z i₀ := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i₀), mul_comm]
    congr 1
    exact Finset.prod_subtype _ (by simp) _
  change Associated ((∏ i, z i) * Δ * s (Fin.last N)) _
  rw [hprod]
  have h1 : Associated (z i₀ * Δ) (y K * δ) := (hyf i₀).symm.mul_mul (hΔ.associated hord)
  have h2 := (h1.mul_left (∏ i : {i // i ≠ i₀}, z i)).mul_right (s (Fin.last N))
  have e₁ : ∀ a b c d : AddMonoidAlgebra ℤ H, a * b * c * d = a * (b * c) * d :=
    fun _ _ _ _ => by ring
  have e₂ : ∀ a b c d : AddMonoidAlgebra ℤ H, a * (d * b * c) = a * (b * c) * d :=
    fun _ _ _ _ => by ring
  rw [e₁, e₂]
  exact h2

/-- **The order with all parallels killed, over a free group of rank at least two.** -/
theorem associated_order_mul_eq_adjugate_of_two_le_finrank [Module.Free ℤ H] [Module.Finite ℤ H]
    (hH : 2 ≤ Module.finrank ℤ H)
    (hf : ∀ i i', (Braid.strandPerm w).SameCycle (f i) (f i') → i = i')
    (hall : ∀ p, ∃ i, (Braid.strandPerm w).SameCycle (f i) p) (hπ : Function.Surjective π)
    (hker : π.ker = Subgroup.normalClosure
      (Set.range (Sum.elim (Braid.artinRelator w) fun i => Dichromatic.loopWord w (f i))))
    (hpr : Function.Surjective pr) {Δ : AddMonoidAlgebra ℤ H}
    (hΔ : Module.IsOrderB (AddMonoidAlgebra ℤ H) (MultiModule pr hpr) Δ) :
    Associated
      ((∏ i, (1 - single (pr (π (FreeGroup.of (f i)))).toAdd (1 : ℤ))) * Δ *
        (single (pr (π (FreeGroup.of (Fin.last N)))).toAdd 1 - 1))
      ((multiMatrix (Braid.artinRelator w) (pr.comp π)).adjugate (Fin.last N) (Fin.last N)) := by
  let n := Module.finrank ℤ H
  let e : (Fin n → ℤ) ≃+ H := (Module.finBasis ℤ H).equivFun.symm.toAddEquiv
  let E : AddMonoidAlgebra ℤ (Fin n → ℤ) ≃+* AddMonoidAlgebra ℤ H :=
    AddMonoidAlgebra.mapDomainRingEquiv ℤ e
  have : IsDomain (AddMonoidAlgebra ℤ H) :=
    E.symm.toMulEquiv.isDomain (AddMonoidAlgebra ℤ (Fin n → ℤ))
  have : UniqueFactorizationMonoid (AddMonoidAlgebra ℤ H) :=
    E.toMulEquiv.uniqueFactorizationMonoid (uniqueFactorizationMonoid_int_pi n)
  have : IsGCDMonoid (AddMonoidAlgebra ℤ H) :=
    nonempty_normalizedGCDMonoid_iff_isGCDMonoid.1 inferInstance
  have := isNoetherianRing_int_pi n
  have : IsNoetherianRing (AddMonoidAlgebra ℤ H) := isNoetherianRing_of_ringEquiv _ E
  refine associated_order_mul_eq_adjugate_of_closed hf hall hπ hker hpr
    (h₁ := e (Pi.single ⟨0, by omega⟩ 1)) (h₂ := e (Pi.single ⟨1, by omega⟩ 1)) ?_ hΔ
  have key := isRelPrime_single_sub_one (i := (⟨0, by omega⟩ : Fin n)) (j := ⟨1, by omega⟩)
    (by simp [Fin.ext_iff])
  have hE : ∀ a : Fin n → ℤ, E (single a (1 : ℤ) - 1) = single (e a) (1 : ℤ) - 1 := fun a => by
    rw [map_sub, map_one]
    simp [E]
  rw [← hE, ← hE]
  intro x hx₁ hx₂
  exact (isUnit_map_iff E.symm x).1
    (key (by simpa using map_dvd E.symm hx₁) (by simpa using map_dvd E.symm hx₂))

/-- The number of a loop coefficient is one on the cycle. -/
theorem lift_one_loopCoeff {A : Type*} [AddCommGroup A] {n : ℕ}
    {w : List (Fin (n - 1) × Bool)} (χ : FreeGroup (Fin n) →* Multiplicative A) (k j : Fin n) :
    AddMonoidAlgebra.lift ℤ ℤ A 1 (loopCoeff w χ k j) =
      if (Braid.strandPerm w).SameCycle k j then 1 else 0 := by
  classical
  split_ifs with h
  · obtain ⟨i, hi⟩ := h.exists_nat_pow_eq
    rw [Equiv.Perm.coe_pow] at hi
    have hpos : 0 < Function.minimalPeriod (Braid.strandPerm w) k :=
      Function.minimalPeriod_pos_of_mem_periodicPts ((Equiv.injective _).mem_periodicPts k)
    rw [loopCoeff, map_sum,
      Finset.sum_eq_single (i % Function.minimalPeriod (Braid.strandPerm w) k)]
    · simp [Function.iterate_mod_minimalPeriod_eq, hi]
    · intro i' hi' hne
      rw [if_neg, map_zero]
      exact fun e => hne (Function.iterate_injOn_Iio_minimalPeriod (Finset.mem_range.1 hi')
        (Nat.mod_lt i hpos)
        (show (Braid.strandPerm w)^[i'] k = (Braid.strandPerm w)^[i % _] k by
          rw [Function.iterate_mod_minimalPeriod_eq, hi, e]))
    · exact fun h => absurd (Finset.mem_range.2 (Nat.mod_lt i hpos)) h
  · rw [loopCoeff_eq_zero h, map_zero]

/-- **The order with all parallels killed along a line.**  When all generators have one value
`± 1` in `ℤ`, killing the last loop word does not change the Alexander module, so the order times
`(t - 1) ^ (k + 1)`, for `k + 1` cycles, is `t - 1` times the principal cofactor. -/
theorem associated_order_mul_eq_adjugate_of_forall_eq {k : ℕ} {f : Fin (k + 1) → Fin (N + 1)}
    {φ : G →* Multiplicative ℤ}
    (hf : ∀ i i', (Braid.strandPerm w).SameCycle (f i) (f i') → i = i')
    (hall : ∀ p, ∃ i, (Braid.strandPerm w).SameCycle (f i) p) (hπ : Function.Surjective π)
    (hker : π.ker = Subgroup.normalClosure
      (Set.range (Sum.elim (Braid.artinRelator w) fun i => Dichromatic.loopWord w (f i))))
    (hφ : Function.Surjective φ) {e : ℤ} (he : IsUnit e)
    (hcol : ∀ i, φ (π (FreeGroup.of (f i))) = Multiplicative.ofAdd e)
    {Δ : AddMonoidAlgebra ℤ ℤ}
    (hΔ : Module.IsOrderB (AddMonoidAlgebra ℤ ℤ) (MultiModule φ hφ) Δ) :
    Associated ((single 1 1 - 1) ^ (k + 1) * Δ)
      ((single 1 1 - 1) *
        (multiMatrix (Braid.artinRelator w) (φ.comp π)).adjugate (Fin.last N) (Fin.last N)) := by
  classical
  set χ : FreeGroup (Fin (N + 1)) →* Multiplicative ℤ := φ.comp π
  set J := multiMatrix (Braid.artinRelator w) χ with hJ
  set r := Sum.elim (Braid.artinRelator w) fun i => Dichromatic.loopWord w (f i)
  set r' := Sum.elim (Braid.artinRelator w) fun i : Fin k => Dichromatic.loopWord w (f i.castSucc)
  have hr := comp_relator_eq_one r π φ hker
  have hχ : ∀ q, χ (Braid.artinRelator w q) = 1 := fun q => hr (Sum.inl q)
  have hval : ∀ p, χ (FreeGroup.of p) = Multiplicative.ofAdd e := fun p => by
    obtain ⟨i, hi⟩ := hall p
    obtain ⟨j, hj⟩ := hi.exists_nat_pow_eq
    rw [← hj, Equiv.Perm.coe_pow, apply_iterate_strandPerm hχ]
    exact hcol i
  set v := fun i => multiRow χ (Dichromatic.loopWord w (f i))
  set d : AddMonoidAlgebra ℤ ℤ := single e 1 - 1 with hd
  have hd0 : d ≠ 0 := by
    rw [hd, sub_ne_zero, one_def]
    exact fun h => he.ne_zero (AddMonoidAlgebra.single_left_inj one_ne_zero |>.1 h)
  have hv : ∀ i, (-d) • v i = ∑ j, loopCoeff w χ (f i) j • J j := fun i => by
    have h := smul_multiRow_loopWord hχ (f i) (hr (Sum.inr i))
    rwa [hval, toAdd_ofAdd, ← neg_sub] at h
  let ν : Fin (N + 1) → AddMonoidAlgebra ℤ ℤ := fun q =>
    multiRow χ (Braid.initialProd (N + 1) (N + 1)) q *
      -single (χ (FreeGroup.of q)).toAdd (1 : ℤ)
  have hν : ∑ q, ν q • J q = 0 := by
    have h : Matrix.vecMul ν J = 0 := by
      rw [hJ, multiMatrix_artinRelator, ← Matrix.vecMul_vecMul,
        show Matrix.vecMul ν
            (Matrix.diagonal fun q => -single (-(χ (FreeGroup.of q)).toAdd) (1 : ℤ))
          = multiRow χ (Braid.initialProd (N + 1) (N + 1)) from funext fun q => by
            rw [Matrix.vecMul_diagonal, mul_assoc, neg_mul_neg, single_mul_single, add_neg_cancel,
              mul_one, ← one_def, mul_one]]
      exact multiRow_initialProd_vecMul_one_sub_foxMatrix w χ hχ
    rw [← h]
    exact funext fun t => by simp [Matrix.vecMul, dotProduct, Finset.sum_apply]
  -- the coefficients, which vanish at `t = 1`
  set a : Fin (k + 1) → AddMonoidAlgebra ℤ ℤ := fun i => ν (f i) * single (-e) 1
  set ε := AddMonoidAlgebra.lift ℤ ℤ ℤ (1 : Multiplicative ℤ →* ℤ)
  have hεs : ∀ b : ℤ, ε (single b 1) = 1 := fun b => by
    simp only [ε, AddMonoidAlgebra.lift_single]
    simp
  have hεν : ∀ q, ε (ν q) = -1 := fun q => by
    show ε (multiRow χ (Braid.initialProd (N + 1) (N + 1)) q * _) = _
    rw [multiRow_initialProd _ q q.isLt, map_mul, map_neg, hεs, hεs, one_mul]
  have hgen : ∀ b : ℤ, b ∈ AddSubgroup.closure (Set.range fun _ : Unit => e) := fun b => by
    rw [Set.range_const, AddSubgroup.mem_closure_singleton]
    exact ⟨b * e, by rw [smul_eq_mul, mul_assoc, Int.isUnit_mul_self he, mul_one]⟩
  have hdvd : ∀ x, d ∣ x - algebraMap ℤ (AddMonoidAlgebra ℤ ℤ) (ε x) := fun x => by
    induction x using AddMonoidAlgebra.induction_on with
    | of b =>
      have h := single_sub_one_mem_span (fun _ : Unit => e) (hgen b)
      rw [Set.range_const, Ideal.mem_span_singleton] at h
      rw [AddMonoidAlgebra.of_apply, toAdd_ofAdd, hεs, map_one]
      exact h
    | add x y hx hy =>
      rw [map_add, map_add, add_sub_add_comm]
      exact dvd_add hx hy
    | smul c x hx =>
      rw [map_zsmul, map_zsmul, ← smul_sub, zsmul_eq_mul]
      exact hx.mul_left _
  have hdx : ∀ q, d ∣ ν q - ∑ i, a i * loopCoeff w χ (f i) q := fun q => by
    obtain ⟨i₁, hi₁⟩ := hall q
    have h0 : ε (ν q - ∑ i, a i * loopCoeff w χ (f i) q) = 0 := by
      rw [map_sub, map_sum, Finset.sum_eq_single i₁ (fun i _ hne => by
          rw [map_mul, lift_one_loopCoeff, if_neg fun h => hne (hf i i₁ (h.trans hi₁.symm)),
            mul_zero]) (by simp),
        map_mul ε (a i₁), lift_one_loopCoeff, if_pos hi₁, map_mul ε (ν (f i₁)), hεν, hεν, hεs]
      ring
    simpa [h0] using hdvd (ν q - ∑ i, a i * loopCoeff w χ (f i) q)
  choose c hc using hdx
  -- the last loop row depends on the others
  have hzero : ∑ q, c q • J q - ∑ i, a i • v i = 0 := by
    have h : d • (∑ q, c q • J q - ∑ i, a i • v i) = 0 := by
      have h1 : ∀ i, d • a i • v i = -(∑ q, (a i * loopCoeff w χ (f i) q) • J q) := fun i => by
        simp only [← smul_smul]
        rw [smul_comm d, ← Finset.smul_sum, ← hv, neg_smul, smul_neg, neg_neg]
      rw [smul_sub, Finset.smul_sum, Finset.smul_sum, Finset.sum_congr rfl fun i _ => h1 i,
        Finset.sum_neg_distrib, sub_neg_eq_add, Finset.sum_comm, ← Finset.sum_add_distrib, ← hν]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [smul_smul, ← hc, ← Finset.sum_smul, ← add_smul, sub_add_cancel]
    exact (smul_eq_zero.1 h).resolve_left hd0
  have hK : v (Fin.last k) ∈ multiRel r' χ := by
    have hJm : ∀ q, J q ∈ multiRel r' χ := fun q => Submodule.subset_span ⟨Sum.inl q, rfl⟩
    have hvm : ∀ i : Fin k, v i.castSucc ∈ multiRel r' χ := fun i =>
      Submodule.subset_span ⟨Sum.inr i, rfl⟩
    rw [Fin.sum_univ_castSucc (f := fun i => a i • v i), ← sub_sub, sub_eq_zero] at hzero
    have hm : a (Fin.last k) • v (Fin.last k) ∈ multiRel r' χ :=
      hzero ▸ Submodule.sub_mem _ (Submodule.sum_mem _ fun q _ => Submodule.smul_mem _ _ (hJm q))
        (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hvm i))
    have hu : IsUnit (a (Fin.last k)) := by
      show IsUnit (multiRow χ (Braid.initialProd (N + 1) (N + 1)) _ * _ * _)
      rw [multiRow_initialProd _ _ (Fin.isLt _)]
      exact ((isUnit_single_one (A := ℤ) _).mul (isUnit_single_one (A := ℤ) _).neg).mul
        (isUnit_single_one (A := ℤ) _)
    obtain ⟨u, hu⟩ := hu
    have h2 := Submodule.smul_mem (multiRel r' χ) (↑u⁻¹ : AddMonoidAlgebra ℤ ℤ) hm
    rwa [← hu, smul_smul, Units.inv_mul, one_smul] at h2
  have hrel : multiRel r χ = multiRel r' χ := by
    refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)
    · rintro _ ⟨(q | i), rfl⟩
      · exact Submodule.subset_span ⟨Sum.inl q, rfl⟩
      · induction i using Fin.lastCases with
        | last => exact hK
        | cast i => exact Submodule.subset_span ⟨Sum.inr i, rfl⟩
    · rintro _ ⟨(q | i), rfl⟩
      · exact Submodule.subset_span ⟨Sum.inl q, rfl⟩
      · exact Submodule.subset_span ⟨Sum.inr i.castSucc, rfl⟩
  -- the group with the last parallel left
  let π' := QuotientGroup.mk' (Subgroup.normalClosure (Set.range r'))
  have hle : Subgroup.normalClosure (Set.range r') ≤ χ.ker := Subgroup.normalClosure_le_normal <| by
    rintro _ ⟨(q | i), rfl⟩
    · exact hr (Sum.inl q)
    · exact hr (Sum.inr i.castSucc)
  let φ' := QuotientGroup.lift _ χ hle
  have hcomp : φ'.comp π' = χ := MonoidHom.ext fun x => rfl
  have hφ' : Function.Surjective φ' := fun y => by
    obtain ⟨x, hx⟩ := (hφ.comp hπ) y
    exact ⟨π' x, hx⟩
  have hπ' : Function.Surjective π' := QuotientGroup.mk'_surjective _
  have hker' : π'.ker = Subgroup.normalClosure (Set.range r') := QuotientGroup.ker_mk' _
  -- the two Alexander modules have one relation matrix
  set g : FreeGroup (Fin (N + 1)) := FreeGroup.of (Fin.last N)
  have hgen' : ∀ b : ℤ, ∃ j : ℤ, b = j • (χ g).toAdd := fun b =>
    ⟨b * e, by rw [hval, toAdd_ofAdd, smul_eq_mul, mul_assoc, Int.isUnit_mul_self he, mul_one]⟩
  have hne : (single (χ g).toAdd (1 : ℤ) - 1 : AddMonoidAlgebra ℤ ℤ) ≠ 0 := by
    rwa [hval, toAdd_ofAdd, ← hd]
  obtain ⟨p, hp, hpker⟩ := exists_presentation_of_generator r π φ hπ hker hφ g hgen' hne
  obtain ⟨p', hp', hpker'⟩ := exists_presentation_of_generator r' π' φ' hπ' hker' hφ' g hgen' hne
  let B : Matrix (Option (Fin (N + 1) ⊕ Fin k)) (Fin (N + 1)) (AddMonoidAlgebra ℤ ℤ) :=
    fun o => o.elim (multiRow χ g) fun j => multiRow χ (r' j)
  have hB : Submodule.span (AddMonoidAlgebra ℤ ℤ) (Set.range B) =
      Submodule.span (AddMonoidAlgebra ℤ ℤ) {multiRow χ g} ⊔ multiRel r' χ := by
    rw [multiRel, ← Submodule.span_union]
    congr 1
    ext x
    constructor
    · rintro ⟨(_ | j), rfl⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨j, rfl⟩
    · rintro (rfl | ⟨j, rfl⟩)
      · exact ⟨none, rfl⟩
      · exact ⟨some j, rfl⟩
  have hBp : LinearMap.ker p = Submodule.span (AddMonoidAlgebra ℤ ℤ) (Set.range B) := by
    rw [hpker, hB, ← hrel]
    refine le_antisymm (Submodule.span_le.2 ?_) (sup_le ?_ (multiRel_le_multiRelWith r π φ g))
    · rintro _ ⟨(_ | j), rfl⟩
      · exact Submodule.mem_sup_left (Submodule.mem_span_singleton_self _)
      · exact Submodule.mem_sup_right (Submodule.subset_span ⟨j, rfl⟩)
    · exact (Submodule.span_singleton_le_iff_mem _ _).2 (multiRow_mem_multiRelWith r π φ g)
  have hBp' : LinearMap.ker p' = Submodule.span (AddMonoidAlgebra ℤ ℤ) (Set.range B) := by
    rw [hpker', hB]
    refine le_antisymm (Submodule.span_le.2 ?_) (sup_le ?_ (multiRel_le_multiRelWith r' π' φ' g))
    · rintro _ ⟨(_ | j), rfl⟩
      · exact Submodule.mem_sup_left (Submodule.mem_span_singleton_self _)
      · exact Submodule.mem_sup_right (Submodule.subset_span ⟨j, rfl⟩)
    · exact (Submodule.span_singleton_le_iff_mem _ _).2 (multiRow_mem_multiRelWith r' π' φ' g)
  have hΔ' : Module.IsOrderB (AddMonoidAlgebra ℤ ℤ) (MultiModule φ' hφ') Δ :=
    (Module.isOrder_iff_elementaryIdeal_zero_of_surjective B p' hp' hBp' Δ).2
      ((Module.isOrder_iff_elementaryIdeal_zero_of_surjective B p hp hBp Δ).1 hΔ)
  have h := associated_order_mul_eq_adjugate (w := w) (f := fun i : Fin k => f i.castSucc)
    (K := f (Fin.last k)) (π := π') (φ := φ')
    (fun i i' h => Fin.castSucc_injective _ (hf _ _ h))
    (fun i h => (Fin.castSucc_lt_last i).ne (hf _ _ h)) hπ' hker' hφ' hΔ'
  rw [hcomp] at h
  refine Associated.trans ?_ h
  have hone : ∀ q, φ' (π' (FreeGroup.of q)) = Multiplicative.ofAdd e := hval
  simp only [hone, toAdd_ofAdd, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have ht : Associated (single 1 1 - 1 : AddMonoidAlgebra ℤ ℤ) d := by
    rcases Int.isUnit_iff.1 he with rfl | rfl
    · exact Associated.refl _
    · refine ⟨-(Burau.monomialUnit (Multiplicative.ofAdd (-1 : ℤ))), ?_⟩
      rw [Units.val_neg, Burau.monomialUnit_val, hd, toAdd_ofAdd, sub_mul, one_mul, mul_neg,
        single_mul_single, mul_one, add_neg_cancel, ← one_def]
      abel
  have ht' : Associated (single 1 1 - 1 : AddMonoidAlgebra ℤ ℤ) (1 - single e 1) := by
    rw [← neg_sub (single e 1)]
    exact ht.neg_right
  have hexp : ((single 1 1 - 1 : AddMonoidAlgebra ℤ ℤ)) ^ (k + 1) * Δ =
      (single 1 1 - 1) ^ k * Δ * (single 1 1 - 1) := by ring
  rw [hexp]
  exact ((ht'.pow_pow).mul_right Δ).mul_mul ht

end Lescop

end
