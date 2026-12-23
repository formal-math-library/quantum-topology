/-
Cochains of a Koszul factorization as elements of the factorization of a quotient ring.
-/
import Canon.Lemmas.FoamCategories.CrossingLine.Cochains
import Canon.Lemmas.FoamCategories.CrossingLine.QuotientCycles

/-!
# Cochains of a Koszul factorization as elements

A cochain of the factorization of `(u, v)` with values in a module `M` gives, at the complements of
the sets of rows and with the signs of their sums, an element of the factorization of the same
rows with coefficients in the maps `Q → M`.  When these maps are copies of a quotient ring on which
the cycles are concentrated at the largest set, cochains are concentrated at the empty set.

## Main results

* `FoamCat.Koszul.hasConcentratedCochains_of_regular`: **the concentration of cochains**.
-/

noncomputable section

namespace FoamCat.Koszul

variable {R Q M P κ : Type*} [CommRing R] [CommRing Q] [Algebra R Q] [AddCommGroup M] [Module R M]
  [CommRing P] {m : ℕ} (e : (Q →ₗ[R] M) ≃+ (κ → P))

/-- The sign of a set of rows: the parity of the sum of its members. -/
def sumSign (T : Finset (Fin m)) : P :=
  (-1) ^ (∑ r ∈ T, (r : ℕ))

/-- The element of a cochain at one copy: its values at the complements, with signs. -/
def cochainElement (ψ : (Finset (Fin m) →₀ Q) →ₗ[R] M) (i : κ) : Finset (Fin m) →₀ P :=
  Finsupp.equivFunOnFinite.symm fun T => sumSign T * e (ψ ∘ₗ Finsupp.lsingle Tᶜ) i

/-- The values of the element of a cochain. -/
theorem cochainElement_apply (ψ : (Finset (Fin m) →₀ Q) →ₗ[R] M) (i : κ) (T : Finset (Fin m)) :
    cochainElement e ψ i T = sumSign T * e (ψ ∘ₗ Finsupp.lsingle Tᶜ) i :=
  rfl

/-- The numbers of members below a row in a set and in its complement add up to the row. -/
theorem card_filter_lt_add_compl (S : Finset (Fin m)) (r : Fin m) :
    (S.filter (· < r)).card + (Sᶜ.filter (· < r)).card = r := by
  rw [← Finset.card_union_of_disjoint
    (Finset.disjoint_filter_filter disjoint_compl_right), ← Finset.filter_union,
    Finset.union_compl, ← Fin.card_Iio r]
  congr 1
  ext x
  simp

/-- The sign of a set against that of the set with one row changed. -/
theorem sumSign_symmDiff (T : Finset (Fin m)) (r : Fin m) :
    sumSign (symmDiff T {r}) = (-1 : P) ^ (r : ℕ) * sumSign T := by
  by_cases h : r ∈ T
  · have e : symmDiff T {r} = T.erase r := by
      ext x
      simp only [Finset.mem_symmDiff, Finset.mem_singleton, Finset.mem_erase]
      grind
    rw [e, sumSign, sumSign, ← Finset.add_sum_erase T (fun r => (r : ℕ)) h, pow_add, ← mul_assoc,
      ← pow_add, Even.neg_one_pow (Even.add_self _), one_mul]
  · have e : symmDiff T {r} = insert r T := by
      ext x
      simp only [Finset.mem_symmDiff, Finset.mem_singleton, Finset.mem_insert]
      grind
    rw [e, sumSign, sumSign, Finset.sum_insert h, pow_add]

variable {u v : Fin m → Q} {U V : Fin m → P}
  (hu : ∀ r ψ, e (ψ ∘ₗ LinearMap.mulLeft R (u r)) = fun i => U r * e ψ i)
  (hv : ∀ r ψ, e (ψ ∘ₗ LinearMap.mulLeft R (v r)) = fun i => V r * e ψ i)

include hu hv in
/-- The element of `ψ d` is the differential of the element of `ψ`. -/
theorem cochainElement_comp_differential (ψ : (Finset (Fin m) →₀ Q) →ₗ[R] M) (i : κ) :
    cochainElement e (ψ ∘ₗ (differential u v).restrictScalars R) i =
      differential U V (cochainElement e ψ i) := by
  classical
  ext T
  have hz : ∀ (n : ℕ) (f : Q →ₗ[R] M),
      e (f ∘ₗ LinearMap.mulLeft R ((-1 : Q) ^ n)) i = (-1 : P) ^ n * e f i := fun n f => by
    rcases Nat.even_or_odd n with hn | hn
    · simp [hn.neg_one_pow]
    · rw [hn.neg_one_pow, hn.neg_one_pow, show f ∘ₗ LinearMap.mulLeft R (-1 : Q) = -f from
        LinearMap.ext fun q => by simp, map_neg, Pi.neg_apply, neg_one_mul]
  have hterm : ∀ r, e (ψ ∘ₗ Finsupp.lsingle (symmDiff Tᶜ {r}) ∘ₗ LinearMap.mulLeft R
        ((-1) ^ (Tᶜ.filter (· < r)).card * if r ∈ Tᶜ then v r else u r)) i =
      (-1 : P) ^ (Tᶜ.filter (· < r)).card *
        ((if r ∈ Tᶜ then V r else U r) * e (ψ ∘ₗ Finsupp.lsingle (symmDiff Tᶜ {r})) i) :=
    fun r => by
      rw [LinearMap.mulLeft_mul, ← LinearMap.comp_assoc, ← LinearMap.comp_assoc]
      split_ifs with h
      · rw [hv]
        beta_reduce
        rw [hz]
        ring
      · rw [hu]
        beta_reduce
        rw [hz]
        ring
  have hcomp : (ψ ∘ₗ (differential u v).restrictScalars R) ∘ₗ Finsupp.lsingle Tᶜ =
      ∑ r, ψ ∘ₗ Finsupp.lsingle (symmDiff Tᶜ {r}) ∘ₗ LinearMap.mulLeft R
        ((-1) ^ (Tᶜ.filter (· < r)).card * if r ∈ Tᶜ then v r else u r) :=
    LinearMap.ext fun q => by
      simp only [LinearMap.comp_apply, LinearMap.restrictScalars_apply, differential,
        Finsupp.lsingle_apply, Finsupp.linearCombination_single, Finset.smul_sum, map_sum,
        LinearMap.sum_apply, Finsupp.smul_single, smul_eq_mul, LinearMap.mulLeft_apply]
      exact Finset.sum_congr rfl fun r _ => by rw [mul_comm]
  rw [cochainElement_apply, hcomp, map_sum, Finset.sum_apply, Finset.mul_sum,
    differential_eq, LinearMap.add_apply, Finsupp.add_apply, raising, lowering]
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, Finsupp.finsetSum_apply,
    Finsupp.smul_apply, smul_eq_mul, ← Finset.sum_add_distrib, wedge_apply, contract_apply,
    cochainElement_apply, hterm]
  refine Finset.sum_congr rfl fun r _ => ?_
  have hs : ∀ S, S = symmDiff T {r} → Sᶜ = symmDiff Tᶜ {r} := fun S hS => by
    subst hS
    ext x
    simp only [Finset.mem_compl, Finset.mem_symmDiff, Finset.mem_singleton]
    tauto
  have hplace : ∀ S, S = symmDiff T {r} →
      (-1 : P) ^ (S.filter (· < r)).card = (-1) ^ (T.filter (· < r)).card := fun S hS => by
    subst hS
    congr 2
    ext x
    simp only [Finset.mem_filter, Finset.mem_symmDiff, Finset.mem_singleton]
    constructor <;> rintro ⟨h₁, h₂⟩ <;> refine ⟨?_, h₂⟩
    · rcases h₁ with ⟨h, -⟩ | ⟨rfl, -⟩
      · exact h
      · exact absurd h₂ (lt_irrefl _)
    · exact Or.inl ⟨h₁, h₂.ne⟩
  have hsign : (-1 : P) ^ (T.filter (· < r)).card * (-1) ^ (r : ℕ) =
      (-1) ^ (Tᶜ.filter (· < r)).card := by
    rw [← pow_add, ← card_filter_lt_add_compl T r, ← add_assoc, pow_add,
      Even.neg_one_pow (Even.add_self _), one_mul]
  by_cases h : r ∈ T
  · have he : T.erase r = symmDiff T {r} := by
      ext x
      simp only [Finset.mem_symmDiff, Finset.mem_singleton, Finset.mem_erase]
      grind
    rw [if_pos h, if_pos h, if_neg (Finset.notMem_compl.2 h), mul_zero, add_zero, placeSign,
      hplace _ he, he, sumSign_symmDiff, hs _ rfl, ← hsign]
    ring
  · have he : insert r T = symmDiff T {r} := by
      ext x
      simp only [Finset.mem_symmDiff, Finset.mem_singleton, Finset.mem_insert]
      grind
    rw [if_neg h, if_neg h, if_pos (Finset.mem_compl.2 h), mul_zero, zero_add, placeSign,
      hplace _ he, he, sumSign_symmDiff, hs _ rfl, ← hsign]
    ring

/-- **Cochains are concentrated at the empty set** when cycles over the quotient ring are
concentrated at the largest set. -/
theorem hasConcentratedCochains_of_regular {S : Type*} [CommRing S] {q : ℕ} (U V : Fin m → S)
    (c ρ : Fin q → S) (hw : ∑ r, U r * V r + ∑ r, c r * ρ r = 0) (hρ : IsExact ρ)
    (T₀ : Finset (Fin m)) (ord : Fin m → ℕ) (hord : Function.Injective ord)
    (hT₀ : ∀ r ∈ T₀, ∀ p, V r * p ∈ Ideal.span (V '' {s | s ∈ T₀ ∧ ord s < ord r}) →
      p ∈ Ideal.span (V '' {s | s ∈ T₀ ∧ ord s < ord r}))
    (hV : ∀ r, V r ∈ Ideal.span (V '' T₀)) (hρ₀ : ∀ r, ρ r ∈ Ideal.span (V '' T₀)) {d : ℕ}
    (g : Fin d → S) (hd : m ≤ d)
    (hg : ∀ r, g r ∈ Ideal.span (Set.range U) ⊔ Ideal.span (V '' T₀))
    (hreg : ∀ r p, g r * p ∈ Ideal.span (V '' T₀) ⊔ Ideal.span (g '' {s | s < r}) →
      p ∈ Ideal.span (V '' T₀) ⊔ Ideal.span (g '' {s | s < r}))
    (u v : Fin m → Q) (e : (Q →ₗ[R] M) ≃+ (κ → S ⧸ Ideal.span (Set.range ρ)))
    (hu : ∀ r ψ, e (ψ ∘ₗ LinearMap.mulLeft R (u r)) =
      fun i => Ideal.Quotient.mk _ (U r) * e ψ i)
    (hv : ∀ r ψ, e (ψ ∘ₗ LinearMap.mulLeft R (v r)) =
      fun i => Ideal.Quotient.mk _ (V r) * e ψ i) :
    HasConcentratedCochains R u v M := by
  classical
  refine .of_apply_empty_eq_zero fun φ hφ => ?_
  have hφd : φ ∘ₗ (differential u v).restrictScalars R = 0 := LinearMap.ext hφ
  have hcyc : ∀ i, differential (fun r => Ideal.Quotient.mk _ (U r))
      (fun r => Ideal.Quotient.mk _ (V r)) (cochainElement e φ i) = 0 := fun i => by
    rw [← cochainElement_comp_differential e hu hv, hφd]
    ext T
    simp [cochainElement_apply]
  choose y hy using fun i =>
    exists_univ_sub_differential U V c ρ hw hρ T₀ ord hord hT₀ hV hρ₀ g hd hg hreg _ (hcyc i)
  let ψ : (Finset (Fin m) →₀ Q) →ₗ[R] M :=
    Finsupp.lsum R fun A => e.symm fun i => sumSign Aᶜ * y i Aᶜ
  have hψ : ∀ i, cochainElement e ψ i = y i := fun i => Finsupp.ext fun T => by
    rw [cochainElement_apply, show ψ ∘ₗ Finsupp.lsingle Tᶜ =
      e.symm fun i => sumSign Tᶜᶜ * y i Tᶜᶜ from LinearMap.ext fun x => by simp [ψ],
      compl_compl, AddEquiv.apply_symm_apply, ← mul_assoc, sumSign, ← pow_add,
      Even.neg_one_pow (Even.add_self _), one_mul]
  refine ⟨ψ, fun x hx => ?_⟩
  rw [← Finsupp.sum_single x, Finsupp.sum, map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun A hA => ?_
  have hA' : Aᶜ ≠ Finset.univ := fun h => Finsupp.mem_support_iff.1 hA (by
    rw [show A = ∅ from compl_eq_top.1 h, hx])
  have key : φ ∘ₗ Finsupp.lsingle A =
      (ψ ∘ₗ (differential u v).restrictScalars R) ∘ₗ Finsupp.lsingle A := by
    refine e.injective (funext fun i => ?_)
    have h := hy i Aᶜ hA'
    rw [Finsupp.sub_apply, sub_eq_zero, ← hψ i, ← cochainElement_comp_differential e hu hv,
      cochainElement_apply, cochainElement_apply, compl_compl] at h
    exact (IsUnit.mul_left_cancel ((isUnit_one.neg).pow _) h)
  exact LinearMap.congr_fun key (x A)

end FoamCat.Koszul
