import Canon.Lemmas.FurtherTheory.ConjugatingUnit
import Canon.Lemmas.Skein.QuantumTorusSimple
import Mathlib.Algebra.Group.Pi.Units
import Mathlib.Data.Prod.Lex
import Mathlib.GroupTheory.OrderOfElement

/-!
# Quantum tori in larger algebras

A unit that moves the monomials of a quantum torus by a permutation of infinite order has powers
that are independent over the quantum torus.  Exponentials of functions on a set, in an algebra with
a quantum torus: if the monomials of some exponents are exponentials, so are those of all
combinations.

## Main results

* `FurtherTheory.zpowSum_injective`: the independence.
* `FurtherTheory.map_e_sum`: the exponentials.
* `FurtherTheory.form_eq_of_e_mul_eq`: an element that commutes with a monomial up to a scalar.
-/

open Skein

namespace FurtherTheory

variable {k : Type*} [Field k] {v : kˣ} {Λ : Type*} [AddCommGroup Λ] {ω : Λ →+ Λ →+ ℤ}

/-- Two monomials whose products with a non-zero element, from the left and from the right, agree up
to a scalar are equal. -/
theorem eq_of_e_mul_eq [IsAddTorsionFree Λ] {b c : Λ} {r : kˣ} {x : QuantumTorus k v ω} (hx : x ≠ 0)
    (h : QuantumTorus.e v ω b * x = (r : k) • (x * QuantumTorus.e v ω c)) : b = c := by
  let B := QuantumTorus.basis v ω
  have h1 : ∀ d, B.repr x (d - b) = 0 ↔ B.repr x (d - c) = 0 := fun d => by
    have h2 := congrArg (fun y => B.repr y d) h
    simp only [map_smul, Finsupp.smul_apply, ← QuantumTorus.basis_apply, smul_eq_mul] at h2
    rw [TwistedCenter.repr_basis_mul B v ω QuantumTorus.basis_mul_basis,
      TwistedCenter.repr_mul_basis B v ω QuantumTorus.basis_mul_basis] at h2
    rw [← Units.mul_right_eq_zero, h2, Units.mul_right_eq_zero, Units.mul_right_eq_zero]
  have h3 : (B.repr x).support.map (addRightEmbedding b) =
      (B.repr x).support.map (addRightEmbedding c) := by
    ext d
    simp only [Finset.mem_map, Finsupp.mem_support_iff, addRightEmbedding_apply,
      ← eq_sub_iff_add_eq, exists_eq_right, ne_eq, h1]
  have h4 := congrArg (fun X => ∑ a ∈ X, a) h3
  simp only [Finset.sum_map, addRightEmbedding_apply, Finset.sum_add_distrib, Finset.sum_const,
    add_right_inj] at h4
  refine nsmul_right_injective (Finset.card_ne_zero.2 ?_) h4
  rwa [Finsupp.support_nonempty_iff, ne_eq, map_eq_zero_iff _ B.repr.injective]

variable {A : Type*} [Ring A] [Algebra k A]

/-- **Powers of a unit over a quantum torus.**  If a unit moves the monomials by a permutation of
infinite order, its powers are independent over the quantum torus. -/
theorem zpowSum_injective [IsAddTorsionFree Λ] {f : QuantumTorus k v ω →ₐ[k] A}
    (hf : Function.Injective f) {u : Aˣ} {α : QuantumTorus k v ω ≃ₐ[k] QuantumTorus k v ω}
    (hu : ∀ x, (u : A) * f x = f (α x) * u) {σ : Equiv.Perm Λ}
    (hα : ∀ a, α (QuantumTorus.e v ω a) = QuantumTorus.e v ω (σ a)) (hσ : ¬ IsOfFinOrder σ) :
    Function.Injective (zpowSum f u) := by
  classical
  let B := QuantumTorus.basis v ω
  have hα' : ∀ (m : ℤ) a, (α ^ m) (QuantumTorus.e v ω a) = QuantumTorus.e v ω ((σ ^ m) a) := by
    let G : Subgroup ((QuantumTorus k v ω ≃ₐ[k] QuantumTorus k v ω) × Equiv.Perm Λ) :=
      { carrier := {p | ∀ a, p.1 (QuantumTorus.e v ω a) = QuantumTorus.e v ω (p.2 a)}
        one_mem' := fun a => rfl
        mul_mem' := fun {p p'} hp hp' a => (congrArg p.1 (hp' a)).trans (hp _)
        inv_mem' := fun {p} hp a => (AlgEquiv.symm_apply_eq _).2 (by
          rw [hp]
          exact congrArg _ (p.2.apply_symm_apply a).symm) }
    exact fun m => G.zpow_mem (show (α, σ) ∈ G from hα) m
  refine (injective_iff_map_eq_zero _).2 ?_
  by_contra! ⟨z₀, hz₀, h₀⟩
  obtain ⟨m₀, hm₀⟩ := Finsupp.ne_iff.1 h₀
  -- a sum with fewest terms, and among these one with fewest monomials in one of them
  obtain ⟨⟨z, m⟩, ⟨hz, hm⟩, hmin⟩ := WellFounded.has_min (InvImage.wf
    (fun p : (ℤ →₀ QuantumTorus k v ω) × ℤ =>
      toLex (p.1.support.card, (B.repr (p.1 p.2)).support.card)) wellFounded_lt)
    {p | zpowSum f u p.1 = 0 ∧ p.1 p.2 ≠ 0} ⟨(z₀, m₀), hz₀, hm₀⟩
  obtain ⟨a, ha⟩ : ∃ a, B.repr (z m) a ≠ 0 := by
    by_contra! h
    exact hm (B.repr.map_eq_zero_iff.1 (Finsupp.ext h))
  have key : ∀ b l, QuantumTorus.e v ω b * z l = ((v ^ (ω b a - ω a b) : kˣ) : k) •
      (z l * (α ^ (l - m)) (QuantumTorus.e v ω b)) := fun b => by
    set r : k := ((v ^ (ω b a - ω a b) : kˣ) : k) with hr
    let y : ℤ →₀ QuantumTorus k v ω := Finsupp.onFinset z.support
      (fun l => QuantumTorus.e v ω b * z l - r • (z l * (α ^ (l - m)) (QuantumTorus.e v ω b)))
      fun l hl => Finsupp.mem_support_iff.2 fun h0 => hl (by simp [h0])
    have hsub : y.support ⊆ z.support := Finsupp.support_onFinset_subset
    have hy : zpowSum f u y = 0 := by
      have hs : ∀ x : ℤ →₀ QuantumTorus k v ω, x.support ⊆ z.support →
          zpowSum f u x = ∑ l ∈ z.support, f (x l) * ((u ^ l : Aˣ) : A) := fun x hx =>
        Finsupp.sum_of_support_subset _ hx _ (by simp)
      have h1 : ∀ l, f (y l) * ((u ^ l : Aˣ) : A) = f (QuantumTorus.e v ω b) *
          (f (z l) * ((u ^ l : Aˣ) : A)) - r • (f (z l) * ((u ^ l : Aˣ) : A) *
            f ((α ^ (-m)) (QuantumTorus.e v ω b))) := fun l => by
        rw [mul_assoc (f (z l)), zpow_mul_map hu, ← AlgEquiv.mul_apply, ← zpow_add,
          ← sub_eq_add_neg]
        simp only [y, Finsupp.onFinset_apply, map_sub, map_mul, map_smul, sub_mul, smul_mul_assoc,
          mul_assoc]
      rw [hs y hsub, Finset.sum_congr rfl fun l _ => h1 l, Finset.sum_sub_distrib, ← Finset.mul_sum,
        ← Finset.smul_sum, ← Finset.sum_mul, ← hs z subset_rfl, hz]
      simp
    have hcard : (B.repr (y m)).support.card < (B.repr (z m)).support.card := by
      have h1 : ∀ d, B.repr (y m) d = (((v ^ ω b (d - b) : kˣ) : k) -
          r * ((v ^ ω (d - b) b : kˣ) : k)) * B.repr (z m) (d - b) := fun d => by
        have h2 : y m = B b * z m - r • (z m * B b) := by
          simp [y, B, QuantumTorus.basis_apply]
        rw [h2, map_sub, map_smul, Finsupp.sub_apply, Finsupp.smul_apply,
          TwistedCenter.repr_basis_mul B v ω QuantumTorus.basis_mul_basis,
          TwistedCenter.repr_mul_basis B v ω QuantumTorus.basis_mul_basis, smul_eq_mul, sub_mul,
          mul_assoc]
      refine (Finset.card_le_card (t := ((B.repr (z m)).support.erase a).map
        (addRightEmbedding b)) fun d hd => ?_).trans_lt ?_
      · rw [Finsupp.mem_support_iff, h1] at hd
        refine Finset.mem_map.2 ⟨d - b, Finset.mem_erase.2 ⟨?_, Finsupp.mem_support_iff.2
          (right_ne_zero_of_mul hd)⟩, sub_add_cancel d b⟩
        rintro rfl
        refine left_ne_zero_of_mul hd ?_
        rw [hr, ← Units.val_mul, ← zpow_add, sub_add_cancel, sub_self]
      · rw [Finset.card_map]
        exact Finset.card_erase_lt_of_mem (Finsupp.mem_support_iff.2 ha)
    have hy0 : y = 0 := by
      by_contra h
      obtain ⟨l, hl⟩ := Finsupp.ne_iff.1 h
      by_cases hym : y m = 0
      · exact hmin (y, l) ⟨hy, hl⟩ (Prod.Lex.toLex_lt_toLex.2 (.inl (Finset.card_lt_card
          ⟨hsub, fun h' => Finsupp.mem_support_iff.1 (h' (Finsupp.mem_support_iff.2 hm)) hym⟩)))
      · exact hmin (y, m) ⟨hy, hym⟩ (Prod.Lex.toLex_lt_toLex.2
          ((Finset.card_le_card hsub).lt_or_eq.imp_right fun h => ⟨h, hcard⟩))
    exact fun l => sub_eq_zero.1 (DFunLike.congr_fun hy0 l)
  have hl : ∀ l, z l ≠ 0 → l = m := fun l hl => by
    by_contra hne
    refine hσ (isOfFinOrder_iff_zpow_eq_one.2 ⟨l - m, sub_ne_zero.2 hne, Equiv.ext fun b => ?_⟩)
    have := key b l
    rw [hα'] at this
    exact (eq_of_e_mul_eq hl this).symm
  have hz1 : z = Finsupp.single m (z m) := Finsupp.eq_single_iff.2
    ⟨fun l h => Finset.mem_singleton.2 (hl l (Finsupp.mem_support_iff.1 h)), rfl⟩
  rw [hz1, zpowSum_single, Units.mul_left_eq_zero, map_eq_zero_iff f hf] at hz
  exact hm hz

/-- If the monomials of exponents that pair trivially are exponentials of functions, then so are
those of their combinations. -/
theorem map_e_sum {ι X : Type*} [Fintype ι] {κ : ι → Λ} (hκ : ∀ i j, ω (κ i) (κ j) = 0)
    {T : QuantumTorus k v ω →ₐ[k] A} {F : (X → k) →ₐ[k] A} {q : kˣ} {l : ι → X → ℤ}
    (h : ∀ i, T (QuantumTorus.e v ω (κ i)) = F fun x => ((q ^ l i x : kˣ) : k)) (s : ι → ℤ) :
    T (QuantumTorus.e v ω (∑ i, s i • κ i)) = F fun x => ((q ^ ∑ i, l i x * s i : kˣ) : k) := by
  classical
  have h1 : ∀ i, T (QuantumTorus.e v ω (s i • κ i)) =
      F fun x => ((q ^ (l i x * s i) : kˣ) : k) := fun i => by
    let g : (X → kˣ) →* Aˣ := (Units.map (F : (X → k) →* A)).comp
      (MulEquiv.piUnits (M := fun _ : X => k)).symm.toMonoidHom
    have h2 : Units.map (T : QuantumTorus k v ω →* A) (QuantumTorus.eUnit v ω (κ i)) =
        g fun x => q ^ l i x := Units.ext (h i)
    rw [← QuantumTorus.coe_eUnit, ← QuantumTorus.eUnit_zpow _ (hκ i i)]
    simp only [zpow_mul]
    exact congrArg Units.val ((map_zpow _ _ _).trans ((congrArg (· ^ s i) h2).trans
      (map_zpow g _ _).symm))
  refine Finset.induction_on (motive := fun S => T (QuantumTorus.e v ω (∑ i ∈ S, s i • κ i)) =
    F fun x => ((q ^ ∑ i ∈ S, l i x * s i : kˣ) : k)) Finset.univ ?_ fun i S hi ih => ?_
  · simp only [Finset.sum_empty, QuantumTorus.e_zero, map_one, zpow_zero, Units.val_one]
    exact (map_one F).symm
  · have h3 : ω (s i • κ i) (∑ j ∈ S, s j • κ j) = 0 := by
      simp [map_sum, hκ]
    have h4 : QuantumTorus.e v ω (s i • κ i + ∑ j ∈ S, s j • κ j) =
        QuantumTorus.e v ω (s i • κ i) * QuantumTorus.e v ω (∑ j ∈ S, s j • κ j) := by
      rw [QuantumTorus.e_mul_e, h3, zpow_zero, Units.val_one, one_smul]
    simp only [Finset.sum_insert hi, zpow_add, Units.val_mul, h4]
    rw [map_mul, h1, ih, ← map_mul]
    rfl

/-- The exponents of an element that commutes with a monomial up to a power of the parameter. -/
theorem form_eq_of_e_mul_eq (hv : ∀ j : ℕ, 0 < j → (v : k) ^ j ≠ 1) (hω : ∀ a b, ω a b = -ω b a)
    {a b : Λ} {x : QuantumTorus k v ω} {m : ℤ}
    (h : QuantumTorus.e v ω a * x = (((v ^ 2) ^ m : kˣ) : k) • (x * QuantumTorus.e v ω a))
    (hb : (QuantumTorus.basis v ω).repr x b ≠ 0) : ω a b = m := by
  have h0 : ω a a = 0 := by have := hω a a; omega
  have h1 := QuantumTorus.repr_e_mul_mul_e_neg hω a x b
  rw [h, smul_mul_assoc, mul_assoc, QuantumTorus.e_mul_e_neg, h0, neg_zero, zpow_zero,
    Units.val_one, one_smul, mul_one, map_smul, Finsupp.smul_apply, smul_eq_mul] at h1
  have h2 := Units.ext (mul_right_cancel₀ hb h1)
  by_contra hne
  refine TwistedCenter.zpow_ne_one_of_pow_ne_one v hv (2 * (m - ω a b)) (by omega) ?_
  rw [mul_sub, zpow_sub, ← h2, zpow_mul, zpow_ofNat, mul_inv_cancel]

end FurtherTheory
