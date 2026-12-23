/-
The cohomology of a group of prime order in characteristic that prime.
-/
import Canon.Lemmas.GarsideBaxter.FiniteGeneration.HeightOne.RegularQuotient
import Mathlib.Algebra.Polynomial.Div
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra

/-!
# The group algebra of a group of prime order

For a group `G` of prime order `p` the group algebra over `k` is the quotient of `k[X]` by the
regular element `X ^ p - 1`, so over the class of this element its cohomology is finite.

## Main results

* `GarsideBaxter.FiniteGeneration.hasFiniteCohomology_monoidAlgebra_of_prime_card`.
-/

noncomputable section

universe u

open Polynomial CategoryTheory Abelian CentralRegular
open scoped ModuleCat

namespace GarsideBaxter.FiniteGeneration

variable {k : Type u} [Field k]

/-- Every character of `k[X]` has finite `Ext`: its kernel is free of rank one. -/
theorem hasFiniteExt_polynomial (ε : k[X] →ₐ[k] k) :
    ModuleCat.HasFiniteExt k ε.augmentationModule := by
  let f : ModuleCat.of k[X] k[X] ⟶ ModuleCat.of k[X] k[X] :=
    ModuleCat.ofHom (LinearMap.mulRight k[X] (X - C (ε X)))
  let g : ModuleCat.of k[X] k[X] ⟶ ε.augmentationModule :=
    ModuleCat.ofHom (X := k[X]) (Y := ε.augmentationModule) ε.augmentationLinearMap
  have hε : ∀ c : k, ε (C c) = c := fun c => ε.commutes c
  have hw : f ≫ g = 0 := by
    refine ModuleCat.hom_ext (LinearMap.ext fun a => ?_)
    show ε (a * (X - C (ε X))) = (0 : k)
    simp [hε]
  refine ModuleCat.HasFiniteExt.of_shortExact_right (S := ShortComplex.mk f g hw) ?_
    ModuleCat.hasFiniteExt_self ModuleCat.hasFiniteExt_self
  refine ModuleCat.shortComplex_shortExact _ (fun a => ⟨fun h => ?_, ?_⟩) (fun a b h => ?_)
    (fun c => ⟨C (show k from c), hε _⟩)
  · have heval : ε a = a.eval (ε X) :=
      (congrArg (fun φ : k[X] →ₐ[k] k => φ a) (Polynomial.algHom_ext
        (show ε X = aeval (ε X) X by rw [aeval_X]))).trans (coe_aeval_eq_eval (ε X) ▸ rfl)
    obtain ⟨q, hq⟩ := (dvd_iff_isRoot (a := ε X) (p := a)).2
      (show a.eval (ε X) = 0 from heval.symm.trans h)
    exact ⟨q, (mul_comm q _).trans hq.symm⟩
  · rintro ⟨q, rfl⟩
    exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom hw) q
  · exact mul_right_cancel₀ (X_sub_C_ne_zero _) h

variable {G : Type u} [Group G] {p : ℕ}

/-- The member `X ^ p - 1` of the centre of `k[X]`. -/
def cyclicFamily (k : Type u) [Field k] (p : ℕ) : Unit → Subalgebra.center k k[X] := fun _ =>
  ⟨X ^ p - 1, Subalgebra.mem_center_iff.2 fun a => mul_comm a _⟩

/-- The member is regular. -/
theorem isRegularFamily_cyclicFamily (hp : 0 < p) : IsRegularFamily (cyclicFamily k p) := by
  intro s i hi a ha
  have hs : s = ∅ := Finset.eq_empty_of_forall_notMem fun j hj => hi (Subsingleton.elim j i ▸ hj)
  subst hs
  simp only [centralSpan, Finset.coe_empty, Set.image_empty, Ideal.span_empty,
    Ideal.mem_bot] at ha ⊢
  exact (mul_eq_zero.1 ha).resolve_left (monic_X_pow_sub_C 1 hp.ne' |>.ne_zero)

/-- A generator presents the group algebra as the quotient by `X ^ p - 1`. -/
theorem isQuotientBy_cyclicFamily [Finite G] (hcard : Nat.card G = p) {g : G}
    (hg : ∀ x, x ∈ Subgroup.zpowers g) :
    IsQuotientBy (cyclicFamily k p) (aeval (MonoidAlgebra.of k G g)) Finset.univ := by
  classical
  have hord : orderOf g = p := by rw [orderOf_eq_card_of_forall_mem_zpowers hg, hcard]
  have hp : 0 < p := hord ▸ orderOf_pos g
  have hpow : ∀ n, aeval (MonoidAlgebra.of k G g) ((X : k[X]) ^ n) =
      MonoidAlgebra.of k G (g ^ n) := fun n => by rw [map_pow, map_pow, aeval_X]
  have hrel : aeval (MonoidAlgebra.of k G g) ((X : k[X]) ^ p - 1) = 0 := by
    rw [map_sub, hpow, ← hord, pow_orderOf_eq_one, map_one, map_one, sub_self]
  refine ⟨fun a => ?_, fun a => ?_⟩
  · induction a using MonoidAlgebra.induction_on with
    | of x =>
      obtain ⟨n, rfl⟩ := mem_powers_iff_mem_zpowers.2 (hg x)
      exact ⟨X ^ n, hpow n⟩
    | add a b ha hb =>
      obtain ⟨a, rfl⟩ := ha
      obtain ⟨b, rfl⟩ := hb
      exact ⟨a + b, map_add _ _ _⟩
    | smul r a ha =>
      obtain ⟨a, rfl⟩ := ha
      exact ⟨r • a, map_smul _ _ _⟩
  · have hmem : ∀ b, b ∈ centralSpan (cyclicFamily k p) Finset.univ ↔ (X ^ p - 1 : k[X]) ∣ b :=
      fun b => by
        rw [centralSpan, Finset.coe_univ, Set.image_univ, Set.range_unique,
          Ideal.mem_span_singleton]
        rfl
    rw [hmem]
    refine ⟨fun ha => ?_, ?_⟩
    · have hmonic : (X ^ p - 1 : k[X]).Monic := monic_X_pow_sub_C 1 hp.ne'
      have hdeg : (a %ₘ (X ^ p - 1)).natDegree < p := by
        have := natDegree_modByMonic_lt a hmonic fun h => hp.ne' (by
          simpa [h] using (natDegree_X_pow_sub_C (R := k) (n := p) (r := 1)).symm)
        rwa [show (X ^ p - 1 : k[X]).natDegree = p from natDegree_X_pow_sub_C] at this
      have hr : aeval (MonoidAlgebra.of k G g) (a %ₘ (X ^ p - 1)) = 0 := by
        rw [← modByMonic_add_div a (X ^ p - 1), map_add, map_mul, hrel, zero_mul, add_zero] at ha
        exact ha
      rw [← modByMonic_eq_zero_iff_dvd hmonic]
      refine Polynomial.ext fun i => ?_
      rcases lt_or_ge i p with hi | hi
      · rw [aeval_eq_sum_range' hdeg] at hr
        have h := congrArg (fun f : MonoidAlgebra k G => f.coeff (g ^ i)) hr
        simp only [MonoidAlgebra.of_apply, MonoidAlgebra.single_pow, one_pow,
          MonoidAlgebra.coeff_sum, MonoidAlgebra.coeff_smul, MonoidAlgebra.coeff_single,
          Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.smul_apply, MonoidAlgebra.coeff_zero,
          Finsupp.zero_apply, smul_eq_mul] at h
        rw [Finset.sum_eq_single i] at h
        · simpa using h
        · intro j hj hne
          rw [Finsupp.single_eq_of_ne, mul_zero]
          exact fun e => hne ((pow_injOn_Iio_orderOf (x := g)) (by simpa [hord] using hj)
            (by simpa [hord] using hi) e.symm)
        · simp [hi]
      · rw [coeff_zero]
        exact coeff_eq_zero_of_natDegree_lt (hdeg.trans_le hi)
    · rintro ⟨b, rfl⟩
      rw [map_mul, hrel, zero_mul]

/-- **The cohomology of a group of prime order is finite over one class of degree two.** -/
theorem hasFiniteCohomology_monoidAlgebra_of_prime_card [Fact p.Prime]
    (hcard : Nat.card G = p) : HasFiniteCohomology k (MonoidAlgebra k G) := by
  have : Finite G := Nat.finite_of_card_ne_zero (hcard ▸ (Fact.out : p.Prime).ne_zero)
  have : IsCyclic G := isCyclic_of_prime_card hcard
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := G)
  have hreg := isRegularFamily_cyclicFamily (k := k) (p := p) (Fact.out : p.Prime).pos
  have hπ := isQuotientBy_cyclicFamily (k := k) hcard hg
  let χ : Unit → EvenClass k (MonoidAlgebra k G) := fun i =>
    ⟨2, even_two, memberClass (s := Finset.univ) counitHom hreg hπ (Finset.mem_univ i)⟩
  refine ⟨1, fun _ => χ (), fun V hV => ?_⟩
  suffices h : IsFiniteOver χ V from h.mono fun i => ⟨0, rfl⟩
  have hA : ModuleCat.HasFiniteExt k
      ((ModuleCat.restrictScalars (aeval (MonoidAlgebra.of k G g) : k[X] →ₐ[k] _).toRingHom).obj
        (Bialgebra.trivialModule k (MonoidAlgebra k G))) :=
    (hasFiniteExt_polynomial ((Bialgebra.counitAlgHom k (MonoidAlgebra k G)).comp
      (aeval (MonoidAlgebra.of k G g)))).of_iso (Iso.refl _)
  have := Bialgebra.finiteDimensional_restrictScalars
    (aeval (MonoidAlgebra.of k G g) : k[X] →ₐ[k] MonoidAlgebra k G) V
  obtain ⟨hfin, N, hN⟩ := hA _ this
  have h := extFiniteUnder_memberClass counitHom hreg hπ
    (fun i j _ _ => (χ i).comp_comm (χ j))
    (V := V) (.of_finite _ N hfin fun n hn x => @Subsingleton.elim _ (hN n hn) x 0)
  obtain ⟨n, d, c, hc⟩ := h
  exact isFiniteOver_of_extFiniteUnder ⟨n, d, c, fun P h₁ h₂ h₃ h₄ h₅ =>
    hc P h₁ h₂ h₃ h₄ fun i => h₅ i.1⟩

end GarsideBaxter.FiniteGeneration

end
