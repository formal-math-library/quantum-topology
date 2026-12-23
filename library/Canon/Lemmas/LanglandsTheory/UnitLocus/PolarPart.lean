import Canon.Lemmas.LanglandsStatement.Hecke.BandIdeal
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Finitely many polar coordinates

For a band ideal, finitely many parameters decide after every change of parameters whether
finitely many functions off the divisor become regular.

## Main results

* `LanglandsTheory.UnitLocus.exists_finset_mem_range_iff`: the finitely many parameters.
-/

noncomputable section

universe u

open scoped TensorProduct
open BeilinsonDrinfeldGrassmannian

namespace LanglandsTheory.UnitLocus

variable {R S K : Type u} [CommRing R] [CommRing S] [CommRing K] [Algebra R S] [Algebra S K]
  {I : Ideal S}

/-- A function becomes regular after a change of the disc when its multiples by a generating family
of a power of the band ideal land in that power. -/
theorem mem_range_iff_of_change (hI : IsBandIdeal R K I) {S' K' : Type u} [CommRing S']
    [CommRing K'] [Algebra S S'] [Algebra S' K'] {ψ : K →+* K'}
    (hinj : Function.Injective (algebraMap S' K'))
    (hψ : ∀ s, ψ (algebraMap S K s) = algebraMap S' K' (algebraMap S S' s)) (e : ℕ) {ι : Type*}
    {t : ι → S} (ht : Ideal.span (Set.range t) = I ^ e) {a : ι → S} {x : K}
    (ha : ∀ l, algebraMap S K (a l) = algebraMap S K (t l) * x) :
    ψ x ∈ (algebraMap S' K').range ↔
      ∀ l, algebraMap S S' (a l) ∈ I.map (algebraMap S S') ^ e := by
  rw [← Ideal.map_pow]
  have hl : ∀ l, algebraMap S' K' (algebraMap S S' (t l)) * ψ x =
      algebraMap S' K' (algebraMap S S' (a l)) := fun l => by
    rw [← hψ, ← map_mul, ← ha l, hψ]
  constructor
  · rintro ⟨s, hs⟩ l
    have : algebraMap S S' (a l) = algebraMap S S' (t l) * s :=
      hinj (by rw [map_mul, hs, hl])
    rw [this]
    exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ (ht.le (Ideal.subset_span ⟨l, rfl⟩)))
  · intro h
    obtain ⟨m, t', q, ht', hq, h1⟩ := hI.exists_inverse_family e
    have hall : ∀ s ∈ I ^ e, algebraMap S' K' (algebraMap S S' s) * ψ x ∈
        algebraMap S' K' '' ((I ^ e).map (algebraMap S S') : Ideal S') := by
      intro s hs
      rw [← ht] at hs
      induction hs using Submodule.span_induction with
      | mem s hs =>
        obtain ⟨l, rfl⟩ := hs
        exact ⟨_, h l, (hl l).symm⟩
      | zero => exact ⟨0, zero_mem _, by simp⟩
      | add b c _ _ hb hc =>
        obtain ⟨b', hb', eb⟩ := hb
        obtain ⟨c', hc', ec⟩ := hc
        exact ⟨b' + c', add_mem hb' hc', by rw [map_add, eb, ec, map_add, map_add, add_mul]⟩
      | smul c b _ hb =>
        obtain ⟨b', hb', eb⟩ := hb
        exact ⟨algebraMap S S' c * b', Ideal.mul_mem_left _ _ hb',
          by rw [map_mul, eb, smul_eq_mul, map_mul, map_mul, mul_assoc]⟩
    have hq' : ∀ j, ∀ u ∈ (I ^ e).map (algebraMap S S'),
        algebraMap S' K' u * ψ (q j) ∈ (algebraMap S' K').range := by
      intro j u hu
      induction hu using Submodule.span_induction with
      | mem u hu =>
        obtain ⟨s, hs, rfl⟩ := hu
        obtain ⟨b, hb⟩ := hq j s hs
        exact ⟨algebraMap S S' b, by rw [← hψ, hb, map_mul, hψ]⟩
      | zero => rw [map_zero, zero_mul]; exact zero_mem _
      | add b c _ _ hb hc => rw [map_add, add_mul]; exact add_mem hb hc
      | smul c b _ hb =>
        rw [smul_eq_mul, map_mul, mul_assoc]
        exact mul_mem (RingHom.mem_range_self _ c) hb
    rw [← one_mul (ψ x), ← map_one ψ, ← h1, map_sum, Finset.sum_mul]
    refine sum_mem fun j _ => ?_
    obtain ⟨u, hu, eu⟩ := hall _ (ht' j)
    rw [map_mul, hψ, mul_right_comm, ← eu]
    exact hq' j u hu

/-- **Finitely many parameters decide regularity** of finitely many functions off the divisor. -/
theorem exists_finset_mem_range_iff (hI : IsBandIdeal R K I) (xs : Finset K) :
    ∃ T : Finset R, ∀ (R' S' K' : Type u) [CommRing R'] [CommRing S'] [CommRing K'] [Algebra R R']
      [Algebra S S'] [Algebra S' K'] (ψ : K →+* K'),
      Function.Injective (algebraMap S' K') →
      (∀ s, ψ (algebraMap S K s) = algebraMap S' K' (algebraMap S S' s)) →
      (∀ (e : ℕ), ∃ θ : R' ⊗[R] (S ⧸ I ^ e) →+ S' ⧸ I.map (algebraMap S S') ^ e,
        Function.Injective θ ∧
        ∀ s, θ (1 ⊗ₜ Ideal.Quotient.mk _ s) = Ideal.Quotient.mk _ (algebraMap S S' s)) →
      ((∀ x ∈ xs, ψ x ∈ (algebraMap S' K').range) ↔ ∀ r ∈ T, algebraMap R R' r = 0) := by
  classical
  suffices H : ∀ x : K, ∃ T : Finset R, ∀ (R' S' K' : Type u) [CommRing R'] [CommRing S']
      [CommRing K'] [Algebra R R'] [Algebra S S'] [Algebra S' K'] (ψ : K →+* K'),
      Function.Injective (algebraMap S' K') →
      (∀ s, ψ (algebraMap S K s) = algebraMap S' K' (algebraMap S S' s)) →
      (∀ (e : ℕ), ∃ θ : R' ⊗[R] (S ⧸ I ^ e) →+ S' ⧸ I.map (algebraMap S S') ^ e,
        Function.Injective θ ∧
        ∀ s, θ (1 ⊗ₜ Ideal.Quotient.mk _ s) = Ideal.Quotient.mk _ (algebraMap S S' s)) →
      (ψ x ∈ (algebraMap S' K').range ↔ ∀ r ∈ T, algebraMap R R' r = 0) by
    choose T hT using H
    refine ⟨xs.biUnion T, fun R' S' K' _ _ _ _ _ _ ψ hinj hψ hθ => ?_⟩
    simp only [Finset.mem_biUnion, forall_exists_index, and_imp]
    exact ⟨fun h r x hx hr => (hT x R' S' K' ψ hinj hψ hθ).1 (h x hx) r hr,
      fun h x hx => (hT x R' S' K' ψ hinj hψ hθ).2 fun r hr => h r x hx hr⟩
  intro x
  obtain ⟨N, hN⟩ := hI.exists_pow_mul_mem x
  obtain ⟨m, t, ht⟩ := Submodule.fg_iff_exists_fin_generating_family.1 (hI.fg.pow (n := N))
  choose a ha using fun l => hN (t l) (ht.le (Submodule.subset_span ⟨l, rfl⟩))
  have := hI.projective_quotient N
  have := hI.finite_quotient N
  obtain ⟨G, hG⟩ := (inferInstance : Module.Finite R (Module.Dual R (S ⧸ I ^ N))).fg_top
  refine ⟨(Finset.univ ×ˢ G).image fun p : Fin m × Module.Dual R (S ⧸ I ^ N) =>
    p.2 (Ideal.Quotient.mk (I ^ N) (a p.1)), fun R' S' K' _ _ _ _ _ _ ψ hinj hψ hθ => ?_⟩
  obtain ⟨θ, hθ, hθmk⟩ := hθ N
  rw [mem_range_iff_of_change hI hinj hψ N ht ha]
  have hl : ∀ l, algebraMap S S' (a l) ∈ I.map (algebraMap S S') ^ N ↔
      (1 : R') ⊗ₜ[R] Ideal.Quotient.mk (I ^ N) (a l) = 0 := fun l => by
    rw [← Ideal.Quotient.eq_zero_iff_mem, ← hθmk]
    exact map_eq_zero_iff θ hθ
  simp only [hl, Finset.forall_mem_image, Finset.mem_product, Finset.mem_univ, true_and]
  rw [Module.Projective.tmul_eq_zero_iff_span_coord_le_ker (fun l => Ideal.Quotient.mk (I ^ N) (a l))
    R', Ideal.span_le, Set.range_subset_iff]
  constructor
  · exact fun h p _ => h p
  · intro h p
    have hp : p.2 ∈ Submodule.span R (G : Set (Module.Dual R (S ⧸ I ^ N))) := hG ▸ Submodule.mem_top
    have hmem : ∀ φ ∈ Submodule.span R (G : Set (Module.Dual R (S ⧸ I ^ N))),
        φ (Ideal.Quotient.mk (I ^ N) (a p.1)) ∈ RingHom.ker (algebraMap R R') := fun φ hφ => by
      induction hφ using Submodule.span_induction with
      | mem φ hφ => exact h (x := (p.1, φ)) hφ
      | zero => exact zero_mem _
      | add φ χ _ _ h₁ h₂ => exact add_mem h₁ h₂
      | smul c φ _ h₁ => exact Ideal.mul_mem_left _ c h₁
    exact hmem _ hp

end LanglandsTheory.UnitLocus
