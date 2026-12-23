import Mathlib.RingTheory.Finiteness.Prod
import Mathlib.RingTheory.Ideal.GoingDown

/-!
# Components of closed subsets of double covers

Two sections of a double cover lie over one section of the base.  If all components of a closed
subset of the base meet this section, then all components of its inverse image meet one of the two
sections.

## Main result

* `LanglandsStatement.sup_ker_ne_top_or_of_sq`: components meet one of the two sections.
-/

namespace LanglandsStatement

/-- **Components of closed subsets of double covers**: if all components of a closed subset of the
base meet a section, the components of its inverse image meet one of the two sections above it. -/
theorem sup_ker_ne_top_or_of_sq {A B D : Type*} [CommRing A] [CommRing B] [CommRing D] [Algebra A B]
    {u : B} {v : A} (hu : u ^ 2 = algebraMap A B v)
    (hB : Function.Bijective fun p : A × A ↦ algebraMap A B p.1 + algebraMap A B p.2 * u)
    {e₁ e₂ : B →+* D} (h₁ : e₁ u = 1) (h₂ : e₂ u = -1)
    (h : e₁.comp (algebraMap A B) = e₂.comp (algebraMap A B)) {I : Ideal A}
    (hI : ∀ q ∈ I.minimalPrimes, q ⊔ RingHom.ker (e₁.comp (algebraMap A B)) ≠ ⊤) {q : Ideal B}
    (hq : q ∈ (I.map (algebraMap A B)).minimalPrimes) :
    q ⊔ RingHom.ker e₁ ≠ ⊤ ∨ q ⊔ RingHom.ker e₂ ≠ ⊤ := by
  let f : (A × A) ≃ₗ[A] B := .ofBijective
    ((LinearMap.toSpanSingleton A B 1).coprod (LinearMap.toSpanSingleton A B u)) (by
      convert hB using 2 with p
      simp [Algebra.smul_def])
  have : Module.Finite A B := .equiv f
  have : Module.Flat A B := .of_linearEquiv f.symm
  have hqp : q.IsPrime := hq.1.1
  have hp : q.under A ∈ I.minimalPrimes := by
    refine ⟨⟨inferInstance, Ideal.map_le_iff_le_comap.1 hq.1.2⟩, fun p hp hle => ?_⟩
    have := hp.1
    obtain ⟨q', hle', hq', ho⟩ := Ideal.exists_ideal_le_liesOver_of_le (q := q.under A) q hle
    have h3 : q ≤ q' := hq.2 ⟨hq', Ideal.map_le_iff_le_comap.2 (hp.2.trans_eq ho.over)⟩ hle'
    exact (Ideal.comap_mono h3).trans_eq ho.over.symm
  obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal _ (hI _ hp)
  obtain ⟨n, hqn, hn, rfl⟩ :=
    Ideal.exists_ideal_over_prime_of_isIntegral m q (le_sup_left.trans hle)
  have hker {a : A} (ha : e₁ (algebraMap A B a) = 0) : algebraMap A B a ∈ n :=
    hle (Ideal.mem_sup_right ha)
  have h4 : (u - 1) * (u + 1) ∈ n := by
    have h5 := hker (a := v - 1) (by rw [map_sub, ← hu, map_sub, map_pow, h₁]; simp)
    convert h5 using 1
    rw [map_sub, ← hu, map_one]
    ring
  have h5 (a : A) : e₁ (algebraMap A B a) = e₂ (algebraMap A B a) := DFunLike.congr_fun h a
  refine (hn.mem_or_mem h4).imp (fun h6 h7 => hn.ne_top (top_unique ?_)) fun h6 h7 =>
    hn.ne_top (top_unique ?_) <;> rw [← h7] <;> refine sup_le hqn fun x hx => ?_ <;>
      obtain ⟨⟨a, b⟩, rfl⟩ := hB.surjective x
  · have h8 := n.add_mem (hker (a := a + b) (by simpa [h₁] using hx)) (n.mul_mem_left
      (algebraMap A B b) h6)
    convert h8 using 1
    simp only [map_add]
    ring
  · have h8 := n.add_mem (hker (a := a - b) (by
      rw [h5, map_sub, map_sub, sub_eq_add_neg]
      simpa [h₂] using hx)) (n.mul_mem_left (algebraMap A B b) h6)
    convert h8 using 1
    simp only [map_sub]
    ring

end LanglandsStatement
