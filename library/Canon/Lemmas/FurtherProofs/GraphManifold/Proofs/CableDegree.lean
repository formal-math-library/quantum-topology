/-
The degree of the Alexander polynomial of a cable.
-/
import Canon.Lemmas.Knot.Cable.AlexanderPolynomial
import Canon.Lemmas.Knot.Cable.Group
import Canon.Lemmas.LaurentPolynomial.BreadthMul

/-!
# The degree of the Alexander polynomial of a cable

The breadth of Laurent polynomials, the largest exponent minus the smallest one, is additive on
products, and that of a symmetric polynomial is twice its largest exponent.  So the formula for the
Alexander polynomial of a cable gives its degree.

## Main results

* `FurtherProofs.GraphManifold.isGreatest_coeff_of_isTorusCurve`: the degree of the normalised
  Alexander polynomial of a torus curve around a knot.
-/

noncomputable section

open LaurentPolynomial
open scoped Manifold LaurentPolynomial
open Metric (sphere)

namespace FurtherProofs.GraphManifold

/-- The largest exponent of a symmetric Laurent polynomial is half of its breadth. -/
theorem exists_isGreatest_coeff_of_invert_eq {f : ℤ[T;T⁻¹]} (h0 : f ≠ 0) (hf : invert f = f) :
    ∃ g : ℕ, IsGreatest {j : ℤ | f.coeff j ≠ 0} g ∧ breadth f = (2 * g : ℕ) := by
  obtain ⟨r, s, hrs, hr, hs, h, hb⟩ := exists_extremes_breadth h0
  have hsymm : ∀ n, f.coeff (-n) = f.coeff n := fun n => by
    conv_rhs => rw [← hf, invert_apply]
  have h1 := (h (-s) (by rwa [hsymm])).1
  have h2 := (h (-r) (by rwa [hsymm])).2
  obtain ⟨g, rfl⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ s by omega)
  refine ⟨g, ⟨hs, fun n hn => (h n hn).2⟩, ?_⟩
  rw [hb]
  congr 1
  omega

/-- The breadth of `T ^ n - 1`. -/
theorem breadth_T_sub_one {n : ℕ} (hn : n ≠ 0) : breadth (T (n : ℤ) - 1 : ℤ[T;T⁻¹]) = n := by
  have h : ∀ m : ℤ, (T (n : ℤ) - 1 : ℤ[T;T⁻¹]).coeff m =
      (if (n : ℤ) = m then 1 else 0) - if 0 = m then 1 else 0 := fun m => by
    rw [← T_zero, AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, T_apply, T_apply]
  rw [breadth_eq_of_extremes (r := 0) (s := n) (by rw [h]; simp [hn])
    (by rw [h, if_pos rfl, if_neg (by omega)]; simp) fun m hm => ?_]
  · simp
  · rw [h] at hm
    by_contra hcon
    refine hm ?_
    rw [if_neg (by omega), if_neg (by omega), sub_zero]

/-- A Laurent polynomial whose breadth is a number is not zero. -/
theorem ne_zero_of_breadth_eq {f : ℤ[T;T⁻¹]} {n : ℕ} (hf : breadth f = n) : f ≠ 0 := by
  rintro rfl
  rw [breadth, dif_neg (by simp)] at hf
  exact WithBot.natCast_ne_bot n hf.symm

/-- The breadth of `f (T ^ q)`. -/
theorem breadth_mapDomain_mul {f : ℤ[T;T⁻¹]} {q n : ℕ} (hq : q ≠ 0) (hf : breadth f = n) :
    breadth (AddMonoidAlgebra.mapDomain (fun i => (q : ℤ) * i) f) = (q * n : ℕ) := by
  have hinj : Function.Injective fun i : ℤ => (q : ℤ) * i :=
    mul_right_injective₀ (Int.natCast_ne_zero.2 hq)
  have hco : ∀ i, (AddMonoidAlgebra.mapDomain (fun i => (q : ℤ) * i) f).coeff (q * i) =
      f.coeff i := fun i => by
    rw [AddMonoidAlgebra.mapDomain, AddMonoidAlgebra.coeff_ofCoeff]
    exact Finsupp.mapDomain_apply hinj _ _
  obtain ⟨r, s, hrs, hr, hs, h, hb⟩ := exists_extremes_breadth (ne_zero_of_breadth_eq hf)
  rw [breadth_eq_of_extremes (r := q * r) (s := q * s) (by rwa [hco]) (by rwa [hco])
    fun m hm => ?_]
  · have hn : n = (s - r).toNat := by
      rw [hb] at hf
      exact_mod_cast hf.symm
    rw [hn, ← mul_sub, Int.toNat_mul (by omega) (by omega), Int.toNat_natCast]
  · obtain ⟨i, rfl⟩ : m ∈ Set.range fun i : ℤ => (q : ℤ) * i := by
      by_contra hcon
      refine hm ?_
      rw [AddMonoidAlgebra.mapDomain, AddMonoidAlgebra.coeff_ofCoeff]
      exact Finsupp.mapDomain_of_notMem_range _ _ hcon
    obtain ⟨h1, h2⟩ := h i (by rwa [← hco])
    exact ⟨mul_le_mul_of_nonneg_left h1 (by omega), mul_le_mul_of_nonneg_left h2 (by omega)⟩

/-- **The degree of the Alexander polynomial of a cable.**  Let `g` be the degree of the normalised
Alexander polynomial of `K` and `C` the curve of type `(p, q)` on the boundary of a tube of framing
zero.  Then the normalised polynomial of `C` has the degree `g'` with
`2 g' = 2 q g + (p - 1) (q - 1)`. -/
theorem isGreatest_coeff_of_isTorusCurve
    {K C : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {T : Knot.Tube K}
    (hT : T.IsZeroFramed) {p q : ℕ} (hp : p ≠ 0) (hq : q ≠ 0) (hpq : p.Coprime q)
    (hC : T.IsTorusCurve p q C) {Δ Δ' : ℤ[T;T⁻¹]}
    (hΔ : Alexander.IsNormalizedAlexanderPolynomial K.complement Δ)
    (hΔ' : Alexander.IsNormalizedAlexanderPolynomial C.complement Δ') {g g' : ℤ}
    (hg : IsGreatest {j : ℤ | Δ.coeff j ≠ 0} g)
    (hg' : 2 * g' = 2 * q * g + (p - 1) * (q - 1)) :
    IsGreatest {j : ℤ | Δ'.coeff j ≠ 0} g' := by
  have hne : ∀ {X : ℤ[T;T⁻¹]}, eval₂ (RingHom.id ℤ) 1 X = 1 → X ≠ 0 := by
    rintro X h rfl
    exact zero_ne_one ((map_zero _).symm.trans h)
  obtain ⟨φ, hφ, hker, hμ, hl⟩ := hT.exists_monoidHom_meridianClass
  obtain ⟨c, hrel, hex, huniq⟩ := hC.exists_pushout (by omega)
  have hass := breadth_congr_of_associated (Knot.associated_normalizedAlexander_of_isCablePushout
    hφ hker hμ (MonoidHom.mem_ker.1 (hker ▸ hl))
    (T.torus_commute 0 (T.torusLoop 0) (fun _ _ _ => rfl) 1 0 0 1) hp hq hpq
    ⟨hrel, hex, huniq⟩ hΔ hΔ')
  obtain ⟨a, ha, hab⟩ := exists_isGreatest_coeff_of_invert_eq (hne hΔ.2.2) hΔ.2.1
  obtain ⟨b, hb, hbb⟩ := exists_isGreatest_coeff_of_invert_eq (hne hΔ'.2.2) hΔ'.2.1
  have hT0 : ∀ {n : ℕ}, n ≠ 0 → (LaurentPolynomial.T (n : ℤ) - 1 : ℤ[T;T⁻¹]) ≠ 0 := fun hn =>
    Alexander.T_sub_one_ne_zero (Int.natCast_ne_zero.2 hn)
  have hq' := breadth_mapDomain_mul hq hab
  rw [← Nat.cast_mul, ← Nat.cast_one (R := ℤ),
    breadth_mul (hne hΔ'.2.2) (mul_ne_zero (hT0 hp) (hT0 hq)), breadth_mul (hT0 hp) (hT0 hq),
    breadth_mul (ne_zero_of_breadth_eq hq')
      (mul_ne_zero (hT0 (mul_ne_zero hp hq)) (hT0 one_ne_zero)),
    breadth_mul (hT0 (mul_ne_zero hp hq)) (hT0 one_ne_zero), hbb, hq', breadth_T_sub_one hp,
    breadth_T_sub_one hq, breadth_T_sub_one (mul_ne_zero hp hq),
    breadth_T_sub_one one_ne_zero] at hass
  have h : 2 * b + (p + q) = q * (2 * a) + (p * q + 1) := by exact_mod_cast hass
  have hbg : (b : ℤ) = g' := by
    zify at h
    rw [← ha.unique hg] at hg'
    linarith
  rwa [← hbg]

end FurtherProofs.GraphManifold
