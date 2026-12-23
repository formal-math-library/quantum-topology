/-
Signatures of closed manifolds with an equivariant map to the circle.
-/
import Canon.Lemmas.FurtherProofs.RationalSurgery.CassonGordon.Signature.Cut
import Canon.Lemmas.FurtherProofs.RationalSurgery.CassonGordon.Signature.TubePush
import Mathlib.Data.Int.Star

/-!
# Cutting along the levels of an equivariant map to the circle

Let a cyclic group, embedded in the circle by `χ`, act on a closed oriented manifold with a map
`f` to the circle which transforms by `χ`.  If a map homotopic to the identity pushes the points
near the levels over an orbit `χ g * c` off them, the manifold is made of translates of the piece
over one arc, and the weighted signatures are proportional.

## Main results

* `AlgebraicTopology.exists_arc_translates`: the arcs between the points of an orbit.
* `AlgebraicTopology.Oriented.card_mul_signatureOn_weighted_of_circleMap`.
-/

open Set Pointwise Real

noncomputable section

namespace FurtherProofs.RationalSurgery.AlgebraicTopology

open _root_.AlgebraicTopology

variable {G : Type} [CommGroup G] [Fintype G] {χ : G →* Circle}

/-- The points of a finite subgroup of the circle cut it into translates of one open arc. -/
theorem exists_arc_translates (hχ : Function.Injective χ) (c : Circle) :
    ∃ A : Set Circle, IsOpen A ∧ (∀ θ ∈ A, ∀ g, χ g * θ ∈ A → g = 1) ∧
      (∀ θ ∈ A, ∀ g, θ ≠ χ g * c) ∧
      ∀ θ, (∀ g, θ ≠ χ g * c) → ∃ g, (χ g)⁻¹ * θ ∈ A := by
  classical
  set N := Fintype.card G
  have hN : (0 : ℝ) < N := Nat.cast_pos.2 Fintype.card_pos
  -- the subgroup consists of the roots of unity of order `N`
  have hroot : ∀ g : G, ∃ i : Fin N, χ g = Circle.exp (2 * π * i / N) := by
    intro g
    obtain ⟨t, -, ht⟩ := Circle.surjOn_exp_neg_pi_pi (mem_univ (χ g))
    have h1 : Circle.exp (N * t) = 1 := by
      rw [← nsmul_eq_mul, Circle.exp_nsmul, ht, ← map_pow, pow_card_eq_one, map_one]
    obtain ⟨k, hk⟩ := Circle.exp_eq_one.1 h1
    refine ⟨⟨(k % N).toNat, ?_⟩, ?_⟩
    · have h2 := Int.emod_lt_of_pos k (show (0 : ℤ) < N by exact_mod_cast Fintype.card_pos)
      have : 0 < N := Fintype.card_pos
      show (k % (N : ℤ)).toNat < N
      omega
    rw [← ht, Circle.exp_eq_exp]
    refine ⟨k / N, ?_⟩
    have h2 : (((k % N).toNat : ℕ) : ℝ) = ((k % N : ℤ) : ℝ) := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg (Int.emod_nonneg k
        (by exact_mod_cast Fintype.card_pos.ne'))]
    have h3 : ((k % N : ℤ) : ℝ) + N * ((k / N : ℤ) : ℝ) = k := by
      exact_mod_cast Int.emod_add_mul_ediv k N
    rw [h2]
    field_simp
    linear_combination hk - 2 * π * h3
  choose i hi using hroot
  have hbij : Function.Bijective i := by
    refine (Fintype.bijective_iff_injective_and_card i).2 ⟨fun g h e => hχ ?_, by simp [N]⟩
    rw [hi g, hi h, e]
  refine ⟨(fun θ => c * θ) '' (Circle.exp '' Ioo 0 (2 * π / N)), ?_, ?_, ?_, ?_⟩
  · exact (Homeomorph.mulLeft c).isOpenMap _ (isLocalHomeomorph_circleExp.isOpenMap _ isOpen_Ioo)
  · rintro _ ⟨_, ⟨u, hu, rfl⟩, rfl⟩ g ⟨_, ⟨v, hv, rfl⟩, hgv⟩
    have h1 : Circle.exp v = Circle.exp (2 * π * i g / N + u) := by
      rw [Circle.exp_add, ← hi]
      exact mul_left_cancel (a := c) (hgv.trans (by rw [mul_left_comm]))
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h1
    have hi0 : (0 : ℝ) ≤ i g := Nat.cast_nonneg _
    have hiN : ((i g : ℕ) : ℝ) + 1 ≤ N := by exact_mod_cast (i g).2
    have hu' := (lt_div_iff₀ hN).1 hu.2
    have hv' := (lt_div_iff₀ hN).1 hv.2
    have hm' : v * N = 2 * π * i g + u * N + m * (2 * π) * N := by
      rw [hm]
      field_simp
    have h2 : ((i g : ℕ) : ℝ) + m * N < 1 := by nlinarith [pi_pos, hu.1, hv']
    have h3 : (-1 : ℝ) < (i g : ℕ) + m * N := by nlinarith [pi_pos, hu', hv.1]
    have h4 : ((i g : ℕ) : ℤ) + m * N = 0 := by
      have e1 : ((i g : ℕ) : ℤ) + m * N < 1 := by exact_mod_cast h2
      have e2 : (-1 : ℤ) < ((i g : ℕ) : ℤ) + m * N := by exact_mod_cast h3
      omega
    have h5 : (i g : ℕ) = 0 := by
      have hlt : ((i g : ℕ) : ℤ) < N := by exact_mod_cast (i g).2
      have hge : (0 : ℤ) ≤ (i g : ℕ) := Int.natCast_nonneg _
      rcases lt_trichotomy m 0 with hm0 | rfl | hm0
      · nlinarith
      · simpa using h4
      · nlinarith
    exact hχ (by rw [hi g, h5, map_one]; simp)
  · rintro _ ⟨_, ⟨u, hu, rfl⟩, rfl⟩ g h
    have h1 : Circle.exp u = Circle.exp (2 * π * i g / N) := by
      rw [← hi]
      exact mul_left_cancel (a := c) (h.trans (mul_comm _ _))
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h1
    have hiN : ((i g : ℕ) : ℝ) + 1 ≤ N := by exact_mod_cast (i g).2
    have hu' := (lt_div_iff₀ hN).1 hu.2
    have hm' : u * N = 2 * π * i g + m * (2 * π) * N := by
      rw [hm]
      field_simp
    have h2 : ((i g : ℕ) : ℝ) + m * N < 1 := by nlinarith [pi_pos]
    have h3 : (0 : ℝ) < (i g : ℕ) + m * N := by
      nlinarith [pi_pos, mul_pos hu.1 hN]
    have e1 : ((i g : ℕ) : ℤ) + m * N < 1 := by exact_mod_cast h2
    have e2 : (0 : ℤ) < ((i g : ℕ) : ℤ) + m * N := by exact_mod_cast h3
    omega
  · intro θ hθ
    obtain ⟨t, -, ht⟩ := Circle.surjOn_exp_neg_pi_pi (mem_univ (c⁻¹ * θ))
    set k := ⌊t * N / (2 * π)⌋ with hk
    obtain ⟨g, hg⟩ := hbij.2 ⟨(k % N).toNat, by
      have h2 := Int.emod_lt_of_pos k (show (0 : ℤ) < N by exact_mod_cast Fintype.card_pos)
      have : 0 < N := Fintype.card_pos
      show (k % (N : ℤ)).toNat < N
      omega⟩
    have h2 : (((k % N).toNat : ℕ) : ℝ) = ((k % N : ℤ) : ℝ) := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg (Int.emod_nonneg k
        (by exact_mod_cast Fintype.card_pos.ne'))]
    have h3 : ((k % N : ℤ) : ℝ) + N * ((k / N : ℤ) : ℝ) = k := by
      exact_mod_cast Int.emod_add_mul_ediv k N
    have hgk : χ g = Circle.exp (2 * π * k / N) := by
      rw [hi g, hg, Circle.exp_eq_exp]
      refine ⟨-(k / N), ?_⟩
      simp only [h2]
      push_cast
      field_simp
      linear_combination h3
    refine ⟨g, ⟨Circle.exp (t - 2 * π * k / N), ⟨_, ⟨?_, ?_⟩, rfl⟩, ?_⟩⟩
    · have h4 := Int.floor_le (t * N / (2 * π))
      rw [← hk, le_div_iff₀ (by positivity)] at h4
      rcases eq_or_lt_of_le h4 with h5 | h5
      · exfalso
        refine hθ g ?_
        rw [hgk, show 2 * π * k / N = t by field_simp; linarith, ht,
          inv_mul_eq_div, div_mul_cancel]
      · rw [sub_pos, div_lt_iff₀ hN]
        linarith
    · have h4 := Int.lt_floor_add_one (t * N / (2 * π))
      rw [← hk, div_lt_iff₀ (by positivity)] at h4
      rw [sub_lt_iff_lt_add, ← add_div, lt_div_iff₀ hN]
      linarith
    · show c * Circle.exp (t - 2 * π * k / N) = _
      rw [Circle.exp_sub, ht, hgk, div_eq_mul_inv, ← mul_assoc, mul_inv_cancel_left, mul_comm]

namespace Oriented

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] [MulAction G M]
  [ContinuousConstSMul G M] {n k : ℕ} {O : singularChain M n → M → Prop}

/-- **Cutting along levels.**  A map to the circle which transforms by `χ`, with a push of the
neighbourhood of an orbit of levels off them, makes all weighted signatures proportional. -/
theorem card_mul_signatureOn_weighted_of_circleMap (hO : IsOrientation O)
    (hg : ∀ g : G, MapsOrientation ((Homeomorph.smul g : M ≃ₜ M) : C(M, M)) O O)
    (hn : n ≠ 0) (hk : k + k = n) (he : Even k) {w : MonoidAlgebra ℚ G}
    (hu : IsUnit w) (hw : w.mapDomain (·⁻¹) = w) (hχ : Function.Injective χ) (f : C(M, Circle))
    (hf : ∀ g x, f (g • x) = χ g * f x) {c : Circle} {Nc : Set Circle} (hNc : IsOpen Nc)
    (hcNc : ∀ g, χ g * c ∈ Nc) {h : C(M, M)} (hh : h.Homotopic (ContinuousMap.id M))
    (hpush : ∀ x, f x ∈ Nc → ∀ g, f (h x) ≠ χ g * c) :
    (Fintype.card G : ℤ) *
        ((selfPairing hO hk).weighted (cohomologyRep G M k) w).signatureOn ⊤ =
      (MonoidAlgebra.circulantForm w).signatureOn ⊤ *
        (selfPairing hO hk).signatureOn ⊤ := by
  obtain ⟨A, hA, hAdisj, hAne, hAcov⟩ := exists_arc_translates hχ c
  have hmem : ∀ (g : G) (x : M), x ∈ g • (f ⁻¹' A) ↔ (χ g)⁻¹ * f x ∈ A := fun g x => by
    rw [mem_smul_set_iff_inv_smul_mem, mem_preimage, hf, map_inv]
  refine card_mul_signatureOn_weighted_of_translates hO hg hn hk he hu hw (hA.preimage f.continuous)
    (hNc.preimage f.continuous) (fun g hg1 => ?_) ?_ fun b hb hbU => ?_
  · refine disjoint_left.2 fun x hx hx' => hg1 ?_
    rw [hmem] at hx'
    refine hAdisj _ hx' g ?_
    rwa [mul_inv_cancel_left]
  · refine eq_univ_of_forall fun x => ?_
    by_cases hx : ∃ g, f x = χ g * c
    · obtain ⟨g, hg'⟩ := hx
      exact Or.inr (show f x ∈ Nc by rw [hg']; exact hcNc g)
    · obtain ⟨g, hg'⟩ := hAcov (f x) (by simpa using hx)
      exact Or.inl (mem_iUnion.2 ⟨g, (hmem g x).2 hg'⟩)
  · refine mem_coboundariesOn_of_homotopic hb hbU hh fun x hx => ?_
    obtain ⟨g, hg'⟩ := hAcov (f (h x)) (hpush x hx)
    exact mem_iUnion.2 ⟨g, (hmem g _).2 hg'⟩

end Oriented

end FurtherProofs.RationalSurgery.AlgebraicTopology
