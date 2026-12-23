/-
Induction on the level of a rescaled triangular family in a lattice with an integral pairing.
-/
import Canon.Lemmas.GilmerMasbaum.TriangularPairing
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# The lattice of a levelled triangular family

The indices of a basis `e` have levels and a family `G` is unitriangular in `e` within each level.
A lattice `L` has an integral diagonal pairing, holds for each index a vector whose part at and
above its level is `h ^ (-k t) • G t`, and for odd levels this rescaled vector pairs into multiples
of `h` with what has no part below the level.  If the exponents `k t`, `k t + deg t % 2` fill the
discriminant of each level, the rescaled family is a basis of `L` over the ring: the induction on
the level of Gilmer and Masbaum.

## Main results

* `GilmerMasbaum.exists_basis_of_levels`;
* `GilmerMasbaum.exists_eq_mul_of_double`: the square of an odd level in the doubled space.
-/

open Finset Module

namespace GilmerMasbaum

variable {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V] [Fintype ι]

/-- **The induction on the level.** -/
theorem exists_basis_of_levels (O : Subring K) {h : K} (hh : h ≠ 0) (Φ : V →ₗ[K] V →ₗ[K] K)
    (e : Basis ι K V) [DecidableEq ι] {w : ι → K}
    (hdiag : ∀ i j, Φ (e i) (e j) = if i = j then w i else 0) (deg r k : ι → ℕ) {G : ι → V}
    (htri : ∀ t, G t - e t ∈ Submodule.span K (e '' {u | deg u = deg t ∧ r u < r t}))
    {N : ℕ} (hsum : ∀ C, ∑ t ∈ univ.filter (fun t => deg t = C), (2 * k t + deg t % 2) =
      N * (univ.filter fun t => deg t = C).card)
    (hw : ∀ t, ∃ u : Oˣ, w t = h ^ N * ((u : O) : K)) (L : Submodule O V)
    (hΦ : ∀ x ∈ L, ∀ y ∈ L, Φ x y ∈ O)
    (hT : ∀ t, ∃ T ∈ L, T - (h ^ k t)⁻¹ • G t ∈ Submodule.span K (e '' {u | deg u < deg t}))
    (hodd : ∀ t, deg t % 2 = 1 → (h ^ k t)⁻¹ • G t ∈ L → ∀ x ∈ L,
      (∀ u, deg u < deg t → e.repr x u = 0) → ∃ o ∈ O, Φ x ((h ^ k t)⁻¹ • G t) = h * o) :
    ∃ b : Basis ι K V, (∀ t, b t = (h ^ k t)⁻¹ • G t) ∧
      Submodule.span O (Set.range b) = L := by
  classical
  set b : ι → V := fun t => (h ^ k t)⁻¹ • G t with hbdef
  have hGlevel : ∀ t v, deg v ≠ deg t → e.repr (G t) v = 0 := fun t v hv => by
    rw [← add_sub_cancel (e t) (G t), map_add, Finsupp.add_apply, e.repr_self,
      Finsupp.single_eq_of_ne fun (e' : v = t) => hv (congrArg deg e'), zero_add]
    by_contra hne
    exact hv (e.repr_support_subset_of_mem_span _ (htri t) (Finsupp.mem_support_iff.2 hne)).1
  have hblevel : ∀ t v, deg v ≠ deg t → e.repr (b t) v = 0 := fun t v hv => by
    simp [hbdef, hGlevel t v hv]
  have hlow : ∀ C, ∀ y ∈ Submodule.span O (b '' {t | deg t < C}), ∀ v, C ≤ deg v →
      e.repr y v = 0 := fun C y hy v hv => by
    induction hy using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨t, ht, rfl⟩ := hz
      exact hblevel t v (by have : deg t < C := ht; omega)
    | zero => simp
    | add z z' _ _ hz hz' => simp [hz, hz']
    | smul c z _ hz => simp [Subring.smul_def, hz]
  have main : ∀ C, (∀ t, deg t < C → b t ∈ L) ∧
      ∀ x ∈ L, ∃ y ∈ Submodule.span O (b '' {t | deg t < C}),
        ∀ v, deg v < C → e.repr (x - y) v = 0 := by
    intro C
    induction C with
    | zero =>
      exact ⟨fun t ht => absurd ht (by omega),
        fun x _ => ⟨0, zero_mem _, fun v hv => absurd hv (by omega)⟩⟩
    | succ C ih =>
      obtain ⟨ihL, ihc⟩ := ih
      have hle : Submodule.span O (b '' {t | deg t < C}) ≤ L :=
        Submodule.span_le.2 (Set.image_subset_iff.2 ihL)
      -- the vectors of the level
      have hbC : ∀ t, deg t = C → b t ∈ L := fun t ht => by
        obtain ⟨T, hTL, hTt⟩ := hT t
        obtain ⟨y, hy, hyc⟩ := ihc T hTL
        have hTy : b t = T - y := by
          refine e.repr.injective (Finsupp.ext fun v => ?_)
          by_cases hv : deg v < C
          · rw [hblevel t v (by omega), hyc v hv]
          · have h0 : e.repr (T - b t) v = 0 := by
              by_contra hne
              exact hv (ht ▸
                (e.repr_support_subset_of_mem_span _ hTt (Finsupp.mem_support_iff.2 hne) :))
            rw [map_sub, Finsupp.sub_apply, sub_eq_zero] at h0
            rw [map_sub, Finsupp.sub_apply, hlow C y hy v (by omega), sub_zero, h0]
        rw [hTy]
        exact sub_mem hTL (hle hy)
      refine ⟨fun t ht => (Nat.lt_succ_iff_lt_or_eq.1 ht).elim (ihL t) (hbC t), fun x hx => ?_⟩
      obtain ⟨y, hy, hyc⟩ := ihc x hx
      -- what is left has no part below the level
      set s := univ.filter fun t => deg t = C with hsdef
      have hs : ∀ {t}, t ∈ s → deg t = C := fun ht => (mem_filter.1 ht).2
      set L' : Set V := {z | z ∈ L ∧ ∀ v, deg v < C → e.repr z v = 0} with hL'
      obtain ⟨c, hcO, hc⟩ := exists_coord_mem_of_triangular_pairing O hh Φ e hdiag s r
        (g := G) (k := k) (k' := fun t => k t + deg t % 2) (L := L')
        (fun t ht => Submodule.span_mono (Set.image_mono fun u (hu : deg u = deg t ∧ r u < r t) =>
          show u ∈ s ∧ r u < r t from ⟨mem_filter.2 ⟨mem_univ u, hu.1.trans (hs ht)⟩, hu.2⟩)
            (htri t))
        (by rw [← hsum C]; exact sum_congr rfl fun t _ => by ring) (fun t _ => hw t)
        (fun t ht => ⟨hbC t (hs ht), fun v hv => hblevel t v (by rw [hs ht]; omega)⟩)
        (fun z hz t ht => by
          have hne : h ^ k t ≠ 0 := pow_ne_zero _ hh
          obtain h2 | h2 := Nat.mod_two_eq_zero_or_one (deg t)
          · refine ⟨_, hΦ z hz.1 _ (hbC t (hs ht)), ?_⟩
            rw [h2, add_zero, map_smul, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hne, one_mul]
          · obtain ⟨o, ho, hoe⟩ :=
              hodd t h2 (hbC t (hs ht)) z hz.1 fun u hu => hz.2 u (hs ht ▸ hu)
            refine ⟨o, ho, ?_⟩
            rw [h2, pow_succ, mul_assoc, ← hoe, map_smul, smul_eq_mul, ← mul_assoc,
              mul_inv_cancel₀ hne, one_mul])
        (x := x - y) ⟨sub_mem hx (hle hy), hyc⟩
      refine ⟨y + ∑ t ∈ s, c t • b t, add_mem
        (Submodule.span_mono (Set.image_mono fun t (ht : deg t < C) => ht.trans C.lt_succ_self) hy)
        (Submodule.sum_mem _ fun t ht => Submodule.smul_mem _ (⟨c t, hcO t⟩ : O)
          (Submodule.subset_span ⟨t, Nat.lt_succ_of_le (hs ht).le, rfl⟩)), fun v hv => ?_⟩
      rw [← sub_sub, map_sub, Finsupp.sub_apply]
      rcases Nat.lt_succ_iff_lt_or_eq.1 hv with hv | hv
      · rw [hyc v hv, map_sum, Finsupp.finsetSum_apply,
          sum_eq_zero fun t ht => by
            rw [map_smul, Finsupp.smul_apply, hblevel t v (by rw [hs ht]; omega), smul_zero],
          sub_zero]
      · rw [hc v (mem_filter.2 ⟨mem_univ v, hv⟩), sub_self]
  -- the family spans
  have hspan : ⊤ ≤ Submodule.span K (Set.range b) := by
    rw [← e.span_eq, Submodule.span_le]
    rintro _ ⟨t, rfl⟩
    induction hr : r t using Nat.strong_induction_on generalizing t with
    | _ n ih =>
      have hG : G t ∈ Submodule.span K (Set.range b) := by
        rw [← one_smul K (G t), ← mul_inv_cancel₀ (pow_ne_zero (k t) hh), mul_smul]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨t, rfl⟩)
      rw [SetLike.mem_coe, ← sub_sub_cancel (G t) (e t)]
      refine sub_mem hG ((Submodule.span_le.2 ?_) (htri t))
      rintro _ ⟨u, hu, rfl⟩
      exact ih (r u) (hr ▸ hu.2) u rfl
  have : FiniteDimensional K V := Module.Finite.of_basis e
  have hli : LinearIndependent K b :=
    linearIndependent_of_top_le_span_of_card_eq_finrank hspan
      (finrank_eq_card_basis e).symm
  refine ⟨Basis.mk hli hspan, fun t => Basis.mk_apply hli hspan t, ?_⟩
  rw [Basis.coe_mk]
  obtain ⟨hbL, hcoord⟩ := main (univ.sup deg + 1)
  refine le_antisymm (Submodule.span_le.2 (Set.range_subset_iff.2 fun t =>
    hbL t (Nat.lt_succ_of_le (le_sup (mem_univ t))))) fun x hx => ?_
  obtain ⟨y, hy, hyc⟩ := hcoord x hx
  have hxy : x = y := sub_eq_zero.1 (e.repr.injective (Finsupp.ext fun v => by
    rw [hyc v (Nat.lt_succ_of_le (le_sup (mem_univ v))), map_zero, Finsupp.zero_apply]))
  exact hxy ▸ Submodule.span_mono (Set.image_subset_range _ _) hy

/-- **Doubling.**  A vector `B` of the lattice, twice over, is `h` times the top part of a
lattice vector of the doubled space; so its pairing with a lattice vector without lower part has a
square that is a multiple of `h`. -/
theorem exists_eq_mul_of_double {V' ι' : Type*} [AddCommGroup V'] [Module K V'] (O : Subring K)
    {h : K} (hh : h ≠ 0) (Φ : V →ₗ[K] V →ₗ[K] K) (e : Basis ι K V) (deg : ι → ℕ)
    (Φ' : V' →ₗ[K] V' →ₗ[K] K) (e' : Basis ι' K V') (deg' : ι' → ℕ)
    (hdiag' : ∀ u v, u ≠ v → Φ' (e' u) (e' v) = 0) (J : V →ₗ[K] V →ₗ[K] V') (pair : ι → ι → ι')
    (hJ : ∀ i j, J (e i) (e j) = e' (pair i j))
    (hdeg : ∀ i j, deg' (pair i j) = deg i + deg j)
    (hmul : ∀ i j i' j', Φ' (e' (pair i j)) (e' (pair i' j')) =
      Φ (e i) (e i') * Φ (e j) (e j'))
    (L : Submodule O V) (L' : Submodule O V') (hΦ : ∀ x ∈ L, ∀ y ∈ L, Φ x y ∈ O)
    (hΦ' : ∀ x ∈ L', ∀ y ∈ L', Φ' x y ∈ O) (hJL : ∀ x ∈ L, ∀ y ∈ L, J x y ∈ L')
    (hsq : ∀ D ∈ O, ∀ o ∈ O, D * D = h * o → ∃ o' ∈ O, D = h * o') {C : ℕ} {B : V} (hB : B ∈ L)
    {T : V'} (hTL : T ∈ L')
    (hT : T - h⁻¹ • J B B ∈ Submodule.span K (e' '' {u | deg' u < C + C})) {x : V} (hx : x ∈ L)
    (hx0 : ∀ u, deg u < C → e.repr x u = 0) : ∃ o ∈ O, Φ x B = h * o := by
  classical
  have hbasis : ∀ i j c d, Φ' (e' (pair i j)) (J c d) = Φ (e i) c * Φ (e j) d := fun i j c d => by
    rw [← e.sum_repr c, ← e.sum_repr d]
    simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, hJ, hmul,
      smul_eq_mul, mul_sum, sum_mul]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  have hJJ : ∀ a b c d, Φ' (J a b) (J c d) = Φ a c * Φ b d := fun a b c d => by
    rw [← e.sum_repr a, ← e.sum_repr b]
    simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, hJ, hbasis,
      smul_eq_mul, mul_sum, sum_mul]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  have hlower : Φ' (J x x) (T - h⁻¹ • J B B) = 0 := by
    refine LinearMap.mem_ker.1 ((Submodule.span_le (p := LinearMap.ker (Φ' (J x x)))).2 ?_ hT)
    rintro _ ⟨u, hu, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, ← e.sum_repr x]
    simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, hJ, smul_eq_mul]
    refine sum_eq_zero fun i _ => ?_
    by_cases hi : e.repr x i = 0
    · simp [hi]
    rw [sum_eq_zero fun j _ => ?_, mul_zero]
    by_cases hj : e.repr x j = 0
    · rw [hj, zero_mul]
    rw [hdiag' _ _ ?_, mul_zero]
    rintro rfl
    have hu' : deg' (pair _ _) < C + C := hu
    have h₁ := not_lt.1 fun hlt => hi (hx0 _ hlt)
    have h₂ := not_lt.1 fun hlt => hj (hx0 _ hlt)
    rw [hdeg] at hu'
    omega
  refine hsq _ (hΦ x hx B hB) _ (hΦ' _ (hJL x hx x hx) T hTL) ?_
  rw [map_sub, sub_eq_zero, map_smul, hJJ, smul_eq_mul] at hlower
  rw [hlower, ← mul_assoc, mul_inv_cancel₀ hh, one_mul]

end GilmerMasbaum
