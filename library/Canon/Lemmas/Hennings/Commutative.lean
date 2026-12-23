/-
The Hennings algorithm on a knot diagram in a commutative Hopf algebra.
-/
import Canon.Hennings.Bead
import Canon.Hennings.Reading
import Canon.Diagram.SelfWrithe
import Canon.Lemmas.Hennings.Reading
import Canon.Lemmas.Diagram.SelfCrossings
import Canon.Lemmas.Hopf.Drinfeld
import Canon.Lemmas.Hopf.Integral

/-!
# The Hennings algorithm in a commutative Hopf algebra

In a commutative Hopf algebra with a universal R-matrix `∑ j, s j ⊗ t j` whose Drinfeld element
`u` is fixed by the antipode, and with `G = 1`, the scalar that the Hennings algorithm assigns to
a knot diagram does not depend on the order of the beads: every crossing contributes `u` or
`u⁻¹` according to its sign, and the scalar is `λ(u ^ w)` for the writhe `w` of the diagram.

* `Hennings.bracket_knot_of_comm`: the scalar of a code in which every crossing has one
  overpassage and one underpassage.
* `Hennings.IsRotationalGaussCode.bracket_knot_of_comm`: the scalar of a reading of a knot
  diagram.
-/

namespace Hennings

open Real Diagram HopfAlgebra TensorProduct

/-! ### Lists of passages -/

/-- A list of passages in which every crossing has exactly one overpassage and exactly one
underpassage is, up to the order, the list of these passages, one for every crossing and every
kind. -/
theorem exists_coe_eq_map_univ {m : ℕ} {l : List (Fin m × Bool × ℤ)}
    (hl : ∀ (c : Fin m) (o : Bool), l.countP (fun p => p.1 = c ∧ p.2.1 = o) = 1) :
    ∃ h : Fin m × Bool → ℤ, (l : Multiset (Fin m × Bool × ℤ)) =
      (Finset.univ : Finset (Fin m × Bool)).val.map fun q => (q.1, q.2, h q) := by
  classical
  have hex : ∀ q : Fin m × Bool, ∃ a ∈ l, a.1 = q.1 ∧ a.2.1 = q.2 := fun q => by
    have hpos : 0 < l.countP (fun p => decide (p.1 = q.1 ∧ p.2.1 = q.2)) := by
      rw [hl q.1 q.2]
      exact Nat.one_pos
    obtain ⟨a, ha, hq⟩ := List.countP_pos_iff.1 hpos
    exact ⟨a, ha, by simpa using hq⟩
  choose a ha haq using hex
  have huniq : ∀ p ∈ l, p = a (p.1, p.2.1) := by
    intro p hp
    have hlen : (l.filter fun x => decide (x.1 = p.1 ∧ x.2.1 = p.2.1)).length = 1 := by
      rw [← List.countP_eq_length_filter]
      exact hl p.1 p.2.1
    obtain ⟨x, hx⟩ := List.length_eq_one_iff.1 hlen
    have h1 : p ∈ l.filter fun x => decide (x.1 = p.1 ∧ x.2.1 = p.2.1) := by
      simp [hp]
    have h2 : a (p.1, p.2.1) ∈ l.filter fun x => decide (x.1 = p.1 ∧ x.2.1 = p.2.1) := by
      have h3 := haq (p.1, p.2.1)
      simp only [List.mem_filter, decide_eq_true_eq]
      exact ⟨ha _, h3⟩
    rw [hx, List.mem_singleton] at h1 h2
    exact h1.trans h2.symm
  refine ⟨fun q => (a q).2.2, ?_⟩
  have hπ : ((l.map fun p => (p.1, p.2.1) : List (Fin m × Bool)) : Multiset (Fin m × Bool)) =
      Finset.univ.val := by
    refine Multiset.ext.2 fun q => ?_
    rw [Multiset.coe_count, Multiset.count_eq_one_of_mem Finset.univ.nodup (Finset.mem_univ_val q)]
    unfold List.count
    rw [List.countP_map, ← hl q.1 q.2]
    refine List.countP_congr fun p _ => ?_
    simp [Prod.ext_iff]
  have hmap : l = (l.map fun p => (p.1, p.2.1)).map fun q => (q.1, q.2, (a q).2.2) := by
    rw [List.map_map]
    conv_lhs => rw [← List.map_id l]
    refine List.map_congr_left fun p hp => ?_
    have h := huniq p hp
    simp only [Function.comp_apply, id_eq]
    refine Prod.ext rfl (Prod.ext rfl ?_)
    exact congrArg (fun x => x.2.2) h
  conv_lhs => rw [hmap]
  rw [← Multiset.map_coe, hπ]

/-! ### The scalar of a knot diagram -/

section Comm

variable {k : Type*} [Field k] {H : Type*} [CommRing H] [HopfAlgebra k H] {ι : Type*}
  [Fintype ι] {m : ℕ}

/-- With `G = 1` the power `S ^ h` of the antipode is computed from the parity of `h`. -/
theorem antipodePow_one_unit (h : ℤ) (x : H) :
    antipodePow k (1 : Hˣ) h x = if h % 2 = 0 then x else antipode k x := by
  simp [antipodePow]

/-- For a unit `u` of a commutative ring, `u ^ P * (u⁻¹) ^ Q` depends only on `P - Q`. -/
theorem pow_mul_inverse_pow {u : H} (hu : IsUnit u) (P Q : ℕ) (f : ℤ) (hf : f = P - Q) :
    u ^ P * Ring.inverse u ^ Q = u ^ f.toNat * Ring.inverse u ^ (-f).toNat := by
  have h1 : u * Ring.inverse u = 1 := Ring.mul_inverse_cancel u hu
  rcases le_total Q P with hle | hle
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
    have e1 : f.toNat = d := by omega
    have e2 : (-f).toNat = 0 := by omega
    rw [e1, e2, pow_zero, mul_one, pow_add, mul_right_comm, ← mul_pow, h1, one_pow, one_mul]
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
    have e1 : f.toNat = 0 := by omega
    have e2 : (-f).toNat = d := by omega
    rw [e1, e2, pow_zero, one_mul, pow_add, ← mul_assoc, ← mul_pow, h1, one_pow, one_mul]

variable (s t : ι → H)

/-- The two beads of a crossing, summed over its index: in a commutative Hopf algebra with a
universal R-matrix `∑ j, s j ⊗ t j` whose Drinfeld element `u` is fixed by the antipode, and with
`G = 1`, they give `u` or `u⁻¹`, according to the type of the crossing and the parity of the
half-turns of its two passages. -/
theorem sum_bead_mul_bead (hR : Hopf.IsUniversalRMatrix k (∑ j, s j ⊗ₜ[k] t j))
    (hSu : antipode k (Hopf.drinfeldElement k (∑ j, s j ⊗ₜ[k] t j)) =
      Hopf.drinfeldElement k (∑ j, s j ⊗ₜ[k] t j))
    (pos : Fin m → Bool) (c : Fin m) (h₁ h₂ : ℤ) :
    ∑ j, bead k (1 : Hˣ) s t pos (fun _ => j) (c, true, h₁) *
        bead k (1 : Hˣ) s t pos (fun _ => j) (c, false, h₂) =
      if (Even (h₁ + h₂) ↔ pos c = true) then Hopf.drinfeldElement k (∑ j, s j ⊗ₜ[k] t j)
      else Ring.inverse (Hopf.drinfeldElement k (∑ j, s j ⊗ₜ[k] t j)) := by
  have hSS : ∀ x : H, antipode k (antipode k x) = x := Hopf.isInvolutory_of_comm (R := k)
  have hmul : ∀ x y : H, antipode k (x * y) = antipode k x * antipode k y := fun x y => by
    rw [HopfAlgebra.antipode_mul_antidistrib, mul_comm]
  have hu : Hopf.drinfeldElement k (∑ j, s j ⊗ₜ[k] t j) = ∑ j, antipode k (t j) * s j := by
    simp [Hopf.drinfeldElement, map_sum]
  have hinv : Ring.inverse (Hopf.drinfeldElement k (∑ j, s j ⊗ₜ[k] t j)) = ∑ j, t j * s j := by
    rw [hR.inverse_drinfeldElement, map_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [Hopf.drinfeldInvMap_tmul, hSS]
  have h01 : ∑ j, t j * antipode k (s j) = Hopf.drinfeldElement k (∑ j, s j ⊗ₜ[k] t j) := by
    conv_rhs => rw [← hSu, hu, map_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [hmul, hSS]
  have hSinv : antipode k (Ring.inverse (Hopf.drinfeldElement k (∑ j, s j ⊗ₜ[k] t j))) =
      Ring.inverse (Hopf.drinfeldElement k (∑ j, s j ⊗ₜ[k] t j)) := by
    have h1 := Ring.inverse_mul_cancel _ hR.isUnit_drinfeldElement
    have h2 := congrArg (antipode k) h1
    rw [hmul, hSu, HopfAlgebra.antipode_one] at h2
    calc antipode k (Ring.inverse (Hopf.drinfeldElement k (∑ j, s j ⊗ₜ[k] t j)))
        = antipode k (Ring.inverse (Hopf.drinfeldElement k (∑ j, s j ⊗ₜ[k] t j))) *
            (Hopf.drinfeldElement k (∑ j, s j ⊗ₜ[k] t j) *
              Ring.inverse (Hopf.drinfeldElement k (∑ j, s j ⊗ₜ[k] t j))) := by
          rw [Ring.mul_inverse_cancel _ hR.isUnit_drinfeldElement, mul_one]
      _ = Ring.inverse (Hopf.drinfeldElement k (∑ j, s j ⊗ₜ[k] t j)) := by
          rw [← mul_assoc, h2, one_mul]
  have h11 : ∑ j, antipode k (t j) * antipode k (s j) =
      Ring.inverse (Hopf.drinfeldElement k (∑ j, s j ⊗ₜ[k] t j)) := by
    conv_rhs => rw [← hSinv, hinv, map_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [hmul]
  rcases Int.emod_two_eq_zero_or_one h₁ with e1 | e1 <;>
    rcases Int.emod_two_eq_zero_or_one h₂ with e2 | e2 <;>
    cases hp : pos c
  · have he : Even (h₁ + h₂) := by rw [Int.even_iff]; omega
    simp [bead, antipodePow_one_unit, e1, e2, hp, he, hinv]
  · have he : Even (h₁ + h₂) := by rw [Int.even_iff]; omega
    simp [bead, antipodePow_one_unit, e1, e2, hp, he, h01]
  · have he : ¬ Even (h₁ + h₂) := by rw [Int.even_iff]; omega
    simp [bead, antipodePow_one_unit, e1, e2, hp, he, h01]
  · have he : ¬ Even (h₁ + h₂) := by rw [Int.even_iff]; omega
    simp [bead, antipodePow_one_unit, e1, e2, hp, he, hSS, hinv]
  · have he : ¬ Even (h₁ + h₂) := by rw [Int.even_iff]; omega
    simp [bead, antipodePow_one_unit, e1, e2, hp, he, hu]
  · have he : ¬ Even (h₁ + h₂) := by rw [Int.even_iff]; omega
    simp [bead, antipodePow_one_unit, e1, e2, hp, he, h11]
  · have he : Even (h₁ + h₂) := by rw [Int.even_iff]; omega
    simp [bead, antipodePow_one_unit, e1, e2, hp, he, h11]
  · have he : Even (h₁ + h₂) := by rw [Int.even_iff]; omega
    simp [bead, antipodePow_one_unit, e1, e2, hp, he, hSS, hu]

/-- The scalar of the code of a knot diagram in a commutative Hopf algebra with a universal
R-matrix `∑ j, s j ⊗ t j` whose Drinfeld element `u` is fixed by the antipode, and with `G = 1`:
if every crossing has exactly one overpassage and one underpassage, and `ε c` tells the sign of
the crossing `c` as a reading does, the scalar is `λ` of the product of `u` over the positive
crossings and of `u⁻¹` over the negative ones. -/
theorem bracket_knot_of_comm (lam : H →ₗ[k] k)
    (hR : Hopf.IsUniversalRMatrix k (∑ j, s j ⊗ₜ[k] t j))
    (hSu : antipode k (Hopf.drinfeldElement k (∑ j, s j ⊗ₜ[k] t j)) =
      Hopf.drinfeldElement k (∑ j, s j ⊗ₜ[k] t j))
    (pos : Fin m → Bool) (W : Fin 1 → ℤ) (code : Fin 1 → List (Fin m × Bool × ℤ))
    (hcode : ∀ (c : Fin m) (o : Bool), (code 0).countP (fun p => p.1 = c ∧ p.2.1 = o) = 1)
    (ε : Fin m → Prop) [DecidablePred ε]
    (hpos : ∀ c, pos c = true ↔
      (ε c ↔ Even (((code 0).filter fun p => p.1 = c).map fun p => p.2.2).sum)) :
    bracket lam (1 : Hˣ) s t pos W code =
      lam (∏ c, if ε c then Hopf.drinfeldElement k (∑ j, s j ⊗ₜ[k] t j)
        else Ring.inverse (Hopf.drinfeldElement k (∑ j, s j ⊗ₜ[k] t j))) := by
  classical
  obtain ⟨h, hl⟩ := exists_coe_eq_map_univ hcode
  have hword : ∀ f : Fin m → ι, word k (1 : Hˣ) s t pos f (code 0) =
      ∏ c, bead k (1 : Hˣ) s t pos (fun _ => f c) (c, true, h (c, true)) *
        bead k (1 : Hˣ) s t pos (fun _ => f c) (c, false, h (c, false)) := by
    intro f
    rw [word, List.map_reverse, List.prod_reverse, ← Multiset.prod_coe, ← Multiset.map_coe, hl,
      Multiset.map_map, ← Finset.prod_eq_multiset_prod, Fintype.prod_prod_type]
    exact Finset.prod_congr rfl fun c _ => by rw [Fintype.prod_bool]; rfl
  have hsum : ∀ c, (((code 0).filter fun p => p.1 = c).map fun p => p.2.2).sum =
      h (c, true) + h (c, false) := by
    intro c
    rw [← Multiset.sum_coe, ← Multiset.map_coe, ← Multiset.filter_coe, hl, Multiset.filter_map,
      Multiset.map_map, ← Finset.filter_val, ← Finset.sum_eq_multiset_sum, Finset.sum_filter,
      Fintype.sum_prod_type]
    simp
  unfold bracket
  simp only [Fin.prod_univ_one, one_zpow, Units.val_one, one_mul, hword]
  rw [← map_sum]
  congr 1
  rw [← Fintype.piFinset_univ, ← Finset.prod_univ_sum
    (f := fun c j => bead k (1 : Hˣ) s t pos (fun _ => j) (c, true, h (c, true)) *
      bead k (1 : Hˣ) s t pos (fun _ => j) (c, false, h (c, false)))]
  refine Finset.prod_congr rfl fun c _ => ?_
  rw [sum_bead_mul_bead s t hR hSu]
  have h1 := hpos c
  rw [hsum c] at h1
  by_cases he : ε c
  · rw [if_pos he, if_pos]
    constructor
    · exact fun hE => h1.2 ⟨fun _ => hE, fun _ => he⟩
    · exact fun hP => (h1.1 hP).1 he
  · rw [if_neg he, if_neg]
    intro hiff
    by_cases hE : Even (h (c, true) + h (c, false))
    · exact he ((h1.1 (hiff.1 hE)).2 hE)
    · exact hE (hiff.2 (h1.2 ⟨fun h' => absurd h' he, fun h' => absurd h' hE⟩))

/-- The scalar of a reading of a knot diagram in a commutative Hopf algebra with a universal
R-matrix `∑ j, s j ⊗ t j` whose Drinfeld element `u` is fixed by the antipode, and with `G = 1`:
it is `λ(u ^ w)` for the writhe `w` of the diagram, whatever the base point and the order of the
passages. -/
theorem IsRotationalGaussCode.bracket_knot_of_comm {D : PlaneDiagram 1} {b : Fin 1 → ℝ}
    {pos : Fin m → Bool} {W : Fin 1 → ℤ} {code : Fin 1 → List (Fin m × Bool × ℤ)}
    (hread : IsRotationalGaussCode D b pos W code) (lam : H →ₗ[k] k)
    (hR : Hopf.IsUniversalRMatrix k (∑ j, s j ⊗ₜ[k] t j))
    (hSu : antipode k (Hopf.drinfeldElement k (∑ j, s j ⊗ₜ[k] t j)) =
      Hopf.drinfeldElement k (∑ j, s j ⊗ₜ[k] t j)) :
    bracket lam (1 : Hˣ) s t pos W code =
      lam (Hopf.drinfeldElement k (∑ j, s j ⊗ₜ[k] t j) ^ (D.selfWrithe 0).toNat *
        Ring.inverse (Hopf.drinfeldElement k (∑ j, s j ⊗ₜ[k] t j)) ^
          (-D.selfWrithe 0).toNat) := by
  classical
  obtain ⟨θ, pt, par, -, hinj, hrange, hpar, hpos⟩ := hread
  have hcode : ∀ (c : Fin m) (o : Bool),
      (code 0).countP (fun p => p.1 = c ∧ p.2.1 = o) = 1 := fun c o => by
    simpa using sum_countP_passages hinj hrange hpar c o
  rw [Hennings.bracket_knot_of_comm s t lam hR hSu pos W code hcode
    (fun c => D.localWrithe (pt c) = 1) fun c => by simpa using hpos c]
  congr 1
  have hw : D.selfWrithe 0 = ∑ c, D.localWrithe (pt c) := by
    rw [PlaneDiagram.selfWrithe, D.setOf_self_double_eq_crossings, ← hrange,
      finsum_mem_range hinj, finsum_eq_sum_of_fintype]
  have hpm : ∀ c, ¬ D.localWrithe (pt c) = 1 → D.localWrithe (pt c) = -1 := fun c hc =>
    (D.localWrithe_eq_one_or_neg_one (hrange ▸ Set.mem_range_self c)).resolve_left hc
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const]
  refine pow_mul_inverse_pow hR.isUnit_drinfeldElement _ _ _ ?_
  rw [hw, ← Finset.sum_filter_add_sum_filter_not Finset.univ fun c => D.localWrithe (pt c) = 1,
    Finset.sum_congr rfl fun c hc => (Finset.mem_filter.1 hc).2,
    Finset.sum_congr rfl fun c hc => hpm c (Finset.mem_filter.1 hc).2]
  simp
  ring

end Comm

end Hennings
