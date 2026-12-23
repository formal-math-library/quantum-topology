/-
The effect of an automorphism trivial modulo a late lower central term on a product of commutators.
-/
import Canon.Lemmas.Braid.GammaGroup.LowerCentral
import Canon.Lemmas.GroupTheory.JohnsonDisplacement

/-!
# The Johnson displacement and products of commutators

Let `Q` be a group whose term `k + 2` of the lower central series vanishes, `k ≥ 1`, and `θ` an
endomorphism of `Q` that moves every element by an element of the term `k`.  On a product of
commutators `∏ ⁅a, b⁆` the effect of `θ` is multiplication by the product of the central elements
`⁅θ a * a⁻¹, b⁆ * ⁅a, θ b * b⁻¹⁆`.  If `θ` fixes such a product, that product of brackets is
trivial: the Johnson homomorphism takes values in the kernel of the bracket.

## Main results

* `Subgroup.commutatorElement_mul_mul_eq`: one commutator.
* `MonoidHom.map_prod_commutator`: a product of commutators.
* `MonoidHom.prod_bracket_eq_one_of_map_eq`: the bracket of the displacement vanishes.
-/

open scoped commutatorElement

variable {Q : Type*} [Group Q] {k : ℕ}

/-- The value of one commutator after displacing both entries by elements of the term `k`. -/
theorem Subgroup.commutatorElement_mul_mul_eq (hk : 1 ≤ k)
    (hQ : (⊤ : Subgroup Q).lowerCentralSeries (k + 2) = ⊥) {u v : Q}
    (hu : u ∈ (⊤ : Subgroup Q).lowerCentralSeries k)
    (hv : v ∈ (⊤ : Subgroup Q).lowerCentralSeries k) (a b : Q) :
    ⁅u * a, v * b⁆ = ⁅a, b⁆ * (⁅u, b⁆ * ⁅a, v⁆) := by
  have htop : ∀ g : Q, g ∈ (⊤ : Subgroup Q).lowerCentralSeries 0 := Subgroup.mem_top
  have h0 : ∀ {x y : Q} {i j : ℕ}, x ∈ (⊤ : Subgroup Q).lowerCentralSeries i →
      y ∈ (⊤ : Subgroup Q).lowerCentralSeries j → k + 1 ≤ i + j → ⁅x, y⁆ = 1 := by
    intro x y i j hx hy hij
    have h := Subgroup.lowerCentralSeries_antitone _ (show k + 2 ≤ i + j + 1 by omega)
      (Subgroup.commutator_lowerCentralSeries_le (⊤ : Subgroup Q) i j
        (Subgroup.commutator_mem_commutator hx hy))
    rwa [hQ, Subgroup.mem_bot] at h
  have hc : ∀ {x : Q}, x ∈ (⊤ : Subgroup Q).lowerCentralSeries (k + 1) → ∀ g, x * g = g * x :=
    fun hx g => (Subgroup.mem_center_iff.1
      (Subgroup.lowerCentralSeries_le_center_of_succ_eq_bot hQ hx) g).symm
  have hub : ⁅u, b⁆ ∈ (⊤ : Subgroup Q).lowerCentralSeries (k + 1) :=
    Subgroup.commutator_mem_commutator hu (Subgroup.mem_top b)
  have hav : ⁅a, v⁆ ∈ (⊤ : Subgroup Q).lowerCentralSeries (k + 1) := by
    rw [← commutatorElement_inv]
    exact inv_mem (Subgroup.commutator_mem_commutator hv (Subgroup.mem_top a))
  have e1 : ∀ x y z : Q, ⁅x * y, z⁆ = x * ⁅y, z⁆ * x⁻¹ * ⁅x, z⁆ := fun x y z => by
    simp only [commutatorElement_def]; group
  have e2 : ∀ x y z : Q, ⁅x, y * z⁆ = ⁅x, y⁆ * (y * ⁅x, z⁆ * y⁻¹) := fun x y z => by
    simp only [commutatorElement_def]; group
  have hab : ⁅a, b⁆ ∈ (⊤ : Subgroup Q).lowerCentralSeries 1 :=
    Subgroup.commutator_mem_commutator (htop a) (Subgroup.mem_top b)
  have fix : ∀ {x y : Q}, ⁅x, y⁆ = 1 → x * y * x⁻¹ = y := fun h => by
    rw [commutatorElement_eq_one_iff_mul_comm.1 h, mul_inv_cancel_right]
  have hua : ⁅u * a, b⁆ = ⁅a, b⁆ * ⁅u, b⁆ := by
    rw [e1, fix (h0 hu hab le_rfl)]
  have hav' : ⁅u * a, v⁆ = ⁅a, v⁆ := by
    rw [e1, fix (h0 hu hav (by omega)), h0 hu hv (by omega), mul_one]
  rw [e2, hua, hav', fix (h0 hv (mul_mem hab
    (Subgroup.lowerCentralSeries_antitone _ (by omega : 1 ≤ k + 1) hub)) le_rfl), hc hav, mul_assoc]

/-- A homomorphism that moves every element by an element of the term `k` multiplies a product
of commutators by the product of the corresponding brackets, which are central. -/
theorem MonoidHom.map_prod_commutator (hk : 1 ≤ k)
    (hQ : (⊤ : Subgroup Q).lowerCentralSeries (k + 2) = ⊥) (θ : Q →* Q)
    (hθ : ∀ x, θ x * x⁻¹ ∈ (⊤ : Subgroup Q).lowerCentralSeries k) (l : List (Q × Q)) :
    θ (l.map fun p => ⁅p.1, p.2⁆).prod = (l.map fun p => ⁅p.1, p.2⁆).prod *
      (l.map fun p => ⁅θ p.1 * p.1⁻¹, p.2⁆ * ⁅p.1, θ p.2 * p.2⁻¹⁆).prod := by
  induction l with
  | nil => simp
  | cons p l ih =>
    simp only [List.map_cons, List.prod_cons, map_mul, map_commutatorElement, ih]
    have h := Subgroup.commutatorElement_mul_mul_eq hk hQ (hθ p.1) (hθ p.2) p.1 p.2
    rw [inv_mul_cancel_right, inv_mul_cancel_right] at h
    have hmem : ⁅θ p.1 * p.1⁻¹, p.2⁆ * ⁅p.1, θ p.2 * p.2⁻¹⁆ ∈ Subgroup.center Q := by
      refine Subgroup.lowerCentralSeries_le_center_of_succ_eq_bot hQ (mul_mem ?_ ?_)
      · exact Subgroup.commutator_mem_commutator (hθ p.1) (Subgroup.mem_top _)
      · rw [← commutatorElement_inv]
        exact inv_mem (Subgroup.commutator_mem_commutator (hθ p.2) (Subgroup.mem_top _))
    have hcomm := Subgroup.mem_center_iff.1 hmem (l.map fun p => ⁅p.1, p.2⁆).prod
    rw [h, mul_assoc ⁅p.1, p.2⁆, ← mul_assoc _ (l.map fun p => ⁅p.1, p.2⁆).prod, ← hcomm]
    simp only [mul_assoc]

/-- If the endomorphism fixes the product of commutators, the bracket of its displacement
vanishes. -/
theorem MonoidHom.prod_bracket_eq_one_of_map_eq (hk : 1 ≤ k)
    (hQ : (⊤ : Subgroup Q).lowerCentralSeries (k + 2) = ⊥) (θ : Q →* Q)
    (hθ : ∀ x, θ x * x⁻¹ ∈ (⊤ : Subgroup Q).lowerCentralSeries k) (l : List (Q × Q))
    (hl : θ (l.map fun p => ⁅p.1, p.2⁆).prod = (l.map fun p => ⁅p.1, p.2⁆).prod) :
    (l.map fun p => ⁅θ p.1 * p.1⁻¹, p.2⁆ * ⁅p.1, θ p.2 * p.2⁻¹⁆).prod = 1 :=
  mul_eq_left.1 ((θ.map_prod_commutator hk hQ hθ l).symm.trans hl)
