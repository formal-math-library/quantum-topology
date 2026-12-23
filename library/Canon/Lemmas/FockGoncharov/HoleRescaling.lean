import Canon.FockGoncharov.Atlas
import Canon.Lemmas.FockGoncharov.PositiveAtlas
import Canon.Lemmas.FockGoncharov.PositiveValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# The rescaling of the decorations at holes

After the decorations at the holes of a set have been rescaled by their horocycle lengths, the
horocycle lengths of these holes are inverted and those of the other holes are unchanged. So two
rescalings amount to the rescaling at the holes of exactly one of the two sets, and a rescaling
undoes itself. In the field of rational functions in the coordinates of a graph the rescaled
coordinates are therefore algebraically independent, and a homomorphism of fields commutes with
the rescaling.
-/

namespace FockGoncharov

open TrivalentRibbonGraph

section Corners

variable {E : Type*} (Γ : TrivalentRibbonGraph E)

/-- The other end of the other end of an edge end is the edge end itself. -/
theorem otherEnd_otherEnd_eq (d : E × Bool) : otherEnd (otherEnd d) = d := by
  obtain ⟨e, b⟩ := d
  cases b <;> rfl

/-- An oriented edge and the left turn after it have the same hole on the left. -/
theorem hole_left_eq (d : E × Bool) : Γ.hole (Γ.left d) = Γ.hole d :=
  Quotient.sound (Equiv.Perm.sameCycle_apply_left.2 (Equiv.Perm.SameCycle.refl _ _))

/-- The hole between the arriving end of an oriented edge and the end that follows it
counterclockwise is the hole on the right of the oriented edge. -/
theorem hole_otherEnd_right (d : E × Bool) :
    Γ.hole (otherEnd (Γ.right d)) = Γ.hole (otherEnd d) := by
  have h : Γ.left (otherEnd (Γ.right d)) = otherEnd d := by
    simp [TrivalentRibbonGraph.left, TrivalentRibbonGraph.right, otherEnd_otherEnd_eq]
  rw [← h, hole_left_eq]

/-- The hole opposite to the arriving end of an oriented edge, between the two other ends at
that vertex. -/
theorem hole_otherEnd_left (d : E × Bool) :
    Γ.hole (otherEnd (Γ.left d)) = Γ.hole (Γ.right d) := by
  have h : Γ.left (otherEnd (Γ.left d)) = Γ.right d := by
    simp only [TrivalentRibbonGraph.left, TrivalentRibbonGraph.right, Equiv.Perm.coe_mul,
      Function.comp_apply, otherEnd_otherEnd_eq]
    rw [Equiv.Perm.inv_eq_iff_eq]
    conv_lhs => rw [← Γ.rot_rot_rot (otherEnd d)]
    simp
  rw [← h, hole_left_eq]

end Corners

section Holes

variable {E : Type*} [Fintype E] [DecidableEq E] (Γ : TrivalentRibbonGraph E)

variable {K : Type*} [Field K]

/-- The coordinate of an edge is multiplied by one factor for the hole on each of its two
sides. -/
theorem twist_fst (σ : Finset Γ.Hole) (a : E → K) (d : E × Bool) :
    twist Γ σ a d.1 =
      a d.1 * (if Γ.hole d ∈ σ then horocycleLength Γ a (Γ.hole d) else 1) *
        (if Γ.hole (otherEnd d) ∈ σ then horocycleLength Γ a (Γ.hole (otherEnd d)) else 1) := by
  obtain ⟨e, b⟩ := d
  cases b
  · rfl
  · exact mul_right_comm _ _ _

/-- Rescaling at no hole changes nothing. -/
theorem twist_empty (a : E → K) : twist Γ ∅ a = a := by
  funext e
  simp [twist]

omit [Fintype E] [DecidableEq E] in
/-- The quotient at a corner when the three coordinates are rescaled at the three holes that
meet at the vertex of the corner. -/
theorem corner_ratio (ar ad al f₁ f₂ f₃ : K) (h₂ : f₂ ≠ 0) (h₃ : f₃ ≠ 0) :
    ar * f₃ * f₂ / (ad * f₁ * f₂ * (al * f₁ * f₃)) = ar / (ad * al) * f₁⁻¹ ^ 2 := by
  have e₂ := mul_inv_cancel₀ h₂
  have e₃ := mul_inv_cancel₀ h₃
  calc ar * f₃ * f₂ / (ad * f₁ * f₂ * (al * f₁ * f₃))
      = ar / (ad * al) * f₁⁻¹ ^ 2 * (f₂ * f₂⁻¹) * (f₃ * f₃⁻¹) := by ring
    _ = ar / (ad * al) * f₁⁻¹ ^ 2 := by rw [e₂, e₃, mul_one, mul_one]

/-- The involution of a hole inverts the horocycle length of that hole and does not change the
horocycle lengths of the other holes: after the decoration at the holes of `σ` has been rescaled
by their horocycle lengths, the horocycle lengths of the holes of `σ` are inverted. -/
theorem horocycleLength_twist (σ : Finset Γ.Hole) (a : E → K)
    (hσ : ∀ p ∈ σ, horocycleLength Γ a p ≠ 0) (q : Γ.Hole) :
    horocycleLength Γ (twist Γ σ a) q =
      if q ∈ σ then (horocycleLength Γ a q)⁻¹ else horocycleLength Γ a q := by
  obtain ⟨f, hf⟩ : ∃ f : Γ.Hole → K, ∀ h, f h = if h ∈ σ then horocycleLength Γ a h else 1 :=
    ⟨_, fun _ => rfl⟩
  have hf0 : ∀ h : Γ.Hole, f h ≠ 0 := by
    intro h
    rw [hf]
    split_ifs with hh
    · exact hσ h hh
    · exact one_ne_zero
  have tw : ∀ d : E × Bool, twist Γ σ a d.1 = a d.1 * f (Γ.hole d) * f (Γ.hole (otherEnd d)) := by
    intro d
    rw [twist_fst, hf, hf]
  have key : horocycleLength Γ (twist Γ σ a) q = horocycleLength Γ a q * (f q)⁻¹ ^ 2 := by
    rw [horocycleLength, horocycleLength, Finset.sum_mul]
    refine Finset.sum_congr rfl fun d _ => ?_
    split_ifs with hd
    · rw [tw (Γ.right d), tw d, tw (Γ.left d), hole_otherEnd_right, hole_otherEnd_left,
        hole_left_eq, hd]
      exact corner_ratio _ _ _ _ _ _ (hf0 _) (hf0 _)
    · rw [zero_mul]
  rw [key, hf]
  split_ifs with hq
  · have h0 := hσ q hq
    field_simp
  · simp

/-- The involutions of the holes generate an action of a product of groups of order two: two
rescalings, at the holes of `τ` and then at the holes of `σ`, amount to the rescaling at the
holes that belong to exactly one of the two sets. In particular the involutions commute. -/
theorem twist_twist (σ τ : Finset Γ.Hole) (a : E → K)
    (h : ∀ p, horocycleLength Γ a p ≠ 0) :
    twist Γ σ (twist Γ τ a) = twist Γ (symmDiff σ τ) a := by
  have key : ∀ q : Γ.Hole, (if q ∈ τ then horocycleLength Γ a q else 1) *
      (if q ∈ σ then horocycleLength Γ (twist Γ τ a) q else 1) =
      if q ∈ symmDiff σ τ then horocycleLength Γ a q else 1 := by
    intro q
    rw [horocycleLength_twist Γ τ a (fun p _ => h p)]
    have h0 := h q
    by_cases h1 : q ∈ σ <;> by_cases h2 : q ∈ τ <;> simp [Finset.mem_symmDiff, h1, h2, h0]
  funext e
  show twist Γ τ a e *
      (if Γ.hole (e, false) ∈ σ then horocycleLength Γ (twist Γ τ a) (Γ.hole (e, false)) else 1) *
      (if Γ.hole (e, true) ∈ σ then horocycleLength Γ (twist Γ τ a) (Γ.hole (e, true)) else 1) =
    a e * (if Γ.hole (e, false) ∈ symmDiff σ τ then horocycleLength Γ a (Γ.hole (e, false))
      else 1) *
      (if Γ.hole (e, true) ∈ symmDiff σ τ then horocycleLength Γ a (Γ.hole (e, true)) else 1)
  rw [← key, ← key]
  show a e * _ * _ * _ * _ = _
  ring

/-- The involution of a hole is an involution: the same rescaling twice gives the first
coordinates back. -/
theorem twist_twist_self (σ : Finset Γ.Hole) (a : E → K)
    (h : ∀ p, horocycleLength Γ a p ≠ 0) : twist Γ σ (twist Γ σ a) = a := by
  rw [twist_twist Γ σ σ a h, symmDiff_self, Finset.bot_eq_empty, twist_empty]

end Holes

section Field

variable {E : Type*} [Fintype E] [DecidableEq E] (Γ : TrivalentRibbonGraph E)

omit [Fintype E] [DecidableEq E] in
/-- A positive rational function of the variables is not zero: it has a positive value at the
point with all coordinates `1`. -/
theorem IsPositiveIn.ne_zero_of_coord {f : FractionRing (MvPolynomial E ℤ)}
    (h : IsPositiveIn (FockGoncharov.coord : E → FractionRing (MvPolynomial E ℤ)) f) : f ≠ 0 := by
  obtain ⟨c, hc⟩ := h.induction_on (P := fun f => ∃ c, HasPositiveValue (fun _ : E => (1 : ℚ)) f c)
    (fun e => ⟨_, hasPositiveValue_X e one_pos⟩) ⟨_, hasPositiveValue_one⟩
    (fun ⟨_, h⟩ ⟨_, h'⟩ => ⟨_, h.add h'⟩) (fun ⟨_, h⟩ ⟨_, h'⟩ => ⟨_, h.mul h'⟩)
    (fun ⟨_, h⟩ => ⟨_, h.inv⟩)
  exact hc.ne_zero

/-- The horocycle length of a hole is not zero as a rational function of the coordinates. -/
theorem horocycleLength_coord_ne (p : Γ.Hole) :
    horocycleLength Γ (coord : E → FractionRing (MvPolynomial E ℤ)) p ≠ 0 :=
  (isPositiveIn_horocycleLength Γ (fun e => .coord e) p).ne_zero_of_coord

/-- The coordinates rescaled at a set of holes are algebraically independent: the coordinates
themselves are positive rational functions of them, since the rescaling undoes itself. -/
theorem algebraicIndependent_twist_coord (σ : Finset Γ.Hole) :
    AlgebraicIndependent ℤ (twist Γ σ (coord : E → FractionRing (MvPolynomial E ℤ))) := by
  refine algebraicIndependent_of_isPositiveIn fun e => ?_
  have h := isPositiveIn_twist Γ (y := twist Γ σ coord) (fun e => .coord e) σ e
  rwa [twist_twist_self Γ σ coord (horocycleLength_coord_ne Γ)] at h

end Field

section Map

variable {E : Type*} [DecidableEq E] (Γ : TrivalentRibbonGraph E) {K L : Type*} [Field K]
  [Field L] (f : K →+* L)

/-- A homomorphism of fields commutes with the flips. -/
theorem map_aFlip (k : E) (a : E → K) (e : E) :
    f (aFlip Γ k a e) = aFlip Γ k (fun e => f (a e)) e := by
  unfold aFlip
  split_ifs
  · rfl
  · by_cases he : e = k
    · subst he
      simp only [Function.update_self, map_div₀, map_add, map_mul]
    · simp only [Function.update_of_ne he]

/-- A homomorphism of fields commutes with the sequences of flips. -/
theorem map_aChart (a : E → K) (w : List E) (e : E) :
    f (aChart Γ a w e) = aChart Γ (fun e => f (a e)) w e := by
  induction w generalizing Γ a with
  | nil => rfl
  | cons k w ih =>
    show f (aChart (Γ.flip k) (aFlip Γ k a) w e) = _
    rw [ih, funext (map_aFlip Γ f k a)]
    rfl

variable [Fintype E]

/-- A homomorphism of fields commutes with the horocycle length. -/
theorem map_horocycleLength (a : E → K) (p : Γ.Hole) :
    f (horocycleLength Γ a p) = horocycleLength Γ (fun e => f (a e)) p := by
  simp only [horocycleLength, map_sum, apply_ite f, map_div₀, map_mul, map_zero]

/-- A homomorphism of fields commutes with the rescaling at holes. -/
theorem map_twist (σ : Finset Γ.Hole) (a : E → K) (e : E) :
    f (twist Γ σ a e) = twist Γ σ (fun e => f (a e)) e := by
  simp only [twist, map_mul, apply_ite f, map_one, map_horocycleLength]

end Map

end FockGoncharov
