import Mathlib.RingTheory.Ideal.Maps
import Mathlib.Tactic.LinearCombination

/-!
# Deformations of solutions of `y² + 3bxy + y = x³`

The curve `y² + 3bxy + y = x³` has the same equation in the coordinates `x / y` and `1 / y`. We
study how solutions in a ring change by elements of square zero, when the parameter `b` changes as
well.

## Main results

* `FurtherNotions.WeierstrassScheme.Deuring.exists_glued`: solutions on the two charts of the curve that
  agree on the overlap up to elements of square zero can be changed so that they agree.
* `FurtherNotions.WeierstrassScheme.Deuring.eq_of_glued`: the new solutions are unique.
-/

namespace FurtherNotions.WeierstrassScheme.Deuring

variable {S : Type*} [CommRing S]

/-- The point `(x, y)` lies on the curve `y² + 3bxy + y = x³`. -/
def IsPoint (b x y : S) : Prop := y ^ 2 + 3 * b * x * y + y = x ^ 3

/-- The partial derivatives of the equation generate the unit ideal. -/
theorem exists_unimodular (b x y : S) (h : IsUnit (3 * (b ^ 3 - 1))) :
    ∃ p q r : S, p * (3 * (b * y - x ^ 2)) + q * (2 * y + 3 * b * x + 1) +
      r * (y ^ 2 + 3 * b * x * y + y - x ^ 3) = 1 := by
  obtain ⟨u, hu⟩ := h.exists_left_inv
  let E := b ^ 3 - 1
  let V := -b ^ 2 * x + b * y - 2 * x ^ 2
  let m := 9 * b ^ 3 + 6 * b * x - 2
  refine ⟨u * (-9 * b ^ 2 * E + m * (-2 * x * E + b * V)),
    3 * u * (E * (1 - 3 * b * x) + m * (-y * E - b * y * (b ^ 2 + x))),
    3 * u * (m * (2 * E + b * (b ^ 2 + 2 * x))), ?_⟩
  linear_combination (exp := 1) hu

/-- The first coordinate of the point `(x, y)`, moved by `d` along the invariant vector field and by
`c` along the lift of `∂/∂b`. -/
def moveX (b c d x y : S) : S :=
  x + c * (-b ^ 2 * x + b * y - 2 * x ^ 2) + d * (2 * y + 3 * b * x + 1)

/-- The second coordinate of the point `(x, y)`, moved by `d` along the invariant vector field and
by `c` along the lift of `∂/∂b`. -/
def moveY (b c d x y : S) : S :=
  y - c * (3 * y * (b ^ 2 + x)) - d * (3 * (b * y - x ^ 2))

variable {J : Ideal S} (hJ : ∀ u ∈ J, ∀ v ∈ J, u * v = 0)

include hJ

/-- A solution up to elements of square zero can be corrected. -/
theorem exists_isPoint {b x y : S} (hb : IsUnit (3 * (b ^ 3 - 1)))
    (h : y ^ 2 + 3 * b * x * y + y - x ^ 3 ∈ J) :
    ∃ x' y', x' - x ∈ J ∧ y' - y ∈ J ∧ IsPoint b x' y' := by
  obtain ⟨p, q, r, hpqr⟩ := exists_unimodular b x y hb
  set e := y ^ 2 + 3 * b * x * y + y - x ^ 3 with he
  have hee := hJ e h e h
  refine ⟨x - e * p, y - e * q, ?_, ?_, ?_⟩
  · rw [sub_sub_cancel_left]
    exact J.neg_mem (J.mul_mem_right _ h)
  · rw [sub_sub_cancel_left]
    exact J.neg_mem (J.mul_mem_right _ h)
  · unfold IsPoint
    linear_combination (exp := 1) (-e) * hpqr +
      (r + q ^ 2 + 3 * b * p * q - 3 * x * p ^ 2 + e * p ^ 3) * hee + he

/-- The moved point lies on the curve with the parameter `b + c(b³ - 1)`. -/
theorem isPoint_move {b c d x y : S} (h : IsPoint b x y) (hc : c ∈ J) (hd : d ∈ J) :
    IsPoint (b + c * (b ^ 3 - 1)) (moveX b c d x y) (moveY b c d x y) := by
  have hcc := hJ c hc c hc
  have hcd := hJ c hc d hd
  have hdd := hJ d hd d hd
  unfold IsPoint moveX moveY at *
  grind

/-- Two points that differ by elements of square zero are moved into each other. -/
theorem exists_eq_move {b b' c x y x' y' : S} (hb : IsUnit (3 * (b ^ 3 - 1))) (h : IsPoint b x y)
    (h' : IsPoint b' x' y') (hc : c ∈ J) (hbc : b' = b + c * (b ^ 3 - 1)) (hx : x' - x ∈ J)
    (hy : y' - y ∈ J) : ∃ d ∈ J, x' = moveX b c d x y ∧ y' = moveY b c d x y := by
  obtain ⟨p, q, r, hpqr⟩ := exists_unimodular b x y hb
  obtain ⟨ξ, rfl⟩ : ∃ ξ, x' = x + ξ := ⟨x' - x, by ring⟩
  obtain ⟨η, rfl⟩ : ∃ η, y' = y + η := ⟨y' - y, by ring⟩
  rw [add_sub_cancel_left] at hx hy
  have hcc := hJ c hc c hc
  have h1 := hJ c hc ξ hx
  have h2 := hJ c hc η hy
  have h3 := hJ ξ hx ξ hx
  have h4 := hJ ξ hx η hy
  have h5 := hJ η hy η hy
  unfold IsPoint at h h'
  have key : (ξ - c * (-b ^ 2 * x + b * y - 2 * x ^ 2)) * (3 * (b * y - x ^ 2)) +
      (η + c * (3 * y * (b ^ 2 + x))) * (2 * y + 3 * b * x + 1) = 0 := by
    clear hpqr hb hJ
    subst hbc
    grind
  have h6 : r * (y ^ 2 + 3 * b * x * y + y - x ^ 3) = 0 := by rw [h, sub_self, mul_zero]
  rw [h6, add_zero] at hpqr
  refine ⟨q * (ξ - c * (-b ^ 2 * x + b * y - 2 * x ^ 2)) - p * (η + c * (3 * y * (b ^ 2 + x))),
    J.sub_mem (J.mul_mem_left _ (J.sub_mem hx (J.mul_mem_right _ hc)))
      (J.mul_mem_left _ (J.add_mem hy (J.mul_mem_right _ hc))), ?_, ?_⟩
  · unfold moveX
    linear_combination (exp := 1) (-(ξ - c * (-b ^ 2 * x + b * y - 2 * x ^ 2))) * hpqr + p * key
  · unfold moveY
    linear_combination (exp := 1) (-(η + c * (3 * y * (b ^ 2 + x)))) * hpqr + q * key

/-- Moving a point commutes with the change of charts, up to a multiple of the invariant vector
field. -/
theorem move_mul_move {b c d x y t w : S} (h : IsPoint b x y) (hw : w * y = 1) (ht : x = t * y)
    (hc : c ∈ J) (hd : d ∈ J) :
    moveY b c d t w * moveY b c (c * (x ^ 2 * w - 2 * b) - d) x y = 1 ∧
      moveX b c (c * (x ^ 2 * w - 2 * b) - d) x y =
        moveX b c d t w * moveY b c (c * (x ^ 2 * w - 2 * b) - d) x y := by
  have hcc := hJ c hc c hc
  have hcd := hJ c hc d hd
  have hdd := hJ d hd d hd
  unfold IsPoint moveX moveY at *
  constructor <;> grind

/-- Moving a point twice. -/
theorem move_move {b c d e x y : S} (hc : c ∈ J) (hd : d ∈ J) (he : e ∈ J) :
    moveX b c d (moveX b 0 e x y) (moveY b 0 e x y) = moveX b c (e + d) x y ∧
      moveY b c d (moveX b 0 e x y) (moveY b 0 e x y) = moveY b c (e + d) x y := by
  have h1 := hJ c hc e he
  have h2 := hJ d hd e he
  unfold moveX moveY
  constructor <;> grind

omit hJ

/-- Ring homomorphisms preserve the first coordinate of the moved point. -/
theorem map_moveX {S' : Type*} [CommRing S'] (f : S →+* S') (b c d x y : S) :
    f (moveX b c d x y) = moveX (f b) (f c) (f d) (f x) (f y) := by
  simp [moveX, map_ofNat f]

/-- Ring homomorphisms preserve the second coordinate of the moved point. -/
theorem map_moveY {S' : Type*} [CommRing S'] (f : S →+* S') (b c d x y : S) :
    f (moveY b c d x y) = moveY (f b) (f c) (f d) (f x) (f y) := by
  simp [moveY, map_ofNat f]

/-- Ring homomorphisms map points to points. -/
theorem IsPoint.map {S' : Type*} [CommRing S'] (f : S →+* S') {b x y : S} (h : IsPoint b x y) :
    IsPoint (f b) (f x) (f y) := by
  have := congrArg f h
  simpa [IsPoint, map_ofNat f] using this

/-- The change of charts maps points to points. -/
theorem IsPoint.swap {b t w y : S} (h : IsPoint b t w) (hy : w * y = 1) :
    IsPoint b (t * y) y := by
  unfold IsPoint at *
  grind

/-- Ring homomorphisms preserve the condition that the curve is smooth. -/
theorem isUnit_map {S' : Type*} [CommRing S'] (f : S →+* S') {b : S}
    (hb : IsUnit (3 * (b ^ 3 - 1))) : IsUnit (3 * (f b ^ 3 - 1)) := by
  have := hb.map f
  rwa [map_mul, map_ofNat, map_sub, map_pow, map_one] at this

/-- A multiple of the invariant vector field is determined by the moved point. -/
theorem eq_of_move_eq {b c d d' x y : S} (hb : IsUnit (3 * (b ^ 3 - 1))) (h : IsPoint b x y)
    (hx : moveX b c d x y = moveX b c d' x y) (hy : moveY b c d x y = moveY b c d' x y) :
    d = d' := by
  obtain ⟨p, q, r, hpqr⟩ := exists_unimodular b x y hb
  unfold IsPoint at h
  unfold moveX at hx
  unfold moveY at hy
  linear_combination (exp := 1) (d' - d) * hpqr + r * (d - d') * h + q * hx - p * hy

/-- In an ideal of square zero all products vanish. -/
theorem mul_eq_zero_of_sq_eq_bot {I : Ideal S} (hI : I ^ 2 = ⊥) : ∀ u ∈ I, ∀ v ∈ I, u * v = 0 :=
  fun _ hu _ hv => (Submodule.mem_bot S).1 (hI ▸ pow_two I ▸ Ideal.mul_mem_mul hu hv)

/-- An element is a unit if it is one modulo an ideal of square zero. -/
theorem isUnit_of_isUnit_map {A B : Type*} [CommRing A] [CommRing B] {φ : A →+* B}
    (hφ : Function.Surjective φ) (hI : RingHom.ker φ ^ 2 = ⊥) {a : A} (ha : IsUnit (φ a)) :
    IsUnit a := by
  obtain ⟨u, hu⟩ := ha.exists_right_inv
  obtain ⟨v, rfl⟩ := hφ u
  have h1 : a * v - 1 ∈ RingHom.ker φ := by
    rw [RingHom.mem_ker, map_sub, map_mul, hu, map_one, sub_self]
  have h2 := mul_eq_zero_of_sq_eq_bot hI _ h1 _ h1
  refine .of_mul_eq_one (v * (2 - a * v)) ?_
  linear_combination -h2

/-- Points are moved by elements of the given ideal. -/
theorem moveX_sub_mem {b c d x y : S} (hc : c ∈ J)
    (hd : d ∈ J) : moveX b c d x y - x ∈ J := by
  rw [moveX, add_assoc, add_sub_cancel_left]
  exact J.add_mem (J.mul_mem_right _ hc) (J.mul_mem_right _ hd)

/-- Points are moved by elements of the given ideal. -/
theorem moveY_sub_mem {b c d x y : S} (hc : c ∈ J)
    (hd : d ∈ J) : moveY b c d x y - y ∈ J := by
  rw [moveY, sub_sub y, sub_sub_cancel_left]
  exact J.neg_mem (J.add_mem (J.mul_mem_right _ hc) (J.mul_mem_right _ hd))

section Glue

variable {A S₀ S₁ S : Type*} [CommRing A] [CommRing S₀] [CommRing S₁] [CommRing S] [Algebra A S₀]
  [Algebra A S₁] [Algebra A S] (r₀ : S₀ →ₐ[A] S) (r₁ : S₁ →ₐ[A] S) {I : Ideal A} (hI : I ^ 2 = ⊥)

include hI in
/-- If the functions on the overlap are generated by the functions on the charts and `z`, modulo an
ideal of square zero, then so are the functions in this ideal. -/
theorem exists_decomposition {z : S}
    (hS : ∀ s : S, ∃ s₀ s₁ a, s - (r₀ s₀ + r₁ s₁ + algebraMap A S a * z) ∈ I.map (algebraMap A S))
    {s : S} (hs : s ∈ I.map (algebraMap A S)) :
    ∃ s₀ ∈ I.map (algebraMap A S₀), ∃ s₁ ∈ I.map (algebraMap A S₁), ∃ a ∈ I,
      s = r₀ s₀ + r₁ s₁ + algebraMap A S a * z := by
  have hJ := mul_eq_zero_of_sq_eq_bot (I := I.map (algebraMap A S))
    (by rw [← Ideal.map_pow, hI, Ideal.map_bot])
  have hs' : s ∈ I • (⊤ : Submodule A S) := by rwa [Ideal.smul_top_eq_map]
  refine Submodule.smul_induction_on hs' (fun i hi s _ => ?_) ?_
  · obtain ⟨s₀, s₁, a, h⟩ := hS s
    refine ⟨algebraMap A S₀ i * s₀, Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ hi),
      algebraMap A S₁ i * s₁, Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ hi), i * a,
      I.mul_mem_right _ hi, ?_⟩
    have := hJ _ (Ideal.mem_map_of_mem _ hi) _ h
    rw [map_mul, map_mul, map_mul, AlgHom.commutes, AlgHom.commutes, Algebra.smul_def]
    linear_combination this
  · rintro _ _ ⟨s₀, h₀, s₁, h₁, a, ha, rfl⟩ ⟨s₀', h₀', s₁', h₁', a', ha', rfl⟩
    refine ⟨s₀ + s₀', add_mem h₀ h₀', s₁ + s₁', add_mem h₁ h₁', a + a', add_mem ha ha', ?_⟩
    rw [map_add, map_add, map_add]
    ring

include hI in
/-- Coordinates on the two charts that agree up to elements of square zero can be changed, together
with the parameter `b`, so that they agree. -/
theorem exists_glued {b : A} {x y : S₁} {t w : S₀} (hb : IsUnit (3 * (b ^ 3 - 1)))
    (hxy : IsPoint (algebraMap A S₁ b) x y) (htw : IsPoint (algebraMap A S₀ b) t w)
    (h1 : r₀ w * r₁ y - 1 ∈ I.map (algebraMap A S))
    (h2 : r₁ x - r₀ t * r₁ y ∈ I.map (algebraMap A S))
    (hS : ∀ s : S, ∃ s₀ s₁ a, s - (r₀ s₀ + r₁ s₁ + algebraMap A S a * (r₁ x ^ 2 * r₀ w)) ∈
      I.map (algebraMap A S)) (e : S₀ →ₐ[A] A) (ht : e t ∈ I) (hw : e w ∈ I) :
    ∃ c ∈ I, ∃ d₀ ∈ I.map (algebraMap A S₀), ∃ d₁ ∈ I.map (algebraMap A S₁),
      r₀ (moveY (algebraMap A S₀ b) (algebraMap A S₀ c) d₀ t w) *
        r₁ (moveY (algebraMap A S₁ b) (algebraMap A S₁ c) d₁ x y) = 1 ∧
      r₁ (moveX (algebraMap A S₁ b) (algebraMap A S₁ c) d₁ x y) =
        r₀ (moveX (algebraMap A S₀ b) (algebraMap A S₀ c) d₀ t w) *
          r₁ (moveY (algebraMap A S₁ b) (algebraMap A S₁ c) d₁ x y) ∧
      e (moveX (algebraMap A S₀ b) (algebraMap A S₀ c) d₀ t w) = 0 ∧
      e (moveY (algebraMap A S₀ b) (algebraMap A S₀ c) d₀ t w) = 0 := by
  have hI' := mul_eq_zero_of_sq_eq_bot hI
  have hJ := mul_eq_zero_of_sq_eq_bot (I := I.map (algebraMap A S))
    (by rw [← Ideal.map_pow, hI, Ideal.map_bot])
  have hX : IsPoint (algebraMap A S b) (r₁ x) (r₁ y) := by
    have := hxy.map (r₁ : S₁ →+* S)
    rwa [RingHom.coe_coe, AlgHom.commutes] at this
  have hT : IsPoint (algebraMap A S b) (r₀ t) (r₀ w) := by
    have := htw.map (r₀ : S₀ →+* S)
    rwa [RingHom.coe_coe, AlgHom.commutes] at this
  have hb' : IsUnit (3 * (algebraMap A S b ^ 3 - 1)) := by
    have := hb.map (algebraMap A S)
    rwa [map_mul, map_ofNat, map_sub, map_pow, map_one] at this
  -- the coordinates on the first chart, seen from the second one
  set j := r₀ w * r₁ y - 1 with hj
  have hjj := hJ j h1 j h1
  set y₀ := r₁ y * (1 - j) with hy₀
  have hwy : r₀ w * y₀ = 1 := by
    rw [hy₀]
    linear_combination (-1 : S) * hjj + (j - 1) * hj
  have hxy₀ : IsPoint (algebraMap A S b) (r₀ t * y₀) y₀ := hT.swap hwy
  have hy : y₀ - r₁ y ∈ I.map (algebraMap A S) := by
    have : y₀ - r₁ y = -(r₁ y * j) := by rw [hy₀]; ring
    rw [this]
    exact neg_mem (Ideal.mul_mem_left _ _ h1)
  have hx : r₀ t * y₀ - r₁ x ∈ I.map (algebraMap A S) := by
    have : r₀ t * y₀ - r₁ x = r₀ t * (y₀ - r₁ y) - (r₁ x - r₀ t * r₁ y) := by ring
    rw [this]
    exact sub_mem (Ideal.mul_mem_left _ _ hy) h2
  obtain ⟨δ, hδ, hx', hy'⟩ := exists_eq_move hJ hb' hX hxy₀ (zero_mem _) (by ring) hx hy
  obtain ⟨s₀, hs₀, s₁, hs₁, a, ha, hs⟩ := exists_decomposition r₀ r₁ hI hS hδ
  have hes : e s₀ ∈ I := by
    have := Ideal.mem_map_of_mem (e : S₀ →+* A) hs₀
    rwa [Ideal.map_map, e.comp_algebraMap, Algebra.algebraMap_self, Ideal.map_id] at this
  obtain ⟨τ, hτ⟩ : ∃ τ, τ = e t + e s₀ := ⟨_, rfl⟩
  have hτI : τ ∈ I := hτ ▸ add_mem ht hes
  have hd₀ : s₀ - algebraMap A S₀ τ ∈ I.map (algebraMap A S₀) :=
    sub_mem hs₀ (Ideal.mem_map_of_mem _ hτI)
  have haS : algebraMap A S (-a) ∈ I.map (algebraMap A S) := Ideal.mem_map_of_mem _ (neg_mem ha)
  have hdS : r₀ (s₀ - algebraMap A S₀ τ) ∈ I.map (algebraMap A S) := by
    have := Ideal.mem_map_of_mem (r₀ : S₀ →+* S) hd₀
    rwa [Ideal.map_map, r₀.comp_algebraMap] at this
  obtain ⟨h3, h4⟩ := move_mul_move hJ hxy₀ hwy rfl haS hdS
  have hew : e w = 0 := by
    have h5 := htw.map (e : S₀ →+* A)
    rw [RingHom.coe_coe, AlgHom.commutes] at h5
    have := hI' _ ht _ ht
    have := hI' _ ht _ hw
    have := hI' _ hw _ hw
    unfold IsPoint at h5
    simp only [Algebra.algebraMap_self, RingHom.id_apply] at h5
    grind
  set d₁ := s₁ + algebraMap A S₁ (2 * b * a + τ) with hd₁
  have hdS' : algebraMap A S (-a) * ((r₀ t * y₀) ^ 2 * r₀ w - 2 * algebraMap A S b) -
      r₀ (s₀ - algebraMap A S₀ τ) ∈ I.map (algebraMap A S) :=
    sub_mem (Ideal.mul_mem_right _ _ haS) hdS
  have hδ' : δ + (algebraMap A S (-a) * ((r₀ t * y₀) ^ 2 * r₀ w - 2 * algebraMap A S b) -
      r₀ (s₀ - algebraMap A S₀ τ)) = r₁ d₁ := by
    have := hJ _ haS _ hx
    rw [hs, hd₁]
    simp only [map_sub, map_add, map_mul, AlgHom.commutes, map_ofNat, map_neg] at this ⊢
    linear_combination this * (r₀ t * y₀ + r₁ x) * r₀ w
  obtain ⟨h5, h6⟩ := move_move (b := algebraMap A S b) (x := r₁ x) (y := r₁ y) hJ haS hdS' hδ
  rw [← hx', ← hy', hδ'] at h5 h6
  rw [h6] at h3
  rw [h5, h6] at h4
  have hm₀ := map_moveX (r₀ : S₀ →+* S) (algebraMap A S₀ b) (algebraMap A S₀ (-a))
    (s₀ - algebraMap A S₀ τ) t w
  have hm₀' := map_moveY (r₀ : S₀ →+* S) (algebraMap A S₀ b) (algebraMap A S₀ (-a))
    (s₀ - algebraMap A S₀ τ) t w
  have hm₁ := map_moveX (r₁ : S₁ →+* S) (algebraMap A S₁ b) (algebraMap A S₁ (-a)) d₁ x y
  have hm₁' := map_moveY (r₁ : S₁ →+* S) (algebraMap A S₁ b) (algebraMap A S₁ (-a)) d₁ x y
  rw [RingHom.coe_coe, AlgHom.commutes, AlgHom.commutes] at hm₀ hm₀' hm₁ hm₁'
  refine ⟨-a, neg_mem ha, s₀ - algebraMap A S₀ τ, hd₀, d₁,
    add_mem hs₁ (Ideal.mem_map_of_mem _ (add_mem (I.mul_mem_left _ ha) hτI)), ?_, ?_, ?_, ?_⟩
  · rw [hm₀', hm₁', h3]
  · rw [hm₀, hm₁, hm₁', h4]
  · have h7 := map_moveX (e : S₀ →+* A) (algebraMap A S₀ b) (algebraMap A S₀ (-a))
      (s₀ - algebraMap A S₀ τ) t w
    have h8 := hI' _ ha _ ht
    have h9 := hI' _ ht _ ht
    rw [RingHom.coe_coe] at h7
    rw [h7, map_sub, AlgHom.commutes, AlgHom.commutes, AlgHom.commutes, hew]
    simp only [Algebra.algebraMap_self, RingHom.id_apply]
    unfold moveX
    rw [hτ]
    linear_combination (b ^ 2 + 2 * e t) * h8 - 3 * b * h9
  · have h7 := map_moveY (e : S₀ →+* A) (algebraMap A S₀ b) (algebraMap A S₀ (-a))
      (s₀ - algebraMap A S₀ τ) t w
    have h9 := hI' _ ht _ ht
    rw [RingHom.coe_coe] at h7
    rw [h7, map_sub, AlgHom.commutes, AlgHom.commutes, AlgHom.commutes, hew]
    simp only [Algebra.algebraMap_self, RingHom.id_apply]
    unfold moveY
    rw [hτ]
    linear_combination (-3 * e t) * h9

include hI in
/-- Coordinates that agree on the overlap of the two charts are determined by their values up to
elements of square zero. -/
theorem eq_of_glued {b b' : A} {x y x' y' : S₁} {t w t' w' : S₀} (hb : IsUnit (3 * (b ^ 3 - 1)))
    (hxy : IsPoint (algebraMap A S₁ b) x y) (htw : IsPoint (algebraMap A S₀ b) t w)
    (hxy' : IsPoint (algebraMap A S₁ b') x' y') (htw' : IsPoint (algebraMap A S₀ b') t' w')
    (hbb' : b' - b ∈ I) (hx : x' - x ∈ I.map (algebraMap A S₁))
    (hy : y' - y ∈ I.map (algebraMap A S₁)) (ht : t' - t ∈ I.map (algebraMap A S₀))
    (hw : w' - w ∈ I.map (algebraMap A S₀)) (h1 : r₀ w * r₁ y = 1) (h2 : r₁ x = r₀ t * r₁ y)
    (h1' : r₀ w' * r₁ y' = 1) (h2' : r₁ x' = r₀ t' * r₁ y')
    (hS : ∀ s₀ s₁ a, r₀ s₀ + r₁ s₁ + algebraMap A S a * (r₁ x ^ 2 * r₀ w) = 0 →
      a = 0 ∧ ∃ a', s₀ = algebraMap A S₀ a' ∧ s₁ = algebraMap A S₁ (-a')) (e : S₀ →ₐ[A] A)
    (het : e t = 0) (hew : e w = 0) (het' : e t' = 0) :
    b' = b ∧ x' = x ∧ y' = y ∧ t' = t ∧ w' = w := by
  have hJ := mul_eq_zero_of_sq_eq_bot (I := I.map (algebraMap A S))
    (by rw [← Ideal.map_pow, hI, Ideal.map_bot])
  have hJ₀ := mul_eq_zero_of_sq_eq_bot (I := I.map (algebraMap A S₀))
    (by rw [← Ideal.map_pow, hI, Ideal.map_bot])
  have hJ₁ := mul_eq_zero_of_sq_eq_bot (I := I.map (algebraMap A S₁))
    (by rw [← Ideal.map_pow, hI, Ideal.map_bot])
  obtain ⟨u, hu'⟩ := (isUnit_of_mul_isUnit_right hb).exists_left_inv
  obtain ⟨c, hc⟩ : ∃ c, c = (b' - b) * u := ⟨_, rfl⟩
  have hcI : c ∈ I := hc ▸ I.mul_mem_right _ hbb'
  have hb' : b' = b + c * (b ^ 3 - 1) := by
    rw [hc]
    linear_combination (b - b') * hu'
  obtain ⟨d₁, hd₁, hx₁, hy₁⟩ := exists_eq_move hJ₁ (isUnit_map _ hb) hxy hxy'
    (Ideal.mem_map_of_mem _ hcI) (by rw [hb', map_add, map_mul, map_sub, map_pow, map_one]) hx hy
  obtain ⟨d₀, hd₀, ht₁, hw₁⟩ := exists_eq_move hJ₀ (isUnit_map _ hb) htw htw'
    (Ideal.mem_map_of_mem _ hcI) (by rw [hb', map_add, map_mul, map_sub, map_pow, map_one]) ht hw
  have hX : IsPoint (algebraMap A S b) (r₁ x) (r₁ y) := by
    have := hxy.map (r₁ : S₁ →+* S)
    rwa [RingHom.coe_coe, AlgHom.commutes] at this
  have hdS : r₀ d₀ ∈ I.map (algebraMap A S) := by
    have := Ideal.mem_map_of_mem (r₀ : S₀ →+* S) hd₀
    rwa [Ideal.map_map, r₀.comp_algebraMap] at this
  obtain ⟨h3, h4⟩ := move_mul_move hJ hX h1 h2 (Ideal.mem_map_of_mem _ hcI) hdS
  have hm₀ := map_moveX (r₀ : S₀ →+* S) (algebraMap A S₀ b) (algebraMap A S₀ c) d₀ t w
  have hm₀' := map_moveY (r₀ : S₀ →+* S) (algebraMap A S₀ b) (algebraMap A S₀ c) d₀ t w
  have hm₁ := map_moveX (r₁ : S₁ →+* S) (algebraMap A S₁ b) (algebraMap A S₁ c) d₁ x y
  have hm₁' := map_moveY (r₁ : S₁ →+* S) (algebraMap A S₁ b) (algebraMap A S₁ c) d₁ x y
  rw [RingHom.coe_coe, AlgHom.commutes, AlgHom.commutes] at hm₀ hm₀' hm₁ hm₁'
  rw [← ht₁] at hm₀
  rw [← hw₁] at hm₀'
  rw [← hx₁] at hm₁
  rw [← hy₁] at hm₁'
  rw [← hm₀'] at h3
  rw [← hm₀] at h4
  have h5 := left_inv_eq_right_inv ((mul_comm _ _).trans h3) h1'
  rw [h5, ← h2'] at h4
  have h6 := eq_of_move_eq (isUnit_map _ hb) hX (h4.trans hm₁) (h5.trans hm₁')
  obtain ⟨hc0, a, ha₀, ha₁⟩ := hS d₀ (d₁ + algebraMap A S₁ (2 * b * c)) (-c) (by
    rw [map_add, AlgHom.commutes, ← h6]
    simp only [map_neg, map_mul, map_ofNat]
    ring)
  obtain rfl : c = 0 := neg_eq_zero.1 hc0
  have ha : a = 0 := by
    have := congrArg e ht₁
    rw [← RingHom.coe_coe e, map_moveX, RingHom.coe_coe, het', het, hew, ha₀, AlgHom.commutes,
      AlgHom.commutes, AlgHom.commutes] at this
    simpa [moveX] using this.symm
  rw [ha, map_zero] at ha₀
  rw [ha, mul_zero, map_zero, add_zero, neg_zero, map_zero] at ha₁
  subst ha₀ ha₁
  refine ⟨by rw [hb', zero_mul, add_zero], ?_, ?_, ?_, ?_⟩
  · rw [hx₁, map_zero]; simp [moveX]
  · rw [hy₁, map_zero]; simp [moveY]
  · rw [ht₁, map_zero]; simp [moveX]
  · rw [hw₁, map_zero]; simp [moveY]

end Glue

end FurtherNotions.WeierstrassScheme.Deuring
