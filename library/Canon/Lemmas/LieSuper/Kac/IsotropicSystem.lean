/-
Finite systems of vectors of length zero that are closed under their own reflections.
-/
import Canon.Lemmas.LieSuper.Kac.RootDatum

/-!
# Isotropic systems

An isotropic system is a finite set `X` of vectors of length zero for a symmetric bilinear
form, connected by its non-zero pairings, such that for two members `x`, `y` with
`(x, y) ≠ 0` every member `u` has `(u, y) - (u, x) = n (x, y)` with `n ∈ {0, 1, -1}` and
`u - n (x - y)` again a member.  This file studies such sets: the possible pairings in a
triangle and at a corner, and the case of a triangle that is not equilateral, where `X`
consists of the vectors `ε ± δ j` of an orthogonal frame.  In a root datum all of whose odd
roots have length zero, the odd roots congruent to an odd root outside the span of the even
roots, modulo this span, form an isotropic system
(`LieSuperalgebraB.SuperRootDatum.isIsotropicSystem_oddCoset`).

## Main definitions and statements

* `LieSuperalgebraB.IsIsotropicSystem B X`: the set `X` with the pairing `B`.
* `LieSuperalgebraB.IsIsotropicSystem.triangle`: the pairings of three members that are
  pairwise not orthogonal are equal, or one is twice each of the two others.
* `LieSuperalgebraB.IsIsotropicSystem.corner`: two orthogonal members not orthogonal to a third
  member `x` have opposite pairings with `x`, and complete a rectangle.
* `LieSuperalgebraB.IsIsotropicSystem.exists_frame`: the shape of a system with a triangle that
  is not equilateral.
-/

namespace LieSuperalgebraB

variable {K : Type*} [Field K] {V : Type*} [AddCommGroup V] [Module K V]

/-- An **isotropic system**: a finite set `X` of vectors of length zero for a symmetric pairing
`B` such that, for two members `x`, `y` with `(x, y) ≠ 0`, every member `u` has
`(u, y) - (u, x) = n (x, y)` with `n ∈ {0, 1, -1}` and `u - n (x - y)` is again a member (the
reflection in `x - y` preserves `X`), and such that `X` is connected under the relation
`(x, y) ≠ 0`. -/
structure IsIsotropicSystem (B : LinearMap.BilinForm K V) (X : Set V) : Prop where
  finite : X.Finite
  symm : ∀ u v : V, B u v = B v u
  isotropic : ∀ x ∈ X, B x x = 0
  rule : ∀ x ∈ X, ∀ y ∈ X, ∀ u ∈ X, B x y ≠ 0 →
    B u y = B u x ∨ (B u y - B u x = B x y ∧ u - (x - y) ∈ X) ∨
      (B u y - B u x = -B x y ∧ u + (x - y) ∈ X)
  connected : ∀ S : Set V, (∃ x ∈ X, x ∈ S) →
    (∀ x ∈ X, x ∈ S → ∀ y ∈ X, B x y ≠ 0 → y ∈ S) → X ⊆ S

namespace IsIsotropicSystem

variable {B : LinearMap.BilinForm K V} {X : Set V}

/-- The three possible values of `(u, y) - (u, x)` for members `x`, `y` with `(x, y) ≠ 0`. -/
theorem sub_eq_cases (h : IsIsotropicSystem B X) {x y u : V} (hx : x ∈ X) (hy : y ∈ X)
    (hu : u ∈ X) (hxy : B x y ≠ 0) :
    B u y - B u x = 0 ∨ B u y - B u x = B x y ∨ B u y - B u x = -B x y := by
  rcases h.rule x hx y hy u hu hxy with h0 | h0 | h0
  · exact Or.inl (sub_eq_zero.2 h0)
  · exact Or.inr (Or.inl h0.1)
  · exact Or.inr (Or.inr h0.1)

variable [CharZero K]

/-- If `(u, y) - (u, x) = (x, y) ≠ 0` then `u - (x - y)` is a member. -/
theorem sub_sub_mem (h : IsIsotropicSystem B X) {x y u : V} (hx : x ∈ X) (hy : y ∈ X)
    (hu : u ∈ X) (hxy : B x y ≠ 0) (huv : B u y - B u x = B x y) : u - (x - y) ∈ X := by
  rcases h.rule x hx y hy u hu hxy with h0 | h0 | h0
  · exact absurd (by grind) hxy
  · exact h0.2
  · exact absurd (by grind) hxy

/-- If `(u, y) - (u, x) = -(x, y) ≠ 0` then `u + (x - y)` is a member. -/
theorem add_sub_mem (h : IsIsotropicSystem B X) {x y u : V} (hx : x ∈ X) (hy : y ∈ X)
    (hu : u ∈ X) (hxy : B x y ≠ 0) (huv : B u y - B u x = -B x y) : u + (x - y) ∈ X := by
  rcases h.rule x hx y hy u hu hxy with h0 | h0 | h0
  · exact absurd (by grind) hxy
  · exact absurd (by grind) hxy
  · exact h0.2

/-- Three members with non-zero mutual pairings form an equilateral triangle, or one pairing
is twice each of the two others. -/
theorem triangle (h : IsIsotropicSystem B X) {x y z : V} (hx : x ∈ X) (hy : y ∈ X) (hz : z ∈ X)
    (hxy : B x y ≠ 0) (hyz : B y z ≠ 0) (hxz : B x z ≠ 0) :
    (B x y = B y z ∧ B x z = B y z) ∨ (B x y = 2 * B y z ∧ B x z = B y z) ∨
      (B y z = 2 * B x y ∧ B x z = B x y) ∨ (B x z = 2 * B x y ∧ B y z = B x y) := by
  have h1 := h.sub_eq_cases hx hy hz hxy
  have h2 := h.sub_eq_cases hy hz hx hyz
  have h3 := h.sub_eq_cases hx hz hy hxz
  have e1 := h.symm z y
  have e2 := h.symm z x
  have e3 := h.symm y x
  grind

/-- Two members `y ≠ y'` with `(y, y') = 0` cannot have the same non-zero pairing with a third
member: the system would contain the infinitely many vectors `y + k (y' - y)`. -/
theorem false_of_eq_of_eq_zero (h : IsIsotropicSystem B X) {x y y' : V} (hx : x ∈ X) (hy : y ∈ X)
    (hy' : y' ∈ X) (hxy : B x y ≠ 0) (hxy' : B x y' = B x y) (hyy' : B y y' = 0)
    (hne : y ≠ y') : False := by
  have hxx := h.isotropic x hx
  have hyy := h.isotropic y hy
  have hy'y' := h.isotropic y' hy'
  have hw : x + (y' - y) ∈ X := by
    have := h.add_sub_mem hx hy hy' hxy (by rw [h.symm y' y, h.symm y' x, hyy', hxy']; ring)
    have e : x + (y' - y) = y' + (x - y) := by abel
    rwa [e]
  have key : ∀ k : ℕ, y + k • (y' - y) ∈ X := by
    intro k
    induction k with
    | zero => simpa using hy
    | succ k ih =>
      have hux : B (y + k • (y' - y)) x = B x y := by
        simp only [map_add, map_sub, map_nsmul, LinearMap.add_apply, LinearMap.sub_apply,
          LinearMap.smul_apply, h.symm y x, h.symm y' x, hxy']
        simp
      have hwx : B (x + (y' - y)) x = 0 := by
        simp only [map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply, h.symm y x,
          h.symm y' x, hxy', hxx]
        simp
      have hwu : B (x + (y' - y)) (y + k • (y' - y)) = B x y := by
        simp only [map_add, map_sub, map_nsmul, LinearMap.add_apply, LinearMap.sub_apply,
          h.symm y' y, hyy', hyy, hy'y', hxy']
        simp
      have := h.add_sub_mem ih hx hw (by rw [hux]; exact hxy) (by rw [hwx, hwu, hux]; ring)
      have e : y + (k + 1) • (y' - y) = x + (y' - y) + (y + k • (y' - y) - x) := by
        rw [add_smul, one_smul]; abel
      rwa [e]
  have hv : y' - y ≠ 0 := sub_ne_zero.2 (Ne.symm hne)
  have hinj : Function.Injective fun k : ℕ => y + k • (y' - y) := by
    intro k l hkl
    have h1 : (k : K) • (y' - y) = (l : K) • (y' - y) := by
      simpa [Nat.cast_smul_eq_nsmul] using hkl
    exact Nat.cast_injective (smul_left_injective K hv h1)
  exact Set.infinite_of_injective_forall_mem hinj key h.finite

/-- Two members `y ≠ y'` with `(y, y') = 0`, both paired non-trivially with a member `x`, have
opposite pairings with `x`, and `y + y' - x` is a member. -/
theorem corner (h : IsIsotropicSystem B X) {x y y' : V} (hx : x ∈ X) (hy : y ∈ X) (hy' : y' ∈ X)
    (hxy : B x y ≠ 0) (hxy' : B x y' ≠ 0) (hyy' : B y y' = 0) (hne : y ≠ y') :
    B x y' = -B x y ∧ y + y' - x ∈ X := by
  have e1 := h.symm y' y
  have e2 := h.symm y' x
  rcases h.sub_eq_cases hx hy hy' hxy with h0 | h0 | h0
  · exact absurd (by grind) hxy'
  · refine ⟨by grind, ?_⟩
    have := h.sub_sub_mem hx hy hy' hxy h0
    have e : y + y' - x = y' - (x - y) := by abel
    rwa [e]
  · exact (h.false_of_eq_of_eq_zero hx hy hy' hxy (by grind) hyy' hne).elim

/-- **A long pair.**  If `(x, y) = 2 q` and `(x, z) = (y, z) = q ≠ 0`, then every other member
`u` paired non-trivially with `x` has `(x, u) = (y, u) = q`. -/
theorem long_eq (h : IsIsotropicSystem B X) {x y z u : V} {q : K} (hx : x ∈ X) (hy : y ∈ X)
    (hz : z ∈ X) (hu : u ∈ X) (hq : q ≠ 0) (hxy : B x y = 2 * q) (hxz : B x z = q)
    (hyz : B y z = q) (huy : u ≠ y) (hxu : B x u ≠ 0) : B x u = q ∧ B y u = q := by
  have hxx := h.isotropic x hx
  have hzz := h.isotropic z hz
  have hxy0 : B x y ≠ 0 := by rw [hxy]; simpa using hq
  have hxz0 : B x z ≠ 0 := by rw [hxz]; exact hq
  have hyz0 : B y z ≠ 0 := by rw [hyz]; exact hq
  have s1 := h.symm y x
  have s2 := h.symm z x
  have s3 := h.symm z y
  have s4 := h.symm z u
  by_cases hyu : B y u = 0
  · have hc := (h.corner hx hy hu hxy0 hxu hyu (Ne.symm huy)).1
    have huz : u ≠ z := by
      rintro rfl
      exact hq (by rw [← hyz, hyu])
    by_cases huz0 : B u z = 0
    · have hc2 := (h.corner hx hz hu hxz0 hxu (by rw [s4, huz0]) (Ne.symm huz)).1
      exact absurd (by grind) hq
    · have ht := h.triangle hx hu hz hxu huz0 hxz0
      exact absurd (by grind) hq
  · have ht := h.triangle hx hy hu hxy0 hyu hxu
    by_cases huz : u = z
    · subst huz; exact ⟨hxz, hyz⟩
    by_cases huz0 : B u z = 0
    · have hc2 := (h.corner hx hz hu hxz0 hxu (by rw [s4, huz0]) (Ne.symm huz)).1
      grind
    · have ht2 := h.triangle hx hu hz hxu huz0 hxz0
      have ht3 := h.triangle hy hu hz hyu huz0 hyz0
      by_cases hbad : B x u = 2 * q ∧ B y u = 2 * q
      · exfalso
        obtain ⟨hxu2, hyu2⟩ := hbad
        have huzq : B u z = q := by grind
        have hw : y + (x - z) ∈ X := h.add_sub_mem hx hz hy hxz0 (by grind)
        have hwz : B (y + (x - z)) z = 2 * q := by
          simp only [map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply]
          grind
        have hwu : B (y + (x - z)) u = 3 * q := by
          simp only [map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply]
          grind
        have ht' : y + (x - z) + (u - z) ∈ X :=
          h.add_sub_mem hu hz hw huz0 (by rw [hwz, hwu, huzq]; ring)
        have hxt : B x (y + (x - z) + (u - z)) = 2 * q := by
          simp only [map_add, map_sub]
          grind
        have hzt : B z (y + (x - z) + (u - z)) = 3 * q := by
          simp only [map_add, map_sub]
          grind
        have hzx : B z x = q := by rw [s2, hxz]
        have ht4 := h.triangle hz hx ht' (by rw [hzx]; exact hq)
          (by rw [hxt]; simpa using hq) (by rw [hzt]; simpa using hq)
        exact absurd (by grind) hq
      · grind

/-- The partner of a member `u` with respect to a long pair `x`, `y`: the member `x + y - u`,
which forms a long pair with `u`. -/
theorem long_partner (h : IsIsotropicSystem B X) {x y u : V} {q : K} (hx : x ∈ X) (hy : y ∈ X)
    (hu : u ∈ X) (hq : q ≠ 0) (hxy : B x y = 2 * q) (hxu : B x u = q) (hyu : B y u = q) :
    x + y - u ∈ X ∧ B u (x + y - u) = 2 * q ∧ B (x + y - u) x = q := by
  have hxx := h.isotropic x hx
  have huu := h.isotropic u hu
  have s1 := h.symm y x
  have s2 := h.symm u x
  have s3 := h.symm u y
  refine ⟨?_, ?_, ?_⟩
  · have := h.add_sub_mem hx hu hy (by rw [hxu]; exact hq) (by grind)
    have e : x + y - u = y + (x - u) := by abel
    rwa [e]
  · simp only [map_add, map_sub]
    grind
  · simp only [map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply]
    grind

/-- If the system has a long pair, every member belongs to a long pair. -/
theorem exists_long (h : IsIsotropicSystem B X) {x y z : V} {q : K} (hx : x ∈ X) (hy : y ∈ X)
    (hz : z ∈ X) (hq : q ≠ 0) (hxy : B x y = 2 * q) (hxz : B x z = q) (hyz : B y z = q) :
    ∀ v ∈ X, ∃ v' ∈ X, ∃ w ∈ X, ∃ r : K, r ≠ 0 ∧ B v v' = 2 * r ∧ B v w = r ∧ B v' w = r := by
  intro v hv
  have hsub := h.connected
    {v | ∃ v' ∈ X, ∃ w ∈ X, ∃ r : K, r ≠ 0 ∧ B v v' = 2 * r ∧ B v w = r ∧ B v' w = r}
    ⟨x, hx, y, hy, z, hz, q, hq, hxy, hxz, hyz⟩ ?_
  · exact hsub hv
  · rintro v hv ⟨v', hv', w, hw, r, hr, hvv', hvw, hv'w⟩ m hm hvm
    by_cases hmv' : m = v'
    · subst hmv'
      exact ⟨v, hv, w, hw, r, hr, by rw [h.symm, hvv'], hv'w, hvw⟩
    · obtain ⟨h1, h2⟩ := h.long_eq hv hv' hw hm hr hvv' hvw hv'w hmv' hvm
      obtain ⟨h3, h4, h5⟩ := h.long_partner hv hv' hm hr hvv' h1 h2
      exact ⟨v + v' - m, h3, v, hv, r, hr, h4, by rw [h.symm, h1], h5⟩

/-- In a system with a long pair `x`, `y`, every member other than `x` is paired
non-trivially with `x`. -/
theorem long_ne_zero (h : IsIsotropicSystem B X) {x y z : V} {q : K} (hx : x ∈ X) (hy : y ∈ X)
    (hz : z ∈ X) (hq : q ≠ 0) (hxy : B x y = 2 * q) (hxz : B x z = q) (hyz : B y z = q) :
    ∀ u ∈ X, u ≠ x → B x u ≠ 0 := by
  intro u hu hux
  have hsub := h.connected {v | v = x ∨ B x v ≠ 0} ⟨x, hx, Or.inl rfl⟩ ?_
  · exact (hsub hu).resolve_left hux
  · rintro v hv hvx m hm hvm
    rcases hvx with rfl | hvx
    · exact Or.inr hvm
    · by_contra hcon
      obtain ⟨hmx, hxm⟩ := not_or.1 hcon
      have hxm := not_not.1 hxm
      have hvx' : B v x ≠ 0 := by rw [h.symm]; exact hvx
      have hc := (h.corner hv hx hm hvx' hvm hxm (Ne.symm hmx)).1
      obtain ⟨v', hv', w, hw, r, hr, hvv', hvw, hv'w⟩ := h.exists_long hx hy hz hq hxy hxz hyz v hv
      have e1 : B v x = r ∨ B v x = 2 * r := by
        by_cases hxv' : x = v'
        · subst hxv'; exact Or.inr hvv'
        · exact Or.inl (h.long_eq hv hv' hw hx hr hvv' hvw hv'w hxv' hvx').1
      have e2 : B v m = r ∨ B v m = 2 * r := by
        by_cases hmv' : m = v'
        · subst hmv'; exact Or.inr hvv'
        · exact Or.inl (h.long_eq hv hv' hw hm hr hvv' hvw hv'w hmv' hvm).1
      exact absurd (by grind) hr

/-- **The frame of a long pair.**  In a system with a long pair `x`, `y` of pairing
`2 q`, every member `u` has the partner `x + y - u` at pairing `2 q`, and any two distinct members
that are not partners have pairing `q`. -/
theorem long_structure (h : IsIsotropicSystem B X) {x y z : V} {q : K} (hx : x ∈ X) (hy : y ∈ X)
    (hz : z ∈ X) (hq : q ≠ 0) (hxy : B x y = 2 * q) (hxz : B x z = q) (hyz : B y z = q) :
    (∀ u ∈ X, x + y - u ∈ X ∧ B u (x + y - u) = 2 * q) ∧
      ∀ u ∈ X, ∀ w ∈ X, u ≠ w → w ≠ x + y - u → B u w = q := by
  have hyx : B y x = 2 * q := by rw [h.symm, hxy]
  have hxne : x ≠ y := by
    rintro rfl
    rw [h.isotropic x hx] at hxy
    exact hq (by grind)
  have key : ∀ u ∈ X, u ≠ x → u ≠ y → B x u = q ∧ B y u = q := by
    intro u hu hux huy
    have h1 := h.long_ne_zero hx hy hz hq hxy hxz hyz u hu hux
    exact h.long_eq hx hy hz hu hq hxy hxz hyz huy h1
  refine ⟨?_, ?_⟩
  · intro u hu
    by_cases hux : u = x
    · subst hux
      have e : u + y - u = y := by abel
      rw [e]; exact ⟨hy, hxy⟩
    by_cases huy : u = y
    · subst huy
      have e : x + u - u = x := by abel
      rw [e]; exact ⟨hx, hyx⟩
    obtain ⟨h1, h2⟩ := key u hu hux huy
    obtain ⟨h3, h4, -⟩ := h.long_partner hx hy hu hq hxy h1 h2
    exact ⟨h3, h4⟩
  · intro u hu w hw huw hwu
    by_cases hux : u = x
    · subst hux
      have hwy : w ≠ y := by
        rintro rfl; apply hwu; abel
      exact (key w hw (Ne.symm huw) hwy).1
    by_cases huy : u = y
    · subst huy
      have hwx : w ≠ x := by
        rintro rfl; apply hwu; abel
      exact (key w hw hwx (Ne.symm huw)).2
    obtain ⟨h1, h2⟩ := key u hu hux huy
    obtain ⟨h3, h4, h5⟩ := h.long_partner hx hy hu hq hxy h1 h2
    have h6 : B u x = q := by rw [h.symm, h1]
    have hwu0 := h.long_ne_zero hu h3 hx hq h4 h6 h5 w hw (Ne.symm huw)
    exact (h.long_eq hu h3 hx hw hq h4 h6 h5 hwu hwu0).1

/-- **Frame shape.**  A system with a triangle that is not equilateral consists of the vectors
`ε ± δ j` for a vector `ε` of length `c` and at least two orthogonal vectors `δ j` of length
`-c`, orthogonal to `ε`. -/
theorem exists_frame (h : IsIsotropicSystem B X) {x y z : V} (hx : x ∈ X) (hy : y ∈ X)
    (hz : z ∈ X) (hyz : B y z ≠ 0) (hxy : B x y = 2 * B y z) (hxz : B x z = B y z) :
    ∃ (n : ℕ) (ε : V) (δ : Fin n → V) (c : K), c ≠ 0 ∧ 2 ≤ n ∧ B ε ε = c ∧
      (∀ j, B ε (δ j) = 0) ∧ (∀ j l, B (δ j) (δ l) = if j = l then -c else 0) ∧
      ∀ v, v ∈ X ↔ ∃ j, v = ε + δ j ∨ v = ε - δ j := by
  obtain ⟨q, hyzq⟩ : ∃ q : K, B y z = q := ⟨_, rfl⟩
  rw [hyzq] at hxy hxz
  have hq : q ≠ 0 := hyzq ▸ hyz
  clear hyz
  have hyz := hyzq
  classical
  obtain ⟨hpart, hval⟩ := h.long_structure hx hy hz hq hxy hxz hyz
  have hyx : B y x = 2 * q := by rw [h.symm, hxy]
  have hxne : x ≠ y := by
    rintro rfl
    rw [h.isotropic x hx] at hxy
    exact hq (by grind)
  obtain ⟨ε, hε⟩ : ∃ ε : V, ε = (2 : K)⁻¹ • (x + y) := ⟨_, rfl⟩
  have hε2 : ε + ε = x + y := by
    rw [hε, ← add_smul, ← two_mul, mul_inv_cancel₀ (two_ne_zero), one_smul]
  have hεu : ∀ u ∈ X, B ε u = q := by
    intro u hu
    have e : B ε u = 2⁻¹ * (B x u + B y u) := by
      rw [hε]; simp only [map_smul, map_add, LinearMap.smul_apply, LinearMap.add_apply,
        smul_eq_mul]
    rw [e]
    by_cases hux : u = x
    · subst hux; rw [h.isotropic u hx, hyx, zero_add, inv_mul_cancel_left₀ two_ne_zero]
    by_cases huy : u = y
    · subst huy; rw [h.isotropic u hy, hxy, add_zero, inv_mul_cancel_left₀ two_ne_zero]
    have h1 : B x u = q := hval x hx u hu (Ne.symm hux) (by
      intro e; apply huy; rw [e]; abel)
    have h2 : B y u = q := hval y hy u hu (Ne.symm huy) (by
      intro e; apply hux; rw [e]; abel)
    rw [h1, h2, ← two_mul, inv_mul_cancel_left₀ two_ne_zero]
  have huε : ∀ u ∈ X, B u ε = q := fun u hu => by rw [h.symm, hεu u hu]
  have hεε : B ε ε = q := by
    have e : B ε ε + B ε ε = q + q := by
      rw [← map_add, hε2, map_add, hεu x hx, hεu y hy]
    exact mul_left_cancel₀ (two_ne_zero (α := K)) (by linear_combination e)
  have hsub : ∀ u ∈ X, ∀ w ∈ X, B (u - ε) (w - ε) = B u w - q := by
    intro u hu w hw
    simp only [map_sub, LinearMap.sub_apply, huε u hu, hεu w hw, hεε]
    ring
  have hneg : ∀ u ∈ X, -(u - ε) = (x + y - u) - ε := by
    intro u _
    rw [← hε2]; abel
  have hnn : ∀ u ∈ X, u - ε ≠ -(u - ε) := by
    intro u hu e
    rw [hneg u hu] at e
    have e' : u = x + y - u := sub_left_injective e
    have := (hpart u hu).2
    rw [← e', h.isotropic u hu] at this
    exact hq (by grind)
  let _ : LinearOrder V := IsWellOrder.linearOrder (WellOrderingRel (α := V))
  obtain ⟨S, hS⟩ : ∃ S : Finset V, S = (h.finite.toFinset.image fun u => u - ε).filter
      fun t => -t < t := ⟨_, rfl⟩
  have hSmem : ∀ t, t ∈ S ↔ (∃ u ∈ X, t = u - ε) ∧ -t < t := by
    intro t
    rw [hS, Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨⟨u, hu, rfl⟩, h2⟩
      exact ⟨⟨u, h.finite.mem_toFinset.1 hu, rfl⟩, h2⟩
    · rintro ⟨⟨u, hu, rfl⟩, h2⟩
      exact ⟨⟨u, h.finite.mem_toFinset.2 hu, rfl⟩, h2⟩
  obtain ⟨δ, hδ⟩ : ∃ δ : Fin S.card → V, δ = fun j => ((S.equivFin.symm j : S) : V) :=
    ⟨_, rfl⟩
  have hδmem : ∀ j, (∃ u ∈ X, δ j = u - ε) ∧ -δ j < δ j := by
    intro j
    rw [hδ]
    exact (hSmem _).1 (S.equivFin.symm j).2
  have hδinj : Function.Injective δ := by
    rw [hδ]
    exact Subtype.val_injective.comp S.equivFin.symm.injective
  have hδsurj : ∀ u ∈ X, ∃ j, u - ε = δ j ∨ u - ε = -δ j := by
    intro u hu
    rcases lt_trichotomy (-(u - ε)) (u - ε) with hlt | heq | hgt
    · have hm : u - ε ∈ S := (hSmem _).2 ⟨⟨u, hu, rfl⟩, hlt⟩
      refine ⟨S.equivFin ⟨u - ε, hm⟩, Or.inl ?_⟩
      rw [hδ]; simp
    · exact absurd heq.symm (hnn u hu)
    · have hm : -(u - ε) ∈ S := (hSmem _).2
        ⟨⟨x + y - u, (hpart u hu).1, hneg u hu⟩, by rw [neg_neg]; exact hgt⟩
      refine ⟨S.equivFin ⟨-(u - ε), hm⟩, Or.inr ?_⟩
      rw [hδ]; simp
  refine ⟨S.card, ε, δ, q, hq, ?_, hεε, ?_, ?_, ?_⟩
  · obtain ⟨j, hj⟩ := hδsurj x hx
    obtain ⟨l, hl⟩ := hδsurj z hz
    have hzx : z ≠ x := by
      rintro rfl
      rw [h.isotropic z hx] at hxz
      exact hq hxz.symm
    have hzy : z ≠ y := by
      rintro rfl
      rw [h.isotropic z hy] at hyz
      exact hq hyz.symm
    have hjl : j ≠ l := by
      rintro rfl
      have e : z - ε = x - ε ∨ z - ε = -(x - ε) := by
        rcases hj with hj | hj <;> rcases hl with hl | hl
        · exact Or.inl (hl.trans hj.symm)
        · exact Or.inr (by rw [hl, hj])
        · exact Or.inr (by rw [hl, hj, neg_neg])
        · exact Or.inl (hl.trans hj.symm)
      rcases e with e | e
      · exact hzx (sub_left_injective e)
      · rw [hneg x hx] at e
        apply hzy
        have := sub_left_injective e
        rw [this]; abel
    by_contra hn
    apply hjl
    apply Fin.ext
    have h1 := j.isLt
    have h2 := l.isLt
    omega
  · intro j
    obtain ⟨⟨u, hu, hju⟩, -⟩ := hδmem j
    rw [hju, map_sub, hεu u hu, hεε, sub_self]
  · intro j l
    obtain ⟨⟨u, hu, hju⟩, hjlt⟩ := hδmem j
    obtain ⟨⟨w, hw, hlw⟩, hllt⟩ := hδmem l
    rw [hju, hlw, hsub u hu w hw]
    by_cases hjl : j = l
    · subst hjl
      have : u = w := sub_left_injective (hju.symm.trans hlw)
      subst this
      rw [if_pos rfl, h.isotropic u hu]; ring
    · rw [if_neg hjl]
      have huw : u ≠ w := by
        rintro rfl
        exact hjl (hδinj (hju.trans hlw.symm))
      have hwu : w ≠ x + y - u := by
        intro e
        have e2 : δ l = -δ j := by rw [hlw, hju, hneg u hu, e]
        rw [e2, neg_neg] at hllt
        exact lt_asymm hllt hjlt
      rw [hval u hu w hw huw hwu]; ring
  · intro v
    constructor
    · intro hv
      obtain ⟨j, hj | hj⟩ := hδsurj v hv
      · exact ⟨j, Or.inl (by rw [← hj]; abel)⟩
      · exact ⟨j, Or.inr (by rw [sub_eq_add_neg ε, ← hj]; abel)⟩
    · rintro ⟨j, rfl | rfl⟩
      · obtain ⟨⟨u, hu, hju⟩, -⟩ := hδmem j
        rw [hju]
        have e : ε + (u - ε) = u := by abel
        rw [e]; exact hu
      · obtain ⟨⟨u, hu, hju⟩, -⟩ := hδmem j
        rw [hju]
        have e : ε - (u - ε) = x + y - u := by rw [← hε2]; abel
        rw [e]; exact (hpart u hu).1

end IsIsotropicSystem

end LieSuperalgebraB
