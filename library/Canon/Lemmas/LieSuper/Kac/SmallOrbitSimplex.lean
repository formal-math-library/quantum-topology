/-
Small orbits of a root set: an orbit without opposite pairs is the set of vertices of a simplex.
-/
import Canon.Lemmas.LieSuper.Kac.SmallOrbitRoots
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.NormNum

/-!
# Small orbits without opposite pairs are simplices

Let `Phi` be a reduced irreducible root set for a symmetric bilinear form `B` over a field of
characteristic zero and `X` a small orbit of `Phi` all of whose Cartan numbers against the
roots are `0`, `1` or `-1`.  If `X` contains no pair of opposite vectors, then `X` is the set
of vertices of a simplex centred at the origin and `Phi` is the set of differences of two
distinct vertices, as for the root set of type `A` and the weights of its standard
representation.

The point is that the pairing of a vertex `z` with the root `x - y`, for two further vertices
`x` and `y`, vanishes.  If it were `1`, the four vertices `x`, `y`, `z` and `z - (x - y)` would
form a square whose sides `x - y` and `x - z` are orthogonal roots of the same length; every
vertex then pairs in the same way with the centre of the square, and as the sum of `X`
vanishes the centre is orthogonal to `X`, hence zero: `y` and `z` are opposite.

## Main statement

* `SmallOrbit.IsSmallOrbit.isSimplexShape`: the simplex case of the classification of small
  orbits.
-/

namespace SmallOrbit

variable {k : Type*} [Field k] {V : Type*} [AddCommGroup V] [Module k V]
  {B : LinearMap.BilinForm k V} {Phi X : Finset V}

/-- A scalar that is `0`, `1` or `-1` is such an integer. -/
private theorem exists_int_of_cases {c : k} (hc : c = 0 ∨ c = 1 ∨ c = -1) :
    ∃ n : ℤ, (n = 0 ∨ n = 1 ∨ n = -1) ∧ c = n := by
  rcases hc with rfl | rfl | rfl
  · exact ⟨0, Or.inl rfl, by simp⟩
  · exact ⟨1, Or.inr (Or.inl rfl), by simp⟩
  · exact ⟨-1, Or.inr (Or.inr rfl), by simp⟩

/-- In a small orbit without opposite pairs, the difference of two distinct members is a
root. -/
private theorem IsSmallOrbit.sub_mem (hX : IsSmallOrbit B Phi X) (hneg : ∀ x ∈ X, -x ∉ X)
    {x y : V} (hx : x ∈ X) (hy : y ∈ X) (hxy : x ≠ y) : x - y ∈ Phi :=
  (hX.small x hx y hy hxy).resolve_right fun h0 =>
    hneg x hx (by rw [neg_eq_of_add_eq_zero_right h0]; exact hy)

/-- The square of the difference of two members of a small orbit. -/
private theorem IsSmallOrbit.form_sub_self (h : IsRootSet B Phi) (hX : IsSmallOrbit B Phi X)
    {t q : V} (ht : t ∈ X) (hq : q ∈ X) : B (t - q) (t - q) = 2 * (B t t - B t q) := by
  simp only [map_sub, LinearMap.sub_apply]
  rw [h.symm q t, hX.form_self_eq h hq ht]
  ring

variable [CharZero k]

/-- Two roots with Cartan number `2` one way have Cartan number `1` the other way. -/
private theorem IsRootSet.coef_eq_one_of_coef_eq_two (h : IsRootSet B Phi) {a b : V}
    (ha : a ∈ Phi) (hb : b ∈ Phi) (hab : a ≠ b) (hab' : a ≠ -b) (h2 : coef B a b = 2) :
    coef B b a = 1 := by
  obtain ⟨m, n, hm, hn, hmn, h0⟩ := h.coef_mul_coef_cases ha hb hab hab'
  have hm2 : m = 2 := by exact_mod_cast hm.symm.trans h2
  have hn0 : n ≠ 0 := fun hn0 => by
    have := h0.mpr hn0
    omega
  have hn1 : n = 1 := by
    rw [hm2] at hmn
    omega
  rw [hn, hn1, Int.cast_one]

/-- The square of a root is a rational multiple, one of `1`, `2`, `3`, `1 / 2`, `1 / 3`, of
the square of any other root. -/
private theorem IsRootSet.exists_rat_form_self (h : IsRootSet B Phi) {a b : V} (ha : a ∈ Phi)
    (hb : b ∈ Phi) :
    ∃ q : ℚ, (q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 1 / 2 ∨ q = 1 / 3) ∧ B a a = (q : k) * B b b := by
  rcases h.form_self_cases ha hb with e | e | e | e | e
  · exact ⟨1, by norm_num, by rw [e]; simp⟩
  · exact ⟨2, by norm_num, by rw [e]; simp⟩
  · exact ⟨1 / 2, by norm_num, by rw [e]; push_cast; ring⟩
  · exact ⟨3, by norm_num, by rw [e]; simp⟩
  · exact ⟨1 / 3, by norm_num, by rw [e]; push_cast; ring⟩

/-- In a small orbit with Cartan numbers `0`, `1`, `-1`, every root is the difference of two
distinct members. -/
private theorem IsSmallOrbit.exists_eq_sub (h : IsRootSet B Phi) (hX : IsSmallOrbit B Phi X)
    (hmin : ∀ x ∈ X, ∀ g ∈ Phi, coef B x g = 0 ∨ coef B x g = 1 ∨ coef B x g = -1) {g : V}
    (hg : g ∈ Phi) : ∃ x ∈ X, ∃ y ∈ X, x ≠ y ∧ g = x - y := by
  obtain ⟨x, hx, hxg⟩ := hX.exists_form_ne_zero h hg
  have hg0 := h.ne_zero g hg
  have hgne : g ≠ 0 := fun h0 => hg0 (by simp [h0])
  have hc := coef_mul_form hg0 x
  rcases hmin x hx g hg with h0 | h1 | h1
  · rw [h0, zero_mul] at hc
    exact absurd ((mul_eq_zero.mp hc.symm).resolve_left two_ne_zero) hxg
  · have hr : refl B g x = x - g := by rw [refl, h1, one_smul]
    refine ⟨x, hx, x - g, hr ▸ hX.refl_mem x hx g hg, fun hxx => hgne ?_, by abel⟩
    exact sub_eq_self.mp hxx.symm
  · have hr : refl B g x = x + g := by rw [refl, h1, neg_one_smul, sub_neg_eq_add]
    refine ⟨x + g, hr ▸ hX.refl_mem x hx g hg, x, hx, fun hxx => hgne ?_, by abel⟩
    exact add_eq_left.mp hxx

/-- If the squares of the roots `g₁` and `g₂` are `s` and `2 s`, the square of the difference
of two members `t`, `q` of a small orbit without opposite pairs is `0`, `s` or `2 s`, and it
vanishes only for `t = q`. -/
private theorem IsSmallOrbit.exists_int_form (h : IsRootSet B Phi) (hX : IsSmallOrbit B Phi X)
    (hneg : ∀ x ∈ X, -x ∉ X) {g₁ g₂ : V} (hg₁ : g₁ ∈ Phi) (hg₂ : g₂ ∈ Phi)
    (h12 : B g₂ g₂ = 2 * B g₁ g₁) {t q : V} (ht : t ∈ X) (hq : q ∈ X) :
    ∃ d : ℤ, 0 ≤ d ∧ d ≤ 2 ∧ 2 * (B t t - B t q) = d * B g₁ g₁ ∧ (d = 0 → t = q) := by
  by_cases htq : t = q
  · exact ⟨0, le_rfl, by norm_num, by rw [htq]; simp, fun _ => htq⟩
  have hr : t - q ∈ Phi := hX.sub_mem hneg ht hq htq
  have hn := hX.form_sub_self h ht hq
  obtain ⟨q₁, hq₁, e₁⟩ := h.exists_rat_form_self hr hg₁
  obtain ⟨q₂, hq₂, e₂⟩ := h.exists_rat_form_self hr hg₂
  have hs0 := h.ne_zero _ hg₁
  have hq12 : q₁ = 2 * q₂ := by
    have h3 : ((q₁ : k) - 2 * q₂) * B g₁ g₁ = 0 := by
      rw [h12] at e₂
      linear_combination e₂ - e₁
    have h4 := (mul_eq_zero.mp h3).resolve_right hs0
    have h5 : (q₁ : k) = ((2 * q₂ : ℚ) : k) := by
      push_cast
      linear_combination h4
    exact_mod_cast h5
  have hq : q₁ = 1 ∨ q₁ = 2 := by
    rcases hq₁ with rfl | rfl | rfl | rfl | rfl <;>
      rcases hq₂ with rfl | rfl | rfl | rfl | rfl <;> (try (norm_num at hq12; done)) <;>
      norm_num
  rcases hq with rfl | rfl
  · exact ⟨1, by norm_num, by norm_num, by rw [← hn, e₁]; simp,
      fun h0 => absurd h0 (by norm_num)⟩
  · exact ⟨2, by norm_num, by norm_num, by rw [← hn, e₁]; simp,
      fun h0 => absurd h0 (by norm_num)⟩

/-- A member `t` of a small orbit without opposite pairs is not at twice the square of the
root `x - y` from both `x` and `y`: the roots `t - x` and `t - y` would have Cartan number
`3 / 2`. -/
private theorem IsSmallOrbit.not_two_long (h : IsRootSet B Phi) (hX : IsSmallOrbit B Phi X)
    (hneg : ∀ x ∈ X, -x ∉ X) {t x y : V} (ht : t ∈ X) (hx : x ∈ X) (hy : y ∈ X) (hxy : x ≠ y)
    (h1 : B t t - B t x = B (x - y) (x - y)) (h2 : B t t - B t y = B (x - y) (x - y)) :
    False := by
  have hg : x - y ∈ Phi := hX.sub_mem hneg hx hy hxy
  have hs0 := h.ne_zero _ hg
  have htx : t ≠ x := fun e => hs0 (by rw [← h1, e, sub_self])
  have hty : t ≠ y := fun e => hs0 (by rw [← h2, e, sub_self])
  have hr1 := hX.sub_mem hneg ht hx htx
  have hr2 := hX.sub_mem hneg ht hy hty
  obtain ⟨n, hn⟩ := h.integral _ hr1 _ hr2
  have hc := coef_mul_form (h.ne_zero _ hr2) (t - x)
  rw [hn, hX.form_sub_self h ht hy] at hc
  have e : B (t - x) (t - y) = B t t - B t y - (B t x - B x y) := by
    simp only [map_sub, LinearMap.sub_apply]
    rw [h.symm x t]
    ring
  have hsg := hX.form_sub_self h hx hy
  have hat : B t t = B x x := hX.form_self_eq h ht hx
  have h3 : ((2 * n - 3 : ℤ) : k) * B (x - y) (x - y) = 0 := by
    push_cast
    rw [e] at hc
    linear_combination hc - (2 * (n : k) - 2) * h2 + 2 * h1 + hsg - 2 * hat
  have h4 : 2 * n - 3 = 0 := by exact_mod_cast (mul_eq_zero.mp h3).resolve_right hs0
  omega

/-- **The square.**  In a small orbit with Cartan numbers `0`, `1`, `-1` and without opposite
pairs, the Cartan number of a member `z` against the difference of two members `x ≠ y`, with
`z ≠ x`, is not `1`. -/
private theorem IsSmallOrbit.coef_sub_ne_one (h : IsRootSet B Phi) (hX : IsSmallOrbit B Phi X)
    (hmin : ∀ x ∈ X, ∀ g ∈ Phi, coef B x g = 0 ∨ coef B x g = 1 ∨ coef B x g = -1)
    (hneg : ∀ x ∈ X, -x ∉ X) {x y z : V} (hx : x ∈ X) (hy : y ∈ X) (hz : z ∈ X)
    (hxy : x ≠ y) (hxz : x ≠ z) : coef B z (x - y) ≠ 1 := by
  intro hc
  have hg : x - y ∈ Phi := hX.sub_mem hneg hx hy hxy
  have hh : x - z ∈ Phi := hX.sub_mem hneg hx hz hxz
  have hs0 : B (x - y) (x - y) ≠ 0 := h.ne_zero _ hg
  have hsg : B (x - y) (x - y) = 2 * (B x x - B x y) := hX.form_sub_self h hx hy
  have hzg : 2 * (B x z - B y z) = B (x - y) (x - y) := by
    have h1 := coef_mul_form hs0 z
    rw [hc, one_mul, map_sub (B z) x y, h.symm z x, h.symm z y] at h1
    exact h1.symm
  have hz' : z - (x - y) ∈ X := by
    have h1 := hX.refl_mem z hz _ hg
    rwa [refl, hc, one_smul] at h1
  -- the roots `x - y` and `x - z` are orthogonal
  have hgh : B (x - y) (x - z) = 0 := by
    have e : B (x - y) (x - z) = B x x - B x z - (B x y - B y z) := by
      simp only [map_sub, LinearMap.sub_apply]
      rw [h.symm y x]
      ring
    rw [e]
    linear_combination (-1 / 2 : k) * hsg - (1 / 2 : k) * hzg
  -- their sum is the root `x - (z - (x - y))`, of twice the square of `x - y`
  have hsum_eq : x - (z - (x - y)) = (x - y) + (x - z) := by abel
  have hghg : B ((x - y) + (x - z)) (x - y) = B (x - y) (x - y) := by
    rw [map_add, LinearMap.add_apply, h.symm (x - z) (x - y), hgh, add_zero]
  have hne' : x ≠ z - (x - y) := by
    intro hxz'
    have h0 : (x - y) + (x - z) = 0 := by
      rw [← hsum_eq, sub_eq_zero]
      exact hxz'
    rw [h0, map_zero, LinearMap.zero_apply] at hghg
    exact hs0 hghg.symm
  have hgh' : (x - y) + (x - z) ∈ Phi := hsum_eq ▸ hX.sub_mem hneg hx hz' hne'
  have hnorm' : B ((x - y) + (x - z)) ((x - y) + (x - z)) =
      B (x - y) (x - y) + B (x - z) (x - z) := by
    simp only [map_add, LinearMap.add_apply]
    rw [h.symm (x - z) (x - y), hgh]
    ring
  have hc2 : coef B ((x - y) + (x - z)) (x - y) = 2 := by
    unfold coef
    rw [hghg]
    field_simp
  have hc1 : coef B (x - y) ((x - y) + (x - z)) = 1 := by
    refine h.coef_eq_one_of_coef_eq_two hgh' hg (fun h1 => ?_) (fun h1 => ?_) hc2
    · exact h.ne_zero _ hh (by rw [add_eq_left.mp h1]; simp)
    · rw [h1, map_neg, LinearMap.neg_apply] at hghg
      exact hs0 (by linear_combination (-1 / 2 : k) * hghg)
  have hss : B (x - z) (x - z) = B (x - y) (x - y) := by
    have h1 := coef_mul_form (h.ne_zero _ hgh') (x - y)
    rw [hc1, one_mul, hnorm', map_add (B (x - y)), hgh] at h1
    linear_combination h1
  have h12 : B ((x - y) + (x - z)) ((x - y) + (x - z)) = 2 * B (x - y) (x - y) := by
    rw [hnorm', hss]
    ring
  -- every member of `X` pairs in the same way with `y + z`
  have hall : ∀ t ∈ X, B t y + B t z = 2 * B x x - B (x - y) (x - y) := by
    intro t ht
    have hat : B t t = B x x := hX.form_self_eq h ht hx
    obtain ⟨dx, hdx0, hdx2, edx, hdx⟩ := hX.exists_int_form h hneg hg hgh' h12 ht hx
    obtain ⟨dy, hdy0, hdy2, edy, -⟩ := hX.exists_int_form h hneg hg hgh' h12 ht hy
    obtain ⟨dz, hdz0, hdz2, edz, -⟩ := hX.exists_int_form h hneg hg hgh' h12 ht hz
    obtain ⟨dw, hdw0, hdw2, edw, -⟩ := hX.exists_int_form h hneg hg hgh' h12 ht hz'
    obtain ⟨u, hu, eu⟩ := exists_int_of_cases (hmin t ht _ hg)
    obtain ⟨v, hv, ev⟩ := exists_int_of_cases (hmin t ht _ hh)
    obtain ⟨w, hw, ew⟩ := exists_int_of_cases (hmin t ht _ hgh')
    have cu := coef_mul_form hs0 t
    have cv := coef_mul_form (h.ne_zero _ hh) t
    have cw := coef_mul_form (h.ne_zero _ hgh') t
    rw [eu, map_sub (B t) x y] at cu
    rw [ev, hss, map_sub (B t) x z] at cv
    rw [ew, h12, map_add (B t), map_sub (B t) x y, map_sub (B t) x z] at cw
    rw [map_sub (B t) z, map_sub (B t) x y] at edw
    have cast0 : ∀ n : ℤ, (n : k) * B (x - y) (x - y) = 0 → n = 0 := fun n hn => by
      exact_mod_cast (mul_eq_zero.mp hn).resolve_right hs0
    have r1 : dy - dx - u = 0 := cast0 _ (by push_cast; linear_combination -edy + edx - cu)
    have r2 : dz - dx - v = 0 := cast0 _ (by push_cast; linear_combination -edz + edx - cv)
    have r3 : dw - dx - u - v = 0 :=
      cast0 _ (by push_cast; linear_combination -edw + edx - cu - cv)
    have r4 : u + v - 2 * w = 0 := cast0 _ (by push_cast; linear_combination cu + cv - cw)
    have r5 : dx = 0 → u = 1 := by
      intro h0
      have htx := hdx h0
      rw [htx] at cu
      have h1 : u - 1 = 0 := cast0 _ (by push_cast; linear_combination cu - hsg)
      omega
    have r6 : ¬(dx = 2 ∧ dy = 2) := by
      rintro ⟨h2x, h2y⟩
      rw [h2x] at edx
      rw [h2y] at edy
      push_cast at edx edy
      exact hX.not_two_long h hneg ht hx hy hxy (by linear_combination edx / 2)
        (by linear_combination edy / 2)
    have r7 : dy + dz = 2 := by omega
    have r8 : ((dy : k) + dz) = 2 := by exact_mod_cast congrArg (Int.cast : ℤ → k) r7
    rw [hat] at edy edz
    linear_combination (-1 / 2 : k) * edy - (1 / 2 : k) * edz -
      (1 / 2 : k) * B (x - y) (x - y) * r8
  -- the sum of `X` is zero, so `y + z` is orthogonal to `X`, hence to the roots
  have hsum : (X.card : k) * (2 * B x x - B (x - y) (x - y)) = 0 := by
    have h1 : ∑ t ∈ X, (B t y + B t z) = B (∑ t ∈ X, t) y + B (∑ t ∈ X, t) z := by
      rw [map_sum, LinearMap.sum_apply, LinearMap.sum_apply, Finset.sum_add_distrib]
    rw [hX.sum_eq_zero h, map_zero, LinearMap.zero_apply, LinearMap.zero_apply, add_zero,
      Finset.sum_congr rfl hall, Finset.sum_const, nsmul_eq_mul] at h1
    exact h1
  have hcard : (X.card : k) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr hX.nonempty)
  have h2a : 2 * B x x - B (x - y) (x - y) = 0 := (mul_eq_zero.mp hsum).resolve_left hcard
  have hyz0 : y + z = 0 := by
    refine h.nondegenerate _ (Submodule.add_mem _ (hX.mem_span y hy) (hX.mem_span z hz))
      fun g' hg' => ?_
    obtain ⟨p, hp, q, hq, -, rfl⟩ := hX.exists_eq_sub h hmin hg'
    have hp' := hall p hp
    have hq' := hall q hq
    rw [h2a] at hp' hq'
    rw [map_sub (B (y + z)) p q, map_add B y z, LinearMap.add_apply, LinearMap.add_apply,
      h.symm y p, h.symm z p, h.symm y q, h.symm z q, hp', hq', sub_zero]
  exact hneg y hy (by rw [neg_eq_of_add_eq_zero_right hyz0]; exact hz)

/-- In a small orbit with Cartan numbers `0`, `1`, `-1` and without opposite pairs, a member
pairs in the same way with any two other members. -/
private theorem IsSmallOrbit.form_eq_of_ne (h : IsRootSet B Phi) (hX : IsSmallOrbit B Phi X)
    (hmin : ∀ x ∈ X, ∀ g ∈ Phi, coef B x g = 0 ∨ coef B x g = 1 ∨ coef B x g = -1)
    (hneg : ∀ x ∈ X, -x ∉ X) {x y z : V} (hx : x ∈ X) (hy : y ∈ X) (hz : z ∈ X)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) : B z x = B z y := by
  have hg : x - y ∈ Phi := hX.sub_mem hneg hx hy hxy
  have h1 := hX.coef_sub_ne_one h hmin hneg hx hy hz hxy hxz
  have h2 := hX.coef_sub_ne_one h hmin hneg hy hx hz hxy.symm hyz
  rw [← neg_sub x y, coef_neg_right] at h2
  have h0 : coef B z (x - y) = 0 := by
    rcases hmin z hz _ hg with h0 | h0 | h0
    · exact h0
    · exact absurd h0 h1
    · exact absurd (by rw [h0, neg_neg]) h2
  have h3 := coef_mul_form (h.ne_zero _ hg) z
  rw [h0, zero_mul, map_sub (B z) x y] at h3
  linear_combination (-1 / 2 : k) * h3

/-- **The simplex case of the small orbit theorem.**  A small orbit `X` of a root set `Phi`
whose Cartan numbers against the roots are `0`, `1` or `-1` and which contains no two
opposite vectors is the set of vertices of a simplex: `N + 1 ≥ 3` vectors of sum zero, of
square `N a` and mutual pairing `-a`, and the roots are the differences of two distinct
vertices. -/
theorem IsSmallOrbit.isSimplexShape (h : IsRootSet B Phi) (hX : IsSmallOrbit B Phi X)
    (hmin : ∀ x ∈ X, ∀ g ∈ Phi, coef B x g = 0 ∨ coef B x g = 1 ∨ coef B x g = -1)
    (hneg : ∀ x ∈ X, -x ∉ X) : IsSimplexShape B Phi X := by
  classical
  have hs := hX.sum_eq_zero h
  -- the sum of `X` is zero, so `X` has at least three members
  have h3 : 3 ≤ X.card := by
    by_contra hlt
    have hpos := Finset.card_pos.mpr hX.nonempty
    have h12 : X.card = 1 ∨ X.card = 2 := by omega
    rcases h12 with h1 | h2
    · obtain ⟨v, hv⟩ := Finset.card_eq_one.mp h1
      rw [hv, Finset.sum_singleton] at hs
      exact hX.ne_zero v (by rw [hv]; exact Finset.mem_singleton_self v) hs
    · obtain ⟨v, w, hvw, hv⟩ := Finset.card_eq_two.mp h2
      rw [hv, Finset.sum_pair hvw] at hs
      exact hneg v (by rw [hv]; simp) (by rw [neg_eq_of_add_eq_zero_right hs, hv]; simp)
  obtain ⟨N, hN⟩ : ∃ N, X.card = N + 1 := ⟨X.card - 1, by omega⟩
  have hN2 : 2 ≤ N := by omega
  -- an enumeration of `X`
  let e : Fin (N + 1) ≃ X := (X.equivFinOfCardEq hN).symm
  let x : Fin (N + 1) → V := fun i => (e i : V)
  have hxmem : ∀ i, x i ∈ X := fun i => (e i).2
  have hinj : Function.Injective x := Subtype.val_injective.comp e.injective
  have hXiff : ∀ v, v ∈ X ↔ ∃ i, v = x i := fun v =>
    ⟨fun hv => ⟨e.symm ⟨v, hv⟩, by simp [x]⟩, fun ⟨i, hi⟩ => hi ▸ hxmem i⟩
  have hsum : ∑ i, x i = 0 := by
    rw [← hs, ← Finset.sum_coe_sort X]
    exact e.sum_comp (fun v : X => (v : V))
  -- the pairing of two distinct members is constant
  have hoff : ∀ i j l, i ≠ j → i ≠ l → B (x i) (x j) = B (x i) (x l) := by
    intro i j l hij hil
    by_cases hjl : j = l
    · rw [hjl]
    · exact hX.form_eq_of_ne h hmin hneg (hxmem j) (hxmem l) (hxmem i) (hinj.ne hjl)
        (hinj.ne hij.symm) (hinj.ne hil.symm)
  obtain ⟨i₀, i₁, h01⟩ : ∃ i₀ i₁ : Fin (N + 1), i₀ ≠ i₁ :=
    ⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp [Fin.ext_iff]⟩
  have hconst : ∀ i j, i ≠ j → B (x i) (x j) = - -B (x i₀) (x i₁) := by
    intro i j hij
    rw [neg_neg]
    by_cases hi : i = i₀
    · rw [hi] at hij ⊢
      exact hoff _ _ _ hij h01
    · rw [hoff i j i₀ hij hi, h.symm, hoff i₀ i i₁ (Ne.symm hi) h01]
  -- the square of a member, from the vanishing of the sum
  have hnorm : ∀ i, B (x i) (x i) = N * -B (x i₀) (x i₁) := by
    intro i
    have h1 : B (x i) (∑ j, x j) = 0 := by rw [hsum, map_zero]
    rw [map_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
      Finset.sum_congr rfl (fun j hj => hconst i j (Finset.ne_of_mem_erase hj).symm),
      Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
      Fintype.card_fin, Nat.add_sub_cancel, nsmul_eq_mul] at h1
    linear_combination h1
  have hb0 : -B (x i₀) (x i₁) ≠ 0 := by
    intro hb0
    refine h.ne_zero _ (hX.sub_mem hneg (hxmem i₀) (hxmem i₁) (hinj.ne h01)) ?_
    simp only [map_sub, LinearMap.sub_apply]
    rw [hnorm, hnorm, hconst _ _ h01, hconst _ _ h01.symm, hb0]
    ring
  refine ⟨N, x, -B (x i₀) (x i₁), hN2, hb0, hinj, hsum, hnorm, hconst, hXiff,
    fun v => ⟨fun hv => ?_, ?_⟩⟩
  · obtain ⟨p, hp, q, hq, hpq, rfl⟩ := hX.exists_eq_sub h hmin hv
    obtain ⟨i, rfl⟩ := (hXiff p).mp hp
    obtain ⟨j, rfl⟩ := (hXiff q).mp hq
    exact ⟨i, j, fun hij => hpq (by rw [hij]), rfl⟩
  · rintro ⟨i, j, hij, rfl⟩
    exact hX.sub_mem hneg (hxmem i) (hxmem j) (hinj.ne hij)

end SmallOrbit
