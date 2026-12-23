/-
Small orbits of a root set that contain a root.
-/
import Canon.Lemmas.LieSuper.Kac.HalfSystem
import Canon.Lemmas.LieSuper.Kac.SmallOrbitRoots
import Mathlib.Tactic.NormNum

/-!
# Small orbits that contain a root

Let `X` be a small orbit of a reduced irreducible root set `Phi` and suppose that one member of
`X` is a root.  Then `X` consists of roots of one square `a` and is stable under `x ↦ -x`, the
sum and the difference of two members that are neither equal nor opposite are roots, and two
such members are orthogonal or pair to `± a / 2`.  The two cases do not occur together: a root
`x - y` of square `2 a` and a root `x + z` of square `3 a` would have a Cartan number that is
not an integer.  If all pairs are orthogonal, `X` is an orthogonal frame with its opposites and
`Phi` is the root set of type `B` on it; otherwise `X` consists of the six short roots of a
root set of type `G₂`.

## Main statement

* `SmallOrbit.IsSmallOrbit.isFrameShapeB_or_isHexagonShape`: a small orbit with a member that
  is a root has the shape `SmallOrbit.IsFrameShapeB` or `SmallOrbit.IsHexagonShape`.
-/

namespace SmallOrbit

variable {k : Type*} [Field k] {V : Type*} [AddCommGroup V] [Module k V]

variable {B : LinearMap.BilinForm k V} {Phi X : Finset V}

/-- The reflection of the opposite of a vector. -/
private theorem refl_neg (g v : V) : refl B g (-v) = -refl B g v := by
  rw [refl, refl, coef_neg, neg_smul]
  abel

/-- A root that is a multiple of a root is that root or its opposite. -/
private theorem IsRootSet.eq_or_eq_neg_of_smul (h : IsRootSet B Phi) {g b : V} {c : k}
    (hg : g ∈ Phi) (hb : b ∈ Phi) (hbg : b = c • g) : b = g ∨ b = -g := by
  rcases h.reduced g hg c (hbg ▸ hb) with rfl | rfl
  · left
    rw [hbg, one_smul]
  · right
    rw [hbg, neg_one_smul]

/-- The members of a small orbit that contains a root are roots. -/
private theorem IsSmallOrbit.subset_of_mem (hX : IsSmallOrbit B Phi X) (h : IsRootSet B Phi)
    {x₀ : V} (hx₀ : x₀ ∈ X) (hroot : x₀ ∈ Phi) : ∀ x ∈ X, x ∈ Phi :=
  hX.transitive {v | v ∈ Phi} ⟨x₀, hx₀, hroot⟩ fun x _ hx g hg => h.refl_mem x hx g hg

/-- The opposite of a member of a small orbit that is a root is a member. -/
private theorem IsSmallOrbit.neg_mem_of_mem (hX : IsSmallOrbit B Phi X) (h : IsRootSet B Phi)
    {x : V} (hx : x ∈ X) (hxP : x ∈ Phi) : -x ∈ X := by
  have := hX.refl_mem x hx x hxP
  rwa [refl_self (h.ne_zero x hxP)] at this

/-- The difference of two members of a small orbit that are neither equal nor opposite is a
root. -/
private theorem IsSmallOrbit.sub_mem (hX : IsSmallOrbit B Phi X) {x y : V} (hx : x ∈ X)
    (hy : y ∈ X) (hne : x ≠ y) (hne' : x ≠ -y) : x - y ∈ Phi := by
  rcases hX.small x hx y hy hne with h1 | h1
  · exact h1
  · exact absurd (eq_neg_of_add_eq_zero_left h1) hne'

/-- The sum of two members of a symmetric small orbit that are neither equal nor opposite is a
root. -/
private theorem IsSmallOrbit.add_mem (hX : IsSmallOrbit B Phi X) {x y : V} (hx : x ∈ X)
    (hy : -y ∈ X) (hne : x ≠ y) (hne' : x ≠ -y) : x + y ∈ Phi := by
  have := hX.sub_mem hx hy hne' (by rwa [neg_neg])
  rwa [sub_neg_eq_add] at this

/-- A property of the pairing of a member of a small orbit with another member, not opposite to
it, holds at every member as soon as it holds at one. -/
private theorem IsSmallOrbit.forall_of_exists (hX : IsSmallOrbit B Phi X) (h : IsRootSet B Phi)
    (P : k → Prop) (hP : ∃ x ∈ X, ∃ y ∈ X, y ≠ x ∧ y ≠ -x ∧ P (B x y)) :
    ∀ x ∈ X, ∃ y ∈ X, y ≠ x ∧ y ≠ -x ∧ P (B x y) := by
  obtain ⟨x₁, hx₁, hy₁⟩ := hP
  refine hX.transitive {x | ∃ y ∈ X, y ≠ x ∧ y ≠ -x ∧ P (B x y)} ⟨x₁, hx₁, hy₁⟩ ?_
  rintro x hx ⟨y, hy, hne, hne', hp⟩ g hg
  have hg0 := h.ne_zero g hg
  refine ⟨refl B g y, hX.refl_mem y hy g hg, ?_, ?_, ?_⟩
  · intro he
    apply hne
    have := congrArg (refl B g) he
    rwa [refl_refl hg0, refl_refl hg0] at this
  · intro he
    apply hne'
    rw [← refl_neg] at he
    have := congrArg (refl B g) he
    rwa [refl_refl hg0, refl_refl hg0] at this
  · show P (B (refl B g x) (refl B g y))
    rwa [form_refl_refl h.symm hg0]

variable [CharZero k]

/-- The double of a root is not a root. -/
private theorem IsRootSet.two_smul_notMem (h : IsRootSet B Phi) {u : V} (hu : u ∈ Phi) :
    (2 : k) • u ∉ Phi := by
  intro h2
  rcases h.reduced u hu 2 h2 with h3 | h3
  · norm_num at h3
  · have : (3 : k) = 0 := by linear_combination h3
    norm_num at this

/-- Two roots of one square that are neither equal nor opposite are orthogonal, or their
pairing is half their square up to sign. -/
private theorem IsRootSet.form_cases_of_eq (h : IsRootSet B Phi) {a b : V} (ha : a ∈ Phi)
    (hb : b ∈ Phi) (hab : B a a = B b b) (hne : b ≠ a) (hne' : b ≠ -a) :
    B a b = 0 ∨ 2 * B a b = B a a ∨ 2 * B a b = -B a a := by
  obtain ⟨m, n, hm, hn, hmn, -⟩ := h.coef_mul_coef_cases ha hb (Ne.symm hne)
    fun e => hne' (by rw [e, neg_neg])
  have ha0 := h.ne_zero a ha
  have hm' : 2 * B a b = m * B a a := by
    rw [← hm, hab, coef, div_mul_cancel₀ _ (h.ne_zero b hb)]
  have hnm : n = m := by
    have : (n : k) = m := by rw [← hn, ← hm, coef, coef, h.symm b a, hab]
    exact_mod_cast this
  subst hnm
  have h3 : -2 < n ∧ n < 2 := by
    rcases hmn with h1 | h1 | h1 | h1 <;> constructor <;> nlinarith
  obtain ⟨h3, h4⟩ := h3
  interval_cases n
  · right; right
    simpa using hm'
  · left
    simpa using hm'
  · right; left
    simpa using hm'

/-- In a small orbit of roots, a member `x` has no two partners `y` and `z` with `y` orthogonal
to `x` and `2 B(x, z) = B(x, x)`: the roots `x - y` and `x + z` would have a Cartan number that
is not an integer. -/
private theorem IsSmallOrbit.false_of_mixed_aux (hX : IsSmallOrbit B Phi X)
    (h : IsRootSet B Phi) (hsub : ∀ x ∈ X, x ∈ Phi) {x y z : V} (hx : x ∈ X) (hy : y ∈ X)
    (hz : z ∈ X) (hyx : y ≠ x) (hyx' : y ≠ -x) (hxy : B x y = 0) (hzx : z ≠ x)
    (hzx' : z ≠ -x) (hxz : 2 * B x z = B x x) : False := by
  have ha : B x x ≠ 0 := h.ne_zero x (hsub x hx)
  have hyy : B y y = B x x := (hX.form_self_eq h hx hy).symm
  have hzz : B z z = B x x := (hX.form_self_eq h hx hz).symm
  have hyz : z ≠ y := by
    rintro rfl
    rw [hxy] at hxz
    exact ha (by linear_combination -hxz)
  have hyz' : z ≠ -y := by
    rintro rfl
    rw [map_neg, hxy] at hxz
    exact ha (by linear_combination -hxz)
  have hr : x - y ∈ Phi := hX.sub_mem hx hy (Ne.symm hyx) fun e => hyx' (by rw [e, neg_neg])
  have hl : x + z ∈ Phi := hX.add_mem hx (hX.neg_mem_of_mem h hz (hsub z hz)) (Ne.symm hzx)
    fun e => hzx' (by rw [e, neg_neg])
  obtain ⟨n, hn⟩ := h.integral _ hr _ hl
  obtain ⟨m, hm⟩ := h.integral _ hl _ hr
  have hrl : B (x - y) (x + z) = B x x + B x z - B x y - B y z := by
    simp only [map_sub, map_add, LinearMap.sub_apply]
    rw [h.symm y x]
    ring
  have hll : B (x + z) (x + z) = B x x + 2 * B x z + B z z := by
    simp only [map_add, LinearMap.add_apply]
    rw [h.symm z x]
    ring
  have hrr : B (x - y) (x - y) = B x x - 2 * B x y + B y y := by
    simp only [map_sub, LinearMap.sub_apply]
    rw [h.symm y x]
    ring
  have hn' : 2 * (B x x + B x z - B x y - B y z) = n * (B x x + 2 * B x z + B z z) := by
    rw [← hrl, ← hll, ← hn, coef, div_mul_cancel₀ _ (h.ne_zero _ hl)]
  have hm' : 2 * (B x x + B x z - B x y - B y z) = m * (B x x - 2 * B x y + B y y) := by
    rw [← hrl, ← hrr, ← hm, h.symm (x - y) (x + z), coef, div_mul_cancel₀ _ (h.ne_zero _ hr)]
  rcases h.form_cases_of_eq (hsub y hy) (hsub z hz) (hyy.trans hzz.symm) hyz hyz' with
    c0 | c1 | c2
  · have h3 : (3 : k) = 2 * m := mul_right_cancel₀ ha
      (by linear_combination hm' - hxz + (2 - 2 * m) * hxy + 2 * c0 + m * hyy)
    have : (3 : ℤ) = 2 * m := by exact_mod_cast h3
    omega
  · have h3 : (2 : k) = 3 * n := mul_right_cancel₀ ha
      (by linear_combination hn' + (n - 1) * hxz + 2 * hxy + c1 + hyy + n * hzz)
    have : (2 : ℤ) = 3 * n := by exact_mod_cast h3
    omega
  · have h3 : (4 : k) = 3 * n := mul_right_cancel₀ ha
      (by linear_combination hn' + (n - 1) * hxz + 2 * hxy + c2 - hyy + n * hzz)
    have : (4 : ℤ) = 3 * n := by exact_mod_cast h3
    omega

/-- In a small orbit of roots, a member has no two partners, one orthogonal to it and one
not. -/
private theorem IsSmallOrbit.false_of_mixed (hX : IsSmallOrbit B Phi X) (h : IsRootSet B Phi)
    (hsub : ∀ x ∈ X, x ∈ Phi) {x y z : V} (hx : x ∈ X) (hy : y ∈ X) (hz : z ∈ X) (hyx : y ≠ x)
    (hyx' : y ≠ -x) (hxy : B x y = 0) (hzx : z ≠ x) (hzx' : z ≠ -x) (hxz : B x z ≠ 0) :
    False := by
  rcases h.form_cases_of_eq (hsub x hx) (hsub z hz) (hX.form_self_eq h hx hz) hzx hzx' with
    c0 | c1 | c2
  · exact hxz c0
  · exact hX.false_of_mixed_aux h hsub hx hy hz hyx hyx' hxy hzx hzx' c1
  · refine hX.false_of_mixed_aux h hsub hx hy (hX.neg_mem_of_mem h hz (hsub z hz)) hyx hyx' hxy
      (fun e => hzx' (by rw [← e, neg_neg])) (fun e => hzx (neg_injective e)) ?_
    rw [map_neg]
    linear_combination -c2

/-- In a small orbit of roots, every root is a member or the difference of two members that
are neither equal nor opposite. -/
private theorem IsSmallOrbit.mem_or_eq_sub (hX : IsSmallOrbit B Phi X) (h : IsRootSet B Phi)
    (hsub : ∀ x ∈ X, x ∈ Phi) {g : V} (hg : g ∈ Phi) :
    g ∈ X ∨ ∃ u ∈ X, ∃ v ∈ X, u ≠ v ∧ u ≠ -v ∧ g = u - v := by
  rcases hX.root_cases h hg with ⟨u, hu, v, hv, rfl⟩ | ⟨x, hx, c, hc⟩
  · refine Or.inr ⟨u, hu, v, hv, ?_, ?_, rfl⟩
    · rintro rfl
      exact h.ne_zero _ hg (by rw [sub_self, map_zero])
    · rintro rfl
      refine h.two_smul_notMem (hsub v hv) (?_ : (2 : k) • v ∈ Phi)
      have e : -(-v - v) = (2 : k) • v := by
        rw [two_smul]
        abel
      rw [← e]
      exact h.neg_mem hg
  · left
    rcases h.eq_or_eq_neg_of_smul (hsub x hx) hg hc with e | e
    · rw [e]
      exact hx
    · rw [e]
      exact hX.neg_mem_of_mem h hx (hsub x hx)

/-- **Small orbits of roots.**  A small orbit with a member that is a root consists of the
vectors of an orthogonal frame and their opposites, the roots being these and the sums and
differences of two vectors of the frame, or it consists of the six short roots of a root set of
type `G₂`. -/
theorem IsSmallOrbit.isFrameShapeB_or_isHexagonShape (h : IsRootSet B Phi)
    (hX : IsSmallOrbit B Phi X) {x₀ : V} (hx₀ : x₀ ∈ X) (hroot : x₀ ∈ Phi) :
    IsFrameShapeB B Phi X ∨ IsHexagonShape B Phi X := by
  have hsub := hX.subset_of_mem h hx₀ hroot
  have hneg : ∀ x ∈ X, -x ∈ X := fun x hx => hX.neg_mem_of_mem h hx (hsub x hx)
  have ha : B x₀ x₀ ≠ 0 := h.ne_zero x₀ hroot
  have hnorm : ∀ x ∈ X, B x x = B x₀ x₀ := fun x hx => hX.form_self_eq h hx hx₀
  by_cases hmix : ∃ x ∈ X, ∃ y ∈ X, y ≠ x ∧ y ≠ -x ∧ B x y ≠ 0
  · right
    obtain ⟨x, hx, y₁, hy₁, hne₁, hne₁', hxy₁⟩ := hmix
    obtain ⟨y, hy, hne, hne', hxy⟩ : ∃ y ∈ X, y ≠ x ∧ y ≠ -x ∧ 2 * B x y = B x x := by
      rcases h.form_cases_of_eq (hsub x hx) (hsub y₁ hy₁) ((hnorm x hx).trans (hnorm y₁ hy₁).symm)
        hne₁ hne₁' with h1 | h1 | h1
      · exact absurd h1 hxy₁
      · exact ⟨y₁, hy₁, hne₁, hne₁', h1⟩
      · refine ⟨-y₁, hneg y₁ hy₁, fun e => hne₁' (by rw [← e, neg_neg]),
          fun e => hne₁ (neg_injective e), ?_⟩
        rw [map_neg]
        linear_combination -h1
    have hxx := hnorm x hx
    have hyy := hnorm y hy
    have hxy0 : B x y ≠ 0 := by
      intro h0
      rw [h0, hxx] at hxy
      exact ha (by linear_combination -hxy)
    have hpm : ∀ u ∈ X, ∀ v ∈ X, v ≠ u → v ≠ -u →
        2 * B u v = B x₀ x₀ ∨ 2 * B u v = -B x₀ x₀ := by
      intro u hu v hv hvu hvu'
      rcases h.form_cases_of_eq (hsub u hu) (hsub v hv) ((hnorm u hu).trans (hnorm v hv).symm)
        hvu hvu' with h0 | h1 | h1
      · obtain ⟨w, hw, hwx, hwx', hxw⟩ :=
          hX.forall_of_exists h (fun t => t = 0) ⟨u, hu, v, hv, hvu, hvu', h0⟩ x hx
        exact (hX.false_of_mixed h hsub hx hw hy hwx hwx' hxw hne hne' hxy0).elim
      · exact Or.inl (h1.trans (hnorm u hu))
      · exact Or.inr (h1.trans (by rw [hnorm u hu]))
    have hxmy : x - y ∈ X := by
      have := hX.refl_mem x hx y (hsub y hy)
      have hc : coef B x y = 1 := by
        rw [coef, hxy, hxx, hyy]
        exact div_self ha
      rwa [refl, hc, one_smul] at this
    have hlist : ∀ z ∈ X, z = x ∨ z = -x ∨ z = y ∨ z = -y ∨ z = x - y ∨ z = -(x - y) := by
      intro z hz
      by_contra hc
      simp only [not_or] at hc
      obtain ⟨c1, c2, c3, c4, c5, c6⟩ := hc
      have e1 := hpm x hx z hz c1 c2
      have e2 := hpm y hy z hz c3 c4
      have e3 := hpm (x - y) hxmy z hz c5 c6
      rw [map_sub, LinearMap.sub_apply] at e3
      rcases e1 with e1 | e1 <;> rcases e2 with e2 | e2 <;> rcases e3 with e3 | e3 <;>
        first
        | exact ha (by linear_combination e1 - e2 - e3)
        | exact ha (by linear_combination -(e1 - e2 - e3))
        | exact ha (by linear_combination (1 / 3 : k) * (e1 - e2 - e3))
        | exact ha (by linear_combination (-1 / 3 : k) * (e1 - e2 - e3))
    have hXiff : ∀ v, v ∈ X ↔ v = x ∨ v = -x ∨ v = y ∨ v = -y ∨ v = x - y ∨ v = -(x - y) := by
      intro v
      refine ⟨hlist v, ?_⟩
      rintro (rfl | rfl | rfl | rfl | rfl | rfl)
      exacts [hx, hneg x hx, hy, hneg y hy, hxmy, hneg _ hxmy]
    have hy0 : y ≠ 0 := hX.ne_zero y hy
    have hx0 : x ≠ 0 := hX.ne_zero x hx
    have hy2 : y ≠ x + x := by
      intro e
      refine h.two_smul_notMem (hsub x hx) (?_ : (2 : k) • x ∈ Phi)
      rw [two_smul, ← e]
      exact hsub y hy
    have hx2 : x ≠ y + y := by
      intro e
      refine h.two_smul_notMem (hsub y hy) (?_ : (2 : k) • y ∈ Phi)
      rw [two_smul, ← e]
      exact hsub x hx
    refine ⟨x, y, B x₀ x₀, ha, hxx, hyy, hxy.trans hxx, hXiff, fun v => ⟨fun hv => ?_, ?_⟩⟩
    · rcases hX.mem_or_eq_sub h hsub hv with h1 | ⟨u, hu, w, hw, huw, huw', rfl⟩
      · exact Or.inl h1
      · have hu' := hlist u hu
        have hw' := hlist w hw
        rw [hXiff]
        rcases hu' with rfl | rfl | rfl | rfl | rfl | rfl <;>
        rcases hw' with rfl | rfl | rfl | rfl | rfl | rfl <;>
        first
        | exact absurd rfl huw
        | exact absurd rfl huw'
        | (exfalso; apply huw'; abel1)
        | (refine Or.inl (Or.inl ?_); abel1)
        | (refine Or.inl (Or.inr (Or.inl ?_)); abel1)
        | (refine Or.inl (Or.inr (Or.inr (Or.inl ?_))); abel1)
        | (refine Or.inl (Or.inr (Or.inr (Or.inr (Or.inl ?_)))); abel1)
        | (refine Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_))))); abel1)
        | (refine Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ?_))))); abel1)
        | (refine Or.inr (Or.inl ?_); abel1)
        | (refine Or.inr (Or.inr (Or.inl ?_)); abel1)
        | (refine Or.inr (Or.inr (Or.inr (Or.inl ?_))); abel1)
        | (refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_)))); abel1)
        | (refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_))))); abel1)
        | (refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ?_))))); abel1)
    · rintro (hv | rfl | rfl | rfl | rfl | rfl | rfl)
      · exact hsub v hv
      · exact hX.add_mem hx (hneg y hy) (Ne.symm hne) fun e => hne' (by rw [e, neg_neg])
      · exact h.neg_mem
          (hX.add_mem hx (hneg y hy) (Ne.symm hne) fun e => hne' (by rw [e, neg_neg]))
      · have e : 2 • x - y = x - -(x - y) := by abel
        rw [e]
        refine hX.sub_mem hx (hneg _ hxmy) (fun e' => hy2 ?_) fun e' => hy0 ?_
        · calc y = x + -(x - y) := by abel
            _ = x + x := by rw [← e']
        · rw [neg_neg] at e'
          exact sub_eq_self.1 e'.symm
      · have e : -(2 • x - y) = -(x - y) - x := by abel
        rw [e]
        refine hX.sub_mem (hneg _ hxmy) hx (fun e' => hy2 ?_) fun e' => hy0 ?_
        · calc y = x + -(x - y) := by abel
            _ = x + x := by rw [e']
        · exact sub_eq_self.1 (neg_injective e')
      · have e : 2 • y - x = y - (x - y) := by abel
        rw [e]
        refine hX.sub_mem hy hxmy (fun e' => hx2 ?_) fun e' => hx0 ?_
        · calc x = (x - y) + y := by abel
            _ = y + y := by rw [← e']
        · have e'' : y - x = y := by
            calc y - x = -(x - y) := by abel
              _ = y := e'.symm
          exact sub_eq_self.1 e''
      · have e : -(2 • y - x) = (x - y) - y := by abel
        rw [e]
        refine hX.sub_mem hxmy hy (fun e' => hx2 ?_) fun e' => hx0 ?_
        · calc x = (x - y) + y := by abel
            _ = y + y := by rw [e']
        · calc x = (x - y) + y := by abel
            _ = -y + y := by rw [e']
            _ = 0 := by abel
  · left
    simp only [not_exists, not_and, not_not] at hmix
    obtain ⟨n, f, hf, hdist, hcov⟩ := X.exists_fin_ne_neg
    refine ⟨n, f, B x₀ x₀, ⟨ha, fun i => hnorm _ (hf i), fun i j hij => hmix _ (hf i) _ (hf j)
      (hdist j i hij.symm).1 (hdist j i hij.symm).2, fun v => ⟨fun hv => hcov v hv, ?_⟩⟩,
      fun v => ⟨fun hv => ?_, ?_⟩⟩
    · rintro ⟨i, rfl | rfl⟩
      · exact hf i
      · exact hneg _ (hf i)
    · rcases hX.mem_or_eq_sub h hsub hv with h1 | ⟨u, hu, w, hw, huw, huw', rfl⟩
      · exact Or.inr (hcov v h1)
      · left
        obtain ⟨i, hi⟩ := hcov u hu
        obtain ⟨j, hj⟩ := hcov w hw
        have hij : i ≠ j := by
          rintro rfl
          rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
          · exact huw rfl
          · exact huw' (neg_neg _).symm
          · exact huw' rfl
          · exact huw rfl
        rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
        · exact ⟨i, j, hij, Or.inr (Or.inl rfl)⟩
        · exact ⟨i, j, hij, Or.inl (by abel)⟩
        · exact ⟨i, j, hij, Or.inr (Or.inr (by abel))⟩
        · exact ⟨j, i, hij.symm, Or.inr (Or.inl (by abel))⟩
    · rintro (⟨i, j, hij, rfl | rfl | rfl⟩ | ⟨i, rfl | rfl⟩)
      · exact hX.add_mem (hf i) (hneg _ (hf j)) (hdist i j hij).1 (hdist i j hij).2
      · exact hX.sub_mem (hf i) (hf j) (hdist i j hij).1 (hdist i j hij).2
      · exact h.neg_mem
          (hX.add_mem (hf i) (hneg _ (hf j)) (hdist i j hij).1 (hdist i j hij).2)
      · exact hsub _ (hf i)
      · exact hsub _ (hneg _ (hf i))

end SmallOrbit
