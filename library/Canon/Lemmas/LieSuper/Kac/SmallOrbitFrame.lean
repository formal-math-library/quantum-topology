/-
Small orbits that are symmetric under the opposite: frames and the cube.
-/
import Canon.Lemmas.LieSuper.Kac.HalfSystem
import Canon.Lemmas.LieSuper.Kac.SmallOrbitRoots
import Mathlib.Algebra.Module.Torsion.Free
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Push

/-!
# Antipodal small orbits: the frame and the cube

Let `X` be a small orbit of a reduced irreducible root set `Phi` (`SmallOrbit.IsSmallOrbit`)
whose vectors have coefficients `0`, `1` or `-1` on the roots.  This file treats the case where
`X` contains the opposite of each of its vectors and the double of a vector of `X` is never a
root: then `(Phi, X)` has the shape `SmallOrbit.IsFrameShapeD` or `SmallOrbit.IsCubeShape`.

## Main definitions

* `SmallOrbit.IsAntipodal`: the hypotheses of this case.

## Main statements

* `SmallOrbit.IsAntipodal.isFrameShapeD`: the frame, when the vectors of `X` that are not
  equal or opposite are orthogonal.
* `SmallOrbit.IsAntipodal.isCubeShape`: the cube, when two vectors of `X` have a product of a
  third of their square.
* `SmallOrbit.IsSmallOrbit.isFrameShapeD_or_isCubeShape`: an antipodal small orbit is a frame
  with the roots `± x i ± x j`, or the cube.

## The proof

Two vectors `x`, `y` of `X` that are not equal or opposite have a difference and a sum that are
roots, orthogonal to each other.  The comparison of the squares of these two roots shows that
`B x y` is `0`, a third or a half of the square `a` of the vectors of `X`, up to sign, and a
third vector of `X` excludes the half.  If all these products vanish, `X` is a frame `{± x i}`
and the roots are the vectors `± x i ± x j`.  Otherwise a vector `x` of `X` has exactly three
neighbours `y` with `3 B x y = a`, their sum is `x`, and the differences of `x` and its
neighbours are the orthogonal frame of a cube whose vertices are the vectors of `X`.
-/

namespace SmallOrbit

variable {k : Type*} [Field k] {V : Type*} [AddCommGroup V] [Module k V]
  {B : LinearMap.BilinForm k V} {Phi X : Finset V}

/-- Twice an integer plus one is not zero. -/
private theorem two_mul_intCast_add_one_ne_zero [CharZero k] (n : ℤ) : (2 : k) * n + 1 ≠ 0 := by
  have h : (2 * n + 1 : ℤ) ≠ 0 := by omega
  exact_mod_cast h

/-- Three times an integer plus two is not zero. -/
private theorem three_mul_intCast_add_two_ne_zero [CharZero k] (n : ℤ) : (3 : k) * n + 2 ≠ 0 := by
  have h : (3 * n + 2 : ℤ) ≠ 0 := by omega
  exact_mod_cast h

/-- The values `0`, `1`, `-1` of a coefficient, without division. -/
private theorem form_cases_of_coef [CharZero k] {v g : V} (hg : B g g ≠ 0)
    (h : coef B v g = 0 ∨ coef B v g = 1 ∨ coef B v g = -1) :
    B v g = 0 ∨ 2 * B v g = B g g ∨ 2 * B v g = -B g g := by
  unfold coef at h
  rcases h with h | h | h
  · rcases div_eq_zero_iff.mp h with h | h
    · exact Or.inl ((mul_eq_zero.mp h).resolve_left two_ne_zero)
    · exact absurd h hg
  · exact Or.inr (Or.inl ((div_eq_one_iff_eq hg).mp h))
  · exact Or.inr (Or.inr (by rw [div_eq_iff hg] at h; rw [h]; ring))

/-- **The differences of the vertices of a cube.**  Let `e` be an orthogonal family of vectors
of the same non-zero square and `X` the set of the vectors `(± e i ± e j ± ⋯) / 2`.  If `Phi` is
the set of the differences of two vectors of `X` that are not equal or opposite, then `Phi` is
the set of the combinations of the `e i` with coefficients `0`, `1`, `-1`, not all zero and not
all non-zero. -/
private theorem mem_iff_of_forall_mem_iff [CharZero k] {ι : Type*} [Fintype ι] {e : ι → V} {s : k}
    (hs : s ≠ 0) (hee : ∀ i, B (e i) (e i) = s) (horth : ∀ i j, i ≠ j → B (e i) (e j) = 0)
    (hX : ∀ v, v ∈ X ↔
      ∃ c : ι → k, (∀ i, c i = 1 ∨ c i = -1) ∧ (2 : k) • v = ∑ i, c i • e i)
    (hsub : ∀ u ∈ X, ∀ u' ∈ X, u ≠ u' → u ≠ -u' → u - u' ∈ Phi)
    (hroot : ∀ g ∈ Phi, ∃ u ∈ X, ∃ u' ∈ X, u ≠ u' ∧ u ≠ -u' ∧ g = u - u') (v : V) :
    v ∈ Phi ↔ ∃ c : ι → k, (∀ i, c i = 0 ∨ c i = 1 ∨ c i = -1) ∧ (∃ i, c i = 0) ∧
      (∃ i, c i ≠ 0) ∧ v = ∑ i, c i • e i := by
  classical
  have h2 : (2 : k) ≠ 0 := two_ne_zero
  have hpair : ∀ (c : ι → k) (i : ι), B (∑ j, c j • e j) (e i) = c i * s := by
    intro c i
    rw [map_sum, LinearMap.sum_apply, Finset.sum_eq_single i]
    · rw [map_smul, LinearMap.smul_apply, hee, smul_eq_mul]
    · intro j _ hji
      rw [map_smul, LinearMap.smul_apply, horth j i hji, smul_zero]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  constructor
  · intro hv
    obtain ⟨u, hu, u', hu', huu, huu', rfl⟩ := hroot v hv
    obtain ⟨σ, hσ, hσu⟩ := (hX u).mp hu
    obtain ⟨σ', hσ', hσu'⟩ := (hX u').mp hu'
    have hsum : (2 : k) • (u - u') = (2 : k) • ∑ i, ((σ i - σ' i) / 2) • e i := by
      rw [smul_sub, hσu, hσu', Finset.smul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [smul_smul, mul_div_cancel₀ _ h2, sub_smul]
    refine ⟨fun i => (σ i - σ' i) / 2, fun i => ?_, ?_, ?_, smul_right_injective V h2 hsum⟩
    · beta_reduce
      rcases hσ i with h | h <;> rcases hσ' i with h' | h' <;> rw [h, h'] <;> norm_num
    · by_contra hcon
      have h3 : ∀ i, σ' i = -σ i := by
        intro i
        have h4 : (σ i - σ' i) / 2 ≠ 0 := fun h4 => hcon ⟨i, h4⟩
        rcases hσ i with h | h <;> rcases hσ' i with h' | h' <;> grind
      refine huu' (smul_right_injective V h2 ?_)
      change (2 : k) • u = (2 : k) • -u'
      rw [smul_neg, hσu, hσu', ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i _ => by rw [h3 i, neg_smul, neg_neg]
    · by_contra hcon
      have h3 : ∀ i, σ i = σ' i := by
        intro i
        have h4 : (σ i - σ' i) / 2 = 0 := by
          by_contra h4
          exact hcon ⟨i, h4⟩
        rcases div_eq_zero_iff.mp h4 with h5 | h5
        · exact sub_eq_zero.mp h5
        · exact absurd h5 h2
      refine huu (smul_right_injective V h2 ?_)
      change (2 : k) • u = (2 : k) • u'
      rw [hσu, hσu']
      exact Finset.sum_congr rfl fun i _ => by rw [h3 i]
  · rintro ⟨c, hc, ⟨i₀, hi₀⟩, ⟨i₁, hi₁⟩, rfl⟩
    have hσ : ∀ i, (if c i = -1 then (-1 : k) else 1) = 1 ∨
        (if c i = -1 then (-1 : k) else 1) = -1 := fun i => by
      split_ifs
      · exact Or.inr rfl
      · exact Or.inl rfl
    have hσ' : ∀ i, (if c i = 1 then (-1 : k) else 1) = 1 ∨
        (if c i = 1 then (-1 : k) else 1) = -1 := fun i => by
      split_ifs
      · exact Or.inr rfl
      · exact Or.inl rfl
    have hc2 : ∀ i, (if c i = -1 then (-1 : k) else 1) - (if c i = 1 then (-1 : k) else 1) =
        2 * c i := by
      intro i
      rcases hc i with h | h | h <;> rw [h] <;> norm_num
    have hc3 : (if c i₀ = -1 then (-1 : k) else 1) + (if c i₀ = 1 then (-1 : k) else 1) = 2 := by
      rw [hi₀]
      norm_num
    have hu2 : (2 : k) • ((2 : k)⁻¹ • ∑ i, (if c i = -1 then (-1 : k) else 1) • e i) =
        ∑ i, (if c i = -1 then (-1 : k) else 1) • e i := by
      rw [smul_smul, mul_inv_cancel₀ h2, one_smul]
    have hu'2 : (2 : k) • ((2 : k)⁻¹ • ∑ i, (if c i = 1 then (-1 : k) else 1) • e i) =
        ∑ i, (if c i = 1 then (-1 : k) else 1) • e i := by
      rw [smul_smul, mul_inv_cancel₀ h2, one_smul]
    have huX := (hX _).mpr ⟨_, hσ, hu2⟩
    have hu'X := (hX _).mpr ⟨_, hσ', hu'2⟩
    have hdiff : (2 : k)⁻¹ • ∑ i, (if c i = -1 then (-1 : k) else 1) • e i -
        (2 : k)⁻¹ • ∑ i, (if c i = 1 then (-1 : k) else 1) • e i = ∑ i, c i • e i := by
      refine smul_right_injective V h2 ?_
      change (2 : k) • _ = (2 : k) • _
      rw [smul_sub, hu2, hu'2, Finset.smul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by rw [← sub_smul, hc2, smul_smul]
    rw [← hdiff]
    refine hsub _ huX _ hu'X ?_ ?_
    · intro h
      have h3 : ∑ i, c i • e i = 0 := by rw [← hdiff, h, sub_self]
      have h4 := hpair c i₁
      rw [h3, map_zero, LinearMap.zero_apply] at h4
      exact hi₁ ((mul_eq_zero.mp h4.symm).resolve_right hs)
    · intro h
      have h3 : ∑ i, ((if c i = -1 then (-1 : k) else 1) + (if c i = 1 then (-1 : k) else 1)) •
          e i = 0 := by
        simp only [add_smul, Finset.sum_add_distrib]
        rw [← hu2, ← hu'2, ← smul_add, h, neg_add_cancel, smul_zero]
      have h4 := hpair (fun i => (if c i = -1 then (-1 : k) else 1) +
        (if c i = 1 then (-1 : k) else 1)) i₀
      rw [h3, map_zero, LinearMap.zero_apply, hc3] at h4
      exact mul_ne_zero h2 hs h4.symm

/-- A small orbit `X` of a root set `Phi` is antipodal when the coefficients of the vectors of
`X` on the roots are `0`, `1` or `-1`, the opposite of a vector of `X` is in `X`, and the double
of a vector of `X` is not a root. -/
structure IsAntipodal (B : LinearMap.BilinForm k V) (Phi X : Finset V) : Prop where
  /-- The set `Phi` is a root set. -/
  rootSet : IsRootSet B Phi
  /-- The set `X` is a small orbit of `Phi`. -/
  orbit : IsSmallOrbit B Phi X
  /-- The coefficients of the vectors of `X` on the roots are `0`, `1` or `-1`. -/
  minuscule : ∀ x ∈ X, ∀ g ∈ Phi, coef B x g = 0 ∨ coef B x g = 1 ∨ coef B x g = -1
  /-- The opposite of a vector of `X` is in `X`. -/
  neg_mem : ∀ x ∈ X, -x ∈ X
  /-- The double of a vector of `X` is not a root. -/
  two_smul_notMem : ∀ x ∈ X, (2 : k) • x ∉ Phi

namespace IsAntipodal

variable (S : IsAntipodal B Phi X)
include S

/-- The vectors of `X` have the same square. -/
theorem form_self {x y : V} (hx : x ∈ X) (hy : y ∈ X) : B x x = B y y :=
  S.orbit.form_self_eq S.rootSet hx hy

/-- The difference and the sum of two vectors of `X`, not equal or opposite, are roots. -/
theorem sub_mem_and_add_mem {x y : V} (hx : x ∈ X) (hy : y ∈ X) (hxy : x ≠ y) (hxy' : x ≠ -y) :
    x - y ∈ Phi ∧ x + y ∈ Phi := by
  rcases S.orbit.small x hx y hy hxy with h1 | h1
  · refine ⟨h1, ?_⟩
    rcases S.orbit.small x hx (-y) (S.neg_mem y hy) hxy' with h2 | h2
    · rwa [sub_neg_eq_add] at h2
    · rw [← sub_eq_add_neg] at h2
      exact absurd (sub_eq_zero.mp h2) hxy
  · exact absurd (eq_neg_of_add_eq_zero_left h1) hxy'

/-- The square of the difference of two vectors of `X`. -/
theorem form_sub_sub {x y : V} (hx : x ∈ X) (hy : y ∈ X) :
    B (x - y) (x - y) = 2 * B x x - 2 * B x y := by
  simp only [map_sub, LinearMap.sub_apply]
  rw [S.rootSet.symm y x, S.form_self hy hx]
  ring

/-- The square of the sum of two vectors of `X`. -/
theorem form_add_add {x y : V} (hx : x ∈ X) (hy : y ∈ X) :
    B (x + y) (x + y) = 2 * B x x + 2 * B x y := by
  simp only [map_add, LinearMap.add_apply]
  rw [S.rootSet.symm y x, S.form_self hy hx]
  ring

variable [CharZero k]

/-- No root is proportional to a vector of `X`. -/
theorem smul_notMem {x : V} (hx : x ∈ X) (c : k) : c • x ∉ Phi := by
  intro hg
  have h0 := S.rootSet.ne_zero _ hg
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul] at h0
  have hc : c ≠ 0 := fun hc => h0 (by rw [hc, zero_mul])
  have ha : B x x ≠ 0 := fun ha => h0 (by rw [ha, mul_zero, mul_zero])
  have h1 := S.minuscule x hx _ hg
  unfold coef at h1
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul] at h1
  have h2 : 2 * (c * B x x) / (c * (c * B x x)) = 2 / c := by
    field_simp
  rw [h2] at h1
  rcases h1 with h1 | h1 | h1
  · rcases div_eq_zero_iff.mp h1 with h1 | h1
    · exact two_ne_zero h1
    · exact hc h1
  · have h3 : c = 2 := ((div_eq_one_iff_eq hc).mp h1).symm
    rw [h3] at hg
    exact S.two_smul_notMem x hx hg
  · have h3 : c = -2 := by
      rw [div_eq_iff hc] at h1
      linear_combination h1
    rw [h3] at hg
    refine S.two_smul_notMem (-x) (S.neg_mem x hx) ?_
    rwa [smul_neg, ← neg_smul]

/-- Every root is the difference of two vectors of `X` that are not equal or opposite. -/
theorem exists_eq_sub {g : V} (hg : g ∈ Phi) :
    ∃ x ∈ X, ∃ y ∈ X, x ≠ y ∧ x ≠ -y ∧ g = x - y := by
  rcases S.orbit.root_cases S.rootSet hg with ⟨x, hx, y, hy, rfl⟩ | ⟨x, hx, c, rfl⟩
  · refine ⟨x, hx, y, hy, ?_, ?_, rfl⟩
    · rintro rfl
      exact S.rootSet.ne_zero _ hg (by rw [sub_self, map_zero])
    · rintro rfl
      refine S.two_smul_notMem (-y) (S.neg_mem y hy) ?_
      rwa [two_smul, ← sub_eq_add_neg]
  · exact absurd hg (S.smul_notMem hx c)

/-- The square of a vector of `X` is not zero, and the product of two vectors of `X` that are
not equal or opposite is `0`, a third or a half of this square, up to sign. -/
theorem form_cases {x y : V} (hx : x ∈ X) (hy : y ∈ X) (hxy : x ≠ y) (hxy' : x ≠ -y) :
    B x x ≠ 0 ∧ (B x y = 0 ∨ 3 * B x y = B x x ∨ 3 * B x y = -B x x ∨ 2 * B x y = B x x ∨
      2 * B x y = -B x x) := by
  obtain ⟨h1, h2⟩ := S.sub_mem_and_add_mem hx hy hxy hxy'
  have h3 := S.rootSet.ne_zero _ h1
  have h4 := S.rootSet.ne_zero _ h2
  have h5 := S.rootSet.form_self_cases h1 h2
  rw [S.form_sub_sub hx hy] at h3 h5
  rw [S.form_add_add hx hy] at h4 h5
  grind

/-- The orbit is not made of two pairs of opposite vectors only: the roots would be the
differences and the sums of the two vectors, up to sign, which are orthogonal. -/
theorem exists_ne_of_ne {x y : V} (hx : x ∈ X) (hy : y ∈ X) (hxy : x ≠ y) (hxy' : x ≠ -y) :
    ∃ z ∈ X, z ≠ x ∧ z ≠ -x ∧ z ≠ y ∧ z ≠ -y := by
  have : IsAddTorsionFree V := .of_isTorsionFree k V
  by_contra hcon
  have hall : ∀ z ∈ X, z = x ∨ z = -x ∨ z = y ∨ z = -y := by
    intro z hz
    by_contra hz'
    simp only [not_or] at hz'
    exact hcon ⟨z, hz, hz'.1, hz'.2.1, hz'.2.2.1, hz'.2.2.2⟩
  obtain ⟨h1, h2⟩ := S.sub_mem_and_add_mem hx hy hxy hxy'
  have hPhi : ∀ g ∈ Phi, g = x - y ∨ g = -(x - y) ∨ g = x + y ∨ g = -(x + y) := by
    intro g hg
    obtain ⟨u, hu, v, hv, huv, huv', rfl⟩ := S.exists_eq_sub hg
    rcases hall u hu with rfl | rfl | rfl | rfl <;> rcases hall v hv with rfl | rfl | rfl | rfl
    all_goals first
      | exact absurd rfl huv
      | exact absurd rfl huv'
      | exact absurd (neg_neg _).symm huv'
      | (left; abel1)
      | (right; left; abel1)
      | (right; right; left; abel1)
      | (right; right; right; abel1)
  have h3 : B (x - y) (x + y) = 0 := by
    simp only [map_sub, map_add, LinearMap.sub_apply]
    rw [S.rootSet.symm y x, S.form_self hy hx]
    ring
  have h4 := S.rootSet.connected {v | v = x - y ∨ v = -(x - y)} ⟨x - y, h1, Or.inl rfl⟩
    (fun g hg hgS b hb hbS => by
      have h5 : b = x + y ∨ b = -(x + y) := by
        rcases hPhi b hb with h5 | h5 | h5 | h5
        · exact absurd (Or.inl h5) hbS
        · exact absurd (Or.inr h5) hbS
        · exact Or.inl h5
        · exact Or.inr h5
      rcases hgS with rfl | rfl <;> rcases h5 with rfl | rfl <;>
        simp only [map_neg, LinearMap.neg_apply, h3, neg_zero])
    (x + y) h2
  rcases h4 with h4 | h4
  · have h5 : y = -y := add_left_cancel (h4.trans (sub_eq_add_neg x y))
    exact S.orbit.ne_zero y hy (self_eq_neg.mp h5)
  · have h5 : x = -x := by
      have h6 : x + y = -x + y := by rw [h4]; abel
      exact add_right_cancel h6
    exact S.orbit.ne_zero x hx (self_eq_neg.mp h5)

/-- Two vectors of `X` do not have a product of half their square: a third vector would be
orthogonal to both, and its difference with one of them would be a root with a Cartan number
`-1 / 2` on the difference of the two. -/
theorem two_mul_form_ne {x y : V} (hx : x ∈ X) (hy : y ∈ X) (hxy : x ≠ y) (hxy' : x ≠ -y) :
    2 * B x y ≠ B x x := by
  intro h
  obtain ⟨z, hz, hzx, hzx', hzy, hzy'⟩ := S.exists_ne_of_ne hx hy hxy hxy'
  obtain ⟨ha, -⟩ := S.form_cases hx hy hxy hxy'
  obtain ⟨-, h1⟩ := S.form_cases hz hx hzx hzx'
  obtain ⟨-, h2⟩ := S.form_cases hz hy hzy hzy'
  obtain ⟨h3, h4⟩ := S.sub_mem_and_add_mem hx hy hxy hxy'
  have h5 := form_cases_of_coef (S.rootSet.ne_zero _ h3) (S.minuscule z hz _ h3)
  have h6 := form_cases_of_coef (S.rootSet.ne_zero _ h4) (S.minuscule z hz _ h4)
  rw [S.form_sub_sub hx hy, map_sub] at h5
  rw [S.form_add_add hx hy, map_add] at h6
  rw [S.form_self hz hx] at h1 h2
  have h7 : B z x = 0 ∧ B z y = 0 := by grind
  obtain ⟨h8, -⟩ := S.sub_mem_and_add_mem hz hx hzx hzx'
  obtain ⟨n, hn⟩ := S.rootSet.integral _ h3 _ h8
  have h9 := S.rootSet.ne_zero _ h8
  unfold coef at hn
  rw [div_eq_iff h9, S.form_sub_sub hz hx] at hn
  simp only [map_sub, LinearMap.sub_apply] at hn
  rw [S.rootSet.symm x z, S.rootSet.symm y z, S.rootSet.symm y x, S.form_self hz hx,
    h7.1, h7.2] at hn
  refine two_mul_intCast_add_one_ne_zero (k := k) n ?_
  have h10 : ((2 : k) * n + 1) * B x x = 0 := by linear_combination -hn + h
  exact (mul_eq_zero.mp h10).resolve_right ha

/-- The product of two vectors of `X` that are not equal or opposite is `0` or a third of
their square, up to sign. -/
theorem form_eq_zero_or_three_mul_form_eq {x y : V} (hx : x ∈ X) (hy : y ∈ X) (hxy : x ≠ y)
    (hxy' : x ≠ -y) : B x y = 0 ∨ 3 * B x y = B x x ∨ 3 * B x y = -B x x := by
  rcases (S.form_cases hx hy hxy hxy').2 with h | h | h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)
  · exact absurd h (S.two_mul_form_ne hx hy hxy hxy')
  · refine absurd ?_ (S.two_mul_form_ne hx (S.neg_mem y hy) hxy' (by rwa [neg_neg]))
    rw [map_neg]
    linear_combination -h

/-- Two vectors of `X` whose product is a third of their non-zero square are not equal or
opposite. -/
theorem ne_of_three_mul_form_eq {x y : V} (hx : x ∈ X) (hy : y ∈ X) (ha : B x x ≠ 0)
    (h : 3 * B x y = B x x) : x ≠ y ∧ x ≠ -y := by
  constructor
  · intro hxy
    rw [← hxy] at h
    exact ha (by linear_combination (1 / 2 : k) * h)
  · intro hxy
    have h1 : B x y = -B y y := by rw [hxy, map_neg, LinearMap.neg_apply]
    rw [h1, S.form_self hy hx] at h
    exact ha (by linear_combination (-1 / 4 : k) * h)

/-- If `3 (x, y) = (x, x)`, then `(z, y) = -(z, x)` for the vectors `z` of `X` other than
`±x`, `±y`. -/
theorem form_eq_neg_form {x y z : V} (hx : x ∈ X) (hy : y ∈ X) (hz : z ∈ X)
    (h : 3 * B x y = B x x) (hzx : z ≠ x) (hzx' : z ≠ -x) (hzy : z ≠ y) (hzy' : z ≠ -y) :
    B z y = -B z x := by
  obtain ⟨ha, -⟩ := S.form_cases hz hx hzx hzx'
  rw [S.form_self hz hx] at ha
  obtain ⟨hxy, hxy'⟩ := S.ne_of_three_mul_form_eq hx hy ha h
  obtain ⟨-, h4⟩ := S.sub_mem_and_add_mem hx hy hxy hxy'
  have h6 := form_cases_of_coef (S.rootSet.ne_zero _ h4) (S.minuscule z hz _ h4)
  rw [S.form_add_add hx hy, map_add] at h6
  have h1 := S.form_eq_zero_or_three_mul_form_eq hz hx hzx hzx'
  have h2 := S.form_eq_zero_or_three_mul_form_eq hz hy hzy hzy'
  rw [S.form_self hz hx] at h1 h2
  grind

/-- If `3 (x, y) = (x, x)`, then no vector of `X` other than `±x` is orthogonal to `x`. -/
theorem three_mul_form_eq_or {x y z : V} (hx : x ∈ X) (hy : y ∈ X) (hz : z ∈ X)
    (h : 3 * B x y = B x x) (hzx : z ≠ x) (hzx' : z ≠ -x) :
    3 * B x z = B x x ∨ 3 * B x z = -B x x := by
  have h1 := S.form_eq_zero_or_three_mul_form_eq hz hx hzx hzx'
  obtain ⟨ha, -⟩ := S.form_cases hz hx hzx hzx'
  rw [S.form_self hz hx] at h1 ha
  rw [S.rootSet.symm x z]
  rcases h1 with h1 | h1 | h1
  · exfalso
    obtain ⟨hxy, hxy'⟩ := S.ne_of_three_mul_form_eq hx hy ha h
    have hzy : z ≠ y := by
      intro hzy
      rw [hzy, S.rootSet.symm y x] at h1
      exact ha (by linear_combination -h + 3 * h1)
    have hzy' : z ≠ -y := by
      intro hzy
      rw [hzy, map_neg, LinearMap.neg_apply, S.rootSet.symm y x] at h1
      exact ha (by linear_combination -h - 3 * h1)
    have h2 := S.form_eq_neg_form hx hy hz h hzx hzx' hzy hzy'
    obtain ⟨h3, -⟩ := S.sub_mem_and_add_mem hx hy hxy hxy'
    obtain ⟨h8, -⟩ := S.sub_mem_and_add_mem hz hx hzx hzx'
    obtain ⟨n, hn⟩ := S.rootSet.integral _ h3 _ h8
    have h9 := S.rootSet.ne_zero _ h8
    unfold coef at hn
    rw [div_eq_iff h9, S.form_sub_sub hz hx] at hn
    simp only [map_sub, LinearMap.sub_apply] at hn
    rw [S.rootSet.symm x z, S.rootSet.symm y z, S.rootSet.symm y x, S.form_self hz hx,
      h2, h1, neg_zero] at hn
    refine three_mul_intCast_add_two_ne_zero (k := k) n ?_
    have h10 : ((3 : k) * n + 2) * B x x = 0 := by linear_combination (-3 / 2 : k) * hn + h
    exact (mul_eq_zero.mp h10).resolve_right ha
  · exact Or.inl h1
  · exact Or.inr h1

/-- **The cube.**  If two vectors `x`, `y₁` of `X` have a product of a third of their non-zero
square, then `(Phi, X)` has the shape of the cube: `X = {(± e 0 ± e 1 ± e 2) / 2}` and
`Phi = {± e i, ± e i ± e j}` for an orthogonal frame `e`.  In the proof, `x` has exactly three
such neighbours, their sum is `x`, and `e` consists of the differences of `x` and its
neighbours. -/
theorem isCubeShape {x y₁ : V} (hx : x ∈ X) (hy₁ : y₁ ∈ X) (ha : B x x ≠ 0)
    (h₁ : 3 * B x y₁ = B x x) : IsCubeShape B Phi X := by
  obtain ⟨hxy₁, hxy₁'⟩ := S.ne_of_three_mul_form_eq hx hy₁ ha h₁
  -- a second neighbour
  obtain ⟨y₂, hy₂, hy₂₁, h₂⟩ : ∃ y₂ ∈ X, y₂ ≠ y₁ ∧ 3 * B x y₂ = B x x := by
    obtain ⟨z, hz, hzx, hzx', hzy, hzy'⟩ := S.exists_ne_of_ne hx hy₁ hxy₁ hxy₁'
    rcases S.three_mul_form_eq_or hx hy₁ hz h₁ hzx hzx' with h | h
    · exact ⟨z, hz, hzy, h⟩
    · refine ⟨-z, S.neg_mem z hz, fun h' => hzy' (by rw [← h', neg_neg]), ?_⟩
      rw [map_neg]
      linear_combination -h
  -- two neighbours of `x` have product minus a third of the square
  have hnn : ∀ y ∈ X, ∀ z ∈ X, 3 * B x y = B x x → 3 * B x z = B x x → z ≠ y →
      3 * B y z = -B x x ∧ z ≠ -y := by
    intro y hy z hz hy3 hz3 hzy
    obtain ⟨hxz, hxz'⟩ := S.ne_of_three_mul_form_eq hx hz ha hz3
    have hzy' : z ≠ -y := by
      intro h'
      rw [h', map_neg] at hz3
      exact ha (by linear_combination (-1 / 2 : k) * hy3 - (1 / 2 : k) * hz3)
    refine ⟨?_, hzy'⟩
    have h3 := S.form_eq_neg_form hx hy hz hy3 hxz.symm (fun h' => hxz' (by rw [h', neg_neg]))
      hzy hzy'
    rw [S.rootSet.symm y z, h3, S.rootSet.symm z x]
    linear_combination -hz3
  obtain ⟨h12, hy₂₁'⟩ := hnn y₁ hy₁ y₂ hy₂ h₁ h₂ hy₂₁
  -- the third neighbour
  obtain ⟨-, h12mem⟩ := S.sub_mem_and_add_mem hy₁ hy₂ hy₂₁.symm
    (fun h' => hy₂₁' (by rw [h', neg_neg]))
  have hcoef : coef B x (y₁ + y₂) = 1 := by
    unfold coef
    rw [div_eq_one_iff_eq (S.rootSet.ne_zero _ h12mem), S.form_add_add hy₁ hy₂, map_add,
      S.form_self hy₁ hx]
    linear_combination (2 / 3 : k) * h₁ + (2 / 3 : k) * h₂ - (2 / 3 : k) * h12
  have hy₃ : x - (y₁ + y₂) ∈ X := by
    have h3 := S.orbit.refl_mem x hx _ h12mem
    rwa [refl, hcoef, one_smul] at h3
  generalize hy₃def : x - (y₁ + y₂) = y₃ at hy₃
  have h₃ : 3 * B x y₃ = B x x := by
    rw [← hy₃def, map_sub, map_add]
    linear_combination -h₁ - h₂
  have hy₃₁ : y₃ ≠ y₁ := by
    intro h'
    rw [h'] at hy₃def
    have h4 : x = y₁ + (y₁ + y₂) := sub_eq_iff_eq_add.mp hy₃def
    have h5 : B x y₁ = B y₁ y₁ + (B y₁ y₁ + B y₂ y₁) := by
      nth_rewrite 1 [h4]
      simp only [map_add, LinearMap.add_apply]
    rw [S.form_self hy₁ hx, S.rootSet.symm y₂ y₁] at h5
    exact ha (by linear_combination (-3 / 4 : k) * h5 + (1 / 4 : k) * h₁ - (1 / 4 : k) * h12)
  have hy₃₂ : y₃ ≠ y₂ := by
    intro h'
    rw [h'] at hy₃def
    have h4 : x = y₂ + (y₁ + y₂) := sub_eq_iff_eq_add.mp hy₃def
    have h5 : B x y₂ = B y₂ y₂ + (B y₁ y₂ + B y₂ y₂) := by
      nth_rewrite 1 [h4]
      simp only [map_add, LinearMap.add_apply]
    rw [S.form_self hy₂ hx] at h5
    exact ha (by linear_combination (-3 / 4 : k) * h5 + (1 / 4 : k) * h₂ - (1 / 4 : k) * h12)
  obtain ⟨h13, -⟩ := hnn y₁ hy₁ y₃ hy₃ h₁ h₃ hy₃₁
  obtain ⟨h23, -⟩ := hnn y₂ hy₂ y₃ hy₃ h₂ h₃ hy₃₂
  -- the vectors of `X`
  have hall : ∀ z ∈ X, z = x ∨ z = -x ∨ z = y₁ ∨ z = -y₁ ∨ z = y₂ ∨ z = -y₂ ∨ z = y₃ ∨
      z = -y₃ := by
    have key : ∀ z ∈ X, 3 * B x z = B x x → z = y₁ ∨ z = y₂ ∨ z = y₃ := by
      intro z hz hz3
      by_contra hcon
      simp only [not_or] at hcon
      have e1 := (hnn y₁ hy₁ z hz h₁ hz3 hcon.1).1
      have e2 := (hnn y₂ hy₂ z hz h₂ hz3 hcon.2.1).1
      have e3 := (hnn y₃ hy₃ z hz h₃ hz3 hcon.2.2).1
      have e4 : B x z = B y₁ z + B y₂ z + B y₃ z := by
        rw [← hy₃def]
        simp only [map_sub, map_add, LinearMap.sub_apply, LinearMap.add_apply]
        ring
      exact ha (by
        linear_combination (3 / 4 : k) * e4 - (1 / 4 : k) * hz3 + (1 / 4 : k) * e1 +
          (1 / 4 : k) * e2 + (1 / 4 : k) * e3)
    intro z hz
    by_cases hzx : z = x
    · exact Or.inl hzx
    by_cases hzx' : z = -x
    · exact Or.inr (Or.inl hzx')
    rcases S.three_mul_form_eq_or hx hy₁ hz h₁ hzx hzx' with h | h
    · rcases key z hz h with h' | h' | h'
      · exact Or.inr (Or.inr (Or.inl h'))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h'))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h'))))))
    · have h'' : 3 * B x (-z) = B x x := by
        rw [map_neg]
        linear_combination -h
      rcases key (-z) (S.neg_mem z hz) h'' with h' | h' | h'
      · exact Or.inr (Or.inr (Or.inr (Or.inl (by rw [← h', neg_neg]))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by rw [← h', neg_neg]))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (by rw [← h', neg_neg])))))))
  -- the frame `x - y₁`, `x - y₂`, `x - y₃`
  have c₁ : 3 * B y₁ x = B x x := by rw [S.rootSet.symm y₁ x, h₁]
  have c₂ : 3 * B y₂ x = B x x := by rw [S.rootSet.symm y₂ x, h₂]
  have h3 : (3 : k) ≠ 0 := by norm_num
  have hs : 4 * B x x / 3 ≠ 0 := div_ne_zero (mul_ne_zero (by norm_num) ha) h3
  have n1 : B (x - y₁) (x - y₁) = 4 * B x x / 3 := by
    rw [S.form_sub_sub hx hy₁, eq_div_iff h3]
    linear_combination (-2 : k) * h₁
  have n2 : B (x - y₂) (x - y₂) = 4 * B x x / 3 := by
    rw [S.form_sub_sub hx hy₂, eq_div_iff h3]
    linear_combination (-2 : k) * h₂
  have n3 : B (x - y₃) (x - y₃) = 4 * B x x / 3 := by
    rw [S.form_sub_sub hx hy₃, eq_div_iff h3]
    linear_combination (-2 : k) * h₃
  have o12 : B (x - y₁) (x - y₂) = 0 := by
    simp only [map_sub, LinearMap.sub_apply]
    linear_combination (-1 / 3 : k) * h₂ - (1 / 3 : k) * c₁ + (1 / 3 : k) * h12
  have o13 : B (x - y₁) (x - y₃) = 0 := by
    simp only [map_sub, LinearMap.sub_apply]
    linear_combination (-1 / 3 : k) * h₃ - (1 / 3 : k) * c₁ + (1 / 3 : k) * h13
  have o23 : B (x - y₂) (x - y₃) = 0 := by
    simp only [map_sub, LinearMap.sub_apply]
    linear_combination (-1 / 3 : k) * h₃ - (1 / 3 : k) * c₂ + (1 / 3 : k) * h23
  have o21 : B (x - y₂) (x - y₁) = 0 := (S.rootSet.symm _ _).trans o12
  have o31 : B (x - y₃) (x - y₁) = 0 := (S.rootSet.symm _ _).trans o13
  have o32 : B (x - y₃) (x - y₂) = 0 := (S.rootSet.symm _ _).trans o23
  have hee : ∀ i, B ((![x - y₁, x - y₂, x - y₃] : Fin 3 → V) i)
      ((![x - y₁, x - y₂, x - y₃] : Fin 3 → V) i) = 4 * B x x / 3 := by
    intro i
    fin_cases i
    exacts [n1, n2, n3]
  have horth : ∀ i j, i ≠ j → B ((![x - y₁, x - y₂, x - y₃] : Fin 3 → V) i)
      ((![x - y₁, x - y₂, x - y₃] : Fin 3 → V) j) = 0 := by
    intro i j hij
    fin_cases i <;> fin_cases j
    exacts [absurd rfl hij, o12, o13, o21, absurd rfl hij, o23, o31, o32, absurd rfl hij]
  have hsum : ∀ c : Fin 3 → k, ∑ i, c i • (![x - y₁, x - y₂, x - y₃] : Fin 3 → V) i =
      c 0 • (x - y₁) + c 1 • (x - y₂) + c 2 • (x - y₃) := fun c => by
    rw [Fin.sum_univ_three]
    rfl
  have hXiff : ∀ v, v ∈ X ↔ ∃ c : Fin 3 → k, (∀ i, c i = 1 ∨ c i = -1) ∧
      (2 : k) • v = ∑ i, c i • (![x - y₁, x - y₂, x - y₃] : Fin 3 → V) i := by
    intro v
    have key : ∀ w : V, (2 : k) • v = (2 : k) • w → v = w := fun w hw =>
      smul_right_injective V two_ne_zero hw
    constructor
    · intro hv
      have hsign : ∀ a b c : k, (a = 1 ∨ a = -1) → (b = 1 ∨ b = -1) → (c = 1 ∨ c = -1) →
          ∀ i : Fin 3, ![a, b, c] i = 1 ∨ ![a, b, c] i = -1 := by
        intro a b c ha hb hc i
        fin_cases i
        exacts [ha, hb, hc]
      rcases hall v hv with h | h | h | h | h | h | h | h
      · refine ⟨![1, 1, 1], hsign _ _ _ (Or.inl rfl) (Or.inl rfl) (Or.inl rfl), ?_⟩
        rw [hsum, h]
        change (2 : k) • x = (1 : k) • (x - y₁) + (1 : k) • (x - y₂) + (1 : k) • (x - y₃)
        rw [← hy₃def]
        module
      · refine ⟨![-1, -1, -1], hsign _ _ _ (Or.inr rfl) (Or.inr rfl) (Or.inr rfl), ?_⟩
        rw [hsum, h]
        change (2 : k) • -x = (-1 : k) • (x - y₁) + (-1 : k) • (x - y₂) + (-1 : k) • (x - y₃)
        rw [← hy₃def]
        module
      · refine ⟨![-1, 1, 1], hsign _ _ _ (Or.inr rfl) (Or.inl rfl) (Or.inl rfl), ?_⟩
        rw [hsum, h]
        change (2 : k) • y₁ = (-1 : k) • (x - y₁) + (1 : k) • (x - y₂) + (1 : k) • (x - y₃)
        rw [← hy₃def]
        module
      · refine ⟨![1, -1, -1], hsign _ _ _ (Or.inl rfl) (Or.inr rfl) (Or.inr rfl), ?_⟩
        rw [hsum, h]
        change (2 : k) • -y₁ = (1 : k) • (x - y₁) + (-1 : k) • (x - y₂) + (-1 : k) • (x - y₃)
        rw [← hy₃def]
        module
      · refine ⟨![1, -1, 1], hsign _ _ _ (Or.inl rfl) (Or.inr rfl) (Or.inl rfl), ?_⟩
        rw [hsum, h]
        change (2 : k) • y₂ = (1 : k) • (x - y₁) + (-1 : k) • (x - y₂) + (1 : k) • (x - y₃)
        rw [← hy₃def]
        module
      · refine ⟨![-1, 1, -1], hsign _ _ _ (Or.inr rfl) (Or.inl rfl) (Or.inr rfl), ?_⟩
        rw [hsum, h]
        change (2 : k) • -y₂ = (-1 : k) • (x - y₁) + (1 : k) • (x - y₂) + (-1 : k) • (x - y₃)
        rw [← hy₃def]
        module
      · refine ⟨![1, 1, -1], hsign _ _ _ (Or.inl rfl) (Or.inl rfl) (Or.inr rfl), ?_⟩
        rw [hsum, h]
        change (2 : k) • y₃ = (1 : k) • (x - y₁) + (1 : k) • (x - y₂) + (-1 : k) • (x - y₃)
        rw [← hy₃def]
        module
      · refine ⟨![-1, -1, 1], hsign _ _ _ (Or.inr rfl) (Or.inr rfl) (Or.inl rfl), ?_⟩
        rw [hsum, h]
        change (2 : k) • -y₃ = (-1 : k) • (x - y₁) + (-1 : k) • (x - y₂) + (1 : k) • (x - y₃)
        rw [← hy₃def]
        module
    · rintro ⟨c, hc, hv⟩
      rw [hsum] at hv
      rcases hc 0 with h0 | h0 <;> rcases hc 1 with h1 | h1 <;> rcases hc 2 with h2 | h2 <;>
        rw [h0, h1, h2] at hv
      · rw [key x (by rw [hv, ← hy₃def]; module)]
        exact hx
      · rw [key y₃ (by rw [hv, ← hy₃def]; module)]
        exact hy₃
      · rw [key y₂ (by rw [hv, ← hy₃def]; module)]
        exact hy₂
      · rw [key (-y₁) (by rw [hv, ← hy₃def]; module)]
        exact S.neg_mem y₁ hy₁
      · rw [key y₁ (by rw [hv, ← hy₃def]; module)]
        exact hy₁
      · rw [key (-y₂) (by rw [hv, ← hy₃def]; module)]
        exact S.neg_mem y₂ hy₂
      · rw [key (-y₃) (by rw [hv, ← hy₃def]; module)]
        exact S.neg_mem y₃ hy₃
      · rw [key (-x) (by rw [hv, ← hy₃def]; module)]
        exact S.neg_mem x hx
  exact ⟨![x - y₁, x - y₂, x - y₃], 4 * B x x / 3, hs, hee, horth, hXiff,
    mem_iff_of_forall_mem_iff hs hee horth hXiff
      (fun u hu u' hu' h h' => (S.sub_mem_and_add_mem hu hu' h h').1)
      (fun g hg => S.exists_eq_sub hg)⟩

/-- **The frame.**  If any two vectors of `X` that are not equal or opposite are orthogonal,
then `X = {± x i}` for an orthogonal family `x` of at least three vectors, and
`Phi = {± x i ± x j}`. -/
theorem isFrameShapeD (h0 : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → x ≠ -y → B x y = 0) :
    IsFrameShapeD B Phi X := by
  classical
  have : IsAddTorsionFree V := .of_isTorsionFree k V
  obtain ⟨x₀, hx₀⟩ := S.orbit.nonempty
  -- there are at least three pairs of opposite vectors
  obtain ⟨y₀, hy₀, hxy, hxy'⟩ : ∃ y ∈ X, x₀ ≠ y ∧ x₀ ≠ -y := by
    by_contra hcon
    have hall : ∀ u ∈ X, u = x₀ ∨ u = -x₀ := by
      intro u hu
      by_contra hu'
      simp only [not_or] at hu'
      exact hcon ⟨u, hu, fun e => hu'.1 e.symm, fun e => hu'.2 (by rw [e, neg_neg])⟩
    have hPhi : ∀ g, g ∉ Phi := by
      intro g hg
      obtain ⟨u, hu, v, hv, huv, huv', rfl⟩ := S.exists_eq_sub hg
      rcases hall u hu with rfl | rfl <;> rcases hall v hv with rfl | rfl
      · exact huv rfl
      · exact huv' (neg_neg _).symm
      · exact huv' rfl
      · exact huv rfl
    have hspan := S.orbit.mem_span x₀ hx₀
    have hempty : (Phi : Set V) = ∅ := Set.eq_empty_of_forall_notMem fun g hg => hPhi g hg
    rw [hempty, Submodule.span_empty, Submodule.mem_bot] at hspan
    exact S.orbit.ne_zero x₀ hx₀ hspan
  obtain ⟨z₀, hz₀, hzx, hzx', hzy, hzy'⟩ := S.exists_ne_of_ne hx₀ hy₀ hxy hxy'
  obtain ⟨ha, -⟩ := S.form_cases hx₀ hy₀ hxy hxy'
  -- one vector of each pair
  obtain ⟨n, x, hxX, hxne, hXx⟩ := X.exists_fin_ne_neg
  have hxinj : ∀ i j, x i = x j → i = j := fun i j h => by
    by_contra hij
    exact (hxne i j hij).1 h
  have hxneg : ∀ i j, x i ≠ -x j := fun i j h => by
    by_cases hij : i = j
    · rw [hij] at h
      exact S.orbit.ne_zero _ (hxX j) (self_eq_neg.mp h)
    · exact (hxne i j hij).2 h
  have hXiff : ∀ v, v ∈ X ↔ ∃ i, v = x i ∨ v = -x i := fun v => by
    refine ⟨hXx v, ?_⟩
    rintro ⟨i, rfl | rfl⟩
    · exact hxX i
    · exact S.neg_mem _ (hxX i)
  -- three directions
  have hn : 3 ≤ n := by
    obtain ⟨i, hi⟩ := hXx x₀ hx₀
    obtain ⟨j, hj⟩ := hXx y₀ hy₀
    obtain ⟨l, hl⟩ := hXx z₀ hz₀
    have hne : ∀ {a b : V} {p q : Fin n}, a ≠ b → a ≠ -b → (a = x p ∨ a = -x p) →
        (b = x q ∨ b = -x q) → p ≠ q := by
      rintro a b p q hab hab' (rfl | rfl) (rfl | rfl) rfl
      · exact hab rfl
      · exact hab' (neg_neg _).symm
      · exact hab' rfl
      · exact hab rfl
    have h3 := Finset.two_lt_card_iff.mpr ⟨i, j, l, Finset.mem_univ i, Finset.mem_univ j,
      Finset.mem_univ l, hne hxy hxy' hi hj,
      hne hzx.symm (fun h => hzx' (by rw [h, neg_neg])) hi hl,
      hne hzy.symm (fun h => hzy' (by rw [h, neg_neg])) hj hl⟩
    rwa [Finset.card_univ, Fintype.card_fin] at h3
  have hsub : ∀ i j, i ≠ j → x i - x j ∈ Phi ∧ x i + x j ∈ Phi := fun i j hij =>
    S.sub_mem_and_add_mem (hxX i) (hxX j) (fun h => hij (hxinj i j h)) (hxneg i j)
  refine ⟨n, x, B x₀ x₀, hn, ⟨ha, fun i => S.form_self (hxX i) hx₀, fun i j hij =>
    h0 _ (hxX i) _ (hxX j) (fun h => hij (hxinj i j h)) (hxneg i j), hXiff⟩,
    fun v => ⟨fun hv => ?_, ?_⟩⟩
  · obtain ⟨u, hu, w, hw, huw, huw', rfl⟩ := S.exists_eq_sub hv
    obtain ⟨i, hi⟩ := (hXiff u).mp hu
    obtain ⟨j, hj⟩ := (hXiff w).mp hw
    have hij : i ≠ j := by
      rintro rfl
      rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
      · exact huw rfl
      · exact huw' (neg_neg _).symm
      · exact huw' rfl
      · exact huw rfl
    rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
    · exact ⟨i, j, hij, Or.inr (Or.inl rfl)⟩
    · exact ⟨i, j, hij, Or.inl (sub_neg_eq_add _ _)⟩
    · exact ⟨i, j, hij, Or.inr (Or.inr (by abel))⟩
    · exact ⟨j, i, hij.symm, Or.inr (Or.inl (by abel))⟩
  · rintro ⟨i, j, hij, rfl | rfl | rfl⟩
    · exact (hsub i j hij).2
    · exact (hsub i j hij).1
    · have h1 := (S.sub_mem_and_add_mem (S.neg_mem _ (hxX i)) (hxX j)
        (fun h => hxneg j i h.symm) (fun h => hij (hxinj i j (neg_injective h)))).1
      rwa [← neg_add'] at h1

/-- An antipodal small orbit is a frame with the roots `±x i ± x j`, or the cube. -/
theorem isFrameShapeD_or_isCubeShape : IsFrameShapeD B Phi X ∨ IsCubeShape B Phi X := by
  by_cases h0 : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → x ≠ -y → B x y = 0
  · exact Or.inl (S.isFrameShapeD h0)
  · right
    push Not at h0
    obtain ⟨x, hx, y, hy, hxy, hxy', hB⟩ := h0
    obtain ⟨ha, -⟩ := S.form_cases hx hy hxy hxy'
    rcases S.form_eq_zero_or_three_mul_form_eq hx hy hxy hxy' with h | h | h
    · exact absurd h hB
    · exact S.isCubeShape hx hy ha h
    · refine S.isCubeShape hx (S.neg_mem y hy) ha ?_
      rw [map_neg]
      linear_combination -h

end IsAntipodal

/-- **Symmetric small orbits of minuscule vectors.**  Let `X` be a small orbit of the root set
`Phi` such that the coefficients of the vectors of `X` on the roots are `0`, `1` or `-1`, the
opposite of a vector of `X` is in `X`, and the double of a vector of `X` is not a root.  Then
`X = {± x i}` for an orthogonal family `x` of at least three vectors and `Phi = {± x i ± x j}`,
or `X = {(± e 0 ± e 1 ± e 2) / 2}` for an orthogonal family `e` of three vectors and
`Phi = {± e i, ± e i ± e j}`. -/
theorem IsSmallOrbit.isFrameShapeD_or_isCubeShape [CharZero k] (h : IsRootSet B Phi)
    (hX : IsSmallOrbit B Phi X)
    (hmin : ∀ x ∈ X, ∀ g ∈ Phi, coef B x g = 0 ∨ coef B x g = 1 ∨ coef B x g = -1)
    (hneg : ∀ x ∈ X, -x ∈ X) (h2 : ∀ x ∈ X, (2 : k) • x ∉ Phi) :
    IsFrameShapeD B Phi X ∨ IsCubeShape B Phi X :=
  IsAntipodal.isFrameShapeD_or_isCubeShape ⟨h, hX, hmin, hneg, h2⟩

end SmallOrbit
