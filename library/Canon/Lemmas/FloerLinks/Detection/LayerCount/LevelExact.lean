/-
The graded pieces of an exact complex with a filtration, and its signed count of basis elements.
-/
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Order.UpperLower.Basic

/-!
# Exact levels of an exact complex

A square matrix `M` acts on row vectors; `FloerLinks.Detection.IsExactOn M s` says that on the
vectors supported in `s`, read at the indices of `s` only, every cycle is a boundary.  If `M`
squares to zero, keeps `s`, does not raise a function `κ` and is exact on `s`, and all levels of
`κ` but one are exact, then so is that one (`FloerLinks.Detection.IsExactOn.level`).  A level
on which the nonzero entries match the indices in pairs is exact
(`FloerLinks.Detection.isExactOn_of_matched`), and the signed number of indices of an exact
set vanishes when the entries change the sign
(`FloerLinks.Detection.IsExactOn.sum_sign_eq_zero`).
-/

open Matrix Function

namespace FloerLinks.Detection

variable {α k : Type*} [Fintype α] [CommRing k] {M : Matrix α α k} {s t : Set α}

/-- On the vectors supported in `s`, read at the indices of `s`, every cycle of the matrix is a
boundary. -/
def IsExactOn (M : Matrix α α k) (s : Set α) : Prop :=
  ∀ z : α → k, support z ⊆ s → (∀ y ∈ s, (z ᵥ* M) y = 0) →
    ∃ w : α → k, support w ⊆ s ∧ ∀ y ∈ s, (w ᵥ* M) y = z y

/-- The product with a matrix at an index only sees the sources of nonzero entries. -/
theorem vecMul_congr_of_ne_zero {z z' : α → k} {y : α}
    (h : ∀ x, M x y ≠ 0 → z x = z' x) : (z ᵥ* M) y = (z' ᵥ* M) y := by
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hx : M x y = 0
  · simp [hx]
  · rw [h x hx]

/-- The entries leading out of the support determine where a product vanishes. -/
theorem vecMul_eq_zero_of_forall {z : α → k} {y : α} (h : ∀ x, z x ≠ 0 → M x y = 0) :
    (z ᵥ* M) y = 0 := by
  refine Finset.sum_eq_zero fun x _ => ?_
  by_cases hx : z x = 0
  · simp [hx]
  · simp [h x hx]

/-- A part of an exact set that no entry joins to the rest is exact. -/
theorem IsExactOn.of_summand (hex : IsExactOn M t) (hst : s ⊆ t)
    (h : ∀ x ∈ t, ∀ y ∈ t, M x y ≠ 0 → (x ∈ s ↔ y ∈ s)) : IsExactOn M s := by
  classical
  intro z hz hcyc
  obtain ⟨w, hw, hwz⟩ := hex z (hz.trans hst) fun y hy => by
    by_cases hys : y ∈ s
    · exact hcyc y hys
    · exact vecMul_eq_zero_of_forall fun x hx => by_contra fun hM =>
        hys ((h x (hst (hz hx)) y hy hM).1 (hz hx))
  refine ⟨s.indicator w, Set.support_indicator_subset, fun y hy => ?_⟩
  rw [← hwz y (hst hy)]
  refine vecMul_congr_of_ne_zero fun x hx => ?_
  by_cases hxs : x ∈ s
  · rw [Set.indicator_of_mem hxs]
  · rw [Set.indicator_of_notMem hxs]
    by_contra hne
    exact hxs ((h x (hw (Ne.symm hne)) y (hst hy) hx).2 hy)

section Levels

variable {L : Type*} [LinearOrder L] {κ : α → L}
  (hcl : ∀ x y, M x y ≠ 0 → (x ∈ s ↔ y ∈ s))
  (hκ : ∀ x ∈ s, ∀ y ∈ s, M x y ≠ 0 → κ y ≤ κ x)

include hcl in
/-- The product of a vector supported in a closed set stays there. -/
theorem support_vecMul_subset {z : α → k} (hz : support z ⊆ s) : support (z ᵥ* M) ⊆ s :=
  fun y hy => by
    by_contra hys
    exact hy (vecMul_eq_zero_of_forall fun x hx => by_contra fun hM =>
      hys ((hcl x y hM).1 (hz hx)))

include hcl hκ in
/-- The product of a vector does not reach above its support. -/
theorem exists_le_of_vecMul_ne_zero {z : α → k} (hz : support z ⊆ s) {y : α}
    (hy : (z ᵥ* M) y ≠ 0) : ∃ x, z x ≠ 0 ∧ κ y ≤ κ x := by
  by_contra! hc
  refine hy (vecMul_eq_zero_of_forall fun x hx => by_contra fun hM => ?_)
  exact absurd (hc x hx) (not_lt.2 (hκ x (hz hx) y ((hcl x y hM).1 (hz hx)) hM))

include hcl hκ in
/-- **Stripping levels from the top.**  In a lower set `D` let the levels of `R` be those above
all others and exact; a vector on `s` whose levels lie in `D` and whose product vanishes at the
levels of `R` is, up to a boundary from these levels, supported outside them. -/
theorem exists_strip (hsq : M * M = 0) {D R : Set L} (hD : IsLowerSet D)
    (hR : ∀ a ∈ R, ∀ b ∈ D, a ≤ b → b ∈ R)
    (hlev : ∀ c ∈ R, IsExactOn M {x | x ∈ s ∧ κ x = c}) :
    ∀ z : α → k, support z ⊆ {x | x ∈ s ∧ κ x ∈ D} →
      (∀ y ∈ s, κ y ∈ R → (z ᵥ* M) y = 0) →
      ∃ w : α → k, support w ⊆ {x | x ∈ s ∧ κ x ∈ D ∧ κ x ∈ R} ∧
        support (z - w ᵥ* M) ⊆ {x | x ∈ s ∧ κ x ∈ D ∧ κ x ∉ R} := by
  classical
  intro z
  induction hN : (Finset.univ.filter fun x => ∃ y, z y ≠ 0 ∧ κ x ≤ κ y).card
    using Nat.strong_induction_on generalizing z with
  | _ N ih =>
    intro hz hcyc
    by_cases h0 : z = 0
    · refine ⟨0, by simp, ?_⟩
      simp [h0]
    obtain ⟨x₀, hx₀, hmax⟩ := (Finset.univ.filter fun x => z x ≠ 0).exists_max_image κ (by
      obtain ⟨x, hx⟩ := Function.ne_iff.1 h0
      exact ⟨x, by simpa using hx⟩)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx₀ hmax
    have hzs : support z ⊆ s := fun x hx => (hz hx).1
    by_cases hc : κ x₀ ∈ R
    swap
    · refine ⟨0, by simp, fun x hx => ?_⟩
      simp only [zero_vecMul, sub_zero] at hx
      exact ⟨hzs hx, (hz hx).2, fun hxR => hc (hR _ hxR _ (hz hx₀).2 (hmax x hx))⟩
    -- the highest level
    set B : Set α := {x | x ∈ s ∧ κ x = κ x₀}
    obtain ⟨v, hv, hvz⟩ := hlev _ hc (B.indicator z) Set.support_indicator_subset fun y hy => by
      rw [← hcyc y hy.1 (hy.2.symm ▸ hc)]
      refine vecMul_congr_of_ne_zero fun x hx => ?_
      by_cases hxB : x ∈ B
      · rw [Set.indicator_of_mem hxB]
      · rw [Set.indicator_of_notMem hxB]
        by_contra hne
        have hx' : z x ≠ 0 := Ne.symm hne
        exact hxB ⟨hzs hx', le_antisymm (hmax x hx') (hy.2 ▸ hκ x (hzs hx') y hy.1 hx)⟩
    set z' := z - v ᵥ* M with hz'
    have hvs : support v ⊆ s := fun x hx => (hv hx).1
    have hlow : ∀ x, z' x ≠ 0 → x ∈ s ∧ κ x < κ x₀ := by
      intro x hx
      have hxs : x ∈ s := by
        by_contra hxs
        refine hx ?_
        have h1 : z x = 0 := by_contra fun h => hxs (hzs h)
        have h2 : (v ᵥ* M) x = 0 := by_contra fun h => hxs (support_vecMul_subset hcl hvs h)
        simp [hz', h1, h2]
      have hle : κ x ≤ κ x₀ := by
        by_cases h1 : z x = 0
        · have h2 : (v ᵥ* M) x ≠ 0 := fun h => hx (by simp [hz', h1, h])
          obtain ⟨y, hy, hxy⟩ := exists_le_of_vecMul_ne_zero hcl hκ hvs h2
          exact (hv hy).2 ▸ hxy
        · exact hmax x h1
      refine ⟨hxs, lt_of_le_of_ne hle fun e => hx ?_⟩
      have := hvz x ⟨hxs, e⟩
      rw [Set.indicator_of_mem (show x ∈ B from ⟨hxs, e⟩)] at this
      simp [hz', this]
    have hlt : (Finset.univ.filter fun x => ∃ y, z' y ≠ 0 ∧ κ x ≤ κ y).card < N := by
      subst hN
      refine Finset.card_lt_card (Finset.ssubset_iff_of_subset ?_ |>.2 ⟨x₀, ?_, ?_⟩)
      · intro x hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
        obtain ⟨y, hy, hxy⟩ := hx
        exact ⟨x₀, hx₀, hxy.trans (hlow y hy).2.le⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨x₀, hx₀, le_rfl⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_exists, not_and, not_le]
        exact fun y hy => (hlow y hy).2
    obtain ⟨w, hw, hres⟩ := ih _ hlt z' rfl
      (fun x hx => ⟨(hlow x hx).1, hD (hlow x hx).2.le (hz hx₀).2⟩)
      (fun y hy hyR => by
        rw [hz', sub_vecMul, vecMul_vecMul, hsq, vecMul_zero, sub_zero]
        exact hcyc y hy hyR)
    refine ⟨v + w, fun x hx => ?_, ?_⟩
    · by_cases h1 : v x = 0
      · exact hw (fun h => hx (by simp [h1, h]))
      · obtain ⟨hxs, hxc⟩ := hv h1
        exact ⟨hxs, hxc.symm ▸ (hz hx₀).2, hxc.symm ▸ hc⟩
    · rwa [add_vecMul, ← sub_sub, ← hz']

include hcl hκ in
/-- **A level of an exact complex is exact when all the others are.** -/
theorem IsExactOn.level (hsq : M * M = 0) (hex : IsExactOn M s) {ψ : L}
    (hlev : ∀ c, c ≠ ψ → IsExactOn M {x | x ∈ s ∧ κ x = c}) :
    IsExactOn M {x | x ∈ s ∧ κ x = ψ} := by
  intro z hz hcyc
  have hzs : support z ⊆ s := fun x hx => (hz hx).1
  have hsq' : ∀ v : α → k, (v ᵥ* M) ᵥ* M = 0 := fun v => by
    rw [vecMul_vecMul, hsq, vecMul_zero]
  -- the boundary lies below and is a boundary there
  obtain ⟨u, hu, hur⟩ := exists_strip hcl hκ hsq (D := Set.Iio ψ) (R := Set.Iio ψ)
    (isLowerSet_Iio ψ) (fun a _ b hb _ => hb) (fun c hc => hlev c (ne_of_lt hc)) (z ᵥ* M)
    (fun y hy => by
      have hys := support_vecMul_subset hcl hzs hy
      obtain ⟨x, hx, hyx⟩ := exists_le_of_vecMul_ne_zero hcl hκ hzs hy
      refine ⟨hys, lt_of_le_of_ne ((hz hx).2 ▸ hyx) fun e => hy (hcyc y ⟨hys, e⟩)⟩)
    (fun y _ _ => by rw [hsq' z]; rfl)
  have huz : u ᵥ* M = z ᵥ* M := (sub_eq_zero.1 (Function.support_eq_empty_iff.1
    (Set.eq_empty_of_forall_notMem fun x hx => (hur hx).2.2 (hur hx).2.1))).symm
  have hzu : support (z - u) ⊆ s := fun x hx => by
    by_cases h : z x = 0
    · exact (hu (fun h' => hx (by simp [h, h']))).1
    · exact hzs h
  obtain ⟨w, hw, hwz⟩ := hex (z - u) hzu fun y _ => by
    rw [sub_vecMul, huz, sub_self]; rfl
  -- lower the preimage
  obtain ⟨v, hv, hvr⟩ := exists_strip hcl hκ hsq (D := Set.univ) (R := Set.Ioi ψ)
    isLowerSet_univ (fun a ha b _ hab => lt_of_lt_of_le ha hab)
    (fun c hc => hlev c (ne_of_gt hc)) w (fun x hx => ⟨hw hx, trivial⟩) (fun y hy hy' => by
      rw [hwz y hy]
      have h1 : z y = 0 := by_contra fun h => absurd (hz h).2 (ne_of_gt hy')
      have h2 : u y = 0 := by_contra fun h => lt_asymm hy' (hu h).2.1
      simp [h1, h2])
  refine ⟨{x | x ∈ s ∧ κ x = ψ}.indicator (w - v ᵥ* M), Set.support_indicator_subset,
    fun y hy => ?_⟩
  have hu0 : u y = 0 := by_contra fun h => absurd hy.2 (ne_of_lt (hu h).2.1)
  have : ((w - v ᵥ* M) ᵥ* M) y = z y := by
    rw [sub_vecMul, hsq', sub_zero, hwz y hy.1, Pi.sub_apply, hu0, sub_zero]
  rw [← this]
  refine vecMul_congr_of_ne_zero fun x hx => ?_
  by_cases hxL : x ∈ {x | x ∈ s ∧ κ x = ψ}
  · rw [Set.indicator_of_mem hxL]
  · rw [Set.indicator_of_notMem hxL]
    by_contra hne
    obtain ⟨hxs, -, hxle⟩ := hvr (show (w - v ᵥ* M) x ≠ 0 from Ne.symm hne)
    exact hxL ⟨hxs, le_antisymm (not_lt.1 hxle) (hy.2 ▸ hκ x hxs y hy.1 hx)⟩

end Levels

section Field

variable {K : Type*} [Field K] {N : Matrix α α K}

/-- **A matched set is exact**: each index of it is an end of exactly one nonzero entry of it, and
no such entry is diagonal. -/
theorem isExactOn_of_matched
    (hm : ∀ a ∈ s, ∃! e : α × α, e.1 ∈ s ∧ e.2 ∈ s ∧ N e.1 e.2 ≠ 0 ∧ (a = e.1 ∨ a = e.2))
    (hdiag : ∀ a ∈ s, N a a = 0) : IsExactOn N s := by
  classical
  intro z hz hcyc
  -- the entry at a source vanishes
  have hsrc : ∀ a ∈ s, ∀ b ∈ s, N a b ≠ 0 → z a = 0 := by
    intro a ha b hb hab
    have h := hcyc b hb
    rw [show (z ᵥ* N) b = z a * N a b from ?_] at h
    · exact (mul_eq_zero.1 h).resolve_right hab
    refine Fintype.sum_eq_single (f := fun x => z x * N x b) a fun x hx => ?_
    by_contra hne
    obtain ⟨h1, h2⟩ := mul_ne_zero_iff.1 hne
    exact hx (congrArg Prod.fst ((hm b hb).unique (y₁ := (x, b)) (y₂ := (a, b))
      ⟨hz h1, hb, h2, Or.inr rfl⟩ ⟨ha, hb, hab, Or.inr rfl⟩))
  refine ⟨fun a => if h : a ∈ s ∧ ∃ b ∈ s, N a b ≠ 0 then z h.2.choose / N a h.2.choose else 0,
    fun a ha => ?_, fun y hy => ?_⟩
  · rw [mem_support] at ha
    split_ifs at ha with h
    · exact h.1
    · exact absurd rfl ha
  obtain ⟨⟨p, q⟩, ⟨hp, hq, hpq, hor⟩, huniq⟩ := hm y hy
  rcases hor with rfl | rfl
  · -- a source receives nothing
    rw [hsrc y hy q hq hpq]
    refine vecMul_eq_zero_of_forall fun x hx => by_contra fun hM => ?_
    split_ifs at hx with h
    · have := huniq (x, y) ⟨h.1, hy, hM, Or.inr rfl⟩
      rw [Prod.mk.injEq] at this
      rw [this.1] at hM
      exact hM (hdiag y hy)
    · exact hx rfl
  · refine (Fintype.sum_eq_single (f := fun x => (dite _ _ _) * N x y) p fun x hx => ?_).trans ?_
    · by_contra hne
      obtain ⟨h1, h2⟩ := mul_ne_zero_iff.1 hne
      have hxs : x ∈ s := by
        by_contra hxs
        exact h1 (dif_neg fun h => hxs h.1)
      exact hx (congrArg Prod.fst (huniq (x, y) ⟨hxs, hy, h2, Or.inr rfl⟩))
    · have h : p ∈ s ∧ ∃ b ∈ s, N p b ≠ 0 := ⟨hp, y, hy, hpq⟩
      obtain ⟨hc₁, hc₂⟩ := h.2.choose_spec
      have hy' : h.2.choose = y := congrArg Prod.snd ((hm p hp).unique
        (y₁ := (p, h.2.choose)) (y₂ := (p, y)) ⟨hp, hc₁, hc₂, Or.inl rfl⟩
        ⟨hp, hy, hpq, Or.inl rfl⟩)
      rw [dif_pos h, hy', div_mul_cancel₀ _ hpq]

open Classical in
/-- **An exact set has signed count zero** for signs that the entries change. -/
theorem IsExactOn.sum_sign_eq_zero (hex : IsExactOn N s)
    (hcl : ∀ x y, N x y ≠ 0 → (x ∈ s ↔ y ∈ s)) (hsq : N * N = 0) (ε : α → ℤˣ)
    (hε : ∀ x y, N x y ≠ 0 → ε y = -ε x) :
    ∑ x ∈ Finset.univ.filter (fun x => x ∈ s), (ε x : ℤ) = 0 := by
  let part : ℤˣ → Set α := fun u => {x | x ∈ s ∧ ε x = u}
  let res : (A B : Set α) → (A → K) →ₗ[K] (B → K) := fun A B =>
    Matrix.vecMulLinear (N.submatrix Subtype.val Subtype.val)
  let f : (u : ℤˣ) → ((part u) → K) →ₗ[K] ((part (-u)) → K) := fun u => res (part u) (part (-u))
  let g : (u : ℤˣ) → ((part (-u)) → K) →ₗ[K] ((part u) → K) := fun u => res (part (-u)) (part u)
  -- products at indices of one sign only see the other sign
  have hval : ∀ (A B : Set α) (v : α → K) (b : B), (∀ x, N x b ≠ 0 → v x ≠ 0 → x ∈ A) →
      res A B (fun a : A => v a) b = (v ᵥ* N) b := by
    intro A B v b hv
    show ∑ a : A, v a * N a b = ∑ x, v x * N x b
    rw [← Finset.sum_subtype (Finset.univ.filter (fun x => x ∈ A)) (fun x => by simp)
      fun x => v x * N x b]
    refine Finset.sum_subset (Finset.subset_univ _) fun x _ hx => ?_
    by_contra hne
    obtain ⟨h1, h2⟩ := mul_ne_zero_iff.1 hne
    exact hx (by simp [hv x h2 h1])
  have hkey : ∀ u, LinearMap.ker (f u) = LinearMap.range (g u) := by
    intro u
    ext z
    constructor
    · intro hzk
      let z' : α → K := fun x => if h : x ∈ part u then z ⟨x, h⟩ else 0
      have hz' : ∀ a : part u, z' a = z a := fun a => dif_pos a.2
      have hsupp : ∀ x, z' x ≠ 0 → x ∈ part u := fun x hx => by
        by_contra h
        exact hx (dif_neg h)
      obtain ⟨w, hw, hwz⟩ := hex z' (fun x hx => (hsupp x hx).1) fun y hy => by
        by_cases hyu : ε y = -u
        · rw [← hval (part u) (part (-u)) z' ⟨y, hy, hyu⟩ fun x _ hx => hsupp x hx]
          simp only [hz']
          exact congrFun (LinearMap.mem_ker.1 hzk) ⟨y, hy, hyu⟩
        · refine vecMul_eq_zero_of_forall fun x hx => by_contra fun hM => hyu ?_
          rw [hε x y hM, (hsupp x hx).2]
      refine ⟨fun a => w a, funext fun b => ?_⟩
      show res (part (-u)) (part u) (fun a => w a) b = z b
      rw [hval (part (-u)) (part u) w b fun x hM hx =>
        ⟨hw hx, by rw [← b.2.2, hε x b hM, neg_neg]⟩, hwz b b.2.1, hz']
    · rintro ⟨w, rfl⟩
      refine LinearMap.mem_ker.2 (funext fun b => ?_)
      let w' : α → K := fun x => if h : x ∈ part (-u) then w ⟨x, h⟩ else 0
      have hw' : (fun a : part (-u) => w' a) = w := funext fun a => dif_pos a.2
      have hsupp : ∀ x, w' x ≠ 0 → x ∈ part (-u) := fun x hx => by
        by_contra h
        exact hx (dif_neg h)
      have hgw : g u w = fun a : part u => (w' ᵥ* N) a := funext fun a => by
        rw [← hw']
        exact hval (part (-u)) (part u) w' a fun x _ hx => hsupp x hx
      show res (part u) (part (-u)) (g u w) b = 0
      rw [hgw, hval (part u) (part (-u)) (w' ᵥ* N) b fun x hM hx => ⟨(hcl x b hM).2 b.2.1,
        by rw [← neg_inj, ← hε x b hM, b.2.2]⟩, vecMul_vecMul, hsq, vecMul_zero]
      rfl
  have hcard : Fintype.card (part 1) = Fintype.card (part (-1)) := by
    have hneg : -(-1 : ℤˣ) = 1 := neg_neg 1
    have h1 := LinearMap.finrank_range_add_finrank_ker (f 1)
    have h2 := LinearMap.finrank_range_add_finrank_ker (g 1)
    rw [Module.finrank_fintype_fun_eq_card] at h1 h2
    have h3 : LinearMap.ker (g 1) = LinearMap.range (f 1) := by
      have h := hkey (-1)
      dsimp only [f, g] at h ⊢
      rw [hneg] at h
      exact h
    rw [hkey 1] at h1
    rw [h3] at h2
    omega
  have hsplit : ∀ x, (ε x : ℤ) = (if ε x = 1 then 1 else 0) - (if ε x = -1 then 1 else 0) :=
    fun x => by rcases Int.units_eq_one_or (ε x) with h | h <;> simp [h]
  rw [Finset.sum_congr rfl fun x _ => hsplit x, Finset.sum_sub_distrib, sub_eq_zero,
    ← Finset.natCast_card_filter, ← Finset.natCast_card_filter, Finset.filter_filter,
    Finset.filter_filter]
  exact_mod_cast (Fintype.card_subtype _).symm.trans (hcard.trans (Fintype.card_subtype _))

end Field

end FloerLinks.Detection
