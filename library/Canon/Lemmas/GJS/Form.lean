/-
The inner product on formal combinations of boxes.
-/
import Canon.Lemmas.GJS.Null
import Mathlib.Analysis.InnerProductSpace.Defs

/-!
# The inner product on formal combinations of boxes

The inner product of two boxes `x`, `y` of the same level is the trace of `y` above the
reflection of `x`; lists of slices that are not boxes are orthogonal to everything.  It is a
positive semidefinite Hermitian form, boxes with different numbers of top points are
orthogonal, and negligible combinations are in its kernel.

## Main definitions

* `PlanarAlgebraB.GJS.gram`: the form.
* `PlanarAlgebraB.GJS.gramCore`: the form as a pre-inner product.
-/

open scoped ComplexConjugate ComplexOrder

namespace PlanarAlgebraB.GJS

universe u v

variable {L : ℕ → Type u} {P : ℕ → Type v} [∀ k, Ring (P k)] [∀ k, Algebra ℂ (P k)]
  {incl : ∀ k, P k →ₐ[ℂ] P (k + 1)} [∀ k, InvolutiveStar (L k)]

/-- The inner product of two formal combinations of lists of slices: on boxes `x`, `y` it is
the trace of `y` above the reflection of `x`, and lists that are not boxes count for zero. It is
conjugate linear in the first argument. -/
noncomputable def gram (Φ : Presentation ℂ L P incl) (u v : V L) : ℂ :=
  tauL Φ (cut 0 v * starL (cut 0 u))

variable {Φ : Presentation ℂ L P incl}

omit [∀ k, InvolutiveStar (L k)] in
/-- The cut is idempotent. -/
private theorem cut_cut (i : ℕ) (u : V L) : cut i (cut i u) = cut i u := by
  classical
  have h : (cut (L := L) i).comp (cut i) = cut i := by
    refine WordCalc.ext_wd fun w => ?_
    rw [LinearMap.comp_apply, cut_wd]
    split_ifs with hw
    · rw [cut_wd, if_pos hw]
    · rw [map_zero]
  exact LinearMap.congr_fun h u

omit [∀ k, InvolutiveStar (L k)] in
/-- The cut fixes the combinations of lists of slices from `p` points to `q ≥ p` points. -/
private theorem cut_zero_of_mem_hom {p q : ℕ} (hpq : p ≤ q) {u : V L} (hu : u ∈ Hom p q) :
    cut 0 u = u := by
  classical
  unfold Hom at hu
  induction hu using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨w, hw, rfl⟩ := hx
    rw [cut_wd, if_pos ⟨⟨p, isAt_of_valid hw hpq⟩, Nat.zero_le _⟩]
  | zero => exact map_zero _
  | add x y _ _ hx hy => rw [map_add, hx, hy]
  | smul c x _ hx => rw [map_smul, hx]

/-- The form is additive in the first argument. -/
theorem gram_add_left (u u' v : V L) : gram Φ (u + u') v = gram Φ u v + gram Φ u' v := by
  unfold gram
  rw [map_add, starL_add, mul_add, map_add]

/-- The form is conjugate linear in the first argument. -/
theorem gram_smul_left (c : ℂ) (u v : V L) : gram Φ (c • u) v = conj c * gram Φ u v := by
  unfold gram
  rw [map_smul, starL_smul, mul_smul_comm, map_smul, smul_eq_mul]

/-- The form is additive in the second argument. -/
theorem gram_add_right (u v v' : V L) : gram Φ u (v + v') = gram Φ u v + gram Φ u v' := by
  unfold gram
  rw [map_add, add_mul, map_add]

/-- The form is linear in the second argument. -/
theorem gram_smul_right (c : ℂ) (u v : V L) : gram Φ u (c • v) = c * gram Φ u v := by
  unfold gram
  rw [map_smul, smul_mul_assoc, map_smul, smul_eq_mul]

/-- The form vanishes when its first argument is zero. -/
theorem gram_zero_left (v : V L) : gram Φ 0 v = 0 := by
  unfold gram
  rw [map_zero, starL_zero, mul_zero, map_zero]

/-- The form vanishes when its second argument is zero. -/
theorem gram_zero_right (u : V L) : gram Φ u 0 = 0 := by
  unfold gram
  rw [map_zero, zero_mul, map_zero]

/-- The form of a finite sum in the first argument. -/
theorem gram_sum_left {ι : Type*} (s : Finset ι) (f : ι → V L) (v : V L) :
    gram Φ (∑ i ∈ s, f i) v = ∑ i ∈ s, gram Φ (f i) v := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty, gram_zero_left]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, gram_add_left, ih]

/-- The form of a finite sum in the second argument. -/
theorem gram_sum_right {ι : Type*} (s : Finset ι) (u : V L) (f : ι → V L) :
    gram Φ u (∑ i ∈ s, f i) = ∑ i ∈ s, gram Φ u (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty, gram_zero_right]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, gram_add_right, ih]

/-- The form only sees the boxes of its arguments. -/
theorem gram_cut_left (u v : V L) : gram Φ (cut 0 u) v = gram Φ u v := by
  unfold gram
  rw [cut_cut]

/-- The form only sees the boxes of its arguments. -/
theorem gram_cut_right (u v : V L) : gram Φ u (cut 0 v) = gram Φ u v := by
  unfold gram
  rw [cut_cut]

/-- The form on typed combinations of boxes. -/
theorem gram_of_mem {p q : ℕ} (hpq : p ≤ q) {u v : V L} (hu : u ∈ Hom p q) (hv : v ∈ Hom p q) :
    gram Φ u v = tauL Φ (v * starL u) := by
  unfold gram
  rw [cut_zero_of_mem_hom hpq hu, cut_zero_of_mem_hom hpq hv]

/-- The reflection of the reflection of a list of slices is the list. -/
private theorem starWord_starWord (w : List (Slice L)) : starWord (starWord w) = w := by
  have e : ∀ g : Slice L, g.star.star = g := by
    rintro ⟨i, (_ | _) | ⟨k, x⟩⟩
    · rfl
    · rfl
    · show ((i, Sum.inr ⟨k, star (star x)⟩) : Slice L) = (i, Sum.inr ⟨k, x⟩)
      rw [star_star]
  induction w with
  | nil => rfl
  | cons g w ih => rw [starWord_cons, starWord_append, ih, starWord_cons, e]; rfl

/-- Boxes with different numbers of top points are orthogonal. -/
theorem gram_wd_eq_zero_of_deg_ne {x y : List (Slice L)} (hxy : deg x ≠ deg y) :
    gram Φ (WordCalc.wd x) (WordCalc.wd y) = 0 := by
  classical
  unfold gram
  rw [cut_wd, cut_wd]
  by_cases hx : IsGJS x ∧ 0 ≤ deg x
  · by_cases hy : IsGJS y ∧ 0 ≤ deg y
    · rw [if_pos hx, if_pos hy, starL_wd, ← WordCalc.wd_append]
      have e : tauL Φ (WordCalc.wd (y ++ starWord x)) = tau Φ (y ++ starWord x) :=
        ofWords_wd _ _
      rw [e]
      unfold tau
      rw [dif_neg]
      rintro ⟨p, hp⟩
      obtain ⟨c, hyc, hxc⟩ := hp.of_append
      have h1 := deg_of_valid hyc
      have h2 := hxc.star
      rw [starWord_starWord] at h2
      have h3 := deg_of_valid h2
      exact hxy (h3.trans h1.symm)
    · rw [if_neg hy, zero_mul, map_zero]
  · rw [if_neg hx, starL_zero, mul_zero, map_zero]

open Classical in
/-- The part of a formal combination on the boxes with exactly `d` top points. -/
private noncomputable def part (d : ℕ) : V L →ₗ[ℂ] V L :=
  ofWords fun w => if IsGJS w ∧ deg w = d then WordCalc.wd w else 0

omit [∀ k, InvolutiveStar (L k)] in
open Classical in
/-- The part with `d` top points of a list of slices. -/
private theorem part_wd (d : ℕ) (w : List (Slice L)) :
    part d (WordCalc.wd w : V L) = if IsGJS w ∧ deg w = d then WordCalc.wd w else 0 :=
  ofWords_wd _ _

omit [∀ k, InvolutiveStar (L k)] in
/-- The boxes of a combination are the sum of its parts with given numbers of top points. -/
private theorem exists_cut_eq_sum_part (v : V L) :
    ∃ N, ∀ M, N ≤ M → cut 0 v = ∑ d ∈ Finset.range M, part d v := by
  classical
  induction v using WordCalc.induction_wd with
  | zero => exact ⟨0, fun M _ => by simp⟩
  | add f g hf hg =>
    obtain ⟨N₁, h₁⟩ := hf
    obtain ⟨N₂, h₂⟩ := hg
    refine ⟨max N₁ N₂, fun M hM => ?_⟩
    rw [map_add, h₁ M (le_of_max_le_left hM), h₂ M (le_of_max_le_right hM),
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun d _ => (map_add _ _ _).symm
  | smul_wd c w =>
    refine ⟨deg w + 1, fun M hM => ?_⟩
    have key : cut 0 (WordCalc.wd w : V L) = ∑ d ∈ Finset.range M, part d (WordCalc.wd w) := by
      rw [cut_wd]
      by_cases hw : IsGJS w
      · rw [if_pos ⟨hw, Nat.zero_le _⟩, Finset.sum_eq_single (deg w)]
        · rw [part_wd, if_pos ⟨hw, rfl⟩]
        · intro d _ hd
          rw [part_wd, if_neg fun hh => hd hh.2.symm]
        · intro hd
          exact absurd (Finset.mem_range.mpr (by omega)) hd
      · rw [if_neg fun hh => hw hh.1]
        exact (Finset.sum_eq_zero fun d _ => by rw [part_wd, if_neg fun hh => hw hh.1]).symm
    rw [map_smul, key, Finset.smul_sum]
    exact Finset.sum_congr rfl fun d _ => (map_smul _ _ _).symm

omit [∀ k, InvolutiveStar (L k)] in
/-- The part with `d` top points of a combination is typed: it leads from `K` points to `d + K`
points for all large `K`. -/
private theorem exists_part_mem_hom (d : ℕ) (v : V L) :
    ∃ K₀, ∀ K, K₀ ≤ K → part d v ∈ Hom K (d + K) := by
  classical
  induction v using WordCalc.induction_wd with
  | zero => exact ⟨0, fun K _ => by rw [map_zero]; exact zero_mem _⟩
  | add f g hf hg =>
    obtain ⟨K₁, h₁⟩ := hf
    obtain ⟨K₂, h₂⟩ := hg
    refine ⟨max K₁ K₂, fun K hK => ?_⟩
    rw [map_add]
    exact add_mem (h₁ K (le_of_max_le_left hK)) (h₂ K (le_of_max_le_right hK))
  | smul_wd c w =>
    by_cases hw : IsGJS w ∧ deg w = d
    · obtain ⟨⟨k, hk⟩, rfl⟩ := hw
      refine ⟨k, fun K hK => ?_⟩
      rw [map_smul, part_wd, if_pos ⟨⟨k, hk⟩, rfl⟩]
      exact Submodule.smul_mem _ _ (wd_mem_hom (hk.mono hK))
    · refine ⟨0, fun K _ => ?_⟩
      rw [map_smul, part_wd, if_neg hw, smul_zero]
      exact zero_mem _

omit [∀ k, InvolutiveStar (L k)] in
/-- The boxes of a formal combination, sorted by their number of top points: they are typed
combinations of one common level. -/
theorem exists_cut_eq_sum (v : V L) :
    ∃ (K n : ℕ) (f : ℕ → V L), (∀ d, f d ∈ Hom K (d + K)) ∧
      cut 0 v = ∑ d ∈ Finset.range n, f d := by
  obtain ⟨n, hn⟩ := exists_cut_eq_sum_part v
  choose K₀ hK₀ using fun d => exists_part_mem_hom d v
  refine ⟨(Finset.range n).sup K₀, n, fun d => if d < n then part d v else 0, fun d => ?_, ?_⟩
  · beta_reduce
    by_cases hd : d < n
    · rw [if_pos hd]
      exact hK₀ d _ (Finset.le_sup (Finset.mem_range.mpr hd))
    · rw [if_neg hd]
      exact zero_mem _
  · rw [hn n le_rfl]
    exact Finset.sum_congr rfl fun d hd => (if_pos (Finset.mem_range.mp hd)).symm

/-- Typed combinations of boxes of one level with different numbers of top points are
orthogonal. -/
private theorem gram_eq_zero_of_mem_hom {K d d' : ℕ} (hdd : d ≠ d') {u v : V L}
    (hu : u ∈ Hom K (d + K)) (hv : v ∈ Hom K (d' + K)) : gram Φ u v = 0 := by
  unfold Hom at hu hv
  induction hu using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨w, hw, rfl⟩ := hx
    induction hv using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨w', hw', rfl⟩ := hy
      refine gram_wd_eq_zero_of_deg_ne ?_
      rw [deg_of_valid hw, deg_of_valid hw']
      omega
    | zero => exact gram_zero_right _
    | add y y' _ _ hy hy' => rw [gram_add_right, hy, hy', add_zero]
    | smul c y _ hy => rw [gram_smul_right, hy, mul_zero]
  | zero => exact gram_zero_left _
  | add x x' _ _ hx hx' => rw [gram_add_left, hx, hx', add_zero]
  | smul c x _ hx => rw [gram_smul_left, hx, mul_zero]

/-- The form of two sums of typed combinations sorted by their number of top points is the sum
of the forms of the parts. -/
theorem gram_sum_sum {K n : ℕ} {f g : ℕ → V L} (hf : ∀ d, f d ∈ Hom K (d + K))
    (hg : ∀ d, g d ∈ Hom K (d + K)) :
    gram Φ (∑ d ∈ Finset.range n, f d) (∑ d ∈ Finset.range n, g d) =
      ∑ d ∈ Finset.range n, gram Φ (f d) (g d) := by
  rw [gram_sum_left]
  refine Finset.sum_congr rfl fun d hd => ?_
  rw [gram_sum_right, Finset.sum_eq_single d]
  · intro d' _ hd'
    exact gram_eq_zero_of_mem_hom (Ne.symm hd') (hf d) (hg d')
  · intro hd'
    exact absurd hd hd'

variable [∀ k, StarRing (P k)] [∀ k, StarModule ℂ (P k)] {δ : ℝ}

/-- The form is Hermitian. -/
theorem gram_conj_symm (h : Std Φ δ) (u v : V L) : conj (gram Φ v u) = gram Φ u v := by
  unfold gram
  rw [← tauL_starL h, starL_mul, starL_starL]

/-- The form is positive semidefinite. -/
theorem gram_self_nonneg (h : Std Φ δ) (v : V L) : 0 ≤ gram Φ v v := by
  obtain ⟨K, n, f, hf, hv⟩ := exists_cut_eq_sum v
  rw [← gram_cut_left, ← gram_cut_right, hv, gram_sum_sum hf hf]
  refine Finset.sum_nonneg fun d _ => ?_
  rw [gram_of_mem (Nat.le_add_left K d) (hf d) (hf d)]
  exact tauL_mul_starL_nonneg h (hf d)

/-- The form as a pre-inner product on the formal combinations of lists of slices. -/
noncomputable abbrev gramCore (h : Std Φ δ) : PreInnerProductSpace.Core ℂ (V L) where
  inner := gram Φ
  conj_inner_symm := fun u v => gram_conj_symm h u v
  re_inner_nonneg := fun v => (Complex.nonneg_iff.mp (gram_self_nonneg h v)).1
  add_left := fun u u' v => gram_add_left u u' v
  smul_left := fun u v c => gram_smul_left c u v

/-- The Cauchy-Schwarz inequality in the form used here: a combination of norm zero is
orthogonal to everything. -/
theorem gram_eq_zero_of_self (h : Std Φ δ) {u : V L} (hu : gram Φ u u = 0) (v : V L) :
    gram Φ u v = 0 ∧ gram Φ v u = 0 := by
  have key : ‖gram Φ u v‖ * ‖gram Φ v u‖ ≤ (gram Φ u u).re * (gram Φ v v).re :=
    @InnerProductSpace.Core.inner_mul_inner_self_le ℂ (V L) _ _ _ (gramCore h) u v
  have hsymm : gram Φ v u = conj (gram Φ u v) := (gram_conj_symm h v u).symm
  rw [hu, Complex.zero_re, zero_mul, hsymm, RCLike.norm_conj] at key
  have h0 : ‖gram Φ u v‖ = 0 := by nlinarith [norm_nonneg (gram Φ u v)]
  have h1 : gram Φ u v = 0 := norm_eq_zero.mp h0
  exact ⟨h1, by rw [hsymm, h1, map_zero]⟩

/-- Negligible combinations of boxes have norm zero. -/
theorem gram_self_of_null (h : Std Φ δ) {p q : ℕ} (hpq : p ≤ q) {u : V L}
    (hu : u ∈ Null Φ p q) : gram Φ u u = 0 := by
  rw [gram_of_mem hpq (Null.mem_hom hu) (Null.mem_hom hu)]
  exact (Null.tauL_mul_starL h hu (Null.mem_hom hu)).1

/-- A typed combination of boxes of norm zero is negligible. -/
theorem null_of_gram_self (h : Std Φ δ) {p q : ℕ} (hpq : p ≤ q) {u : V L} (hu : u ∈ Hom p q)
    (h0 : gram Φ u u = 0) : u ∈ Null Φ p q := by
  refine ⟨hu, fun b hb => ?_⟩
  have hb' : starL b ∈ Hom p q := starL_mem_hom hb
  have e := gram_of_mem (Φ := Φ) hpq hb' hu
  rw [starL_starL] at e
  rw [← e]
  exact (gram_eq_zero_of_self h h0 (starL b)).2

/-- The sum of two combinations of norm zero has norm zero. -/
theorem gram_add_self_eq_zero (h : Std Φ δ) {u v : V L} (hu : gram Φ u u = 0)
    (hv : gram Φ v v = 0) : gram Φ (u + v) (u + v) = 0 := by
  rw [gram_add_left, gram_add_right, gram_add_right, hu, hv, (gram_eq_zero_of_self h hu v).1,
    (gram_eq_zero_of_self h hu v).2, add_zero, add_zero]

/-- The norm of the empty box is `1`. -/
theorem gram_one (h : Std Φ δ) : gram Φ (1 : V L) 1 = 1 := by
  rw [gram_of_mem (le_refl 0) (one_mem_hom 0) (one_mem_hom 0), starL_one, mul_one, tauL_one h]

omit [∀ k, InvolutiveStar (L k)] in
/-- A list of slices between nested caps and the cups that join its last points to the caps
leads between the same numbers of points as the list. -/
private theorem valid_capsN_append_cupsDown {s : Bool} {a b : ℕ} {w : List (Slice L)}
    (hw : Valid s a w b) {n : ℕ} (hn : n ≤ b) :
    Valid s a (capsN a n ++ w ++ cupsDown b n) b := by
  have h1 := valid_capsN (L := L) s a n 0
  have h2 := hw.add_right (2 * n)
  have h3 := valid_cupsDown (L := L) s hn (show b + n ≤ b + 2 * n by omega)
  rw [Nat.add_zero] at h1
  rw [Nat.add_sub_cancel] at h3
  exact (h1.append h2).append h3

omit [∀ k, InvolutiveStar (L k)] in
/-- Zigzags of parallel strings: a list of slices between nested caps and the cups that join
its last points to the caps is isotopic to the list. -/
private theorem isotopic_capsN_append_cupsDown (s : Bool) {a b : ℕ} {w : List (Slice L)}
    (hw : Valid s a w b) (n : ℕ) (hn : n ≤ b) :
    IsotopicB s a b (capsN a n ++ w ++ cupsDown b n) w := by
  induction n with
  | zero =>
    have e : capsN a 0 ++ w ++ cupsDown b 0 = w := by simp [capsN, cupsDown]
    rw [e]
    exact IsotopicB.refl _ _ _ _
  | succ n ih =>
    have hn' : n ≤ b := Nat.le_of_succ_le hn
    have h3 := valid_capsN_append_cupsDown hw hn'
    have hsnake : Valid s b ([Slice.cap (b - n), Slice.cup (b - 1 - n)] : List (Slice L)) b := by
      refine ⟨?_, ?_, ?_⟩
      · show b - n ≤ b
        omega
      · show b - 1 - n + 2 ≤ b - 0 + 2
        omega
      · show b - 0 + 2 - 2 + 0 = b
        omega
    have hW2 : Valid s a (capsN a n ++ w ++ cupsDown b n ++
        [Slice.cap (b - n), Slice.cup (b - 1 - n)]) b := h3.append hsnake
    -- the zigzag of the innermost cap and the last cup is removed
    have i3 : IsotopicB s a b (capsN a n ++ w ++ cupsDown b n ++
        [Slice.cap (b - n), Slice.cup (b - 1 - n)] ++ []) (capsN a n ++ w ++ cupsDown b n ++ []) :=
      IsotopicB.of_snake ⟨b - 1 - n, Or.inr (by rw [show b - 1 - n + 1 = b - n by omega])⟩
        (by rwa [List.append_nil])
    rw [List.append_nil, List.append_nil] at i3
    -- the innermost cap passes the first cups
    have hmap : (cupsDown n n : List (Slice L)).map (Slice.shift (b - n)) = cupsDown b n := by
      unfold cupsDown
      rw [List.map_map]
      refine List.map_congr_left fun j hj => ?_
      have hj' : j < n := List.mem_range.mp hj
      show ((b - n + (n - 1 - j), Sum.inl false) : Slice L) = (b - 1 - j, Sum.inl false)
      rw [show b - n + (n - 1 - j) = b - 1 - j by omega]
    have ht : Valid s (2 * n) (cupsDown n n : List (Slice L)) 0 := by
      have := valid_cupsDown (L := L) s (le_refl n) (show n + n ≤ 2 * n by omega)
      rwa [Nat.sub_self] at this
    have e2 : capsN a n ++ w ++ ((cupsDown n n).map (Slice.shift (b - n)) ++
        [(b - n + 0 + 0, Sum.inl true)]) ++ [Slice.cup (b - 1 - n)] =
        capsN a n ++ w ++ cupsDown b n ++ [Slice.cap (b - n), Slice.cup (b - 1 - n)] := by
      rw [hmap]
      simp [Slice.cap]
    have i2 := IsotopicB.block_up (s := s) (a := a) (b := b) (cupsDown n n) (b - n) 0
      (Sum.inl true) ht (capsN a n ++ w) [Slice.cup (b - 1 - n)] (by rw [e2]; exact hW2)
    rw [e2] at i2
    have hW1 := (IsotopicB.valid_iff i2).1 hW2
    -- the innermost cap passes the list
    have e1 : capsN a n ++ w ++ ((b - n + 2 * n + 0, Sum.inl true) ::
        (cupsDown n n).map (Slice.shift (b - n))) ++ [Slice.cup (b - 1 - n)] =
        capsN a n ++ (w ++ [Slice.cap n].map (Slice.shift b)) ++
          (cupsDown b n ++ [Slice.cup (b - 1 - n)]) := by
      rw [hmap, show b - n + 2 * n + 0 = b + n by omega]
      simp [Slice.cap, Slice.shift]
    rw [e1] at i2 hW1
    have i1 := IsotopicB.block_up_list w hw [Slice.cap n] (capsN a n)
      (cupsDown b n ++ [Slice.cup (b - 1 - n)]) hW1
    have e0 : capsN a n ++ ([Slice.cap n].map (Slice.shift a) ++ w) ++
        (cupsDown b n ++ [Slice.cup (b - 1 - n)]) =
        capsN a (n + 1) ++ w ++ cupsDown b (n + 1) := by
      simp [capsN, cupsDown, List.range_succ, Slice.cap, Slice.shift]
    rw [e0] at i1
    exact ((i1.symm.trans i2.symm).trans i3).trans (ih hn')

/-- For the boxes of a given level with a given number of top points there are finitely many
of them that span all of them modulo the negligible combinations. -/
private theorem exists_finset_null (h : Std Φ δ) (k n : ℕ) :
    ∃ T : Finset (List (Slice L)), ∀ w : List (Slice L), IsAt k w → deg w = 2 * n →
      ∃ u ∈ Submodule.span ℂ ((fun t => (WordCalc.wd t : V L)) '' (T : Set (List (Slice L)))),
        (WordCalc.wd w - u : V L) ∈ Null Φ k (2 * n + k) := by
  classical
  have : Module.Finite ℂ (P (k + n)) := h.cstar.2.1 (k + n)
  obtain ⟨cups, hcups_def⟩ : ∃ c : V L, c = WordCalc.wd (cupsDown (2 * n + k) n) := ⟨_, rfl⟩
  obtain ⟨caps, hcaps_def⟩ : ∃ c : V L, c = WordCalc.wd (capsN k n) := ⟨_, rfl⟩
  obtain ⟨G, hG⟩ : ∃ G : V L →ₗ[ℂ] P (k + n), ∀ x, G x = evL Φ (k + n) (x * cups) :=
    ⟨(evL Φ (k + n)).comp (LinearMap.mulRight ℂ cups), fun x => rfl⟩
  obtain ⟨s', hs'S, hs'⟩ := (Submodule.fg_span_iff_fg_span_finset_subset (R := ℂ)
    ((fun w => G (WordCalc.wd w)) '' {w : List (Slice L) | IsAt k w ∧ deg w = 2 * n})).mp
    (IsNoetherian.noetherian _)
  obtain ⟨T, hTS, rfl⟩ := Finset.subset_set_image_iff.mp hs'S
  refine ⟨T, fun w hw hd => ?_⟩
  have hvalid : ∀ t : List (Slice L), IsAt k t → deg t = 2 * n → Valid false k t (2 * n + k) := by
    intro t ht hdt
    have ht' : Valid false k t (deg t + k) := ht
    rwa [hdt] at ht'
  have hcups : cups ∈ Hom (2 * n + k + n) (k + n) := by
    have hv := valid_cupsDown (L := L) false (d := 2 * n + k) (i := n) (c := 2 * n + k + n)
      (by omega) (le_refl _)
    rw [show 2 * n + k + n - 2 * n = k + n by omega] at hv
    rw [hcups_def]
    exact wd_mem_hom hv
  have hcaps : caps ∈ Hom k (k + 2 * n) := by
    have hv := valid_capsN (L := L) false k n 0
    rw [Nat.add_zero] at hv
    rw [hcaps_def]
    exact wd_mem_hom hv
  have hspan_hom : ∀ x ∈ Submodule.span ℂ
      ((fun t => (WordCalc.wd t : V L)) '' (T : Set (List (Slice L)))), x ∈ Hom k (2 * n + k) := by
    refine fun x hx => (Submodule.span_le.mpr ?_) hx
    rintro _ ⟨t, ht, rfl⟩
    exact wd_mem_hom (hvalid t (hTS ht).1 (hTS ht).2)
  have hFw : G (WordCalc.wd w) ∈ Submodule.span ℂ ((fun w => G (WordCalc.wd w)) ''
      {w : List (Slice L) | IsAt k w ∧ deg w = 2 * n}) :=
    Submodule.subset_span ⟨w, ⟨hw, hd⟩, rfl⟩
  rw [hs', Finset.coe_image, ← Set.image_image G, ← Submodule.map_span] at hFw
  obtain ⟨u, hu, hGu⟩ := hFw
  refine ⟨u, hu, ?_⟩
  have hzig : ∀ t : List (Slice L), IsAt k t → deg t = 2 * n →
      (WordCalc.wd t - caps * WordCalc.wd t * cups : V L) ∈ Null Φ k (2 * n + k) := by
    intro t ht hdt
    have hv := hvalid t ht hdt
    have hiso := isotopic_capsN_append_cupsDown false hv n (by omega)
    have hnull := null_of_isotopic h hiso.symm hv
    rwa [WordCalc.wd_append, WordCalc.wd_append, ← hcaps_def, ← hcups_def] at hnull
  have hzigspan : ∀ x ∈ Submodule.span ℂ
      ((fun t => (WordCalc.wd t : V L)) '' (T : Set (List (Slice L)))),
      (x - caps * x * cups : V L) ∈ Null Φ k (2 * n + k) := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨t, ht, rfl⟩ := hx
      exact hzig t (hTS ht).1 (hTS ht).2
    | zero =>
      rw [mul_zero, zero_mul, sub_zero]
      exact zero_mem _
    | add x y _ _ hx hy =>
      have hxy := add_mem hx hy
      rwa [sub_add_sub_comm, ← add_mul, ← mul_add] at hxy
    | smul c x _ hx =>
      have hcx := Submodule.smul_mem _ c hx
      rwa [smul_sub, ← smul_mul_assoc, ← mul_smul_comm] at hcx
  have hmid : (WordCalc.wd w - u) * cups ∈ Null Φ (k + n) (k + n) := by
    refine null_of_evL_eq_zero h (mul_mem_hom ?_ hcups) ?_
    · exact hom_le_add k (2 * n + k) n
        (sub_mem (wd_mem_hom (hvalid w hw hd)) (hspan_hom u hu))
    · rw [← hG, map_sub, hGu, sub_self]
  have hmid2 : caps * ((WordCalc.wd w - u) * cups) ∈ Null Φ k (2 * n + k) := by
    have hadd := Null.add h hmid n
    rw [show k + n + n = k + 2 * n by omega] at hadd
    have hmul := Null.mul_left h hcaps hadd
    rwa [Nat.add_comm k (2 * n)] at hmul
  have hsum := add_mem (sub_mem (hzig w hw hd) (hzigspan u hu)) hmid2
  have e : WordCalc.wd w - caps * WordCalc.wd w * cups - (u - caps * u * cups) +
      caps * ((WordCalc.wd w - u) * cups) = WordCalc.wd w - u := by
    noncomm_ring
  rwa [e] at hsum

/-- The boxes span a space of countable dimension modulo the kernel of the form: there is a
sequence of formal combinations whose span meets every class. -/
theorem exists_seq_gram (h : Std Φ δ) :
    ∃ f : ℕ → V L, ∀ v : V L, ∃ u ∈ Submodule.span ℂ (Set.range f),
      gram Φ (v - u) (v - u) = 0 := by
  classical
  choose T hT using fun kn : ℕ × ℕ => exists_finset_null (Φ := Φ) h kn.1 kn.2
  have hc : (insert (0 : V L) (⋃ kn : ℕ × ℕ,
      (fun t => (WordCalc.wd t : V L)) '' (T kn : Set (List (Slice L))))).Countable :=
    (Set.countable_iUnion fun kn => ((T kn).finite_toSet.image _).countable).insert 0
  obtain ⟨f, hf⟩ := hc.exists_eq_range ⟨0, Set.mem_insert _ _⟩
  refine ⟨f, fun v => ?_⟩
  rw [← hf]
  induction v using WordCalc.induction_wd with
  | zero => exact ⟨0, zero_mem _, by rw [sub_zero, gram_zero_left]⟩
  | add x y hx hy =>
    obtain ⟨ux, hux, hx0⟩ := hx
    obtain ⟨uy, huy, hy0⟩ := hy
    refine ⟨ux + uy, add_mem hux huy, ?_⟩
    rw [add_sub_add_comm]
    exact gram_add_self_eq_zero h hx0 hy0
  | smul_wd c w =>
    by_cases hw : IsGJS w
    · obtain ⟨k, hk⟩ := hw
      obtain ⟨n, hn⟩ := IsGJS.even_deg ⟨k, hk⟩
      obtain ⟨u, hu, hnull⟩ := hT (k, n) w hk (by omega)
      refine ⟨c • u, Submodule.smul_mem _ c (Submodule.span_mono ?_ hu), ?_⟩
      · exact fun x hx => Set.mem_insert_of_mem _ (Set.mem_iUnion.mpr ⟨(k, n), hx⟩)
      · rw [← smul_sub, gram_smul_left, gram_smul_right,
          gram_self_of_null h (Nat.le_add_left k (2 * n)) hnull, mul_zero, mul_zero]
    · refine ⟨0, zero_mem _, ?_⟩
      rw [sub_zero, gram_smul_left, gram_smul_right, ← gram_cut_left, cut_wd,
        if_neg fun hh => hw hh.1, gram_zero_left, mul_zero, mul_zero]

end PlanarAlgebraB.GJS
