/-
The adjoint of the left multiplication by a box, and the trace property.
-/
import Canon.Lemmas.GJS.Form
import Canon.Lemmas.GJS.AlgebraWords

/-!
# The adjoint of the left multiplication by a box

For the inner product of formal combinations of boxes, the adjoint of the left multiplication by
a box is the left multiplication by the adjoint box, term by term; the inner product of the
adjoint of a box with another box is symmetric in the two boxes, which is the trace property of
the vacuum vector; and isotopic boxes differ by a combination of norm zero.
-/

open scoped ComplexConjugate ComplexOrder

namespace PlanarAlgebraB.GJS

universe u v

variable {L : ℕ → Type u} {P : ℕ → Type v} [∀ k, Ring (P k)] [∀ k, Algebra ℂ (P k)]
  {incl : ∀ k, P k →ₐ[ℂ] P (k + 1)} {Φ : Presentation ℂ L P incl}
  [∀ k, InvolutiveStar (L k)] [∀ k, StarRing (P k)] [∀ k, StarModule ℂ (P k)] {δ : ℝ}

omit [∀ k, InvolutiveStar (L k)] in
/-- The left multiplication by the empty box keeps the boxes and kills the other lists. -/
theorem lmul_nil : lmul ([] : List (Slice L)) = cut 0 := by
  have hd : deg ([] : List (Slice L)) = 0 := rfl
  have hc : (cupsDown 0 0 : List (Slice L)) = [] := rfl
  apply LinearMap.ext
  intro v
  simp only [lmul, hd, zero_add, Finset.range_one, Finset.sum_singleton, lmulTerm, hc,
    LinearMap.coe_comp, Function.comp_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply,
    WordCalc.wd_nil, one_mul, mul_one, shiftL_zero]

/-! ### The form on lists that are not boxes -/

omit [∀ k, StarRing (P k)] [∀ k, StarModule ℂ (P k)] in
/-- A list of slices that is not a box is orthogonal to everything, on the left. -/
theorem gram_wd_left_of_not {a : List (Slice L)} (ha : ¬ IsGJS a) (v : V L) :
    gram Φ (WordCalc.wd a) v = 0 := by
  classical
  rw [← gram_cut_left, cut_wd, if_neg (fun h' => ha h'.1), gram_zero_left]

omit [∀ k, StarRing (P k)] [∀ k, StarModule ℂ (P k)] in
/-- A list of slices that is not a box is orthogonal to everything, on the right. -/
theorem gram_wd_right_of_not {b : List (Slice L)} (hb : ¬ IsGJS b) (u : V L) :
    gram Φ u (WordCalc.wd b) = 0 := by
  classical
  rw [← gram_cut_right, cut_wd, if_neg (fun h' => hb h'.1), gram_zero_right]

/-! ### Typed pieces -/

omit [∀ k, InvolutiveStar (L k)] in
/-- A typed combination is typed between equal numbers of points. -/
theorem mem_hom_of_eq {p q p' q' : ℕ} {a : V L} (ha : a ∈ Hom p q) (hp : p = p')
    (hq : q = q') : a ∈ Hom p' q' := by
  subst hp hq
  exact ha

omit [∀ k, InvolutiveStar (L k)] in
/-- Nested caps with `p` strings on their left lead from `c` points to `c + 2 m` points, if
`p ≤ c`. -/
theorem wd_capsN_mem_hom {p c : ℕ} (m : ℕ) (hp : p ≤ c) :
    (WordCalc.wd (capsN p m) : V L) ∈ Hom c (c + 2 * m) :=
  mem_hom_of_eq (wd_mem_hom (valid_capsN (L := L) false p m (c - p))) (by omega) (by omega)

omit [∀ k, InvolutiveStar (L k)] in
/-- Nested cups on the far left lead from `m + (m + r)` points to `r` points. -/
theorem wd_cupsN_mem_hom (m r : ℕ) :
    (WordCalc.wd (cupsN 0 m) : V L) ∈ Hom (m + (m + r)) r :=
  mem_hom_of_eq (wd_mem_hom (valid_cupsN (L := L) false 0 m r)) (by omega) (by omega)

/-- The trace is cyclic for combinations between `K` points and `d + K` points, up to the
factor `δ ^ d`. -/
theorem tauL_mul_comm_add (h : Std Φ δ) {K d : ℕ} {a b : V L} (ha : a ∈ Hom K (d + K))
    (hb : b ∈ Hom (d + K) K) : tauL Φ (a * b) = (δ : ℂ) ^ d * tauL Φ (b * a) := by
  have h1 := tauL_mul_comm h ha hb
  have hδ : (δ : ℂ) ^ K ≠ 0 := pow_ne_zero _ (by exact_mod_cast h.pos.ne')
  rw [pow_add] at h1
  apply mul_left_cancel₀ hδ
  rw [h1]
  ring

/-! ### The adjoint of a term of the left multiplication -/

/-- The main case of the adjoint of a term of the left multiplication: boxes `x`, `a`, `b` of a
common level whose numbers of top points fit.  Both sides are `δ ^ deg x` times the trace of the
reflection of `x` above `b`, nested caps and the reflection of `a`. -/
theorem gram_wd_mulW (h : Std Φ δ) {K i : ℕ} {x a b : List (Slice L)} (hx : IsAt K x)
    (ha : IsAt K a) (hb : IsAt K b) (hi : i ≤ deg x) (hia : i ≤ deg a)
    (hd : deg b + 2 * i = deg x + deg a) :
    gram Φ (WordCalc.wd (mulW i x a)) (WordCalc.wd b) =
      gram Φ (WordCalc.wd a) (WordCalc.wd (mulW (deg x - i) (starW x) b)) := by
  have hev : Even (deg x) := IsGJS.even_deg ⟨K, hx⟩
  have hxs : (WordCalc.wd (starWord x) : V L) ∈ Hom (deg x + K) K := wd_mem_hom hx.star
  have hbm : (WordCalc.wd b : V L) ∈ Hom K (deg b + K) := wd_mem_hom hb
  have hcm : (WordCalc.wd (capsN (deg x - i) i) : V L) ∈
      Hom (deg b + K) (deg x + (deg a + K)) :=
    mem_hom_of_eq (wd_capsN_mem_hom i (by omega)) rfl (by omega)
  have has : shiftL (deg x) (WordCalc.wd (starWord a) : V L) ∈
      Hom (deg x + (deg a + K)) (deg x + K) :=
    shiftL_mem_hom hev (wd_mem_hom ha.star)
  have hL : gram Φ (WordCalc.wd (mulW i x a)) (WordCalc.wd b) =
      (δ : ℂ) ^ deg x * tauL Φ (WordCalc.wd (starWord x) *
        (WordCalc.wd b * WordCalc.wd (capsN (deg x - i) i) *
          shiftL (deg x) (WordCalc.wd (starWord a)))) := by
    have hm : IsAt K (mulW i x a) := isAt_mulW hx ha hi hia
    have hdm : deg (mulW i x a) = deg b := by
      rw [deg_mulW hx ha hi hia]
      omega
    have hmv : Valid false K (mulW i x a) (deg b + K) := by
      have h' := hm
      unfold IsAt at h'
      rwa [hdm] at h'
    rw [gram_of_mem (Nat.le_add_left _ _) (wd_mem_hom hmv) hbm, starL_wd, starWord_mulW hi,
      WordCalc.wd_append, WordCalc.wd_append, ← shiftL_wd, ← mul_assoc, ← mul_assoc]
    exact tauL_mul_comm_add h (mul_mem_hom (mul_mem_hom hbm hcm) has) hxs
  have hR : gram Φ (WordCalc.wd a) (WordCalc.wd (mulW (deg x - i) (starW x) b)) =
      (δ : ℂ) ^ deg x * tauL Φ (WordCalc.wd (starWord x) *
        (WordCalc.wd b * WordCalc.wd (capsN (deg x - i) i) *
          shiftL (deg x) (WordCalc.wd (starWord a)))) := by
    have hsx : IsAt K (starW x) := isAt_starW hx
    have hds : deg (starW x) = deg x := deg_starW hx
    have h1 : deg x - i ≤ deg (starW x) := by omega
    have h2 : deg x - i ≤ deg b := by omega
    have hm : IsAt K (mulW (deg x - i) (starW x) b) := isAt_mulW hsx hb h1 h2
    have hdm : deg (mulW (deg x - i) (starW x) b) = deg a := by
      rw [deg_mulW hsx hb h1 h2]
      omega
    have hmv : Valid false K (mulW (deg x - i) (starW x) b) (deg a + K) := by
      have h' := hm
      unfold IsAt at h'
      rwa [hdm] at h'
    have hval : Valid false K (mulW (deg x - i) (starW x) b ++ starWord a) K :=
      hmv.append ha.star
    have hTw : (WordCalc.wd (starWord x ++ b ++ capsN (deg x - i) i ++
        (starWord a).map (Slice.shift (deg x))) : V L) =
        WordCalc.wd (starWord x) * (WordCalc.wd b * WordCalc.wd (capsN (deg x - i) i) *
          shiftL (deg x) (WordCalc.wd (starWord a))) := by
      rw [WordCalc.wd_append, WordCalc.wd_append, WordCalc.wd_append, shiftL_wd]
      simp only [mul_assoc]
    have hT : (WordCalc.wd (starWord x ++ b ++ capsN (deg x - i) i ++
        (starWord a).map (Slice.shift (deg x))) : V L) ∈ Hom (deg x + K) (deg x + K) := by
      rw [hTw]
      exact mul_mem_hom hxs (mul_mem_hom (mul_mem_hom hbm hcm) has)
    rw [gram_of_mem (Nat.le_add_left _ _) (wd_mem_hom ha) (wd_mem_hom hmv), starL_wd,
      ← WordCalc.wd_append, tauL_wd, tau_isotopic h (isotopic_adjoint hx ha hb hi hia hd) hval,
      ← tauL_wd, WordCalc.wd_append, WordCalc.wd_append, ← shiftL_wd,
      tauL_leftClose h hev hT, hTw]
  rw [hL, hR]

/-- The adjoint of a term of the left multiplication, on lists of slices: outside the main
case both sides vanish, because a list is not a box or because the numbers of top points do not
fit. -/
theorem gram_lmulTerm_wd (h : Std Φ δ) {x : List (Slice L)} (hx : IsGJS x) {i : ℕ}
    (hi : i ≤ deg x) (a b : List (Slice L)) :
    gram Φ (lmulTerm i x (WordCalc.wd a)) (WordCalc.wd b) =
      gram Φ (WordCalc.wd a) (lmulTerm (deg x - i) (starW x) (WordCalc.wd b)) := by
  by_cases hA : IsGJS a
  swap
  · rw [lmulTerm_wd_of_not x (fun h' => hA h'.1), gram_zero_left, gram_wd_left_of_not hA]
  by_cases hB : IsGJS b
  swap
  · rw [lmulTerm_wd_of_not (starW x) (fun h' => hB h'.1), gram_zero_right,
      gram_wd_right_of_not hB]
  obtain ⟨k₁, hk₁⟩ := hx
  obtain ⟨k₂, hk₂⟩ := hA
  obtain ⟨k₃, hk₃⟩ := hB
  have hx' : IsAt (max k₁ (max k₂ k₃)) x := hk₁.mono (le_max_left _ _)
  have ha' : IsAt (max k₁ (max k₂ k₃)) a :=
    hk₂.mono (le_trans (le_max_left _ _) (le_max_right _ _))
  have hb' : IsAt (max k₁ (max k₂ k₃)) b :=
    hk₃.mono (le_trans (le_max_right _ _) (le_max_right _ _))
  generalize max k₁ (max k₂ k₃) = K at hx' ha' hb'
  have hsx : IsAt K (starW x) := isAt_starW hx'
  have hds : deg (starW x) = deg x := deg_starW hx'
  by_cases hia : i ≤ deg a
  · rw [lmulTerm_wd x ⟨K, ha'⟩ hia]
    have e1 : deg (mulW i x a) = deg x + deg a - 2 * i := deg_mulW hx' ha' hi hia
    by_cases hib : deg x - i ≤ deg b
    · rw [lmulTerm_wd (starW x) ⟨K, hb'⟩ hib]
      have e2 : deg (mulW (deg x - i) (starW x) b) = deg (starW x) + deg b - 2 * (deg x - i) :=
        deg_mulW hsx hb' (by omega) hib
      by_cases hd : deg b + 2 * i = deg x + deg a
      · exact gram_wd_mulW h hx' ha' hb' hi hia hd
      · rw [gram_wd_eq_zero_of_deg_ne (by omega), gram_wd_eq_zero_of_deg_ne (by omega)]
    · rw [lmulTerm_wd_of_not (starW x) (fun h' => hib h'.2), gram_zero_right,
        gram_wd_eq_zero_of_deg_ne (by omega)]
  · rw [lmulTerm_wd_of_not x (fun h' => hia h'.2), gram_zero_left]
    by_cases hib : deg x - i ≤ deg b
    · rw [lmulTerm_wd (starW x) ⟨K, hb'⟩ hib]
      have e2 : deg (mulW (deg x - i) (starW x) b) = deg (starW x) + deg b - 2 * (deg x - i) :=
        deg_mulW hsx hb' (by omega) hib
      rw [gram_wd_eq_zero_of_deg_ne (by omega)]
    · rw [lmulTerm_wd_of_not (starW x) (fun h' => hib h'.2), gram_zero_right]

/-- The adjoint of a term of the left multiplication by a box `x` with `d` top points: the
`i`-th term of `x` and the `(d - i)`-th term of the adjoint of `x` are adjoint to each other. -/
theorem gram_lmulTerm (h : Std Φ δ) {x : List (Slice L)} (hx : IsGJS x) {i : ℕ}
    (hi : i ≤ deg x) (u v : V L) :
    gram Φ (lmulTerm i x u) v = gram Φ u (lmulTerm (deg x - i) (starW x) v) := by
  have key : ∀ a : List (Slice L), gram Φ (lmulTerm i x (WordCalc.wd a)) v =
      gram Φ (WordCalc.wd a) (lmulTerm (deg x - i) (starW x) v) := by
    intro a
    refine WordCalc.induction_wd (motive := fun v => gram Φ (lmulTerm i x (WordCalc.wd a)) v =
      gram Φ (WordCalc.wd a) (lmulTerm (deg x - i) (starW x) v)) v ?_ ?_ ?_
    · rw [map_zero, gram_zero_right, gram_zero_right]
    · intro f g hf hg
      rw [map_add, gram_add_right, gram_add_right, hf, hg]
    · intro c b
      rw [map_smul, gram_smul_right, gram_smul_right, gram_lmulTerm_wd h hx hi a b]
  refine WordCalc.induction_wd (motive := fun u =>
    gram Φ (lmulTerm i x u) v = gram Φ u (lmulTerm (deg x - i) (starW x) v)) u ?_ ?_ ?_
  · rw [map_zero, gram_zero_left, gram_zero_left]
  · intro f g hf hg
    rw [map_add, gram_add_left, gram_add_left, hf, hg]
  · intro c a
    rw [map_smul, gram_smul_left, gram_smul_left, key a]

/-- The adjoint of the left multiplication by a box is the left multiplication by its
adjoint. -/
theorem gram_lmul (h : Std Φ δ) {x : List (Slice L)} (hx : IsGJS x) (u v : V L) :
    gram Φ (lmul x u) v = gram Φ u (lmul (starW x) v) := by
  obtain ⟨k, hk⟩ := hx
  have hd : deg (starW x) = deg x := deg_starW hk
  unfold lmul
  rw [LinearMap.sum_apply, LinearMap.sum_apply, gram_sum_left, gram_sum_right, hd,
    ← Finset.sum_range_reflect (fun j => gram Φ u (lmulTerm j (starW x) v))]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.mem_range] at hi
  rw [gram_lmulTerm h ⟨k, hk⟩ (by omega), Nat.add_sub_cancel]

/-! ### The trace property -/

omit [∀ k, StarRing (P k)] [∀ k, StarModule ℂ (P k)] in
/-- The inner product of the adjoint of a box `x` with a box `y` of the same level and with as
many top points: the trace of `y` above `x` moved to the right and nested cups. -/
theorem gram_starW_wd {K : ℕ} {x y : List (Slice L)} (hx : IsAt K x) (hy : IsAt K y)
    (hd : deg y = deg x) :
    gram Φ (WordCalc.wd (starW x)) (WordCalc.wd y) =
      tauL Φ (WordCalc.wd y *
        (shiftL (deg x) (WordCalc.wd x) * WordCalc.wd (cupsN 0 (deg x)))) := by
  have hsv : Valid false K (starW x) (deg x + K) := by
    have h' : IsAt K (starW x) := isAt_starW hx
    unfold IsAt at h'
    rwa [deg_starW hx] at h'
  have hyv : Valid false K y (deg x + K) := by
    have h' := hy
    unfold IsAt at h'
    rwa [hd] at h'
  have e : starL (WordCalc.wd (starW x) : V L) =
      shiftL (deg x) (WordCalc.wd x) * WordCalc.wd (cupsN 0 (deg x)) := by
    unfold starW
    rw [WordCalc.wd_append, ← shiftL_wd, ← starL_wd, starL_mul, starL_shiftL, starL_starL,
      starL_wd, starWord_capsN]
  rw [gram_of_mem (Nat.le_add_left _ _) (wd_mem_hom hsv) (wd_mem_hom hyv), e]

/-- The trace property: the inner product of the adjoint of `x` with `y` is symmetric in the
boxes `x` and `y`. -/
theorem gram_starW_comm (h : Std Φ δ) {x y : List (Slice L)} (hx : IsGJS x) (hy : IsGJS y) :
    gram Φ (WordCalc.wd (starW x)) (WordCalc.wd y) =
      gram Φ (WordCalc.wd (starW y)) (WordCalc.wd x) := by
  obtain ⟨k₁, hk₁⟩ := hx
  obtain ⟨k₂, hk₂⟩ := hy
  have hx' : IsAt (max k₁ k₂) x := hk₁.mono (le_max_left _ _)
  have hy' : IsAt (max k₁ k₂) y := hk₂.mono (le_max_right _ _)
  generalize max k₁ k₂ = K at hx' hy'
  by_cases hd : deg y = deg x
  swap
  · rw [gram_wd_eq_zero_of_deg_ne (by rw [deg_starW hx']; exact fun e => hd e.symm),
      gram_wd_eq_zero_of_deg_ne (by rw [deg_starW hy']; exact hd)]
  have hev : Even (deg x) := IsGJS.even_deg ⟨K, hx'⟩
  have hxm : (WordCalc.wd x : V L) ∈ Hom K (deg x + K) := wd_mem_hom hx'
  have hym : (WordCalc.wd y : V L) ∈ Hom K (deg x + K) := by
    have h' := hy'
    unfold IsAt at h'
    rw [hd] at h'
    exact wd_mem_hom h'
  have hsm : shiftL (deg x) (WordCalc.wd x : V L) ∈ Hom (deg x + K) (deg x + (deg x + K)) :=
    shiftL_mem_hom hev hxm
  have hcu : (WordCalc.wd (cupsN 0 (deg x)) : V L) ∈ Hom (deg x + (deg x + K)) K :=
    wd_cupsN_mem_hom (deg x) K
  have hT : shiftL (deg x) (WordCalc.wd x) * WordCalc.wd (cupsN 0 (deg x)) * WordCalc.wd y ∈
      Hom (deg x + K) (deg x + K) :=
    mul_mem_hom (mul_mem_hom hsm hcu) hym
  have e1 : shiftL (deg x) (WordCalc.wd x) * WordCalc.wd (cupsN 0 (deg x)) * WordCalc.wd y =
      (WordCalc.wd (x.map (Slice.shift (deg x)) ++ cupsN 0 (deg x) ++ y) : V L) := by
    rw [WordCalc.wd_append, WordCalc.wd_append, shiftL_wd]
  have hiso := isotopic_trace hx' hy' rfl hd
  have hmv : Valid false K (mulW (deg x) x y) K := by
    have h' : IsAt K (mulW (deg x) x y) := isAt_mulW hx' hy' le_rfl (by omega)
    have e2 : deg (mulW (deg x) x y) = 0 := by
      rw [deg_mulW hx' hy' le_rfl (by omega)]
      omega
    unfold IsAt at h'
    rwa [e2, zero_add] at h'
  rw [gram_starW_wd hx' hy' hd, gram_starW_wd hy' hx' hd.symm,
    tauL_mul_comm_add h hym (mul_mem_hom hsm hcu), ← tauL_leftClose h hev hT, e1, shiftL_wd,
    ← WordCalc.wd_append, ← WordCalc.wd_append, tauL_wd,
    tau_isotopic h hiso (hiso.valid_iff.mpr hmv), ← tauL_wd]
  unfold mulW
  rw [WordCalc.wd_append, WordCalc.wd_append, ← shiftL_wd, cupsDown_self, mul_assoc, hd]

/-- Isotopic boxes differ by a combination of norm zero. -/
theorem gram_sub_of_isotopic (h : Std Φ δ) {k : ℕ} {w w' : List (Slice L)} (hw : IsAt k w)
    (hiso : IsotopicB false k (deg w + k) w w') :
    gram Φ (WordCalc.wd w - WordCalc.wd w') (WordCalc.wd w - WordCalc.wd w') = 0 :=
  gram_self_of_null h (Nat.le_add_left _ _) (null_of_isotopic h hiso hw)

end PlanarAlgebraB.GJS
