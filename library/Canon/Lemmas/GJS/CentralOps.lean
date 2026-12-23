/-
The operators that put a cup on the left and on the right of the top points of a box.
-/
import Canon.Lemmas.GJS.Levels
import Canon.Lemmas.GJS.CentralWords
import Canon.Lemmas.VonNeumann.TwoIsometries

/-!
# Cups on the left and on the right of a box

Putting a cup on the left of the top points of a box, or on their right, are two commuting
maps on formal combinations of boxes; their adjoints for the inner product of boxes join the
first two, respectively the last two, top points.  Up to combinations of norm zero each is
`√δ` times an isometry, they agree on the boxes without top points, and the difference of the
left and the right multiplication by the cup `∪ = [cap 0]` is the difference of the two maps
plus the difference of their adjoints.

## Main definitions

* `PlanarAlgebraB.GJS.addL`, `PlanarAlgebraB.GJS.addR`: a cup on the left, on the right.
* `PlanarAlgebraB.GJS.capL`, `PlanarAlgebraB.GJS.capR`: the first two, the last two, top points
  joined.
* `PlanarAlgebraB.GJS.rowBox`: a row of cups followed by a combination of tangles.
-/

open scoped ComplexConjugate ComplexOrder InnerProductSpace

namespace PlanarAlgebraB.GJS

universe u v

variable {L : ℕ → Type u} {P : ℕ → Type v} [∀ k, Ring (P k)] [∀ k, Algebra ℂ (P k)]
  {incl : ∀ k, P k →ₐ[ℂ] P (k + 1)} {Φ : Presentation ℂ L P incl}
  [∀ k, InvolutiveStar (L k)] [∀ k, StarRing (P k)] [∀ k, StarModule ℂ (P k)] {δ : ℝ}
  {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  {vec : V L →ₗ[ℂ] K} {π : List (Slice L) → K →L[ℂ] K}

open Classical in
/-- A cup put on the left of the top points of a box; other lists are sent to zero. -/
noncomputable def addL : V L →ₗ[ℂ] V L :=
  ofWords fun w => if IsGJS w then WordCalc.wd (Slice.cap 0 :: w.map (Slice.shift 2)) else 0

open Classical in
/-- A cup put on the right of the top points of a box; other lists are sent to zero. -/
noncomputable def addR : V L →ₗ[ℂ] V L :=
  ofWords fun w => if IsGJS w then WordCalc.wd (w ++ [Slice.cap (deg w)]) else 0

open Classical in
/-- The first two top points of a box joined; boxes without top points and other lists are
sent to zero. -/
noncomputable def capL : V L →ₗ[ℂ] V L :=
  ofWords fun w => if IsGJS w ∧ 2 ≤ deg w then WordCalc.wd (w ++ [Slice.cup 0]) else 0

open Classical in
/-- The last two top points of a box joined; boxes without top points and other lists are
sent to zero. -/
noncomputable def capR : V L →ₗ[ℂ] V L :=
  ofWords fun w =>
    if IsGJS w ∧ 2 ≤ deg w then WordCalc.wd (w ++ [Slice.cup (deg w - 2)]) else 0

/-- A row of `a` cups followed by a combination of tangles. -/
noncomputable def rowBox (a : ℕ) (c : V L) : V L :=
  WordCalc.wd (cupPow a) * shiftL (2 * a) c

/-! ### Lists of slices -/

omit [∀ k, InvolutiveStar (L k)] in
/-- A list of slices between `p` and `q ≥ p` points is a box. -/
private theorem isGJS_of_valid {p q : ℕ} {w : List (Slice L)} (hw : Valid false p w q)
    (hpq : p ≤ q) : IsGJS w :=
  ⟨p, isAt_of_valid hw hpq⟩

omit [∀ k, InvolutiveStar (L k)] in
/-- A cup put on the left of a list of slices adds two points. -/
private theorem valid_cap_cons {p q : ℕ} {w : List (Slice L)} (hw : Valid false p w q) :
    Valid false p (Slice.cap 0 :: w.map (Slice.shift 2)) (q + 2) := by
  refine ⟨Nat.zero_le p, ?_⟩
  have h2 := valid_shift_even (d := 2) ⟨1, rfl⟩ hw
  rw [Nat.add_comm 2 p, Nat.add_comm 2 q] at h2
  exact h2

omit [∀ k, InvolutiveStar (L k)] in
/-- A cup put below a list of slices adds two points. -/
private theorem valid_append_cap {p q i : ℕ} {w : List (Slice L)} (hw : Valid false p w q)
    (hi : i ≤ q) : Valid false p (w ++ [Slice.cap i]) (q + 2) :=
  hw.append ⟨hi, rfl⟩

omit [∀ k, InvolutiveStar (L k)] in
/-- Two neighbouring points below a list of slices joined: two points less. -/
private theorem valid_append_cup {p q i : ℕ} {w : List (Slice L)} (hw : Valid false p w (q + 2))
    (hi : i ≤ q) : Valid false p (w ++ [Slice.cup i]) q :=
  hw.append ⟨Nat.add_le_add_right hi 2, rfl⟩

/-! ### The four maps on lists of slices -/

omit [∀ k, InvolutiveStar (L k)] in
/-- A cup on the left of a box. -/
private theorem addL_wd {w : List (Slice L)} (hw : IsGJS w) :
    addL (WordCalc.wd w : V L) = WordCalc.wd (Slice.cap 0 :: w.map (Slice.shift 2)) := by
  rw [addL, ofWords_wd, if_pos hw]

omit [∀ k, InvolutiveStar (L k)] in
/-- A cup on the right of a box. -/
private theorem addR_wd {w : List (Slice L)} (hw : IsGJS w) :
    addR (WordCalc.wd w : V L) = WordCalc.wd (w ++ [Slice.cap (deg w)]) := by
  rw [addR, ofWords_wd, if_pos hw]

omit [∀ k, InvolutiveStar (L k)] in
/-- The first two top points of a box with top points joined. -/
private theorem capL_wd {w : List (Slice L)} (hw : IsGJS w) (hd : 2 ≤ deg w) :
    capL (WordCalc.wd w : V L) = WordCalc.wd (w ++ [Slice.cup 0]) := by
  rw [capL, ofWords_wd, if_pos ⟨hw, hd⟩]

omit [∀ k, InvolutiveStar (L k)] in
/-- The last two top points of a box with top points joined. -/
private theorem capR_wd {w : List (Slice L)} (hw : IsGJS w) (hd : 2 ≤ deg w) :
    capR (WordCalc.wd w : V L) = WordCalc.wd (w ++ [Slice.cup (deg w - 2)]) := by
  rw [capR, ofWords_wd, if_pos ⟨hw, hd⟩]

omit [∀ k, InvolutiveStar (L k)] in
/-- A cup on the left kills the lists that are not boxes. -/
private theorem addL_wd_of_not {w : List (Slice L)} (hw : ¬ IsGJS w) :
    addL (WordCalc.wd w : V L) = 0 := by
  rw [addL, ofWords_wd, if_neg hw]

omit [∀ k, InvolutiveStar (L k)] in
/-- A cup on the right kills the lists that are not boxes. -/
private theorem addR_wd_of_not {w : List (Slice L)} (hw : ¬ IsGJS w) :
    addR (WordCalc.wd w : V L) = 0 := by
  rw [addR, ofWords_wd, if_neg hw]

omit [∀ k, InvolutiveStar (L k)] in
/-- Joining the first two top points kills the lists that are not boxes with top points. -/
private theorem capL_wd_of_not {w : List (Slice L)} (hw : ¬ (IsGJS w ∧ 2 ≤ deg w)) :
    capL (WordCalc.wd w : V L) = 0 := by
  rw [capL, ofWords_wd, if_neg hw]

omit [∀ k, InvolutiveStar (L k)] in
/-- Joining the last two top points kills the lists that are not boxes with top points. -/
private theorem capR_wd_of_not {w : List (Slice L)} (hw : ¬ (IsGJS w ∧ 2 ≤ deg w)) :
    capR (WordCalc.wd w : V L) = 0 := by
  rw [capR, ofWords_wd, if_neg hw]

omit [∀ k, InvolutiveStar (L k)] in
/-- Two linear maps that agree on the lists of slices from `p` points to `q` points agree on
the typed combinations from `p` points to `q` points. -/
private theorem eq_of_mem_hom {M : Type*} [AddCommMonoid M] [Module ℂ M] {f g : V L →ₗ[ℂ] M}
    {p q : ℕ} (hfg : ∀ w : List (Slice L), Valid false p w q →
      f (WordCalc.wd w) = g (WordCalc.wd w)) {a : V L} (ha : a ∈ Hom p q) : f a = g a := by
  refine LinearMap.eqOn_span ?_ ha
  rintro _ ⟨w, hw, rfl⟩
  exact hfg w hw

omit [∀ k, InvolutiveStar (L k)] in
/-- A linear map that sends the lists of slices from `p` points to `q` points into a submodule
sends the typed combinations from `p` points to `q` points into it. -/
private theorem mem_of_mem_hom {M : Type*} [AddCommMonoid M] [Module ℂ M] (f : V L →ₗ[ℂ] M)
    (N : Submodule ℂ M) {p q : ℕ}
    (hf : ∀ w : List (Slice L), Valid false p w q → f (WordCalc.wd w) ∈ N) {a : V L}
    (ha : a ∈ Hom p q) : f a ∈ N := by
  have h : Hom (L := L) p q ≤ N.comap f := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨w, hw, rfl⟩
    exact hf w hw
  exact h ha

omit [∀ k, InvolutiveStar (L k)] in
/-- A cup on the left raises the number of top points by two. -/
theorem addL_mem_hom {k d : ℕ} {u : V L} (hu : u ∈ Hom k (d + k)) :
    addL u ∈ Hom k (d + 2 + k) := by
  refine mem_of_mem_hom addL _ (fun w hw => ?_) hu
  rw [addL_wd (isGJS_of_valid hw (Nat.le_add_left _ _)), Nat.add_right_comm]
  exact wd_mem_hom (valid_cap_cons hw)

omit [∀ k, InvolutiveStar (L k)] in
/-- A cup on the right raises the number of top points by two. -/
theorem addR_mem_hom {k d : ℕ} {u : V L} (hu : u ∈ Hom k (d + k)) :
    addR u ∈ Hom k (d + 2 + k) := by
  refine mem_of_mem_hom addR _ (fun w hw => ?_) hu
  rw [addR_wd (isGJS_of_valid hw (Nat.le_add_left _ _)), Nat.add_right_comm]
  exact wd_mem_hom (valid_append_cap hw (by rw [deg_of_valid hw]; omega))

omit [∀ k, InvolutiveStar (L k)] in
/-- Joining the first two top points lowers the number of top points by two. -/
theorem capL_mem_hom {k d : ℕ} {u : V L} (hu : u ∈ Hom k (d + 2 + k)) :
    capL u ∈ Hom k (d + k) := by
  refine mem_of_mem_hom capL _ (fun w hw => ?_) hu
  rw [capL_wd (isGJS_of_valid hw (Nat.le_add_left _ _)) (by rw [deg_of_valid hw]; omega)]
  rw [Nat.add_right_comm] at hw
  exact wd_mem_hom (valid_append_cup hw (Nat.zero_le _))

omit [∀ k, InvolutiveStar (L k)] in
/-- Joining the last two top points lowers the number of top points by two. -/
theorem capR_mem_hom {k d : ℕ} {u : V L} (hu : u ∈ Hom k (d + 2 + k)) :
    capR u ∈ Hom k (d + k) := by
  refine mem_of_mem_hom capR _ (fun w hw => ?_) hu
  have hd : deg w = d + 2 := by rw [deg_of_valid hw]; omega
  rw [capR_wd (isGJS_of_valid hw (Nat.le_add_left _ _)) (by omega), hd]
  rw [Nat.add_right_comm] at hw
  exact wd_mem_hom (valid_append_cup hw (by omega))

omit [∀ k, InvolutiveStar (L k)] in
/-- A cup on the left commutes with a cup on the right. -/
theorem addL_addR (u : V L) : addL (addR u) = addR (addL u) := by
  have key : (addL (L := L)).comp addR = addR.comp addL := by
    refine WordCalc.ext_wd fun w => ?_
    rw [LinearMap.comp_apply, LinearMap.comp_apply]
    by_cases hw : IsGJS w
    · obtain ⟨k, hk⟩ := hw
      have h1 := valid_append_cap (i := deg w) hk (Nat.le_add_right _ _)
      have h2 := valid_cap_cons hk
      rw [addR_wd ⟨k, hk⟩, addL_wd ⟨k, hk⟩, addL_wd (isGJS_of_valid h1 (by omega)),
        addR_wd (isGJS_of_valid h2 (by omega)), deg_of_valid h2, List.map_append,
        List.map_singleton, List.cons_append, show deg w + k + 2 - k = 2 + deg w by omega]
      rfl
    · rw [addR_wd_of_not hw, addL_wd_of_not hw, map_zero, map_zero]
  exact LinearMap.congr_fun key u

omit [∀ k, InvolutiveStar (L k)] in
/-- A cup on the left commutes with joining the last two top points. -/
theorem capR_addL {k d : ℕ} {u : V L} (hu : u ∈ Hom k (d + 2 + k)) :
    capR (addL u) = addL (capR u) := by
  refine eq_of_mem_hom (f := capR.comp addL) (g := addL.comp capR) (fun w hw => ?_) hu
  rw [LinearMap.comp_apply, LinearMap.comp_apply]
  have hd : deg w = d + 2 := by rw [deg_of_valid hw]; omega
  have hg := isGJS_of_valid hw (Nat.le_add_left _ _)
  have h1 := valid_cap_cons hw
  have hw' : Valid false k w (d + k + 2) := by rwa [Nat.add_right_comm] at hw
  have h2 := valid_append_cup (i := d) hw' (Nat.le_add_right _ _)
  rw [addL_wd hg, capR_wd hg (by omega), hd, capR_wd (isGJS_of_valid h1 (by omega))
    (by rw [deg_of_valid h1]; omega), deg_of_valid h1, Nat.add_sub_cancel,
    addL_wd (isGJS_of_valid h2 (by omega)), List.map_append, List.map_singleton,
    List.cons_append, show d + 2 + k + 2 - k - 2 = 2 + d by omega]
  rfl

omit [∀ k, InvolutiveStar (L k)] in
/-- A row of cups followed by a combination of tangles on `k` strings is a combination of
boxes of level `k` with `2 a` top points. -/
theorem rowBox_mem_hom {k : ℕ} (a : ℕ) {c : V L} (hc : c ∈ Hom k k) :
    rowBox a c ∈ Hom k (2 * a + k) :=
  mul_mem_hom (wd_mem_hom (valid_cupPow false a k)) (shiftL_mem_hom ⟨a, Nat.two_mul a⟩ hc)

omit [∀ k, InvolutiveStar (L k)] in
/-- A cup on the left of a row of cups followed by a combination of tangles is a longer row
of cups followed by the combination. -/
private theorem addL_rowBox {k : ℕ} (a : ℕ) {c : V L} (hc : c ∈ Hom k k) :
    addL (rowBox a c) = rowBox (a + 1) c := by
  refine eq_of_mem_hom (f := addL.comp ((LinearMap.mulLeft ℂ (WordCalc.wd (cupPow a))).comp
    (shiftL (2 * a)))) (g := (LinearMap.mulLeft ℂ (WordCalc.wd (cupPow (a + 1)))).comp
    (shiftL (2 * (a + 1)))) (fun w hw => ?_) hc
  have hv : Valid false k (cupPow a ++ w.map (Slice.shift (2 * a))) (2 * a + k) :=
    (valid_cupPow false a k).append (valid_shift_even ⟨a, Nat.two_mul a⟩ hw)
  have e : (WordCalc.wd (cupPow a) * shiftL (2 * a) (WordCalc.wd w) : V L) =
      WordCalc.wd (cupPow a ++ w.map (Slice.shift (2 * a))) := by
    rw [shiftL_wd, WordCalc.wd_append]
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply,
    LinearMap.mulLeft_apply, LinearMap.mulLeft_apply, e,
    addL_wd (isGJS_of_valid hv (by omega)), WordCalc.wd_cons, ← shiftL_wd, ← e, shiftL_mul,
    shiftL_shiftL, shiftL_wd 2 (cupPow a), cupPow_succ,
    WordCalc.wd_cons (Slice.cap 0) ((cupPow a).map (Slice.shift 2)), mul_assoc,
    show 2 * (a + 1) = 2 + 2 * a by omega]

omit [∀ k, InvolutiveStar (L k)] in
/-- Cups put on the left of a combination of tangles one after the other give a row of cups
followed by the combination. -/
theorem addL_pow_apply {k : ℕ} (a : ℕ) {c : V L} (hc : c ∈ Hom k k) :
    (addL ^ a) c = rowBox a c := by
  induction a with
  | zero =>
    rw [pow_zero, Module.End.one_apply, rowBox, shiftL_zero]
    exact (one_mul c).symm
  | succ a ih => rw [pow_succ', Module.End.mul_apply, ih, addL_rowBox a hc]

omit [∀ k, InvolutiveStar (L k)] in
/-- The difference of the two cups plus the difference of the two joinings maps the
combinations of boxes of level `k` to combinations of boxes of level `k`. -/
private theorem addL_add_capL_sub_mem_boxes {k : ℕ} {u : V L} (hu : u ∈ boxes k) :
    addL u + capL u - addR u - capR u ∈ boxes k := by
  have hle : boxes (L := L) k ≤ (boxes k).comap (addL + capL - addR - capR) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨w, hw, rfl⟩
    have hb : ∀ {w' : List (Slice L)} {q : ℕ}, Valid false k w' q → k ≤ q →
        (WordCalc.wd w' : V L) ∈ boxes k := fun hv hq =>
      Submodule.subset_span ⟨_, isAt_of_valid hv hq, rfl⟩
    have hL := hb (valid_cap_cons hw) (by omega)
    have hR := hb (valid_append_cap (i := deg w) hw (Nat.le_add_right _ _)) (by omega)
    show addL (WordCalc.wd w) + capL (WordCalc.wd w) - addR (WordCalc.wd w) -
      capR (WordCalc.wd w) ∈ boxes k
    rw [addL_wd ⟨k, hw⟩, addR_wd ⟨k, hw⟩]
    by_cases hd : 2 ≤ deg w
    · have hw2 : Valid false k w (deg w - 2 + k + 2) := by
        rw [show deg w - 2 + k + 2 = deg w + k by omega]
        exact hw
      rw [capL_wd ⟨k, hw⟩ hd, capR_wd ⟨k, hw⟩ hd]
      exact sub_mem (sub_mem (add_mem hL (hb (valid_append_cup hw2 (Nat.zero_le _)) (by omega)))
        hR) (hb (valid_append_cup hw2 (Nat.le_add_right _ _)) (by omega))
    · rw [capL_wd_of_not fun h' => hd h'.2, capR_wd_of_not fun h' => hd h'.2, add_zero,
        sub_zero]
      exact sub_mem hL hR
  exact hle hu

/-! ### Adjoints for the inner product of boxes -/

open Classical in
/-- A linear map that adds two top points to every box and a linear map that joins two top
points of every box with top points are adjoint for the inner product of boxes, if the trace
of a box above the reflection of the first kind of box is the trace of the second kind of box
above the reflection of a box. -/
private theorem gram_ofWords_adjoint (h : Std Φ δ) {a c : List (Slice L) → List (Slice L)}
    (ha : ∀ {p q : ℕ} {w : List (Slice L)}, Valid false p w q → Valid false p (a w) (q + 2))
    (hc : ∀ {p q : ℕ} {w : List (Slice L)}, Valid false p w (q + 2) → Valid false p (c w) q)
    (hiso : ∀ {K : ℕ} {x y : List (Slice L)}, IsAt K x → IsAt K y → deg y = deg x + 2 →
      IsotopicB false K K (y ++ starWord (a x)) (c y ++ starWord x)) (u v : V L) :
    gram Φ (ofWords (fun w => if IsGJS w then WordCalc.wd (a w) else 0) u) v =
      gram Φ u
        (ofWords (fun w => if IsGJS w ∧ 2 ≤ deg w then WordCalc.wd (c w) else 0) v) := by
  induction u using WordCalc.induction_wd with
  | zero => rw [map_zero, gram_zero_left, gram_zero_left]
  | add f g hf hg => rw [map_add, gram_add_left, hf, hg, gram_add_left]
  | smul_wd r x =>
    rw [map_smul, gram_smul_left, gram_smul_left]
    refine congrArg (fun z => conj r * z) ?_
    induction v using WordCalc.induction_wd with
    | zero => rw [map_zero, gram_zero_right, gram_zero_right]
    | add f g hf hg => rw [map_add, gram_add_right, hf, hg, gram_add_right]
    | smul_wd r' y =>
      rw [map_smul, gram_smul_right, gram_smul_right]
      refine congrArg (fun z => r' * z) ?_
      rw [ofWords_wd, ofWords_wd]
      by_cases hx : IsGJS x
      · rw [if_pos hx]
        by_cases hy : IsGJS y ∧ 2 ≤ deg y
        · rw [if_pos hy]
          obtain ⟨k₁, hk₁⟩ := hx
          obtain ⟨⟨k₂, hk₂⟩, hd⟩ := hy
          have hX : IsAt (max k₁ k₂) x := hk₁.mono (le_max_left _ _)
          have hY : IsAt (max k₁ k₂) y := hk₂.mono (le_max_right _ _)
          generalize max k₁ k₂ = K at hX hY
          have hax : Valid false K (a x) (deg x + K + 2) := ha hX
          have hY' : Valid false K y (deg y - 2 + K + 2) := by
            rw [show deg y - 2 + K + 2 = deg y + K by omega]
            exact hY
          have hcy : Valid false K (c y) (deg y - 2 + K) := hc hY'
          by_cases he : deg y = deg x + 2
          · have hax' : Valid false K (a x) (deg y + K) := by
              rw [he, Nat.add_right_comm]
              exact hax
            have hcy' : Valid false K (c y) (deg x + K) := by
              rw [he, Nat.add_sub_cancel] at hcy
              exact hcy
            rw [gram_of_mem (Nat.le_add_left K (deg y)) (wd_mem_hom hax') (wd_mem_hom hY),
              gram_of_mem (Nat.le_add_left K (deg x)) (wd_mem_hom hX) (wd_mem_hom hcy'),
              starL_wd, starL_wd, ← WordCalc.wd_append, ← WordCalc.wd_append, tauL_wd, tauL_wd]
            exact tau_isotopic h (hiso hX hY he) (hY.append hax'.star)
          · rw [gram_wd_eq_zero_of_deg_ne (by rw [deg_of_valid hax]; omega),
              gram_wd_eq_zero_of_deg_ne (by rw [deg_of_valid hcy]; omega)]
        · rw [if_neg hy, gram_zero_right]
          by_cases hy' : IsGJS y
          · obtain ⟨k₁, hk₁⟩ := hx
            have hax : Valid false k₁ (a x) (deg x + k₁ + 2) := ha hk₁
            refine gram_wd_eq_zero_of_deg_ne ?_
            have hd : ¬ 2 ≤ deg y := fun hd => hy ⟨hy', hd⟩
            rw [deg_of_valid hax]
            omega
          · exact gram_wd_right_of_not hy' _
      · rw [if_neg hx, gram_zero_left]
        exact (gram_wd_left_of_not hx _).symm

/-- The adjoint of a cup on the left is joining the first two top points. -/
theorem gram_addL (h : Std Φ δ) (u v : V L) : gram Φ (addL u) v = gram Φ u (capL v) :=
  gram_ofWords_adjoint h (a := fun w => Slice.cap 0 :: w.map (Slice.shift 2))
    (c := fun w => w ++ [Slice.cup 0]) valid_cap_cons
    (fun hw => valid_append_cup hw (Nat.zero_le _))
    (fun hx hy hd => isotopic_cup_left_adjoint hx hy hd) u v

/-- The adjoint of a cup on the right is joining the last two top points. -/
theorem gram_addR (h : Std Φ δ) (u v : V L) : gram Φ (addR u) v = gram Φ u (capR v) := by
  refine gram_ofWords_adjoint h (a := fun w => w ++ [Slice.cap (deg w)])
    (c := fun w => w ++ [Slice.cup (deg w - 2)])
    (fun hw => valid_append_cap hw (by rw [deg_of_valid hw]; omega))
    (fun hw => valid_append_cup hw (by rw [deg_of_valid hw]; omega))
    (fun {K x y} _ _ hd => ?_) u v
  rw [starWord_append, hd, Nat.add_sub_cancel, List.append_assoc]
  exact IsotopicB.refl _ _ _ _

namespace IsRep

/-! ### The relations on the Hilbert space -/

omit [∀ k, StarRing (P k)] [∀ k, StarModule ℂ (P k)] in
/-- The vector of a list of slices that is not a box is zero. -/
private theorem vec_wd_of_not (R : IsRep Φ vec π) {w : List (Slice L)} (hw : ¬ IsGJS w) :
    vec (WordCalc.wd w) = 0 := by
  rw [← R.vec_cut, cut_wd, if_neg fun h' => hw h'.1, map_zero]

/-- Isotopic lists of slices from `p` points to `q ≥ p` points have the same vector. -/
theorem vec_wd_eq_of_isotopic (R : IsRep Φ vec π) (h : Std Φ δ) {p q : ℕ} (hpq : p ≤ q)
    {w w' : List (Slice L)} (hiso : IsotopicB false p q w w') (hv : Valid false p w q) :
    vec (WordCalc.wd w) = vec (WordCalc.wd w') := by
  have h0 := R.vec_null h hpq (null_of_isotopic h hiso hv)
  rwa [map_sub, sub_eq_zero] at h0

/-- A cup on the left that is joined again gives a loop. -/
theorem vec_capL_addL (R : IsRep Φ vec π) (h : Std Φ δ) (u : V L) :
    vec (capL (addL u)) = (δ : ℂ) • vec u := by
  have key : vec.comp (capL.comp addL) = (δ : ℂ) • vec := by
    refine WordCalc.ext_wd fun w => ?_
    rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.smul_apply]
    by_cases hw : IsGJS w
    · obtain ⟨k, hk⟩ := hw
      have h1 := valid_cap_cons hk
      have hiso := isotopic_cup_left_close hk
      have h2 := valid_append_cup (i := 0) h1 (Nat.zero_le _)
      have hl := R.vec_null h (Nat.le_add_left k (deg w))
        (null_loop h (u := []) (w := w) ((IsotopicB.valid_iff hiso).1 h2))
      rw [map_sub, map_smul, sub_eq_zero] at hl
      rw [addL_wd ⟨k, hk⟩, capL_wd (isGJS_of_valid h1 (by omega))
        (by rw [deg_of_valid h1]; omega),
        R.vec_wd_eq_of_isotopic h (Nat.le_add_left _ _) hiso h2]
      exact hl
    · rw [addL_wd_of_not hw, map_zero, map_zero, R.vec_wd_of_not hw, smul_zero]
  exact LinearMap.congr_fun key u

/-- A cup on the right that is joined again gives a loop. -/
theorem vec_capR_addR (R : IsRep Φ vec π) (h : Std Φ δ) (u : V L) :
    vec (capR (addR u)) = (δ : ℂ) • vec u := by
  have key : vec.comp (capR.comp addR) = (δ : ℂ) • vec := by
    refine WordCalc.ext_wd fun w => ?_
    rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.smul_apply]
    by_cases hw : IsGJS w
    · obtain ⟨k, hk⟩ := hw
      have h1 := valid_append_cap (i := deg w) hk (Nat.le_add_right _ _)
      have h2 := valid_append_cup (i := deg w) h1 (Nat.le_add_right _ _)
      have h3 : Valid false k (w ++ [Slice.cap (deg w), Slice.cup (deg w)] ++ []) (deg w + k) := by
        rw [List.append_nil]
        rwa [List.append_assoc] at h2
      have hl := R.vec_null h (Nat.le_add_left k (deg w)) (null_loop h h3)
      rw [map_sub, map_smul, sub_eq_zero, List.append_nil, List.append_nil] at hl
      rw [addR_wd ⟨k, hk⟩, capR_wd (isGJS_of_valid h1 (by omega))
        (by rw [deg_of_valid h1]; omega), deg_of_valid h1,
        show deg w + k + 2 - k - 2 = deg w by omega, List.append_assoc]
      exact hl
    · rw [addR_wd_of_not hw, map_zero, map_zero, R.vec_wd_of_not hw, smul_zero]
  exact LinearMap.congr_fun key u

/-- On boxes with top points, a cup on the right commutes with joining the first two top
points. -/
theorem vec_capL_addR (R : IsRep Φ vec π) (h : Std Φ δ) {k d : ℕ} {u : V L}
    (hu : u ∈ Hom k (d + 2 + k)) : vec (capL (addR u)) = vec (addR (capL u)) := by
  refine eq_of_mem_hom (f := vec.comp (capL.comp addR)) (g := vec.comp (addR.comp capL))
    (fun w hw => ?_) hu
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply]
  have hd : deg w = d + 2 := by rw [deg_of_valid hw]; omega
  have hg := isGJS_of_valid hw (Nat.le_add_left _ _)
  have hk : IsAt k w := isAt_of_valid hw (Nat.le_add_left _ _)
  have h1 := valid_append_cap (i := deg w) hw (by omega)
  have hw' : Valid false k w (d + k + 2) := by rwa [Nat.add_right_comm] at hw
  have h2 := valid_append_cup (i := 0) hw' (Nat.zero_le _)
  have h3 : Valid false k (w ++ [Slice.cap (deg w), Slice.cup 0]) (deg w + k) := by
    have h4 := valid_append_cup (i := 0) h1 (Nat.zero_le _)
    rw [List.append_assoc, ← hd] at h4
    exact h4
  have hiso := R.vec_wd_eq_of_isotopic h (Nat.le_add_left k (deg w))
    (isotopic_cup_right_close hk (by omega)) h3
  rw [addR_wd hg, capL_wd (isGJS_of_valid h1 (by omega)) (by rw [deg_of_valid h1]; omega),
    capL_wd hg (by omega), addR_wd (isGJS_of_valid h2 (by omega)), deg_of_valid h2,
    List.append_assoc, List.append_assoc, Nat.add_sub_cancel]
  rw [hd, Nat.add_sub_cancel] at hiso
  rw [hd]
  exact hiso

/-- On combinations of tangles, a cup on the left is a cup on the right. -/
theorem vec_addL_eq_addR (R : IsRep Φ vec π) (h : Std Φ δ) {k : ℕ} {u : V L}
    (hu : u ∈ Hom k k) : vec (addL u) = vec (addR u) := by
  refine eq_of_mem_hom (f := vec.comp addL) (g := vec.comp addR) (fun w hw => ?_) hu
  have hg := isGJS_of_valid hw (Nat.le_refl k)
  rw [LinearMap.comp_apply, LinearMap.comp_apply, addL_wd hg, addR_wd hg, deg_of_valid hw,
    Nat.sub_self]
  exact R.vec_wd_eq_of_isotopic h (Nat.le_add_right k 2) (isotopic_cup_left_right hw)
    (valid_cap_cons hw)

/-- The commutator of the cup with a box, applied to the vacuum vector. -/
theorem vec_comm_cup (R : IsRep Φ vec π) (h : Std Φ δ) {k : ℕ} {w : List (Slice L)}
    (hw : IsAt k w) :
    (π [Slice.cap 0] * π w) (vec 1) - (π w * π [Slice.cap 0]) (vec 1) =
      vec (addL (WordCalc.wd w)) + vec (capL (WordCalc.wd w)) - vec (addR (WordCalc.wd w)) -
        vec (capR (WordCalc.wd w)) := by
  have hcup : IsAt 0 ([Slice.cap 0] : List (Slice L)) := ⟨Nat.le_refl 0, rfl⟩
  have hdc : deg ([Slice.cap 0] : List (Slice L)) = 2 := rfl
  have e0 : mulW 0 [Slice.cap 0] w = Slice.cap 0 :: w.map (Slice.shift 2) := by
    rw [mulW, hdc, cupsDown, List.range_zero, List.map_nil, List.append_nil]
    rfl
  have e0' : mulW 0 w [Slice.cap 0] = w ++ [Slice.cap (deg w)] := by
    rw [mulW, cupsDown, List.range_zero, List.map_nil, List.append_nil]
    rfl
  show π [Slice.cap 0] (π w (vec 1)) - π w (π [Slice.cap 0] (vec 1)) = _
  rw [R.pi_vec_one ⟨k, hw⟩, R.pi_vec_one ⟨0, hcup⟩, R.pi_vec _ ⟨0, hcup⟩, R.pi_vec _ ⟨k, hw⟩,
    lmul_wd _ ⟨k, hw⟩, lmul_wd _ ⟨0, hcup⟩, hdc, addL_wd ⟨k, hw⟩, addR_wd ⟨k, hw⟩]
  have hd : deg w = 0 ∨ 2 ≤ deg w := by
    obtain ⟨r, hr⟩ := even_deg w
    omega
  rcases hd with hd | hd
  · rw [hd, capL_wd_of_not (by rw [hd]; omega), capR_wd_of_not (by rw [hd]; omega), map_zero,
      show min 2 0 + 1 = 1 from rfl, show min 0 2 + 1 = 1 from rfl, Finset.sum_range_one,
      Finset.sum_range_one, e0, e0', hd, add_zero, sub_zero]
  · have hw2 : Valid false k w (deg w - 2 + k + 2) := by
      rw [show deg w - 2 + k + 2 = deg w + k by omega]
      exact hw
    have i1 := isotopic_cup_mulW_one hw hd
    have i2 := isotopic_cup_mulW_two hw hd
    have j1 := isotopic_mulW_cup_one hw hd
    have j2 := isotopic_mulW_cup_two hw hd
    rw [min_eq_left hd, min_eq_right hd, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_one, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
      e0, e0', capL_wd ⟨k, hw⟩ hd, capR_wd ⟨k, hw⟩ hd, map_add, map_add, map_add, map_add,
      R.vec_wd_eq_of_isotopic h (Nat.le_add_left _ _) i1 ((IsotopicB.valid_iff i1).2 hw),
      R.vec_wd_eq_of_isotopic h (Nat.le_add_left _ _) i2
        ((IsotopicB.valid_iff i2).2 (valid_append_cup hw2 (Nat.zero_le _))),
      R.vec_wd_eq_of_isotopic h (Nat.le_add_left _ _) j1 ((IsotopicB.valid_iff j1).2 hw),
      R.vec_wd_eq_of_isotopic h (Nat.le_add_left _ _) j2
        ((IsotopicB.valid_iff j2).2 (valid_append_cup hw2 (Nat.le_add_right _ _)))]
    abel

/-- The operator that puts a cup on the left, with its adjoint. -/
theorem exists_opL (R : IsRep Φ vec π) (h : Std Φ δ) :
    ∃ S : K →L[ℂ] K, (∀ v, S (vec v) = vec (addL v)) ∧ ∀ v, star S (vec v) = vec (capL v) := by
  obtain ⟨S, hS⟩ := R.exists_clm_of_bound addL δ fun v => by
    rw [gram_addL h, ← R.inner_vec, R.vec_capL_addL h, inner_smul_right, R.inner_vec,
      Complex.re_ofReal_mul]
  refine ⟨S, hS, fun v => ?_⟩
  refine R.dense.eq_of_inner_right ℂ fun u => ?_
  rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right, hS,
    R.inner_vec, R.inner_vec, gram_addL h]

/-- The operator that puts a cup on the right, with its adjoint. -/
theorem exists_opR (R : IsRep Φ vec π) (h : Std Φ δ) :
    ∃ T : K →L[ℂ] K, (∀ v, T (vec v) = vec (addR v)) ∧ ∀ v, star T (vec v) = vec (capR v) := by
  obtain ⟨T, hT⟩ := R.exists_clm_of_bound addR δ fun v => by
    rw [gram_addR h, ← R.inner_vec, R.vec_capR_addR h, inner_smul_right, R.inner_vec,
      Complex.re_ofReal_mul]
  refine ⟨T, hT, fun v => ?_⟩
  refine R.dense.eq_of_inner_right ℂ fun u => ?_
  rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right, hT,
    R.inner_vec, R.inner_vec, gram_addR h]

/-! ### Vectors that commute with the cup -/

/-- The vectors of the images of the combinations of tangles on `k` strings under a linear map
that respects the planar algebra span a finite-dimensional space. -/
theorem finiteDimensional_map_vec (_R : IsRep Φ vec π) (h : Std Φ δ) (k : ℕ)
    (F : V L →ₗ[ℂ] V L) (hF : ∀ c ∈ Hom k k, evL Φ k c = 0 → vec (F c) = 0) :
    FiniteDimensional ℂ (Submodule.map (vec ∘ₗ F) (Hom k k)) := by
  have : Module.Finite ℂ (P k) := h.cstar.2.1 k
  have hker : LinearMap.ker ((evL Φ k).domRestrict (Hom k k)) ≤
      LinearMap.ker ((vec ∘ₗ F).domRestrict (Hom k k)) := fun c hc =>
    LinearMap.mem_ker.2 (hF c c.2 (LinearMap.mem_ker.1 hc))
  have : FiniteDimensional ℂ
      (Hom (L := L) k k ⧸ LinearMap.ker ((evL Φ k).domRestrict (Hom k k))) :=
    (LinearMap.quotKerEquivRange _).symm.finiteDimensional
  rw [← LinearMap.range_domRestrict, ← Submodule.range_liftQ _ _ hker]
  exact LinearMap.finiteDimensional_range _

omit [∀ k, InvolutiveStar (L k)] [CompleteSpace K] in
/-- A bounded operator that acts on the vectors as a linear map of formal combinations which
sends a submodule `M` into a submodule `N` maps the closure of the vectors of `M` into the
closure of the vectors of `N`. -/
private theorem clm_mem_closure {A : K →L[ℂ] K} {F : V L →ₗ[ℂ] V L}
    (hA : ∀ v, A (vec v) = vec (F v)) {M N : Submodule ℂ (V L)} (hF : ∀ u ∈ M, F u ∈ N) {x : K}
    (hx : x ∈ (M.map vec).topologicalClosure) : A x ∈ (N.map vec).topologicalClosure := by
  refine map_mem_closure A.continuous hx ?_
  rintro _ ⟨u, hu, rfl⟩
  exact ⟨F u, hF u hu, (hA u).symm⟩

omit [∀ k, InvolutiveStar (L k)] [CompleteSpace K] in
/-- Two bounded operators that agree on the vectors of a submodule of formal combinations
agree on the closure of these vectors. -/
private theorem clm_eq_of_mem_closure {A B : K →L[ℂ] K} {M : Submodule ℂ (V L)}
    (hAB : ∀ u ∈ M, A (vec u) = B (vec u)) {x : K}
    (hx : x ∈ (M.map vec).topologicalClosure) : A x = B x := by
  refine (isClosed_eq A.continuous B.continuous).closure_subset_iff.2 ?_ hx
  rintro _ ⟨u, hu, rfl⟩
  exact hAB u hu

omit [CompleteSpace K] in
/-- The closures of two orthogonal subspaces are orthogonal. -/
private theorem inner_eq_zero_of_mem_closure {U W : Submodule ℂ K} (hUW : U ⟂ W) {x y : K}
    (hx : x ∈ U.topologicalClosure) (hy : y ∈ W.topologicalClosure) : ⟪x, y⟫_ℂ = 0 := by
  have h1 : U.topologicalClosure ≤ W.topologicalClosureᗮ :=
    Submodule.topologicalClosure_minimal _ (by rw [Submodule.orthogonal_closure]; exact hUW)
      (Submodule.isClosed_orthogonal _)
  exact (Submodule.mem_orthogonal' _ _).1 (h1 hx) y hy

/-- **Vectors that commute with the cup.** A vector in the closure of the vectors of the boxes
of level `k` that is central for the cup lies in the closed span of the vectors of the rows of
cups followed by tangles on `k` strings. -/
theorem mem_closure_of_comm_cup (R : IsRep Φ vec π) (h : Std Φ δ) (k : ℕ) (ζ : K)
    (hζ : ζ ∈ closure (vec '' ((boxes k : Submodule ℂ (V L)) : Set (V L))))
    (hc : ∀ w, IsAt k w →
      ⟪ζ, (π [Slice.cap 0] * π w) (vec 1)⟫_ℂ = ⟪ζ, (π w * π [Slice.cap 0]) (vec 1)⟫_ℂ) :
    ζ ∈ (Submodule.span ℂ
      {η : K | ∃ (a : ℕ) (c : V L), c ∈ Hom k k ∧ η = vec (rowBox a c)}).topologicalClosure := by
  obtain ⟨S, hS, hS'⟩ := R.exists_opL h
  obtain ⟨T, hT, hT'⟩ := R.exists_opR h
  have hζB : ζ ∈ ((boxes k).map vec).topologicalClosure := hζ
  -- the kernel condition
  have hΔB : S ζ + star S ζ - T ζ - star T ζ ∈ ((boxes k).map vec).topologicalClosure := by
    refine map_mem_closure (f := fun x => S x + star S x - T x - star T x) (by fun_prop) hζ ?_
    rintro _ ⟨u, hu, rfl⟩
    refine ⟨_, addL_add_capL_sub_mem_boxes hu, ?_⟩
    simp only [map_sub, map_add, hS, hS', hT, hT']
  have hadj : ∀ y, ⟪S ζ + star S ζ - T ζ - star T ζ, y⟫_ℂ =
      ⟪ζ, S y + star S y - T y - star T y⟫_ℂ := by
    intro y
    simp only [inner_sub_left, inner_add_left, inner_sub_right, inner_add_right,
      ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left,
      ContinuousLinearMap.adjoint_inner_right]
    ring
  have hΔo : S ζ + star S ζ - T ζ - star T ζ ∈ ((boxes k).map vec).topologicalClosureᗮ := by
    rw [Submodule.orthogonal_closure, Submodule.mem_orthogonal]
    have hle : (boxes k).map vec ≤ (ℂ ∙ (S ζ + star S ζ - T ζ - star T ζ))ᗮ := by
      rw [boxes, Submodule.map_span, Submodule.span_le]
      rintro _ ⟨_, ⟨w, hw, rfl⟩, rfl⟩
      rw [SetLike.mem_coe, Submodule.mem_orthogonal_singleton_iff_inner_right, hadj, hS, hS',
        hT, hT', ← R.vec_comm_cup h hw, inner_sub_right, hc w hw, sub_self]
    intro u hu
    exact Submodule.mem_orthogonal_singleton_iff_inner_left.1 (hle hu)
  have hker : S ζ + star S ζ - T ζ - star T ζ = 0 :=
    inner_self_eq_zero.1 ((Submodule.mem_orthogonal _ _).1 hΔo _ hΔB)
  -- powers of the operator
  have hpow : ∀ (a : ℕ) (c : V L), (S ^ a) (vec c) = vec ((addL ^ a) c) := by
    intro a
    induction a with
    | zero => exact fun c => rfl
    | succ a ih =>
      intro c
      rw [pow_succ', pow_succ']
      exact (congrArg S (ih c)).trans (hS _)
  have hfin : FiniteDimensional ℂ ((Hom k k).map vec) := by
    have hf := R.finiteDimensional_map_vec h k LinearMap.id fun c hc h0 =>
      R.vec_null h (Nat.le_refl k) (null_of_evL_eq_zero h hc h0)
    rwa [LinearMap.comp_id] at hf
  have key := mem_closure_span_pow_of_two_isometries
    (fun n => ((Hom k (2 * n + k)).map vec).topologicalClosure) S T δ h.pos
    (fun n => Submodule.isClosed_topologicalClosure _)
    (fun m n hmn x hx y hy => inner_eq_zero_of_mem_closure (by
      rw [Hom, Hom, Submodule.map_span, Submodule.map_span, Submodule.isOrtho_span]
      rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩ _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
      exact R.inner_vec_wd_eq_zero (by rw [deg_of_valid hx, deg_of_valid hy]; omega)) hx hy)
    (fun n x hx => clm_mem_closure (M := Hom k (2 * n + k)) (N := Hom k (2 * (n + 1) + k)) hS
      (fun u hu => addL_mem_hom hu) hx)
    (fun n x hx => clm_mem_closure (M := Hom k (2 * n + k)) (N := Hom k (2 * (n + 1) + k)) hT
      (fun u hu => addR_mem_hom hu) hx)
    (fun n x hx => clm_mem_closure (M := Hom k (2 * (n + 1) + k)) (N := Hom k (2 * n + k)) hS'
      (fun u hu => capL_mem_hom hu) hx)
    (fun n x hx => clm_mem_closure (M := Hom k (2 * (n + 1) + k)) (N := Hom k (2 * n + k)) hT'
      (fun u hu => capR_mem_hom hu) hx)
    (fun n x hx => clm_eq_of_mem_closure (A := star S * S) (B := (δ : ℂ) • (1 : K →L[ℂ] K))
      (M := Hom k (2 * n + k)) (fun u _ => by
        show star S (S (vec u)) = (δ : ℂ) • vec u
        rw [hS, hS', R.vec_capL_addL h]) hx)
    (fun n x hx => clm_eq_of_mem_closure (A := star T * T) (B := (δ : ℂ) • (1 : K →L[ℂ] K))
      (M := Hom k (2 * n + k)) (fun u _ => by
        show star T (T (vec u)) = (δ : ℂ) • vec u
        rw [hT, hT', R.vec_capR_addR h]) hx)
    (fun n x hx => clm_eq_of_mem_closure (A := S * T) (B := T * S) (M := Hom k (2 * n + k))
      (fun u _ => by
        show S (T (vec u)) = T (S (vec u))
        rw [hT, hS, hS, hT, addL_addR]) hx)
    (fun n x hx => clm_eq_of_mem_closure (A := star S * T) (B := T * star S)
      (M := Hom k (2 * (n + 1) + k)) (fun u hu => by
        show star S (T (vec u)) = T (star S (vec u))
        rw [hT, hS', hS', hT]
        exact R.vec_capL_addR h hu) hx)
    (fun n x hx => clm_eq_of_mem_closure (A := star T * S) (B := S * star T)
      (M := Hom k (2 * (n + 1) + k)) (fun u hu => by
        show star T (S (vec u)) = S (star T (vec u))
        rw [hS, hT', hT', hS, capR_addL hu]) hx)
    (fun x hx => clm_eq_of_mem_closure (A := S) (B := T) (M := Hom k (2 * 0 + k))
      (fun u hu => by
        rw [Nat.mul_zero, Nat.zero_add] at hu
        rw [hS, hT]
        exact R.vec_addL_eq_addR h hu) hx)
    ζ (Submodule.topologicalClosure_mono (by
      rw [boxes, Submodule.map_span, Submodule.span_le]
      rintro _ ⟨_, ⟨w, hw, rfl⟩, rfl⟩
      obtain ⟨r, hr⟩ := even_deg w
      refine Submodule.mem_iSup_of_mem r (Submodule.le_topologicalClosure _ ⟨_, wd_mem_hom ?_, rfl⟩)
      rw [two_mul, ← hr]
      exact hw) hζB) hker
  refine Submodule.topologicalClosure_mono (Submodule.span_mono ?_) key
  rintro _ ⟨a, x, hx, rfl⟩
  have hx' : x ∈ ((Hom k (2 * 0 + k)).map vec).topologicalClosure := hx
  rw [Nat.mul_zero, Nat.zero_add,
    (Submodule.closed_of_finiteDimensional _).submodule_topologicalClosure_eq] at hx'
  obtain ⟨c, hc', rfl⟩ := hx'
  exact ⟨a, c, hc', by rw [hpow, addL_pow_apply a hc']⟩

end IsRep

end PlanarAlgebraB.GJS
