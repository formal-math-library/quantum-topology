/-
The algebras of tangles with straight first strings as images of levels under annular tangles.
-/
import Canon.Lemmas.PlanarAlgebra.AnnularTL.Levels
import Canon.Lemmas.PlanarAlgebra.ThroughString
import Canon.Lemmas.PlanarAlgebra.WordMoves
import Canon.Lemmas.PlanarAlgebra.Moves

/-!
# Straight strings and the levels of the annular category

In a planar algebra the closed networks among straight strings are scalars.  So `straight j k`
is spanned by the tangles moved `j` strings to the right, and for `j ≤ k` it is the range of the
map of an annular tangle from a level with about `k - j` strings: the hole has `j` strings on its
left, and if `j` is odd and less than `k` its first string is closed around its left.

## Main results

* `FurtherTheory.exists_split_left`: splitting along a string keeps the strings further left.
* `FurtherTheory.mem_straight_iff_mem_span_shift`: the straight subalgebra by moved tangles.
* `FurtherTheory.exists_annularMap_range_eq_straight`: it is the range of an annular map.
-/

universe u v w

namespace FurtherTheory

open PlanarAlgebraB AnnularTL

variable {K : Type w} [Field K] {L : ℕ → Type u} {P : ℕ → Type v} [∀ k, Ring (P k)]
  [∀ k, Algebra K (P k)] {incl : ∀ k, P k →ₐ[K] P (k + 1)} {Φ : Presentation K L P incl}

/-- A list of slices moved `j` strings to the right is valid on `k` strings. -/
theorem valid_shift_sub {j k : ℕ} (hjk : j ≤ k) {v : List (Slice L)}
    (hv : Valid (shade false j) (k - j) v (k - j)) :
    Valid false k (v.map (Slice.shift j)) k :=
  (hv.shift 0).cast (by omega) (by omega)

/-- A slice right of a string may be moved below a list of slices left of that string: it then
heads the list for the part on the right of the string. -/
theorem slice_right_append {s : Bool} {a b p q x n' : ℕ} {κ : Bool ⊕ Sigma L}
    {wL wR : List (Slice L)} (hx : p < x) (hg : Slice.Fits s a ((x, κ) : Slice L))
    (hL : Valid s p wL q) (hb : b = q + 1 + n')
    (hR : Valid (shade s (p + 1))
      (a - (p + 1) - Slice.top ((x, κ) : Slice L) + Slice.bot ((x, κ) : Slice L)) wR n') :
    Valid (shade s (p + 1)) (a - (p + 1)) (((x - (p + 1), κ) : Slice L) :: wR) n' ∧
      IsotopicB s a b (((x, κ) : Slice L) :: (wL ++ wR.map (Slice.shift (q + 1))))
        (wL ++ (((x - (p + 1), κ) : Slice L) :: wR).map (Slice.shift (q + 1))) := by
  have hle : x + Slice.top ((x, κ) : Slice L) ≤ a := hg.pos_add_top_le
  have hR' : Valid (shade s (p + 1)) (a - (p + 1)) (((x - (p + 1), κ) : Slice L) :: wR) n' :=
    ⟨hg.unshift (by omega), by rcases κ with (_ | _) | y <;> exact hR⟩
  refine ⟨hR', ?_⟩
  have hshade : shade s (p + 1) = shade s (q + 1) := congrArg (fun c => !c) (hL.shade_eq s)
  have hT : Valid s a (wL ++ (((x - (p + 1), κ) : Slice L) :: wR).map (Slice.shift (q + 1))) b :=
    ((hL.add_right (a - p)).cast (by omega) (by omega : q + (a - p) = q + 1 + (a - (p + 1)))).append
      (((hshade ▸ hR').shift 0).cast rfl (by omega))
  have e₁ : wL ++ (((x - (p + 1), κ) : Slice L) :: wR).map (Slice.shift (q + 1)) =
      [] ++ (wL ++ [((x - p, κ) : Slice L)].map (Slice.shift q)) ++
        wR.map (Slice.shift (q + 1)) := by
    simp [Slice.shift, show q + 1 + (x - (p + 1)) = q + (x - p) by omega]
  have e₂ : [] ++ ([((x - p, κ) : Slice L)].map (Slice.shift p) ++ wL) ++
        wR.map (Slice.shift (q + 1)) = (x, κ) :: (wL ++ wR.map (Slice.shift (q + 1))) := by
    simp [Slice.shift, show p + (x - p) = x by omega]
  rw [e₁] at hT ⊢
  rw [← e₂]
  exact (IsotopicB.block_up_list wL hL [((x - p, κ) : Slice L)] []
    (wR.map (Slice.shift (q + 1))) hT).symm

/-- The splitting along an untouched string, with what is known of the strings further left: the
list for the left part leaves untouched every string there that the whole list leaves untouched.
This extends `IsotopicB.exists_split`. -/
theorem exists_split_left : ∀ (w : List (Slice L)) {s : Bool} {a b p q : ℕ},
    Valid s a w b → p < a → Presentation.straight.passWord w p = some q →
    ∃ (wL wR : List (Slice L)) (n n' : ℕ), a = p + 1 + n ∧ b = q + 1 + n' ∧ Valid s p wL q ∧
      Valid (shade s (p + 1)) n wR n' ∧
      IsotopicB s a b w (wL ++ wR.map (Slice.shift (q + 1))) ∧
      ∀ p' q', p' < p → Presentation.straight.passWord w p' = some q' →
        Presentation.straight.passWord wL p' = some q'
  | [], s, a, b, p, q, h, hp, hpass => by
    obtain rfl : p = q := Option.some.inj hpass
    obtain rfl : a = b := h
    exact ⟨[], [], a - (p + 1), a - (p + 1), by omega, by omega, rfl, rfl,
      Relation.EqvGen.refl _, fun _ _ _ h => h⟩
  | (x, κ) :: w, s, a, b, p, q, ⟨hg, hw⟩, hp, hpass => by
    have hle : x + Slice.top ((x, κ) : Slice L) ≤ a := hg.pos_add_top_le
    have hone : Valid s a [((x, κ) : Slice L)]
        (a - Slice.top ((x, κ) : Slice L) + Slice.bot ((x, κ) : Slice L)) := ⟨hg, rfl⟩
    obtain ⟨r, hr, hpw⟩ := Option.bind_eq_some_iff.1 hpass
    unfold Presentation.straight.pass at hr
    split_ifs at hr with h1 h2
    · obtain rfl := Option.some.inj hr
      have h1' : p < x := h1
      obtain ⟨wL, wR, n, n', ha, hb, hL, hR, iso, hleft⟩ := exists_split_left w hw (by omega) hpw
      obtain rfl : n = a - (p + 1) - Slice.top ((x, κ) : Slice L) +
          Slice.bot ((x, κ) : Slice L) := by omega
      obtain ⟨hR', iso'⟩ := slice_right_append h1' hg hL hb hR
      refine ⟨wL, _, _, n', by omega, hb, hL, hR', (IsotopicB.append_left hone iso).trans iso',
        fun p' q' hp' hpass' => ?_⟩
      obtain ⟨r', hr', hpw'⟩ := Option.bind_eq_some_iff.1 hpass'
      obtain rfl : p' = r' := Option.some.inj
        ((if_pos (show p' < Slice.pos ((x, κ) : Slice L) from hp'.trans h1)).symm.trans hr')
      exact hleft p' q' hp' hpw'
    · obtain rfl := Option.some.inj hr
      have h2' : x + Slice.top ((x, κ) : Slice L) ≤ p := h2
      obtain ⟨wL, wR, n, n', ha, hb, hL, hR, iso, hleft⟩ := exists_split_left w hw (by omega) hpw
      have hgp : Slice.Fits s p ((x, κ) : Slice L) := hg.of_le h2
      have e : p + Slice.bot ((x, κ) : Slice L) - Slice.top ((x, κ) : Slice L) =
          p - Slice.top ((x, κ) : Slice L) + Slice.bot ((x, κ) : Slice L) := by omega
      have hshade : shade s (p + 1) =
          shade s (p + Slice.bot ((x, κ) : Slice L) - Slice.top ((x, κ) : Slice L) + 1) := by
        rw [e]
        exact congrArg (fun c => !c)
          ((show Valid s p [((x, κ) : Slice L)] _ from ⟨hgp, rfl⟩).shade_eq s)
      refine ⟨(x, κ) :: wL, wR, n, n', by omega, hb, ⟨hgp, e ▸ hL⟩, hshade.symm ▸ hR,
        IsotopicB.append_left hone iso, fun p' q' hp' hpass' => ?_⟩
      obtain ⟨r', hr', hpw'⟩ := Option.bind_eq_some_iff.1 hpass'
      refine Option.bind_eq_some_iff.2 ⟨r', hr', hleft r' q' ?_ hpw'⟩
      unfold Presentation.straight.pass at hr'
      split_ifs at hr' with h3 h4
      · obtain rfl := Option.some.inj hr'
        have h3' : p' < x := h3
        omega
      · obtain rfl := Option.some.inj hr'
        have h4' : x + Slice.top ((x, κ) : Slice L) ≤ p' := h4
        omega

/-- What is left of untouched strings, straight strings with closed networks between them, may be
removed as a scalar in a planar algebra. -/
theorem exists_toFun_straight_append (hΦ : Φ.IsPlanar) :
    ∀ (j : ℕ) {k : ℕ} {wL R : List (Slice L)} (_ : Valid false j wL j)
      (_ : ∀ p < j, Presentation.straight.passWord wL p = some p) (_ : j ≤ k)
      (hR : Valid false k R k) (hw : Valid false k (wL ++ R) k),
      ∃ c : K, Φ.toFun k (MonoidAlgebra.of K _ (TangleB.ofWord (wL ++ R) hw)) =
        c • Φ.toFun k (MonoidAlgebra.of K _ (TangleB.ofWord R hR))
  | 0, k, wL, R, hL, _, _, hR, hw => by
    have e : wL ++ R = [] ++ wL.map (Slice.shift 0) ++ R := by
      rw [map_shift_zero, List.nil_append]
    have h := Presentation.IsPlanar.toFun_ofWord_network hΦ (u := []) (s := false) rfl
      (rfl : Valid false k [] k) hR (Nat.zero_le k) hL (e ▸ hw)
    exact ⟨_, (congrArg (fun X => Φ.toFun k (MonoidAlgebra.of K _ X))
      (TangleB.ofWord_congr e hw (e ▸ hw))).trans h⟩
  | j + 1, k, wL, R, hL, hs, hjk, hR, hw => by
    obtain ⟨wL', n, m, m', hm, hm', hL', hn, iso, hleft⟩ :=
      exists_split_left wL hL (Nat.lt_succ_self j) (hs j (Nat.lt_succ_self j))
    obtain rfl : m = 0 := by omega
    obtain rfl : m' = 0 := by omega
    have iso' := IsotopicB.context (u := []) (v := R) (rfl : Valid false k [] k)
      (show 0 + (j + 1) ≤ k by omega) rfl hR iso
    simp only [map_shift_zero, List.nil_append] at iso'
    have hw' := (IsotopicB.valid_iff iso').1 hw
    have hu : Valid false k wL' k :=
      (hL'.add_right (k - j)).cast (by omega) (by omega)
    have h := Presentation.IsPlanar.toFun_ofWord_network hΦ rfl hu hR hjk hn hw'
    obtain ⟨c, hc⟩ := exists_toFun_straight_append hΦ j hL'
      (fun p hp => hleft p p hp (hs p (Nat.lt_succ_of_lt hp))) (by omega) hR (hu.append hR)
    rw [iso'.ofWord_eq hw hw', h, hc, smul_smul]
    exact ⟨_, rfl⟩

/-- In a planar algebra the tangles with `j` straight strings span what the tangles moved `j`
strings to the right span. -/
theorem mem_straight_iff_mem_span_shift (hΦ : Φ.IsPlanar) {j k : ℕ} (hjk : j ≤ k) (y : P k) :
    y ∈ Φ.straight j k ↔
      y ∈ Submodule.span K (Set.range fun v :
          {v : List (Slice L) // Valid (shade false j) (k - j) v (k - j)} =>
        Φ.toFun k (MonoidAlgebra.of K _
          (TangleB.ofWord (v.1.map (Slice.shift j)) (valid_shift_sub hjk v.2)))) := by
  constructor
  · intro hy
    induction hy using Algebra.adjoin_induction with
    | mem y hy =>
      obtain ⟨w, hw, hs, rfl⟩ := hy
      obtain _ | i := j
      · exact Submodule.subset_span ⟨⟨w, hw⟩, congrArg (fun X => Φ.toFun k (MonoidAlgebra.of K _ X))
          (TangleB.ofWord_congr (map_shift_zero w) _ hw)⟩
      obtain ⟨wL, wR, n, n', hn, hn', hL, hR, iso, hleft⟩ :=
        exists_split_left w hw (show i < k by omega) (hs i (Nat.lt_succ_self i))
      obtain rfl : n = k - (i + 1) := by omega
      obtain rfl : n' = k - (i + 1) := by omega
      have hR' := valid_shift_sub hjk hR
      have hw' := (IsotopicB.valid_iff iso).1 hw
      obtain ⟨c, hc⟩ := exists_toFun_straight_append hΦ i hL
        (fun p hp => hleft p p hp (hs p (Nat.lt_succ_of_lt hp))) (by omega) hR' hw'
      rw [iso.ofWord_eq hw hw', hc]
      exact Submodule.smul_mem _ c (Submodule.subset_span ⟨⟨wR, hR⟩, rfl⟩)
    | algebraMap r =>
      rw [Algebra.algebraMap_eq_smul_one]
      refine Submodule.smul_mem _ r (Submodule.subset_span ⟨⟨[], rfl⟩, ?_⟩)
      exact Φ.toFun_of_one k
    | add a b _ _ ha hb => exact Submodule.add_mem _ ha hb
    | mul a b _ _ ha hb =>
      have h := Submodule.mul_mem_mul ha hb
      rw [Submodule.span_mul_span] at h
      refine Submodule.span_le.2 ?_ h
      rintro _ ⟨_, ⟨⟨v, hv⟩, rfl⟩, _, ⟨⟨v', hv'⟩, rfl⟩, rfl⟩
      refine Submodule.subset_span ⟨⟨v ++ v', hv.append hv'⟩, ?_⟩
      show _ = Φ.toFun k _ * Φ.toFun k _
      rw [← Φ.toFun_of_mul]
      exact congrArg (fun X => Φ.toFun k (MonoidAlgebra.of K _ X))
        (TangleB.ofWord_congr List.map_append _ _)
  · intro hy
    refine (Submodule.span_le (p := Subalgebra.toSubmodule (Φ.straight j k))).2 ?_ hy
    rintro _ ⟨⟨v, hv⟩, rfl⟩
    refine Algebra.subset_adjoin ⟨_, _, fun p hp => ?_, rfl⟩
    refine Presentation.straight.passWord_of_lt_pos fun g hg => ?_
    obtain ⟨g', -, rfl⟩ := List.mem_map.mp hg
    rw [Slice.pos_shift]
    omega

/-- A combination of tangles taken along a map presents an element of the span of the images. -/
theorem toFun_mapDomain_mem_span (Φ : Presentation K L P incl) {α : Type*} {k : ℕ}
    (g : α → TangleB L false k k) (z : MonoidAlgebra K α) :
    Φ.toFun k (MonoidAlgebra.mapDomain g z) ∈
      Submodule.span K (Set.range fun X => Φ.toFun k (MonoidAlgebra.of K _ (g X))) := by
  induction z using MonoidAlgebra.induction_linear with
  | zero =>
    rw [MonoidAlgebra.mapDomain_zero, map_zero]
    exact Submodule.zero_mem _
  | add z z' hz hz' =>
    rw [MonoidAlgebra.mapDomain_add, map_add]
    exact Submodule.add_mem _ hz hz'
  | single X d =>
    rw [MonoidAlgebra.mapDomain_single,
      show MonoidAlgebra.single (g X) d = d • MonoidAlgebra.of K _ (g X) by
        rw [MonoidAlgebra.of_apply, MonoidAlgebra.smul_single, smul_eq_mul, mul_one],
      map_smul]
    exact Submodule.smul_mem _ d (Submodule.subset_span ⟨X, rfl⟩)

/-- The range of the map of an annular tangle is spanned by the images of the inserted
tangles. -/
theorem exists_annularMap_eq_iff {a : ShadedObj} {k : ℕ+}
    (T : AnnularTLTangle a (.marked k)) (y : P k) :
    (∃ x, (Φ.annularMap T x).1 = y) ↔
      y ∈ Submodule.span K (Set.range fun X => Φ.toFun k (MonoidAlgebra.of K _ (T.insert X))) := by
  constructor
  · rintro ⟨x, rfl⟩
    exact toFun_mapDomain_mem_span Φ T.insert _
  · intro hy
    let f : Φ.levelSpace a →ₗ[K] P k :=
      (Φ.levelSpace (.marked k)).subtype ∘ₗ (Φ.isLinearMap_annularMap T).mk' (Φ.annularMap T)
    refine (Submodule.span_le (p := LinearMap.range f)).2 ?_ hy
    rintro _ ⟨X, rfl⟩
    refine ⟨⟨Φ.levelMap a (MonoidAlgebra.single X 1), Φ.levelMap_mem a _⟩, ?_⟩
    refine (congrArg Subtype.val (Φ.annularMap_levelMap T _)).trans ?_
    exact congrArg (Φ.toFun k) MonoidAlgebra.mapDomain_single

/-- Straight strings on the left of a hole with `k - j` strings give `straight j k`. -/
theorem exists_annularMap_range_of_shade (hΦ : Φ.IsPlanar) {j : ℕ} {k : ℕ+} (hjk : j ≤ k)
    {a : ShadedObj} (hw : a.weight = (k : ℕ) - j) (hs : markShade a = shade false j) :
    ∃ T : AnnularTLTangle a (.marked k), ∀ y : P k,
      (∃ x, (Φ.annularMap T x).1 = y) ↔ y ∈ Φ.straight j k := by
  let T : AnnularTLTangle a (.marked k) :=
    { left := j
      right := 0
      above := []
      below := []
      above_valid := show (k : ℕ) = j + a.weight + 0 by omega
      below_valid := show j + a.weight + 0 = (k : ℕ) by omega
      shade_left := hs.symm }
  refine ⟨T, fun y => ?_⟩
  rw [exists_annularMap_eq_iff, mem_straight_iff_mem_span_shift hΦ hjk]
  refine iff_of_eq (congrArg (fun S => y ∈ Submodule.span K S) (Set.ext fun z => ?_))
  constructor
  · rintro ⟨X, rfl⟩
    obtain ⟨v, hv, rfl⟩ := X.exists_ofWord
    refine ⟨⟨v, hs ▸ hw ▸ hv⟩, congrArg (fun X => Φ.toFun k (MonoidAlgebra.of K _ X)) ?_⟩
    exact (TangleB.ofWord_congr (by simp [T, plainWord]) _ _).trans (T.insert_ofWord v hv).symm
  · rintro ⟨⟨v, hv⟩, rfl⟩
    have hv' : Valid (markShade a) a.weight v a.weight := by rw [hw, hs]; exact hv
    refine ⟨TangleB.ofWord v hv', congrArg (fun X => Φ.toFun k (MonoidAlgebra.of K _ X)) ?_⟩
    exact (T.insert_ofWord v hv').trans (TangleB.ofWord_congr (by simp [T, plainWord]) _ _)

/-- For odd `j < k` the first string of a hole with `k - j + 1` strings is closed around its
left, behind `j` straight strings: this gives `straight j k`. -/
theorem exists_annularMap_range_of_odd (hΦ : Φ.IsPlanar) {j : ℕ} {k m : ℕ+}
    (hj : shade false j = true) (hjk : j ≤ k) (hm : (m : ℕ) = (k : ℕ) - j + 1) :
    ∃ T : AnnularTLTangle (.marked m) (.marked k), ∀ y : P k,
      (∃ x, (Φ.annularMap T x).1 = y) ↔ y ∈ Φ.straight j k := by
  have hj1 : shade false (j + 1) = false := by
    show (!shade false j) = false
    rw [hj]
    rfl
  let T : AnnularTLTangle (.marked m) (.marked k) :=
    { left := j + 1
      right := 0
      above := [(j, true)]
      below := [(j, false)]
      above_valid := by
        refine ⟨show j ≤ (k : ℕ) from hjk, ?_⟩
        show (k : ℕ) - 0 + 2 = j + 1 + (m : ℕ) + 0
        omega
      below_valid := by
        refine ⟨show j + 2 ≤ j + 1 + (m : ℕ) + 0 by omega, ?_⟩
        show j + 1 + (m : ℕ) + 0 - 2 + 0 = (k : ℕ)
        omega
      shade_left := hj1 }
  refine ⟨T, fun y => ?_⟩
  rw [exists_annularMap_eq_iff]
  constructor
  · intro hy
    refine (Submodule.span_le (p := Subalgebra.toSubmodule (Φ.straight j k))).2 ?_ hy
    rintro _ ⟨X, rfl⟩
    obtain ⟨v, hv, rfl⟩ := X.exists_ofWord
    refine Algebra.subset_adjoin ⟨_, _, fun p hp => ?_, (congrArg
      (fun X => Φ.toFun k (MonoidAlgebra.of K _ X)) (T.insert_ofWord v hv)).symm⟩
    refine Presentation.straight.passWord_of_lt_pos fun g hg => ?_
    obtain rfl | ⟨g', -, rfl⟩ | rfl :
        g = Slice.cap j ∨ (∃ g' ∈ v, g'.shift (j + 1) = g) ∨ g = Slice.cup j := by
      simpa [T, plainWord, plainSlice, Slice.cap, Slice.cup, or_assoc] using hg
    · exact hp
    · rw [Slice.pos_shift]
      omega
    · exact hp
  · intro hy
    rw [mem_straight_iff_mem_span_shift hΦ hjk] at hy
    refine Submodule.span_le.2 ?_ hy
    rintro _ ⟨⟨v, hv⟩, rfl⟩
    have hv1 : Valid false (m : ℕ) (v.map (Slice.shift 1)) m :=
      ((show Valid (shade false 1) ((k : ℕ) - j) v ((k : ℕ) - j) from
        (show shade false j = shade false 1 from hj) ▸ hv).shift 0).cast (by omega) (by omega)
    have hins := T.insert_ofWord (v.map (Slice.shift 1)) hv1
    have e : plainWord T.above ++ (v.map (Slice.shift 1)).map (Slice.shift T.left) ++
        plainWord T.below = [] ++ (([Slice.cap 0] : List (Slice L)).map (Slice.shift j) ++
          v.map (Slice.shift (j + 2))) ++ [Slice.cup j] := by
      rw [map_shift_map_shift]
      simp [T, plainWord, plainSlice, Slice.cap, Slice.cup, Slice.shift, Nat.add_assoc]
    have hbase := ((T.above_valid.valid (L := L) false).append
      ((show Valid (shade false (j + 1)) (m : ℕ) (v.map (Slice.shift 1)) m from
        hj1.symm ▸ hv1).shift 0)).append (T.below_valid.valid (L := L) false)
    have hC : Valid (L := L) true 0 [Slice.cap 0] 2 := ⟨Nat.le_refl 0, rfl⟩
    have iso := IsotopicB.interchange [Slice.cap 0] hC v j (j + 2) j rfl rfl [] [Slice.cup j]
      (e ▸ hbase)
    have e' : [] ++ (v.map (Slice.shift j) ++ ([Slice.cap 0] : List (Slice L)).map (Slice.shift j))
        ++ [Slice.cup j] = v.map (Slice.shift j) ++ [Slice.cap j, Slice.cup j] ++ [] := by
      simp [Slice.shift, Slice.cap]
    have hv2 := (IsotopicB.valid_iff iso).1 (e ▸ hbase)
    obtain ⟨h', h⟩ := Presentation.IsPlanar.exists_toFun_ofWord_loop hΦ (e' ▸ hv2)
    have key : Φ.toFun k (MonoidAlgebra.of K _ (T.insert (TangleB.ofWord _ hv1))) =
        Φ.loopParameter (shade false j) • Φ.toFun k (MonoidAlgebra.of K _
          (TangleB.ofWord (v.map (Slice.shift j)) (valid_shift_sub hjk hv))) := by
      refine (congrArg (fun X => Φ.toFun k (MonoidAlgebra.of K _ X)) ?_).trans
        (h.trans (congrArg (fun X => _ • Φ.toFun k (MonoidAlgebra.of K _ X))
          (TangleB.ofWord_congr (List.append_nil _) _ _)))
      exact hins.trans ((TangleB.ofWord_congr e _ (e ▸ hbase)).trans
        ((iso.ofWord_eq _ hv2).trans (TangleB.ofWord_congr e' _ _)))
    have := Submodule.smul_mem
      (Submodule.span K (Set.range fun X => Φ.toFun k (MonoidAlgebra.of K _ (T.insert X))))
      (Φ.loopParameter (shade false j))⁻¹ (Submodule.subset_span ⟨TangleB.ofWord _ hv1, rfl⟩)
    change _ • Φ.toFun k _ ∈ _ at this
    rw [key, smul_smul, inv_mul_cancel₀ (Presentation.IsPlanar.loopParameter_ne_zero hΦ _),
      one_smul] at this
    exact this

/-- **The algebras `P_{j,k}` and the levels.** In a planar algebra, for all `j ≤ k`, the tangles
with `j` straight strings span the range of the map of an annular tangle into level `k` from a
boundary with at most `k - j + 1` strings. -/
theorem exists_annularMap_range_eq_straight (hΦ : Φ.IsPlanar) {j : ℕ} {k : ℕ+} (hjk : j ≤ k) :
    ∃ (a : ShadedObj) (T : AnnularTLTangle a (.marked k)), a.weight ≤ (k : ℕ) - j + 1 ∧
      ∀ y : P k, (∃ x, (Φ.annularMap T x).1 = y) ↔ y ∈ Φ.straight j k := by
  rcases hjk.eq_or_lt with h | h
  · obtain ⟨T, hT⟩ := exists_annularMap_range_of_shade hΦ hjk
      (a := .empty (shade false j)) (by show 0 = _; omega) rfl
    exact ⟨_, T, Nat.zero_le _, hT⟩
  cases hj : shade false j
  · obtain ⟨T, hT⟩ := exists_annularMap_range_of_shade hΦ hjk
      (a := .marked ⟨(k : ℕ) - j, by omega⟩) rfl hj.symm
    exact ⟨_, T, Nat.le_succ _, hT⟩
  · obtain ⟨T, hT⟩ := exists_annularMap_range_of_odd hΦ (m := ⟨(k : ℕ) - j + 1, by omega⟩) hj hjk
      rfl
    exact ⟨_, T, Nat.le_refl _, hT⟩

end FurtherTheory
