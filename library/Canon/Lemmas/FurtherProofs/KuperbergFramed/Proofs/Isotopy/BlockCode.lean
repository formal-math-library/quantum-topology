/-
Codes of curves whose common points lie in stable blocks.
-/
import Canon.Lemmas.Hennings.TypedIntegrals.Digons
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Proofs.Isotopy.StableBlocks

/-!
# Codes of curves in stable blocks

The common points of two transverse families of curves on a surface, read along each curve from its
starting point, form a code. If the points lie in stable blocks, the lists of the code are put
together from the blocks. When the labels of a common point depend only on its block and on the
side to which the upper curve crosses there, and neighbours in a block bound digons, then the
contraction for a Hopf object is the same for all members of the family.

## Main definitions

* `IsCurveCode`: the common points of two families of curves with their places and lists.
* `IsBlockLabel`: labels which depend on the block and the direction of the crossing.

## Main results

* `contraction_eq_of_isBlockLabel`: two members of a family have one contraction.
-/

open Set Function Module Filter Canon Canon.CodeValue
open scoped Manifold ContDiff Topology

universe w

namespace FurtherProofs.KuperbergFramed

section Lists

variable {X : Type*} {t : X → ℝ}

/-- A list in increasing order is determined by its entries. -/
theorem eq_of_pairwise_lt {l l' : List X} (h : l.Pairwise fun x y => t x < t y)
    (h' : l'.Pairwise fun x y => t x < t y) (hmem : ∀ x, x ∈ l ↔ x ∈ l') : l = l' := by
  have hnd : ∀ {l : List X}, l.Pairwise (fun x y => t x < t y) → l.Nodup := fun h =>
    h.imp fun hlt he => hlt.ne (congrArg t he)
  have hperm := (List.perm_ext_iff_of_nodup (hnd h) (hnd h')).2 hmem
  refine hperm.eq_of_pairwise (le := fun x y => x = y ∨ t x < t y)
    (fun x y _ _ hxy hyx => ?_) (h.imp .inr) (h'.imp .inr)
  rcases hxy with rfl | hxy
  · rfl
  · rcases hyx with rfl | hyx
    · rfl
    · exact absurd hxy hyx.not_gt

/-- The elements of a finite type with a property, in increasing order. -/
theorem exists_pairwise_le [Finite X] (t : X → ℝ) (Q : X → Prop) :
    ∃ l : List X, l.Nodup ∧ (∀ x, x ∈ l ↔ Q x) ∧ l.Pairwise fun x y => t x ≤ t y := by
  classical
  have := Fintype.ofFinite X
  refine ⟨((Finset.univ.filter Q).toList).mergeSort fun x y => decide (t x ≤ t y),
    (List.mergeSort_perm _ _).nodup_iff.2 (Finset.nodup_toList _), fun x => ?_, ?_⟩
  · rw [(List.mergeSort_perm _ _).mem_iff]
    simp
  · refine (List.pairwise_mergeSort (le := fun x y => decide (t x ≤ t y)) ?_ ?_ _).imp (by simp)
    · intro x y z hxy hyz
      simp only [decide_eq_true_eq] at *
      exact hxy.trans hyz
    · intro x y
      simpa using le_total (t x) (t y)

/-- Neighbours in a list in increasing order have no entry of the list between them. -/
theorem isChain_of_pairwise_lt {l : List X} (h : l.Pairwise fun x y => t x < t y) :
    l.IsChain fun x y => t x < t y ∧ ∀ z ∈ l, t z ∉ Ioo (t x) (t y) := by
  induction l with
  | nil => exact .nil
  | cons x l ih =>
    rw [List.pairwise_cons] at h
    cases l with
    | nil => exact .singleton _
    | cons y l =>
      refine .cons_cons ⟨h.1 y (by simp), fun z hz hzI => ?_⟩ ?_
      · rcases List.mem_cons.1 hz with rfl | hz
        · exact hzI.1.false
        · rcases List.mem_cons.1 hz with rfl | hz
          · exact hzI.2.false
          · exact hzI.2.not_gt ((List.pairwise_cons.1 h.2).1 z hz)
      · refine (ih h.2).imp_of_mem_imp fun a b ha _ hab => ⟨hab.1, fun z hz hzI => ?_⟩
        rcases List.mem_cons.1 hz with rfl | hz
        · exact hzI.1.not_gt (h.1 a ha)
        · exact hab.2 z hz hzI

/-- Neighbours with opposite numbers do not count in a sum. -/
theorem sum_map_oddPart {l : List X} {g : X → ℤ} (h : l.IsChain fun x y => g x + g y = 0) :
    ((oddPart l).map g).sum = (l.map g).sum := by
  induction l using oddPart.induct with
  | case1 => rfl
  | case2 x => rfl
  | case3 x y l ih =>
    rw [oddPart, ih h.tail.tail, List.map_cons, List.map_cons, List.sum_cons, List.sum_cons,
      ← add_assoc, h.rel, zero_add]

end Lists

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  {m m' : ℕ} {P : Type*} {X : Type*}

/-- The common points of the lower curves `a` and the upper curves `b`, named by `X`: the point
`x` is the point of `a (jX x)` at `s x` and of `b (iX x)` at `t x`. The curves are read from `c j`
and `u i` on, and the lists name the points on a curve in increasing order. -/
structure IsCurveCode (a : Fin m → SimpleClosedCurve (𝓡 2) F)
    (b : Fin m' → SimpleClosedCurve (𝓡 2) F) (c : Fin m → ℝ) (u : Fin m' → ℝ)
    (lower : Fin m → List X) (upper : Fin m' → List X) (s t : X → ℝ) (jX : X → Fin m)
    (iX : X → Fin m') : Prop where
  lower_mem : ∀ x, s x ∈ Ioo (c (jX x)) (c (jX x) + 1)
  upper_mem : ∀ x, t x ∈ Ioo (u (iX x)) (u (iX x) + 1)
  eq_point : ∀ x, b (iX x) (t x) = a (jX x) (s x)
  injective : ∀ x y, b (iX x) (t x) = b (iX y) (t y) → x = y
  complete : ∀ i j s' t', b i t' = a j s' → ∃ x, iX x = i ∧ b i (t x) = b i t'
  pairwise_lower : ∀ j, (lower j).Pairwise fun x y => s x < s y
  mem_lower : ∀ j x, x ∈ lower j ↔ jX x = j
  pairwise_upper : ∀ i, (upper i).Pairwise fun x y => t x < t y
  mem_upper : ∀ i x, x ∈ upper i ↔ iX x = i

variable {f : Fin m → ℝ × ℝ → F} {B : P → Fin m' → SimpleClosedCurve (𝓡 2) F} {U : Set P}
  {c : Fin m → ℝ} {u : Fin m' → ℝ} {K : Type}

namespace StableBlocks

variable (S : StableBlocks f B U c u K)

/-- The angle of the upper curve of the block `k` in the band. -/
noncomputable def angle (p : P) (k : K) (t : ℝ) : ℝ :=
  bandAngle (f (S.lower k)) (c (S.lower k)) (B p (S.upper k) t)

/-- The height of the upper curve of the block `k` in the band. -/
noncomputable def height (p : P) (k : K) (t : ℝ) : ℝ :=
  bandHeight (f (S.lower k)) (B p (S.upper k) t)

/-- The upper curve of the block `k` runs against the lower one. -/
def IsOpposite (k : K) : Prop :=
  ∀ p ∈ U, ∀ t ∈ Icc (S.left k) (S.right k), deriv (S.angle p k) t < 0

variable {S} {p : P} {lower : Fin m → List X} {upper : Fin m' → List X} {s t : X → ℝ}
  {jX : X → Fin m} {iX : X → Fin m'}

/-- Every point of the code lies in a block. -/
theorem exists_block (hf : ∀ j, IsAnnularBand (𝓡 2) (f j)) (hp : p ∈ U)
    (hC : IsCurveCode (fun j => (hf j).parallel 0) (B p) c u lower upper s t jX iX) (x : X) :
    ∃ k, S.upper k = iX x ∧ S.lower k = jX x ∧ t x ∈ Ioo (S.left k) (S.right k) ∧
      S.angle p k (t x) = s x ∧ S.height p k (t x) = 0 := by
  obtain ⟨k, hi, hj, z, hz⟩ := S.cover p hp _ _ _ _ (hC.eq_point x)
  have hl := S.lt_left k
  have hr := S.right_lt k
  rw [hi] at hl hr
  have hx := hC.upper_mem x
  have h₁ : (-1 : ℝ) < z := by linarith [hz.1, hx.2]
  have h₂ : (z : ℝ) < 1 := by linarith [hz.2, hx.1]
  have h₃ : -1 < z := by exact_mod_cast h₁
  have h₄ : z < 1 := by exact_mod_cast h₂
  obtain rfl : z = 0 := by omega
  rw [Int.cast_zero, add_zero] at hz
  have hpt := hC.eq_point x
  refine ⟨k, hi, hj, hz, ?_, ?_⟩
  · rw [angle, hi, hj, hpt]
    exact (bandAngle_apply (hf _) _ _).trans
      ((toIcoMod_eq_self one_pos).2 (Ioo_subset_Ico_self (hC.lower_mem x)))
  · rw [height, hi, hj, hpt]
    exact (hf _).bandHeight_apply _

/-- A point lies in one block. -/
theorem eq_of_mem {k k' : K} {v : ℝ} (h : S.upper k = S.upper k')
    (hk : v ∈ Icc (S.left k) (S.right k)) (hk' : v ∈ Icc (S.left k') (S.right k')) : k = k' := by
  by_contra hne
  rcases S.upper_sep k k' h hne with h' | h' <;> linarith [hk.1, hk.2, hk'.1, hk'.2]

/-- The zeros of the height in a block are points of the code. -/
theorem exists_name (hf : ∀ j, IsAnnularBand (𝓡 2) (f j)) (hp : p ∈ U)
    (hC : IsCurveCode (fun j => (hf j).parallel 0) (B p) c u lower upper s t jX iX) {k : K} {v : ℝ}
    (hv : v ∈ Icc (S.left k) (S.right k)) (h0 : S.height p k v = 0) :
    ∃ x, iX x = S.upper k ∧ t x = v := by
  have hpt : B p (S.upper k) v = (hf (S.lower k)).parallel 0 (S.angle p k v) := by
    have := apply_bandAngle_bandHeight (hf (S.lower k)) (c (S.lower k)) (S.mem p hp k v hv).1
    rw [show bandHeight _ _ = 0 from h0] at this
    exact this.symm
  obtain ⟨x, hxi, hx⟩ := hC.complete _ _ _ _ hpt
  obtain ⟨z, hz⟩ := (B p (S.upper k)).injective_mod _ _ hx
  have hm := hC.upper_mem x
  rw [hxi] at hm
  have hl := S.lt_left k
  have hr := S.right_lt k
  have h₁ : (-1 : ℝ) < z := by linarith [hv.1, hm.2]
  have h₂ : (z : ℝ) < 1 := by linarith [hv.2, hm.1]
  have h₃ : -1 < z := by exact_mod_cast h₁
  have h₄ : z < 1 := by exact_mod_cast h₂
  obtain rfl : z = 0 := by omega
  exact ⟨x, hxi, by rw [hz, Int.cast_zero, add_zero]⟩

/-- In a block in which the upper curve does not run against the lower one the places on the two
curves are in the same order. -/
theorem angle_lt_angle (hp : p ∈ U) {k : K} (hk : ¬S.IsOpposite k) {v w : ℝ}
    (hv : v ∈ Icc (S.left k) (S.right k)) (hw : w ∈ Icc (S.left k) (S.right k)) (hvw : v < w)
    (hv0 : S.height p k v = 0) (hw0 : S.height p k w = 0) : S.angle p k v < S.angle p k w := by
  rcases S.deriv_ne_zero k with h | h | h
  · refine strictMonoOn_of_deriv_pos (convex_Icc _ _) (fun t ht => ?_) (fun t ht => ?_) hv hw hvw
    · exact (differentiableAt_of_deriv_ne_zero (h p hp t ht).ne').continuousAt.continuousWithinAt
    · exact h p hp t (interior_subset ht)
  · exact absurd h hk
  · exact absurd (injOn_of_deriv_ne_zero (h p hp) hv hw (hv0.trans hw0.symm)) hvw.ne

/-- In a block in which the upper curve runs against the lower one the places on the two curves are
in opposite orders. -/
theorem angle_lt_angle' (hp : p ∈ U) {k : K} (hk : S.IsOpposite k) {v w : ℝ}
    (hv : v ∈ Icc (S.left k) (S.right k)) (hw : w ∈ Icc (S.left k) (S.right k)) (hvw : v < w) :
    S.angle p k w < S.angle p k v := by
  refine strictAntiOn_of_deriv_neg (convex_Icc _ _) (fun t ht => ?_) (fun t ht => ?_) hv hw hvw
  · exact (differentiableAt_of_deriv_ne_zero (hk p hp t ht).ne).continuousAt.continuousWithinAt
  · exact hk p hp t (interior_subset ht)

open Classical in
/-- **The lists of a code are put together from the blocks.** -/
theorem exists_word (hf : ∀ j, IsAnnularBand (𝓡 2) (f j)) (hp : p ∈ U)
    (hC : IsCurveCode (fun j => (hf j).parallel 0) (B p) c u lower upper s t jX iX)
    {τ : Fin m → List K} {σ : Fin m' → List K} (hτ : ∀ j, (τ j).Nodup)
    (hτm : ∀ j k, k ∈ τ j ↔ S.lower k = j) (hτs : ∀ j, (τ j).Pairwise fun k l => S.low k ≤ S.low l)
    (hσ : ∀ i, (σ i).Nodup) (hσm : ∀ i k, k ∈ σ i ↔ S.upper k = i)
    (hσs : ∀ i, (σ i).Pairwise fun k l => S.left k ≤ S.left l) :
    ∃ w : K → List X, IsBlockSystem τ σ w ∧ (∀ i, upper i = (σ i).flatMap w) ∧
      (∀ j, lower j = (τ j).flatMap fun k => direct (decide (S.IsOpposite k)) (w k)) ∧
      (∀ k, (w k).Pairwise fun x y => t x < t y) ∧
      ∀ k x, x ∈ w k ↔ iX x = S.upper k ∧ t x ∈ Ioo (S.left k) (S.right k) := by
  choose blk hbu hbl hbt hba hbh using exists_block (S := S) hf hp hC
  have hblk : ∀ {k x}, S.upper k = iX x → t x ∈ Ioo (S.left k) (S.right k) → blk x = k :=
    fun {k x} h h' => eq_of_mem ((hbu x).trans h.symm) (Ioo_subset_Icc_self (hbt x))
      (Ioo_subset_Icc_self h')
  let w : K → List X := fun k => (upper (S.upper k)).filter fun x => decide (blk x = k)
  have hw : ∀ {k x}, x ∈ w k ↔ blk x = k := fun {k x} => by
    rw [List.mem_filter, hC.mem_upper, decide_eq_true_eq]
    exact ⟨fun h => h.2, fun h => ⟨h ▸ (hbu x).symm, h⟩⟩
  have hws : ∀ k, (w k).Pairwise fun x y => t x < t y := fun k => (hC.pairwise_upper _).filter _
  refine ⟨w, ⟨hτ, hσ, fun k => ?_, fun k => ?_, fun k => ?_, fun k l hkl x hx hx' => ?_⟩,
    fun i => ?_, fun j => ?_, hws, fun k x => ?_⟩
  · exact ⟨_, (hτm _ _).2 rfl, fun j hj => ((hτm _ _).1 hj).symm⟩
  · exact ⟨_, (hσm _ _).2 rfl, fun i hi => ((hσm _ _).1 hi).symm⟩
  · exact (hws k).imp fun h h' => h.ne (congrArg t h')
  · exact hkl ((hw.1 hx).symm.trans (hw.1 hx'))
  · -- an upper curve
    refine eq_of_pairwise_lt (hC.pairwise_upper i) (List.pairwise_flatMap.2 ⟨fun k _ => hws k, ?_⟩)
      fun x => ?_
    · refine ((hσs i).and (hσ i)).imp_of_mem fun {k l} hk hl hkl x hx y hy => ?_
      have hx' := hbt x
      have hy' := hbt y
      rw [hw.1 hx] at hx'
      rw [hw.1 hy] at hy'
      rcases S.upper_sep k l (((hσm _ _).1 hk).trans ((hσm _ _).1 hl).symm) hkl.2 with h | h
      · linarith [hx'.2, hy'.1]
      · linarith [hkl.1, S.left_lt_right l]
    · rw [hC.mem_upper, List.mem_flatMap]
      refine ⟨fun h => ⟨blk x, (hσm _ _).2 ((hbu x).trans h), hw.2 rfl⟩, ?_⟩
      rintro ⟨k, hk, hx⟩
      rw [← (hσm _ _).1 hk, ← hw.1 hx, hbu]
  · -- a lower curve
    have hmem : ∀ {k x}, x ∈ w k → t x ∈ Icc (S.left k) (S.right k) ∧ S.angle p k (t x) = s x ∧
        S.height p k (t x) = 0 ∧ s x ∈ Ioo (S.low k) (S.high k) := fun {k x} hx => by
      obtain rfl := hw.1 hx
      have h := Ioo_subset_Icc_self (hbt x)
      exact ⟨h, hba x, hbh x, hba x ▸ (S.mem p hp _ _ h).2⟩
    refine eq_of_pairwise_lt (hC.pairwise_lower j) (List.pairwise_flatMap.2 ⟨fun k _ => ?_, ?_⟩)
      fun x => ?_
    · by_cases hk : S.IsOpposite k
      · simp only [hk, decide_true, direct, if_true, List.pairwise_reverse]
        refine (hws k).imp_of_mem fun {x y} hx hy hxy => ?_
        rw [← (hmem hx).2.1, ← (hmem hy).2.1]
        exact angle_lt_angle' hp hk (hmem hx).1 (hmem hy).1 hxy
      · simp only [hk, decide_false, direct, Bool.false_eq_true, if_false]
        refine (hws k).imp_of_mem fun {x y} hx hy hxy => ?_
        rw [← (hmem hx).2.1, ← (hmem hy).2.1]
        exact angle_lt_angle hp hk (hmem hx).1 (hmem hy).1 hxy (hmem hx).2.2.1 (hmem hy).2.2.1
    · refine ((hτs j).and (hτ j)).imp_of_mem fun {k l} hk hl hkl x hx y hy => ?_
      have hx' := (hmem (mem_direct.1 hx)).2.2.2
      have hy' := (hmem (mem_direct.1 hy)).2.2.2
      rcases S.lower_sep k l (((hτm _ _).1 hk).trans ((hτm _ _).1 hl).symm) hkl.2 with h | h
      · linarith [hx'.2, hy'.1]
      · linarith [hkl.1, hy'.1, hy'.2]
    · rw [hC.mem_lower, List.mem_flatMap]
      refine ⟨fun h => ⟨blk x, (hτm _ _).2 ((hbl x).trans h), mem_direct.2 (hw.2 rfl)⟩, ?_⟩
      rintro ⟨k, hk, hx⟩
      rw [← (hτm _ _).1 hk, ← hw.1 (mem_direct.1 hx), hbl]
  · rw [hw]
    refine ⟨?_, fun h => hblk h.1.symm h.2⟩
    rintro rfl
    exact ⟨(hbu x).symm, hbt x⟩

/-- Labels which belong to the blocks: `lab k b` is the exponent of the antipode at a point of the
block `k`, at which the upper curve rises above the lower one if `b` is true and falls below it
otherwise. Neighbours in a block bound digons. -/
structure IsBlockLabel (S : StableBlocks f B U c u K) (lab : K → Bool → ℤ) : Prop where
  isDigonPair : ∀ k, (∀ p ∈ U, ∀ t ∈ Icc (S.left k) (S.right k), 0 < deriv (S.angle p k) t) →
    IsDigonPair (lab k) 0 false true false
  isDigonPair_of_isOpposite : ∀ k, S.IsOpposite k → IsDigonPair (lab k) 0 true true false

/-- The labels of the odd part of a block are read off at the ends of the block. -/
theorem map_oddPart [IsManifold (𝓡 2) ∞ F] (hf : ∀ j, IsAnnularBand (𝓡 2) (f j)) (hp : p ∈ U)
    (hC : IsCurveCode (fun j => (hf j).parallel 0) (B p) c u lower upper s t jX iX)
    (htr : ∀ i j, ((hf j).parallel 0).IsTransverse (B p i)) {k : K} {w : List X}
    (hws : w.Pairwise fun x y => t x < t y)
    (hw : ∀ x, x ∈ w ↔ iX x = S.upper k ∧ t x ∈ Ioo (S.left k) (S.right k))
    {lab : Bool → ℤ} {e : ℤ} {a d : X → ℤ}
    (ha : ∀ x ∈ w, a x = lab (decide (0 < deriv (S.height p k) (t x))) ∧ d x = e) :
    w.IsChain (fun x y => ¬(0 < deriv (S.height p k) (t x) ↔ 0 < deriv (S.height p k) (t y))) ∧
      (oddPart w).map (fun x => (a x, d x)) =
        if signOf (S.height p k (S.right k)) - signOf (S.height p k (S.left k)) = 0 then [] else
          [(lab (decide (0 < signOf (S.height p k (S.right k)) -
            signOf (S.height p k (S.left k)))), e)] := by
  classical
  have h0 : ∀ x ∈ w, S.height p k (t x) = 0 := fun x hx => by
    obtain ⟨hxi, hxt⟩ := (hw x).1 hx
    obtain ⟨k', hu, -, ht, -, hh⟩ := exists_block (S := S) hf hp hC x
    rwa [eq_of_mem (hu.trans hxi) (Ioo_subset_Icc_self ht) (Ioo_subset_Icc_self hxt)] at hh
  have hne : ∀ v ∈ Icc (S.left k) (S.right k), S.height p k v = 0 → deriv (S.height p k) v ≠ 0 :=
    fun v hv hv0 => ((hf _).isTransverse_parallel_iff _ 0).1 (htr _ _) v (S.mem p hp k v hv).1 hv0
  have hcont : ContinuousOn (S.height p k) (Icc (S.left k) (S.right k)) := fun v hv =>
    ((hf _).contDiffAt_height_comp _ (S.mem p hp k v hv).1).continuousAt.continuousWithinAt
  have hends := S.height_ne_zero p hp k
  have hname : ∀ v ∈ Icc (S.left k) (S.right k), S.height p k v = 0 → ∃ x ∈ w, t x = v := by
    intro v hv hv0
    obtain ⟨x, hxi, rfl⟩ := exists_name hf hp hC hv hv0
    refine ⟨x, (hw x).2 ⟨hxi, hv.1.lt_of_ne fun h => hends.1 ?_, hv.2.lt_of_ne fun h => hends.2 ?_⟩,
      rfl⟩
    · rw [h]; exact hv0
    · rw [← h]; exact hv0
  have hI : ∀ x ∈ w, t x ∈ Icc (S.left k) (S.right k) := fun x hx =>
    Ioo_subset_Icc_self ((hw x).1 hx).2
  have hchain : w.IsChain fun x y =>
      ¬(0 < deriv (S.height p k) (t x) ↔ 0 < deriv (S.height p k) (t y)) := by
    refine (isChain_of_pairwise_lt hws).imp_of_mem_imp fun x y hx hy hxy => ?_
    refine not_deriv_pos_iff_of_consecutive hxy.1
      (hcont.mono (Icc_subset_Icc (hI x hx).1 (hI y hy).2)) (h0 x hx) (h0 y hy)
      (hne _ (hI x hx) (h0 x hx)) (hne _ (hI y hy) (h0 y hy)) fun v hv hv0 => ?_
    obtain ⟨z, hz, rfl⟩ := hname v ⟨(hI x hx).1.trans hv.1.le, hv.2.le.trans (hI y hy).2⟩ hv0
    exact hxy.2 z hz hv
  refine ⟨hchain, ?_⟩
  have hsum := two_mul_sum_signOf_deriv (g := S.height p k) (w.map t).toFinset
    (S.left_lt_right k).le hcont (fun v => by
      rw [List.mem_toFinset, List.mem_map]
      exact ⟨fun ⟨x, hx, hxv⟩ => hxv ▸ ⟨hI x hx, h0 x hx⟩, fun hv => hname v hv.1 hv.2⟩)
    hends.1 hends.2 fun v hv => by
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hv)
      exact hne _ (hI x hx) (h0 x hx)
  rw [List.sum_toFinset _ (List.pairwise_map.2 (hws.imp ne_of_lt)), List.map_map,
    ← sum_map_oddPart (hchain.imp fun x y hxy => by
      simp only [comp_apply, signOf]
      split_ifs <;> first | rfl | (exfalso; tauto))] at hsum
  change 2 * _ = signOf (S.height p k (S.right k)) - signOf (S.height p k (S.left k)) at hsum
  rw [← hsum]
  rcases oddPart_eq w with h | ⟨x, h⟩
  · simp [h]
  · have hx : x ∈ w := (oddPart_sublist w).subset (h ▸ List.mem_singleton_self x)
    rw [h, List.map_singleton, List.map_singleton, List.sum_singleton, comp_apply, signOf,
      (ha x hx).1, (ha x hx).2]
    by_cases h' : 0 < deriv (S.height p k) (t x) <;> simp [h']

/-- Neighbours in a block bound digons. -/
theorem isChain_isDigonPair [IsManifold (𝓡 2) ∞ F] (hf : ∀ j, IsAnnularBand (𝓡 2) (f j))
    (hp : p ∈ U) (hC : IsCurveCode (fun j => (hf j).parallel 0) (B p) c u lower upper s t jX iX)
    {k : K} {w : List X} (hw : ∀ x, x ∈ w ↔ iX x = S.upper k ∧ t x ∈ Ioo (S.left k) (S.right k))
    {lab : K → Bool → ℤ} (hlab : S.IsBlockLabel lab) {e : ℤ} {a d : X → ℤ}
    (ha : ∀ x ∈ w, a x = lab k (decide (0 < deriv (S.height p k) (t x))) ∧ d x = e)
    (hc : w.IsChain fun x y =>
      ¬(0 < deriv (S.height p k) (t x) ↔ 0 < deriv (S.height p k) (t y))) {r : Bool}
    (hr : r = true ↔ S.IsOpposite k) : w.IsChain (IsDigonPair a d r) := by
  refine hc.imp_of_mem_imp fun x y hx hy hxy => ⟨(ha x hx).2.trans (ha y hy).2.symm, ?_⟩
  have key : IsDigonPair (lab k) 0 r true false := by
    by_cases h : S.IsOpposite k
    · rw [hr.2 h]
      exact hlab.isDigonPair_of_isOpposite k h
    · rw [Bool.eq_false_iff.2 fun h' => h (hr.1 h')]
      rcases S.deriv_ne_zero k with h' | h' | h'
      · exact hlab.isDigonPair k h'
      · exact absurd h' h
      · have h0 : ∀ x ∈ w, S.height p k (t x) = 0 := fun x hx => by
          obtain ⟨hxi, hxt⟩ := (hw x).1 hx
          obtain ⟨k', hu, -, ht, -, hh⟩ := exists_block (S := S) hf hp hC x
          rwa [eq_of_mem (hu.trans hxi) (Ioo_subset_Icc_self ht) (Ioo_subset_Icc_self hxt)] at hh
        rw [injOn_of_deriv_ne_zero (h' p hp) (Ioo_subset_Icc_self ((hw x).1 hx).2)
          (Ioo_subset_Icc_self ((hw y).1 hy).2) ((h0 x hx).trans (h0 y hy).symm)] at hxy
        exact absurd Iff.rfl hxy
  rw [(ha x hx).1, (ha y hy).1]
  have h' := key.2
  by_cases h₁ : 0 < deriv (S.height p k) (t x) <;> by_cases h₂ : 0 < deriv (S.height p k) (t y)
  · exact absurd (iff_of_true h₁ h₂) hxy
  · simpa only [h₁, h₂, decide_true, decide_false] using h'
  · simp only [h₁, h₂, decide_true, decide_false]
    cases r
    · simpa using h'.symm
    · simpa using h'.symm
  · exact absurd (iff_of_false h₁ h₂) hxy

end StableBlocks

open CategoryTheory MonoidalCategory Kuperberg in
/-- **The contraction is constant along stable blocks.** Two members of a family of upper curves,
transverse to the lower curves, have one contraction, if the exponents of the antipode at the
common points are labels of the blocks and the exponents of the tilt depend on the block alone. -/
theorem contraction_eq_of_isBlockLabel [IsManifold (𝓡 2) ∞ F] [Finite K] {C : Type*} [Category C]
    [MonoidalCategory C] [SymmetricCategory C] [Preadditive C] {H L : C} [HopfObj H]
    (I : TypedIntegrals H L) (S : StableBlocks f B U c u K) (hf : ∀ j, IsAnnularBand (𝓡 2) (f j))
    {lab : K → Bool → ℤ} (hlab : S.IsBlockLabel lab) (tilt : K → ℤ) (el : Fin m → ℤ)
    (mu : Fin m' → ℤ) {p p' : P} (hp : p ∈ U) (hp' : p' ∈ U)
    (htr : ∀ i j, ((hf j).parallel 0).IsTransverse (B p i))
    (htr' : ∀ i j, ((hf j).parallel 0).IsTransverse (B p' i))
    {X X' : Type} [DecidableEq X] [DecidableEq X']
    {lower : Fin m → List X} {upper : Fin m' → List X} {s t : X → ℝ} {jX : X → Fin m}
    {iX : X → Fin m'} {a d : X → ℤ}
    (hC : IsCurveCode (fun j => (hf j).parallel 0) (B p) c u lower upper s t jX iX)
    (ha : ∀ k x, iX x = S.upper k → t x ∈ Ioo (S.left k) (S.right k) →
      a x = lab k (decide (0 < deriv (S.height p k) (t x))) ∧ d x = tilt k)
    {lower' : Fin m → List X'} {upper' : Fin m' → List X'} {s' t' : X' → ℝ} {jX' : X' → Fin m}
    {iX' : X' → Fin m'} {a' d' : X' → ℤ}
    (hC' : IsCurveCode (fun j => (hf j).parallel 0) (B p') c u lower' upper' s' t' jX' iX')
    (ha' : ∀ k x, iX' x = S.upper k → t' x ∈ Ioo (S.left k) (S.right k) →
      a' x = lab k (decide (0 < deriv (S.height p' k) (t' x))) ∧ d' x = tilt k) :
    AdditionalLemmas.Hennings.contraction I (List.ofFn fun j => (el j, lower j))
        (List.ofFn fun i => (mu i, upper i)) a d =
      AdditionalLemmas.Hennings.contraction I (List.ofFn fun j => (el j, lower' j))
        (List.ofFn fun i => (mu i, upper' i)) a' d' := by
  classical
  choose τ hτ hτm hτs using fun j => exists_pairwise_le S.low fun k => S.lower k = j
  choose σ hσ hσm hσs using fun i => exists_pairwise_le S.left fun k => S.upper k = i
  obtain ⟨w, hw, hwu, hwl, hws, hwm⟩ := StableBlocks.exists_word hf hp hC hτ hτm hτs hσ hσm hσs
  obtain ⟨w', hw', hwu', hwl', hws', hwm'⟩ :=
    StableBlocks.exists_word hf hp' hC' hτ hτm hτs hσ hσm hσs
  have h₁ := fun k => StableBlocks.map_oddPart (S := S) hf hp hC htr (hws k) (hwm k)
    fun x hx => ha k x ((hwm k x).1 hx).1 ((hwm k x).1 hx).2
  have h₁' := fun k => StableBlocks.map_oddPart (S := S) hf hp' hC' htr' (hws' k) (hwm' k)
    fun x hx => ha' k x ((hwm' k x).1 hx).1 ((hwm' k x).1 hx).2
  simp only [hwu, hwl, hwu', hwl']
  refine AdditionalLemmas.Hennings.blockContraction_eq (P := I) (r := fun k => decide (S.IsOpposite k))
    hw hw' (fun k => ?_) (fun k => ?_) fun k => ?_
  · exact StableBlocks.isChain_isDigonPair hf hp hC (hwm k) hlab
      (fun x hx => ha k x ((hwm k x).1 hx).1 ((hwm k x).1 hx).2) (h₁ k).1 decide_eq_true_iff
  · exact StableBlocks.isChain_isDigonPair hf hp' hC' (hwm' k) hlab
      (fun x hx => ha' k x ((hwm' k x).1 hx).1 ((hwm' k x).1 hx).2) (h₁' k).1 decide_eq_true_iff
  · have h := S.signOf_eq p hp p' hp' k
    rw [(h₁ k).2, (h₁' k).2, show signOf (S.height p k (S.left k)) = _ from h.1,
      show signOf (S.height p k (S.right k)) = _ from h.2]
    rfl

end FurtherProofs.KuperbergFramed
