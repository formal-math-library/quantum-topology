/-
Two linked circles joined by a segment, as a web.
-/
import Canon.Lemmas.InstantonFloer.Webs.CircleWeb

/-!
# The linked handcuffs

The unit circle about `(0, 1/2, 0)` in the plane `z = 0` and the unit circle about `(0, -1/2, 0)`
in the plane `x = 0` link once. With the segment of the second axis between `(0, ±1/2, 0)` they
make a web with two vertices, connected, which the open segment disconnects.

## Main results

* `GaugeAnalysis.WebGraph.LinkedBridge.handcuff`: the web.
* `GaugeAnalysis.WebGraph.LinkedBridge.isPreconnected_handcuff`: it is connected.
* `GaugeAnalysis.WebGraph.LinkedBridge.strutEdge_points`: the segment is one edge.
* `GaugeAnalysis.WebGraph.LinkedBridge.not_isPreconnected_sdiff_strutEdge`: it is a bridge.
-/

open scoped ContDiff
open Set InstantonWeb InstantonWeb.FoamSphere InstantonWeb.CircleWeb

noncomputable section

namespace GaugeAnalysis.WebGraph.LinkedBridge

/-- The turn that exchanges the first and last coordinates and reverses the middle one. -/
def swap : Space ≃ₜ Space where
  toFun x := vec (x 2) (-x 1) (x 0)
  invFun x := vec (x 2) (-x 1) (x 0)
  left_inv x := space_ext (by simp) (by simp) (by simp)
  right_inv x := space_ext (by simp) (by simp) (by simp)
  continuous_toFun := (contDiffOn_univ.1 (contDiffOn_vec (contDiff_coord 2).contDiffOn
    (contDiff_coord 1).neg.contDiffOn (contDiff_coord 0).contDiffOn)).continuous
  continuous_invFun := (contDiffOn_univ.1 (contDiffOn_vec (contDiff_coord 2).contDiffOn
    (contDiff_coord 1).neg.contDiffOn (contDiff_coord 0).contDiffOn)).continuous

/-- The turn in coordinates. -/
theorem swap_apply (x : Space) : swap x = vec (x 2) (-x 1) (x 0) := rfl

/-- The turn is smooth in both directions. -/
theorem contDiff_swap : ContDiff ℝ ∞ swap ∧ ContDiff ℝ ∞ swap.symm :=
  ⟨contDiffOn_univ.1 (contDiffOn_vec (contDiff_coord 2).contDiffOn
    (contDiff_coord 1).neg.contDiffOn (contDiff_coord 0).contDiffOn),
  contDiffOn_univ.1 (contDiffOn_vec (contDiff_coord 2).contDiffOn
    (contDiff_coord 1).neg.contDiffOn (contDiff_coord 0).contDiffOn)⟩

/-- The unit circle about `(0, 1/2, 0)` in the plane `z = 0`. -/
def ringA : Set Space := {x | x 2 = 0 ∧ x 0 ^ 2 + (x 1 - 1 / 2) ^ 2 = 1}

/-- The unit circle about `(0, -1/2, 0)` in the plane `x = 0`. -/
def ringB : Set Space := {x | x 0 = 0 ∧ x 2 ^ 2 + (x 1 + 1 / 2) ^ 2 = 1}

/-- The segment from `(0, -1/2, 0)` to `(0, 1/2, 0)`. -/
def strut : Set Space := {x | x 0 = 0 ∧ x 2 = 0 ∧ -(1 / 2) ≤ x 1 ∧ x 1 ≤ 1 / 2}

/-- The points of the linked handcuffs. -/
def handcuffSet : Set Space := ringA ∪ ringB ∪ strut

/-- The turn carries the second circle to the first. -/
theorem swap_preimage_ringA : swap ⁻¹' ringA = ringB := by
  ext x
  simp only [mem_preimage, swap_apply, ringA, ringB, mem_ofPred_eq, vec_zero, vec_one, vec_two]
  refine and_congr_right fun _ => ?_
  rw [show (-x 1 - 1 / 2) ^ 2 = (x 1 + 1 / 2) ^ 2 by ring]

/-- The turn carries the first circle to the second. -/
theorem swap_preimage_ringB : swap ⁻¹' ringB = ringA := by
  rw [← swap_preimage_ringA, ← preimage_comp]
  convert preimage_id
  funext x
  exact swap.left_inv x

/-- The turn keeps the segment. -/
theorem swap_preimage_strut : swap ⁻¹' strut = strut := by
  ext x
  simp only [mem_preimage, swap_apply, strut, mem_ofPred_eq, vec_zero, vec_one, vec_two]
  constructor <;> rintro ⟨h0, h2, h, h'⟩ <;> exact ⟨h2, h0, by linarith, by linarith⟩

/-- The turn keeps the handcuffs. -/
theorem swap_preimage_handcuffSet : swap ⁻¹' handcuffSet = handcuffSet := by
  rw [handcuffSet, preimage_union, preimage_union, swap_preimage_ringA, swap_preimage_ringB,
    swap_preimage_strut, union_comm ringB]

/-- The square of the norm in coordinates. -/
theorem norm_sq_eq (x : Space) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp

/-- The first circle is closed. -/
theorem isClosed_ringA : IsClosed ringA :=
  (isClosed_eq (contDiff_coord 2).continuous continuous_const).inter (isClosed_eq
    (((contDiff_coord 0).continuous.pow 2).add
      (((contDiff_coord 1).continuous.sub continuous_const).pow 2)) continuous_const)

/-- The second circle is closed. -/
theorem isClosed_ringB : IsClosed ringB :=
  swap_preimage_ringA ▸ isClosed_ringA.preimage swap.continuous

/-- The segment is closed. -/
theorem isClosed_strut : IsClosed strut :=
  (isClosed_eq (contDiff_coord 0).continuous continuous_const).inter
    ((isClosed_eq (contDiff_coord 2).continuous continuous_const).inter
      ((isClosed_le continuous_const (contDiff_coord 1).continuous).inter
        (isClosed_le (contDiff_coord 1).continuous continuous_const)))

/-- The two circles are disjoint. -/
theorem disjoint_ringA_ringB : Disjoint ringA ringB := by
  rw [Set.disjoint_left]
  rintro x ⟨h2, hA⟩ ⟨h0, hB⟩
  rw [h0] at hA
  rw [h2] at hB
  nlinarith

/-- On the second axis the first circle meets the segment at its lower end only. -/
theorem eq_of_mem_ringA_of_mem_strut {x : Space} (hA : x ∈ ringA) (hs : x ∈ strut) :
    x = vec 0 (-(1 / 2)) 0 := by
  obtain ⟨h2, hA⟩ := hA
  obtain ⟨h0, -, hl, hr⟩ := hs
  refine space_ext (by simpa using h0) ?_ (by simpa using h2)
  rw [h0] at hA
  simp only [vec_one]
  nlinarith

/-- On the first circle the norm is at least one half, with equality at the lower vertex only. -/
theorem norm_of_mem_ringA {x : Space} (hA : x ∈ ringA) :
    1 / 2 ≤ ‖x‖ ∧ (‖x‖ = 1 / 2 → x = vec 0 (-(1 / 2)) 0) := by
  obtain ⟨h2, hA⟩ := hA
  have h := norm_sq_eq x
  rw [h2] at h
  have hy : -(1 / 2) ≤ x 1 := by nlinarith [sq_nonneg (x 0)]
  refine ⟨by nlinarith [norm_nonneg x], fun hx => ?_⟩
  rw [hx] at h
  have h1 : x 1 = -(1 / 2) := by nlinarith
  have h0 : x 0 = 0 := by nlinarith
  exact space_ext (by simpa using h0) (by simpa using h1) (by simpa using h2)

/-- The turn keeps the norm. -/
theorem norm_swap (x : Space) : ‖swap x‖ = ‖x‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  rw [norm_sq_eq, norm_sq_eq, swap_apply]
  simp only [vec_zero, vec_one, vec_two]
  ring

/-- The turn carries the upper vertex to the lower one. -/
theorem swap_lower : swap (vec 0 (1 / 2) 0) = vec 0 (-(1 / 2)) 0 := by simp [swap_apply]

/-- On the second circle the norm is at least one half, with equality at the upper vertex only. -/
theorem norm_of_mem_ringB {x : Space} (hB : x ∈ ringB) :
    1 / 2 ≤ ‖x‖ ∧ (‖x‖ = 1 / 2 → x = vec 0 (1 / 2) 0) := by
  rw [← swap_preimage_ringA] at hB
  obtain ⟨h, h'⟩ := norm_of_mem_ringA hB
  rw [norm_swap] at h h'
  exact ⟨h, fun hx => swap.injective ((h' hx).trans swap_lower.symm)⟩

/-- A point of the handcuffs within distance one half of the origin lies on the open segment. -/
theorem mem_strut_of_norm_lt {x : Space} (hx : x ∈ handcuffSet) (h : ‖x‖ < 1 / 2) : x ∈ strut :=
  (hx.resolve_left fun h' => h'.elim (fun hA => (norm_of_mem_ringA hA).1.not_gt h)
    fun hB => (norm_of_mem_ringB hB).1.not_gt h)

/-- A local model of a set is one of any set equal to it near the point. -/
theorem hasLocalModel_congr {X Y S W : Set Space} {p : Space} (h : HasLocalModel Y p S)
    (hW : IsOpen W) (hp : p ∈ W) (hXY : ∀ x ∈ W, x ∈ X ↔ x ∈ Y) : HasLocalModel X p S := by
  obtain ⟨φ, hpφ, h0, hs, hs', hm⟩ := h
  exact ⟨φ.restrOpen W hW, ⟨hpφ, hp⟩, h0, hs.mono inter_subset_left, hs'.mono inter_subset_left,
    fun x hx => (hXY x hx.2).trans (hm x hx.1)⟩

/-- Off its vertex the first circle is a smooth edge of the handcuffs. -/
theorem hasLocalModel_ringA {p : Space} (hp : p ∈ ringA)
    (hv : p ≠ vec 0 (-(1 / 2)) 0) : HasLocalModel handcuffSet p {x | x 1 = 0 ∧ x 2 = 0} := by
  let e : Space ≃ₜ Space := Homeomorph.addRight (-vec 0 (1 / 2) 0)
  have he : ringA = e ⁻¹' circleSet := by
    ext x
    simp [e, ringA, circleSet, sub_eq_add_neg]
  have hA : HasLocalModel ringA p {x | x 1 = 0 ∧ x 2 = 0} := by
    rw [he] at hp ⊢
    exact hasLocalModel_preimage e (contDiff_id.add contDiff_const)
      (contDiff_id.add contDiff_const) (hasLocalModel_circleSet hp)
  refine hasLocalModel_congr hA (isClosed_ringB.union isClosed_strut).isOpen_compl ?_ fun x hx =>
    ⟨fun h => h.elim (fun h' => h'.resolve_right fun hB => hx (Or.inl hB)) fun hs => absurd
      (Or.inr hs) hx, fun h => Or.inl (Or.inl h)⟩
  rintro (hB | hs)
  · exact disjoint_left.1 disjoint_ringA_ringB hp hB
  · exact hv (eq_of_mem_ringA_of_mem_strut hp hs)

/-- The open segment is a smooth edge of the handcuffs. -/
theorem hasLocalModel_strut {p : Space} (h0 : p 0 = 0) (h2 : p 2 = 0) (hp : |p 1| < 1 / 2) :
    HasLocalModel handcuffSet p {x | x 1 = 0 ∧ x 2 = 0} := by
  have hc : ∀ a : ℝ, ContDiff ℝ ∞ fun x : Space => vec (x 1 + a) (x 0) (x 2) := fun a =>
    contDiffOn_univ.1 (contDiffOn_vec ((contDiff_coord 1).add contDiff_const).contDiffOn
      (contDiff_coord 0).contDiffOn (contDiff_coord 2).contDiffOn)
  have hc' : ∀ a : ℝ, ContDiff ℝ ∞ fun x : Space => vec (x 1) (x 0 + a) (x 2) := fun a =>
    contDiffOn_univ.1 (contDiffOn_vec (contDiff_coord 1).contDiffOn
      ((contDiff_coord 0).add contDiff_const).contDiffOn (contDiff_coord 2).contDiffOn)
  let e : Space ≃ₜ Space :=
    { toFun := fun x => vec (x 1 + -p 1) (x 0) (x 2)
      invFun := fun x => vec (x 1) (x 0 + p 1) (x 2)
      left_inv := fun x => space_ext (by simp) (by simp) (by simp)
      right_inv := fun x => space_ext (by simp) (by simp) (by simp)
      continuous_toFun := (hc _).continuous
      continuous_invFun := (hc' _).continuous }
  refine ⟨e.toOpenPartialHomeomorph.restrOpen _
      (Metric.isOpen_ball (x := (0 : Space)) (ε := 1 / 2)),
    ⟨mem_univ _, ?_⟩, space_ext (by simp [e]) (by simp [e, h0]) (by simp [e, h2]),
    (hc _).contDiffOn, (hc' _).contDiffOn, fun x hx => ?_⟩
  · rw [mem_ball_zero_iff]
    refine lt_of_pow_lt_pow_left₀ 2 (by norm_num) ?_
    rw [norm_sq_eq, h0, h2]
    nlinarith [abs_nonneg (p 1), sq_abs (p 1)]
  · have hx' : ‖x‖ < 1 / 2 := mem_ball_zero_iff.1 hx.2
    change x ∈ handcuffSet ↔ x 0 = 0 ∧ x 2 = 0
    refine ⟨fun h => ⟨(mem_strut_of_norm_lt h hx').1, (mem_strut_of_norm_lt h hx').2.1⟩,
      fun ⟨a, b⟩ => Or.inr ⟨a, b, ?_⟩⟩
    have h := norm_sq_eq x
    rw [a, b] at h
    constructor <;> nlinarith [norm_nonneg x]

/-- The chart that straightens the first circle at its lower vertex. -/
def lowerChart : OpenPartialHomeomorph Space Space where
  toFun x := vec (x 0) (x 1 - 1 / 2 + Real.sqrt (1 - x 0 ^ 2)) (x 2)
  invFun y := vec (y 0) (y 1 + 1 / 2 - Real.sqrt (1 - y 0 ^ 2)) (y 2)
  source := {x | x 0 ^ 2 < 1}
  target := {y | y 0 ^ 2 < 1}
  map_source' x hx := by simpa using hx
  map_target' y hy := by simpa using hy
  left_inv' x _ := space_ext (by simp) (by simp; ring) (by simp)
  right_inv' y _ := space_ext (by simp) (by simp; ring) (by simp)
  open_source := isOpen_lt ((contDiff_coord 0).continuous.pow 2) continuous_const
  open_target := isOpen_lt ((contDiff_coord 0).continuous.pow 2) continuous_const
  continuousOn_toFun := (contDiffOn_vec (contDiff_coord 0).contDiffOn
    (((contDiff_coord 1).sub contDiff_const).contDiffOn.add
      ((contDiff_const.sub ((contDiff_coord 0).pow 2)).contDiffOn.sqrt fun x hx =>
        (sub_pos.2 hx).ne')) (contDiff_coord 2).contDiffOn).continuousOn
  continuousOn_invFun := (contDiffOn_vec (contDiff_coord 0).contDiffOn
    (((contDiff_coord 1).add contDiff_const).contDiffOn.sub
      ((contDiff_const.sub ((contDiff_coord 0).pow 2)).contDiffOn.sqrt fun x hx =>
        (sub_pos.2 hx).ne')) (contDiff_coord 2).contDiffOn).continuousOn

/-- At the lower vertex the handcuffs show three rays in a plane. -/
theorem hasLocalModel_lower : HasLocalModel handcuffSet (vec 0 (-(1 / 2)) 0)
    (rays ![vec 1 0 0, vec (-1) 0 0, vec 0 1 0]) := by
  have hW : IsOpen {x : Space | x 0 ^ 2 + (x 1 + 1 / 2) ^ 2 + x 2 ^ 2 < 1 / 4} :=
    isOpen_lt ((((contDiff_coord 0).continuous.pow 2).add
      (((contDiff_coord 1).continuous.add continuous_const).pow 2)).add
      ((contDiff_coord 2).continuous.pow 2)) continuous_const
  refine ⟨lowerChart.restrOpen _ hW, ⟨?_, ?_⟩,
    space_ext (by simp [lowerChart]) (by norm_num [lowerChart]) (by simp [lowerChart]),
    ?_, ?_, fun x hx => ?_⟩
  · simp [lowerChart]
  · norm_num
  · exact contDiffOn_vec (contDiff_coord 0).contDiffOn
      (((contDiff_coord 1).sub contDiff_const).contDiffOn.add
        ((contDiff_const.sub ((contDiff_coord 0).pow 2)).contDiffOn.sqrt fun y hy =>
          (sub_pos.2 hy.1).ne')) (contDiff_coord 2).contDiffOn
  · exact contDiffOn_vec (contDiff_coord 0).contDiffOn
      (((contDiff_coord 1).add contDiff_const).contDiffOn.sub
        ((contDiff_const.sub ((contDiff_coord 0).pow 2)).contDiffOn.sqrt fun y hy =>
          (sub_pos.2 hy.1).ne')) (contDiff_coord 2).contDiffOn
  · obtain ⟨hx1, hx⟩ := hx
    change x 0 ^ 2 + (x 1 + 1 / 2) ^ 2 + x 2 ^ 2 < 1 / 4 at hx
    have hy : x 1 < 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 2)]
    set s := Real.sqrt (1 - x 0 ^ 2) with hs
    have hsq : s ^ 2 = 1 - x 0 ^ 2 := Real.sq_sqrt (sub_pos.2 hx1).le
    have hA : x ∈ ringA ↔ x 1 - 1 / 2 + s = 0 ∧ x 2 = 0 := by
      refine ⟨fun ⟨h2, h⟩ => ⟨?_, h2⟩, fun ⟨h, h2⟩ => ⟨h2, ?_⟩⟩
      · have hsx : s = -(x 1 - 1 / 2) := by
          rw [hs, Real.sqrt_eq_iff_eq_sq (sub_pos.2 hx1).le (by linarith)]
          linear_combination -h
        linarith
      · linear_combination (x 1 - 1 / 2 - s) * h + hsq
    have hB : x ∉ ringB := fun ⟨h0, h⟩ => by rw [h0] at hx; nlinarith
    change x ∈ handcuffSet ↔ vec (x 0) (x 1 - 1 / 2 + s) (x 2) ∈ rays _
    simp only [handcuffSet, mem_union, hB, or_false]
    constructor
    · rintro (h | ⟨h0, h2, hl, -⟩)
      · obtain ⟨h1, h2⟩ := hA.1 h
        rcases le_total 0 (x 0) with hp | hn
        · exact ⟨0, x 0, hp, space_ext (by simp) (by simpa using h1) (by simpa using h2)⟩
        · exact ⟨1, -x 0, neg_nonneg.2 hn,
            space_ext (by simp) (by simpa using h1) (by simpa using h2)⟩
      · have hs1 : s = 1 := by rw [hs, h0]; simp
        exact ⟨2, x 1 + 1 / 2, by linarith,
          space_ext (by simpa using h0) (by simp [hs1]; ring) (by simpa using h2)⟩
    · rintro ⟨i, t, ht, h⟩
      have e0 := congrArg (fun y : Space => y 0) h
      have e1 := congrArg (fun y : Space => y 1) h
      have e2 := congrArg (fun y : Space => y 2) h
      fin_cases i <;> simp at e0 e1 e2
      · exact Or.inl (hA.2 ⟨by linarith, e2⟩)
      · exact Or.inl (hA.2 ⟨by linarith, e2⟩)
      · have hs1 : s = 1 := by rw [hs, e0]; simp
        exact Or.inr ⟨e0, e2, by linarith, by linarith⟩

/-- The lower vertex is planar. -/
theorem exists_rays_lower : ∃ d : Fin 3 → Space, (∀ i, d i ≠ 0) ∧
    (∀ i j, i ≠ j → ¬ SameRay ℝ (d i) (d j)) ∧ ¬ LinearIndependent ℝ d ∧
      HasLocalModel handcuffSet (vec 0 (-(1 / 2)) 0) (rays d) := by
  refine ⟨![vec 1 0 0, vec (-1) 0 0, vec 0 1 0], fun i h => ?_, fun i j hij h => ?_, fun h => ?_,
    hasLocalModel_lower⟩
  · have h0 := congrArg (fun y : Space => y 0) h
    have h1 := congrArg (fun y : Space => y 1) h
    fin_cases i <;> simp at h0 h1
  · obtain ⟨r, hr, e⟩ := h.exists_pos_left (fun h0 => by
      have a := congrArg (fun y : Space => y 0) h0
      have b := congrArg (fun y : Space => y 1) h0
      fin_cases i <;> simp at a b) (fun h0 => by
      have a := congrArg (fun y : Space => y 0) h0
      have b := congrArg (fun y : Space => y 1) h0
      fin_cases j <;> simp at a b)
    have e0 := congrArg (fun y : Space => y 0) e
    have e1 := congrArg (fun y : Space => y 1) e
    fin_cases i <;> fin_cases j <;> simp at hij e0 e1 <;> linarith
  · have hs := Fintype.linearIndependent_iff.1 h ![1, 1, 0] (by
      refine space_ext ?_ ?_ ?_ <;> simp [Fin.sum_univ_three]) 0
    simp at hs

/-- Two linked unit circles joined by a segment, as a web with two vertices. -/
def handcuff : Web where
  carrier := handcuffSet
  vertices := {vec 0 (-(1 / 2)) 0, vec 0 (1 / 2) 0}
  isCompact_carrier := by
    refine Metric.isCompact_of_isClosed_isBounded
      ((isClosed_ringA.union isClosed_ringB).union isClosed_strut)
      ((Metric.isBounded_closedBall (x := (0 : Space)) (r := 2)).subset fun x hx => ?_)
    rw [mem_closedBall_zero_iff]
    have h := norm_sq_eq x
    rcases hx with (⟨h2, hA⟩ | ⟨h0, hB⟩) | ⟨h0, h2, hl, hr⟩
    · rw [h2] at h
      nlinarith [norm_nonneg x, sq_nonneg (x 0), sq_nonneg (x 1 - 3 / 2), sq_nonneg (x 1 + 1)]
    · rw [h0] at h
      nlinarith [norm_nonneg x, sq_nonneg (x 2), sq_nonneg (x 1 + 3 / 2), sq_nonneg (x 1 - 1)]
    · rw [h0, h2] at h; nlinarith [norm_nonneg x]
  finite_vertices := (finite_singleton _).insert _
  vertices_subset := by
    rintro x (rfl | rfl) <;> exact Or.inr ⟨rfl, rfl, by norm_num, by norm_num⟩
  smooth_edge := by
    rintro p ⟨hp, hv⟩
    rcases hp with (hA | hB) | hs
    · exact hasLocalModel_ringA hA fun h => hv (Or.inl h)
    · rw [← swap_preimage_handcuffSet]
      exact hasLocalModel_preimage swap contDiff_swap.1 contDiff_swap.2
        (hasLocalModel_ringA (swap_preimage_ringA.ge hB) fun h =>
          hv (Or.inr (swap.injective (h.trans swap_lower.symm))))
    · obtain ⟨h0, h2, hl, hr⟩ := hs
      refine hasLocalModel_strut h0 h2 (abs_lt.2 ⟨hl.lt_of_ne fun h => hv (Or.inl ?_),
        hr.lt_of_ne fun h => hv (Or.inr ?_)⟩)
      · exact space_ext (by simpa using h0) (by simpa using h.symm) (by simpa using h2)
      · exact space_ext (by simpa using h0) (by simpa using h) (by simpa using h2)
  planar_vertex := by
    obtain ⟨d, hd, hr, hl, hm⟩ := exists_rays_lower
    rintro v (rfl | rfl)
    · exact ⟨d, hd, hr, hl, hm⟩
    · refine ⟨d, hd, hr, hl, ?_⟩
      rw [← swap_preimage_handcuffSet]
      exact hasLocalModel_preimage swap contDiff_swap.1 contDiff_swap.2 (swap_lower.symm ▸ hm)

/-- The origin is a point of an edge. -/
theorem origin_mem : (0 : Space) ∈ handcuff.carrier \ handcuff.vertices := by
  refine ⟨Or.inr ⟨by simp, by simp, by simp, by simp⟩, ?_⟩
  rintro (h | h) <;> simpa using congrArg (fun y : Space => y 1) h

/-- The edge through the origin: the segment without its ends. -/
def strutEdge : handcuff.Edge := ⟨_, mem_image_of_mem _ origin_mem⟩

/-- The open segment. -/
def openStrut : Set Space := {x | x 0 = 0 ∧ x 2 = 0 ∧ |x 1| < 1 / 2}

/-- The open segment lies in the ball of radius one half. -/
theorem norm_lt_of_mem_openStrut {x : Space} (h : x ∈ openStrut) : ‖x‖ < 1 / 2 := by
  obtain ⟨h0, h2, h1⟩ := h
  refine lt_of_pow_lt_pow_left₀ 2 (by norm_num) ?_
  rw [norm_sq_eq, h0, h2]
  nlinarith [abs_nonneg (x 1), sq_abs (x 1)]

/-- The open segment is the image of an interval. -/
theorem openStrut_eq_image : openStrut = (fun t => vec 0 t 0) '' Ioo (-(1 / 2)) (1 / 2) := by
  ext x
  constructor
  · rintro ⟨h0, h2, h⟩
    exact ⟨x 1, abs_lt.1 h, space_ext (by simp [h0]) (by simp) (by simp [h2])⟩
  · rintro ⟨t, ht, rfl⟩
    exact ⟨rfl, rfl, abs_lt.2 ht⟩

/-- The second axis is parametrised continuously. -/
theorem continuous_axis : Continuous fun t : ℝ => vec 0 t 0 := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  fin_cases i <;> simp <;> fun_prop

/-- The edge through the origin consists of the open segment. -/
theorem strutEdge_points : strutEdge.points = openStrut := by
  change connectedComponentIn _ _ = _
  refine Subset.antisymm (fun x hx => ?_) ?_
  · have hsub : connectedComponentIn (handcuff.carrier \ handcuff.vertices) (0 : Space) ⊆
        Metric.ball 0 (1 / 2) := by
      refine isPreconnected_connectedComponentIn.subset_left_of_subset_union Metric.isOpen_ball
        Metric.isClosed_closedBall.isOpen_compl (disjoint_compl_right.mono_left
          Metric.ball_subset_closedBall) (fun y hy => ?_)
        ⟨0, mem_connectedComponentIn origin_mem, Metric.mem_ball_self (by norm_num)⟩
      obtain ⟨hy, hv⟩ := connectedComponentIn_subset _ _ hy
      rcases lt_trichotomy ‖y‖ (1 / 2) with h | h | h
      · exact Or.inl (mem_ball_zero_iff.2 h)
      · rcases hy with (hA | hB) | hs
        · exact absurd (Or.inl ((norm_of_mem_ringA hA).2 h)) hv
        · exact absurd (Or.inr ((norm_of_mem_ringB hB).2 h)) hv
        · obtain ⟨h0, h2, -, -⟩ := hs
          have hn := norm_sq_eq y
          rw [h, h0, h2] at hn
          rcases eq_or_eq_neg_of_sq_eq_sq (y 1) (1 / 2) (by linarith) with e | e
          · exact absurd (Or.inr (space_ext (by simpa using h0) (by simpa using e)
              (by simpa using h2))) hv
          · exact absurd (Or.inl (space_ext (by simpa using h0) (by simpa using e)
              (by simpa using h2))) hv
      · exact Or.inr fun hc => (mem_closedBall_zero_iff.1 hc).not_gt h
    have hn : ‖x‖ < 1 / 2 := mem_ball_zero_iff.1 (hsub hx)
    obtain ⟨h0, h2, -, -⟩ := mem_strut_of_norm_lt (connectedComponentIn_subset _ _ hx).1 hn
    refine ⟨h0, h2, lt_of_pow_lt_pow_left₀ 2 (by norm_num) ?_⟩
    have h := norm_sq_eq x
    rw [h0, h2] at h
    rw [sq_abs]
    nlinarith [norm_nonneg x]
  · rw [openStrut_eq_image]
    refine (isPreconnected_Ioo.image _ continuous_axis.continuousOn).subset_connectedComponentIn
      ⟨0, by constructor <;> norm_num, space_ext (by simp) (by simp) (by simp)⟩ ?_
    rintro _ ⟨t, ⟨hl, hr⟩, rfl⟩
    refine ⟨Or.inr ⟨rfl, rfl, hl.le, hr.le⟩, ?_⟩
    rintro (h | h) <;> linarith [show t = _ from congrArg (fun y : Space => y 1) h,
      vec_one 0 (-(1 / 2)) 0, vec_one 0 (1 / 2) 0]

/-- The first circle is connected. -/
theorem isPreconnected_ringA : IsPreconnected ringA := by
  have hA : ringA = range fun t => vec (Real.cos t) (Real.sin t + 1 / 2) 0 := by
    ext x
    constructor
    · rintro ⟨h2, h⟩
      let z : ℂ := ⟨x 0, x 1 - 1 / 2⟩
      have hz : ‖z‖ = 1 := by
        rw [Complex.norm_def, Real.sqrt_eq_one, Complex.normSq_mk]
        linear_combination h
      have hc := Complex.norm_mul_cos_arg z
      have hs := Complex.norm_mul_sin_arg z
      rw [hz, one_mul] at hc hs
      refine ⟨z.arg, space_ext (by simpa [z] using hc) ?_ (by simp [h2])⟩
      simp only [vec_one, hs, z, sub_add_cancel]
    · rintro ⟨t, rfl⟩
      exact ⟨rfl, by simp [Real.cos_sq_add_sin_sq]⟩
  rw [hA]
  refine isPreconnected_range ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_))
  fin_cases i <;> simp <;> fun_prop

/-- The handcuffs are connected. -/
theorem isPreconnected_handcuff : IsPreconnected handcuff.carrier := by
  have hs : IsPreconnected strut := by
    have : strut = (fun t => vec 0 t 0) '' Icc (-(1 / 2)) (1 / 2) := by
      ext x
      constructor
      · rintro ⟨h0, h2, h⟩
        exact ⟨x 1, h, space_ext (by simp [h0]) (by simp) (by simp [h2])⟩
      · rintro ⟨t, ht, rfl⟩
        exact ⟨rfl, rfl, ht⟩
    rw [this]
    exact isPreconnected_Icc.image _ continuous_axis.continuousOn
  have hB : IsPreconnected ringB := by
    rw [← swap_preimage_ringA, ← swap.image_symm]
    exact isPreconnected_ringA.image _ swap.symm.continuous.continuousOn
  have h : handcuff.carrier = (ringA ∪ strut) ∪ ringB := union_right_comm _ _ _
  rw [h]
  refine IsPreconnected.union (vec 0 (1 / 2) 0) (Or.inr ⟨rfl, rfl, by norm_num, by norm_num⟩)
    ⟨rfl, by norm_num⟩ ?_ hB
  exact IsPreconnected.union (vec 0 (-(1 / 2)) 0) ⟨rfl, by norm_num⟩
    ⟨rfl, rfl, by norm_num, by norm_num⟩ isPreconnected_ringA hs

/-- Without the edge through the origin the handcuffs fall into the two circles. -/
theorem not_isPreconnected_sdiff_strutEdge :
    ¬ IsPreconnected (handcuff.carrier \ strutEdge.points) := by
  have h : handcuff.carrier \ strutEdge.points = ringA ∪ ringB := by
    rw [strutEdge_points]
    refine Subset.antisymm ?_ fun x hx => ⟨Or.inl hx, fun ho => ?_⟩
    · rintro x ⟨hx | ⟨h0, h2, hl, hr⟩, ho⟩
      · exact hx
      · rcases hl.eq_or_lt with e | e
        · exact Or.inl ⟨h2, by rw [h0, ← e]; norm_num⟩
        · rcases hr.eq_or_lt with e' | e'
          · exact Or.inr ⟨h0, by rw [h2, e']; norm_num⟩
          · exact absurd ⟨h0, h2, abs_lt.2 ⟨e, e'⟩⟩ ho
    · exact hx.elim (fun hA => (norm_of_mem_ringA hA).1.not_gt (norm_lt_of_mem_openStrut ho))
        fun hB => (norm_of_mem_ringB hB).1.not_gt (norm_lt_of_mem_openStrut ho)
  rw [h]
  intro hc
  obtain ⟨x, -, hxA, hxB⟩ := isPreconnected_closed_iff.1 hc ringA ringB isClosed_ringA
    isClosed_ringB subset_rfl ⟨vec 0 (-(1 / 2)) 0, Or.inl ⟨rfl, by norm_num⟩, rfl, by norm_num⟩
    ⟨vec 0 (1 / 2) 0, Or.inr ⟨rfl, by norm_num⟩, rfl, by norm_num⟩
  exact disjoint_left.1 disjoint_ringA_ringB hxA hxB

end GaugeAnalysis.WebGraph.LinkedBridge

end
