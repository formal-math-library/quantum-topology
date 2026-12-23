/-
The winding functions of the cores at the nodes of a graph clasper for shifted discs.
-/
import Canon.Lemmas.Clasper.SurgeryHomology
import Canon.Lemmas.FurtherTheory.HomologyCylinders.DisjointDiscs

/-!
# Disjoint discs at the nodes of a graph clasper

Let a graph clasper lie in an open part of a space.  At a slot of a node the winding function around
the core can be taken for a disc which has been moved up or down.  If one slot at each node is
joined to a node, the discs at the slots with leaves can be chosen disjoint from each other and from
the parallels at these slots.

## Main definitions and results

* `Clasper.shiftedCircle`, `Clasper.nodeZone`: the winding function of a slot for the disc moved up
  by `s`, and the neighbourhood of this disc, off which the function is `1`.
* `Clasper.IsAtlas.degree_shiftedCircle`: the degrees along the parallels.
* `Clasper.exists_not_isLeafSlot`: each node of a connected clasper with two nodes or more is joined
  to a node.
* `Clasper.IsAtlas.disjoint_nodeZone`, `Clasper.IsAtlas.parallel_notMem_nodeZone`.
-/

open Set Metric Topology
open scoped Manifold ContDiff

noncomputable section

namespace Clasper

/-- A family of circle-valued functions on an open part of a space, each `1` off one compact set,
extends by `1` to the space: the extension is continuous wherever the family is. -/
theorem continuous_extend_one {Y T D M : Type*} [TopologicalSpace Y] [TopologicalSpace T]
    [TopologicalSpace D] [TopologicalSpace M] [T2Space M] {e : D → M} (he : IsOpenEmbedding e)
    {C : Set D} (hC : IsCompact C) {f : T → D → Circle} (hf1 : ∀ t, ∀ p ∉ C, f t p = 1)
    {α : Y → T} (hα : Continuous α) {c : Y → M} (hc : Continuous c)
    (hf : ∀ y p, c y = e p → ContinuousAt (fun x : T × D => f x.1 x.2) (α y, p)) :
    Continuous fun y => Function.extend e (f (α y)) (fun _ => 1) (c y) := by
  refine continuous_iff_continuousAt.2 fun y => ?_
  by_cases hy : c y ∈ range e
  · obtain ⟨p, hp⟩ := hy
    have : Nonempty D := ⟨p⟩
    let E := he.toOpenPartialHomeomorph e
    have hE : ∀ d, E d = e d := fun d => rfl
    have hcont : ContinuousAt (fun y' => (α y', E.symm (c y'))) y := by
      refine hα.continuousAt.prodMk (ContinuousAt.comp ?_ hc.continuousAt)
      exact E.continuousAt_symm (by simp [E, ← hp])
    have hval : (α y, E.symm (c y)) = (α y, p) := by
      rw [← hp, ← hE, E.left_inv (by simp [E])]
    have h1 : ContinuousAt (fun y' => f (α y') (E.symm (c y'))) y :=
      ContinuousAt.comp (g := fun x : T × D => f x.1 x.2) (by rw [hval]; exact hf y p hp.symm) hcont
    refine h1.congr ?_
    filter_upwards [hc.continuousAt.preimage_mem_nhds (he.isOpen_range.mem_nhds ⟨p, hp⟩)]
      with y' hy'
    obtain ⟨p', hp'⟩ := hy'
    have h2 : E.symm (c y') = p' := by
      rw [← hp', ← hE, E.left_inv (by simp [E])]
    rw [h2, ← hp', he.injective.extend_apply]
  · have hcl : IsClosed (e '' C) := (hC.image he.continuous).isClosed
    refine (continuousAt_const (y := (1 : Circle))).congr ?_
    filter_upwards [hc.continuousAt.preimage_mem_nhds
      (hcl.isOpen_compl.mem_nhds fun ⟨p, _, hp⟩ => hy ⟨p, hp⟩)] with y' hy'
    by_cases h : c y' ∈ range e
    · obtain ⟨p', hp'⟩ := h
      rw [← hp', he.injective.extend_apply, hf1]
      exact fun hp => hy' ⟨p', hp, hp'⟩
    · exact (Function.extend_apply' _ (fun _ => (1 : Circle)) _ h).symm

variable {W : Type*} [TopologicalSpace W] [T2Space W]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) W] [IsManifold (𝓡 3) ∞ W]
  {o : Manifold.Orientation (𝓡 3) W} {γ : Set W} {nl nd nn ne : ℕ}
  {leaf : Fin nl → Set W} {diskLeaf : Fin nd → Set W} {node : Fin nn → Set W}
  {edge : Fin ne → Set W} {ends : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3 ≃ Fin ne × Bool}
  {twist : Fin ne → Bool} {χ : Fin nl ⊕ Fin nd ⊕ Fin nn → ℝ × ℂ → W}

/-! ### The boxes at the nodes -/

/-- The box of the winding function, turned to a slot, lies in the domain of the chart. -/
theorem slotRot_mem_of_windingBox (v : Fin nn) (k : Fin 3) {p : ℝ × ℂ} (hp : p ∈ windingBox) :
    slotRot k p ∈ chartDomain (Sum.inr (Sum.inr v) : Fin nl ⊕ Fin nd ⊕ Fin nn) :=
  slotRot_mem_nodeDomain_of_mem_windingBox k hp

omit [T2Space W] in
/-- Two boxes at places at nodes meet in the chart of one node, or at the edge which joins the two
places. -/
theorem IsAtlas.box_eq_box (h : IsAtlas o γ leaf diskLeaf node edge ends twist χ) {v v' : Fin nn}
    {k k' : Fin 3} {p p' : ℝ × ℂ} (hp : p ∈ windingBox) (hp' : p' ∈ windingBox)
    (e : χ (Sum.inr (Sum.inr v)) (slotRot k p) = χ (Sum.inr (Sum.inr v')) (slotRot k' p')) :
    (v = v' ∧ slotRot k p = slotRot k' p') ∨ ((v, k) ≠ (v', k') ∧
      (ends (Sum.inr (Sum.inr (v, k)))).1 = (ends (Sum.inr (Sum.inr (v', k')))).1) := by
  rcases (h.2.2.2.2.2.2.1 _ _ _ _ (slotRot_mem_of_windingBox v k hp)
    (slotRot_mem_of_windingBox v' k' hp')).1 e with
    ⟨hv, e⟩ | ⟨a, b, hab, hedge, ha, hb, r, hr, ea, eb⟩
  · exact Or.inl ⟨by simpa using hv, e⟩
  · obtain rfl : a = Sum.inr (Sum.inr (v, k)) :=
      eq_of_endConstituent_eq_of_endSlot_eq ha (eq_of_slotRot_eq hp hr ea)
    obtain rfl : b = Sum.inr (Sum.inr (v', k')) := eq_of_endConstituent_eq_of_endSlot_eq hb
      (eq_of_slotRot_eq hp' (stdOverlap_stdFlip_mem _ hr) eb)
    exact Or.inr ⟨fun e => hab (by rw [e]), hedge⟩

omit [T2Space W] in
/-- The box at a place at a node is embedded. -/
theorem IsAtlas.injOn_box (h : IsAtlas o γ leaf diskLeaf node edge ends twist χ) (v : Fin nn)
    (k : Fin 3) : InjOn (fun p => χ (Sum.inr (Sum.inr v)) (slotRot k p)) windingBox :=
  fun p hp p' hp' e => by
    rcases h.box_eq_box hp hp' e with ⟨-, e⟩ | ⟨hne, -⟩
    · exact slotRot_injective k e
    · exact absurd rfl hne

omit [T2Space W] in
/-- The points of the solid tori which lie in the box at a place at a node. -/
theorem IsAtlas.tube_eq_box (h : IsAtlas o γ leaf diskLeaf node edge ends twist χ)
    (x : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3) {t : ℝ} {w : ℂ} (hw : ‖w‖ ≤ 1) {v : Fin nn} {k : Fin 3}
    {q : ℝ × ℂ} (hq : q ∈ windingBox)
    (e : χ (endConstituent x) (slotRot (endSlot x) (stdTube (t, w))) =
      χ (Sum.inr (Sum.inr v)) (slotRot k q)) :
    (endConstituent x = Sum.inr (Sum.inr v) ∧ q = slotRot (endSlot x - k) (stdTube (t, w))) ∨
      (x ≠ Sum.inr (Sum.inr (v, k)) ∧ (ends x).1 = (ends (Sum.inr (Sum.inr (v, k)))).1) ∧
        stdTube (t, w) ∈ stdOverlap ∧ q = stdFlip (twist (ends x).1) (stdTube (t, w)) := by
  rcases (h.2.2.2.2.2.2.1 _ _ _ _
    (slotRot_stdTube_mem_chartDomain_of_norm_le_two x t (hw.trans one_le_two))
    (slotRot_mem_of_windingBox v k hq)).1 e with ⟨hc, e⟩ | ⟨a, b, hab, hedge, ha, hb, r, hr, ea, eb⟩
  · exact Or.inl ⟨hc, slotRot_injective k (by rw [← e, slotRot_slotRot, add_sub_cancel])⟩
  · obtain rfl : a = x :=
      eq_of_endConstituent_eq_of_endSlot_eq ha (eq_of_slotRot_stdTube_eq hw hr ea)
    obtain rfl : b = Sum.inr (Sum.inr (v, k)) := eq_of_endConstituent_eq_of_endSlot_eq hb
      (eq_of_slotRot_eq hq (stdOverlap_stdFlip_mem _ hr) eb)
    obtain rfl : r = stdTube (t, w) := (slotRot_injective _ ea).symm
    exact Or.inr ⟨⟨hab, hedge⟩, hr, slotRot_injective k eb⟩

/-- The chart of the box at a place at a node, carried to a larger space. -/
def boxChart {M : Type*} (j : W → M) (χ : Fin nl ⊕ Fin nd ⊕ Fin nn → ℝ × ℂ → W) (v : Fin nn)
    (k : Fin 3) (p : windingBox) : M :=
  j (χ (Sum.inr (Sum.inr v)) (slotRot k p))

variable {M : Type*} [TopologicalSpace M] {j : W → M}

omit [T2Space W] in
/-- The chart of the box is an open embedding. -/
theorem IsAtlas.isOpenEmbedding_boxChart (h : IsAtlas o γ leaf diskLeaf node edge ends twist χ)
    (hj : IsOpenEmbedding j) (v : Fin nn) (k : Fin 3) : IsOpenEmbedding (boxChart j χ v k) :=
  hj.comp (isOpenEmbedding_domRestrict_of_injOn isOpen_windingBox
    ((h.1 _).continuousOn.comp (contDiff_slotRot k).continuous.continuousOn
      fun _ => slotRot_mem_of_windingBox v k) (h.injOn_box v k))

/-- A compact part of the box, seen in the box. -/
theorem isCompact_preimage_windingBox {C : Set (ℝ × ℂ)} (hC : IsCompact C) (hC' : C ⊆ windingBox) :
    IsCompact {p : windingBox | (p : ℝ × ℂ) ∈ C} :=
  IsInducing.subtypeVal.isCompact_iff.2 <| by
    rwa [show Subtype.val '' {p : windingBox | (p : ℝ × ℂ) ∈ C} = C from
      (Subtype.image_preimage_coe _ _).trans (inter_eq_right.2 hC')]

/-- The winding function around the core at a place at a node, for the disc moved up by `s`. -/
def shiftedCircle (j : W → M) (χ : Fin nl ⊕ Fin nd ⊕ Fin nn → ℝ × ℂ → W) (v : Fin nn) (k : Fin 3)
    (s : ℝ) : M → Circle :=
  Function.extend (boxChart j χ v k) (fun p => shiftedWinding s p) fun _ => 1

/-- The neighbourhood of the disc moved up by `s` at a place at a node. -/
def nodeZone (j : W → M) (χ : Fin nl ⊕ Fin nd ⊕ Fin nn → ℝ × ℂ → W) (v : Fin nn) (k : Fin 3)
    (s : ℝ) : Set M :=
  boxChart j χ v k '' {p | (p : ℝ × ℂ) ∈ discZone s}

omit [T2Space W] in
/-- The winding function is `1` away from its disc. -/
theorem IsAtlas.shiftedCircle_eq_one (h : IsAtlas o γ leaf diskLeaf node edge ends twist χ)
    (hj : IsOpenEmbedding j) {v : Fin nn} {k : Fin 3} {s : ℝ} {y : M}
    (hy : y ∉ nodeZone j χ v k s) : shiftedCircle j χ v k s y = 1 := by
  by_cases h1 : y ∈ range (boxChart j χ v k)
  · obtain ⟨p, rfl⟩ := h1
    refine ((h.isOpenEmbedding_boxChart hj v k).injective.extend_apply _ _ p).trans
      (shiftedWinding_eq_one fun hp => hy ⟨p, hp, rfl⟩)
  · exact Function.extend_apply' _ _ _ h1

omit [T2Space W] in
/-- The winding function is continuous off the core, together with the height of its disc. -/
theorem IsAtlas.continuous_shiftedCircle (h : IsAtlas o γ leaf diskLeaf node edge ends twist χ)
    [T2Space M] (hj : IsOpenEmbedding j) {v : Fin nn} {k : Fin 3} {Y : Type*} [TopologicalSpace Y]
    {α : Y → ℝ} (hα : Continuous α) (hα1 : ∀ y, |α y| ≤ 1) {c : Y → M} (hc : Continuous c)
    (hcore : ∀ y t, c y ≠ j (χ (Sum.inr (Sum.inr v)) (slotRot k (stdTube (t, 0))))) :
    Continuous fun y => shiftedCircle j χ v k (α y) (c y) := by
  refine continuous_extend_one (T := {s : ℝ // |s| ≤ 1}) (h.isOpenEmbedding_boxChart hj v k)
    (isCompact_preimage_windingBox isCompact_discHull discHull_subset_windingBox)
    (f := fun s p => shiftedWinding s p)
    (fun s p hp => shiftedWinding_eq_one fun h => hp (discZone_subset_discHull s.2 h))
    (α := fun y => ⟨α y, hα1 y⟩) (hα.subtype_mk _) hc fun y p hp => ?_
  exact ContinuousAt.comp (g := fun x : ℝ × ℝ × ℂ => shiftedWinding x.1 x.2)
    (f := fun x : {s : ℝ // |s| ≤ 1} × windingBox => ((x.1 : ℝ), (x.2 : ℝ × ℂ)))
    (continuousAt_shiftedWinding fun t (e : (p : ℝ × ℂ) = _) => hcore y t (by rw [hp, boxChart, e]))
    (by fun_prop)

omit [T2Space W] in
/-- The winding function of the standard disc at the points of the solid tori. -/
theorem IsAtlas.shiftedCircle_zero_tube (h : IsAtlas o γ leaf diskLeaf node edge ends twist χ)
    (hj : IsOpenEmbedding j) (v : Fin nn) (k : Fin 3) (x : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3) (t : ℝ)
    {w : ℂ} (hw : ‖w‖ ≤ 1) :
    shiftedCircle j χ v k 0 (j (χ (endConstituent x) (slotRot (endSlot x) (stdTube (t, w))))) =
      (if endConstituent x = Sum.inr (Sum.inr v) then
          coreWinding (slotRot (endSlot x - k) (stdTube (t, w))) else 1) *
        (if x ≠ Sum.inr (Sum.inr (v, k)) ∧
            (ends x).1 = (ends (Sum.inr (Sum.inr (v, k)))).1 then
          coreWinding (stdFlip (twist (ends x).1) (stdTube (t, w))) else 1) := by
  set p := stdTube (t, w) with hp
  set y := χ (endConstituent x) (slotRot (endSlot x) p) with hy
  have hu := slotRot_stdTube_mem_chartDomain_of_norm_le_two x t (hw.trans one_le_two)
  have hbox : ∀ q (hq : q ∈ windingBox), y = χ (Sum.inr (Sum.inr v)) (slotRot k q) →
      shiftedCircle j χ v k 0 (j y) = coreWinding q := fun q hq e => by
    rw [e, ← shiftedWinding_zero]
    exact (h.isOpenEmbedding_boxChart hj v k).injective.extend_apply _ _ ⟨q, hq⟩
  by_cases hA : endConstituent x = Sum.inr (Sum.inr v) ∧ slotRot (endSlot x - k) p ∈ windingBox
  · have hB : (if x ≠ Sum.inr (Sum.inr (v, k)) ∧
        (ends x).1 = (ends (Sum.inr (Sum.inr (v, k)))).1 then
          coreWinding (stdFlip (twist (ends x).1) p) else 1) = 1 := by
      split_ifs with hB
      · exact coreWinding_eq_one fun hc => slotRot_notMem_windingBox
          (fun e => hB.1 (eq_of_endConstituent_eq_of_endSlot_eq hA.1 (sub_eq_zero.1 e)))
          (stdTube_mem_stdOverlap_of_stdFlip hw hc.1) hA.2
      · rfl
    rw [hbox _ hA.2 (by rw [hy, hA.1, slotRot_slotRot, add_sub_cancel]), if_pos hA.1, hB, mul_one]
  rw [show (if endConstituent x = Sum.inr (Sum.inr v) then
      coreWinding (slotRot (endSlot x - k) p) else 1) = 1 by
    split_ifs with hc
    · exact coreWinding_eq_one_of_notMem_windingBox fun h => hA ⟨hc, h⟩
    · rfl, one_mul]
  by_cases hq : ∃ q ∈ windingBox, y = χ (Sum.inr (Sum.inr v)) (slotRot k q)
  · obtain ⟨q, hq, hyq⟩ := hq
    rcases h.tube_eq_box x hw hq hyq with ⟨hc, e⟩ | ⟨hx, -, e⟩
    · exact absurd ⟨hc, e ▸ hq⟩ hA
    · rw [hbox q hq hyq, if_pos hx, e]
  · have h1 : shiftedCircle j χ v k 0 (j y) = 1 := by
      refine Function.extend_apply' _ _ _ ?_
      rintro ⟨q, e⟩
      exact hq ⟨q, q.2, (hj.injective e).symm⟩
    rw [h1]
    split_ifs with hB
    · refine (coreWinding_eq_one fun hc => hq ?_).symm
      have hb : stdFlip (twist (ends x).1) p ∈ windingBox :=
        ⟨lt_trans hc.2 (by norm_num), lt_trans hc.1 (by norm_num)⟩
      exact ⟨_, hb, (h.2.2.2.2.2.2.1 _ _ _ _ hu (slotRot_mem_of_windingBox v k hb)).2
        (Or.inr ⟨x, Sum.inr (Sum.inr (v, k)), hB.1, hB.2, rfl, rfl, p,
          stdTube_mem_stdOverlap_of_stdFlip hw hc.1, rfl, rfl⟩)⟩
    · rfl

omit [T2Space W] in
/-- **The degrees of the winding functions along the parallels**: the winding function at a place
has degree `±1` along the parallel at the other end of its edge and `0` along the others. -/
theorem IsAtlas.degree_shiftedCircle (h : IsAtlas o γ leaf diskLeaf node edge ends twist χ)
    [T2Space M] (hj : IsOpenEmbedding j) (v : Fin nn) (k : Fin 3) {s : ℝ} (hs : |s| ≤ 1)
    (x : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3) {f : C(Circle, Circle)}
    (hf : ∀ z : Circle, f z = shiftedCircle j χ v k s
      (j (χ (endConstituent x) (slotRot (endSlot x) (stdTube ((z : ℂ).arg, 1)))))) :
    Circle.degree f = if x ≠ Sum.inr (Sum.inr (v, k)) ∧
        (ends x).1 = (ends (Sum.inr (Sum.inr (v, k)))).1
      then (if twist (ends x).1 then 1 else -1) else 0 := by
  let c : Circle → M := fun z =>
    j (χ (endConstituent x) (slotRot (endSlot x) (stdTube ((z : ℂ).arg, 1))))
  have hc : Continuous c := hj.continuous.comp
    ((h.1 _).continuousOn.comp_continuous ((contDiff_slotRot _).continuous.comp
      (continuous_stdTube_arg continuous_id continuous_const)) fun z =>
        slotRot_stdTube_mem_chartDomain_of_norm_le_two x _ (by simp))
  have hcore : ∀ z t, c z ≠ j (χ (Sum.inr (Sum.inr v)) (slotRot k (stdTube (t, 0)))) := by
    intro z t e
    rcases h.tube_eq_box x (by simp) (stdTube_zero_mem_windingBox t) (hj.injective e) with
      ⟨-, e⟩ | ⟨-, -, e⟩
    · exact slotRot_stdTube_ne_core _ _ t (by simp) one_ne_zero e.symm
    · exact stdTube_ne_stdFlip_stdTube _ t _ (by simp) (by simp) e
  have hH : Continuous fun y : unitInterval × Circle =>
      shiftedCircle j χ v k ((y.1 : ℝ) * s) (c y.2) :=
    h.continuous_shiftedCircle hj (by fun_prop) (fun y => by
      rw [abs_mul, abs_of_nonneg y.1.2.1]
      exact mul_le_one₀ y.1.2.2 (abs_nonneg s) hs) (hc.comp continuous_snd) fun y t => hcore y.2 t
  let f₀ : C(Circle, Circle) :=
    ⟨fun z => shiftedCircle j χ v k 0 (c z),
      (hH.comp (f := fun z : Circle => ((0 : unitInterval), z)) (by fun_prop)).congr fun z => by
        simp⟩
  rw [← Circle.degree_eq_of_homotopic (f := f₀) (g := f) ⟨{
    toFun := fun y => shiftedCircle j χ v k ((y.1 : ℝ) * s) (c y.2)
    continuous_toFun := hH
    map_zero_left := fun z => by simp [f₀]
    map_one_left := fun z => by simp [hf, c] }⟩]
  exact degree_eq_of_parallel_model (endSlot x - k) (twist (ends x).1)
    (endConstituent x = Sum.inr (Sum.inr v)) _ f₀
    fun z => h.shiftedCircle_zero_tube hj v k x _ (by simp)

/-! ### The slots with a leaf at the other end -/

/-- The edge at the slot `k` of the node `v` has its other end at a leaf. -/
def IsLeafSlot (ends : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3 ≃ Fin ne × Bool) (q : Fin nn × Fin 3) :
    Prop :=
  ∃ l, (ends (Sum.inl l)).1 = (ends (Sum.inr (Sum.inr q))).1

/-- In a connected clasper with two nodes or more each node is joined to a node. -/
theorem exists_not_isLeafSlot (hc : (incidenceGraph ends).Connected) (hn : 2 ≤ nn) (v : Fin nn) :
    ∃ k, ¬ IsLeafSlot ends (v, k) := by
  by_contra! hcon
  have key : ∀ c, (incidenceGraph ends).Reachable (Sum.inr (Sum.inr v)) c →
      c = Sum.inr (Sum.inr v) ∨ ∃ l, c = Sum.inl l ∧
        ∃ k, (ends (Sum.inl l)).1 = (ends (Sum.inr (Sum.inr (v, k)))).1 := by
    intro c hr
    rw [SimpleGraph.reachable_iff_reflTransGen] at hr
    induction hr with
    | refl => exact Or.inl rfl
    | tail _ hadj ih =>
      obtain ⟨-, x, y, rfl, rfl, hxy⟩ := hadj
      rcases ih with hx | ⟨l, hx, k, hl⟩
      · obtain ⟨k, rfl⟩ : ∃ k, x = Sum.inr (Sum.inr (v, k)) :=
          ⟨endSlot x, eq_of_endConstituent_eq_of_endSlot_eq hx rfl⟩
        obtain ⟨l, hl⟩ := hcon k
        rcases eq_or_eq_of_ends_fst_eq (a := Sum.inr (Sum.inr (v, k))) (b := Sum.inl l) (by simp) hl
          hxy.symm with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr ⟨l, rfl, k, hl⟩
      · rw [endConstituent_eq_inl_iff] at hx
        subst hx
        rcases eq_or_eq_of_ends_fst_eq (a := Sum.inr (Sum.inr (v, k))) (b := Sum.inl l) (by simp) hl
          (hxy.symm.trans hl) with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr ⟨l, rfl, k, hl⟩
  have : Nontrivial (Fin nn) := Fin.nontrivial_iff_two_le.2 hn
  obtain ⟨v', hv'⟩ := exists_ne v
  rcases key _ (hc.preconnected _ (Sum.inr (Sum.inr v'))) with h | ⟨l, h, -⟩
  · exact hv' (by simpa using h)
  · exact absurd h (by simp)

/-- The other end of the edge at a slot with a leaf is at no node. -/
theorem IsLeafSlot.eq_of_edge_eq {q q' : Fin nn × Fin 3} (hq : IsLeafSlot ends q)
    (h : (ends (Sum.inr (Sum.inr q))).1 = (ends (Sum.inr (Sum.inr q'))).1) : q = q' := by
  obtain ⟨l, hl⟩ := hq
  rcases eq_or_eq_of_ends_fst_eq (a := Sum.inr (Sum.inr q)) (b := Sum.inl l)
    (x := Sum.inr (Sum.inr q')) (by simp) hl h.symm with e | e
  · simpa using e.symm
  · exact absurd e (by simp)

/-- The direction in which the disc at a slot is moved, when `e v` is a slot of the node `v` which
is joined to a node: up at the slot after it, down at the slot before it. -/
def discSign (e : Fin nn → Fin 3) (q : Fin nn × Fin 3) : ℝ := if q.2 = e q.1 + 1 then 1 else -1

/-- The discs are moved by one at most. -/
theorem abs_discSign_le (e : Fin nn → Fin 3) (q : Fin nn × Fin 3) : |discSign e q| ≤ 1 := by
  unfold discSign
  split_ifs <;> simp

/-- The two slots other than a given one. -/
theorem exists_slots {e k k' : Fin 3} (hk : k ≠ e) (hk' : k' ≠ e) (h : k ≠ k') :
    k = e + 1 ∧ k' = e + 2 ∨ k = e + 2 ∧ k' = e + 1 := by
  revert e k k'
  decide

variable {e : Fin nn → Fin 3}

omit [T2Space W] in
/-- **The discs at the slots with leaves are disjoint.** -/
theorem IsAtlas.disjoint_nodeZone (h : IsAtlas o γ leaf diskLeaf node edge ends twist χ)
    (hj : IsOpenEmbedding j) {q q' : Fin nn × Fin 3} (hq' : IsLeafSlot ends q') (hk : q.2 ≠ e q.1)
    (hk' : q'.2 ≠ e q'.1) (hne : q ≠ q') :
    Disjoint (nodeZone j χ q.1 q.2 (discSign e q)) (nodeZone j χ q'.1 q'.2 (discSign e q')) := by
  rw [Set.disjoint_left]
  rintro _ ⟨⟨p, hp⟩, hpz, rfl⟩ ⟨⟨p', hp'⟩, hpz', e'⟩
  obtain ⟨v, k⟩ := q
  obtain ⟨v', k'⟩ := q'
  rcases h.box_eq_box hp' hp (hj.injective e') with ⟨rfl, e1⟩ | ⟨-, e1⟩
  swap
  · exact hne (hq'.eq_of_edge_eq e1).symm
  replace hk : k ≠ e v' := hk
  replace hk' : k' ≠ e v' := hk'
  have hkk : k ≠ k' := fun h => hne (by rw [h])
  have h12 : e v' + 2 ≠ e v' + 1 := fun h => absurd (add_left_cancel h) (by decide)
  simp only [discSign] at hpz hpz'
  rcases exists_slots hk hk' hkk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [if_pos rfl] at hpz
    rw [if_neg h12] at hpz'
    refine slotRot_notMem_discZone hpz ?_
    rwa [show slotRot 2 p = p' from slotRot_injective (e v' + 2) (by
      rw [e1, slotRot_slotRot, add_assoc]; rfl)]
  · rw [if_neg h12] at hpz
    rw [if_pos rfl] at hpz'
    refine slotRot_notMem_discZone hpz' ?_
    rwa [show slotRot 2 p' = p from slotRot_injective (e v' + 2) (by
      rw [← e1, slotRot_slotRot, add_assoc]; rfl)]

omit [T2Space W] in
/-- **The parallel at a slot does not meet the disc at another one**, if one of them has a leaf. -/
theorem IsAtlas.parallel_notMem_nodeZone (h : IsAtlas o γ leaf diskLeaf node edge ends twist χ)
    (hj : IsOpenEmbedding j) {q q' : Fin nn × Fin 3} (hq : IsLeafSlot ends q ∨ IsLeafSlot ends q')
    (hk : q.2 ≠ e q.1) (hk' : q'.2 ≠ e q'.1) (t : ℝ) :
    j (χ (Sum.inr (Sum.inr q'.1)) (slotRot q'.2 (stdTube (t, 1)))) ∉
      nodeZone j χ q.1 q.2 (discSign e q) := by
  rintro ⟨⟨p, hp⟩, hpz, e'⟩
  obtain ⟨v, k⟩ := q
  obtain ⟨v', k'⟩ := q'
  rcases h.tube_eq_box (Sum.inr (Sum.inr (v', k'))) (by simp) hp (hj.injective e').symm with
    ⟨hv, rfl⟩ | ⟨⟨hx, hx'⟩, -⟩
  swap
  · exact hx (congrArg (Sum.inr ∘ Sum.inr) (hq.elim (fun hq => (hq.eq_of_edge_eq hx'.symm).symm)
      fun hq => hq.eq_of_edge_eq hx'))
  obtain rfl : v' = v := by simpa [endConstituent] using hv
  replace hk : k ≠ e v' := hk
  replace hk' : k' ≠ e v' := hk'
  have h12 : e v' + 2 ≠ e v' + 1 := fun h => absurd (add_left_cancel h) (by decide)
  change slotRot (k' - k) (stdTube (t, 1)) ∈ discZone _ at hpz
  by_cases hkk : k = k'
  · rw [hkk, sub_self, slotRot_zero_apply] at hpz
    exact stdTube_one_notMem_discZone _ t hpz
  simp only [discSign] at hpz
  rcases exists_slots hk hk' hkk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [if_pos rfl, show e v' + 2 - (e v' + 1) = 1 by rw [add_sub_add_left_eq_sub]; rfl] at hpz
    exact slotRot_one_stdTube_notMem_discZone t hpz
  · rw [if_neg h12, show e v' + 1 - (e v' + 2) = 2 by rw [add_sub_add_left_eq_sub]; rfl] at hpz
    exact slotRot_two_stdTube_notMem_discZone t hpz

end Clasper

end
