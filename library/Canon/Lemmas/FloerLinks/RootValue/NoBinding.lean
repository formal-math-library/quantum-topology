/-
A piece of discs between webs of thickness one has no bindings.
-/
import Canon.FoamCategories.Lasagna.MoveFoams
import Canon.Lemmas.FloerLinks.RootValue.Sheets
import Canon.Lemmas.LinkPoly.FoamEvaluation.BoundaryLink
import Mathlib.Analysis.Convex.Strict

/-!
# No bindings in a piece of discs

Let a foam between webs realise a piece of discs in a strictly convex disc, the lower web having
thickness one.  Along an edge there cannot be three triangles all inside, as they would lie in one
disc, nor all outside, as the walls over a web of thickness one have two sheets.  So a binding is
upright over the circle.  The lowest point of such an edge is neither in the lower plane, where
the collar has two triangles at an upright edge, nor above it, where a binding goes on.

## Main results

* `FloerLinks.RootValue.card_segments_at_le`: two segments at a point of a thin web.
* `FloerLinks.RootValue.ncard_linkGraph_neighborSet`: the degree at a point of a link.
* `FloerLinks.RootValue.not_isBinding_of_discs`: no bindings.
-/

open GlFoam GlFoam.Triangulation FoamCat FloerLinks.Trace Set Filter Topology

namespace FloerLinks.RootValue

variable {Γ Γ' : PlaneWeb}

/-- At most two segments of a web of thickness one meet at a point. -/
theorem card_segments_at_le (hΓ : ∀ e, Γ.thickness e = 1) (p : ℝ × ℝ) :
    (Finset.univ.filter fun e => Γ.tail e = p ∨ Γ.head e = p).card ≤ 2 := by
  classical
  by_cases hp : p ∈ range Γ.tail ∪ range Γ.head
  · have h := Γ.degree p hp
    have hf := Γ.flow p
    simp only [hΓ, Finset.sum_const, smul_eq_mul, mul_one] at hf
    have hu : (Finset.univ.filter fun e => Γ.tail e = p ∨ Γ.head e = p).card =
        (Finset.univ.filter fun e => Γ.tail e = p).card +
          (Finset.univ.filter fun e => Γ.head e = p).card := by
      rw [Finset.filter_or, Finset.card_union_of_disjoint]
      exact Finset.disjoint_filter.2 fun e _ h1 h2 => Γ.tail_ne_head e (h1.trans h2.symm)
    simp only [Finset.mem_insert, Finset.mem_singleton] at h
    omega
  · rw [show (Finset.univ.filter fun e => Γ.tail e = p ∨ Γ.head e = p) = ∅ from
      Finset.filter_eq_empty_iff.2 fun e _ h => hp (h.imp (fun h => ⟨e, h⟩) fun h => ⟨e, h⟩)]
    simp

/-- A web of thickness one leaves each of its points in at most two directions. -/
theorem exists_two_directions (hΓ : ∀ e, Γ.thickness e = 1) {p : ℝ × ℝ}
    (hp : p ∈ webSupport Γ) :
    ∃ u₁ u₂ : ℝ × ℝ, ∀ w : ℝ × ℝ, (∀ᶠ r in 𝓝[>] (0 : ℝ), p + r • w ∈ webSupport Γ) →
      ∃ α : ℝ, 0 ≤ α ∧ (w = α • u₁ ∨ w = α • u₂) := by
  classical
  -- a short step stays on a segment through the point
  have near : ∀ w : ℝ × ℝ, (∀ᶠ r in 𝓝[>] (0 : ℝ), p + r • w ∈ webSupport Γ) →
      ∃ e, p ∈ segment ℝ (Γ.tail e) (Γ.head e) ∧
        ∃ r : ℝ, 0 < r ∧ p + r • w ∈ segment ℝ (Γ.tail e) (Γ.head e) := by
    intro w hw
    have hfar : ∀ e, ∀ᶠ r in 𝓝[>] (0 : ℝ), p + r • w ∈ segment ℝ (Γ.tail e) (Γ.head e) →
        p ∈ segment ℝ (Γ.tail e) (Γ.head e) := by
      intro e
      by_cases he : p ∈ segment ℝ (Γ.tail e) (Γ.head e)
      · exact Eventually.of_forall fun _ _ => he
      · have hlim : Tendsto (fun r : ℝ => p + r • w) (𝓝[>] 0) (𝓝 p) := by
          have hc : Continuous fun r : ℝ => p + r • w := by fun_prop
          simpa using (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
        have hcl : IsClosed (segment ℝ (Γ.tail e) (Γ.head e)) :=
          (convexHull_pair (𝕜 := ℝ) (Γ.tail e) (Γ.head e)) ▸
            (Set.toFinite _).isClosed_convexHull (𝕜 := ℝ)
        exact (hlim.eventually (hcl.isOpen_compl.eventually_mem he)).mono fun _ h h' => absurd h' h
    obtain ⟨r, ⟨hr, hfr⟩, hr0⟩ :=
      ((hw.and (eventually_all.2 hfar)).and self_mem_nhdsWithin).exists
    obtain ⟨e, he⟩ := mem_iUnion.1 hr
    exact ⟨e, hfr e he, r, hr0, he⟩
  by_cases hend : ∃ e, Γ.tail e = p ∨ Γ.head e = p
  · obtain ⟨e₁, he₁⟩ := hend
    set A := Finset.univ.filter fun e => Γ.tail e = p ∨ Γ.head e = p with hA
    obtain ⟨e₂, he₂⟩ : ∃ e₂, ∀ e ∈ A, e = e₁ ∨ e = e₂ := by
      rcases (A.erase e₁).eq_empty_or_nonempty with h | ⟨e₂, h⟩
      · exact ⟨e₁, fun e he => Or.inl (by_contra fun hne =>
          Finset.notMem_empty e (h ▸ Finset.mem_erase.2 ⟨hne, he⟩))⟩
      · refine ⟨e₂, fun e he => or_iff_not_imp_left.2 fun hne => ?_⟩
        exact Finset.card_le_one.1 (by
          rw [Finset.card_erase_of_mem (by simp [hA, he₁])]
          have : A.card ≤ 2 := by convert card_segments_at_le hΓ p
          omega) e (Finset.mem_erase.2 ⟨hne, he⟩) e₂ h
    -- the direction towards the far end
    refine ⟨(Γ.tail e₁ - p) + (Γ.head e₁ - p), (Γ.tail e₂ - p) + (Γ.head e₂ - p),
      fun w hw => ?_⟩
    obtain ⟨e, hpe, r, hr, hwe⟩ := near w hw
    have hat : Γ.tail e = p ∨ Γ.head e = p := by
      rcases eq_or_ne e e₁ with rfl | hne
      · exact he₁
      · have hp₁ : p ∈ segment ℝ (Γ.tail e₁) (Γ.head e₁) := by
          rcases he₁ with h | h <;> rw [← h]
          exacts [left_mem_segment _ _ _, right_mem_segment _ _ _]
        rcases (Γ.meet e e₁ hne ⟨hpe, hp₁⟩).1 with h | h
        exacts [Or.inl h.symm, Or.inr h.symm]
    rw [segment_eq_image'] at hwe
    obtain ⟨s, ⟨hs0, hs1⟩, hs⟩ := hwe
    have key : ∃ α : ℝ, 0 ≤ α ∧ w = α • ((Γ.tail e - p) + (Γ.head e - p)) := by
      rcases hat with h | h
      · refine ⟨s / r, div_nonneg hs0 hr.le, smul_right_injective (ℝ × ℝ) hr.ne' ?_⟩
        simp only [smul_smul, mul_div_cancel₀ _ hr.ne']
        simp only [h] at hs ⊢
        linear_combination (norm := module) -hs
      · refine ⟨(1 - s) / r, div_nonneg (by linarith) hr.le,
          smul_right_injective (ℝ × ℝ) hr.ne' ?_⟩
        simp only [smul_smul, mul_div_cancel₀ _ hr.ne']
        simp only [h] at hs ⊢
        linear_combination (norm := module) -hs
    obtain ⟨α, hα, hwα⟩ := key
    refine ⟨α, hα, ?_⟩
    rcases he₂ e (by simp [hA, hat]) with rfl | rfl
    exacts [Or.inl hwα, Or.inr hwα]
  · push Not at hend
    obtain ⟨e₀, he₀⟩ := mem_iUnion.1 hp
    refine ⟨Γ.head e₀ - Γ.tail e₀, Γ.tail e₀ - Γ.head e₀, fun w hw => ?_⟩
    obtain ⟨e, hpe, r, hr, hwe⟩ := near w hw
    obtain rfl : e = e₀ := by
      by_contra hne
      rcases (Γ.meet e e₀ hne ⟨hpe, he₀⟩).1 with h | h
      exacts [(hend e).1 h.symm, (hend e).2 h.symm]
    rw [segment_eq_image'] at hwe he₀
    obtain ⟨σ, -, hσ⟩ := he₀
    obtain ⟨s, -, hs⟩ := hwe
    have key : w = ((s - σ) / r) • (Γ.head e - Γ.tail e) := by
      refine smul_right_injective (ℝ × ℝ) hr.ne' ?_
      simp only [smul_smul, mul_div_cancel₀ _ hr.ne']
      linear_combination (norm := module) -hs + hσ
    rcases le_total 0 ((s - σ) / r) with h | h
    · exact ⟨_, h, Or.inl key⟩
    · exact ⟨_, neg_nonneg.2 h, Or.inr (key.trans (by module))⟩

/-- The degree of a point of a link is the number of sides along the edge to it. -/
theorem ncard_linkGraph_neighborSet {α : Type} [DecidableEq α] (F : Foam α) {v : α}
    {z : neighbours F.vertex v} {s : Fin F.numTriangles × Fin 3}
    (hs : edge F.vertex s = s(v, z)) :
    ((linkGraph F.vertex v).neighborSet z).ncard = (sidesAlong F.vertex s).card := by
  classical
  have k3 : ∀ k : Fin 3, k + 2 + 1 = k ∧ k + 1 + 1 = k + 2 ∧ k ≠ k + 2 ∧ k + 1 ≠ k + 2 ∧
      k ≠ k + 1 := by decide
  have ends : ∀ u : Fin F.numTriangles × Fin 3, edge F.vertex u = s(v, z) →
      v ∈ range (F.vertex u.1) ∧ (z : α) ∈ range (F.vertex u.1) ∧
        F.vertex u.1 (u.2 + 2) ≠ v ∧ F.vertex u.1 (u.2 + 2) ≠ z := by
    intro u hu
    rcases Sym2.eq_iff.1 hu with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨⟨_, h1⟩, ⟨_, h2⟩,
        fun e => (F.vertex_injective u.1).ne (k3 _).2.2.1.symm (e.trans h1.symm),
        fun e => (F.vertex_injective u.1).ne (k3 _).2.2.2.1.symm (e.trans h2.symm)⟩
    · exact ⟨⟨_, h2⟩, ⟨_, h1⟩,
        fun e => (F.vertex_injective u.1).ne (k3 _).2.2.2.1.symm (e.trans h2.symm),
        fun e => (F.vertex_injective u.1).ne (k3 _).2.2.1.symm (e.trans h1.symm)⟩
  have memN : ∀ u : Fin F.numTriangles × Fin 3, edge F.vertex u = s(v, z) →
      F.vertex u.1 (u.2 + 2) ∈ neighbours F.vertex v := by
    intro u hu
    obtain ⟨h1, -, h2, -⟩ := ends u hu
    obtain ⟨k, hk⟩ := Foam.exists_side (F := F) h2.symm h1 (mem_range_self _)
    exact ⟨_, hk⟩
  have mem : ∀ u ∈ sidesAlong F.vertex s, edge F.vertex u = s(v, z) := fun u hu =>
    (Finset.mem_filter.1 hu).2.trans hs
  rw [← Set.ncard_coe_finset]
  refine (Set.ncard_congr (fun u hu => ⟨_, memN u (mem u (Finset.mem_coe.1 hu))⟩) ?_ ?_ ?_).symm
  · intro u hu
    obtain ⟨h1, h2, -, h4⟩ := ends u (mem u (Finset.mem_coe.1 hu))
    exact ⟨fun e => h4 (congrArg Subtype.val e).symm, u.1, h1, h2, mem_range_self _⟩
  · intro u u' hu hu' e
    have e : F.vertex u.1 (u.2 + 2) = F.vertex u'.1 (u'.2 + 2) := congrArg Subtype.val e
    obtain ⟨h1, h2, h3, h4⟩ := ends u (mem u (Finset.mem_coe.1 hu))
    obtain ⟨h1', h2', -, -⟩ := ends u' (mem u' (Finset.mem_coe.1 hu'))
    have ht : u.1 = u'.1 := Foam.triangle_eq (F := F) (Foam.ne_of_edge_eq hs) h3.symm h4.symm
      (fun x hx => ?_) fun x hx => ?_
    rotate_left
    all_goals try (simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
                   rcases hx with rfl | rfl | rfl)
    all_goals try first | assumption | exact mem_range_self _ | exact ⟨_, e.symm⟩
    rw [← ht] at e
    exact Prod.ext ht (add_right_cancel (F.vertex_injective _ e))
  · rintro y ⟨hzy, t, hv, hz, hy⟩
    obtain ⟨k, hk⟩ := Foam.exists_side (F := F) (Foam.ne_neighbour z) hv hz
    refine ⟨(t, k), Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, hk.trans hs.symm⟩),
      Subtype.ext ?_⟩
    obtain ⟨l, hl⟩ := hy
    have hyv : (y : α) ≠ v := (Foam.ne_neighbour y).symm
    have hyz : (y : α) ≠ z := fun e => hzy (Subtype.ext e.symm)
    rcases (show l = k ∨ l = k + 1 ∨ l = k + 2 by omega) with rfl | rfl | rfl
    · rcases Sym2.eq_iff.1 hk with ⟨h, -⟩ | ⟨h, -⟩
      exacts [absurd (hl.symm.trans h) hyv, absurd (hl.symm.trans h) hyz]
    · rcases Sym2.eq_iff.1 hk with ⟨-, h⟩ | ⟨-, h⟩
      exacts [absurd (hl.symm.trans h) hyz, absurd (hl.symm.trans h) hyv]
    · exact hl

variable {N : ℕ} {U : Set (ℝ × ℝ)} {P : LocalTerm N} {W : FoamBetween Γ Γ'}

/-- A triangle with its vertices over the disc lies in the piece. -/
theorem hull_subset_support (hW : P.IsRealizedBy U W) {t : Fin W.numTriangles}
    (ht : ∀ i, (W.vertex t i).1 ∈ U) : convexHull ℝ (range (W.vertex t)) ⊆ P.support := by
  intro y hy
  refine mem_iUnion₂.2 ⟨(fun i => W.vertex t (i + 0), W.thickness (W.toFoam.facet t)), ?_,
    by simpa using hy⟩
  rw [hW.1]
  exact ⟨t, 0, ht, rfl, rfl⟩

/-- A component of a piece of discs maps one to one into the plane. -/
theorem exists_planeMap
    (hP : ∀ x ∈ P.support,
      Nonempty (connectedComponentIn P.support x ≃ₜ Metric.closedBall (0 : ℝ × ℝ) 1))
    {x : Trace.Space} (hx : x ∈ P.support) :
    ∃ φ : Trace.Space → ℝ × ℝ, ContinuousOn φ (connectedComponentIn P.support x) ∧
      InjOn φ (connectedComponentIn P.support x) := by
  classical
  obtain ⟨e⟩ := hP x hx
  refine ⟨fun y => if h : y ∈ connectedComponentIn P.support x then (e ⟨y, h⟩).1 else 0, ?_, ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    convert continuous_subtype_val.comp e.continuous using 1
    funext y
    simp
  · intro y hy y' hy' h
    simp only [dif_pos hy, dif_pos hy'] at h
    exact congrArg Subtype.val (e.injective (Subtype.ext h))

/-- Three triangles of the walls over a thin web do not share an edge. -/
theorem false_of_three_walls (hW : P.IsRealizedBy U W) (hΓ : ∀ e, Γ.thickness e = 1)
    {s : Fin W.numTriangles × Fin 3} (hs : IsBinding W.vertex s)
    (hout : ∀ s' ∈ sidesAlong W.vertex s, ∃ i, (W.vertex s'.1 i).1 ∉ U) : False := by
  classical
  have h := IsSpatial.of_isEmbedded W.embedded
  have hθ : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  set D := head W.vertex s - tail W.vertex s with hD
  set x := tail W.vertex s + (1 / 2 : ℝ) • D with hx
  have hweb : ∀ s' ∈ sidesAlong W.vertex s, ∀ y ∈ convexHull ℝ (range (W.vertex s'.1)),
      y.1 ∈ webSupport Γ := fun s' hs' y hy => (hW.2.1 _ (hout s' hs') hy).1.1
  let e := (Finset.equivFinOfCardEq hs).symm
  let n : Fin 3 → Trace.Space := fun i => apexFrom W.vertex x (e i).1
  have hmeet : ∀ i j, i ≠ j → ∀ a a' b b' : ℝ, 0 ≤ b → 0 ≤ b' →
      a • D + b • n i = a' • D + b' • n j → b = 0 := fun i j hij _ _ _ _ hb hb' he =>
    h.halfPlanes_meet (e i).2 (e j).2 (fun k => hij (e.injective (Subtype.ext k))) hθ hb hb' he
  have hxmem : ∀ s' ∈ sidesAlong W.vertex s, x ∈ convexHull ℝ (range (W.vertex s'.1)) :=
    fun s' hs' => IsSpatial.mem_hull_of_mem_sidesAlong hs' ⟨hθ.1.le, hθ.2.le⟩
  have hs₀ : s ∈ sidesAlong W.vertex s := Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩
  obtain ⟨u₁, u₂, hu⟩ := exists_two_directions hΓ (hweb s hs₀ x (hxmem s hs₀))
  have small : ∀ᶠ r in 𝓝[>] (0 : ℝ), r ∈ Icc (0 : ℝ) (1 / 2) :=
    mem_of_superset (Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)) Ioo_subset_Icc_self
  have hn : ∀ i, ∃ α : ℝ, 0 ≤ α ∧ ((n i).1 = α • u₁ ∨ (n i).1 = α • u₂) := fun i =>
    hu _ (small.mono fun r hr => by
      have := hweb _ (e i).2 _ ((convex_convexHull ℝ _).add_smul_sub_mem (hxmem _ (e i).2)
        (subset_convexHull ℝ _ (mem_range_self ((e i).1.2 + 2)))
        (⟨hr.1, hr.2.trans (by norm_num)⟩ : r ∈ Icc (0 : ℝ) 1))
      simpa [n, apexFrom] using this)
  have hedge : ∀ c : ℝ, c = 1 ∨ c = -1 →
      ∃ α : ℝ, 0 ≤ α ∧ (c • D.1 = α • u₁ ∨ c • D.1 = α • u₂) := fun c hc =>
    hu _ (small.mono fun r hr => by
      have hmem := hweb s hs₀ _ (IsSpatial.mem_hull_of_mem_sidesAlong hs₀
        (θ := 1 / 2 + r * c) (by rcases hc with rfl | rfl <;> constructor <;> linarith [hr.1, hr.2]))
      convert hmem using 1
      simp only [hx, hD, Prod.fst_add, Prod.smul_fst]
      module)
  by_cases hD1 : D.1 = 0
  · have hd2 : D.2 ≠ 0 := fun h0 => h.edge_ne_zero s (Prod.ext hD1 h0)
    have vert : ∀ y : Trace.Space, y.1 = 0 → y = (y.2 / D.2) • D := fun y hy =>
      Prod.ext (by rw [hy, Prod.smul_fst, hD1, smul_zero]) (by simp [div_mul_cancel₀ _ hd2])
    choose α hα hα' using hn
    obtain ⟨i, k, hik, u, hi, hk⟩ : ∃ i k, i ≠ k ∧
        ∃ u : ℝ × ℝ, (n i).1 = α i • u ∧ (n k).1 = α k • u := by
      rcases hα' 0 with a | a <;> rcases hα' 1 with b | b <;> rcases hα' 2 with c | c <;>
        first
        | exact ⟨0, 1, by decide, _, a, b⟩
        | exact ⟨0, 2, by decide, _, a, c⟩
        | exact ⟨1, 2, by decide, _, b, c⟩
    have pos : ∀ j l, j ≠ l → α j = 0 → ∀ u : ℝ × ℝ, (n j).1 = α j • u → False :=
      fun j l hjl h0 u hj => one_ne_zero (hmeet j l hjl 0 ((n j).2 / D.2) 1 0 zero_le_one le_rfl
        (by rw [zero_smul, one_smul, zero_smul, zero_add, add_zero]
            exact vert _ (by rw [hj, h0, zero_smul])))
    have hi0 : α i ≠ 0 := fun h0 => pos i k hik h0 u hi
    have hk0 : α k ≠ 0 := fun h0 => pos k i hik.symm h0 u hk
    have hv := vert (α k • n i - α i • n k)
      (by rw [Prod.fst_sub, Prod.smul_fst, Prod.smul_fst, hi, hk, smul_smul, smul_smul, mul_comm,
        sub_self])
    refine hk0 (hmeet i k hik 0 ((α k • n i - α i • n k).2 / D.2) _ _ (hα k) (hα i) ?_)
    rw [← hv]
    module
  · have hspan : ∃ c₁ c₂ : ℝ, u₁ = c₁ • D.1 ∧ u₂ = c₂ • D.1 ∨
        (∀ i, ∃ k : ℝ, (n i).1 = k • D.1) := by
      obtain ⟨a, ha, ha'⟩ := hedge 1 (Or.inl rfl)
      obtain ⟨b, hb, hb'⟩ := hedge (-1) (Or.inr rfl)
      rw [one_smul] at ha'
      rw [neg_one_smul] at hb'
      have ha0 : a ≠ 0 := fun h0 => hD1 (by rcases ha' with h | h <;> rw [h, h0, zero_smul])
      have hb0 : b ≠ 0 := fun h0 =>
        hD1 (neg_eq_zero.1 (by rcases hb' with h | h <;> rw [h, h0, zero_smul]))
      have same : ∀ u : ℝ × ℝ, D.1 = a • u → -D.1 = b • u → False := fun u h1 h2 => by
        have : (a + b) • u = 0 := by rw [add_smul, ← h1, ← h2, add_neg_cancel]
        rcases smul_eq_zero.1 this with h | h
        · exact ha0 (le_antisymm (by linarith) ha)
        · exact hD1 (by rw [h1, h, smul_zero])
      rcases ha' with h1 | h1 <;> rcases hb' with h2 | h2
      · exact (same _ h1 h2).elim
      · exact ⟨a⁻¹, -b⁻¹, Or.inl ⟨by rw [h1, inv_smul_smul₀ ha0],
          by rw [neg_smul, ← smul_neg, h2, inv_smul_smul₀ hb0]⟩⟩
      · exact ⟨-b⁻¹, a⁻¹, Or.inl ⟨by rw [neg_smul, ← smul_neg, h2, inv_smul_smul₀ hb0],
          by rw [h1, inv_smul_smul₀ ha0]⟩⟩
      · exact (same _ h1 h2).elim
    have hk : ∀ i, ∃ k : ℝ, (n i).1 = k • D.1 := by
      obtain ⟨c₁, c₂, ⟨h₁, h₂⟩ | h⟩ := hspan
      · intro i
        obtain ⟨α, -, hi | hi⟩ := hn i
        exacts [⟨α * c₁, by rw [hi, h₁, smul_smul]⟩, ⟨α * c₂, by rw [hi, h₂, smul_smul]⟩]
      · exact h
    refine no_three_pages_in_plane (h.edge_ne_zero s) (u := D) (v := ((0, 0), 1)) n (fun i => ?_)
      ⟨1, 0, by simp [hD]⟩ hmeet
    obtain ⟨k, hk⟩ := hk i
    exact ⟨k, (n i).2 - k * D.2, Prod.ext (Prod.ext (by simp [hk]) (by simp [hk])) (by simp)⟩

/-- A binding of a piece of discs between thin webs is upright. -/
theorem fst_eq_of_binding (hU : StrictConvex ℝ U)
    (hP : ∀ x ∈ P.support,
      Nonempty (connectedComponentIn P.support x ≃ₜ Metric.closedBall (0 : ℝ × ℝ) 1))
    (hW : P.IsRealizedBy U W) (hΓ : ∀ e, Γ.thickness e = 1)
    {s : Fin W.numTriangles × Fin 3} (hs : IsBinding W.vertex s) :
    (tail W.vertex s).1 = (head W.vertex s).1 := by
  classical
  have h := IsSpatial.of_isEmbedded W.embedded
  set x := tail W.vertex s + (1 / 2 : ℝ) • (head W.vertex s - tail W.vertex s) with hx
  have hxmem : ∀ s' ∈ sidesAlong W.vertex s, x ∈ convexHull ℝ (range (W.vertex s'.1)) :=
    fun s' hs' => IsSpatial.mem_hull_of_mem_sidesAlong hs' ⟨by norm_num, by norm_num⟩
  by_cases hin : ∀ s' ∈ sidesAlong W.vertex s, ∀ i, (W.vertex s'.1 i).1 ∈ U
  · exfalso
    obtain ⟨a, b, c, hab, hac, hbc, he⟩ := Finset.card_eq_three.1 hs
    have ha : a ∈ sidesAlong W.vertex s := by simp [he]
    have hb : b ∈ sidesAlong W.vertex s := by simp [he]
    have hc : c ∈ sidesAlong W.vertex s := by simp [he]
    obtain ⟨φ, hφc, hφi⟩ := exists_planeMap hP (hull_subset_support hW (hin a ha) (hxmem a ha))
    have sub : ∀ s' ∈ sidesAlong W.vertex s,
        convexHull ℝ (range (W.vertex s'.1)) ⊆ connectedComponentIn P.support x := fun s' hs' =>
      (convex_convexHull ℝ _).isPreconnected.subset_connectedComponentIn (hxmem s' hs')
        (hull_subset_support hW (hin s' hs'))
    have hsub := union_subset (union_subset (sub a ha) (sub b hb)) (sub c hc)
    exact false_of_three_sheets h ha hb hc hab hac hbc (hφc.mono hsub) (hφi.mono hsub)
  by_contra hne
  push Not at hin
  obtain ⟨s₁, hs₁, hout⟩ := hin
  obtain ⟨s₂, hs₂, hins⟩ : ∃ s₂ ∈ sidesAlong W.vertex s, ∀ i, (W.vertex s₂.1 i).1 ∈ U := by
    by_contra hno
    push Not at hno
    exact false_of_three_walls hW hΓ hs hno
  have hends : (tail W.vertex s).1 ∈ U ∧ (head W.vertex s).1 ∈ U := by
    rcases Sym2.eq_iff.1 (Finset.mem_filter.1 hs₂).2 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      rw [← h1, ← h2]
    exacts [⟨hins _, hins _⟩, ⟨hins _, hins _⟩]
  refine (hW.2.1 _ hout (hxmem s₁ hs₁)).1.2
    (hU.openSegment_subset hends.1 hends.2 hne ⟨1 / 2, 1 / 2, by norm_num, by norm_num,
      by norm_num, ?_⟩)
  simp only [hx, Prod.fst_add, Prod.smul_fst, Prod.fst_sub]
  module

/-- **No bindings.**  A foam that realises a piece of discs above a web of thickness one has no
binding. -/
theorem not_isBinding_of_discs (hU : StrictConvex ℝ U)
    (hP : ∀ x ∈ P.support,
      Nonempty (connectedComponentIn P.support x ≃ₜ Metric.closedBall (0 : ℝ × ℝ) 1))
    (hW : P.IsRealizedBy U W) (hΓ : ∀ e, Γ.thickness e = 1)
    (s : Fin W.numTriangles × Fin 3) : ¬ IsBinding W.vertex s := by
  classical
  intro hs
  have h := IsSpatial.of_isEmbedded W.embedded
  -- the lowest end of a binding
  set S := (points W.vertex).filter fun v => ∃ s, IsBinding W.vertex s ∧ v ∈ edge W.vertex s
  obtain ⟨v, hvS, hmin⟩ := S.exists_min_image (fun v => v.2)
    ⟨tail W.vertex s, Finset.mem_filter.2 ⟨Finset.mem_image.2 ⟨s, Finset.mem_univ _, rfl⟩, s, hs,
      Sym2.mem_mk_left _ _⟩⟩
  obtain ⟨hv, s, hs, hve⟩ := Finset.mem_filter.1 hvS
  obtain ⟨w, hw⟩ := hve
  have hpt : ∀ {a b : Trace.Space} {u}, edge W.vertex u = s(a, b) → b ∈ points W.vertex := fun {a b u} hu => by
    rcases Sym2.eq_iff.1 hu with ⟨-, h2⟩ | ⟨h1, -⟩
    exacts [Finset.mem_image.2 ⟨(u.1, u.2 + 1), Finset.mem_univ _, h2⟩,
      Finset.mem_image.2 ⟨u, Finset.mem_univ _, h1⟩]
  -- every binding at the lowest end goes straight up
  have up : ∀ {u w'}, IsBinding W.vertex u → edge W.vertex u = s(v, w') →
      w'.1 = v.1 ∧ v.2 < w'.2 := by
    intro u w' hu he
    have h1 : w'.1 = v.1 := by
      have := fst_eq_of_binding hU hP hW hΓ hu
      rcases Sym2.eq_iff.1 he with ⟨a, b⟩ | ⟨a, b⟩ <;> rw [← a, ← b]
      exacts [this.symm, this]
    have hle := hmin w' (Finset.mem_filter.2 ⟨hpt he, u, hu, he ▸ Sym2.mem_mk_right _ _⟩)
    exact ⟨h1, lt_of_le_of_ne hle fun e => Foam.ne_of_edge_eq he (Prod.ext h1.symm e)⟩
  obtain ⟨hw1, hw2⟩ := up hs hw
  have htri : ∀ u ∈ sidesAlong W.vertex s,
      v ∈ range (W.vertex u.1) ∧ w ∈ range (W.vertex u.1) := fun u hu => by
    rcases Sym2.eq_iff.1 ((Finset.mem_filter.1 hu).2.trans hw) with ⟨a, b⟩ | ⟨a, b⟩ <;>
      rw [← a, ← b]
    exacts [⟨mem_range_self _, mem_range_self _⟩, ⟨mem_range_self _, mem_range_self _⟩]
  rcases eq_or_lt_of_le (W.mem_slab v hv).1 with hv0 | hv0
  · -- in the lower plane the collar has one triangle for each segment at the point
    obtain ⟨ε, hε, fan, hfan, hcov⟩ := W.lower_collar
    have key : ∀ u ∈ sidesAlong W.vertex s, ∃ e,
        (Γ.tail e = v.1 ∧ u.1 = fan (e, 1)) ∨ (Γ.head e = v.1 ∧ u.1 = fan (e, 3)) := by
      intro u hu
      obtain ⟨⟨i, hi⟩, j, hj⟩ := htri u hu
      obtain ⟨⟨e, c⟩, hec⟩ := hcov u.1 i (by rw [hi]; exact hv0.symm)
      obtain ⟨r, hr⟩ := (hfan e c).2
      rw [← hec] at hi hj
      rw [← sub_add_cancel i r, hr] at hi
      rw [← sub_add_cancel j r, hr] at hj
      generalize i - r = i at hi
      generalize j - r = j at hj
      have hmid : ∀ y : ℝ × ℝ, y = Γ.head e ∨ y = Γ.tail e →
          (1 / 2 : ℝ) • (Γ.head e + Γ.tail e) ≠ y := by
        rintro y (rfl | rfl) hy <;> refine Γ.tail_ne_head e ?_
        · linear_combination (norm := module) (2 : ℝ) • hy
        · linear_combination (norm := module) (-2 : ℝ) • hy
      refine ⟨e, ?_⟩
      have hv' : v.1 = Γ.head e ∨ v.1 = Γ.tail e := by
        subst hi
        fin_cases c <;> fin_cases i <;> simp [collarFan] at hv0 ⊢ <;> linarith [hε.1]
      have hne := hmid _ hv'
      subst hi
      subst hj
      rw [← hec]
      fin_cases c <;> fin_cases i <;> fin_cases j <;>
        simp [collarFan, (Γ.tail_ne_head e), (Γ.tail_ne_head e).symm] at hv0 hw1 hw2 hne ⊢ <;>
        first | linarith [hε.1] | exact absurd hw1 hne
    choose g hg using key
    have hinj : ∀ u₁ hu₁ u₂ hu₂, g u₁ hu₁ = g u₂ hu₂ → u₁ = u₂ := by
      intro u₁ hu₁ u₂ hu₂ e
      refine h.side_ext ((Finset.mem_filter.1 hu₁).2.trans (Finset.mem_filter.1 hu₂).2.symm) ?_
      rcases hg u₁ hu₁ with ⟨a, b⟩ | ⟨a, b⟩ <;> rcases hg u₂ hu₂ with ⟨a', b'⟩ | ⟨a', b'⟩ <;>
        rw [e] at a b
      · rw [b, b']
      · exact absurd (a.trans a'.symm) (Γ.tail_ne_head _)
      · exact absurd (a'.trans a.symm) (Γ.tail_ne_head _)
      · rw [b, b']
    have hle := (Finset.card_le_card_of_injOn (t := Finset.univ.filter fun e =>
        Γ.tail e = v.1 ∨ Γ.head e = v.1)
      (fun u : {u // u ∈ sidesAlong W.vertex s} => g u.1 u.2) (s := Finset.univ)
      (fun u _ => Finset.mem_filter.2 ⟨Finset.mem_univ _,
        (hg u.1 u.2).imp And.left And.left⟩)
      (fun u _ u' _ e => Subtype.ext (hinj _ _ _ _ e))).trans (card_segments_at_le hΓ v.1)
    rw [Finset.card_univ, Fintype.card_coe, hs] at hle
    omega
  · -- above it a second binding leaves the point
    have hlink : IsInteriorLink (linkGraph W.vertex v) := by
      refine (W.link v hv).resolve_right fun hb => ?_
      obtain ⟨b, hb, hvb⟩ := (W.toFoam.isBoundaryLink_iff hv).1 hb
      have hw1' := (W.mem_slab w (hpt hw)).2
      rcases W.boundary_mem_planes b hb with ⟨a, c⟩ | ⟨a, c⟩ <;>
        rcases Sym2.mem_iff.1 hvb with e | e <;> subst e <;> linarith
    have hz : (⟨w, s, hw⟩ : neighbours W.vertex v) ∈ branchPoints (linkGraph W.vertex v) :=
      (ncard_linkGraph_neighborSet W.toFoam (z := ⟨w, s, hw⟩) hw).trans hs
    have : Finite (neighbours W.vertex v) := (Foam.finite_neighbours W.toFoam v).to_subtype
    obtain ⟨⟨w', u, hu⟩, hz', hne⟩ := Set.exists_ne_of_one_lt_ncard (show
        1 < (branchPoints (linkGraph W.vertex v)).ncard by
      have h0 : (branchPoints (linkGraph W.vertex v)).ncard ≠ 0 := fun h0 =>
        Set.notMem_empty _ ((Set.ncard_eq_zero (Set.toFinite _)).1 h0 ▸ hz)
      rcases hlink.2.2.2.1 with h | h | h <;> omega) ⟨w, s, hw⟩
    have hub : IsBinding W.vertex u :=
      (ncard_linkGraph_neighborSet W.toFoam (z := ⟨w', u, hu⟩) hu).symm.trans hz'
    obtain ⟨hw1', hw2'⟩ := up hub hu
    -- two bindings straight up from one point: the shorter ends inside the longer
    have overlap : ∀ {u₁ : Fin W.numTriangles × Fin 3} {a b : Trace.Space},
        edge W.vertex u₁ = s(v, a) → a.1 = v.1 → b.1 = v.1 → b ∈ points W.vertex →
        v.2 < b.2 → b.2 < a.2 → False := by
      intro u₁ a b he ha hb hbp hvb hba
      obtain ⟨θ, hθ, hbe⟩ : ∃ θ ∈ Ioo (0 : ℝ) 1,
          tail W.vertex u₁ + θ • (head W.vertex u₁ - tail W.vertex u₁) = b := by
        have hd : 0 < a.2 - v.2 := by linarith
        rcases Sym2.eq_iff.1 he with ⟨e1, e2⟩ | ⟨e1, e2⟩
        · refine ⟨(b.2 - v.2) / (a.2 - v.2), ⟨by positivity [hvb],
            (div_lt_one hd).2 (by linarith)⟩, ?_⟩
          rw [e1, e2]
          exact Prod.ext (by simp [ha, hb]) (by simp [div_mul_cancel₀ _ hd.ne'])
        · refine ⟨(a.2 - b.2) / (a.2 - v.2), ⟨by positivity [hba],
            (div_lt_one hd).2 (by linarith)⟩, ?_⟩
          rw [e1, e2]
          refine Prod.ext (by simp [ha, hb]) ?_
          simp only [Prod.snd_add, Prod.smul_snd, Prod.snd_sub, smul_eq_mul]
          field_simp
          ring
      obtain ⟨⟨t, k⟩, -, rfl⟩ := Finset.mem_image.1 hbp
      obtain ⟨u', hu', hut⟩ : ∃ u' ∈ sidesAlong W.vertex u₁, u'.1 = t :=
        h.exists_side_of_mem hθ (by rw [hbe]; exact subset_convexHull ℝ _ (mem_range_self k))
      obtain ⟨ω, hω1, -, hpos, hωe⟩ := IsSpatial.eventually_step_eq hu' hθ 0 (b := 0)
      obtain ⟨r, h1, h2⟩ := hpos.exists
      have he := hωe r
      simp only [zero_smul, add_zero, smul_zero, hbe] at he
      subst hut
      have e := h.weights_unique u'.1 (hω1 r) (w' := Pi.single k 1) (by simp)
        (he.trans (by simp [comb, Pi.single_apply]))
      rcases eq_or_ne u'.2 k with hk | hk
      · have := congrFun e (u'.2 + 1)
        rw [Pi.single_eq_of_ne (by omega)] at this
        exact h2.ne' this
      · have := congrFun e u'.2
        rw [Pi.single_eq_of_ne hk] at this
        exact h1.ne' this
    rcases lt_trichotomy w'.2 w.2 with hlt | heq | hgt
    · exact overlap hw hw1 hw1' (hpt hu) hw2' hlt
    · exact hne (Subtype.ext (Prod.ext (hw1'.trans hw1.symm) heq))
    · exact overlap hu hw1' hw1 (hpt hw) hw2 hgt

end FloerLinks.RootValue
