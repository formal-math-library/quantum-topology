/-
A band diagram as the closure of a system of strands.
-/
import Canon.Lemmas.Jordan.ArcChain
import Canon.Lemmas.MarkedSurface.StateSum.TransverseParts
import Canon.Lemmas.FurtherNotions.Band.StrandLoop
import Canon.Lemmas.FurtherNotions.Bracelet.Ring
import Canon.Lemmas.FurtherNotions.LoopClass.Push

/-!
# Band diagrams and systems of strands

A band diagram of a loop `L`, drawn in the interior of an annular neighbourhood of `L`, is cut by
the line over the angle `π` into strands: the strand `i` runs along the level circle of the `i`-th
height to the gap, over the gap along the `i`-th joining arc, and on along the level circle of the
`σ i`-th height.  In logarithmic polar coordinates these are strands through the strip `|im z| ≤ π`.

* `FurtherNotions.eventually_mem_of_planarAt_cross`: two crossing lines inside a curve diagram are all
  of the diagram near the crossing, so that no third line passes through it.
* `FurtherNotions.exists_isStrandSystem`: the system of strands of a band diagram.
-/

open Set Topology MarkedSurface
open scoped Real

namespace FurtherNotions

variable {S : Type*} [TopologicalSpace S]

/-! ### Two crossing lines inside a diagram -/

/-- A cross inside a set which is a line or a cross is all of it near the crossing. -/
theorem eventually_mem_of_planarAt_cross {A X : Set S} {p : S}
    (hA : PlanarAt A p {z | z.im = 0} ∨ PlanarAt A p cross) (hXA : X ⊆ A)
    (hX : PlanarAt X p cross) : ∀ᶠ x in 𝓝 p, x ∈ A → x ∈ X := by
  classical
  have h4 : ({1, Complex.I, -1, -Complex.I} : Finset ℂ).card = 4 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair] <;>
      norm_num [Complex.ext_iff]
  -- `A` is a star with at most four rays
  obtain ⟨D, hD1, hDcard, e, hpe, hp0, hAe⟩ : ∃ D : Finset ℂ, (∀ u ∈ D, ‖u‖ = 1) ∧ D.card ≤ 4 ∧
      PlanarAt A p (MarkedSurface.star D) := by
    rcases hA with h | h
    · refine ⟨{1, -1}, by simp, Finset.card_le_two.trans (by norm_num), ?_⟩
      rw [line_eq_rays] at h
      exact h
    · refine ⟨{1, Complex.I, -1, -Complex.I}, by simp, h4.le, ?_⟩
      rw [cross, cross_eq_rays] at h
      exact h
  rw [image_inter_source_eq_iff] at hAe
  have hX' : PlanarAt X p (MarkedSurface.star {1, Complex.I, -1, -Complex.I}) := by
    rw [cross, cross_eq_rays] at hX
    exact hX
  have hchart : IsStarChart A p D e.source fun x => id (e x) :=
    isStarChart_of_isometry isometry_id e hpe hp0 hAe
  obtain ⟨D', hD'sub, -, δ, hδ, hiff⟩ :=
    hchart.exists_subset_of_hasArcs hD1 hXA (hX'.hasArcs (by simp))
  -- near `p`, in the same chart, the cross is the star on some of these rays: count them
  have hmem : p ∈ e.source ∩ e ⁻¹' Metric.ball 0 δ :=
    ⟨hpe, by rw [mem_preimage, hp0]; exact Metric.mem_ball_self hδ⟩
  obtain ⟨e', hpe', hp0', hXe', -⟩ := exists_chart_of_forall_of_isOpen e hpe
    (e.isOpen_inter_preimage Metric.isOpen_ball) hmem (Homeomorph.refl ℂ)
    (K₁ := X) (K₂ := X) (A₁ := MarkedSurface.star D') (A₂ := MarkedSurface.star D')
    (fun x hx hxU => hiff x hx (by simpa using hxU.2))
    (fun x hx hxU => hiff x hx (by simpa using hxU.2))
  obtain ⟨eX, hpeX, hp0X, hXe⟩ := hX'
  have hcard : D'.card = 4 := (card_eq_of_charts (fun u hu => hD1 u (hD'sub hu)) (by simp) e' eX
    hpe' (hp0'.trans hp0) hXe' hpeX hp0X hXe).trans h4
  have hD' : D' = D := Finset.eq_of_subset_of_card_le hD'sub (hDcard.trans hcard.ge)
  subst hD'
  filter_upwards [(e.isOpen_inter_preimage Metric.isOpen_ball).mem_nhds hmem] with x hx hxA
  exact (hiff x hx.1 (by simpa using hx.2)).2 ((hAe x hx.1).1 hxA)

/-! ### The strip as a chart -/

open Bracelet

/-- The absolute value of the argument of `exp (a i)` is `|a|`. -/
theorem abs_arg_exp {a : ℝ} (ha : |a| ≤ π) : |(Circle.exp a : ℂ).arg| = |a| := by
  rcases (abs_le.1 ha).1.eq_or_lt with h | h
  · rw [← h, Circle.coe_exp, abs_neg]
    simp [Complex.exp_neg]
  · rw [Circle.arg_exp h (abs_le.1 ha).2]

/-- In logarithmic polar coordinates the map of the ring is the map of the annulus. -/
theorem ringMap_exp {S : Type*} (φ : Circle × ℝ → S) {y a : ℝ} (hy : -2 < y) :
    ringMap φ (Complex.exp ⟨Real.log (y + 2), a⟩) = φ (Circle.exp a, y) := by
  have h1 : Complex.exp ⟨Real.log (y + 2), a⟩ = ((y + 2 : ℝ) : ℂ) * (Circle.exp a : ℂ) := by
    rw [Circle.coe_exp, Complex.mk_eq_add_mul_I, Complex.exp_add, ← Complex.ofReal_exp,
      Real.exp_log (by linarith)]
  rw [h1, ringMap_mul φ hy]

/-- The open strip, in logarithmic polar coordinates, as a chart of the annular neighbourhood. -/
theorem exists_stripChart {M L : Set S} {φ : Circle × ℝ → S} (hφ : IsAnnularNeighbourhood M L φ) :
    ∃ W : OpenPartialHomeomorph ℂ S,
      (∀ w, w ∈ W.source ↔ |w.im| < π ∧ Complex.exp w ∈ ring) ∧
      ∀ w ∈ W.source, W w = ringMap φ (Complex.exp w) := by
  obtain ⟨e, -, het, hes⟩ := exists_ringChart hφ
  have hsource : ∀ w, w ∈ (Complex.expOpenPartialHomeomorph.trans e.symm).source ↔
      |w.im| < π ∧ Complex.exp w ∈ ring := fun w => by
    rw [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source, het, abs_lt]
    rfl
  exact ⟨_, hsource, fun w hw => hes _ ((hsource w).1 hw).2⟩

/-- A vertical segment of the plane is an arc. -/
theorem isArc_vertical {a y₁ y₂ : ℝ} (h : y₁ < y₂) :
    Jordan.IsArc {z : ℂ | z.re = a ∧ z.im ∈ Icc y₁ y₂} ⟨a, y₁⟩ ⟨a, y₂⟩ := by
  have h1 : {z : ℂ | z.re = a ∧ z.im ∈ Icc y₁ y₂} = (fun y : ℝ => (⟨a, y⟩ : ℂ)) '' Icc y₁ y₂ := by
    ext z
    exact ⟨fun hz => ⟨z.im, hz.2, Complex.ext hz.1.symm rfl⟩, by
      rintro ⟨y, hy, rfl⟩
      exact ⟨rfl, hy⟩⟩
  rw [h1]
  refine Jordan.IsArc.of_Icc h (Continuous.continuousOn ?_) fun y _ y' _ e => congrArg Complex.im e
  have h2 : (fun y : ℝ => (⟨a, y⟩ : ℂ)) = fun y : ℝ => (a : ℂ) + y * Complex.I := by
    funext y
    exact Complex.mk_eq_add_mul_I a y
  rw [h2]
  fun_prop

open LoopClass in
/-- **A band diagram is the closure of a system of strands.**  A band diagram for `σ` in the
interior of an annular neighbourhood is the image, under the exponential function and the
parametrisation of the neighbourhood by a ring, of a system of strands for `σ`, whose ends are the
logarithms of the distances `t i + 2` of the level circles of the heights `t i` from the origin. -/
theorem exists_isStrandSystem [T2Space S] {M L : Set S} {φ : Circle × ℝ → S} {θ θ' : ℝ} {k : ℕ}
    {t : Fin k → ℝ} {σ : Equiv.Perm (Fin k)} {γ : Fin k → unitInterval → S} {D : Set S}
    (h : IsOpenBandDiagram M L φ θ θ' t σ γ D) :
    ∃ E : Fin k → Set ℂ, IsStrandSystem θ' (fun i => Real.log (t i + 2)) σ E ∧
      (∀ i, Complex.exp '' E i ⊆ ring) ∧ D = ringMap φ '' ⋃ i, Complex.exp '' E i := by
  obtain ⟨W, hWs, hW⟩ := exists_stripChart h.isAnnularNeighbourhood
  have hπ := Real.pi_pos
  have hθ := h.pos
  have hθ' := h.lt
  have hθ'π := h.lt_pi
  set x : Fin k → ℝ := fun i => Real.log (t i + 2)
  have hx : StrictMono x := fun i j hij =>
    Real.log_lt_log (by linarith [(h.mem_Ioo i).1]) (by linarith [h.strictMono hij])
  -- the points of the strip over the annulus
  have hexp : ∀ {y : ℝ} (a : ℝ), y ∈ Ioo (-1 : ℝ) 1 → Complex.exp ⟨Real.log (y + 2), a⟩ ∈ ring :=
    fun {y} a hy => by
      change 1 < ‖_‖ ∧ ‖_‖ < 3
      rw [Complex.norm_exp, Real.exp_log (by linarith [hy.1])]
      exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have hpt : ∀ {y a : ℝ}, |a| < π → y ∈ Ioo (-1 : ℝ) 1 →
      (⟨Real.log (y + 2), a⟩ : ℂ) ∈ W.source ∧ W ⟨Real.log (y + 2), a⟩ = φ (Circle.exp a, y) :=
    fun {y a} ha hy => by
      have h1 : (⟨Real.log (y + 2), a⟩ : ℂ) ∈ W.source := (hWs _).2 ⟨ha, hexp a hy⟩
      exact ⟨h1, (hW _ h1).trans (ringMap_exp φ (by linarith [hy.1]))⟩
  -- the joining arcs in the strip
  have hγ : ∀ i s, γ i s ∈ W.target ∧ |(W.symm (γ i s)).im| < θ' := fun i s => by
    obtain ⟨⟨u, y⟩, ⟨hu, hy⟩, e⟩ := h.arc_mem i s
    have h1 := hpt (a := (u : ℂ).arg) (hu.trans h.lt_pi) hy
    rw [Circle.exp_arg, e] at h1
    have h2 : W.symm (γ i s) = ⟨Real.log (y + 2), (u : ℂ).arg⟩ := by
      rw [← h1.2, W.left_inv h1.1]
    exact ⟨h1.2 ▸ W.map_source h1.1, by rw [h2]; exact hu⟩
  have hγ0 : ∀ i, W.symm (γ i 0) = ⟨x i, -θ⟩ := fun i => by
    have h1 := hpt (a := -θ) (by rw [abs_neg, abs_of_pos hθ]; linarith) (h.mem_Ioo i)
    rw [h.arc_zero, ← h1.2, W.left_inv h1.1]
  have hγ1 : ∀ i, W.symm (γ i 1) = ⟨x (σ i), θ⟩ := fun i => by
    have h1 := hpt (a := θ) (by rw [abs_of_pos hθ]; linarith) (h.mem_Ioo (σ i))
    rw [h.arc_one, ← h1.2, W.left_inv h1.1]
  set A : Fin k → Set ℂ := fun i => W.symm '' range (γ i)
  have hA : ∀ i, Jordan.IsArc (A i) ⟨x i, -θ⟩ ⟨x (σ i), θ⟩ := fun i => by
    have h1 := (Jordan.IsArc.of_path (⟨⟨γ i, h.continuous i⟩, rfl, rfl⟩ : Path (γ i 0) (γ i 1))
      (h.injective i)).image (f := W.symm) (W.continuousOn_symm.mono ?_) (W.symm.injOn.mono ?_)
    · rw [hγ0, hγ1] at h1
      exact h1
    all_goals
      rintro _ ⟨s, rfl⟩
      exact (hγ i s).1
  have hAW : ∀ {i w}, w ∈ A i → w ∈ W.source ∧ W w ∈ range (γ i) ∧ |w.im| < θ' := by
    rintro i _ ⟨_, ⟨s, rfl⟩, rfl⟩
    exact ⟨W.map_target (hγ i s).1, by rw [W.right_inv (hγ i s).1]; exact mem_range_self s,
      (hγ i s).2⟩
  have hAiff : ∀ {i w}, w ∈ W.source → (w ∈ A i ↔ W w ∈ range (γ i)) := fun {i w} hw =>
    ⟨fun h1 => (hAW h1).2.1, fun h1 => ⟨W w, h1, W.left_inv hw⟩⟩
  -- the joining arcs meet the strands only at their ends
  have hend : ∀ {i j w}, w ∈ A i → θ ≤ |w.im| → w.re = x j →
      w = ⟨x i, -θ⟩ ∨ w = ⟨x (σ i), θ⟩ := by
    intro i j w hw hwθ hwj
    have h1 := hpt (a := w.im) ((hAW hw).2.2.trans h.lt_pi) (h.mem_Ioo j)
    have h2 : (⟨Real.log (t j + 2), w.im⟩ : ℂ) = w := Complex.ext hwj.symm rfl
    rw [h2] at h1
    obtain ⟨_, ⟨s, rfl⟩, rfl⟩ := hw
    rw [W.right_inv (hγ i s).1] at h1
    have h3 : γ i s ∈ φ '' {q | θ ≤ |(q.1 : ℂ).arg| ∧ q.2 ∈ range t} := by
      rw [h1.2]
      refine mem_image_of_mem φ ⟨?_, mem_range_self j⟩
      rw [abs_arg_exp ((hγ i s).2.trans h.lt_pi).le]
      exact hwθ
    rcases h.arc_strand i s h3 with rfl | rfl
    · exact Or.inl (hγ0 i)
    · exact Or.inr (hγ1 i)
  set V : Fin k → Set ℂ := fun i => {z | z.re = x i ∧ z.im ∈ Icc (-π) (-θ)}
  set V' : Fin k → Set ℂ := fun i => {z | z.re = x (σ i) ∧ z.im ∈ Icc θ π}
  have hE : ∀ i, Jordan.IsArc (V i ∪ A i ∪ V' i) ⟨x i, -π⟩ ⟨x (σ i), π⟩ := fun i => by
    refine ((isArc_vertical (by linarith)).union (hA i) ?_).union (isArc_vertical (by linarith)) ?_
    · refine Subset.antisymm ?_ (singleton_subset_iff.2
        ⟨⟨rfl, by linarith, le_rfl⟩, (hA i).left_mem⟩)
      rintro w ⟨⟨h1, -, h2⟩, h3⟩
      rcases hend h3 (by rw [abs_of_neg (by linarith)]; linarith) h1 with h4 | h4
      · exact h4
      · rw [h4] at h2
        exact absurd h2 (by simp only; linarith)
    · refine Subset.antisymm ?_ (singleton_subset_iff.2
        ⟨Or.inr (hA i).right_mem, ⟨rfl, le_rfl, by linarith⟩⟩)
      rintro w ⟨⟨-, -, h1⟩ | h1, h2, h3, -⟩
      · linarith
      · rcases hend h1 (by rw [abs_of_pos (by linarith)]; exact h3) h2 with h4 | h4
        · rw [h4] at h3
          exact absurd h3 (by simp only; linarith)
        · exact h4
  -- the vertical parts do not meet the other strands
  have hV : ∀ {i j w}, w ∈ V i ∪ V' i → w ∈ V j ∪ A j ∪ V' j → i = j := by
    rintro i j w (⟨h1, -, h2⟩ | ⟨h1, h2, -⟩) ((⟨h3, -, h4⟩ | h3) | ⟨h3, h4, -⟩)
    · exact hx.injective (h1.symm.trans h3)
    · rcases hend h3 (by rw [abs_of_neg (by linarith)]; linarith) h1 with h4 | h4
      · exact hx.injective (h1.symm.trans (by rw [h4]))
      · rw [h4] at h2
        exact absurd h2 (by simp only; linarith)
    · linarith
    · linarith
    · rcases hend h3 (by rw [abs_of_pos (by linarith)]; exact h2) h1 with h4 | h4
      · rw [h4] at h2
        exact absurd h2 (by simp only; linarith)
      · exact σ.injective (hx.injective (h1.symm.trans (by rw [h4])))
    · exact σ.injective (hx.injective (h1.symm.trans h3))
  have hEV : ∀ {i w}, w ∈ V i ∪ A i ∪ V' i → w ∈ V i ∪ V' i ∨ w ∈ A i := by
    rintro i w ((h1 | h1) | h1)
    exacts [Or.inl (Or.inl h1), Or.inr h1, Or.inl (Or.inr h1)]
  have hEA : ∀ {i j w}, i ≠ j → w ∈ V i ∪ A i ∪ V' i → w ∈ V j ∪ A j ∪ V' j → w ∈ A i :=
    fun hij hi hj => (hEV hi).resolve_left fun h1 => hij (hV h1 hj)
  have hM : ∀ {i w}, w ∈ A i → W w ∉ M := fun {i w} hw hWM => by
    obtain ⟨s, hs⟩ := (hAW hw).2.1
    obtain ⟨q, ⟨-, hq⟩, e⟩ := h.arc_mem i s
    exact disjoint_left.1 h.isAnnularNeighbourhood.2.2.1
      (mem_image_of_mem φ ⟨mem_univ q.1, Ioo_subset_Icc_self hq⟩) (e.trans hs ▸ hWM)
  have hVc : ∀ i, IsClosed (V i ∪ V' i) := fun i =>
    ((isClosed_eq Complex.continuous_re continuous_const).inter
      (isClosed_Icc.preimage Complex.continuous_im)).union
      ((isClosed_eq Complex.continuous_re continuous_const).inter
        (isClosed_Icc.preimage Complex.continuous_im))
  refine ⟨fun i => V i ∪ A i ∪ V' i, ⟨hx, fun i => ⟨by linarith, h.lt_pi, hE i, ?_, ?_, ?_⟩,
    fun i j hij p hp q hq => ?_, fun i j hij p hp => ?_, fun i j l hij hil hjl p hp hpl => ?_⟩,
    ?_, ?_⟩
  · rintro z ((⟨-, h1, h2⟩ | h1) | ⟨-, h1, h2⟩)
    · exact abs_le.2 ⟨h1, by linarith⟩
    · exact ((hAW h1).2.2.trans h.lt_pi).le
    · exact abs_le.2 ⟨by linarith, h2⟩
  · rintro z ((⟨h1, -, -⟩ | h1) | ⟨-, h1, -⟩) h2
    · exact h1
    · linarith [(abs_lt.1 (hAW h1).2.2).1]
    · linarith
  · rintro z ((⟨-, -, h1⟩ | h1) | ⟨h1, -, -⟩) h2
    · linarith
    · linarith [(abs_lt.1 (hAW h1).2.2).2]
    · exact h1
  · have h1 := hAW (hEA hij hp.1 hp.2)
    have h2 := hAW (hEA hij.symm hp.2 hp.1)
    have h3 := hAW (hEA hij hq.1 hq.2)
    have h4 := hAW (hEA hij.symm hq.2 hq.1)
    exact W.injOn h1.1 h3.1 (h.subsingleton i j hij ⟨h1.2.1, h2.2.1⟩ ⟨h3.2.1, h4.2.1⟩)
  · have h1 := hEA hij hp.1 hp.2
    have h2 := hEA hij.symm hp.2 hp.1
    obtain ⟨f, hpf, hf0, hfi, hfj⟩ := (h.transverse i j hij).1 (W p) ⟨(hAW h1).2.1, (hAW h2).2.1⟩
      (hM h1)
    rw [image_inter_source_eq_iff] at hfi hfj
    have h3 : CrossesAt (A i) (A j) p := by
      refine ⟨W.trans f, ⟨(hAW h1).1, hpf⟩, hf0, ?_, ?_⟩ <;> rw [image_inter_source_eq_iff]
      · exact fun w hw => (hAiff hw.1).trans (hfi _ hw.2)
      · exact fun w hw => (hAiff hw.1).trans (hfj _ hw.2)
    refine h3.of_inter_eq ((hVc i).union (hVc j)).isOpen_compl (fun h4 => hij ?_) ?_ ?_
    · exact h4.elim (fun h4 => hV h4 hp.2) fun h4 => (hV h4 hp.1).symm
    · ext w
      exact ⟨fun hw => ⟨Or.inl (Or.inr hw.1), hw.2⟩, fun hw =>
        ⟨(hEV hw.1).resolve_left fun h4 => hw.2 (Or.inl h4), hw.2⟩⟩
    · ext w
      exact ⟨fun hw => ⟨Or.inl (Or.inr hw.1), hw.2⟩, fun hw =>
        ⟨(hEV hw.1).resolve_left fun h4 => hw.2 (Or.inr h4), hw.2⟩⟩
  · -- three joining arcs have no common point
    have h1 := hEA hij hp.1 hp.2
    have h2 := hEA hij.symm hp.2 hp.1
    have h3 := hEA hil.symm hpl hp.1
    obtain ⟨f, hpf, hf0, hfi, hfj⟩ := (h.transverse i j hij).1 (W p) ⟨(hAW h1).2.1, (hAW h2).2.1⟩
      (hM h1)
    rw [image_inter_source_eq_iff] at hfi hfj
    have hsub : ∀ i, range (γ i) ⊆ D := fun i => by
      rw [h.eq_union]
      exact (subset_iUnion (fun j => range (γ j)) i).trans subset_union_right
    have hcross : PlanarAt (range (γ i) ∪ range (γ j)) (W p) cross := by
      refine ⟨f, hpf, hf0, (image_inter_source_eq_iff f).2 fun w hw => ?_⟩
      exact (or_congr (hfi w hw) (hfj w hw)).trans or_comm
    have hev := eventually_mem_of_planarAt_cross
      (h.isCurveDiagram.unmarked (W p) (hsub i (hAW h1).2.1) (hM h1))
      (union_subset (hsub i) (hsub j)) hcross
    obtain ⟨s₀, hs₀⟩ := (hAW h3).2.1
    rw [← hs₀] at hev
    have hs : ∀ᶠ s in 𝓝[≠] s₀, False := by
      filter_upwards [mem_nhdsWithin_of_mem_nhds ((h.continuous l).continuousAt.eventually hev),
        self_mem_nhdsWithin] with s hs1 hs2
      refine hs2 (h.injective l ?_)
      rw [hs₀]
      rcases hs1 (hsub l (mem_range_self s)) with h4 | h4
      · exact h.subsingleton i l hil ⟨h4, mem_range_self s⟩ ⟨(hAW h1).2.1, (hAW h3).2.1⟩
      · exact h.subsingleton j l hjl ⟨h4, mem_range_self s⟩ ⟨(hAW h2).2.1, (hAW h3).2.1⟩
    exact hs.exists.choose_spec
  · rintro i _ ⟨w, (⟨h1, -⟩ | h1) | ⟨h1, -⟩, rfl⟩
    · rw [show w = ⟨x i, w.im⟩ from Complex.ext h1 rfl]
      exact hexp _ (h.mem_Ioo i)
    · exact ((hWs w).1 (hAW h1).1).2
    · rw [show w = ⟨x (σ i), w.im⟩ from Complex.ext h1 rfl]
      exact hexp _ (h.mem_Ioo (σ i))
  · have hvert : ∀ (j : Fin k) (a : ℝ), ringMap φ (Complex.exp ⟨x j, a⟩) = φ (Circle.exp a, t j) :=
      fun j a => ringMap_exp φ (by linarith [(h.mem_Ioo j).1])
    rw [h.eq_union]
    ext q
    constructor
    · rintro (⟨⟨u, _⟩, ⟨hu, ⟨j, rfl⟩⟩, rfl⟩ | hq)
      · have h1 := hvert j (u : ℂ).arg
        rw [Circle.exp_arg] at h1
        rw [← h1]
        refine mem_image_of_mem _ ?_
        rcases le_abs.1 hu with h2 | h2
        · refine mem_iUnion.2 ⟨σ.symm j, mem_image_of_mem _ (Or.inr ⟨?_, h2, Complex.arg_le_pi _⟩)⟩
          rw [σ.apply_symm_apply]
        · exact mem_iUnion.2 ⟨j, mem_image_of_mem _
            (Or.inl (Or.inl ⟨rfl, (Complex.neg_pi_lt_arg _).le, by linarith⟩))⟩
      · obtain ⟨j, s, rfl⟩ := mem_iUnion.1 hq
        refine ⟨Complex.exp (W.symm (γ j s)), mem_iUnion.2 ⟨j, mem_image_of_mem _ (Or.inl (Or.inr
          ⟨_, mem_range_self s, rfl⟩))⟩, ?_⟩
        rw [← hW _ (W.map_target (hγ j s).1), W.right_inv (hγ j s).1]
    · rintro ⟨_, h1, rfl⟩
      obtain ⟨i, w, (⟨h2, h3, h4⟩ | h2) | ⟨h2, h3, h4⟩, rfl⟩ := mem_iUnion.1 h1
      · left
        rw [show w = ⟨x i, w.im⟩ from Complex.ext h2 rfl, hvert]
        refine mem_image_of_mem φ ⟨?_, mem_range_self i⟩
        rw [abs_arg_exp (abs_le.2 ⟨h3, by linarith⟩), abs_of_neg (by linarith)]
        linarith
      · right
        rw [← hW w (hAW h2).1]
        exact mem_iUnion.2 ⟨i, (hAW h2).2.1⟩
      · left
        rw [show w = ⟨x (σ i), w.im⟩ from Complex.ext h2 rfl, hvert]
        refine mem_image_of_mem φ ⟨?_, mem_range_self (σ i)⟩
        rw [abs_arg_exp (abs_le.2 ⟨by linarith, h4⟩), abs_of_pos (by linarith)]
        exact h3

end FurtherNotions
