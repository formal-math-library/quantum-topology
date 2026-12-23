import Canon.Lemmas.Manifold3.PushedArc
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.Splitting.Basins
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Cones along the orbits of a flow

On a compact space let a flow have finitely many rest points and a function that increases along
the other orbits. A compact subset of a level, all of whose points come from one rest point below
the level, spans a cone along its orbits with apex the rest point. The cone over a circle is an
embedded disc, and the cone over an arc is a disc by which the arc is pushed below the level.

## Main definitions

* `Published3.Links.FlowCone.IsBase`: the compact sets over which the cones are taken.
* `Published3.Links.FlowCone.cone`: the cone.

## Main results

* `Published3.Links.FlowCone.IsBase.exists_disc`: the disc bounded by a circle.
* `Published3.Links.FlowCone.IsBase.isPushedArc`: an arc is pushed below the level.
-/

open Set Filter Function Topology

noncomputable section

namespace Published3.Links.FlowCone

open Canon

variable {Y : Type*} [TopologicalSpace Y] {ψ : ℝ → Y → Y} {g : Y → ℝ}
  {C A : Set Y} {p : Y} {c : ℝ}

/-- The set `A` lies in the level `c` of `g`, above the rest point `p`, and its points come
from `p`. -/
structure IsBase (ψ : ℝ → Y → Y) (g : Y → ℝ) (p : Y) (c : ℝ) (A : Set Y) : Prop where
  isCompact : IsCompact A
  tendsto : ∀ y ∈ A, Tendsto (fun t => ψ t y) atBot (𝓝 p)
  height_eq : ∀ y ∈ A, g y = c
  height_lt : g p < c

/-- The cone over the points `a x` with apex `p`, along the orbits: a point of height one is the
point `a x` itself, the others lie before it on its orbit, and those of height zero are `p`. -/
def cone (ψ : ℝ → Y → Y) (p : Y) {D : Type*} (h : D → ℝ) (a : D → Y) (x : D) : Y :=
  if h x = 0 then p else ψ (Real.log (h x)) (a x)

namespace IsBase

variable [T2Space Y] (hψ : IsLyapunovFlow ψ g C) (hp : p ∈ C) (hA : IsBase ψ g p c A)
include hψ hA

/-- The points of the base are no rest points. -/
theorem notMem {y : Y} (hy : y ∈ A) : y ∉ C := fun hyC => by
  have h := hA.tendsto y hy
  simp only [hψ.fixed y hyC] at h
  have := hA.height_lt
  rw [← tendsto_nhds_unique tendsto_const_nhds h, hA.height_eq y hy] at this
  exact lt_irrefl _ this

/-- Points of the base that have a point of their orbits in common are equal, at equal times. -/
theorem eq_and_eq {y y' : Y} (hy : y ∈ A) (hy' : y' ∈ A) {s t : ℝ} (h : ψ s y = ψ t y') :
    s = t ∧ y = y' := by
  have h1 : ψ (s - t) y = y' := by
    rw [sub_eq_neg_add, hψ.map_add, h, ← hψ.map_add, neg_add_cancel, hψ.map_zero]
  have h2 : s - t = 0 := by
    refine (hψ.strictMono y (hA.notMem hψ hy)).injective ?_
    simp only [h1, hψ.map_zero]
    rw [hA.height_eq y hy, hA.height_eq y' hy']
  rw [h2, hψ.map_zero] at h1
  exact ⟨sub_eq_zero.1 h2, h1⟩

include hp

/-- An orbit through the base does not reach the apex. -/
theorem flow_ne {y : Y} (hy : y ∈ A) (t : ℝ) : ψ t y ≠ p := fun h => by
  have h1 := congrArg (ψ (-t)) h
  rw [← hψ.map_add, neg_add_cancel, hψ.map_zero, hψ.fixed p hp] at h1
  exact hA.notMem hψ hy (h1 ▸ hp)

variable {D : Type*} {h : D → ℝ} {a : D → Y} {x x' : D}

/-- Points of a cone are equal only at equal heights and, off the apex, over equal points. -/
theorem cone_eq_cone (h0 : 0 ≤ h x) (h0' : 0 ≤ h x') (ha : h x ≠ 0 → a x ∈ A)
    (ha' : h x' ≠ 0 → a x' ∈ A) (he : cone ψ p h a x = cone ψ p h a x') :
    h x = h x' ∧ (h x ≠ 0 → a x = a x') := by
  unfold cone at he
  split_ifs at he with h1 h2 h2
  · exact ⟨h1.trans h2.symm, fun h => absurd h1 h⟩
  · exact absurd he.symm (hA.flow_ne hψ hp (ha' h2) _)
  · exact absurd he (hA.flow_ne hψ hp (ha h1) _)
  · obtain ⟨h3, h4⟩ := hA.eq_and_eq hψ (ha h1) (ha' h2) he
    exact ⟨Real.log_injOn_pos (h0.lt_of_ne' h1) (h0'.lt_of_ne' h2) h3, fun _ => h4⟩

omit hp in
/-- Up to height one a cone lies below the level of its base, which it meets at height one. -/
theorem height_cone (h0 : 0 ≤ h x) (h1 : h x ≤ 1) (ha : h x ≠ 0 → a x ∈ A) :
    g (cone ψ p h a x) ≤ c ∧ (c ≤ g (cone ψ p h a x) ↔ h x = 1) := by
  unfold cone
  split_ifs with hx
  · exact ⟨hA.height_lt.le, iff_of_false hA.height_lt.not_ge (by simp [hx])⟩
  · have hm := hψ.strictMono _ (hA.notMem hψ (ha hx))
    have hc : g (ψ 0 (a x)) = c := by rw [hψ.map_zero, hA.height_eq _ (ha hx)]
    have hpos := h0.lt_of_ne' hx
    have hle : Real.log (h x) ≤ 0 := Real.log_nonpos h0 h1
    refine ⟨(hm.monotone hle).trans_eq hc, ?_⟩
    rw [← hc]
    refine (hm.le_iff_le (a := 0) (b := Real.log (h x))).trans ?_
    exact (Real.log_nonneg_iff hpos).trans ⟨fun h => h1.antisymm h, fun h => h.ge⟩

end IsBase

variable [CompactSpace Y] [T2Space Y]

/-- Over a compact set of points that come from one rest point, the orbits come from it
uniformly. -/
theorem exists_forall_flow_mem (hψ : IsLyapunovFlow ψ g C) (hp : p ∈ C) (hA : IsCompact A)
    (hAp : ∀ y ∈ A, Tendsto (fun t => ψ t y) atBot (𝓝 p)) {U : Set Y} (hU : U ∈ 𝓝 p) :
    ∃ T : ℝ, ∀ t ≤ T, ∀ y ∈ A, ψ t y ∈ U := by
  by_contra! hcon
  have hge : ∀ y ∈ A, ∀ t, g p ≤ g (ψ t y) := fun y hy t => by
    have hm : Monotone fun t => g (ψ t y) := by
      by_cases hyC : y ∈ C
      · exact fun s t _ => by simp [hψ.fixed y hyC]
      · exact (hψ.strictMono y hyC).monotone
    exact hm.le_of_tendsto ((hψ.continuous_height.tendsto p).comp (hAp y hy)) t
  -- the orbits come close to `p` after a common time
  have hclose : ∀ N ∈ 𝓝 p, ∃ T : ℝ, ∀ y ∈ A, ∃ t, T ≤ t ∧ ψ t y ∈ N := fun N hN => by
    refine hA.induction_on (p := fun B => ∃ T : ℝ, ∀ y ∈ B, ∃ t, T ≤ t ∧ ψ t y ∈ N)
      ⟨0, fun y hy => absurd hy (notMem_empty y)⟩
      (fun B B' hB ⟨T, hT⟩ => ⟨T, fun y hy => hT y (hB hy)⟩)
      (fun B B' ⟨T, hT⟩ ⟨T', hT'⟩ => ⟨min T T', fun y hy => ?_⟩) fun y hy => ?_
    · rcases hy with hy | hy
      · obtain ⟨t, ht, h⟩ := hT y hy
        exact ⟨t, (min_le_left _ _).trans ht, h⟩
      · obtain ⟨t, ht, h⟩ := hT' y hy
        exact ⟨t, (min_le_right _ _).trans ht, h⟩
    · obtain ⟨T, hT⟩ := ((hAp y hy).eventually (interior_mem_nhds.2 hN)).exists
      exact ⟨_, mem_nhdsWithin_of_mem_nhds
        ((isOpen_interior.preimage (hψ.continuous_apply T)).mem_nhds hT),
        T, fun y' hy' => ⟨T, le_rfl, interior_subset hy'⟩⟩
  obtain ⟨V, hV, hpV, hVC, hVU⟩ := hψ.exists_isolating (b := p)
    (S := (interior U)ᶜ) isOpen_interior.isClosed_compl.isCompact
    (fun h => h (mem_interior_iff_mem_nhds.2 hU))
  obtain ⟨y, hy, hyC, hyp⟩ := hψ.reverse.exists_exit hp hV hpV hVC
    (isClosed_le continuous_const hψ.continuous_height : IsClosed {x | g p ≤ g x})
    (s := {a | ∃ y ∈ A, ∃ t, ψ t y = a ∧ ∃ T, 0 ≤ T ∧ ψ (-T) a ∉ V})
    (mem_closure_iff_nhds.2 fun N hN => by
      obtain ⟨T, hT⟩ := hclose N hN
      obtain ⟨t, ht, y, hy, hyU⟩ := hcon T
      obtain ⟨t', ht', hN'⟩ := hT y hy
      refine ⟨ψ t' y, hN', y, hy, t', rfl, t' - t, by linarith, fun h => hyU ?_⟩
      rw [← hψ.map_add, neg_sub, sub_add_cancel] at h
      exact interior_subset (not_not.1 (disjoint_left.1 hVU (subset_closure h))))
    (fun a ⟨y, hy, t, he, T, hT, hTV⟩ => ⟨T, hT, hTV, fun s _ => by
      change g p ≤ g (ψ (-s) a)
      rw [← he, ← hψ.map_add]
      exact hge y hy _⟩)
  simp only [neg_neg] at hyp
  exact (hψ.height_lt hyC hyp).not_ge hy

/-- A cone is continuous. -/
theorem IsBase.continuousOn_cone (hψ : IsLyapunovFlow ψ g C) (hp : p ∈ C) (hA : IsBase ψ g p c A)
    {D : Type*} [TopologicalSpace D] {S : Set D} {h : D → ℝ} {a : D → Y} (hh : ContinuousOn h S)
    (h0 : ∀ x ∈ S, 0 ≤ h x) (ha : ContinuousOn a (S ∩ {x | h x ≠ 0}))
    (haA : ∀ x ∈ S, h x ≠ 0 → a x ∈ A) : ContinuousOn (cone ψ p h a) S := by
  intro x hx
  by_cases hx0 : h x = 0
  · rw [ContinuousWithinAt, cone, if_pos hx0]
    intro W hW
    obtain ⟨T, hT⟩ := exists_forall_flow_mem hψ hp hA.isCompact hA.tendsto hW
    have hev : ∀ᶠ x' in 𝓝[S] x, h x' < Real.exp T :=
      (hh x hx).eventually (gt_mem_nhds (hx0 ▸ Real.exp_pos T))
    refine mem_map.2 ?_
    filter_upwards [hev, self_mem_nhdsWithin] with x' hx' hxS
    show cone ψ p h a x' ∈ W
    unfold cone
    split_ifs with h'
    · exact mem_of_mem_nhds hW
    · refine hT _ ?_ _ (haA x' hxS h')
      rw [← Real.log_exp T]
      exact Real.log_le_log ((h0 x' hxS).lt_of_ne' h') hx'.le
  · have hev : {v | h v ≠ 0} ∈ 𝓝[S] x := (hh x hx).eventually_ne hx0
    have hcont : ContinuousWithinAt (fun v => ψ (Real.log (h v)) (a v)) S x := by
      refine hψ.continuous.continuousAt.comp_continuousWithinAt
        (f := fun v => (Real.log (h v), a v)) (((hh x hx).log hx0).prodMk ?_)
      exact (ha x ⟨hx, hx0⟩).mono_of_mem_nhdsWithin (inter_mem self_mem_nhdsWithin hev)
    exact hcont.congr_of_eventuallyEq (mem_of_superset hev fun v hv => if_neg hv) (if_neg hx0)

/-- The direction of a complex number is continuous off zero. -/
theorem continuousOn_exp_arg : ContinuousOn (fun z : ℂ => Circle.exp z.arg) {z | z ≠ 0} := by
  have h : ∀ z : ℂ, z ≠ 0 → (Circle.exp z.arg : ℂ) = z / ‖z‖ := fun z hz => by
    rw [Circle.coe_exp, eq_div_iff (by simpa using hz), mul_comm]
    exact Complex.norm_mul_exp_arg_mul_I z
  refine (IsEmbedding.subtypeVal.isInducing.continuousOn_iff).2 (ContinuousOn.congr ?_ h)
  exact continuousOn_id.div (Complex.continuous_ofReal.comp continuous_norm).continuousOn
    fun z hz => by simpa using hz

/-- **Circles from a saddle bound discs.**  A circle in a level all of whose points come from one
rest point below bounds an embedded disc below the level, the cone over it. -/
theorem IsBase.exists_disc (hψ : IsLyapunovFlow ψ g C) (hp : p ∈ C) {γ : Circle → Y}
    (hγ : Continuous γ) (hinj : Injective γ) (hA : IsBase ψ g p c (range γ)) :
    ∃ F : Metric.closedBall (0 : ℂ) 1 → Y, IsEmbedding F ∧ range F ⊆ {x | g x ≤ c} ∧
      (∀ z : Metric.closedBall (0 : ℂ) 1, F z ∈ {x | c ≤ g x} ↔ ‖(z : ℂ)‖ = 1) ∧
      ∀ (z : Metric.closedBall (0 : ℂ) 1) (u : Circle), (z : ℂ) = u → F z = γ u := by
  set S := Metric.closedBall (0 : ℂ) 1
  set a : ℂ → Y := fun z => γ (Circle.exp z.arg)
  have hS : ∀ z ∈ S, ‖z‖ ≤ 1 := fun z hz => mem_closedBall_zero_iff.1 hz
  have ha : ∀ z : ℂ, a z ∈ range γ := fun z => mem_range_self _
  have hc : ContinuousOn (cone ψ p norm a) S := hA.continuousOn_cone hψ hp
    continuous_norm.continuousOn (fun z _ => norm_nonneg z)
    ((hγ.comp_continuousOn continuousOn_exp_arg).mono fun z hz => by simpa using hz.2)
    fun z _ _ => ha z
  refine ⟨fun z => cone ψ p norm a z, ?_, ?_, fun z => ?_, fun z u hz => ?_⟩
  · refine (hc.domRestrict.isClosedEmbedding fun z w hzw => Subtype.ext ?_).isEmbedding
    obtain ⟨h1, h2⟩ := hA.cone_eq_cone hψ hp (norm_nonneg _) (norm_nonneg _) (fun _ => ha _)
      (fun _ => ha _) hzw
    by_cases h0 : ‖(z : ℂ)‖ = 0
    · exact (norm_eq_zero.1 h0).trans (norm_eq_zero.1 (h1.symm.trans h0)).symm
    · have h3 := congrArg (Subtype.val : Circle → ℂ) (hinj (h2 h0))
      simp only [Circle.coe_exp] at h3
      have h4 := Complex.norm_mul_exp_arg_mul_I (z : ℂ)
      rw [h3, h1] at h4
      exact h4.symm.trans (Complex.norm_mul_exp_arg_mul_I (w : ℂ))
  · rintro _ ⟨z, rfl⟩
    exact (hA.height_cone hψ (norm_nonneg _) (hS z z.2) fun _ => ha _).1
  · exact (hA.height_cone hψ (norm_nonneg _) (hS z z.2) fun _ => ha _).2
  · have hu : ‖(z : ℂ)‖ = 1 := by rw [hz, Circle.norm_coe]
    simp only [cone, hu, one_ne_zero, if_false, Real.log_one, hψ.map_zero, a]
    rw [hz, Circle.exp_arg]

/-- The height in a cone over the diameter of the point that corresponds to a point of the upper
half disc: one on the diameter, and the distance from the imaginary axis on the half circle. -/
private def coneHeight (u : ℂ) : ℝ := 1 - u.im ^ 2 / (1 + |u.re|)

private theorem continuous_coneHeight : Continuous coneHeight :=
  continuous_const.sub ((Complex.continuous_im.pow 2).div
    (continuous_const.add Complex.continuous_re.abs) fun u => by positivity)

private theorem coneHeight_spec {u : ℂ} (hu : ‖u‖ ≤ 1) :
    |u.re| ≤ coneHeight u ∧ coneHeight u ≤ 1 ∧ (coneHeight u = 1 ↔ u.im = 0) ∧
      (coneHeight u = |u.re| ↔ ‖u‖ = 1) := by
  have ha : 0 < 1 + |u.re| := by positivity
  have key : coneHeight u - |u.re| = (1 - (u.re ^ 2 + u.im ^ 2)) / (1 + |u.re|) := by
    rw [coneHeight, eq_div_iff ha.ne', sub_mul, sub_mul, div_mul_cancel₀ _ ha.ne', ← sq_abs u.re]
    ring
  refine ⟨?_, sub_le_self _ (by positivity), by simp [coneHeight, ha.ne'], ?_⟩
  · rw [← sub_nonneg, key]
    exact div_nonneg (by linarith [(Manifold3.norm_le_one_iff_sq u).1 hu]) ha.le
  · rw [← sub_eq_zero, key, div_eq_zero_iff, Manifold3.norm_eq_one_iff_sq, sub_eq_zero]
    simp [ha.ne', eq_comm]

/-- **Arcs from a source can be pushed below the level.**  An arc in a level all of whose points
come from one rest point below is pushed along the flow to the two orbits over its ends with the
rest point; the disc it sweeps out consists of points that come from there. -/
theorem IsBase.isPushedArc (hψ : IsLyapunovFlow ψ g C) (hp : p ∈ C) {e : ℝ → Y}
    (he : ContinuousOn e (Icc (-1) 1)) (hinj : InjOn e (Icc (-1) 1))
    (hA : IsBase ψ g p c (e '' Icc (-1) 1)) {Z : Set Y} (hZ : Disjoint (e '' Icc (-1) 1) Z) :
    Manifold3.IsPushedArc ({x | g x ≤ c} ∩ {x | Tendsto (fun t => ψ t x) atBot (𝓝 p)})
      {x | c ≤ g x} Z (e (-1)) (e 1)
      (insert p {x | ∃ t ≤ 0, ψ t (e (-1)) = x ∨ ψ t (e 1) = x}) := by
  set S : Set ℂ := {u | ‖u‖ ≤ 1 ∧ 0 ≤ u.im}
  set a : ℂ → Y := fun u => e (u.re / coneHeight u)
  have hpos : ∀ u ∈ S, 0 ≤ coneHeight u := fun u hu =>
    (abs_nonneg _).trans (coneHeight_spec hu.1).1
  have harg : ∀ u ∈ S, u.re / coneHeight u ∈ Icc (-1 : ℝ) 1 := fun u hu => by
    rw [mem_Icc, ← abs_le, abs_div, abs_of_nonneg (hpos u hu)]
    exact div_le_one_of_le₀ (coneHeight_spec hu.1).1 (hpos u hu)
  have ha : ∀ u ∈ S, a u ∈ e '' Icc (-1) 1 := fun u hu => mem_image_of_mem e (harg u hu)
  have hbase : ∀ u : ℂ, u.im = 0 → cone ψ p coneHeight a u = e u.re := fun u hu => by
    simp [cone, coneHeight, hu, hψ.map_zero, a]
  refine ⟨cone ψ p coneHeight a, ?_, fun u hu v hv huv => ?_, ?_, fun u hu => ?_, ?_, ?_, ?_,
    fun u hu h => ?_⟩
  · refine hA.continuousOn_cone hψ hp continuous_coneHeight.continuousOn hpos
      (he.comp (Complex.continuous_re.continuousOn.div continuous_coneHeight.continuousOn
        fun u hu => hu.2) fun u hu => harg u hu.1) fun u hu _ => ha u hu
  · obtain ⟨h1, h2⟩ := hA.cone_eq_cone hψ hp (hpos u hu) (hpos v hv) (fun _ => ha u hu)
      (fun _ => ha v hv) huv
    have hre : u.re = v.re := by
      by_cases h0 : coneHeight u = 0
      · have hu0 := (coneHeight_spec hu.1).1
        have hv0 := (coneHeight_spec hv.1).1
        rw [← h1] at hv0
        rw [h0] at hu0 hv0
        rw [abs_nonpos_iff.1 hu0, abs_nonpos_iff.1 hv0]
      · have h3 := hinj (harg u hu) (harg v hv) (h2 h0)
        rwa [← h1, div_left_inj' h0] at h3
    refine Complex.ext hre ((sq_eq_sq₀ hu.2 hv.2).1 ?_)
    rwa [coneHeight, coneHeight, hre, sub_right_inj,
      div_left_inj' (by positivity : (1 + |v.re|) ≠ 0)] at h1
  · rintro _ ⟨u, hu, rfl⟩
    refine ⟨(hA.height_cone hψ (hpos u hu) (coneHeight_spec hu.1).2.1 fun _ => ha u hu).1, ?_⟩
    show Tendsto (fun t => ψ t (cone ψ p coneHeight a u)) atBot (𝓝 p)
    unfold cone
    split_ifs
    · simp [hψ.fixed p hp]
    · simp only [← hψ.map_add]
      exact (hA.tendsto _ (ha u hu)).comp (tendsto_atBot_add_const_right _ _ tendsto_id)
  · rw [← (coneHeight_spec hu.1).2.2.1]
    exact (hA.height_cone hψ (hpos u hu) (coneHeight_spec hu.1).2.1 fun _ => ha u hu).2
  · simpa using hbase (-1) (by simp)
  · simpa using hbase 1 (by simp)
  · refine subset_antisymm ?_ ?_
    · rintro _ ⟨u, ⟨hu1, hu2⟩, rfl⟩
      obtain ⟨-, hle, -, hrim⟩ := coneHeight_spec hu1.le
      have hh := hrim.2 hu1
      unfold cone
      simp only [a, hh] at hle ⊢
      split_ifs with h
      · exact mem_insert _ _
      · refine mem_insert_of_mem _ ⟨_, Real.log_nonpos (abs_nonneg _) hle, ?_⟩
        rcases abs_choice u.re with h' | h'
        · exact Or.inr (by rw [h', div_self (h' ▸ h)])
        · exact Or.inl (by rw [h', div_neg, div_self fun h0 => h (by simp [h0])])
    · have hmem : ∀ ε : ℝ, |ε| = 1 → ∀ t ≤ 0,
          ψ t (e ε) ∈ cone ψ p coneHeight a '' {u | ‖u‖ = 1 ∧ 0 ≤ u.im} := fun ε hε t ht => by
        have h1 : Real.exp t ≤ 1 := Real.exp_le_one_iff.2 ht
        have hε2 : ε ^ 2 = 1 := by rw [← sq_abs, hε, one_pow]
        let u : ℂ := ⟨ε * Real.exp t, √(1 - Real.exp t ^ 2)⟩
        have hu : ‖u‖ = 1 := by
          rw [Manifold3.norm_eq_one_iff_sq, Real.sq_sqrt (by nlinarith [Real.exp_pos t]), mul_pow,
            hε2]
          ring
        have hh : coneHeight u = Real.exp t := by
          rw [(coneHeight_spec hu.le).2.2.2.2 hu]
          simp [u, abs_mul, hε]
        refine ⟨u, ⟨hu, Real.sqrt_nonneg _⟩, ?_⟩
        simp only [cone, a, hh, (Real.exp_pos t).ne', if_false, Real.log_exp]
        simp [u]
      rintro _ (rfl | ⟨t, ht, rfl | rfl⟩)
      · exact ⟨Complex.I, ⟨Complex.norm_I, by simp⟩, if_pos (by simp [coneHeight])⟩
      · exact hmem (-1) (by simp) t ht
      · exact hmem 1 (by simp) t ht
  · rw [hbase u h]
    exact disjoint_left.1 hZ ⟨u.re, abs_le.1 ((Complex.abs_re_le_norm u).trans hu.1), rfl⟩

end Published3.Links.FlowCone
