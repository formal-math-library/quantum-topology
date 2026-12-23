/-
Official graphs in the sphere with their vertices made into discs.
-/
import Canon.Lemmas.Surface.EmbeddedSphereGraph.Basic
import Canon.Other.Proofs.Lemmas.Manifold.PropertyR.Graphs.SphereGraphRegions

/-!
# Graphs in the sphere with thick vertices

`Published2.Links.SphereGraph.exists_embeddedSphereGraph` shrinks the discs of a graph of the
proofs, a `Canon.PropertyR.SphereGraph`, to points and gives an official graph
`Surface.EmbeddedSphereGraph`.  This file is the converse: each official graph comes from a graph of
the proofs, whose vertices are the coordinate discs of half the radius.

## Main results

* `Published2.Links.SphereGraph.exists_sphereGraph`: the graph with thick vertices.
-/

open Set Filter Topology Metric Function
open scoped ContDiff

namespace Published2.Links.SphereGraph

variable {V D : Type*} (G : Surface.EmbeddedSphereGraph V D)

/-- An edge leaves the disc of half the radius about its start at one place. -/
private theorem exists_half (d : D) : ∃ a ∈ Ioo (0 : ℝ) 1,
    G.arc d a = G.chart (G.base d) ((1 / 2 : ℝ) * G.point d) ∧
      (∀ t ∈ Ioc 0 a, ∃ r ∈ Ioc (0 : ℝ) (1 / 2), G.arc d t = G.chart (G.base d) (r * G.point d)) ∧
      ∀ t ∈ Ioo (0 : ℝ) 1, ∀ r ∈ Ioo (0 : ℝ) 1, G.arc d t = G.chart (G.base d) (r * G.point d) →
        (a ≤ t ↔ 1 / 2 ≤ r) := by
  obtain ⟨s, hs, he⟩ := G.exists_radius d
  have hball : ∀ r ∈ Ico (0 : ℝ) 1, (r : ℂ) * G.point d ∈ ball (0 : ℂ) 1 := fun r hr =>
    G.mul_point_mem_ball d hr
  -- the distance from the start, read in the chart
  set f : ℝ → ℝ := fun t => ‖invFunOn (G.chart (G.base d)) (ball 0 1) (G.arc d t)‖
  have hf : ∀ t, ∀ r ∈ Ico (0 : ℝ) 1, G.arc d t = G.chart (G.base d) (r * G.point d) → f t = r :=
    fun t r hr h => by
      simp only [f]
      rw [h, (G.injOn_chart _).leftInvOn_invFunOn (hball r hr), G.norm_mul_point d hr.1]
  have hray : ∀ t ∈ Ico 0 s, ∃ r ∈ Ico (0 : ℝ) 1,
      G.arc d t = G.chart (G.base d) (r * G.point d) := by
    intro t ht
    rcases ht.1.eq_or_lt with rfl | h0
    · exact ⟨0, by norm_num, by simpa using G.arc_zero d⟩
    · obtain ⟨r, hr, h⟩ := he ▸ mem_image_of_mem (G.arc d) (⟨h0, ht.2⟩ : t ∈ Ioo 0 s)
      exact ⟨r, Ioo_subset_Ico_self hr, h.symm⟩
  have hf' : ∀ t ∈ Ico 0 s, f t ∈ Ico (0 : ℝ) 1 ∧
      G.arc d t = G.chart (G.base d) (f t * G.point d) := fun t ht => by
    obtain ⟨r, hr, h⟩ := hray t ht
    rw [hf t r hr h]
    exact ⟨hr, h⟩
  have hf0 : f 0 = 0 := hf 0 0 (by norm_num) (by simpa using G.arc_zero d)
  have hcont : ContinuousOn f (Ico 0 s) :=
    ((G.continuousOn_invFunOn_chart (G.base d)).comp
      ((G.continuousOn_arc d).mono fun t ht => ⟨ht.1, ht.2.le.trans hs.2⟩) fun t ht => by
        obtain ⟨r, hr, h⟩ := hray t ht
        exact ⟨_, hball r hr, h.symm⟩).norm
  have hmono : StrictMonoOn f (Ico 0 s) := fun x hx y hy hxy => by
    have hsub : Icc 0 y ⊆ Ico 0 s := fun t ht => ⟨ht.1, ht.2.trans_lt hy.2⟩
    refine (hcont.mono hsub).strictMonoOn_of_injOn_Icc hy.1 (hf0.trans_le (hf' y hy).1.1)
      (fun a ha b hb e => ?_) ⟨hx.1, hxy.le⟩ ⟨hy.1, le_rfl⟩ hxy
    refine G.injOn_arc d ⟨ha.1, (hsub ha).2.trans_le hs.2⟩ ⟨hb.1, (hsub hb).2.trans_le hs.2⟩ ?_
    rw [(hf' a (hsub ha)).2, (hf' b (hsub hb)).2, e]
  have hsurj : ∀ r ∈ Ioo (0 : ℝ) 1, ∃ t ∈ Ioo 0 s, G.arc d t = G.chart (G.base d) (r * G.point d) :=
    fun r hr => (mem_image ..).1 (he ▸ ⟨r, hr, rfl⟩)
  obtain ⟨a, ha, hae⟩ := hsurj (1 / 2) (by norm_num)
  have hfa := hf a (1 / 2) (by norm_num) hae
  refine ⟨a, ⟨ha.1, ha.2.trans_le hs.2⟩, hae, fun t ht => ?_, fun t ht r hr h => ?_⟩
  · have ht' : t ∈ Ico 0 s := ⟨ht.1.le, ht.2.trans_lt ha.2⟩
    refine ⟨f t, ⟨hf0 ▸ hmono ⟨le_rfl, ha.1.trans ha.2⟩ ht' ht.1, ?_⟩, (hf' t ht').2⟩
    exact hfa ▸ hmono.monotoneOn ht' (Ioo_subset_Ico_self ha) ht.2
  · obtain ⟨t', ht', h'⟩ := hsurj r hr
    obtain rfl := G.injOn_arc d ⟨ht'.1.le, ht'.2.trans_le hs.2⟩ (Ioo_subset_Ico_self ht)
      (h'.trans h.symm)
    rw [← hfa, ← hf t' r (Ioo_subset_Ico_self hr) h]
    exact (hmono.le_iff_le (Ioo_subset_Ico_self ha) (Ioo_subset_Ico_self ht')).symm

/-- The radii of the discs are disjoint. -/
private theorem ray_eq {d e : D} {r s : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) (hs : s ∈ Ioo (0 : ℝ) 1)
    (h : G.chart (G.base d) (r * G.point d) = G.chart (G.base e) (s * G.point e)) :
    d = e ∧ r = s := by
  have h₁ := G.mul_point_mem_ball d (Ioo_subset_Ico_self hr)
  have h₂ := G.mul_point_mem_ball e (Ioo_subset_Ico_self hs)
  have hb : G.base d = G.base e := G.disjoint_chart.eq fun hd =>
    hd.ne_of_mem (mem_image_of_mem _ h₁) (mem_image_of_mem _ h₂) h
  rw [hb] at h
  have h' := G.injOn_chart _ h₁ h₂ h
  have hn := congrArg norm h'
  rw [G.norm_mul_point d hr.1.le, G.norm_mul_point e hs.1.le] at hn
  subst hn
  exact ⟨G.direction_injective hb
    (Subtype.ext (mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hr.1.ne') h')), rfl⟩

/-- **Official graphs give the graphs of the proofs.**  Make each vertex of an official graph in the
sphere into the coordinate disc of half the radius and cut off the part of the edges inside.  The
result is a fat-vertex graph with the same vertices, darts, directions and rotation.  It covers the
discs and the given graph, and it has the same face-tracing permutation. -/
theorem exists_sphereGraph : ∃ G' : Canon.PropertyR.SphereGraph V D,
    (∀ v w, G'.chart v w = G.chart v (w / 2)) ∧ G'.base = G.base ∧
      (∀ d, G'.point d = G.direction d) ∧ G'.flip = G.flip ∧ G'.rotation = G.rotation ∧
      G'.carrier = (⋃ v, G.chart v '' closedBall 0 (1 / 2)) ∪ G.carrier ∧
      G'.sideStep = G.faceStep := by
  choose a ha hae hlow hray using exists_half G
  have hball : ∀ {w : ℂ}, w ∈ ball (0 : ℂ) 2 → w / 2 ∈ ball (0 : ℂ) 1 := fun {w} hw => by
    rw [mem_ball_zero_iff] at hw ⊢
    rw [norm_div, Complex.norm_ofNat]
    linarith
  -- the edges leave the discs at their two ends one after the other
  have hlt : ∀ d, a d + a (G.flip d) < 1 := fun d => by
    by_contra! h
    have h1 := ha (G.flip d)
    obtain ⟨r, hr, he⟩ := hlow d (1 - a (G.flip d)) ⟨by linarith [h1.2], by linarith⟩
    rw [← G.arc_flip d _ (Ioo_subset_Icc_self h1), hae] at he
    exact G.flip_ne d (ray_eq G (by norm_num) ⟨hr.1, by linarith [hr.2]⟩ he).1
  let c : ℝ → ℝ := fun t => max 0 (min t 1)
  have hc : ∀ t ∈ Icc (0 : ℝ) 1, c t = t := fun t ht => by simp [c, ht.1, ht.2]
  have hc01 : ∀ t, c t ∈ Icc (0 : ℝ) 1 := fun t => by simp [c]
  have hcsymm : ∀ t, c (1 - t) = 1 - c t := fun t => by
    simp only [c]
    rcases le_total t 0 with h | h <;> rcases le_total t 1 with h' | h' <;>
      simp [min_def, max_def] <;> grind
  let p : D → ℝ → ℝ := fun d t => a d + c t * (1 - a d - a (G.flip d))
  have hp : ∀ d t, a d ≤ p d t ∧ p d t ≤ 1 - a (G.flip d) := fun d t => by
    have h1 := hc01 t
    have h2 := hlt d
    constructor <;> simp only [p] <;> nlinarith [h1.1, h1.2]
  have hp01 : ∀ d t, p d t ∈ Ioo (0 : ℝ) 1 := fun d t =>
    ⟨(ha d).1.trans_le (hp d t).1, by linarith [(hp d t).2, (ha (G.flip d)).1]⟩
  have hq : ∀ d {t}, t ∈ Ioo (0 : ℝ) 1 → p d t = a d + t * (1 - a d - a (G.flip d)) :=
    fun d t ht => by simp only [p, hc t (Ioo_subset_Icc_self ht)]
  have hpflip : ∀ d t, p (G.flip d) t = 1 - p d (1 - t) := fun d t => by
    simp only [p, hcsymm, G.flip_flip]
    ring
  have hpinj : ∀ d, InjOn (p d) (Icc 0 1) := fun d s hs t ht h => by
    simp only [p, hc s hs, hc t ht] at h
    exact mul_right_cancel₀ (by linarith [hlt d]) (add_left_cancel h)
  have hpsurj : ∀ d, ∀ x ∈ Icc (a d) (1 - a (G.flip d)), ∃ t ∈ Icc (0 : ℝ) 1, p d t = x := by
    intro d x hx
    have h := hlt d
    have ht : (x - a d) / (1 - a d - a (G.flip d)) ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (by linarith [hx.1]) (by linarith),
        (div_le_one (by linarith)).2 (by linarith [hx.2])⟩
    refine ⟨_, ht, ?_⟩
    simp only [p, hc _ ht]
    rw [div_mul_cancel₀ _ (by linarith)]
    ring
  refine ⟨{
    chart := fun v w => G.chart v (w / 2)
    contDiffOn_chart := fun v => (G.contDiffOn_chart v).comp (contDiff_id.div_const 2).contDiffOn
      fun w hw => hball hw
    injOn_chart := fun v x hx y hy h => by simpa using G.injOn_chart v (hball hx) (hball hy) h
    chartDet_pos := fun v w hw => ?_
    disjoint_chart := fun v v' h => (G.disjoint_chart h).mono
      (by rintro _ ⟨w, hw, rfl⟩; exact ⟨_, hball hw, rfl⟩)
      (by rintro _ ⟨w, hw, rfl⟩; exact ⟨_, hball hw, rfl⟩)
    base := G.base
    point := fun d => G.direction d
    norm_point := fun d => Circle.norm_coe _
    eq_of_point_eq := fun h h' => G.direction_injective h (Subtype.ext h')
    flip := G.flip
    flip_flip := G.flip_flip
    flip_ne := G.flip_ne
    rotation := G.rotation
    base_rotation := G.base_rotation
    rotation_next := fun d => ⟨G.gap d, G.gap_spec d⟩
    arc := fun d t => G.arc d (p d t)
    continuousOn_arc := fun d => ?_
    contDiffOn_arc := fun d => ?_
    deriv_arc_ne := fun d t ht => ?_
    injOn_arc := fun d s hs t ht h => hpinj d hs ht
      (G.injOn_arc d (Ioo_subset_Ico_self (hp01 d s)) (Ioo_subset_Ico_self (hp01 d t)) h)
    arc_zero := fun d => ?_
    arc_flip := fun d t => by
      rw [hpflip, ← G.flip_flip d, G.arc_flip _ _ (Ioo_subset_Icc_self (hp01 ..)), G.flip_flip]
    eq_of_arc_eq := fun {d e s t} hs ht h =>
      (G.eq_of_arc_eq (hp01 d s) (hp01 e t) h).imp And.left And.left
    chart_mem_arcs := fun v w hw => ?_ }, fun _ _ => rfl, rfl, fun _ => rfl, rfl, rfl, ?_, rfl⟩
  · have h2 : HasFDerivAt (fun z : ℂ => z / 2) ((1 / 2 : ℝ) • ContinuousLinearMap.id ℝ ℂ) w :=
      ((hasFDerivAt_id w).const_smul (1 / 2 : ℝ)).congr_of_eventuallyEq
        (.of_forall fun z => by simp [div_eq_inv_mul])
    have hd := HasFDerivAt.comp (f := fun z : ℂ => z / 2) w
      (G.differentiableAt_chart v (hball hw)).hasFDerivAt h2
    have h := G.tripleProduct_pos v _ (hball hw)
    rw [Canon.PropertyR.chartDet, show fderiv ℝ
      (fun z => (G.chart v (z / 2) : EuclideanSpace ℝ (Fin 3))) w = _ from hd.fderiv]
    simp [Canon.Link.frameDet, Surface.tripleProduct, Matrix.det_fin_three] at h ⊢
    linarith
  · exact (G.continuousOn_arc d).comp (by fun_prop) fun t _ => Ioo_subset_Icc_self (hp01 d t)
  · refine ((G.contDiffOn_arc d).comp (f := fun t => a d + t * (1 - a d - a (G.flip d)))
      (by fun_prop) fun t ht => ?_).congr fun t ht => ?_
    · show a d + t * (1 - a d - a (G.flip d)) ∈ Ioo (0 : ℝ) 1
      exact hq d ht ▸ hp01 d t
    · exact congrArg (fun x => (G.arc d x : EuclideanSpace ℝ (Fin 3))) (hq d ht)
  · have h1 : HasDerivAt (fun t => a d + t * (1 - a d - a (G.flip d))) (1 - a d - a (G.flip d)) t :=
      ((hasDerivAt_id t).mul_const _).const_add _ |>.congr_deriv (one_mul _)
    have h2 := hq d ht ▸ hp01 d t
    have h3 := (((G.contDiffOn_arc d).contDiffAt (isOpen_Ioo.mem_nhds h2)).differentiableAt
      one_ne_zero).hasDerivAt.scomp t h1
    have h4 : (fun t => (G.arc d (p d t) : EuclideanSpace ℝ (Fin 3))) =ᶠ[𝓝 t]
        (fun x => (G.arc d x : EuclideanSpace ℝ (Fin 3))) ∘
          fun t => a d + t * (1 - a d - a (G.flip d)) :=
      Filter.mem_of_superset (isOpen_Ioo.mem_nhds ht) fun u hu =>
        congrArg (fun x => (G.arc d x : EuclideanSpace ℝ (Fin 3))) (hq d hu)
    rw [(h3.congr_of_eventuallyEq h4).deriv]
    exact smul_ne_zero (by linarith [hlt d]) (G.deriv_arc_ne_zero d _ h2)
  · have h0 : p d 0 = a d := by simp [p, c]
    rw [h0, hae]
    exact congrArg _ (by push_cast; ring)
  · constructor
    · intro h
      obtain ⟨d, t, -, he⟩ := mem_iUnion.1 h
      obtain ⟨e, rfl, r, hr, hwr⟩ := G.mem_radius v _ (hball hw) d (p d t) (hp01 d t) he.symm
      obtain ⟨s, hs, hse⟩ := G.chart_radius_mem_arc e hr
      have h1 : a e ≤ s := by
        rcases G.eq_of_arc_eq (hp01 d t) hs (he.trans ((congrArg _ hwr).trans hse.symm)) with
          ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact (hp e t).1
        · linarith [(hp d t).2]
      have h2 := (hray e s hs r hr hse).1 h1
      refine ⟨e, 2 * r, rfl, ⟨by linarith, by linarith [hr.2]⟩, ?_⟩
      rw [← mul_div_cancel₀ w two_ne_zero, hwr]
      push_cast
      ring
    · rintro ⟨d, r, rfl, hr, rfl⟩
      have hr' : r / 2 ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hr.1], by linarith [hr.2]⟩
      obtain ⟨s, hs, hse⟩ := G.chart_radius_mem_arc d hr'
      have h1 := (hray d s hs _ hr' hse).2 (by linarith [hr.1])
      have h2 : s ≤ 1 - a (G.flip d) := by
        by_contra! h
        obtain ⟨r', hr'', he⟩ := hlow (G.flip d) (1 - s) ⟨by linarith [hs.2], by linarith⟩
        rw [G.arc_flip d _ ⟨by linarith [hs.2], by linarith [hs.1]⟩, sub_sub_cancel, hse] at he
        exact G.flip_ne d (ray_eq G hr' ⟨hr''.1, by linarith [hr''.2]⟩ he).1.symm
      obtain ⟨t, ht, hts⟩ := hpsurj d s ⟨h1, h2⟩
      refine mem_iUnion.2 ⟨d, t, ht, ?_⟩
      show G.arc d (p d t) = _
      rw [hts, hse]
      exact congrArg _ (by push_cast; ring)
  · have hdisc : ∀ v, (fun w => G.chart v (w / 2)) '' closedBall 0 1 =
        G.chart v '' closedBall 0 (1 / 2) := fun v => by
      refine Subset.antisymm ?_ ?_
      · rintro _ ⟨w, hw, rfl⟩
        rw [mem_closedBall_zero_iff] at hw
        refine ⟨w / 2, ?_, rfl⟩
        rw [mem_closedBall_zero_iff, norm_div, Complex.norm_ofNat]
        linarith
      · rintro _ ⟨w, hw, rfl⟩
        rw [mem_closedBall_zero_iff] at hw
        refine ⟨2 * w, ?_, by simp⟩
        rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_ofNat]
        linarith
    have harc : ∀ d, ∀ t ∈ Ioo (0 : ℝ) 1, t < a d →
        G.arc d t ∈ ⋃ v, G.chart v '' closedBall 0 (1 / 2) := fun d t ht h => by
      obtain ⟨r, hr, he⟩ := hlow d t ⟨ht.1, h.le⟩
      refine mem_iUnion.2 ⟨_, _, ?_, he.symm⟩
      rw [mem_closedBall_zero_iff, G.norm_mul_point d hr.1.le]
      exact hr.2
    show (⋃ v, (fun w => G.chart v (w / 2)) '' closedBall 0 1) ∪
      ⋃ d, (fun t => G.arc d (p d t)) '' Icc 0 1 = _
    simp only [hdisc]
    refine Subset.antisymm (union_subset_union_right _ ?_) (union_subset subset_union_left ?_)
    · refine iUnion_subset fun d => ?_
      rintro _ ⟨t, -, rfl⟩
      exact G.arc_mem_carrier d (Ioo_subset_Icc_self (hp01 d t))
    · rintro _ (⟨v, rfl⟩ | h)
      · exact .inl (mem_iUnion.2 ⟨v, 0, by simp, rfl⟩)
      · obtain ⟨d, t, ht, rfl⟩ := mem_iUnion.1 h
        by_cases h1 : t < a d
        · exact .inl (harc d t ht h1)
        by_cases h2 : 1 - t < a (G.flip d)
        · have := harc (G.flip d) (1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩ h2
          rw [G.arc_flip d _ ⟨by linarith [ht.2], by linarith [ht.1]⟩, sub_sub_cancel] at this
          exact .inl this
        · obtain ⟨u, hu, rfl⟩ := hpsurj d t ⟨not_lt.1 h1, by linarith⟩
          exact .inr (mem_iUnion.2 ⟨d, u, hu, rfl⟩)

end Published2.Links.SphereGraph
