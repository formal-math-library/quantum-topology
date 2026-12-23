/-
Fat-vertex graphs in the sphere: the graphs of the proofs and the official ones.
-/
import Canon.Other.Proofs.Lemmas.Manifold.PropertyR.Graphs.SphereGraphRegions
import Canon.Surface.EmbeddedSphereGraph

/-!
# Graphs in the sphere with discs or with points as vertices

The vertices of a `Canon.PropertyR.SphereGraph` are disjoint discs in the sphere, and its edges are
arcs between their rims.  The vertices of an official `Surface.EmbeddedSphereGraph` are points.  If
each edge of a graph of the first kind is continued along the radii of the discs at its two ends,
the result is an official graph with the same combinatorics.  In particular the permutation that
leads around the regions is the same.  Conversely, every official graph becomes one with discs as
vertices: this is `Published2.Links.SphereGraph.exists_sphereGraph`, in the file `ThickVertices`.

## Main results

* `Published2.Links.SphereGraph.exists_embeddedSphereGraph`: the official graph, and the agreement
  of `Canon.PropertyR.SphereGraph.sideStep` with `Surface.EmbeddedSphereGraph.faceStep`.
-/

open Set Filter Topology Metric Function
open scoped ContDiff

namespace Published2.Links.SphereGraph

/-- Two curves with the same value and the same velocity at a parameter fit together to one that is
continuously differentiable. -/
private theorem contDiffOn_glue {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f g : ℝ → E}
    {a b c : ℝ} (hf : ∀ t ∈ Ioc a c, ContDiffAt ℝ 1 f t) (hg : ∀ t ∈ Ico c b, ContDiffAt ℝ 1 g t)
    (h0 : f c = g c) (h1 : deriv f c = deriv g c) :
    ContDiffOn ℝ 1 (fun t => if t ≤ c then f t else g t) (Ioo a b) ∧
      ∀ t ∈ Ioo a b, deriv (fun t => if t ≤ c then f t else g t) t =
        if t ≤ c then deriv f t else deriv g t := by
  have hle : ∀ {F G : ℝ → E}, EqOn (fun t => if t ≤ c then F t else G t) F (Iic c) :=
    fun {F G t} ht => if_pos ht
  have hge : ∀ {F G : ℝ → E}, F c = G c →
      EqOn (fun t => if t ≤ c then F t else G t) G (Ici c) := fun {F G} h t ht => by
    rcases (mem_Ici.1 ht).eq_or_lt with rfl | ht
    · simpa using h
    · exact if_neg ht.not_ge
  have hd : ∀ t ∈ Ioo a b, HasDerivAt (fun t => if t ≤ c then f t else g t)
      (if t ≤ c then deriv f t else deriv g t) t := by
    intro t ht
    rcases lt_trichotomy t c with h | rfl | h
    · rw [if_pos h.le]
      exact ((hf t ⟨ht.1, h.le⟩).differentiableAt one_ne_zero).hasDerivAt.congr_of_eventuallyEq
        (hle.eventuallyEq_of_mem (Iic_mem_nhds h))
    · rw [if_pos le_rfl, ← hasDerivWithinAt_univ, ← Iic_union_Ici]
      refine .union ?_ ?_
      · exact ((hf t ⟨ht.1, le_rfl⟩).differentiableAt one_ne_zero).hasDerivAt.hasDerivWithinAt.congr
          hle (hle self_mem_Iic)
      · rw [h1]
        exact ((hg t ⟨le_rfl, ht.2⟩).differentiableAt one_ne_zero).hasDerivAt.hasDerivWithinAt.congr
          (hge h0) (hge h0 self_mem_Ici)
    · rw [if_neg h.not_ge]
      exact ((hg t ⟨h.le, ht.2⟩).differentiableAt one_ne_zero).hasDerivAt.congr_of_eventuallyEq
        ((hge h0).eventuallyEq_of_mem (Ici_mem_nhds h))
  have hcd : ∀ {F : ℝ → E} {t : ℝ}, ContDiffAt ℝ 1 F t → ContinuousAt (deriv F) t := fun h => by
    have := (h.fderiv_right (m := 0) (by norm_num)).continuousAt
    exact this.clm_apply continuousAt_const
  refine ⟨?_, fun t ht => (hd t ht).deriv⟩
  rw [show (1 : WithTop ℕ∞) = 0 + 1 by norm_num, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo]
  refine ⟨fun t ht => (hd t ht).differentiableAt.differentiableWithinAt, by simp, ?_⟩
  rw [contDiffOn_zero]
  refine ContinuousOn.congr (fun t ht => ContinuousAt.continuousWithinAt ?_)
    fun t ht => (hd t ht).deriv
  rcases lt_trichotomy t c with h | rfl | h
  · exact (hcd (hf t ⟨ht.1, h.le⟩)).congr (hle.eventuallyEq_of_mem (Iic_mem_nhds h)).symm
  · exact continuousAt_iff_continuous_left_right.2
      ⟨(hcd (hf t ⟨ht.1, le_rfl⟩)).continuousWithinAt.congr hle (hle self_mem_Iic),
        (hcd (hg t ⟨le_rfl, ht.2⟩)).continuousWithinAt.congr (hge h1) (hge h1 self_mem_Ici)⟩
  · exact (hcd (hg t ⟨h.le, ht.2⟩)).congr ((hge h1).eventuallyEq_of_mem (Ici_mem_nhds h)).symm

/-- An increasing function with given value and slope at the end of an interval, and the value `0`
at its start. -/
private theorem exists_radial {τ r c : ℝ} (hτ : 0 < τ) (hr : 0 < r) (hc : 0 < c) :
    ∃ f : ℝ → ℝ, f 0 = 0 ∧ f τ = r ∧ deriv f τ = c ∧
      ∀ t ∈ Icc 0 τ, ContDiffAt ℝ 1 f t ∧ 0 < deriv f t := by
  set m := c * τ / r
  have hm : 0 < m := by positivity
  set D : ℝ → ℝ := fun t => m * τ + (1 - m) * t
  have hD : ∀ t ∈ Icc 0 τ, 0 < D t := fun t ht => by
    rcases ht.1.eq_or_lt with rfl | h0
    · simp only [D, mul_zero, add_zero]
      positivity
    · have := mul_nonneg hm.le (sub_nonneg.2 ht.2)
      simp only [D]
      linarith
  have hd : ∀ t ∈ Icc 0 τ, HasDerivAt (fun t => r * t / D t) (r * m * τ / D t ^ 2) t :=
    fun t ht => by
      have h1 : HasDerivAt D (1 - m) t :=
        (((hasDerivAt_id t).const_mul (1 - m)).const_add (m * τ)).congr_deriv (mul_one _)
      refine (((hasDerivAt_id t).const_mul r).div h1 (hD t ht).ne').congr_deriv ?_
      simp only [D, id]
      ring
  refine ⟨fun t => r * t / D t, by simp, ?_, ?_, fun t ht => ⟨?_, ?_⟩⟩
  · have : D τ = τ := by simp only [D]; ring
    simp only [this]
    field_simp
  · rw [(hd τ ⟨hτ.le, le_rfl⟩).deriv]
    have : D τ = τ := by simp only [D]; ring
    rw [this]
    simp only [m]
    field_simp
  · exact (contDiffAt_const.mul contDiffAt_id).div
      (contDiffAt_const.add (contDiffAt_const.mul contDiffAt_id)) (hD t ht).ne'
  · rw [(hd t ht).deriv]
    have := hD t ht
    positivity

variable {V D : Type*} (G : Canon.PropertyR.SphereGraph V D)

/-- Just after it leaves its disc an edge runs out along its ray. -/
private theorem exists_start (d : D) : ∃ τ ∈ Ioo (0 : ℝ) (1 / 2), ∃ r ∈ Ioo (1 : ℝ) 2,
    ∃ c > (0 : ℝ), G.arc d τ = G.chart (G.base d) (r * G.point d) ∧
      deriv (fun t => (G.arc d t : EuclideanSpace ℝ (Fin 3))) τ =
        c • fderiv ℝ (fun w => (G.chart (G.base d) w : EuclideanSpace ℝ (Fin 3)))
          (r * G.point d) (G.point d) ∧
      (∀ ρ ∈ Icc 1 r, ∃ s ∈ Icc 0 τ, G.arc d s = G.chart (G.base d) (ρ * G.point d)) ∧
      ∀ s ∈ Icc 0 τ, ∃ ρ ∈ Icc 1 r, G.arc d s = G.chart (G.base d) (ρ * G.point d) := by
  obtain ⟨δ₁, hδ₁, h₁⟩ := G.exists_radial d
  obtain ⟨δ₂, hδ₂, h₂⟩ := G.exists_velocity d
  obtain ⟨τ, hτ0, hτ⟩ : ∃ τ : ℝ, 0 < τ ∧ τ < min δ₁ (min δ₂ (1 / 2)) :=
    exists_between (lt_min hδ₁.1 (lt_min hδ₂.1 (by norm_num)))
  rw [lt_min_iff, lt_min_iff] at hτ
  obtain ⟨r, hr, c, hc, harc, hder⟩ := h₂ τ ⟨hτ0, hτ.2.1⟩
  refine ⟨τ, ⟨hτ0, hτ.2.2⟩, r, hr, c, hc, harc, hder, ?_⟩
  set I : ℝ → ℂ := fun s => invFunOn (G.chart (G.base d)) (ball 0 2) (G.arc d s)
  have hball : ∀ r ∈ Ico (1 : ℝ) 2, (r : ℂ) * G.point d ∈ ball (0 : ℂ) 2 := fun r hr => by
    rw [mem_ball_zero_iff, norm_mul, G.norm_point, Complex.norm_real,
      Real.norm_of_nonneg (zero_le_one.trans hr.1), mul_one]
    exact hr.2
  have hI : ∀ s ∈ Icc 0 τ, ∃ r ∈ Ico (1 : ℝ) 2, I s = r * G.point d ∧
      G.arc d s = G.chart (G.base d) (r * G.point d) := by
    intro s hs
    obtain ⟨r, hr, h⟩ : ∃ r ∈ Ico (1 : ℝ) 2, G.arc d s = G.chart (G.base d) (r * G.point d) := by
      rcases hs.1.eq_or_lt with rfl | h0
      · exact ⟨1, by norm_num, by rw [Complex.ofReal_one, one_mul]; exact G.arc_zero d⟩
      · obtain ⟨r, hr, h⟩ := h₁ s ⟨h0, hs.2.trans hτ.1.le⟩
        exact ⟨r, Ioo_subset_Ico_self hr, h⟩
    exact ⟨r, hr, by simp only [I]; rw [h, (G.injOn_chart _).leftInvOn_invFunOn (hball r hr)], h⟩
  have hnorm : ∀ s ∈ Icc 0 τ, I s = ‖I s‖ * G.point d := fun s hs => by
    obtain ⟨r, hr, h, -⟩ := hI s hs
    rw [h, norm_mul, G.norm_point, Complex.norm_real, Real.norm_of_nonneg (zero_le_one.trans hr.1),
      mul_one]
  have hc : ContinuousOn (fun s => ‖I s‖) (Icc 0 τ) :=
    ((G.continuousOn_invFunOn_chart (G.base d)).comp
      ((G.continuousOn_arc d).mono (Icc_subset_Icc_right (by linarith))) fun s hs => by
        obtain ⟨r, hr, -, h⟩ := hI s hs
        exact ⟨_, hball r hr, h.symm⟩).norm
  have h0 : ‖I 0‖ = 1 := by
    simp only [I]
    rw [G.arc_zero, (G.injOn_chart _).leftInvOn_invFunOn (G.point_mem_ball d), G.norm_point]
  have h1 : ‖I τ‖ = r := by
    simp only [I]
    rw [harc, (G.injOn_chart _).leftInvOn_invFunOn (hball r (Ioo_subset_Ico_self hr)), norm_mul,
      G.norm_point, Complex.norm_real, Real.norm_of_nonneg (zero_le_one.trans hr.1.le), mul_one]
  have harcI : ∀ s ∈ Icc 0 τ, G.arc d s = G.chart (G.base d) (‖I s‖ * G.point d) := fun s hs => by
    obtain ⟨r', -, h, h'⟩ := hI s hs
    rw [h', ← h, ← hnorm s hs]
  constructor
  · intro ρ hρ
    obtain ⟨s, hs, rfl⟩ := intermediate_value_Icc hτ0.le hc (h0.symm ▸ h1.symm ▸ hρ)
    exact ⟨s, hs, harcI s hs⟩
  · have hsub : Icc 0 τ ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc_right (by linarith)
    have hm : StrictMonoOn (fun s => ‖I s‖) (Icc 0 τ) :=
      hc.strictMonoOn_of_injOn_Icc hτ0.le (by rw [h0, h1]; exact hr.1.le) fun a ha b hb e =>
        G.injOn_arc d (hsub ha) (hsub hb) (by rw [harcI a ha, harcI b hb, e])
    exact fun s hs => ⟨‖I s‖, ⟨h0 ▸ hm.monotoneOn ⟨le_rfl, hτ0.le⟩ hs hs.1,
      h1 ▸ hm.monotoneOn hs ⟨hτ0.le, le_rfl⟩ hs.2⟩, harcI s hs⟩

/-- A chart of a fat-vertex graph has no velocity zero in any direction. -/
private theorem fderiv_ne_zero {v : V} {w p : ℂ} (hw : w ∈ ball (0 : ℂ) 2) (hp : p ≠ 0) :
    fderiv ℝ (fun w => (G.chart v w : EuclideanSpace ℝ (Fin 3))) w p ≠ 0 := fun h => by
  set L := fderiv ℝ (fun w => (G.chart v w : EuclideanSpace ℝ (Fin 3))) w
  have hdet : 0 < Canon.Link.frameDet (G.chart v w : EuclideanSpace ℝ (Fin 3)) (L 1)
      (L Complex.I) := G.chartDet_pos v w hw
  have hp' : p = (p.re : ℝ) • (1 : ℂ) + (p.im : ℝ) • Complex.I := by simp
  rw [hp', map_add, map_smul, map_smul] at h
  have e1 : Canon.Link.frameDet (G.chart v w : EuclideanSpace ℝ (Fin 3))
      (p.re • L 1 + p.im • L Complex.I) (L Complex.I) =
      p.re * Canon.Link.frameDet (G.chart v w : EuclideanSpace ℝ (Fin 3)) (L 1) (L Complex.I) := by
    simp [Canon.Link.frameDet, Matrix.det_fin_three]; ring
  have e2 : Canon.Link.frameDet (G.chart v w : EuclideanSpace ℝ (Fin 3)) (L 1)
      (p.re • L 1 + p.im • L Complex.I) =
      p.im * Canon.Link.frameDet (G.chart v w : EuclideanSpace ℝ (Fin 3)) (L 1) (L Complex.I) := by
    simp [Canon.Link.frameDet, Matrix.det_fin_three]; ring
  rw [h] at e1 e2
  refine hp (Complex.ext ?_ ?_)
  · exact (mul_eq_zero.1 (e1.symm.trans
      (by simp [Canon.Link.frameDet, Matrix.det_fin_three]))).resolve_right hdet.ne'
  · exact (mul_eq_zero.1 (e2.symm.trans
      (by simp [Canon.Link.frameDet, Matrix.det_fin_three]))).resolve_right hdet.ne'

/-- **The graphs of the proofs give official graphs.**  Shrink each disc of a fat-vertex graph in
the sphere to its centre, and continue the edges along the radii of the discs.  The result is an
official graph with the same vertices, darts, rotation and edges, and with the discs added it covers
the same points.  The permutation `sideStep`, which leads around the regions of the given graph, is
the face-tracing permutation of the official one. -/
theorem exists_embeddedSphereGraph : ∃ G' : Surface.EmbeddedSphereGraph V D,
    G'.chart = G.chart ∧ G'.base = G.base ∧ (∀ d, (G'.direction d : ℂ) = G.point d) ∧
      G'.flip = G.flip ∧ G'.rotation = G.rotation ∧
      (⋃ v, G.chart v '' closedBall 0 1) ∪ G'.carrier = G.carrier ∧
      G'.faceStep = G.sideStep := by
  choose τ hτ r hr c hc harc hder hcov hray using exists_start G
  choose f hf0 hfτ hfd hf using fun d =>
    exists_radial (hτ d).1 (zero_lt_one.trans (hr d).1) (hc d)
  have hmono : ∀ d, StrictMonoOn (f d) (Icc 0 (τ d)) := fun d =>
    strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (fun t ht => (hf d t ht).1.continuousAt.continuousWithinAt) fun t ht =>
        (hf d t (interior_subset ht)).2
  have hfcont : ∀ d, ContinuousOn (f d) (Icc 0 (τ d)) := fun d t ht =>
    (hf d t ht).1.continuousAt.continuousWithinAt
  have hfmem : ∀ d, ∀ t ∈ Icc 0 (τ d), f d t ∈ Icc 0 (r d) := fun d t ht =>
    ⟨hf0 d ▸ (hmono d).monotoneOn ⟨le_rfl, (hτ d).1.le⟩ ht ht.1,
      hfτ d ▸ (hmono d).monotoneOn ht ⟨(hτ d).1.le, le_rfl⟩ ht.2⟩
  have hnorm : ∀ d (x : ℝ), 0 ≤ x → ‖(x : ℂ) * G.point d‖ = x := fun d x hx => by
    rw [norm_mul, G.norm_point, Complex.norm_real, Real.norm_of_nonneg hx, mul_one]
  have hball : ∀ d, ∀ x ∈ Icc 0 (r d), (x : ℂ) * G.point d ∈ ball (0 : ℂ) 2 := fun d x hx => by
    rw [mem_ball_zero_iff, hnorm d x hx.1]
    exact hx.2.trans_lt (hr d).2
  -- the edge, on a radius, along the old edge, and on a radius again
  let u : D → ℝ → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := fun d t =>
    G.chart (G.base d) (f d t * G.point d)
  let arc : D → ℝ → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := fun d t =>
    if t ≤ τ d then u d t else if t < 1 - τ (G.flip d) then G.arc d t else u (G.flip d) (1 - t)
  have hu : ∀ d, u d (τ d) = G.arc d (τ d) := fun d => by simp only [u]; rw [hfτ, harc]
  have harcflip : ∀ d t, arc (G.flip d) t = arc d (1 - t) := fun d t => by
    have h1 := (hτ d).2
    have h2 := (hτ (G.flip d)).2
    simp only [arc, G.flip_flip]
    rcases le_or_gt t (τ (G.flip d)) with h | h
    · rw [if_pos h, if_neg (by linarith), if_neg (by linarith), sub_sub_cancel]
    · rw [if_neg h.not_ge]
      rcases lt_or_ge t (1 - τ d) with h' | h'
      · rw [if_pos h', if_neg (by linarith), if_pos (by linarith), G.arc_flip]
      · rw [if_neg h'.not_gt, if_pos (by linarith)]
  have huC : ∀ d, ∀ t ∈ Icc 0 (τ d),
      ContDiffAt ℝ 1 (fun t => (u d t : EuclideanSpace ℝ (Fin 3))) t ∧
      deriv (fun t => (u d t : EuclideanSpace ℝ (Fin 3))) t = deriv (f d) t •
        fderiv ℝ (fun w => (G.chart (G.base d) w : EuclideanSpace ℝ (Fin 3)))
          (f d t * G.point d) (G.point d) := fun d t ht => by
    have hw := hball d _ (hfmem d t ht)
    have h1 : ContDiffAt ℝ 1 (fun w => (G.chart (G.base d) w : EuclideanSpace ℝ (Fin 3)))
        (f d t * G.point d) :=
      ((G.contDiffOn_chart _).contDiffAt (isOpen_ball.mem_nhds hw)).of_le (by simp)
    have h2 : ContDiffAt ℝ 1 (fun t => (f d t : ℂ) * G.point d) t :=
      (Complex.ofRealCLM.contDiff.contDiffAt.comp t (hf d t ht).1).mul contDiffAt_const
    refine ⟨ContDiffAt.comp (f := fun t => (f d t : ℂ) * G.point d)
      (g := fun w => (G.chart (G.base d) w : EuclideanSpace ℝ (Fin 3))) t h1 h2,
      HasDerivAt.deriv ?_⟩
    have h3 : HasDerivAt (fun t => (f d t : ℂ) * G.point d) (deriv (f d) t * G.point d) t :=
      (((hf d t ht).1.differentiableAt one_ne_zero).hasDerivAt.ofReal_comp).mul_const _
    rw [← map_smul, Complex.real_smul]
    exact (h1.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt t h3
  have hC : ∀ d, ∀ t ∈ Ioo 0 (1 - τ (G.flip d)),
      ContDiffAt ℝ 1 (fun t => (arc d t : EuclideanSpace ℝ (Fin 3))) t ∧
      deriv (fun t => (arc d t : EuclideanSpace ℝ (Fin 3))) t ≠ 0 := fun d t ht => by
    have h1 := (hτ (G.flip d)).1
    have h2 := (hτ d).1
    have hG : ∀ t ∈ Ico (τ d) (1 - τ (G.flip d)),
        ContDiffAt ℝ 1 (fun t => (G.arc d t : EuclideanSpace ℝ (Fin 3))) t := fun t ht =>
      (G.contDiffOn_arc d).contDiffAt (Ioo_mem_nhds (by linarith [ht.1]) (by linarith [ht.2]))
    obtain ⟨k1, k2⟩ := contDiffOn_glue (a := 0)
      (fun t ht => (huC d t (Ioc_subset_Icc_self ht)).1) hG (congrArg Subtype.val (hu d)) (by
        rw [(huC d _ ⟨(hτ d).1.le, le_rfl⟩).2, hfd, hfτ, hder])
    have he : EqOn (fun t => (arc d t : EuclideanSpace ℝ (Fin 3)))
        (fun t => if t ≤ τ d then (u d t : EuclideanSpace ℝ (Fin 3)) else G.arc d t)
        (Ioo 0 (1 - τ (G.flip d))) := fun t ht => by
      simp only [arc]
      split_ifs with h3 h4
      exacts [rfl, rfl, absurd ht.2 h4]
    have hev := he.eventuallyEq_of_mem (Ioo_mem_nhds ht.1 ht.2)
    refine ⟨(k1.contDiffAt (Ioo_mem_nhds ht.1 ht.2)).congr_of_eventuallyEq hev, ?_⟩
    rw [hev.deriv_eq, k2 t ht]
    split_ifs with h
    · rw [(huC d t ⟨ht.1.le, h⟩).2]
      exact smul_ne_zero (hf d t ⟨ht.1.le, h⟩).2.ne'
        (fderiv_ne_zero G (hball d _ (hfmem d t ⟨ht.1.le, h⟩)) (G.point_ne_zero d))
    · exact G.deriv_arc_ne d t ⟨ht.1, by linarith [ht.2]⟩
  -- every point of an edge is at its start or in the middle, seen from one of its ends
  have hside : ∀ d, ∀ t ∈ Ioo (0 : ℝ) 1, ∃ e s, (e = d ∧ s = t ∨ e = G.flip d ∧ s = 1 - t) ∧
      arc d t = arc e s ∧ s ∈ Ioo 0 (1 - τ (G.flip e)) := fun d t ht => by
    rcases lt_or_ge t (1 - τ (G.flip d)) with h | h
    · exact ⟨d, t, .inl ⟨rfl, rfl⟩, rfl, ht.1, h⟩
    · refine ⟨G.flip d, 1 - t, .inr ⟨rfl, rfl⟩, by rw [harcflip, sub_sub_cancel],
        by linarith [ht.2], ?_⟩
      rw [G.flip_flip]
      linarith [(hτ d).2, (hτ (G.flip d)).2]
  have hlow : ∀ d, ∀ t ≤ τ d, arc d t = u d t := fun d t ht => if_pos ht
  have hmid : ∀ d, ∀ t ∈ Ioo (τ d) (1 - τ (G.flip d)), arc d t = G.arc d t := fun d t ht => by
    simp only [arc]
    rw [if_neg ht.1.not_ge, if_pos ht.2]
  have hmix : ∀ d e s t, s ∈ Ioc 0 (τ d) → t ∈ Ioo (τ e) (1 - τ (G.flip e)) →
      u d s ≠ G.arc e t := fun d e s t hs ht h => by
    have h1 := (hτ e).1
    have h2 := (hτ (G.flip e)).1
    have ht' : t ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hfm := hfmem d s (Ioc_subset_Icc_self hs)
    obtain ⟨d', ρ, -, hρ, he⟩ := (G.chart_mem_arcs (G.base d) _ (hball d _ hfm)).1
      (mem_iUnion.2 ⟨e, t, Ioo_subset_Icc_self ht', h.symm⟩)
    have hn := congrArg norm he
    rw [hnorm d _ hfm.1, hnorm d' _ (zero_le_one.trans hρ.1)] at hn
    obtain ⟨s', hs', he'⟩ := hcov d (f d s) ⟨hn ▸ hρ.1, hfm.2⟩
    rcases (G.eq_of_arc_mem ht').2 d s' (Icc_subset_Icc_right (by linarith [(hτ d).2]) hs')
      (he'.trans h) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · linarith [ht.1, hs'.2]
    · linarith [ht.2, hs'.2]
  have hinj : ∀ {d e s t}, s ∈ Ioo 0 (1 - τ (G.flip d)) → t ∈ Ioo 0 (1 - τ (G.flip e)) →
      arc d s = arc e t → e = d ∧ t = s ∨ e = G.flip d ∧ t = 1 - s := by
    intro d e s t hs ht h
    rcases le_or_gt s (τ d) with h1 | h1 <;> rcases le_or_gt t (τ e) with h2 | h2
    · rw [hlow d s h1, hlow e t h2] at h
      have hs' := hfmem d s ⟨hs.1.le, h1⟩
      have ht' := hfmem e t ⟨ht.1.le, h2⟩
      have hb : G.base d = G.base e := G.disjoint_chart.eq fun hd => hd.ne_of_mem
        (mem_image_of_mem _ (hball d _ hs')) (mem_image_of_mem _ (hball e _ ht')) h
      simp only [u] at h
      rw [hb] at h
      have h' := G.injOn_chart _ (hball d _ hs') (hball e _ ht') h
      have hn := congrArg norm h'
      rw [hnorm d _ hs'.1, hnorm e _ ht'.1] at hn
      have h0 : (f e t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2
        (hf0 e ▸ hmono e ⟨le_rfl, (hτ e).1.le⟩ ⟨ht.1.le, h2⟩ ht.1).ne'
      rw [hn] at h'
      obtain rfl := G.eq_of_point_eq hb (mul_left_cancel₀ h0 h')
      exact .inl ⟨rfl, (hmono d).injOn ⟨ht.1.le, h2⟩ ⟨hs.1.le, h1⟩ hn.symm⟩
    · rw [hlow d s h1, hmid e t ⟨h2, ht.2⟩] at h
      exact absurd h (hmix d e s t ⟨hs.1, h1⟩ ⟨h2, ht.2⟩)
    · rw [hmid d s ⟨h1, hs.2⟩, hlow e t h2] at h
      exact absurd h.symm (hmix e d t s ⟨ht.1, h2⟩ ⟨h1, hs.2⟩)
    · rw [hmid d s ⟨h1, hs.2⟩, hmid e t ⟨h2, ht.2⟩] at h
      have k1 := (hτ (G.flip d)).1
      have k2 := (hτ (G.flip e)).1
      rcases (G.eq_of_arc_mem ⟨hs.1, by linarith [hs.2]⟩).2 e t ⟨ht.1.le, by linarith [ht.2]⟩
        h.symm with h | ⟨h, h'⟩
      exacts [.inl h, .inr ⟨h, by linarith⟩]
  have hC' : ∀ d, ∀ t ∈ Ioo (0 : ℝ) 1,
      ContDiffAt ℝ 1 (fun t => (arc d t : EuclideanSpace ℝ (Fin 3))) t ∧
      deriv (fun t => (arc d t : EuclideanSpace ℝ (Fin 3))) t ≠ 0 := fun d t ht => by
    obtain ⟨e, s, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, -, hs⟩ := hside d t ht
    · exact hC e s hs
    · obtain ⟨k1, k2⟩ := hC _ _ hs
      have he : (fun t => (arc d t : EuclideanSpace ℝ (Fin 3))) =
          fun t => (arc (G.flip d) (1 - t) : EuclideanSpace ℝ (Fin 3)) := by
        funext t
        rw [harcflip, sub_sub_cancel]
      rw [he]
      refine ⟨ContDiffAt.comp (f := fun t => 1 - t)
        (g := fun t => (arc (G.flip d) t : EuclideanSpace ℝ (Fin 3))) t k1
          (contDiffAt_const.sub contDiffAt_id), ?_⟩
      rw [deriv_comp_const_sub fun t => (arc (G.flip d) t : EuclideanSpace ℝ (Fin 3))]
      exact neg_ne_zero.2 k2
  have hcont0 : ∀ d, ContinuousAt (arc d) 0 := fun d => by
    have h := (huC d 0 ⟨le_rfl, (hτ d).1.le⟩).1.continuousAt
    exact (IsInducing.subtypeVal.continuousAt_iff.2 h).congr
      (mem_of_superset (Iic_mem_nhds (hτ d).1) fun t ht => (hlow d t ht).symm)
  have hcont : ∀ d, ContinuousOn (arc d) (Icc 0 1) := fun d t ht => by
    refine ContinuousAt.continuousWithinAt ?_
    rcases ht.1.eq_or_lt with rfl | h0
    · exact hcont0 d
    rcases ht.2.eq_or_lt with rfl | h1
    · have he : arc d = fun t => arc (G.flip d) (1 - t) := by
        funext t
        rw [harcflip, sub_sub_cancel]
      rw [he]
      exact ContinuousAt.comp_of_eq (hcont0 (G.flip d)) (by fun_prop) (by simp)
    · exact IsInducing.subtypeVal.continuousAt_iff.2 (hC' d t ⟨h0, h1⟩).1.continuousAt
  choose q hq using fun d => (⟨⟨G.point d, mem_sphere_zero_iff_norm.2 (G.norm_point d)⟩, rfl⟩ :
    ∃ q : Circle, (q : ℂ) = G.point d)
  let G' : Surface.EmbeddedSphereGraph V D :=
    { chart := G.chart
      contDiffOn_chart := fun v => (G.contDiffOn_chart v).mono (ball_subset_ball one_le_two)
      injOn_chart := fun v => (G.injOn_chart v).mono (ball_subset_ball one_le_two)
      tripleProduct_pos := fun v w hw => G.chartDet_pos v w (ball_subset_ball one_le_two hw)
      disjoint_chart := fun v v' h => (G.disjoint_chart h).mono
        (image_mono (ball_subset_ball one_le_two)) (image_mono (ball_subset_ball one_le_two))
      base := G.base
      direction := q
      direction_injective := fun {d e} hb h => G.eq_of_point_eq hb (by rw [← hq, ← hq, h])
      flip := G.flip
      flip_flip := G.flip_flip
      flip_ne := G.flip_ne
      rotation := G.rotation
      base_rotation := G.base_rotation
      rotation_next := fun d => by
        obtain ⟨θ, hθ, h1, h2⟩ := G.rotation_next d
        refine ⟨θ, hθ, Circle.ext ?_, fun e he φ hφ h => h2 e he φ hφ ?_⟩
        · rw [Circle.coe_mul, Circle.coe_exp, hq, hq, h1]
        · rw [← hq, ← hq, h, Circle.coe_mul, Circle.coe_exp]
      arc := arc
      continuousOn_arc := hcont
      contDiffOn_arc := fun d t ht => (hC' d t ht).1.contDiffWithinAt
      deriv_arc_ne_zero := fun d t ht => (hC' d t ht).2
      arc_zero := fun d => by
        rw [hlow d 0 (hτ d).1.le]
        simp only [u]
        rw [hf0, Complex.ofReal_zero, zero_mul]
      arc_flip := fun d t _ => harcflip d t
      eq_of_arc_eq := fun {d e s t} hs ht h => by
        obtain ⟨d', s', hd, hs1, hs2⟩ := hside d s hs
        obtain ⟨e', t', he, ht1, ht2⟩ := hside e t ht
        rw [hs1, ht1] at h
        have hff : ∀ {a b}, G.flip a = G.flip b → a = b := fun h => G.flip.injective h
        rcases hinj hs2 ht2 h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          rcases hd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases he with ⟨h, h'⟩ | ⟨h, h'⟩
        · exact .inl ⟨h.symm, h'.symm⟩
        · exact .inr ⟨by rw [h, G.flip_flip], by linarith⟩
        · exact .inr ⟨h.symm, h'.symm⟩
        · exact .inl ⟨(hff h).symm, by linarith⟩
        · exact .inr ⟨h.symm, h'.symm⟩
        · exact .inl ⟨(hff h).symm, by linarith⟩
        · exact .inl ⟨by rw [← h, G.flip_flip], by linarith⟩
        · exact .inr ⟨by rw [← hff h], by linarith⟩
      exists_radius := fun d => by
        obtain ⟨s, hs, hs1⟩ := intermediate_value_Icc (hτ d).1.le (hfcont d)
          (show (1 : ℝ) ∈ Icc (f d 0) (f d (τ d)) by
            rw [hf0, hfτ]
            exact ⟨zero_le_one, (hr d).1.le⟩)
        have hs0 : 0 < s := hs.1.lt_of_ne' fun h => by simp [h, hf0] at hs1
        have himage : f d '' Ioo 0 s = Ioo 0 1 := by
          refine Subset.antisymm ?_ ?_
          · rintro _ ⟨t, ht, rfl⟩
            have ht' : t ∈ Icc 0 (τ d) := ⟨ht.1.le, ht.2.le.trans hs.2⟩
            exact ⟨hf0 d ▸ hmono d ⟨le_rfl, (hτ d).1.le⟩ ht' ht.1, hs1 ▸ hmono d ht' hs ht.2⟩
          · have := intermediate_value_Ioo hs.1 ((hfcont d).mono (Icc_subset_Icc_right hs.2))
            rwa [hf0, hs1] at this
        refine ⟨s, ⟨hs0, by linarith [hs.2, (hτ d).2]⟩, ?_⟩
        rw [← himage, image_image]
        exact image_congr fun t ht => by rw [hlow d t (ht.2.le.trans hs.2), hq]
      mem_radius := fun v w hw d t ht h => by
        obtain ⟨e, s, -, he, hs⟩ := hside d t ht
        rw [he] at h
        rcases le_or_gt s (τ e) with h1 | h1
        · rw [hlow e s h1] at h
          have hf' := hfmem e s ⟨hs.1.le, h1⟩
          have hw' := ball_subset_ball one_le_two hw
          obtain rfl : v = G.base e := G.disjoint_chart.eq fun hd => hd.ne_of_mem
            (mem_image_of_mem _ hw') (mem_image_of_mem _ (hball e _ hf')) h
          have hwe := G.injOn_chart _ hw' (hball e _ hf') h
          refine ⟨e, rfl, f e s, ⟨?_, ?_⟩, by rw [hq, hwe]⟩
          · exact hf0 e ▸ hmono e ⟨le_rfl, (hτ e).1.le⟩ ⟨hs.1.le, h1⟩ hs.1
          · rwa [hwe, mem_ball_zero_iff, hnorm e _ hf'.1] at hw
        · rw [hmid e s ⟨h1, hs.2⟩] at h
          exact absurd ⟨w, ball_subset_closedBall hw, h⟩
            ((G.eq_of_arc_mem ⟨hs.1, by linarith [hs.2, (hτ (G.flip e)).1]⟩).1 v) }
  refine ⟨G', rfl, rfl, hq, rfl, rfl, ?_, rfl⟩
  have hback : ∀ d, ∀ t ∈ Icc 0 (τ d), G.arc d t ∈ ⋃ d, arc d '' Ioo 0 1 := fun d t ht => by
    obtain ⟨ρ, hρ, h⟩ := hray d t ht
    obtain ⟨s, hs, rfl⟩ := intermediate_value_Icc (hτ d).1.le (hfcont d)
      (show ρ ∈ Icc (f d 0) (f d (τ d)) by
        rw [hf0, hfτ]
        exact ⟨zero_le_one.trans hρ.1, hρ.2⟩)
    have hs0 : 0 < s := hs.1.lt_of_ne' fun h => by
      rw [h, hf0] at hρ
      linarith [hρ.1]
    exact mem_iUnion.2 ⟨d, s, ⟨hs0, by linarith [hs.2, (hτ d).2]⟩, by rw [hlow d s hs.2, h]⟩
  refine Subset.antisymm (union_subset subset_union_left (union_subset ?_ ?_))
    (union_subset subset_union_left ?_)
  · rintro _ ⟨v, rfl⟩
    exact .inl (mem_iUnion.2 ⟨v, 0, by simp, rfl⟩)
  · refine iUnion_subset fun d => ?_
    rintro _ ⟨t, ht, rfl⟩
    obtain ⟨e, s, -, he, hs⟩ := hside d t ht
    show arc d t ∈ _
    rw [he]
    rcases le_or_gt s (τ e) with h1 | h1
    · have hf' := hfmem e s ⟨hs.1.le, h1⟩
      rw [hlow e s h1]
      rcases le_total (f e s) 1 with h | h
      · exact .inl (mem_iUnion.2 ⟨_, _, by rwa [mem_closedBall_zero_iff, hnorm e _ hf'.1], rfl⟩)
      · obtain ⟨s', hs', h'⟩ := hcov e (f e s) ⟨h, hf'.2⟩
        exact .inr (mem_iUnion.2 ⟨e, s', ⟨hs'.1, by linarith [hs'.2, (hτ e).2]⟩, h'⟩)
    · rw [hmid e s ⟨h1, hs.2⟩]
      exact G.arc_mem_carrier ⟨hs.1.le, by linarith [hs.2, (hτ (G.flip e)).1]⟩
  · refine iUnion_subset fun d => ?_
    rintro _ ⟨t, ht, rfl⟩
    refine .inr (.inr ?_)
    rcases le_or_gt t (τ d) with h1 | h1
    · exact hback d t ⟨ht.1, h1⟩
    rcases lt_or_ge t (1 - τ (G.flip d)) with h2 | h2
    · exact mem_iUnion.2 ⟨d, t, ⟨by linarith [(hτ d).1], by linarith [(hτ (G.flip d)).1]⟩,
        hmid d t ⟨h1, h2⟩⟩
    · have := hback (G.flip d) (1 - t) ⟨by linarith [ht.2], by linarith⟩
      rwa [G.arc_flip, sub_sub_cancel] at this

end Published2.Links.SphereGraph
