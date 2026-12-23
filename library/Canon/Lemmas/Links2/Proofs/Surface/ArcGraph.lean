/-
Graphs of arcs with fans at all their points, and the official embedded graphs.
-/
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Straight.TorusCircles
import Canon.Lemmas.Jordan.PlaneSchoenflies
import Canon.Lemmas.MarkedSurface.ArcCurve.Tame
import Canon.Lemmas.Surface.ArcGraph
import Canon.Published2.EmbeddedGraph

/-!
# Graphs of arcs in a surface

`Surface.IsArcGraph P c` describes a graph in a surface by arcs `c` with their ends in a finite set
`P`: the arcs are simple, they meet in `P` only, and every point of the graph has a plane around it
in which the graph is a *fan* of two or more rays.  The official embedded graphs are the graphs `G`
on the points of the surface whose edges are simple arcs, so that no condition asks for planes.

## Main results

* `Published2.Links.ArcGraph.isArcGraph_iff`: the arcs `c` and the points `P` are a graph in the
  sense of `Surface.IsArcGraph` exactly when they are the edges and the vertices of an official
  embedded graph without vertices of valence zero or one.

That the planes exist is the theorem of Schoenflies, which makes the arcs at a vertex a star of
rays (`MarkedSurface.exists_homeomorph_germ_star`).  A homeomorphism of the circle then spaces the
rays equally (`exists_homeomorph_star`).
-/

open Set Metric Topology Graph
open scoped unitInterval Real

namespace Published2.Links.ArcGraph

/-! ### Stars with equally spaced rays -/

/-- A homeomorphism of the circle extends to the plane, linearly on the rays. -/
theorem exists_cone (φ : Circle ≃ₜ Circle) :
    ∃ Ψ : ℂ ≃ₜ ℂ, ∀ (r : ℝ) (w : Circle), 0 ≤ r → Ψ (r * w) = r * φ w := by
  classical
  let h (φ : Circle ≃ₜ Circle) (z : ℂ) : ℂ := if hz : z ∈ sphere (0 : ℂ) 1 then φ ⟨z, hz⟩ else 0
  have hφ (φ : Circle ≃ₜ Circle) (w : Circle) : h φ w = φ w := dif_pos w.2
  have hc (φ : Circle ≃ₜ Circle) : ContinuousOn (h φ) (sphere 0 1) :=
    continuousOn_iff_continuous_domRestrict.2
      ((continuous_subtype_val.comp φ.continuous).congr fun w ↦ (hφ φ w).symm)
  have hm (φ : Circle ≃ₜ Circle) : MapsTo (h φ) (sphere 0 1) (sphere 0 1) :=
    fun z hz ↦ (hφ φ ⟨z, hz⟩).symm ▸ (φ ⟨z, hz⟩).2
  have hi (φ : Circle ≃ₜ Circle) (z : ℂ) (hz : z ∈ sphere (0 : ℂ) 1) : h φ.symm (h φ z) = z := by
    obtain ⟨w, rfl⟩ : ∃ w : Circle, (w : ℂ) = z := ⟨⟨z, hz⟩, rfl⟩
    rw [hφ, hφ, φ.symm_apply_apply]
  refine ⟨⟨⟨Jordan.circleCone (h φ), Jordan.circleCone (h φ.symm),
    Jordan.circleCone_circleCone (hm φ) (hi φ), Jordan.circleCone_circleCone (hm _) (hi φ.symm)⟩,
    Jordan.continuous_circleCone (hc φ) (hm φ), Jordan.continuous_circleCone (hc _) (hm _)⟩,
    fun r w hr ↦ ?_⟩
  change Jordan.circleCone (h φ) _ = _
  rcases hr.eq_or_lt with rfl | hr
  · simp
  · have hn : ‖(r : ℂ) * w‖ = r := by simp [abs_of_pos hr, Circle.norm_coe]
    rw [Jordan.circleCone, hn, mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.2 hr.ne'), hφ]

/-- A point off the origin lies on the ray of one unit vector only. -/
theorem eq_of_mul_eq_mul {r t : ℝ} {u v : ℂ} (hr : 0 < r) (ht : 0 ≤ t) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (h : r * u = t * v) : u = v := by
  obtain rfl : r = t := by simpa [hu, hv, abs_of_pos hr, abs_of_nonneg ht] using congrArg norm h
  exact mul_left_cancel₀ (by exact_mod_cast hr.ne') h

/-- A star with `k` rays is, up to a homeomorphism of the plane, the star with the `k` rays in the
directions of the roots of unity. -/
theorem exists_homeomorph_star {D : Finset ℂ} (hD : ∀ u ∈ D, ‖u‖ = 1) (hne : D.Nonempty) :
    ∃ Ψ : ℂ ≃ₜ ℂ, Ψ 0 = 0 ∧ ∀ z, Ψ z ∈ MarkedSurface.star D ↔ z ∈ Surface.star D.card := by
  classical
  have hn : D.card ≠ 0 := hne.card_pos.ne'
  have : NeZero D.card := ⟨hn⟩
  let j : D → Circle := fun u ↦ ⟨u, mem_sphere_zero_iff_norm.2 (hD u u.2)⟩
  have hj : Function.Injective j := fun u v h ↦ Subtype.ext (congrArg (fun w : Circle ↦ (w : ℂ)) h)
  have hZ (w : Circle) : w ∈ D.attach.image j ↔ (w : ℂ) ∈ D := by
    simp only [Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
    exact ⟨fun ⟨u, hu, h⟩ ↦ h ▸ hu, fun h ↦ ⟨w, h, rfl⟩⟩
  obtain ⟨φ, hφ⟩ := CyclicSurgery.exists_homeomorph_exp_eq (Z := D.attach.image j)
    (by simpa using hne)
  rw [Finset.card_image_of_injective _ hj, Finset.card_attach] at hφ
  have hroot (w : Circle) : (φ w : ℂ) ∈ D ↔ (w : ℂ) ^ D.card = 1 := by
    rw [← hZ, ← Finset.mem_coe, ← hφ, φ.injective.mem_set_image,
      ← show ((Units.mk0 (w : ℂ) w.coe_ne_zero : ℂˣ) : ℂ) = w from rfl, ← Units.val_pow_eq_pow_val,
      Units.val_eq_one, ← mem_rootsOfUnity, Complex.mem_rootsOfUnity]
    simp only [mem_image, mem_Iio, Units.val_mk0]
    refine exists_congr fun i ↦ and_congr_right fun _ ↦ ?_
    rw [← Circle.coe_inj, Circle.coe_exp]
    push_cast
    ring_nf
  obtain ⟨Ψ, hΨ⟩ := exists_cone φ
  have h0 : Ψ 0 = 0 := by simpa using hΨ 0 1 le_rfl
  refine ⟨Ψ, h0, fun z ↦ ?_⟩
  rcases eq_or_ne z 0 with rfl | hz
  · obtain ⟨u, hu⟩ := hne
    exact iff_of_true (h0.symm ▸ ⟨u, hu, 0, le_rfl, by simp⟩) (Surface.zero_mem_star hn)
  obtain ⟨w, hw⟩ : ∃ w : Circle, z = ‖z‖ * w :=
    ⟨⟨z / ‖z‖, Jordan.div_norm_mem_sphere hz⟩, by
      rw [mul_div_cancel₀ _ (by simpa using hz)]⟩
  have hr : 0 < ‖z‖ := norm_pos_iff.2 hz
  rw [hw, hΨ _ _ hr.le]
  constructor
  · rintro ⟨u, hu, t, ht, h⟩
    have hw1 := (hroot w).1 (eq_of_mul_eq_mul hr ht (Circle.norm_coe _) (hD u hu) h ▸ hu)
    simp only [Surface.star, mem_ofPred_eq, mul_pow, hw1, mul_one]
    norm_cast
    exact ⟨rfl, by positivity⟩
  · intro h
    obtain ⟨u, t, hu, hu1, ht, h⟩ := Surface.exists_ray h (hw ▸ hz)
    rw [← eq_of_mul_eq_mul hr ht.le (Circle.norm_coe _) hu1 h, ← hroot] at hu
    exact ⟨_, hu, _, hr.le, rfl⟩

/-- Two arcs that leave the origin along the same ray meet again. -/
theorem exists_eq_of_ray {f g : ℝ → ℂ} {u : ℂ} {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hu : ‖u‖ = 1)
    (hf : ContinuousOn f (Icc 0 a)) (hg : ContinuousOn g (Icc 0 b)) (hf0 : f 0 = 0) (hg0 : g 0 = 0)
    (hfu : ∀ t ∈ Ioc 0 a, ∃ r : ℝ, 0 < r ∧ f t = r * u)
    (hgu : ∀ t ∈ Ioc 0 b, ∃ r : ℝ, 0 < r ∧ g t = r * u) :
    ∃ s ∈ Ioc 0 a, ∃ t ∈ Ioc 0 b, f s = g t := by
  have key {f : ℝ → ℂ} {a : ℝ} (ha : 0 < a) (hf : ContinuousOn f (Icc 0 a)) (hf0 : f 0 = 0)
      (hfu : ∀ t ∈ Ioc 0 a, ∃ r : ℝ, 0 < r ∧ f t = r * u) :
      0 < ‖f a‖ ∧ ∀ m : ℝ, 0 < m → m ≤ ‖f a‖ → ∃ s ∈ Ioc 0 a, f s = m * u := by
    have hn (t : ℝ) (ht : t ∈ Ioc 0 a) : 0 < ‖f t‖ ∧ f t = ‖f t‖ * u := by
      obtain ⟨r, hr, h⟩ := hfu t ht
      have : ‖f t‖ = r := by simp [h, hu, abs_of_pos hr]
      exact ⟨this ▸ hr, this.symm ▸ h⟩
    refine ⟨(hn a (right_mem_Ioc.2 ha)).1, fun m hm hma ↦ ?_⟩
    obtain ⟨s, hs, h⟩ := intermediate_value_Icc ha.le hf.norm (show m ∈ Icc ‖f 0‖ ‖f a‖ by
      simpa [hf0] using ⟨hm.le, hma⟩)
    have h : ‖f s‖ = m := h
    have hs0 : 0 < s := hs.1.lt_of_ne fun h0 ↦ by simp [← h, ← h0, hf0] at hm
    exact ⟨s, ⟨hs0, hs.2⟩, h ▸ (hn s ⟨hs0, hs.2⟩).2⟩
  obtain ⟨hfa, hf'⟩ := key ha hf hf0 hfu
  obtain ⟨hgb, hg'⟩ := key hb hg hg0 hgu
  obtain ⟨s, hs, h⟩ := hf' (min ‖f a‖ ‖g b‖) (lt_min hfa hgb) (min_le_left _ _)
  obtain ⟨t, ht, h'⟩ := hg' (min ‖f a‖ ‖g b‖) (lt_min hfa hgb) (min_le_right _ _)
  exact ⟨s, hs, t, ht, h.trans h'.symm⟩

/-! ### Embedded planes -/

variable {S : Type} [TopologicalSpace S]

/-- A set that is a cone in a chart at `x` is this cone in an embedded plane around `x` that is as
small as one likes. -/
theorem exists_plane_of_planarAt {K : Set S} {x : S} {A : Set ℂ}
    (h : MarkedSurface.PlanarAt K x A) (hA : ∀ (r : ℝ) (z : ℂ), 0 < r → (r * z ∈ A ↔ z ∈ A))
    {U : Set S} (hU : U ∈ 𝓝 x) :
    ∃ e : ℂ → S, IsOpenEmbedding e ∧ e 0 = x ∧ range e ⊆ U ∧ ∀ z, e z ∈ K ↔ z ∈ A := by
  obtain ⟨χ, hx, h0, hχ⟩ := h
  rw [MarkedSurface.image_inter_source_eq_iff] at hχ
  have ht : (0 : ℂ) ∈ χ.target := h0 ▸ χ.map_source hx
  have hx' : χ.symm 0 = x := h0 ▸ χ.left_inv hx
  obtain ⟨ρ, hρ, hball⟩ := Metric.mem_nhds_iff.1 (Filter.inter_mem (χ.open_target.mem_nhds ht)
    ((χ.continuousAt_symm ht).preimage_mem_nhds (hx'.symm ▸ hU)))
  let B := OpenPartialHomeomorph.univBall (0 : ℂ) ρ
  have hB (z : ℂ) : B z ∈ ball (0 : ℂ) ρ := by
    have := B.map_source (x := z) (by simp [B])
    rwa [OpenPartialHomeomorph.univBall_target _ hρ] at this
  have hBz (z : ℂ) : ∃ r : ℝ, 0 < r ∧ B z = r * z := by
    refine ⟨ρ * (√(1 + ‖z‖ ^ 2))⁻¹, by positivity, ?_⟩
    simp only [B, OpenPartialHomeomorph.univBall, dif_pos hρ]
    change ρ • OpenPartialHomeomorph.univUnitBall z +ᵥ (0 : ℂ) = _
    simp [OpenPartialHomeomorph.univUnitBall_apply, mul_assoc]
  refine ⟨B.trans χ.symm, OpenPartialHomeomorph.isOpenEmbedding _ ?_, ?_, ?_, fun z ↦ ?_⟩
  · ext z
    simp [B, (hball (hB z)).1]
  · simp [B, hx']
  · rintro _ ⟨z, rfl⟩
    exact (hball (hB z)).2
  · have h1 := (hball (hB z)).1
    obtain ⟨r, hr, hz⟩ := hBz z
    rw [OpenPartialHomeomorph.coe_trans, Function.comp_apply, hχ _ (χ.map_target h1),
      χ.right_inv h1, hz, hA r z hr]

/-- A path that starts at the centre of an embedded plane runs in the plane for a while. -/
theorem exists_pullback {e : ℂ → S} (he : IsOpenEmbedding e) {γ : ℝ → S} (hγ : Continuous γ)
    (h0 : γ 0 = e 0) : ∃ δ ∈ Ioc (0 : ℝ) (1 / 3), ∃ f : ℝ → ℂ, ContinuousOn f (Icc 0 δ) ∧
      f 0 = 0 ∧ ∀ t ∈ Icc 0 δ, e (f t) = γ t := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 (he.isOpen_range.preimage hγ) 0 ⟨0, h0.symm⟩
  let χ := he.toOpenPartialHomeomorph e
  have hδ : ∀ t ∈ Icc 0 (min (ε / 2) (1 / 3)), γ t ∈ range e := fun t ht ↦ hball (by
    rw [mem_ball_zero_iff, Real.norm_of_nonneg ht.1]
    linarith [ht.2.trans (min_le_left _ _)])
  refine ⟨min (ε / 2) (1 / 3), ⟨lt_min (half_pos hε) (by norm_num), min_le_right _ _⟩,
    fun t ↦ χ.symm (γ t), χ.continuousOn_symm.comp hγ.continuousOn fun t ht ↦ ?_, ?_,
    fun t ht ↦ χ.right_inv ?_⟩
  · simpa [χ] using hδ t ht
  · change χ.symm (γ 0) = 0
    rw [h0]
    exact χ.left_inv (x := 0) (by simp [χ])
  · simpa [χ] using hδ t ht

/-! ### Families of arcs -/

section Family

variable {ι : Type*} {P : Finset S} {c : ι → C(I, S)}

/-- The arcs `c` join points of `P` and are simple and disjoint off these points. -/
structure IsArcFamily (P : Finset S) (c : ι → C(I, S)) : Prop where
  /-- The ends of the arcs lie in `P`. -/
  ends : ∀ l, c l 0 ∈ P ∧ c l 1 ∈ P
  /-- The other points of the arcs do not. -/
  notMem : ∀ l, ∀ s : I, 0 < s → s < 1 → c l s ∉ P
  /-- The other points lie on one arc only, and once. -/
  injective : ∀ l l', ∀ s s' : I, 0 < s → s < 1 → c l s = c l' s' → l = l' ∧ s = s'

/-- The two halves of the arcs, each traversed from its end in `P`. -/
noncomputable def leg (c : ι → C(I, S)) (p : ι × Bool) (t : ℝ) : S :=
  c p.1 (if p.2 then unitInterval.symm (projIcc 0 1 zero_le_one t) else projIcc 0 1 zero_le_one t)

/-- The halves are continuous. -/
theorem continuous_leg (p : ι × Bool) : Continuous (leg c p) := by
  refine (c p.1).continuous.comp ?_
  split_ifs
  · exact unitInterval.continuous_symm.comp continuous_projIcc
  · exact continuous_projIcc

/-- The first half starts at the start of the arc. -/
@[simp]
theorem leg_false_zero (l : ι) : leg c (l, false) 0 = c l 0 := by simp [leg]

/-- The second half, traversed backwards, starts at the end of the arc. -/
@[simp]
theorem leg_true_zero (l : ι) : leg c (l, true) 0 = c l 1 := by simp [leg]

/-- The parameters of the halves. -/
theorem exists_leg_eq (p : ι × Bool) {t : ℝ} (ht : t ∈ Ioc 0 (1 / 2)) :
    ∃ s : I, 0 < s ∧ s < 1 ∧ leg c p t = c p.1 s ∧ (s : ℝ) = if p.2 then 1 - t else t := by
  have h : projIcc 0 1 zero_le_one t = (⟨t, ht.1.le, by linarith [ht.2]⟩ : I) :=
    projIcc_of_mem _ _
  obtain ⟨l, b⟩ := p
  refine ⟨_, ?_, ?_, rfl, ?_⟩ <;> cases b <;> simp [h, ← Subtype.coe_lt_coe] <;>
    linarith [ht.1, ht.2]

/-- A point of the arcs lies on one of the halves. -/
theorem iUnion_leg : ⋃ l, range (c l) = ⋃ p, leg c p '' Icc 0 (1 / 2) := by
  refine Subset.antisymm (iUnion_subset ?_) (iUnion_subset ?_)
  · rintro l _ ⟨s, rfl⟩
    rcases le_total (s : ℝ) (1 / 2) with hs | hs
    · exact mem_iUnion.2 ⟨(l, false), s, ⟨s.2.1, hs⟩, by simp [leg]⟩
    · refine mem_iUnion.2 ⟨(l, true), 1 - s, ⟨by linarith [s.2.2], by linarith⟩, ?_⟩
      have : projIcc 0 1 zero_le_one (1 - (s : ℝ)) = unitInterval.symm s :=
        projIcc_val zero_le_one (unitInterval.symm s)
      simp [leg, this]
  · rintro p _ ⟨t, -, rfl⟩
    exact mem_iUnion.2 ⟨p.1, _, rfl⟩

namespace IsArcFamily

variable (h : IsArcFamily P c)
include h

/-- An arc takes no value twice but at its ends. -/
theorem eq_or {l : ι} {s t : I} (hst : c l s = c l t) :
    s = t ∨ (s = 0 ∧ t = 1) ∨ (s = 1 ∧ t = 0) := by
  by_cases hs : 0 < s ∧ s < 1
  · exact .inl (h.injective _ _ s t hs.1 hs.2 hst).2
  by_cases ht : 0 < t ∧ t < 1
  · exact .inl (h.injective _ _ t s ht.1 ht.2 hst.symm).2.symm
  have key (s : I) (hs : ¬ (0 < s ∧ s < 1)) : s = 0 ∨ s = 1 := by
    rw [unitInterval.pos_iff_ne_zero, unitInterval.lt_one_iff_ne_one] at hs
    tauto
  rcases key s hs with rfl | rfl <;> rcases key t ht with rfl | rfl <;> simp

/-- Two arcs meet in `P` only. -/
theorem inter_subset {l l' : ι} (hl : l ≠ l') : range (c l) ∩ range (c l') ⊆ P := by
  rintro _ ⟨⟨s, rfl⟩, s', hs⟩
  by_contra hP
  have h0 : s ≠ 0 := by
    rintro rfl
    exact hP (h.ends l).1
  have h1 : s ≠ 1 := by
    rintro rfl
    exact hP (h.ends l).2
  exact hl (h.injective l l' s s' (unitInterval.pos_iff_ne_zero.2 h0)
    (unitInterval.lt_one_iff_ne_one.2 h1) hs.symm).1

/-- The halves avoid `P` off their first points. -/
theorem leg_notMem (p : ι × Bool) {t : ℝ} (ht : t ∈ Ioc 0 (1 / 2)) : leg c p t ∉ P := by
  obtain ⟨s, h0, h1, hs, -⟩ := exists_leg_eq (c := c) p ht
  exact hs ▸ h.notMem _ s h0 h1

/-- The halves are simple and disjoint off `P`. -/
theorem leg_injective {p q : ι × Bool} {s t : ℝ} (hs : s ∈ Ioc 0 (1 / 3)) (ht : t ∈ Ioc 0 (1 / 3))
    (hst : leg c p s = leg c q t) : p = q ∧ s = t := by
  obtain ⟨s', h0, h1, hs', hs''⟩ := exists_leg_eq (c := c) p ⟨hs.1, hs.2.trans (by norm_num)⟩
  obtain ⟨t', -, -, ht', ht''⟩ := exists_leg_eq (c := c) q ⟨ht.1, ht.2.trans (by norm_num)⟩
  obtain ⟨h2, rfl⟩ := h.injective _ _ s' t' h0 h1 (hs' ▸ ht' ▸ hst)
  obtain ⟨l, b⟩ := p
  obtain ⟨l', b'⟩ := q
  obtain rfl : l = l' := h2
  rw [hs''] at ht''
  cases b <;> cases b' <;> simp at ht'' ⊢ <;> linarith [hs.1, hs.2, ht.1, ht.2]

end IsArcFamily

end Family

/-! ### Embedded graphs are tame -/

section Tame

variable [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]

/-- Every point of a surface has a chart with values in the complex plane. -/
theorem exists_chart (x : S) : ∃ χ : OpenPartialHomeomorph S ℂ, x ∈ χ.source ∧ χ x = 0 := by
  obtain ⟨e, he, h0, -⟩ := Surface.exists_planeChart (x := x) isOpen_univ (mem_univ x)
  have h := (he.toOpenPartialHomeomorph e).map_source (x := 0) (by simp)
  have h' := (he.toOpenPartialHomeomorph e).left_inv (x := 0) (by simp)
  simp only [IsOpenEmbedding.toOpenPartialHomeomorph_apply, h0] at h h'
  exact ⟨(he.toOpenPartialHomeomorph e).symm, h, h'⟩

variable [T2Space S] {ι : Type*} [Finite ι] {P : Finset S} {c : ι → C(I, S)}

namespace IsArcFamily

variable (h : IsArcFamily P c)
include h

/-- The arcs are a star at every vertex. -/
theorem exists_planarAt_star {x : S} (hxP : x ∈ P) (hx : x ∈ ⋃ i, range (c i)) :
    ∃ D : Finset ℂ, D.Nonempty ∧ (∀ u ∈ D, ‖u‖ = 1) ∧
      MarkedSurface.PlanarAt (⋃ i, range (c i)) x (MarkedSurface.star D) := by
  obtain ⟨χ, hxχ, h0⟩ := exists_chart x
  obtain ⟨J, g, hJ, hgc, hg0, hgV, -, hginj, W, hW, hcov⟩ :=
    MarkedSurface.exists_endArcs_iUnion (M := (P : Set S)) (B := ∅) (fun i ↦ (c i).continuous)
      (fun i s t ↦ h.eq_or) (fun i t h0 h1 ↦ ⟨h.notMem i t (unitInterval.pos_iff_ne_zero.2 h0)
        (unitInterval.lt_one_iff_ne_one.2 h1), notMem_empty _⟩)
      (fun i j ↦ h.inter_subset) hxP hx (χ.open_source.mem_nhds hxχ)
  obtain ⟨U, hU, hxU, -, hiff⟩ := MarkedSurface.exists_pos_forall_mem_iff_of_cover χ
    (c := fun z : ℂ ↦ z) isometry_id hxχ hgV hW hcov
  obtain ⟨Φ, D, hΦ0, hD, hne, δ, hδ, hΦ⟩ :=
    MarkedSurface.exists_homeomorph_germ_star (γ := fun (i : J) t ↦ χ (g i t))
      (fun i ↦ χ.continuousOn.comp (hgc i) fun t ht ↦ (hgV i t ht).2)
      (fun i ↦ by rw [hg0 i, h0])
      (fun i j s hs t ht h ↦ hginj i j s hs t ht (χ.injOn (hgV i s hs).2 (hgV j t ht).2 h))
  refine ⟨D, hne hJ.to_subtype, hD, (χ.restrOpen _
    (hU.inter (χ.isOpen_inter_preimage (isOpen_ball (x := 0) (ε := δ))))).transHomeomorph Φ,
    ⟨hxχ, hxU, hxχ, ?_⟩, ?_, ?_⟩
  · exact h0.symm ▸ mem_ball_self hδ
  · change Φ (χ x) = 0
    rw [h0, hΦ0]
  · rw [MarkedSurface.image_inter_source_eq_iff]
    rintro y ⟨hy, hyU, -, hyδ⟩
    exact (hiff y hyU).trans (hΦ _ (mem_ball_zero_iff.1 hyδ))

/-- At a vertex with two ends of arcs the arcs are a fan. -/
theorem exists_isFan_of_mem {x : S} (hxP : x ∈ P) (hx : {p | leg c p 0 = x}.Nontrivial) :
    ∃ (e : ℂ → S) (k : ℕ), Surface.IsFan (⋃ i, range (c i)) e k ∧ e 0 = x ∧
      ∀ z, e z ∈ P → z = 0 := by
  obtain ⟨p, hp, q, hq, hpq⟩ := hx
  obtain ⟨D, hne, hD, hplanar⟩ := h.exists_planarAt_star hxP (mem_iUnion.2 ⟨p.1, _, hp⟩)
  obtain ⟨Ψ, hΨ0, hΨ⟩ := exists_homeomorph_star hD hne
  have hA (r : ℝ) (z : ℂ) (hr : 0 < r) :
      r * z ∈ MarkedSurface.star D ↔ z ∈ MarkedSurface.star D := by
    constructor
    · rintro ⟨u, hu, t, ht, hz⟩
      refine ⟨u, hu, r⁻¹ * t, by positivity, ?_⟩
      push_cast
      rw [mul_assoc, ← hz, inv_mul_cancel_left₀ (by exact_mod_cast hr.ne')]
    · rintro ⟨u, hu, t, ht, rfl⟩
      exact ⟨u, hu, r * t, by positivity, by push_cast; ring⟩
  obtain ⟨e, he, he0, heP, heK⟩ := exists_plane_of_planarAt hplanar hA
    ((P.finite_toSet.subset sdiff_subset).isClosed.isOpen_compl.mem_nhds
      (show x ∈ ((P : Set S) \ {x})ᶜ by simp))
  have hP (z : ℂ) (hz : e z ∈ P) : z = 0 := he.injective <| by
    by_contra hne
    exact heP ⟨z, rfl⟩ ⟨hz, he0 ▸ hne⟩
  refine ⟨e ∘ Ψ, D.card, ⟨he.comp Ψ.isOpenEmbedding, ?_, fun z ↦ (heK _).trans (hΨ z)⟩,
    by simp [hΨ0, he0], fun z hz ↦ Ψ.injective ((hP _ hz).trans hΨ0.symm)⟩
  by_contra hcard
  have hcard1 : D.card = 1 := by
    have := hne.card_pos
    omega
  obtain ⟨u, rfl⟩ := Finset.card_eq_one.1 hcard1
  have key (p : ι × Bool) (hp : leg c p 0 = x) : ∃ δ ∈ Ioc (0 : ℝ) (1 / 3), ∃ f : ℝ → ℂ,
      ContinuousOn f (Icc 0 δ) ∧ f 0 = 0 ∧ (∀ t ∈ Icc 0 δ, e (f t) = leg c p t) ∧
      ∀ t ∈ Ioc 0 δ, ∃ r : ℝ, 0 < r ∧ f t = r * u := by
    obtain ⟨δ, hδ, f, hf, hf0, hfe⟩ := exists_pullback he (continuous_leg p) (hp.trans he0.symm)
    refine ⟨δ, hδ, f, hf, hf0, hfe, fun t ht ↦ ?_⟩
    have hft := hfe t (Ioc_subset_Icc_self ht)
    obtain ⟨v, hv, r, hr, hz⟩ := (heK (f t)).1 (hft ▸ mem_iUnion.2 ⟨p.1, _, rfl⟩)
    obtain rfl := Finset.mem_singleton.1 hv
    refine ⟨r, hr.lt_of_ne' fun h0 ↦
      h.leg_notMem p ⟨ht.1, ht.2.trans (hδ.2.trans (by norm_num))⟩ ?_, hz⟩
    rwa [← hft, hz, h0, Complex.ofReal_zero, zero_mul, he0]
  obtain ⟨δ, hδ, f, hf, hf0, hfe, hfu⟩ := key p hp
  obtain ⟨δ', hδ', g, hg, hg0, hge, hgu⟩ := key q hq
  obtain ⟨s, hs, t, ht, hst⟩ := exists_eq_of_ray hδ.1 hδ'.1 (hD u (by simp)) hf hg hf0 hg0 hfu hgu
  exact hpq (h.leg_injective ⟨hs.1, hs.2.trans hδ.2⟩ ⟨ht.1, ht.2.trans hδ'.2⟩
    (by rw [← hfe s (Ioc_subset_Icc_self hs), hst, hge t (Ioc_subset_Icc_self ht)])).1

/-- At the other points the arcs are a line. -/
theorem exists_isFan_of_notMem {x : S} (hx : x ∈ ⋃ i, range (c i)) (hxP : x ∉ P) :
    ∃ e : ℂ → S, Surface.IsFan (⋃ i, range (c i)) e 2 ∧ e 0 = x ∧ ∀ z, e z ∉ P := by
  obtain ⟨l, t₀, rfl⟩ := mem_iUnion.1 hx
  have h0 : 0 < (t₀ : ℝ) := unitInterval.pos_iff_ne_zero.2 fun h0 ↦ hxP (h0 ▸ (h.ends l).1)
  have h1 : (t₀ : ℝ) < 1 := unitInterval.lt_one_iff_ne_one.2 fun h1 ↦ hxP (h1 ▸ (h.ends l).2)
  obtain ⟨χ, hxχ, -⟩ := exists_chart (c l t₀)
  let a : ℝ := t₀ / 2
  let b : ℝ := (t₀ + 1) / 2
  have ha : 0 < a := half_pos h0
  have hat : a < t₀ := half_lt_self h0
  have htb : t₀ < b := by simp only [b]; linarith
  have hb : b < 1 := by simp only [b]; linarith
  let f : ℝ → S := IccExtend zero_le_one (c l)
  have hf (s : I) : f s = c l s := IccExtend_val zero_le_one (c l) s
  have hI : InjOn f (Icc a b) := fun s hs t ht hst ↦ by
    lift s to I using ⟨ha.le.trans hs.1, hs.2.trans hb.le⟩
    lift t to I using ⟨ha.le.trans ht.1, ht.2.trans hb.le⟩
    rw [hf, hf] at hst
    exact congrArg _ (h.injective l l s t (ha.trans_le hs.1) (hs.2.trans_lt hb) hst).2
  have harc : Jordan.IsArc (f '' Icc a b) (f a) (f b) :=
    Jordan.IsArc.of_Icc (hat.trans htb) (c l).continuous.Icc_extend'.continuousOn hI
  have hflat := MarkedSurface.planarAt_of_isArc_of_mem_source χ harc
    (x := c l t₀) ⟨t₀, ⟨hat.le, htb.le⟩, hf t₀⟩
    (fun h ↦ hat.ne' (hI ⟨hat.le, htb.le⟩ (left_mem_Icc.2 (hat.trans htb).le) ((hf t₀).trans h)))
    (fun h ↦ htb.ne (hI ⟨hat.le, htb.le⟩ (right_mem_Icc.2 (hat.trans htb).le) ((hf t₀).trans h)))
    hxχ
  let Z : Set S := (⋃ j ∈ {j | j ≠ l}, range (c j)) ∪ c l '' {s | (s : ℝ) ≤ a ∨ b ≤ s}
  have hZ : IsClosed Z := by
    refine IsClosed.union ((toFinite _).isClosed_biUnion fun j _ ↦
      (isCompact_range (c j).continuous).isClosed) (IsClosed.isCompact ?_ |>.image
        (c l).continuous).isClosed
    exact (isClosed_le continuous_subtype_val continuous_const).union
      (isClosed_le continuous_const continuous_subtype_val)
  have hxZ : c l t₀ ∉ Z := by
    rintro (hx | ⟨s, hs, hst⟩)
    · obtain ⟨j, hj, s, hs⟩ := mem_iUnion₂.1 hx
      exact hj (h.injective l j t₀ s h0 h1 hs.symm).1.symm
    · obtain rfl := (h.injective l l t₀ s h0 h1 hst.symm).2
      exact hs.elim hat.not_ge htb.not_ge
  have hline : MarkedSurface.PlanarAt (⋃ i, range (c i)) (c l t₀) {z | z.im = 0} := by
    refine hflat.of_inter_eq hZ.isOpen_compl hxZ (Subset.antisymm ?_ ?_)
    · rintro _ ⟨⟨s, -, rfl⟩, hs⟩
      exact ⟨mem_iUnion.2 ⟨l, _, rfl⟩, hs⟩
    · rintro y ⟨hy, hyZ⟩
      obtain ⟨j, s, rfl⟩ := mem_iUnion.1 hy
      obtain rfl : j = l := by
        by_contra hj
        exact hyZ (.inl (mem_iUnion₂.2 ⟨j, hj, s, rfl⟩))
      have hs : ¬ ((s : ℝ) ≤ a ∨ b ≤ s) := fun hs ↦ hyZ (.inr ⟨s, hs, rfl⟩)
      rw [not_or, not_le, not_le] at hs
      exact ⟨⟨s, ⟨hs.1.le, hs.2.le⟩, hf s⟩, hyZ⟩
  obtain ⟨e, he, he0, heP, heK⟩ := exists_plane_of_planarAt hline
    (fun r z hr ↦ by simp [hr.ne']) (P.finite_toSet.isClosed.isOpen_compl.mem_nhds hxP)
  exact ⟨e, ⟨he, le_rfl, fun z ↦ (heK z).trans (by rw [Surface.star_two])⟩, he0,
    fun z hz ↦ heP ⟨z, rfl⟩ hz⟩

/-- Simple arcs with two or more ends at every vertex have fans at all their points. -/
theorem isArcGraph (hP : ∀ x ∈ P, {p | leg c p 0 = x}.Nontrivial) : Surface.IsArcGraph P c := by
  have hgraph : Surface.graph P c = ⋃ i, range (c i) := union_eq_right.2 fun x hx ↦ by
    obtain ⟨p, hp⟩ := (hP x hx).nonempty
    exact mem_iUnion.2 ⟨p.1, _, hp⟩
  refine ⟨h.ends, h.notMem, h.injective, fun x hx ↦ ?_⟩
  rw [hgraph] at hx ⊢
  by_cases hxP : x ∈ P
  · obtain ⟨e, k, he, he0, heP⟩ := h.exists_isFan_of_mem hxP (hP x hxP)
    exact ⟨e, k, he, he0, fun h ↦ absurd hxP h, heP⟩
  · obtain ⟨e, he, he0, heP⟩ := h.exists_isFan_of_notMem hx hxP
    exact ⟨e, 2, he, he0, fun _ ↦ rfl, fun z hz ↦ absurd hz (heP z)⟩

end IsArcFamily

end Tame

/-! ### Graphs with fans -/

section Fans

variable {ι : Type*} {P : Finset S} {c : ι → C(I, S)}

/-- In a fan at a vertex an arc starts along a ray. -/
theorem IsArcFamily.exists_direction (h : IsArcFamily P c) {e : ℂ → S} {k : ℕ}
    (he : Surface.IsFan (Surface.graph P c) e k) (hP : e 0 ∈ P) {p : ι × Bool}
    (hp : leg c p 0 = e 0) :
    ∃ u : ℂ, u ^ k = 1 ∧ ‖u‖ = 1 ∧ ∃ δ ∈ Ioc (0 : ℝ) (1 / 3), ∃ f : ℝ → ℂ,
      ContinuousOn f (Icc 0 δ) ∧ f 0 = 0 ∧ (∀ t ∈ Icc 0 δ, e (f t) = leg c p t) ∧
      ∀ t ∈ Ioc 0 δ, ∃ r : ℝ, 0 < r ∧ f t = r * u := by
  obtain ⟨δ, hδ, f, hf, hf0, hfe⟩ := exists_pullback he.isOpenEmbedding (continuous_leg p) hp
  have hJ : f '' Ioc 0 δ ⊆ Surface.star k := by
    rintro _ ⟨t, ht, rfl⟩
    rw [← he.mem_iff, hfe t (Ioc_subset_Icc_self ht)]
    exact .inr (mem_iUnion.2 ⟨p.1, _, rfl⟩)
  have hJ0 : 0 ∉ f '' Ioc 0 δ := by
    rintro ⟨t, ht, h0⟩
    refine h.leg_notMem p ⟨ht.1, ht.2.trans (hδ.2.trans (by norm_num))⟩ ?_
    rwa [← hfe t (Ioc_subset_Icc_self ht), h0]
  obtain ⟨u, hu, hu1, hur⟩ := Surface.exists_ray_of_isPreconnected
    (isPreconnected_Ioc.image f (hf.mono Ioc_subset_Icc_self)) ((nonempty_Ioc.2 hδ.1).image f)
    (zero_lt_two.trans_le he.two_le) hJ hJ0
  exact ⟨u, hu, hu1, δ, hδ, f, hf, hf0, hfe, fun t ht ↦ hur _ ⟨t, ht, rfl⟩⟩

/-- A graph with fans has finitely many arcs. -/
theorem finite_of_isArcGraph (h : Surface.IsArcGraph P c) : Finite ι := by
  have hf : IsArcFamily P c := ⟨h.ends, h.interior_notMem, h.interior_injective⟩
  choose! e k he he0 _ _ using fun x (hx : x ∈ P) ↦ h.fan x (.inl hx)
  have hc (l : ι) : c l 0 ∈ P := (h.ends l).1
  have key (l : ι) := hf.exists_direction (he _ (hc l)) ((he0 _ (hc l)).symm ▸ hc l)
    (p := (l, false)) ((leg_false_zero l).trans (he0 _ (hc l)).symm)
  choose u hu hu1 δ hδ f hf' hf0 hfe hfu using key
  have hinj : Function.Injective fun l ↦ (c l 0, u l) := fun l l' hl ↦ by
    rw [Prod.mk.injEq] at hl
    obtain ⟨s, hs, t, ht, hst⟩ := exists_eq_of_ray (hδ l).1 (hδ l').1 (hu1 l) (hf' l) (hf' l')
      (hf0 l) (hf0 l') (hfu l) (hl.2 ▸ hfu l')
    have := (hf.leg_injective (p := (l, false)) (q := (l', false)) ⟨hs.1, hs.2.trans (hδ l).2⟩
      ⟨ht.1, ht.2.trans (hδ l').2⟩ (by
        rw [← hfe l s (Ioc_subset_Icc_self hs), ← hfe l' t (Ioc_subset_Icc_self ht), hst, hl.1])).1
    exact congrArg Prod.fst this
  have hfin : (⋃ x ∈ P, {x} ×ˢ {u : ℂ | u ^ k x = 1}).Finite := by
    refine P.finite_toSet.biUnion fun x hx ↦ (finite_singleton x).prod ?_
    refine ((Polynomial.nthRoots (k x) (1 : ℂ)).toFinset.finite_toSet).subset fun u hu ↦ ?_
    simpa [Polynomial.mem_nthRoots (zero_lt_two.trans_le (he x hx).two_le)] using hu
  refine Set.finite_univ_iff.1 ((hfin.preimage hinj.injOn).subset fun l _ ↦ ?_)
  exact mem_iUnion₂.2 ⟨c l 0, hc l, rfl, hu l⟩

/-- In a graph with fans there are two or more ends of arcs at every vertex. -/
theorem nontrivial_of_isArcGraph [T2Space S] (h : Surface.IsArcGraph P c) {x : S} (hx : x ∈ P) :
    {p | leg c p 0 = x}.Nontrivial := by
  have hf : IsArcFamily P c := ⟨h.ends, h.interior_notMem, h.interior_injective⟩
  have := finite_of_isArcGraph h
  by_contra hE
  rw [not_nontrivial_iff] at hE
  obtain ⟨e, k, he, rfl, -, -⟩ := h.fan x (.inl hx)
  have hk := he.two_le
  -- the arcs at the vertex start along one ray
  obtain ⟨u, hu1, δ, hδ, hu⟩ : ∃ u : ℂ, ‖u‖ = 1 ∧ ∃ δ : ℝ, 0 < δ ∧ ∀ p, leg c p 0 = e 0 →
      ∀ t ∈ Ioc 0 δ, ∃ r : ℝ, 0 < r ∧ e (r * u) = leg c p t := by
    rcases {p | leg c p 0 = e 0}.eq_empty_or_nonempty with h0 | ⟨p, hp⟩
    · exact ⟨1, norm_one, 1, one_pos, fun p hp ↦ (h0.subset hp).elim⟩
    · obtain ⟨u, -, hu1, δ, hδ, f, -, -, hfe, hfu⟩ := hf.exists_direction he hx hp
      refine ⟨u, hu1, δ, hδ.1, fun q hq t ht ↦ ?_⟩
      obtain rfl : q = p := hE hq hp
      obtain ⟨r, hr, h⟩ := hfu t ht
      exact ⟨r, hr, h ▸ hfe t (Ioc_subset_Icc_self ht)⟩
  -- near the vertex the graph is contained in this ray
  let Z : Set S := ((P : Set S) \ {e 0}) ∪
    ⋃ p, leg c p '' (Icc 0 (1 / 2) ∩ {t | leg c p 0 = e 0 → δ ≤ t})
  have hZ : IsClosed Z := by
    refine (P.finite_toSet.subset sdiff_subset).isClosed.union (isClosed_iUnion_of_finite fun p ↦
      ((isCompact_Icc.inter_right ?_).image (continuous_leg p)).isClosed)
    by_cases hp : leg c p 0 = e 0
    · simpa [hp] using isClosed_le continuous_const continuous_id
    · simp [hp]
  have hxZ : e 0 ∉ Z := by
    rintro (h | h)
    · exact h.2 rfl
    · obtain ⟨p, t, ⟨ht, hδt⟩, hpt⟩ := mem_iUnion.1 h
      rcases ht.1.eq_or_lt with rfl | h0
      · exact (hδt hpt).not_gt hδ
      · exact hf.leg_notMem p ⟨h0, ht.2⟩ (hpt ▸ hx)
  have hray : ∀ᶠ z in 𝓝 (0 : ℂ), e z ∈ Surface.graph P c → z ≠ 0 → ∃ r : ℝ, 0 < r ∧ z = r * u := by
    filter_upwards [he.isOpenEmbedding.continuous.continuousAt.preimage_mem_nhds
      (hZ.isOpen_compl.mem_nhds hxZ)] with z hz hzG hz0
    have hz0' : e z ≠ e 0 := he.isOpenEmbedding.injective.ne hz0
    rcases hzG with hzP | hzG
    · exact absurd (.inl ⟨hzP, hz0'⟩) hz
    · rw [iUnion_leg] at hzG
      obtain ⟨p, t, ht, hpt⟩ := mem_iUnion.1 hzG
      have hp : ¬ (leg c p 0 = e 0 → δ ≤ t) := fun h ↦
        hz (.inr (mem_iUnion.2 ⟨p, t, ⟨ht, h⟩, hpt⟩))
      rw [Classical.not_imp, not_le] at hp
      have ht0 : 0 < t := ht.1.lt_of_ne fun h ↦ hz0' (by rw [← hpt, ← h, hp.1])
      obtain ⟨r, hr, h⟩ := hu p hp.1 t ⟨ht0, hp.2.le⟩
      exact ⟨r, hr, he.isOpenEmbedding.injective (hpt.symm.trans h.symm)⟩
  -- but the fan has another ray
  obtain ⟨v, hv, hv1, hvu⟩ : ∃ v : ℂ, v ^ k = 1 ∧ ‖v‖ = 1 ∧ v ≠ u := by
    have hζ := Complex.isPrimitiveRoot_exp k (by omega)
    by_cases h1 : 1 = u
    · exact ⟨_, hζ.pow_eq_one, Complex.norm_eq_one_of_pow_eq_one hζ.pow_eq_one (by omega),
        h1 ▸ hζ.ne_one (by omega)⟩
    · exact ⟨1, one_pow k, norm_one, h1⟩
  have ht : Filter.Tendsto (fun t : ℝ ↦ (t : ℂ) * v) (𝓝[>] 0) (𝓝 0) :=
    (Continuous.tendsto' (by fun_prop) 0 0 (by simp)).mono_left nhdsWithin_le_nhds
  obtain ⟨t, ht, ht0⟩ := ((ht.eventually hray).and self_mem_nhdsWithin).exists
  obtain ⟨r, hr, h⟩ := ht ((he.mem_iff _).2 (by
    simp only [Surface.star, mem_ofPred_eq, mul_pow, hv, mul_one]
    norm_cast
    exact ⟨rfl, pow_nonneg (le_of_lt ht0) _⟩))
    (mul_ne_zero (by exact_mod_cast (ne_of_gt ht0)) (norm_ne_zero_iff.1 (by simp [hv1])))
  exact hvu (eq_of_mul_eq_mul ht0 hr.le hv1 hu1 h)

end Fans

/-! ### The official graphs -/

section Official

variable {ι : Type*} {G : Graph S (Set S)} {P : Finset S} {c : ι → C(I, S)}

/-- The simple arcs `c` are the edges of the graph `G`, each once, and `P` is its set of
vertices. -/
structure IsParametrisation (G : Graph S (Set S)) (P : Finset S) (c : ι → C(I, S)) : Prop where
  /-- The vertices are the points of `P`. -/
  vertexSet_eq : V(G) = P
  /-- The edges are the arcs, and they join the ends of the arcs. -/
  isLink_iff : ∀ e x y, G.IsLink e x y ↔ ∃ l, e = range (c l) ∧
    (x = c l 0 ∧ y = c l 1 ∨ x = c l 1 ∧ y = c l 0)
  /-- Different arcs are different edges. -/
  injective : Function.Injective fun l ↦ range (c l)
  /-- The arcs are simple, though their ends may agree. -/
  injOn : ∀ l, InjOn (c l) (Ico 0 1) ∧ InjOn (c l) (Ioc 0 1)

/-- An arc joins its ends. -/
theorem IsParametrisation.isLink (h : IsParametrisation G P c) (l : ι) :
    G.IsLink (range (c l)) (c l 0) (c l 1) :=
  (h.isLink_iff _ _ _).2 ⟨l, rfl, .inl ⟨rfl, rfl⟩⟩

/-- An embedded graph with parametrised edges is a family of simple arcs that are disjoint off the
vertices. -/
theorem IsParametrisation.isArcFamily (h : IsParametrisation G P c)
    (hG : Published2.EmbeddedGraph.IsEmbedded G) : IsArcFamily P c := by
  have hV (x : S) : x ∈ V(G) ↔ x ∈ P := by rw [h.vertexSet_eq, Finset.mem_coe]
  have hP (l : ι) (s : I) (h0 : 0 < s) (h1 : s < 1) : c l s ∉ P := fun hs ↦ by
    rcases hG.eq_or_eq_of_mem (h.isLink l) ((hV _).2 hs) (mem_range_self s) with hs | hs
    · exact h0.ne' ((h.injOn l).1 ⟨h0.le, h1⟩ ⟨le_rfl, zero_lt_one⟩ hs)
    · exact h1.ne ((h.injOn l).2 ⟨h0, h1.le⟩ ⟨zero_lt_one, le_rfl⟩ hs)
  refine ⟨fun l ↦ ⟨(hV _).1 (h.isLink l).left_mem, (hV _).1 (h.isLink l).right_mem⟩, hP,
    fun l l' s s' h0 h1 hs ↦ ?_⟩
  obtain rfl : l = l' := by
    by_contra hl
    exact hP l s h0 h1 ((hV _).1 (hG.inter_subset (h.isLink l).edge_mem (h.isLink l').edge_mem
      (h.injective.ne hl) ⟨mem_range_self s, s', hs.symm⟩))
  refine ⟨rfl, ?_⟩
  rcases s'.2.2.lt_or_eq with h' | h'
  · exact (h.injOn l).1 ⟨h0.le, h1⟩ ⟨s'.2.1, h'⟩ hs
  · obtain rfl : s' = 1 := Subtype.ext h'
    exact (h.injOn l).2 ⟨h0, h1.le⟩ ⟨zero_lt_one, le_rfl⟩ hs

/-- A finite family of simple arcs that are disjoint off their ends is an embedded graph. -/
theorem IsArcFamily.exists_isParametrisation [Finite ι] (h : IsArcFamily P c) :
    ∃ G, Published2.EmbeddedGraph.IsEmbedded G ∧ IsParametrisation G P c := by
  have hinj : Function.Injective fun l ↦ range (c l) := fun l l' hl ↦ by
    let s : I := ⟨1 / 2, by norm_num, by norm_num⟩
    obtain ⟨s', hs⟩ : c l s ∈ range (c l') := by
      have hl : range (c l) = range (c l') := hl
      exact hl ▸ mem_range_self s
    exact (h.injective l l' s s' (Subtype.coe_lt_coe.1 (by norm_num [s]))
      (Subtype.coe_lt_coe.1 (by norm_num [s])) hs.symm).1
  have hc (l : ι) : InjOn (c l) (Ico 0 1) ∧ InjOn (c l) (Ioc 0 1) := by
    refine ⟨fun s hs t ht hst ↦ ?_, fun s hs t ht hst ↦ ?_⟩ <;>
      rcases h.eq_or hst with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp_all
  let G : Graph S (Set S) :=
    { vertexSet := P
      IsLink := fun e x y ↦ ∃ l, e = range (c l) ∧ (x = c l 0 ∧ y = c l 1 ∨ x = c l 1 ∧ y = c l 0)
      isLink_symm := fun e _ ↦ ⟨fun x y ⟨l, he, h⟩ ↦ ⟨l, he, h.symm.imp And.symm And.symm⟩⟩
      eq_or_eq_of_isLink_of_isLink := by
        rintro e x y v w ⟨l, rfl, h⟩ ⟨l', he, h'⟩
        obtain rfl := hinj he
        rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
      left_mem_of_isLink := by
        rintro e x y ⟨l, rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
        exacts [(h.ends l).1, (h.ends l).2] }
  refine ⟨G, ⟨P.finite_toSet, ?_, ?_, ?_, ?_⟩, rfl, fun _ _ _ ↦ .rfl, hinj, hc⟩
  · refine (finite_range fun l ↦ range (c l)).subset ?_
    rintro _ ⟨x, y, l, rfl, -⟩
    exact ⟨l, rfl⟩
  · rintro e x y ⟨l, rfl, h⟩
    let γ : Path (c l 0) (c l 1) := ⟨c l, rfl, rfl⟩
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨γ, rfl, hc l⟩
    · have hσ (s : I) : (0 < unitInterval.symm s ↔ s < 1) ∧ (unitInterval.symm s < 1 ↔ 0 < s) := by
        rw [← Subtype.coe_lt_coe, ← Subtype.coe_lt_coe, ← Subtype.coe_lt_coe, ← Subtype.coe_lt_coe,
          unitInterval.coe_symm_eq]
        simp
      exact ⟨γ.symm, γ.symm_range,
        fun s hs t ht h ↦ unitInterval.symm_bijective.injective ((hc l).2
          ⟨(hσ s).1.2 hs.2, unitInterval.le_one'⟩ ⟨(hσ t).1.2 ht.2, unitInterval.le_one'⟩ h),
        fun s hs t ht h ↦ unitInterval.symm_bijective.injective ((hc l).1
          ⟨bot_le, (hσ s).2.2 hs.1⟩ ⟨bot_le, (hσ t).2.2 ht.1⟩ h)⟩
  · rintro e x y z ⟨l, rfl, hl⟩ hz ⟨s, rfl⟩
    have hs : s = 0 ∨ s = 1 := by
      by_contra hs
      rw [not_or] at hs
      exact h.notMem l s (unitInterval.pos_iff_ne_zero.2 hs.1)
        (unitInterval.lt_one_iff_ne_one.2 hs.2) hz
    rcases hl with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hs with rfl | rfl <;> simp
  · rintro _ _ ⟨x, y, l, rfl, -⟩ ⟨x', y', l', rfl, -⟩ hne
    exact h.inter_subset fun hl ↦ hne (hl ▸ rfl)

/-- The vertices with two ends of arcs are those of valence two or more. -/
theorem IsParametrisation.nontrivial_iff (h : IsParametrisation G P c) {x : S} :
    {p | leg c p 0 = x}.Nontrivial ↔ (∃ e, G.IsLoopAt e x) ∨ {e | G.Inc e x}.Nontrivial := by
  have hinc (l : ι) (b : Bool) (hb : leg c (l, b) 0 = x) : G.Inc (range (c l)) x := by
    subst hb
    cases b
    · exact ⟨c l 1, by simpa using h.isLink l⟩
    · exact ⟨c l 0, by simpa using (h.isLink l).symm⟩
  constructor
  · rintro ⟨⟨l, b⟩, hp, ⟨l', b'⟩, hq, hpq⟩
    by_cases hl : l = l'
    · subst hl
      refine .inl ⟨_, (h.isLink_iff _ _ _).2 ⟨l, rfl, .inl ?_⟩⟩
      cases b <;> cases b' <;> simp_all
    · exact .inr ⟨_, hinc l b hp, _, hinc l' b' hq, h.injective.ne hl⟩
  · rintro (⟨e, he⟩ | ⟨e, ⟨y, he⟩, f, ⟨z, hf⟩, hef⟩)
    · obtain ⟨l, -, hl⟩ := (h.isLink_iff _ _ _).1 he
      exact ⟨(l, false), by grind [leg_false_zero], (l, true), by grind [leg_true_zero], by simp⟩
    · obtain ⟨l, rfl, hl⟩ := (h.isLink_iff _ _ _).1 he
      obtain ⟨l', rfl, hl'⟩ := (h.isLink_iff _ _ _).1 hf
      have hll : l ≠ l' := fun h ↦ hef (h ▸ rfl)
      have key (l : ι) {y : S} (hl : x = c l 0 ∧ y = c l 1 ∨ x = c l 1 ∧ y = c l 0) :
          ∃ b, leg c (l, b) 0 = x :=
        hl.elim (fun h ↦ ⟨false, by simp [h.1]⟩) fun h ↦ ⟨true, by simp [h.1]⟩
      obtain ⟨b, hb⟩ := key l hl
      obtain ⟨b', hb'⟩ := key l' hl'
      exact ⟨_, hb, _, hb', fun h ↦ hll (Prod.ext_iff.1 h).1⟩

/-- **Graphs of arcs are embedded graphs.**  In a surface the arcs `c` between the points of `P` are
a graph in the sense of `Surface.IsArcGraph` exactly when they are the edges of an embedded graph,
in the official sense, with the vertices `P`, each of valence two or more.  The fans that
`Surface.IsArcGraph` asks for exist by the theorem of Schoenflies. -/
theorem isArcGraph_iff [T2Space S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] :
    Surface.IsArcGraph P c ↔ ∃ G, Published2.EmbeddedGraph.IsEmbedded G ∧ IsParametrisation G P c ∧
      ∀ x ∈ V(G), (∃ e, G.IsLoopAt e x) ∨ {e | G.Inc e x}.Nontrivial := by
  constructor
  · intro h
    have := finite_of_isArcGraph h
    obtain ⟨G, hG, hc⟩ := IsArcFamily.exists_isParametrisation
      ⟨h.ends, h.interior_notMem, h.interior_injective⟩
    exact ⟨G, hG, hc, fun x hx ↦ hc.nontrivial_iff.1
      (nontrivial_of_isArcGraph h (by rwa [hc.vertexSet_eq] at hx))⟩
  · rintro ⟨G, hG, hc, h2⟩
    have := hG.finite_edgeSet.to_subtype
    have : Finite ι := .of_injective (fun l ↦ (⟨range (c l), (hc.isLink l).edge_mem⟩ : E(G)))
      fun l l' hl ↦ hc.injective (congrArg Subtype.val hl)
    exact (hc.isArcFamily hG).isArcGraph fun x hx ↦
      hc.nontrivial_iff.2 (h2 x (hc.vertexSet_eq ▸ hx))

end Official

end Published2.Links.ArcGraph
