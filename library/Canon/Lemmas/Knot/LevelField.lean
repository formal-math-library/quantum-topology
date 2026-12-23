/-
A smooth tangent vector field with unit speed across the levels of a coordinate, near a level at
which a surface with edge is transverse.
-/
import Canon.Lemmas.Knot.SurfaceVelocity
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# A tangent field across a transverse level of a surface with edge

Let `F` be a subset of `ℝ³` that is a smooth surface with boundary curve `C` in a slab around
the plane `x = a`, and suppose that the plane is transverse to `F` and to `C`: at every point of
the level some velocity of the surface (resp. of the curve) has non-zero first coordinate.  Then
there is a smooth vector field `e₀ + W` on `ℝ³`, with `W` compactly supported and without
component along the first axis, that is tangent to `F` and to `C` in a thinner slab.

The field is made in flattening charts (the direction of steepest ascent of `x` in the chart
plane at points off the edge, the direction of the edge at points of the edge, both scaled to
unit speed across the levels) and glued by a partition of unity; tangency survives the gluing
because the velocities of a surface and of its edge are read off the derivative of a chart
(`Knot.isVelocityIn_iff_of_isSurfaceChart`, `Knot.isVelocityIn_iff_of_isEdgeChart`).

## Main statements

* `Knot.IsSurfaceAt.exists_local_field`, `Knot.IsSurfaceWithEdgeAt.exists_local_field`: the
  local fields.
* `Knot.exists_levelField`: the glued field.
-/

open scoped Manifold ContDiff Topology
open Set Metric

namespace Knot

/-- The derivative of the inverse of a chart of `ℝ³`, taken at the image of a point and applied
to a fixed vector, depends smoothly on the point in the domain of the chart. -/
theorem contDiffOn_fderiv_chart_symm_apply
    {φ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))}
    (hφ : φ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3)))
    (v : EuclideanSpace ℝ (Fin 3)) :
    ContDiffOn ℝ ∞ (fun q => fderiv ℝ φ.symm (φ q) v) φ.source := by
  have h1 : ContDiffOn ℝ ∞ φ φ.source := by
    have h := contMDiffOn_of_mem_maximalAtlas hφ
    rwa [contMDiffOn_iff_contDiffOn] at h
  have h2 : ContDiffOn ℝ ∞ φ.symm φ.target := by
    have h := contMDiffOn_symm_of_mem_maximalAtlas hφ
    rwa [contMDiffOn_iff_contDiffOn] at h
  have h3 : ContDiffOn ℝ ∞ (fderiv ℝ φ.symm) φ.target :=
    h2.fderiv_of_isOpen φ.open_target (by simp)
  have h4 : ContDiffOn ℝ ∞ (fun q => fderiv ℝ φ.symm (φ q)) φ.source :=
    h3.comp h1 φ.mapsTo
  exact h4.clm_apply contDiffOn_const

/-- **A local tangent field with unit speed across the levels, at a point off the edge.**  Let
`F` be a smooth surface near its point `p`, and let some velocity of `F` at `p` have non-zero
first coordinate.  Then on a neighbourhood `U` of `p` there is a smooth vector field `V` with
first coordinate `1` whose value at every point of `F` in `U` is a velocity of `F`. -/
theorem IsSurfaceAt.exists_local_field {F : Set (EuclideanSpace ℝ (Fin 3))}
    {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ F) (h : IsSurfaceAt F p)
    (ht : ∃ w, IsVelocityIn F p w ∧ w 0 ≠ 0) :
    ∃ (U : Set (EuclideanSpace ℝ (Fin 3)))
      (V : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)),
      IsOpen U ∧ p ∈ U ∧ ContDiffOn ℝ ∞ V U ∧
      (∀ q ∈ U, V q 0 = 1) ∧ ∀ q ∈ U ∩ F, IsVelocityIn F q (V q) := by
  obtain ⟨φ, hφ, hpφ, hF⟩ := h
  set e1 : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single (1 : Fin 3) (1 : ℝ) with he1
  set e2 : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single (2 : Fin 3) (1 : ℝ) with he2
  set g1 : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
    fun q => fderiv ℝ φ.symm (φ q) e1 with hg1
  set g2 : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
    fun q => fderiv ℝ φ.symm (φ q) e2 with hg2
  have hg1s : ContDiffOn ℝ ∞ g1 φ.source := contDiffOn_fderiv_chart_symm_apply hφ e1
  have hg2s : ContDiffOn ℝ ∞ g2 φ.source := contDiffOn_fderiv_chart_symm_apply hφ e2
  have hA1 : ContDiffOn ℝ ∞ (fun q => g1 q 0) φ.source := contDiffOn_euclidean.1 hg1s 0
  have hA2 : ContDiffOn ℝ ∞ (fun q => g2 q 0) φ.source := contDiffOn_euclidean.1 hg2s 0
  set N : EuclideanSpace ℝ (Fin 3) → ℝ := fun q => g1 q 0 ^ 2 + g2 q 0 ^ 2 with hN
  have hNs : ContDiffOn ℝ ∞ N φ.source := (hA1.pow 2).add (hA2.pow 2)
  set U : Set (EuclideanSpace ℝ (Fin 3)) := φ.source ∩ N ⁻¹' {0}ᶜ with hU
  have hUo : IsOpen U := hNs.continuousOn.isOpen_inter_preimage φ.open_source isOpen_compl_singleton
  have hNp : N p ≠ 0 := by
    obtain ⟨w, hw, hw0⟩ := ht
    have h0 : fderiv ℝ φ p w 0 = 0 := (isVelocityIn_iff_of_isSurfaceChart hφ hF hpφ hp).1 hw
    intro hzero
    have h1 : g1 p 0 = 0 := by nlinarith [sq_nonneg (g1 p 0), sq_nonneg (g2 p 0)]
    have h2 : g2 p 0 = 0 := by nlinarith [sq_nonneg (g1 p 0), sq_nonneg (g2 p 0)]
    have h3 := congrArg (fun z : EuclideanSpace ℝ (Fin 3) => z 0) (eq_fderiv_symm_sum hφ hpφ w)
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, h0, zero_mul, zero_add] at h3
    have h1' : fderiv ℝ φ.symm (φ p) e1 0 = 0 := h1
    have h2' : fderiv ℝ φ.symm (φ p) e2 0 = 0 := h2
    rw [h1', h2'] at h3
    apply hw0
    rw [h3]
    ring
  refine ⟨U, fun q => (N q)⁻¹ • (g1 q 0 • g1 q + g2 q 0 • g2 q), hUo, ⟨hpφ, hNp⟩, ?_, ?_, ?_⟩
  · have hsub : U ⊆ φ.source := inter_subset_left
    exact ((hNs.mono hsub).inv fun q hq => hq.2).smul
      (((hA1.mono hsub).smul (hg1s.mono hsub)).add ((hA2.mono hsub).smul (hg2s.mono hsub)))
  · rintro q ⟨-, hq⟩
    have hq' : N q ≠ 0 := hq
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    rw [inv_mul_eq_div, div_eq_one_iff_eq hq']
    simp only [hN]
    ring
  · rintro q ⟨⟨hqs, -⟩, hqF⟩
    have hy : φ q 0 = 0 := chart_mem_of_mem hF hqs hqF
    have h1 := isVelocityIn_of_chart hφ hF hqs
      (v := (N q)⁻¹ • (g1 q 0 • e1 + g2 q 0 • e2)) fun s _ => by
        show (φ q + s • (N q)⁻¹ • (g1 q 0 • e1 + g2 q 0 • e2)) 0 = 0
        simp [hy, he1, he2]
    simpa only [map_smul, map_add] using h1

/-- **A local tangent field with unit speed across the levels, at a point of the edge.**  Let
`F` be a smooth surface with boundary curve `C` near the point `p` of `C`, and let some velocity
of `C` at `p` have non-zero first coordinate.  Then on a neighbourhood `U` of `p` there is a
smooth vector field `V` with first coordinate `1` whose value at every point of `F` in `U` is a
velocity of `F` and at every point of `C` in `U` a velocity of `C`. -/
theorem IsSurfaceWithEdgeAt.exists_local_field {F C : Set (EuclideanSpace ℝ (Fin 3))}
    {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ C)
    (h : IsSurfaceWithEdgeAt F C p) (ht : ∃ w, IsVelocityIn C p w ∧ w 0 ≠ 0) :
    ∃ (U : Set (EuclideanSpace ℝ (Fin 3)))
      (V : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)),
      IsOpen U ∧ p ∈ U ∧ ContDiffOn ℝ ∞ V U ∧
      (∀ q ∈ U, V q 0 = 1) ∧ (∀ q ∈ U ∩ F, IsVelocityIn F q (V q)) ∧
      ∀ q ∈ U ∩ C, IsVelocityIn C q (V q) := by
  obtain ⟨φ, hφ, hpφ, hF, hC⟩ := h
  set e2 : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single (2 : Fin 3) (1 : ℝ) with he2
  set g2 : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
    fun q => fderiv ℝ φ.symm (φ q) e2 with hg2
  have hg2s : ContDiffOn ℝ ∞ g2 φ.source := contDiffOn_fderiv_chart_symm_apply hφ e2
  have hA2 : ContDiffOn ℝ ∞ (fun q => g2 q 0) φ.source := contDiffOn_euclidean.1 hg2s 0
  set U : Set (EuclideanSpace ℝ (Fin 3)) := φ.source ∩ (fun q => g2 q 0) ⁻¹' {0}ᶜ with hU
  have hUo : IsOpen U := hA2.continuousOn.isOpen_inter_preimage φ.open_source isOpen_compl_singleton
  have hAp : g2 p 0 ≠ 0 := by
    obtain ⟨w, hw, hw0⟩ := ht
    obtain ⟨h0, h1⟩ := (isVelocityIn_iff_of_isEdgeChart hφ hC hpφ hp).1 hw
    intro hzero
    have h3 := congrArg (fun z : EuclideanSpace ℝ (Fin 3) => z 0) (eq_fderiv_symm_sum hφ hpφ w)
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, h0, h1, zero_mul, zero_add] at h3
    have h2' : fderiv ℝ φ.symm (φ p) e2 0 = 0 := hzero
    rw [h2', mul_zero] at h3
    exact hw0 h3
  refine ⟨U, fun q => (g2 q 0)⁻¹ • g2 q, hUo, ⟨hpφ, hAp⟩, ?_, ?_, ?_, ?_⟩
  · have hsub : U ⊆ φ.source := inter_subset_left
    exact ((hA2.mono hsub).inv fun q hq => hq.2).smul (hg2s.mono hsub)
  · rintro q ⟨-, hq⟩
    have hq' : g2 q 0 ≠ 0 := hq
    simp only [PiLp.smul_apply, smul_eq_mul]
    exact inv_mul_cancel₀ hq'
  · rintro q ⟨⟨hqs, -⟩, hqF⟩
    have hy : φ q 0 = 0 ∧ 0 ≤ φ q 1 := chart_mem_of_mem hF hqs hqF
    have h1 := isVelocityIn_of_chart hφ hF hqs (v := (g2 q 0)⁻¹ • e2) fun s _ => by
      show (φ q + s • (g2 q 0)⁻¹ • e2) 0 = 0 ∧ 0 ≤ (φ q + s • (g2 q 0)⁻¹ • e2) 1
      simp [hy.1, hy.2, he2]
    simpa only [map_smul] using h1
  · rintro q ⟨⟨hqs, -⟩, hqC⟩
    have hy : φ q 0 = 0 ∧ φ q 1 = 0 := chart_mem_of_mem hC hqs hqC
    have h1 := isVelocityIn_of_chart hφ hC hqs (v := (g2 q 0)⁻¹ • e2) fun s _ => by
      show (φ q + s • (g2 q 0)⁻¹ • e2) 0 = 0 ∧ (φ q + s • (g2 q 0)⁻¹ • e2) 1 = 0
      simp [hy.1, hy.2, he2]
    simpa only [map_smul] using h1

/-- The product of a smooth function and a map that is smooth on an open set containing the
closed support of the function is smooth. -/
theorem contDiff_smul_of_tsupport_subset {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {ρ : E → ℝ} {g : E → G} {U : Set E}
    (hρ : ContDiff ℝ ∞ ρ) (hU : IsOpen U) (hg : ContDiffOn ℝ ∞ g U) (hsub : tsupport ρ ⊆ U) :
    ContDiff ℝ ∞ fun q => ρ q • g q := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x ∈ U
  · exact hρ.contDiffAt.smul (hg.contDiffAt (hU.mem_nhds hx))
  · have hx' : x ∉ tsupport ρ := fun h => hx (hsub h)
    have h0 : (fun q => ρ q • g q) =ᶠ[𝓝 x] fun _ => (0 : G) := by
      filter_upwards [(notMem_tsupport_iff_eventuallyEq.1 hx')] with q hq
      rw [hq]
      simp
    exact contDiffAt_const.congr_of_eventuallyEq h0

/-- **A tangent field with unit speed across the levels near a transverse level.**  Let `F` be a
set which, in the slab `|x - a| < η`, is a smooth surface with boundary curve `C`, compact in the
closed slab, and suppose that at the points of the level `x = a` the surface (off `C`) and the
curve `C` have velocities with non-zero first coordinate.  Then there are `ε > 0` with `2ε < η`
and a smooth vector field `V = e₀ + W` on `ℝ³`, with `W` compactly supported and first coordinate
of `V` equal to `1`, such that in the slab `|x - a| ≤ 2ε` every multiple of `V` is a velocity of
`F` at the points of `F` and a velocity of `C` at the points of `C`. -/
theorem exists_levelField {F C : Set (EuclideanSpace ℝ (Fin 3))} {a η : ℝ} (hη : 0 < η)
    (hFc : IsCompact (F ∩ {p | |p 0 - a| ≤ η})) (hCF : C ⊆ F) (hCc : IsClosed C)
    (h1 : ∀ p ∈ F \ C, |p 0 - a| < η → IsSurfaceAt F p)
    (h2 : ∀ p ∈ C, |p 0 - a| < η → IsSurfaceWithEdgeAt F C p)
    (hF : ∀ p ∈ F \ C, p 0 = a → ∃ w, IsVelocityIn F p w ∧ w 0 ≠ 0)
    (hC : ∀ p ∈ C, p 0 = a → ∃ w, IsVelocityIn C p w ∧ w 0 ≠ 0) :
    ∃ ε > 0, 2 * ε < η ∧ ∃ W : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3),
      ContDiff ℝ ∞ W ∧ HasCompactSupport W ∧ (∀ q, W q 0 = 0) ∧
      (∀ q ∈ F, |q 0 - a| ≤ 2 * ε → ∀ c : ℝ,
        IsVelocityIn F q (c • (EuclideanSpace.single (0 : Fin 3) (1 : ℝ) + W q))) ∧
      ∀ q ∈ C, |q 0 - a| ≤ 2 * ε → ∀ c : ℝ,
        IsVelocityIn C q (c • (EuclideanSpace.single (0 : Fin 3) (1 : ℝ) + W q)) := by
  set e0 : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single (0 : Fin 3) (1 : ℝ) with he0
  have hcoord : Continuous fun p : EuclideanSpace ℝ (Fin 3) => |p 0 - a| :=
    (continuous_abs.comp ((EuclideanSpace.proj (0 : Fin 3)).continuous.sub continuous_const))
  -- local fields at the points of the level
  set K₀ : Set (EuclideanSpace ℝ (Fin 3)) := F ∩ {p | p 0 = a} with hK₀
  have hK₀c : IsCompact K₀ := by
    have h : K₀ = (F ∩ {p | |p 0 - a| ≤ η}) ∩ {p : EuclideanSpace ℝ (Fin 3) | p 0 = a} := by
      ext p
      constructor
      · rintro ⟨hpF, hpa⟩
        have hpa' : p 0 = a := hpa
        exact ⟨⟨hpF, by show |p 0 - a| ≤ η; rw [hpa', sub_self, abs_zero]; exact hη.le⟩, hpa⟩
      · rintro ⟨⟨hpF, -⟩, hpa⟩
        exact ⟨hpF, hpa⟩
    rw [h]
    exact hFc.inter_right
      (isClosed_eq (EuclideanSpace.proj (0 : Fin 3)).continuous continuous_const)
  have hloc : ∀ p ∈ K₀, ∃ (U : Set (EuclideanSpace ℝ (Fin 3)))
      (V : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)),
      IsOpen U ∧ p ∈ U ∧ ContDiffOn ℝ ∞ V U ∧
      (∀ q ∈ U, V q 0 = 1) ∧ (∀ q ∈ U ∩ F, IsVelocityIn F q (V q)) ∧
      ∀ q ∈ U ∩ C, IsVelocityIn C q (V q) := by
    rintro p ⟨hpF, hpa⟩
    have hpa' : p 0 = a := hpa
    have hslab : |p 0 - a| < η := by rw [hpa', sub_self, abs_zero]; exact hη
    by_cases hpC : p ∈ C
    · exact (h2 p hpC hslab).exists_local_field hpC (hC p hpC hpa')
    · obtain ⟨U, V, hUo, hpU, hVs, hV0, hVF⟩ :=
        (h1 p ⟨hpF, hpC⟩ hslab).exists_local_field hpF (hF p ⟨hpF, hpC⟩ hpa')
      refine ⟨U ∩ Cᶜ, V, hUo.inter hCc.isOpen_compl, ⟨hpU, hpC⟩, hVs.mono inter_subset_left,
        fun q hq => hV0 q hq.1, fun q hq => hVF q ⟨hq.1.1, hq.2⟩, fun q hq => ?_⟩
      exact absurd hq.2 hq.1.2
  choose! U V hUo hpU hVs hV0 hVF hVC using hloc
  obtain ⟨t, htK, htcover⟩ := hK₀c.elim_nhds_subcover U fun p hp =>
    (hUo p hp).mem_nhds (hpU p hp)
  set O : Set (EuclideanSpace ℝ (Fin 3)) := ⋃ x ∈ t, U x with hO
  have hOo : IsOpen O := isOpen_biUnion fun x hx => hUo x (htK x hx)
  -- a slab in which the surface is covered
  obtain ⟨m, hm, hmle⟩ : ∃ m > 0, ∀ q ∈ F, |q 0 - a| ≤ η → q ∉ O → m ≤ |q 0 - a| := by
    set Kc : Set (EuclideanSpace ℝ (Fin 3)) := (F ∩ {p | |p 0 - a| ≤ η}) ∩ Oᶜ with hKc
    have hKcc : IsCompact Kc := hFc.inter_right hOo.isClosed_compl
    rcases Kc.eq_empty_or_nonempty with hemp | hnon
    · refine ⟨1, one_pos, fun q hqF hqη hqO => ?_⟩
      have : q ∈ Kc := ⟨⟨hqF, hqη⟩, hqO⟩
      rw [hemp] at this
      exact absurd this (notMem_empty q)
    · obtain ⟨q₀, hq₀, hmin⟩ := hKcc.exists_isMinOn hnon hcoord.continuousOn
      refine ⟨|q₀ 0 - a|, ?_, fun q hqF hqη hqO => hmin ⟨⟨hqF, hqη⟩, hqO⟩⟩
      refine abs_pos.2 (sub_ne_zero.2 fun h0 => ?_)
      exact hq₀.2 (htcover ⟨hq₀.1.1, h0⟩)
  set ε : ℝ := min m η / 3 with hε
  have hεpos : 0 < ε := by rw [hε]; exact div_pos (lt_min hm hη) (by norm_num)
  have hεm : 2 * ε < m := by
    have := min_le_left m η
    rw [hε]; linarith [lt_min hm hη]
  have hεη : 2 * ε < η := by
    have := min_le_right m η
    rw [hε]; linarith [lt_min hm hη]
  set s : Set (EuclideanSpace ℝ (Fin 3)) := F ∩ {p | |p 0 - a| ≤ 2 * ε} with hs
  have hsO : s ⊆ O := by
    rintro q ⟨hqF, hq⟩
    have hq' : |q 0 - a| ≤ 2 * ε := hq
    by_contra hqO
    have := hmle q hqF (by linarith) hqO
    linarith
  have hsc : IsClosed s := by
    have h : s = (F ∩ {p | |p 0 - a| ≤ η}) ∩
        {p : EuclideanSpace ℝ (Fin 3) | |p 0 - a| ≤ 2 * ε} := by
      ext p
      constructor
      · rintro ⟨hpF, hp⟩
        have hp' : |p 0 - a| ≤ 2 * ε := hp
        exact ⟨⟨hpF, by show |p 0 - a| ≤ η; linarith⟩, hp⟩
      · rintro ⟨⟨hpF, -⟩, hp⟩
        exact ⟨hpF, hp⟩
    rw [h]
    exact (hFc.inter_right (isClosed_le hcoord continuous_const)).isClosed
  -- a partition of unity on the slab
  obtain ⟨R, hR⟩ := hFc.isBounded.subset_ball (0 : EuclideanSpace ℝ (Fin 3))
  set U' : ↥t → Set (EuclideanSpace ℝ (Fin 3)) := fun i => U i ∩ ball 0 R with hU'
  have hU'o : ∀ i, IsOpen (U' i) := fun i => (hUo i (htK i i.2)).inter isOpen_ball
  have hU'cover : s ⊆ ⋃ i, U' i := by
    intro q hq
    have hqO := hsO hq
    rw [hO] at hqO
    obtain ⟨x, hx, hqx⟩ := mem_iUnion₂.1 hqO
    have hqR : q ∈ ball (0 : EuclideanSpace ℝ (Fin 3)) R := hR ⟨hq.1, by
      show |q 0 - a| ≤ η
      have : |q 0 - a| ≤ 2 * ε := hq.2
      linarith⟩
    exact mem_iUnion.2 ⟨⟨x, hx⟩, hqx, hqR⟩
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate (𝓡 3) hsc U' hU'o hU'cover
  have hρs : ∀ i, ContDiff ℝ ∞ (ρ i) := fun i => contMDiff_iff_contDiff.1 (ρ i).contMDiff
  have hρU : ∀ i, tsupport (ρ i) ⊆ U i := fun i => (hρ i).trans inter_subset_left
  have hρR : ∀ i, tsupport (ρ i) ⊆ ball 0 R := fun i => (hρ i).trans inter_subset_right
  have hρzero : ∀ (i : ↥t) (q : EuclideanSpace ℝ (Fin 3)), q ∉ U i → ρ i q = 0 := fun i q hq => by
    by_contra h
    exact hq (hρU i (subset_tsupport _ h))
  have hsum : ∀ q ∈ s, ∑ i, ρ i q = 1 := fun q hq => by
    rw [← finsum_eq_sum_of_fintype]
    exact ρ.sum_eq_one hq
  set W : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
    fun q => ∑ i, ρ i q • (V i q - e0) with hW
  have hWs : ContDiff ℝ ∞ W := by
    refine ContDiff.sum fun i _ => ?_
    exact contDiff_smul_of_tsupport_subset (hρs i) (hUo i (htK i i.2))
      ((hVs i (htK i i.2)).sub contDiffOn_const) (hρU i)
  have hWc : HasCompactSupport W := by
    refine HasCompactSupport.intro (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 3)) R)
      fun q hq => ?_
    rw [hW]
    refine Finset.sum_eq_zero fun i _ => ?_
    have : ρ i q = 0 := by
      by_contra h
      exact hq (ball_subset_closedBall (hρR i (subset_tsupport _ h)))
    rw [this, zero_smul]
  have hW0 : ∀ q, W q 0 = 0 := by
    intro q
    rw [hW]
    simp only [WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
    refine Finset.sum_eq_zero fun i _ => ?_
    by_cases hq : q ∈ U i
    · rw [hV0 i (htK i i.2) q hq, he0]
      simp
    · rw [hρzero i q hq, zero_mul]
  have hVg : ∀ q ∈ s, e0 + W q = ∑ i, ρ i q • V i q := by
    intro q hq
    rw [hW]
    simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hsum q hq, one_smul]
    abel
  refine ⟨ε, hεpos, hεη, W, hWs, hWc, hW0, ?_, ?_⟩
  · intro q hqF hq c
    have hqs : q ∈ s := ⟨hqF, hq⟩
    have hslab : |q 0 - a| < η := by linarith
    by_cases hqC : q ∈ C
    · -- the point is on the edge: use the edge chart
      obtain ⟨φ, hφ, hqφ, -, hCφ⟩ := h2 q hqC hslab
      refine IsVelocityIn.mono ?_ hCF
      rw [isVelocityIn_iff_of_isEdgeChart hφ hCφ hqφ hqC, hVg q hqs]
      simp only [map_smul, map_sum, WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply,
        smul_eq_mul]
      have hterm : ∀ i : ↥t, ρ i q * fderiv ℝ φ q (V i q) 0 = 0 ∧
          ρ i q * fderiv ℝ φ q (V i q) 1 = 0 := by
        intro i
        by_cases hqi : q ∈ U i
        · have := (isVelocityIn_iff_of_isEdgeChart hφ hCφ hqφ hqC).1
            (hVC i (htK i i.2) q ⟨hqi, hqC⟩)
          rw [this.1, this.2]
          simp
        · rw [hρzero i q hqi]
          simp
      constructor
      · rw [Finset.sum_eq_zero fun i _ => (hterm i).1, mul_zero]
      · rw [Finset.sum_eq_zero fun i _ => (hterm i).2, mul_zero]
    · obtain ⟨φ, hφ, hqφ, hFφ⟩ := h1 q ⟨hqF, hqC⟩ hslab
      rw [isVelocityIn_iff_of_isSurfaceChart hφ hFφ hqφ hqF, hVg q hqs]
      simp only [map_smul, map_sum, WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply,
        smul_eq_mul]
      have hterm : ∀ i : ↥t, ρ i q * fderiv ℝ φ q (V i q) 0 = 0 := by
        intro i
        by_cases hqi : q ∈ U i
        · rw [(isVelocityIn_iff_of_isSurfaceChart hφ hFφ hqφ hqF).1
            (hVF i (htK i i.2) q ⟨hqi, hqF⟩), mul_zero]
        · rw [hρzero i q hqi, zero_mul]
      rw [Finset.sum_eq_zero fun i _ => hterm i, mul_zero]
  · intro q hqC hq c
    have hqs : q ∈ s := ⟨hCF hqC, hq⟩
    have hslab : |q 0 - a| < η := by linarith
    obtain ⟨φ, hφ, hqφ, -, hCφ⟩ := h2 q hqC hslab
    rw [isVelocityIn_iff_of_isEdgeChart hφ hCφ hqφ hqC, hVg q hqs]
    simp only [map_smul, map_sum, WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply,
      smul_eq_mul]
    have hterm : ∀ i : ↥t, ρ i q * fderiv ℝ φ q (V i q) 0 = 0 ∧
        ρ i q * fderiv ℝ φ q (V i q) 1 = 0 := by
      intro i
      by_cases hqi : q ∈ U i
      · have := (isVelocityIn_iff_of_isEdgeChart hφ hCφ hqφ hqC).1
          (hVC i (htK i i.2) q ⟨hqi, hqC⟩)
        rw [this.1, this.2]
        simp
      · rw [hρzero i q hqi]
        simp
    constructor
    · rw [Finset.sum_eq_zero fun i _ => (hterm i).1, mul_zero]
    · rw [Finset.sum_eq_zero fun i _ => (hterm i).2, mul_zero]

end Knot
