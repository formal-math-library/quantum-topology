/-
One of the two normals of a spanning surface of a knot induces the direction of the knot.
-/
import Canon.Lemmas.Knot.OrientedSpan
import Canon.Lemmas.Knot.SeifertNormal

/-!
# The boundary orientation of a two-sided spanning surface

Let `F` be a two-sided spanning surface of a knot `K` of `ℝ³`, with continuous unit normal field
`ν` (`Knot.IsOrientedSpan`).  For a curve of `F` that starts at the point `K 0 t` of the knot
with velocity `w`, consider the determinant `det (w, ν (K 0 t), K'(t))`.  Its sign does not
depend on the curve nor on the point: either all these determinants are nonnegative, or all are
nonpositive (`Knot.IsOrientedSpan.forall_det_nonneg_or_forall_det_nonpos`).  So one of the two
normal fields `ν` and `-ν` satisfies the rule by which an orientation of a surface induces the
direction of its boundary.

The proof is local along the knot.  In a chart that flattens the surface near a point of the
knot, every velocity `w` as above is a combination of the image `e` of the second coordinate
vector, with a nonnegative coefficient, and of the velocity of the knot; hence the determinant
is that coefficient times `det (e, ν, K')` (`Knot.det_velocity_eq_mul_of_edge`).  The latter is
continuous along the knot and does not vanish, so that its sign is locally constant; the real
line being connected, the sign is constant.
-/

open scoped Manifold ContDiff Topology
open Set

namespace Knot

/-- The determinant of three vectors of `ℝ³` that depend continuously on a parameter is a
continuous function of the parameter. -/
theorem continuousAt_det_three {X : Type*} [TopologicalSpace X]
    {u v z : X → EuclideanSpace ℝ (Fin 3)} {x₀ : X} (hu : ContinuousAt u x₀)
    (hv : ContinuousAt v x₀) (hz : ContinuousAt z x₀) :
    ContinuousAt (fun x => (Matrix.of ![(u x).ofLp, (v x).ofLp, (z x).ofLp]).det) x₀ := by
  have hc : ∀ {f : X → EuclideanSpace ℝ (Fin 3)}, ContinuousAt f x₀ → ∀ i : Fin 3,
      ContinuousAt (fun x => (f x).ofLp i) x₀ := fun {f} hf i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.continuousAt.comp hf
  simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val]
  have hu' := hc hu
  have hv' := hc hv
  have hz' := hc hz
  fun_prop

/-- In the determinant of three vectors of `ℝ³` whose third vector is a multiple of `f`, a
multiple of `f` may be dropped from the first vector, and a factor of the first vector comes
out. -/
theorem det_smul_add_smul (e f a : EuclideanSpace ℝ (Fin 3)) (α β l : ℝ) :
    (Matrix.of ![(α • e + β • f).ofLp, a.ofLp, (l • f).ofLp]).det =
      α * (Matrix.of ![e.ofLp, a.ofLp, (l • f).ofLp]).det := by
  simp [Matrix.det_fin_three]
  ring

/-- Three vectors `x`, `a`, `ℓ` of `ℝ³` have a nonzero determinant as soon as `a ≠ 0` is
orthogonal to `x` and to `ℓ ≠ 0`, and some linear function vanishes at `ℓ` and not at `x`. -/
theorem det_ne_zero_of_inner_eq_zero {x a ℓ : EuclideanSpace ℝ (Fin 3)} (ha : a ≠ 0)
    (hax : inner ℝ a x = 0) (haℓ : inner ℝ a ℓ = 0) (hℓ : ℓ ≠ 0)
    (g : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) (hgx : g x ≠ 0) (hgℓ : g ℓ = 0) :
    (Matrix.of ![x.ofLp, a.ofLp, ℓ.ofLp]).det ≠ 0 := by
  intro hdet
  obtain ⟨v, hv0, hv⟩ := Matrix.exists_vecMul_eq_zero_iff.2 hdet
  have hcomb : v 0 • x + v 1 • a + v 2 • ℓ = 0 := by
    ext j
    have hj := congrFun hv j
    simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_three, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Pi.zero_apply] at hj
    simpa using hj
  have hv1 : v 1 = 0 := by
    have h3 := congrArg (fun z => inner ℝ a z) hcomb
    simp only [inner_add_right, inner_smul_right, inner_zero_right, hax, haℓ, mul_zero,
      zero_add, add_zero] at h3
    exact (mul_eq_zero.1 h3).resolve_right (inner_self_ne_zero.2 ha)
  have hv0' : v 0 = 0 := by
    have h3 := congrArg g hcomb
    simp only [map_add, map_smul, hv1, zero_smul, add_zero, hgℓ, smul_eq_mul, mul_zero,
      map_zero] at h3
    exact (mul_eq_zero.1 h3).resolve_right hgx
  have hv2 : v 2 = 0 := by
    rw [hv0', hv1, zero_smul, zero_smul, zero_add, zero_add] at hcomb
    exact (smul_eq_zero.1 hcomb).resolve_right hℓ
  refine hv0 ?_
  ext i
  fin_cases i
  · exact hv0'
  · exact hv1
  · exact hv2

/-- A function on the half-line `s ≥ 0` that vanishes at `0` and is nonnegative near `0` has a
nonnegative one-sided derivative at `0`. -/
theorem nonneg_of_hasDerivWithinAt_Ici {f : ℝ → ℝ} {a : ℝ}
    (h : HasDerivWithinAt f a (Ici 0) 0) (h0 : f 0 = 0) (hf : ∀ᶠ s in 𝓝[Ici 0] 0, 0 ≤ f s) :
    0 ≤ a := by
  have h2 := (hasDerivWithinAt_iff_tendsto_slope' (Set.self_notMem_Ioi)).mp h.Ioi_of_Ici
  refine ge_of_tendsto h2 ?_
  filter_upwards [self_mem_nhdsWithin,
    hf.filter_mono (nhdsWithin_mono _ Ioi_subset_Ici_self)] with s hs hfs
  have hs' : (0 : ℝ) < s := hs
  rw [slope_def_field, h0, sub_zero, sub_zero]
  exact div_nonneg hfs hs'.le

/-- The velocity of a curve of a surface with edge, read in a chart that flattens the surface
onto the half-plane `y₀ = 0`, `y₁ ≥ 0`: if the curve starts at a point of the edge `y₁ = 0` and
stays in the surface, the first coordinate of its velocity vanishes and the second is
nonnegative. -/
theorem fderiv_chart_velocity_of_edge {F : Set (EuclideanSpace ℝ (Fin 3))}
    {φ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))}
    (hφ : φ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3)))
    (hF : φ '' (φ.source ∩ F) = φ.target ∩ {y : EuclideanSpace ℝ (Fin 3) | y 0 = 0 ∧ 0 ≤ y 1})
    {γ : ℝ → EuclideanSpace ℝ (Fin 3)} {w : EuclideanSpace ℝ (Fin 3)}
    (hγ : ∀ s, 0 ≤ s → γ s ∈ F) (hw : HasDerivWithinAt γ w (Ici 0) 0)
    (hp : γ 0 ∈ φ.source) (h1 : φ (γ 0) 1 = 0) :
    fderiv ℝ φ (γ 0) w 0 = 0 ∧ 0 ≤ fderiv ℝ φ (γ 0) w 1 := by
  have hev : ∀ᶠ s in 𝓝[Ici 0] 0, φ (γ s) 0 = 0 ∧ 0 ≤ φ (γ s) 1 := by
    filter_upwards [hw.continuousWithinAt (φ.open_source.mem_nhds hp),
      self_mem_nhdsWithin] with s hs hs0
    exact chart_mem_of_mem hF hs (hγ s hs0)
  have hcomp : HasDerivWithinAt (fun s => φ (γ s)) (fderiv ℝ φ (γ 0) w) (Ici 0) 0 :=
    (differentiableAt_chart hφ hp).hasFDerivAt.comp_hasDerivWithinAt 0 hw
  have hk : ∀ k : Fin 3,
      HasDerivWithinAt (fun s => φ (γ s) k) (fderiv ℝ φ (γ 0) w k) (Ici 0) 0 := fun k =>
    (EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt.comp_hasDerivWithinAt 0 hcomp
  refine ⟨?_, nonneg_of_hasDerivWithinAt_Ici (hk 1) h1 (hev.mono fun s hs => hs.2)⟩
  have h2 : HasDerivWithinAt (fun s => φ (γ s) 0) 0 (Ici 0) 0 :=
    (hasDerivWithinAt_const (0 : ℝ) (Ici (0 : ℝ)) (0 : ℝ)).congr_of_eventuallyEq
      (hev.mono fun s hs => hs.1) (chart_mem_of_mem hF hp (hγ 0 le_rfl)).1
  exact (uniqueDiffOn_Ici (0 : ℝ) 0 Set.self_mem_Ici).eq_deriv _ (hk 0) h2

/-- The velocity of a curve that runs in the boundary curve of a surface, read in a chart that
carries the boundary curve into the axis `y₀ = y₁ = 0`, has vanishing first and second
coordinates. -/
theorem fderiv_chart_velocity_of_boundary {C : Set (EuclideanSpace ℝ (Fin 3))}
    {φ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))}
    (hφ : φ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3)))
    (hC : φ '' (φ.source ∩ C) = φ.target ∩ {y : EuclideanSpace ℝ (Fin 3) | y 0 = 0 ∧ y 1 = 0})
    {c : ℝ → EuclideanSpace ℝ (Fin 3)} {ℓ : EuclideanSpace ℝ (Fin 3)} {t : ℝ}
    (hcC : ∀ t, c t ∈ C) (hc : HasDerivAt c ℓ t) (hp : c t ∈ φ.source) :
    fderiv ℝ φ (c t) ℓ 0 = 0 ∧ fderiv ℝ φ (c t) ℓ 1 = 0 := by
  have hev : ∀ᶠ s in 𝓝 t, φ (c s) 0 = 0 ∧ φ (c s) 1 = 0 :=
    (hc.continuousAt.eventually (φ.open_source.mem_nhds hp)).mono fun s hs =>
      chart_mem_of_mem hC hs (hcC s)
  have hcomp : HasDerivAt (fun s => φ (c s)) (fderiv ℝ φ (c t) ℓ) t :=
    (differentiableAt_chart hφ hp).hasFDerivAt.comp_hasDerivAt t hc
  have hk : ∀ k : Fin 3, HasDerivAt (fun s => φ (c s) k) (fderiv ℝ φ (c t) ℓ k) t := fun k =>
    (EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt.comp_hasDerivAt t hcomp
  exact ⟨(hk 0).unique ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq
      (hev.mono fun s hs => hs.1)),
    (hk 1).unique ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq
      (hev.mono fun s hs => hs.2))⟩

/-- The determinant rule read in a chart.  Let the chart `φ` flatten the surface `F` onto the
half-plane `y₀ = 0`, `y₁ ≥ 0` and its boundary curve `C` onto the axis `y₀ = y₁ = 0`, and let
`c` be a curve in `C` with velocity `ℓ` at time `t`.  For a curve of `F` that starts at `c t`
with velocity `w`, the second coordinate `α` of `w` in the chart is nonnegative, and
`det (w, a, ℓ) = α det (e, a, ℓ)` for every vector `a`, where `e` is the image of the second
coordinate vector under the derivative of the inverse chart. -/
theorem det_velocity_eq_mul_of_edge {F C : Set (EuclideanSpace ℝ (Fin 3))}
    {φ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))}
    (hφ : φ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3)))
    (hF : φ '' (φ.source ∩ F) = φ.target ∩ {y : EuclideanSpace ℝ (Fin 3) | y 0 = 0 ∧ 0 ≤ y 1})
    (hC : φ '' (φ.source ∩ C) = φ.target ∩ {y : EuclideanSpace ℝ (Fin 3) | y 0 = 0 ∧ y 1 = 0})
    {c : ℝ → EuclideanSpace ℝ (Fin 3)} {ℓ : EuclideanSpace ℝ (Fin 3)} {t : ℝ}
    (hcC : ∀ t, c t ∈ C) (hc : HasDerivAt c ℓ t) (hp : c t ∈ φ.source)
    {γ : ℝ → EuclideanSpace ℝ (Fin 3)} {w : EuclideanSpace ℝ (Fin 3)}
    (hγ : ∀ s, 0 ≤ s → γ s ∈ F) (hw : HasDerivWithinAt γ w (Ici 0) 0) (h0 : γ 0 = c t)
    (a : EuclideanSpace ℝ (Fin 3)) :
    0 ≤ fderiv ℝ φ (c t) w 1 ∧ (Matrix.of ![w.ofLp, a.ofLp, ℓ.ofLp]).det =
      fderiv ℝ φ (c t) w 1 * (Matrix.of ![(fderiv ℝ φ.symm (φ (c t))
        (EuclideanSpace.single (1 : Fin 3) (1 : ℝ))).ofLp, a.ofLp, ℓ.ofLp]).det := by
  have hy : φ (c t) 0 = 0 ∧ φ (c t) 1 = 0 := chart_mem_of_mem hC hp (hcC t)
  obtain ⟨hw0, hw1⟩ := fderiv_chart_velocity_of_edge hφ hF hγ hw (h0 ▸ hp)
    (by rw [h0]; exact hy.2)
  rw [h0] at hw0 hw1
  obtain ⟨hℓ0, hℓ1⟩ := fderiv_chart_velocity_of_boundary hφ hC hcC hc hp
  have key : ∀ α β l : ℝ,
      w = α • fderiv ℝ φ.symm (φ (c t)) (EuclideanSpace.single (1 : Fin 3) (1 : ℝ)) +
        β • fderiv ℝ φ.symm (φ (c t)) (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) →
      ℓ = l • fderiv ℝ φ.symm (φ (c t)) (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) →
      (Matrix.of ![w.ofLp, a.ofLp, ℓ.ofLp]).det =
        α * (Matrix.of ![(fderiv ℝ φ.symm (φ (c t))
          (EuclideanSpace.single (1 : Fin 3) (1 : ℝ))).ofLp, a.ofLp, ℓ.ofLp]).det := by
    intro α β l h1 h2
    rw [h1, h2]
    exact det_smul_add_smul _ _ _ _ _ _
  refine ⟨hw1, key _ (fderiv ℝ φ (c t) w 2) (fderiv ℝ φ (c t) ℓ 2) ?_ ?_⟩
  · conv_lhs => rw [← fderiv_chart_symm_comp hφ hp w, eq_sum_single_three (fderiv ℝ φ (c t) w)]
    simp only [map_add, map_smul, hw0, zero_smul, zero_add]
  · conv_lhs => rw [← fderiv_chart_symm_comp hφ hp ℓ, eq_sum_single_three (fderiv ℝ φ (c t) ℓ)]
    simp only [map_smul, hℓ0, hℓ1, zero_smul, zero_add]

variable {F : Set (EuclideanSpace ℝ (Fin 3))}
  {ν : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}

/-- The determinant rule near a point of the knot.  Let `F` be a two-sided spanning surface of
the knot `K`, with normal field `ν`, and let `t₀` be a parameter.  There is a function `D` of
the parameter, continuous at `t₀` and nonzero there, such that for `t` near `t₀` and every curve
of `F` that starts at `K 0 t` with velocity `w`, the determinant `det (w, ν (K 0 t), K'(t))` is
a nonnegative multiple of `D t`; and for some such curve at `t₀` it is a positive multiple of
`D t₀`. -/
theorem IsOrientedSpan.exists_local_det {K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}
    (h : IsOrientedSpan K F ν) (t₀ : ℝ) :
    ∃ D : ℝ → ℝ, ContinuousAt D t₀ ∧ D t₀ ≠ 0 ∧
      (∀ᶠ t in 𝓝 t₀, ∀ (γ : ℝ → EuclideanSpace ℝ (Fin 3)) (w : EuclideanSpace ℝ (Fin 3)),
        (∀ s, 0 ≤ s → γ s ∈ F) → HasDerivWithinAt γ w (Ici 0) 0 → γ 0 = K 0 t →
          ∃ α : ℝ, 0 ≤ α ∧
            (Matrix.of ![w.ofLp, (ν (γ 0)).ofLp, (deriv (K 0) t).ofLp]).det = α * D t) ∧
      ∃ (γ : ℝ → EuclideanSpace ℝ (Fin 3)) (w : EuclideanSpace ℝ (Fin 3)) (δ : ℝ),
        (∀ s, 0 ≤ s → γ s ∈ F) ∧ HasDerivWithinAt γ w (Ici 0) 0 ∧ γ 0 = K 0 t₀ ∧ 0 < δ ∧
          (Matrix.of ![w.ofLp, (ν (γ 0)).ofLp, (deriv (K 0) t₀).ofLp]).det = δ * D t₀ := by
  have hcC : ∀ t, K 0 t ∈ K.carrier := fun t => Set.mem_iUnion.2 ⟨0, t, rfl⟩
  have hcd : ∀ t, HasDerivAt (K 0) (deriv (K 0) t) t := fun t =>
    ((K.contDiff 0).differentiable (by simp)).differentiableAt.hasDerivAt
  have hcont : Continuous (K 0) := (K.contDiff 0).continuous
  obtain ⟨φ, hφ, hp, hF, hC⟩ := h.isSurfaceWithEdgeAt _ (hcC t₀)
  have hy : φ (K 0 t₀) 0 = 0 ∧ φ (K 0 t₀) 1 = 0 := chart_mem_of_mem hC hp (hcC t₀)
  -- a curve that enters the surface across the knot
  have hray : ∀ s : ℝ, 0 ≤ s → φ (K 0 t₀) + s • EuclideanSpace.single (1 : Fin 3) (1 : ℝ) ∈
      {y : EuclideanSpace ℝ (Fin 3) | y 0 = 0 ∧ 0 ≤ y 1} := fun s hs => by
    have h3 : (φ (K 0 t₀) + s • EuclideanSpace.single (1 : Fin 3) (1 : ℝ)) 1 =
        φ (K 0 t₀) 1 + s := by simp
    exact ⟨by simp [hy.1], by rw [h3]; linarith [hy.2]⟩
  obtain ⟨γ, δ, hδ, hγF, hγ0, hγ⟩ := exists_curve_of_chart hφ hF hp hray
  -- the normal is orthogonal to the direction of that curve and to the knot
  have hax : inner ℝ (ν (K 0 t₀))
      (fderiv ℝ φ.symm (φ (K 0 t₀)) (EuclideanSpace.single (1 : Fin 3) (1 : ℝ))) = 0 := by
    have h3 := h.inner_eq_zero γ _ hγF hγ
    rw [hγ0, inner_smul_right] at h3
    exact (mul_eq_zero.1 h3).resolve_left hδ.ne'
  have haℓ : inner ℝ (ν (K 0 t₀)) (deriv (K 0) t₀) = 0 := by
    have h4 : HasDerivAt (fun s => K 0 (t₀ + s)) (deriv (K 0) t₀) 0 :=
      HasDerivAt.comp_const_add t₀ 0 (by simpa using hcd t₀)
    have h3 := h.inner_eq_zero (fun s => K 0 (t₀ + s)) (deriv (K 0) t₀)
      (fun s _ => h.carrier_subset (hcC _)) h4.hasDerivWithinAt
    simpa using h3
  have hν0 : ν (K 0 t₀) ≠ 0 := by
    intro h0
    have h1 := h.norm_eq_one _ (h.carrier_subset (hcC t₀))
    rw [h0, norm_zero] at h1
    exact zero_ne_one h1
  refine ⟨fun t => (Matrix.of ![(fderiv ℝ φ.symm (φ (K 0 t))
    (EuclideanSpace.single (1 : Fin 3) (1 : ℝ))).ofLp, (ν (K 0 t)).ofLp,
    (deriv (K 0) t).ofLp]).det, ?_, ?_, ?_, γ, _, δ, hγF, hγ, hγ0, hδ, ?_⟩
  · have h1 : ContinuousAt (fun t => fderiv ℝ φ.symm (φ (K 0 t))
        (EuclideanSpace.single (1 : Fin 3) (1 : ℝ))) t₀ := by
      have hs := contMDiffOn_symm_of_mem_maximalAtlas hφ
      rw [contMDiffOn_iff_contDiffOn] at hs
      have hd : ContinuousAt (fderiv ℝ φ.symm) (φ (K 0 t₀)) :=
        (hs.continuousOn_fderiv_of_isOpen φ.open_target (by simp)).continuousAt
          (φ.open_target.mem_nhds (φ.map_source hp))
      have hφc : ContinuousAt (fun t => φ (K 0 t)) t₀ :=
        (φ.continuousAt hp).comp hcont.continuousAt
      exact (ContinuousAt.comp (g := fderiv ℝ φ.symm) (f := fun t => φ (K 0 t)) hd
        hφc).clm_apply continuousAt_const
    have h2 : ContinuousAt (fun t => ν (K 0 t)) t₀ :=
      (h.continuousOn.comp_continuous hcont fun t => h.carrier_subset (hcC t)).continuousAt
    have h3 : ContinuousAt (fun t => deriv (K 0) t) t₀ :=
      ((K.contDiff 0).continuous_deriv (by simp)).continuousAt
    exact continuousAt_det_three h1 h2 h3
  · refine det_ne_zero_of_inner_eq_zero hν0 hax haℓ (K.deriv_ne_zero 0 t₀)
      ((EuclideanSpace.proj (1 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).comp
        (fderiv ℝ φ (K 0 t₀))) ?_ ?_
    · simp [fderiv_chart_comp_symm hφ hp]
    · exact (fderiv_chart_velocity_of_boundary hφ hC hcC (hcd t₀) hp).2
  · filter_upwards [hcont.continuousAt.eventually (φ.open_source.mem_nhds hp)]
      with t ht γ' w hγ' hw h0
    obtain ⟨hα, hE⟩ := det_velocity_eq_mul_of_edge hφ hF hC hcC (hcd t) ht hγ' hw h0 (ν (γ' 0))
    exact ⟨_, hα, by rw [hE, h0]⟩
  · rw [hγ0]
    simp [Matrix.det_fin_three]
    ring

/-- **One of the two normals of a spanning surface of a knot induces the direction of the
knot.**  Let `F` be a two-sided spanning surface of the knot `K` of `ℝ³`, with unit normal field
`ν`.  Either `det (w, ν, K'(t)) ≥ 0` for every curve of `F` that starts at a point `K 0 t` of
the knot with velocity `w`, or `det (w, ν, K'(t)) ≤ 0` for every such curve. -/
theorem IsOrientedSpan.forall_det_nonneg_or_forall_det_nonpos
    {K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1} (h : IsOrientedSpan K F ν) :
    (∀ (γ : ℝ → EuclideanSpace ℝ (Fin 3)) (w : EuclideanSpace ℝ (Fin 3)),
      (∀ s, 0 ≤ s → γ s ∈ F) → HasDerivWithinAt γ w (Set.Ici 0) 0 → ∀ t, γ 0 = K 0 t →
        0 ≤ (Matrix.of ![w.ofLp, (ν (γ 0)).ofLp, (deriv (K 0) t).ofLp]).det) ∨
    (∀ (γ : ℝ → EuclideanSpace ℝ (Fin 3)) (w : EuclideanSpace ℝ (Fin 3)),
      (∀ s, 0 ≤ s → γ s ∈ F) → HasDerivWithinAt γ w (Set.Ici 0) 0 → ∀ t, γ 0 = K 0 t →
        (Matrix.of ![w.ofLp, (ν (γ 0)).ofLp, (deriv (K 0) t).ofLp]).det ≤ 0) := by
  -- the parameters at which the determinants are nonnegative, respectively nonpositive
  set T : Set ℝ := {t | ∀ (γ : ℝ → EuclideanSpace ℝ (Fin 3)) (w : EuclideanSpace ℝ (Fin 3)),
    (∀ s, 0 ≤ s → γ s ∈ F) → HasDerivWithinAt γ w (Set.Ici 0) 0 → γ 0 = K 0 t →
      0 ≤ (Matrix.of ![w.ofLp, (ν (γ 0)).ofLp, (deriv (K 0) t).ofLp]).det} with hT
  set T' : Set ℝ := {t | ∀ (γ : ℝ → EuclideanSpace ℝ (Fin 3)) (w : EuclideanSpace ℝ (Fin 3)),
    (∀ s, 0 ≤ s → γ s ∈ F) → HasDerivWithinAt γ w (Set.Ici 0) 0 → γ 0 = K 0 t →
      (Matrix.of ![w.ofLp, (ν (γ 0)).ofLp, (deriv (K 0) t).ofLp]).det ≤ 0} with hT'
  have hloc : ∀ t₀, (T ∈ 𝓝 t₀ ∧ t₀ ∉ T') ∨ (T' ∈ 𝓝 t₀ ∧ t₀ ∉ T) := by
    intro t₀
    obtain ⟨D, hDc, hD0, hev, γ₀, w₀, δ, hγ₀F, hγ₀, hγ₀0, hδ, hdet⟩ := h.exists_local_det t₀
    rcases lt_or_gt_of_ne hD0 with hneg | hpos
    · refine Or.inr ⟨?_, fun ht => ?_⟩
      · filter_upwards [hev, hDc.eventually (gt_mem_nhds hneg)] with t ht hDt γ w hγ hw h0
        obtain ⟨α, hα, hE⟩ := ht γ w hγ hw h0
        rw [hE]
        exact mul_nonpos_of_nonneg_of_nonpos hα hDt.le
      · have h1 := ht γ₀ w₀ hγ₀F hγ₀ hγ₀0
        rw [hdet] at h1
        exact absurd h1 (not_le.2 (mul_neg_of_pos_of_neg hδ hneg))
    · refine Or.inl ⟨?_, fun ht => ?_⟩
      · filter_upwards [hev, hDc.eventually (lt_mem_nhds hpos)] with t ht hDt γ w hγ hw h0
        obtain ⟨α, hα, hE⟩ := ht γ w hγ hw h0
        rw [hE]
        exact mul_nonneg hα hDt.le
      · have h1 := ht γ₀ w₀ hγ₀F hγ₀ hγ₀0
        rw [hdet] at h1
        exact absurd h1 (not_le.2 (mul_pos hδ hpos))
  have hcompl : Tᶜ = T' := by
    ext t
    rcases hloc t with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · simp [mem_of_mem_nhds h1, h2]
    · simp [mem_of_mem_nhds h1, h2]
  have hopen : IsOpen T := isOpen_iff_mem_nhds.2 fun t ht =>
    (hloc t).elim (fun h' => h'.1) fun h' => absurd ht h'.2
  have hopen' : IsOpen T' := isOpen_iff_mem_nhds.2 fun t ht =>
    (hloc t).elim (fun h' => absurd ht h'.2) fun h' => h'.1
  have hclopen : IsClopen T := ⟨by rw [← isOpen_compl_iff, hcompl]; exact hopen', hopen⟩
  rcases isClopen_iff.1 hclopen with h0 | h1
  · right
    intro γ w hγ hw t h0'
    have ht : t ∈ T' := by
      rw [← hcompl, h0]
      simp
    exact ht γ w hγ hw h0'
  · left
    intro γ w hγ hw t h0'
    have ht : t ∈ T := by
      rw [h1]
      trivial
    exact ht γ w hγ hw h0'

end Knot
