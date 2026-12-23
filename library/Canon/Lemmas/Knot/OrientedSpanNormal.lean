/-
The normal field of a two-sided spanning surface extends to a smooth vector field.
-/
import Canon.Lemmas.Knot.OrientedSpan
import Canon.Lemmas.Knot.SeifertNormal
import Canon.Lemmas.IsotopyExtension.Ambient

/-!
# Smooth extension of the normal field of a two-sided spanning surface

The unit normal field `ν` of a two-sided spanning surface `F` of a link in `ℝ³`
(`Knot.IsOrientedSpan`) is only asked to be continuous along `F`.  It is nevertheless the
restriction to `F` of a smooth vector field of `ℝ³`.

Near a point of `F` a chart `φ` of the smooth structure of `ℝ³` flattens `F` onto a plane or a
half-plane of the coordinate plane `y₀ = 0`.  The gradient of the first coordinate `q ↦ φ q 0` of
the chart does not vanish, and divided by its length it is a smooth field of unit vectors on the
domain of the chart.  At the points of `F` it is normal to `F`, so `ν` equals it up to a sign
there; the sign is the inner product of the two unit vectors, which is continuous along `F` and
takes the values `1` and `-1` only, so it is constant on `F` near the point.  These local smooth
extensions are glued with a smooth partition of unity: `F` is closed, and at a point of `F` every
local extension takes the value of `ν`.

## Main statements

* `Knot.exists_contDiff_normal_of_charts`: a continuous field of unit normals along a closed
  surface with edge, given by charts, agrees on the surface with a smooth vector field of `ℝ³`.
-/

open scoped Manifold ContDiff Topology
open Set

namespace Knot

/-- The gradient at `q` of the first coordinate `x ↦ φ x 0` of the map `φ`. -/
private noncomputable def chartGrad
    (φ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)))
    (q : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 3))).symm
    ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).comp (fderiv ℝ φ q))

/-- The gradient of the first coordinate of `φ` pairs with a vector `x` to the first coordinate
of the derivative of `φ` in the direction `x`. -/
private theorem inner_chartGrad
    (φ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)))
    (q x : EuclideanSpace ℝ (Fin 3)) : inner ℝ (chartGrad φ q) x = fderiv ℝ φ q x 0 := by
  rw [chartGrad, InnerProductSpace.toDual_symm_apply]
  rfl

/-- The gradient of the first coordinate of a chart of the smooth structure of `ℝ³` does not
vanish on the domain of the chart. -/
private theorem chartGrad_ne_zero
    {φ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))}
    (hφ : φ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3)))
    {q : EuclideanSpace ℝ (Fin 3)} (hq : q ∈ φ.source) : chartGrad φ q ≠ 0 := by
  intro h0
  have h := inner_chartGrad φ q
    (fderiv ℝ φ.symm (φ q) (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)))
  rw [fderiv_chart_comp_symm hφ hq, h0, inner_zero_left] at h
  simp at h

/-- The gradient of the first coordinate of a chart of the smooth structure of `ℝ³` is smooth on
the domain of the chart. -/
private theorem contDiffOn_chartGrad
    {φ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))}
    (hφ : φ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))) :
    ContDiffOn ℝ ∞ (chartGrad φ) φ.source := by
  have h := contMDiffOn_of_mem_maximalAtlas hφ
  rw [contMDiffOn_iff_contDiffOn] at h
  have hd : ContDiffOn ℝ ∞ (fderiv ℝ φ) φ.source := h.fderiv_of_isOpen φ.open_source (by simp)
  have hc : ContDiffOn ℝ ∞
      (fun q => (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).comp (fderiv ℝ φ q)) φ.source :=
    contDiffOn_const.clm_comp hd
  exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 3))).symm.contDiff.comp_contDiffOn hc

/-- The unit normal field of the level surfaces of the first coordinate of the map `φ`: the
gradient of that coordinate divided by its length. -/
private noncomputable def chartNormal
    (φ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)))
    (q : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  ‖chartGrad φ q‖⁻¹ • chartGrad φ q

/-- The unit normal field of the level surfaces of the first coordinate of a chart of the smooth
structure of `ℝ³` is smooth on the domain of the chart. -/
private theorem contDiffOn_chartNormal
    {φ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))}
    (hφ : φ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))) :
    ContDiffOn ℝ ∞ (chartNormal φ) φ.source := by
  have hG := contDiffOn_chartGrad hφ
  have h0 : ∀ q ∈ φ.source, chartGrad φ q ≠ 0 := fun q hq => chartGrad_ne_zero hφ hq
  exact ((hG.norm ℝ h0).inv fun q hq => norm_ne_zero_iff.2 (h0 q hq)).smul hG

/-- The normal of a surface from a chart.  Let the chart `φ` carry the part of `F` in its domain
onto the part of a set `H` in its range, let `q` be a point of the domain, and let the rays from
`φ q` in the directions of the second and third coordinate vectors stay in `H`.  A unit vector
`a` orthogonal to the velocities of all curves of `F` that start at `q` is the unit normal of the
level surface of the first coordinate of `φ` at `q` or its opposite: it is the multiple of that
normal by the inner product of the two vectors, which is `1` or `-1`. -/
private theorem eq_inner_smul_chartNormal {F H : Set (EuclideanSpace ℝ (Fin 3))}
    {φ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))}
    (hφ : φ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3)))
    (hF : φ '' (φ.source ∩ F) = φ.target ∩ H) {q : EuclideanSpace ℝ (Fin 3)}
    (hq : q ∈ φ.source)
    (h1 : ∀ s : ℝ, 0 ≤ s → φ q + s • EuclideanSpace.single (1 : Fin 3) (1 : ℝ) ∈ H)
    (h2 : ∀ s : ℝ, 0 ≤ s → φ q + s • EuclideanSpace.single (2 : Fin 3) (1 : ℝ) ∈ H)
    {a : EuclideanSpace ℝ (Fin 3)} (ha1 : ‖a‖ = 1)
    (ha : ∀ (γ : ℝ → EuclideanSpace ℝ (Fin 3)) (w : EuclideanSpace ℝ (Fin 3)),
      (∀ s, 0 ≤ s → γ s ∈ F) → γ 0 = q → HasDerivWithinAt γ w (Ici 0) 0 → inner ℝ a w = 0) :
    a = inner ℝ a (chartNormal φ q) • chartNormal φ q ∧
      (inner ℝ a (chartNormal φ q) = (1 : ℝ) ∨ inner ℝ a (chartNormal φ q) = (-1 : ℝ)) := by
  have hG : ‖chartGrad φ q‖ ≠ 0 := norm_ne_zero_iff.2 (chartGrad_ne_zero hφ hq)
  set c : ℝ := inner ℝ a (fderiv ℝ φ.symm (φ q) (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)))
    with hc
  have hac : a = c • chartGrad φ q := by
    refine ext_inner_right ℝ fun x => ?_
    rw [inner_smul_left, inner_chartGrad, inner_eq_mul_of_surface_chart hφ hF hq h1 h2 ha x]
    simp only [conj_trivial]
    ring
  have han : a = (c * ‖chartGrad φ q‖) • chartNormal φ q := by
    rw [chartNormal, smul_smul, mul_assoc, mul_inv_cancel₀ hG, mul_one]
    exact hac
  have hn1 : ‖chartNormal φ q‖ = 1 := by
    rw [chartNormal, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hG]
  have hin : inner ℝ a (chartNormal φ q) = c * ‖chartGrad φ q‖ := by
    conv_lhs => rw [han]
    rw [inner_smul_left, real_inner_self_eq_norm_sq, hn1]
    simp
  refine ⟨by rw [hin]; exact han, ?_⟩
  have habs : |c * ‖chartGrad φ q‖| = 1 := by
    have h3 := congrArg norm han
    rw [norm_smul, ha1, hn1, Real.norm_eq_abs, mul_one] at h3
    exact h3.symm
  rw [hin]
  exact (abs_eq (zero_le_one' ℝ)).1 habs

/-- The local statement.  Let the chart `φ` carry the part of `F` in its domain onto the part of
a set `H` in its range, where `H` contains with each of its points the rays from that point in
the directions of the second and third coordinate vectors.  Let `ν` be continuous along `F`, of
length one there, and orthogonal to the velocities of the curves of `F`.  Then near every point
of `F` in the domain of `φ` some smooth vector field agrees with `ν` on `F`. -/
private theorem exists_contDiffOn_normal_of_chart {F H : Set (EuclideanSpace ℝ (Fin 3))}
    {ν : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {φ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))}
    (hφ : φ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3)))
    (hF : φ '' (φ.source ∩ F) = φ.target ∩ H)
    (hH : ∀ y ∈ H, (∀ s : ℝ, 0 ≤ s → y + s • EuclideanSpace.single (1 : Fin 3) (1 : ℝ) ∈ H) ∧
      ∀ s : ℝ, 0 ≤ s → y + s • EuclideanSpace.single (2 : Fin 3) (1 : ℝ) ∈ H)
    (hc : ContinuousOn ν F) (hν1 : ∀ q ∈ F, ‖ν q‖ = 1)
    (hν0 : ∀ (γ : ℝ → EuclideanSpace ℝ (Fin 3)) (w : EuclideanSpace ℝ (Fin 3)),
      (∀ s, 0 ≤ s → γ s ∈ F) → HasDerivWithinAt γ w (Ici 0) 0 → inner ℝ (ν (γ 0)) w = 0)
    {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ φ.source) (hpF : p ∈ F) :
    ∃ U ∈ 𝓝 p, ∃ g : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3),
      ContDiffOn ℝ ∞ g U ∧ ∀ q ∈ U, q ∈ F → g q = ν q := by
  -- on the part of `F` in the domain of the chart, `ν` is the chart normal up to a sign
  have key : ∀ q ∈ F ∩ φ.source, ν q = inner ℝ (ν q) (chartNormal φ q) • chartNormal φ q ∧
      (inner ℝ (ν q) (chartNormal φ q) = (1 : ℝ) ∨
        inner ℝ (ν q) (chartNormal φ q) = (-1 : ℝ)) := by
    rintro q ⟨hqF, hq⟩
    obtain ⟨h1, h2⟩ := hH (φ q) (chart_mem_of_mem hF hq hqF)
    refine eq_inner_smul_chartNormal hφ hF hq h1 h2 (hν1 q hqF) fun γ w hγ h0 hd => ?_
    have h := hν0 γ w hγ hd
    rwa [h0] at h
  -- the sign is continuous along `F`, so it is constant on `F` near `p`
  have hcont : ContinuousOn (fun q => inner ℝ (ν q) (chartNormal φ q)) (F ∩ φ.source) :=
    (hc.mono inter_subset_left).inner
      ((contDiffOn_chartNormal hφ).continuousOn.mono inter_subset_right)
  set σ : ℝ := inner ℝ (ν p) (chartNormal φ p) with hσ
  have hmem : (fun q => inner ℝ (ν q) (chartNormal φ q)) ⁻¹' Ioo (σ - 1) (σ + 1) ∈
      𝓝[F ∩ φ.source] p :=
    (hcont p ⟨hpF, hp⟩) (Ioo_mem_nhds (by linarith) (by linarith))
  obtain ⟨V, hV, hVsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 hmem
  refine ⟨V ∩ φ.source, Filter.inter_mem hV (φ.open_source.mem_nhds hp),
    fun q => σ • chartNormal φ q,
    ((contDiffOn_chartNormal hφ).mono inter_subset_right).const_smul σ, ?_⟩
  rintro q ⟨hqV, hq⟩ hqF
  obtain ⟨heq, hsign⟩ := key q ⟨hqF, hq⟩
  have hq' : inner ℝ (ν q) (chartNormal φ q) ∈ Ioo (σ - 1) (σ + 1) := hVsub ⟨hqV, hqF, hq⟩
  have hσ' : σ = (1 : ℝ) ∨ σ = (-1 : ℝ) := (key p ⟨hpF, hp⟩).2
  have hsame : inner ℝ (ν q) (chartNormal φ q) = σ := by
    obtain ⟨h3, h4⟩ := hq'
    rcases hsign with h | h <;> rcases hσ' with h' | h' <;> linarith
  show σ • chartNormal φ q = ν q
  rw [← hsame]
  exact heq.symm

/-- The set form of the extension.  Let `F` be a closed set of `ℝ³` that is a smooth surface
without boundary near each of its points off the set `C`, and a smooth surface with boundary curve
`C` near each point of `C`.  Let the field `ν` be continuous along `F`, of length one there, and
orthogonal to the velocities of the curves of `F`.  Then `ν` is the restriction of a smooth vector
field of `ℝ³`: some smooth vector field of `ℝ³` agrees with `ν` at every point of `F`. -/
theorem exists_contDiff_normal_of_charts {F C : Set (EuclideanSpace ℝ (Fin 3))}
    {ν : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (hFc : IsClosed F)
    (hint : ∀ p ∈ F \ C, IsSurfaceAt F p) (hedge : ∀ p ∈ C, IsSurfaceWithEdgeAt F C p)
    (hc : ContinuousOn ν F) (hν1 : ∀ q ∈ F, ‖ν q‖ = 1)
    (hν0 : ∀ (γ : ℝ → EuclideanSpace ℝ (Fin 3)) (w : EuclideanSpace ℝ (Fin 3)),
      (∀ s, 0 ≤ s → γ s ∈ F) → HasDerivWithinAt γ w (Ici 0) 0 → inner ℝ (ν (γ 0)) w = 0) :
    ∃ N : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3),
      ContDiff ℝ ∞ N ∧ ∀ p ∈ F, N p = ν p := by
  -- near every point some smooth field agrees with `ν` on the surface
  have Hloc : ∀ x : EuclideanSpace ℝ (Fin 3), ∃ U ∈ 𝓝 x,
      ∃ g : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3),
        ContDiffOn ℝ ∞ g U ∧ ∀ y ∈ U, y ∈ F → g y = ν y := by
    intro x
    by_cases hx : x ∈ F
    · by_cases hxC : x ∈ C
      · obtain ⟨φ, hφ, hxφ, hF, -⟩ := hedge x hxC
        refine exists_contDiffOn_normal_of_chart hφ hF
          (fun y hy => ⟨fun s hs => ?_, fun s _ => ?_⟩) hc hν1 hν0 hxφ hx
        · have h3 : (y + s • EuclideanSpace.single (1 : Fin 3) (1 : ℝ)) 1 = y 1 + s := by simp
          exact ⟨by simp [hy.1], by rw [h3]; linarith [hy.2]⟩
        · refine ⟨by simp [hy.1], ?_⟩
          simpa using hy.2
      · obtain ⟨φ, hφ, hxφ, hF⟩ := hint x ⟨hx, hxC⟩
        refine exists_contDiffOn_normal_of_chart hφ hF
          (fun y hy => ⟨fun s _ => ?_, fun s _ => ?_⟩) hc hν1 hν0 hxφ hx
        · have hy0 : y 0 = 0 := hy
          simp [hy0]
        · have hy0 : y 0 = 0 := hy
          simp [hy0]
    · exact ⟨Fᶜ, hFc.isOpen_compl.mem_nhds hx, fun _ => 0, contDiffOn_const,
        fun y hy hyF => absurd hyF hy⟩
  -- the condition is convex, so the local fields can be glued
  obtain ⟨N, hN, hNt⟩ := IsotopyExtension.exists_contDiff_forall_mem_convex_of_local
    (t := fun x : EuclideanSpace ℝ (Fin 3) => {y : EuclideanSpace ℝ (Fin 3) | x ∈ F → y = ν x})
    (fun x a ha b hb s t _ _ hst hx => by
      show s • a + t • b = ν x
      rw [ha hx, hb hx, ← add_smul, hst, one_smul])
    Hloc
  exact ⟨N, hN, fun p hp => hNt p hp⟩

end Knot
