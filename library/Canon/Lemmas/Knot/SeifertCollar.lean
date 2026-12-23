/-
The two-sided collar of a smooth surface in Euclidean 3-space.
-/
import Canon.Knot.Seifert
import Canon.Lemmas.Knot.SeifertNormal
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension

/-!
# The two-sided collar of a surface in `ℝ³`

Let `F` be a smooth surface in `ℝ³` with boundary curve `C`, and `ν` a smooth vector field on
`ℝ³` whose values on `F` are unit vectors orthogonal to `F`.  This file proves that the part
`F \ C` of the surface off its boundary has a two-sided collar in the complement of `C`: for a
suitable continuous positive width function `ε` on `F \ C`, the map
`(p, s) ↦ p + s ε(p) ν(p)` is an open embedding of `(F \ C) × (-1, 1)` into `ℝ³` that avoids
`C` (`Knot.exists_bicollar`).  The surface need not be compact.

The proof has a local and a global part.

* Locally, a chart `φ` of `ℝ³` flattens the surface into the plane `y₀ = 0`.  The normal
  coordinates `Knot.normalChart φ ν`, which send `y` to the point of the surface over the
  projection of `y` to that plane, moved by `y₀` along `ν`, have an invertible derivative at the
  points of the plane (`Knot.injective_fderiv_normalChart`), so by the inverse function theorem
  the normal push `(p, t) ↦ p + t ν(p)` is injective and open on a box around each point
  (`Knot.exists_isNormalPushBox`).
* Globally, the largest radius `Knot.normalPushRadius` of such a box around a point, capped by
  `1`, is a Lipschitz function of the point (`Knot.normalPushRadius_sub_dist_le`).  If two
  points are pushed by less than half of their radii to the same point, they lie in one box, so
  they agree (`Knot.injective_normalCollar`); and the boxes cover the domain of the collar, so
  the collar is an open map (`Knot.isOpenMap_normalCollar`).
-/

open scoped Manifold ContDiff Topology

noncomputable section

namespace Knot

/-- The projection of `ℝ³` onto the coordinate plane `y₀ = 0` along the first coordinate. -/
def flatProj : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  ContinuousLinearMap.id ℝ _ -
    (EuclideanSpace.proj (0 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).smulRight
      (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))

/-- The projection removes the first coordinate. -/
theorem flatProj_apply (y : EuclideanSpace ℝ (Fin 3)) :
    flatProj y = y - y 0 • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) := by
  simp [flatProj]

/-- The first coordinate of a projected point is zero. -/
theorem flatProj_apply_zero (y : EuclideanSpace ℝ (Fin 3)) : flatProj y 0 = 0 := by
  simp [flatProj_apply]

/-- The projection fixes the points of the plane `y₀ = 0`. -/
theorem flatProj_of_apply_zero {y : EuclideanSpace ℝ (Fin 3)} (h : y 0 = 0) :
    flatProj y = y := by
  simp [flatProj_apply, h]

/-- The projection of a point of the plane `y₀ = 0` moved along the first coordinate axis is that
point. -/
theorem flatProj_add_smul {y : EuclideanSpace ℝ (Fin 3)} (h : y 0 = 0) (t : ℝ) :
    flatProj (y + t • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) = y := by
  rw [flatProj_apply]
  simp [h]

/-- The normal coordinates of a surface flattened by a chart `φ`: the point `y` goes to the point
of the surface over the projection of `y` to the plane `y₀ = 0`, moved by `y₀` along `ν`. -/
def normalChart (φ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)))
    (ν : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (y : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  φ.symm (flatProj y) + y 0 • ν (φ.symm (flatProj y))

/-- The normal coordinates are strictly differentiable at the points of the flattened surface,
with derivative `v ↦ Dφ⁻¹ (P v) + v₀ ν`, where `P` is the projection to the plane `y₀ = 0`. -/
theorem hasStrictFDerivAt_normalChart
    {φ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))}
    (hφ : φ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3)))
    {ν : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (hν : ContDiff ℝ ∞ ν)
    {y : EuclideanSpace ℝ (Fin 3)} (hy : y ∈ φ.target) (hy0 : y 0 = 0) :
    HasStrictFDerivAt (normalChart φ ν)
      ((fderiv ℝ φ.symm y).comp flatProj +
        (EuclideanSpace.proj (0 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).smulRight
          (ν (φ.symm y))) y := by
  have hPy : flatProj y = y := flatProj_of_apply_zero hy0
  have hsymm : ContDiffOn ℝ ∞ φ.symm φ.target :=
    (contMDiffOn_symm_of_mem_maximalAtlas hφ).contDiffOn
  have h1 : ContDiffAt ℝ ∞ φ.symm (flatProj y) := by
    rw [hPy]
    exact hsymm.contDiffAt (φ.open_target.mem_nhds hy)
  have h2 : ContDiffAt ℝ ∞ (fun z => φ.symm (flatProj z)) y :=
    h1.comp y flatProj.contDiff.contDiffAt
  have h3 : ContDiffAt ℝ ∞ (fun z : EuclideanSpace ℝ (Fin 3) => z 0) y :=
    (EuclideanSpace.proj (0 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff.contDiffAt
  have h4 : ContDiffAt ℝ ∞ (normalChart φ ν) y :=
    h2.add (h3.smul (hν.contDiffAt.comp y h2))
  have h5 := h4.hasStrictFDerivAt (by simp)
  have hA : HasFDerivAt (fun z => φ.symm (flatProj z)) ((fderiv ℝ φ.symm y).comp flatProj) y := by
    have := (h1.differentiableAt (by simp)).hasFDerivAt
    rw [hPy] at this
    have h := HasFDerivAt.comp (g := φ.symm) (f := fun z => flatProj z) y
      (by rw [hPy]; exact this) flatProj.hasFDerivAt
    exact h
  have hN : HasFDerivAt (fun z => ν (φ.symm (flatProj z)))
      ((fderiv ℝ ν (φ.symm y)).comp ((fderiv ℝ φ.symm y).comp flatProj)) y := by
    have hνd : HasFDerivAt ν (fderiv ℝ ν (φ.symm y)) (φ.symm (flatProj y)) := by
      rw [hPy]
      exact (hν.differentiable (by simp) _).hasFDerivAt
    exact hνd.comp y hA
  have h0 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 3) => z 0)
      (EuclideanSpace.proj (0 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) y :=
    (EuclideanSpace.proj (0 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt
  have hsm := h0.smul hN
  have hG := hA.add hsm
  have e : fderiv ℝ (normalChart φ ν) y = (fderiv ℝ φ.symm y).comp flatProj +
      (EuclideanSpace.proj (0 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).smulRight
        (ν (φ.symm y)) := by
    have hG' : HasFDerivAt (normalChart φ ν) _ y := hG
    rw [hG'.fderiv]
    ext v : 1
    simp [hy0, hPy]
  rw [← e]
  exact h5

/-- The derivative of the normal coordinates at a point of the flattened surface is injective,
when `ν` does not vanish there and is orthogonal to the surface. -/
theorem injective_fderiv_normalChart
    {φ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))}
    (hφ : φ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3)))
    {ν : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ φ.source) (hνp : ν p ≠ 0)
    (hperp : ∀ v : EuclideanSpace ℝ (Fin 3), v 0 = 0 →
      inner ℝ (ν p) (fderiv ℝ φ.symm (φ p) v) = 0) :
    Function.Injective ((fderiv ℝ φ.symm (φ p)).comp flatProj +
        (EuclideanSpace.proj (0 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).smulRight
          (ν p)) := by
  rw [injective_iff_map_eq_zero]
  intro v hv
  have hv' : fderiv ℝ φ.symm (φ p) (flatProj v) + v 0 • ν p = 0 := by
    simpa using hv
  have h1 : v 0 = 0 := by
    have h2 := congrArg (fun x => inner ℝ (ν p) x) hv'
    simp only [inner_add_right, inner_smul_right, inner_zero_right] at h2
    rw [hperp _ (flatProj_apply_zero v), zero_add, real_inner_self_eq_norm_sq] at h2
    have h3 : ‖ν p‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 hνp)
    exact (mul_eq_zero.1 h2).resolve_right h3
  rw [h1, zero_smul, add_zero] at hv'
  have h4 := fderiv_chart_comp_symm hφ hp (flatProj v)
  rw [hv', map_zero] at h4
  rw [flatProj_of_apply_zero h1] at h4
  exact h4.symm

/-- Near a point `p` of a surface flattened by the chart `φ`, the normal coordinates are injective
and open: they agree with an open partial homeomorphism of `ℝ³` around `φ p`. -/
theorem exists_openPartialHomeomorph_normalChart
    {φ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))}
    (hφ : φ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3)))
    {ν : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (hν : ContDiff ℝ ∞ ν)
    {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ φ.source) (hp0 : φ p 0 = 0) (hνp : ν p ≠ 0)
    (hperp : ∀ v : EuclideanSpace ℝ (Fin 3), v 0 = 0 →
      inner ℝ (ν p) (fderiv ℝ φ.symm (φ p) v) = 0) :
    ∃ e : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)),
      φ p ∈ e.source ∧ ∀ y, e y = normalChart φ ν y := by
  have hinj := injective_fderiv_normalChart hφ hp hνp hperp
  have hstr := hasStrictFDerivAt_normalChart hφ hν (φ.map_source hp) hp0
  rw [φ.left_inv hp] at hstr
  set A : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    (fderiv ℝ φ.symm (φ p)).comp flatProj +
        (EuclideanSpace.proj (0 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).smulRight (ν p)
    with hA
  let A' : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    (LinearEquiv.ofInjectiveEndo A.toLinearMap hinj).toContinuousLinearEquiv
  have hAA' : (A' : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) = A := by
    ext v : 1
    rfl
  rw [← hAA'] at hstr
  exact ⟨hstr.toOpenPartialHomeomorph _, hstr.mem_toOpenPartialHomeomorph_source,
    fun y => rfl⟩

/-- The normal push of a surface `F` off a curve `C`: the point `p` of `F \ C` and the real
number `t` go to `p + t ν(p)`. -/
def normalPush (F C : Set (EuclideanSpace ℝ (Fin 3)))
    (ν : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (q : ↥(F \ C) × ℝ) :
    EuclideanSpace ℝ (Fin 3) :=
  (q.1 : EuclideanSpace ℝ (Fin 3)) + q.2 • ν q.1

/-- The box of radius `r` around the point `(b, 0)` of `(F \ C) × ℝ`. -/
def normalPushBox (F C : Set (EuclideanSpace ℝ (Fin 3))) (b : ↥(F \ C)) (r : ℝ) :
    Set (↥(F \ C) × ℝ) :=
  {q | dist (q.1 : EuclideanSpace ℝ (Fin 3)) b < r ∧ |q.2| < r}

/-- On the box of radius `r` around `(b, 0)` the normal push is injective and open. -/
def IsNormalPushBox (F C : Set (EuclideanSpace ℝ (Fin 3)))
    (ν : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (b : ↥(F \ C)) (r : ℝ) : Prop :=
  Set.InjOn (normalPush F C ν) (normalPushBox F C b r) ∧
    ∀ O ⊆ normalPushBox F C b r, IsOpen O → IsOpen (normalPush F C ν '' O)

/-- Around every point of a smooth surface off its boundary curve there is a box on which the
normal push is injective and open. -/
theorem exists_isNormalPushBox {F C : Set (EuclideanSpace ℝ (Fin 3))} (hC : IsClosed C)
    {ν : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (hν : ContDiff ℝ ∞ ν)
    (hperp : ∀ (γ : ℝ → EuclideanSpace ℝ (Fin 3)) (w : EuclideanSpace ℝ (Fin 3)),
      (∀ s, 0 ≤ s → γ s ∈ F) → HasDerivWithinAt γ w (Set.Ici 0) 0 → inner ℝ (ν (γ 0)) w = 0)
    (b : ↥(F \ C)) (hb : IsSurfaceAt F (b : EuclideanSpace ℝ (Fin 3)))
    (hνb : ν b ≠ 0) : ∃ r > 0, IsNormalPushBox F C ν b r := by
  obtain ⟨φ, hφ, hbs, hF⟩ := hb
  have f1 : ∀ p ∈ φ.source, p ∈ F → φ p 0 = 0 := fun p hp hpF => chart_mem_of_mem hF hp hpF
  have f2 : ∀ y ∈ φ.target, y 0 = 0 → φ.symm y ∈ φ.source ∩ F := by
    intro y hy hy0
    have : y ∈ φ '' (φ.source ∩ F) := by
      rw [hF]
      exact ⟨hy, hy0⟩
    obtain ⟨p, hp, rfl⟩ := this
    rw [φ.left_inv hp.1]
    exact hp
  have hperp' : ∀ v : EuclideanSpace ℝ (Fin 3), v 0 = 0 →
      inner ℝ (ν b) (fderiv ℝ φ.symm (φ b) v) = 0 := by
    intro v hv
    obtain ⟨γ, δ, hδ, hγF, hγ0, hγd⟩ := exists_curve_of_chart hφ hF hbs
      (H := {y : EuclideanSpace ℝ (Fin 3) | y 0 = 0}) (v := v) (fun s _ => by
        show (φ b + s • v) 0 = 0
        simp [f1 b hbs b.2.1, hv])
    have h := hperp γ _ hγF hγd
    rw [hγ0, inner_smul_right] at h
    exact (mul_eq_zero.1 h).resolve_left hδ.ne'
  obtain ⟨e, hes, he⟩ := exists_openPartialHomeomorph_normalChart hφ hν hbs (f1 b hbs b.2.1) hνb
    hperp'
  obtain ⟨ρ, hρ, hρe⟩ := Metric.isOpen_iff.1 e.open_source _ hes
  obtain ⟨r₂, hr₂, hφc⟩ := Metric.continuousAt_iff.1 (φ.continuousAt hbs) (ρ / 2) (by positivity)
  obtain ⟨r₃, hr₃, hsrc⟩ := Metric.isOpen_iff.1 φ.open_source _ hbs
  set κ : ↥(F \ C) × ℝ → EuclideanSpace ℝ (Fin 3) :=
    fun q => φ q.1 + q.2 • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) with hκ
  have hbox : ∀ q ∈ normalPushBox F C b (min (min r₂ r₃) (ρ / 2)),
      (q.1 : EuclideanSpace ℝ (Fin 3)) ∈ φ.source ∧ κ q ∈ e.source ∧
        normalPush F C ν q = e (κ q) := by
    rintro q ⟨hq1, hq2⟩
    have hqs : (q.1 : EuclideanSpace ℝ (Fin 3)) ∈ φ.source :=
      hsrc (Metric.mem_ball.2 (lt_of_lt_of_le hq1 ((min_le_left _ _).trans (min_le_right _ _))))
    have hq0 : φ q.1 0 = 0 := f1 _ hqs q.1.2.1
    refine ⟨hqs, ?_, ?_⟩
    · apply hρe
      rw [Metric.mem_ball]
      have h1 : dist (φ q.1) (φ b) < ρ / 2 :=
        hφc (lt_of_lt_of_le hq1 ((min_le_left _ _).trans (min_le_left _ _)))
      have h2 : dist (κ q) (φ q.1) = |q.2| := by
        rw [hκ, dist_eq_norm, add_sub_cancel_left, norm_smul]
        simp
      have h3 : |q.2| < ρ / 2 := lt_of_lt_of_le hq2 (min_le_right _ _)
      calc dist (κ q) (φ b) ≤ dist (κ q) (φ q.1) + dist (φ q.1) (φ b) := dist_triangle _ _ _
        _ < ρ := by rw [h2]; linarith
    · rw [he, normalChart]
      have h1 : flatProj (κ q) = φ q.1 := flatProj_add_smul hq0 q.2
      have h2 : κ q 0 = q.2 := by
        simp [hκ, hq0]
      rw [h1, h2, φ.left_inv hqs]
      rfl
  refine ⟨min (min r₂ r₃) (ρ / 2), by positivity, ?_, ?_⟩
  · intro q hq q' hq' h
    obtain ⟨hqs, hqe, hqn⟩ := hbox q hq
    obtain ⟨hqs', hqe', hqn'⟩ := hbox q' hq'
    rw [hqn, hqn'] at h
    have h1 : κ q = κ q' := e.injOn hqe hqe' h
    have h2 : q.2 = q'.2 := by
      have := congrArg (fun y : EuclideanSpace ℝ (Fin 3) => y 0) h1
      simpa [hκ, f1 _ hqs q.1.2.1, f1 _ hqs' q'.1.2.1] using this
    have h3 : φ q.1 = φ q'.1 := by
      have h4 : φ q.1 + q.2 • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) =
          φ q'.1 + q'.2 • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) := h1
      rw [h2] at h4
      exact add_right_cancel h4
    exact Prod.ext (Subtype.ext (φ.injOn hqs hqs' h3)) h2
  · intro O hO hOo
    have hκO : IsOpen (κ '' O) := by
      rw [Metric.isOpen_iff]
      rintro y ⟨q, hqO, rfl⟩
      obtain ⟨hqs, -, -⟩ := hbox q (hO hqO)
      have hq0 : φ q.1 0 = 0 := f1 _ hqs q.1.2.1
      obtain ⟨ε, hε, hεO⟩ := Metric.isOpen_iff.1 hOo q hqO
      obtain ⟨d, hd, hdC⟩ := Metric.isOpen_iff.1 hC.isOpen_compl (q.1 : EuclideanSpace ℝ (Fin 3))
        q.1.2.2
      have hPκ : flatProj (κ q) = φ q.1 := flatProj_add_smul hq0 q.2
      have hcont : ContinuousAt (fun y => φ.symm (flatProj y)) (κ q) := by
        have h1 : ContinuousAt φ.symm (flatProj (κ q)) := by
          rw [hPκ]
          exact φ.symm.continuousAt (φ.map_source hqs)
        exact h1.comp flatProj.continuous.continuousAt
      obtain ⟨η₁, hη₁, hη₁c⟩ := Metric.continuousAt_iff.1 hcont (min ε d) (by positivity)
      have htar : flatProj ⁻¹' φ.target ∈ 𝓝 (κ q) := by
        apply flatProj.continuous.continuousAt.preimage_mem_nhds
        rw [hPκ]
        exact φ.open_target.mem_nhds (φ.map_source hqs)
      obtain ⟨η₂, hη₂, hη₂t⟩ := Metric.mem_nhds_iff.1 htar
      refine ⟨min (min η₁ η₂) ε, by positivity, ?_⟩
      intro y' hy'
      rw [Metric.mem_ball] at hy'
      have hy1 : dist y' (κ q) < η₁ :=
        lt_of_lt_of_le hy' ((min_le_left _ _).trans (min_le_left _ _))
      have hy2 : flatProj y' ∈ φ.target :=
        hη₂t (Metric.mem_ball.2 (lt_of_lt_of_le hy' ((min_le_left _ _).trans (min_le_right _ _))))
      have hy3 : dist y' (κ q) < ε := lt_of_lt_of_le hy' (min_le_right _ _)
      have hp' := f2 _ hy2 (flatProj_apply_zero y')
      have hdist := hη₁c hy1
      simp only [hPκ, φ.left_inv hqs] at hdist
      have hpC : φ.symm (flatProj y') ∉ C := fun hmem =>
        hdC (Metric.mem_ball.2 (lt_of_lt_of_le hdist (min_le_right _ _))) hmem
      refine ⟨(⟨φ.symm (flatProj y'), hp'.2, hpC⟩, y' 0), hεO ?_, ?_⟩
      · rw [Metric.mem_ball, Prod.dist_eq]
        refine max_lt (lt_of_lt_of_le hdist (min_le_left _ _)) ?_
        have h1 : κ q 0 = q.2 := by simp [hκ, hq0]
        have h2 : dist (y' 0) (κ q 0) ≤ dist y' (κ q) := by
          rw [dist_eq_norm, dist_eq_norm]
          have := PiLp.norm_apply_le (y' - κ q) (0 : Fin 3)
          simpa using this
        rw [h1] at h2
        exact lt_of_le_of_lt h2 hy3
      · show φ (φ.symm (flatProj y')) + y' 0 • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) = y'
        rw [φ.right_inv hy2, flatProj_apply]
        abel
    have himg : normalPush F C ν '' O = e '' (κ '' O) := by
      rw [Set.image_image]
      exact Set.image_congr fun q hq => (hbox q (hO hq)).2.2
    rw [himg]
    refine e.isOpen_image_of_subset_source hκO ?_
    rintro y ⟨q, hq, rfl⟩
    exact (hbox q (hO hq)).2.1

/-- A box around `b'` inside a box around `b`. -/
theorem normalPushBox_subset {F C : Set (EuclideanSpace ℝ (Fin 3))} {b b' : ↥(F \ C)} {r r' : ℝ}
    (h : dist (b' : EuclideanSpace ℝ (Fin 3)) b + r' ≤ r) :
    normalPushBox F C b' r' ⊆ normalPushBox F C b r := by
  rintro q ⟨h1, h2⟩
  have h0 : 0 ≤ dist (b' : EuclideanSpace ℝ (Fin 3)) b := dist_nonneg
  refine ⟨?_, lt_of_lt_of_le h2 (by linarith)⟩
  calc dist (q.1 : EuclideanSpace ℝ (Fin 3)) b
      ≤ dist (q.1 : EuclideanSpace ℝ (Fin 3)) b' + dist (b' : EuclideanSpace ℝ (Fin 3)) b :=
        dist_triangle _ _ _
    _ < r := by linarith

/-- The boxes are open. -/
theorem isOpen_normalPushBox {F C : Set (EuclideanSpace ℝ (Fin 3))} (b : ↥(F \ C)) (r : ℝ) :
    IsOpen (normalPushBox F C b r) := by
  have h1 : Continuous fun q : ↥(F \ C) × ℝ => dist (q.1 : EuclideanSpace ℝ (Fin 3)) b :=
    (continuous_subtype_val.comp continuous_fst).dist continuous_const
  have h2 : Continuous fun q : ↥(F \ C) × ℝ => |q.2| := continuous_snd.abs
  exact (isOpen_lt h1 continuous_const).inter (isOpen_lt h2 continuous_const)

/-- A smaller box around a nearby point is again a box on which the normal push is injective and
open. -/
theorem IsNormalPushBox.mono {F C : Set (EuclideanSpace ℝ (Fin 3))}
    {ν : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} {b b' : ↥(F \ C)} {r r' : ℝ}
    (h : IsNormalPushBox F C ν b r) (hr : dist (b' : EuclideanSpace ℝ (Fin 3)) b + r' ≤ r) :
    IsNormalPushBox F C ν b' r' :=
  ⟨h.1.mono (normalPushBox_subset hr),
    fun O hO hOo => h.2 O (hO.trans (normalPushBox_subset hr)) hOo⟩

/-- The largest radius, at most `1`, of a box around `(b, 0)` on which the normal push is
injective and open. -/
def normalPushRadius (F C : Set (EuclideanSpace ℝ (Fin 3)))
    (ν : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (b : ↥(F \ C)) : ℝ :=
  sSup {r | 0 < r ∧ r ≤ 1 ∧ IsNormalPushBox F C ν b r}

section Radius

variable {F C : Set (EuclideanSpace ℝ (Fin 3))}
  {ν : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}

/-- The radii of the boxes considered are bounded by `1`. -/
theorem bddAbove_normalPushRadius (b : ↥(F \ C)) :
    BddAbove {r | 0 < r ∧ r ≤ 1 ∧ IsNormalPushBox F C ν b r} :=
  ⟨1, fun _ hr => hr.2.1⟩

/-- The radius function is positive where some box exists. -/
theorem normalPushRadius_pos {b : ↥(F \ C)} (h : ∃ r > 0, IsNormalPushBox F C ν b r) :
    0 < normalPushRadius F C ν b := by
  obtain ⟨r, hr, hbox⟩ := h
  have hmem : min r 1 ∈ {r | 0 < r ∧ r ≤ 1 ∧ IsNormalPushBox F C ν b r} :=
    ⟨by positivity, min_le_right _ _, hbox.mono (by simp)⟩
  exact lt_of_lt_of_le hmem.1 (le_csSup (bddAbove_normalPushRadius b) hmem)

/-- The radius function is at most `1`. -/
theorem normalPushRadius_le_one {b : ↥(F \ C)} (h : ∃ r > 0, IsNormalPushBox F C ν b r) :
    normalPushRadius F C ν b ≤ 1 := by
  obtain ⟨r, hr, hbox⟩ := h
  have hmem : min r 1 ∈ {r | 0 < r ∧ r ≤ 1 ∧ IsNormalPushBox F C ν b r} :=
    ⟨by positivity, min_le_right _ _, hbox.mono (by simp)⟩
  exact csSup_le ⟨_, hmem⟩ fun _ hr => hr.2.1

/-- Where some box exists, some box has a radius at most `1`. -/
theorem mem_normalPushRadius_set {b : ↥(F \ C)} (h : ∃ r > 0, IsNormalPushBox F C ν b r) :
    ∃ r, r ∈ {r | 0 < r ∧ r ≤ 1 ∧ IsNormalPushBox F C ν b r} := by
  obtain ⟨r, hr, hbox⟩ := h
  exact ⟨min r 1, by positivity, min_le_right _ _, hbox.mono (by simp)⟩

/-- Every radius below the radius function gives a box on which the normal push is injective and
open. -/
theorem isNormalPushBox_of_lt_normalPushRadius {b : ↥(F \ C)}
    (h : ∃ r > 0, IsNormalPushBox F C ν b r) {r : ℝ} (hr : r < normalPushRadius F C ν b) :
    IsNormalPushBox F C ν b r := by
  obtain ⟨r₀, hr₀, hlt⟩ := exists_lt_of_lt_csSup (mem_normalPushRadius_set h) hr
  exact hr₀.2.2.mono (by simpa using hlt.le)

/-- The radius function decreases at most by the distance between two points. -/
theorem normalPushRadius_sub_dist_le (h : ∀ b : ↥(F \ C), ∃ r > 0, IsNormalPushBox F C ν b r)
    (b b' : ↥(F \ C)) :
    normalPushRadius F C ν b - dist (b : EuclideanSpace ℝ (Fin 3)) b' ≤
      normalPushRadius F C ν b' := by
  by_contra hlt
  rw [not_le] at hlt
  obtain ⟨r, hr1, hr2⟩ := exists_between hlt
  have hpos : 0 < r := (normalPushRadius_pos (h b')).trans hr1
  have hbox : IsNormalPushBox F C ν b (r + dist (b : EuclideanSpace ℝ (Fin 3)) b') :=
    isNormalPushBox_of_lt_normalPushRadius (h b) (by linarith)
  have hbox' : IsNormalPushBox F C ν b' r := hbox.mono (by rw [dist_comm]; linarith)
  have hle : r ≤ 1 := by
    have h1 := normalPushRadius_le_one (h b)
    have h2 : 0 ≤ dist (b : EuclideanSpace ℝ (Fin 3)) b' := dist_nonneg
    linarith
  have := le_csSup (bddAbove_normalPushRadius b') (show r ∈ {r | 0 < r ∧ r ≤ 1 ∧
    IsNormalPushBox F C ν b' r} from ⟨hpos, hle, hbox'⟩)
  exact absurd hr1 (not_lt.2 this)

/-- The radius function is continuous: it is Lipschitz with constant `1`. -/
theorem continuous_normalPushRadius (h : ∀ b : ↥(F \ C), ∃ r > 0, IsNormalPushBox F C ν b r) :
    Continuous (normalPushRadius F C ν) := by
  have hlip : LipschitzWith 1 (normalPushRadius F C ν) := by
    refine LipschitzWith.of_le_add_mul 1 fun b b' => ?_
    have := normalPushRadius_sub_dist_le h b b'
    rw [NNReal.coe_one, one_mul, Subtype.dist_eq]
    linarith
  exact hlip.continuous

end Radius

/-- The width of the collar at the point `b`: half of the smaller of the radius of the largest
box around `(b, 0)` and a given bound `δ b`. -/
def normalCollarWidth (F C : Set (EuclideanSpace ℝ (Fin 3)))
    (ν : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (δ : ↥(F \ C) → ℝ)
    (b : ↥(F \ C)) : ℝ :=
  min (normalPushRadius F C ν b) (δ b) / 2

/-- The collar of the surface `F` off the curve `C`: the point `b` of `F \ C` and the number
`s ∈ (-1, 1)` go to `b + s w(b) ν(b)`, where `w` is the width of the collar. -/
def normalCollar (F C : Set (EuclideanSpace ℝ (Fin 3)))
    (ν : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (δ : ↥(F \ C) → ℝ)
    (q : ↥(F \ C) × Set.Ioo (-1 : ℝ) 1) : EuclideanSpace ℝ (Fin 3) :=
  (q.1 : EuclideanSpace ℝ (Fin 3)) + ((q.2 : ℝ) * normalCollarWidth F C ν δ q.1) • ν q.1

section Collar

variable {F C : Set (EuclideanSpace ℝ (Fin 3))}
  {ν : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} {δ : ↥(F \ C) → ℝ}

/-- The width of the collar is continuous. -/
theorem continuous_normalCollarWidth (h : ∀ b : ↥(F \ C), ∃ r > 0, IsNormalPushBox F C ν b r)
    (hδ : Continuous δ) : Continuous (normalCollarWidth F C ν δ) :=
  ((continuous_normalPushRadius h).min hδ).div_const 2

/-- The width of the collar is positive. -/
theorem normalCollarWidth_pos (h : ∀ b : ↥(F \ C), ∃ r > 0, IsNormalPushBox F C ν b r)
    (hδ : ∀ b, 0 < δ b) (b : ↥(F \ C)) : 0 < normalCollarWidth F C ν δ b := by
  have h1 := normalPushRadius_pos (h b)
  have : 0 < min (normalPushRadius F C ν b) (δ b) := lt_min h1 (hδ b)
  unfold normalCollarWidth
  positivity

/-- The width of the collar is at most half of the radius function. -/
theorem normalCollarWidth_le_radius (b : ↥(F \ C)) :
    normalCollarWidth F C ν δ b ≤ normalPushRadius F C ν b / 2 := by
  unfold normalCollarWidth
  have := min_le_left (normalPushRadius F C ν b) (δ b)
  linarith

/-- The width of the collar is at most half of the given bound. -/
theorem normalCollarWidth_le (b : ↥(F \ C)) : normalCollarWidth F C ν δ b ≤ δ b / 2 := by
  unfold normalCollarWidth
  have := min_le_right (normalPushRadius F C ν b) (δ b)
  linarith

/-- A point of the collar is moved by less than the width of the collar. -/
theorem abs_mul_normalCollarWidth_lt (h : ∀ b : ↥(F \ C), ∃ r > 0, IsNormalPushBox F C ν b r)
    (hδ : ∀ b, 0 < δ b) (q : ↥(F \ C) × Set.Ioo (-1 : ℝ) 1) :
    |(q.2 : ℝ) * normalCollarWidth F C ν δ q.1| < normalCollarWidth F C ν δ q.1 := by
  have hw := normalCollarWidth_pos h hδ q.1
  rw [abs_mul, abs_of_pos hw]
  have h1 : |(q.2 : ℝ)| < 1 := abs_lt.2 ⟨q.2.2.1, q.2.2.2⟩
  nlinarith

/-- The collar does not meet the curve `C`, when the bound `δ b` is at most the distance of `b`
to the points of `C`. -/
theorem normalCollar_notMem (h : ∀ b : ↥(F \ C), ∃ r > 0, IsNormalPushBox F C ν b r)
    (hδ : ∀ b, 0 < δ b) (hunit : ∀ p ∈ F, ‖ν p‖ = 1)
    (hδC : ∀ b : ↥(F \ C), ∀ c ∈ C, δ b ≤ dist (b : EuclideanSpace ℝ (Fin 3)) c)
    (q : ↥(F \ C) × Set.Ioo (-1 : ℝ) 1) : normalCollar F C ν δ q ∉ C := by
  intro hmem
  have h1 := abs_mul_normalCollarWidth_lt h hδ q
  have h2 := normalCollarWidth_le (ν := ν) (δ := δ) q.1
  have h3 := hδ q.1
  have h4 : dist (q.1 : EuclideanSpace ℝ (Fin 3)) (normalCollar F C ν δ q) =
      |(q.2 : ℝ) * normalCollarWidth F C ν δ q.1| := by
    rw [normalCollar, dist_eq_norm, sub_add_cancel_left, norm_neg, norm_smul, hunit _ q.1.2.1,
      mul_one, Real.norm_eq_abs]
  have h5 := hδC q.1 _ hmem
  rw [h4] at h5
  linarith

/-- The collar is injective. -/
theorem injective_normalCollar (h : ∀ b : ↥(F \ C), ∃ r > 0, IsNormalPushBox F C ν b r)
    (hδ : ∀ b, 0 < δ b) (hunit : ∀ p ∈ F, ‖ν p‖ = 1) :
    Function.Injective (normalCollar F C ν δ) := by
  have key : ∀ q q' : ↥(F \ C) × Set.Ioo (-1 : ℝ) 1,
      normalPushRadius F C ν q'.1 ≤ normalPushRadius F C ν q.1 →
      normalCollar F C ν δ q = normalCollar F C ν δ q' → q = q' := by
    intro q q' hle heq
    set ρ := normalPushRadius F C ν q.1 with hρ
    have hρpos : 0 < ρ := normalPushRadius_pos (h q.1)
    have ht := abs_mul_normalCollarWidth_lt h hδ q
    have ht' := abs_mul_normalCollarWidth_lt h hδ q'
    have hw := normalCollarWidth_le_radius (ν := ν) (δ := δ) q.1
    have hw' := normalCollarWidth_le_radius (ν := ν) (δ := δ) q'.1
    have hd : dist (q'.1 : EuclideanSpace ℝ (Fin 3)) q.1 ≤
        |(q.2 : ℝ) * normalCollarWidth F C ν δ q.1| +
          |(q'.2 : ℝ) * normalCollarWidth F C ν δ q'.1| := by
      have e : (q'.1 : EuclideanSpace ℝ (Fin 3)) - q.1 =
          ((q.2 : ℝ) * normalCollarWidth F C ν δ q.1) • ν q.1 -
            ((q'.2 : ℝ) * normalCollarWidth F C ν δ q'.1) • ν q'.1 := by
        have : (q.1 : EuclideanSpace ℝ (Fin 3)) +
            ((q.2 : ℝ) * normalCollarWidth F C ν δ q.1) • ν q.1 =
            (q'.1 : EuclideanSpace ℝ (Fin 3)) +
              ((q'.2 : ℝ) * normalCollarWidth F C ν δ q'.1) • ν q'.1 := heq
        rw [sub_eq_sub_iff_add_eq_add, add_comm _ (q.1 : EuclideanSpace ℝ (Fin 3))]
        exact this.symm
      rw [dist_eq_norm, e]
      refine (norm_sub_le _ _).trans ?_
      rw [norm_smul, norm_smul, hunit _ q.1.2.1, hunit _ q'.1.2.1, mul_one, mul_one,
        Real.norm_eq_abs, Real.norm_eq_abs]
    set r := (max (dist (q'.1 : EuclideanSpace ℝ (Fin 3)) q.1) (ρ / 2) + ρ) / 2 with hr
    have hmax : max (dist (q'.1 : EuclideanSpace ℝ (Fin 3)) q.1) (ρ / 2) < ρ :=
      max_lt (by linarith) (by linarith)
    have hrρ : r < ρ := by rw [hr]; linarith
    have hr1 : dist (q'.1 : EuclideanSpace ℝ (Fin 3)) q.1 < r := by
      have := le_max_left (dist (q'.1 : EuclideanSpace ℝ (Fin 3)) q.1) (ρ / 2)
      rw [hr]; linarith
    have hr2 : ρ / 2 < r := by
      have := le_max_right (dist (q'.1 : EuclideanSpace ℝ (Fin 3)) q.1) (ρ / 2)
      rw [hr]; linarith
    have hbox := isNormalPushBox_of_lt_normalPushRadius (h q.1) hrρ
    have hm : (q.1, (q.2 : ℝ) * normalCollarWidth F C ν δ q.1) ∈ normalPushBox F C q.1 r :=
      ⟨by simpa using lt_trans (by positivity) hr2, by linarith⟩
    have hm' : (q'.1, (q'.2 : ℝ) * normalCollarWidth F C ν δ q'.1) ∈ normalPushBox F C q.1 r :=
      ⟨hr1, by linarith⟩
    have hinj := hbox.1 hm hm' heq
    have h1 : q.1 = q'.1 := (Prod.ext_iff.1 hinj).1
    have h2 : (q.2 : ℝ) * normalCollarWidth F C ν δ q.1 =
        (q'.2 : ℝ) * normalCollarWidth F C ν δ q'.1 := (Prod.ext_iff.1 hinj).2
    rw [← h1] at h2
    have h3 : (q.2 : ℝ) = q'.2 :=
      mul_right_cancel₀ (normalCollarWidth_pos h hδ q.1).ne' h2
    exact Prod.ext h1 (Subtype.ext h3)
  intro q q' heq
  rcases le_total (normalPushRadius F C ν q'.1) (normalPushRadius F C ν q.1) with hle | hle
  · exact key q q' hle heq
  · exact (key q' q hle heq.symm).symm

/-- The collar is continuous. -/
theorem continuous_normalCollar (h : ∀ b : ↥(F \ C), ∃ r > 0, IsNormalPushBox F C ν b r)
    (hδ : Continuous δ) (hν : Continuous ν) : Continuous (normalCollar F C ν δ) := by
  have h1 : Continuous fun q : ↥(F \ C) × Set.Ioo (-1 : ℝ) 1 =>
      (q.1 : EuclideanSpace ℝ (Fin 3)) := continuous_subtype_val.comp continuous_fst
  have h2 : Continuous fun q : ↥(F \ C) × Set.Ioo (-1 : ℝ) 1 =>
      (q.2 : ℝ) * normalCollarWidth F C ν δ q.1 :=
    (continuous_subtype_val.comp continuous_snd).mul
      ((continuous_normalCollarWidth h hδ).comp continuous_fst)
  exact h1.add (h2.smul (hν.comp h1))

/-- Rescaling the second factor of a product `X × ℝ` by a positive continuous function of the
first is a homeomorphism. -/
def fibreScale {X : Type*} [TopologicalSpace X] (w : X → ℝ) (hw : Continuous w)
    (hpos : ∀ x, 0 < w x) : X × ℝ ≃ₜ X × ℝ where
  toFun q := (q.1, q.2 * w q.1)
  invFun q := (q.1, q.2 / w q.1)
  left_inv q := by
    have := (hpos q.1).ne'
    simp [this]
  right_inv q := by
    have := (hpos q.1).ne'
    simp [this]
  continuous_toFun := continuous_fst.prodMk (continuous_snd.mul (hw.comp continuous_fst))
  continuous_invFun :=
    continuous_fst.prodMk (continuous_snd.div (hw.comp continuous_fst) fun q => (hpos q.1).ne')

/-- The collar is an open map. -/
theorem isOpenMap_normalCollar (h : ∀ b : ↥(F \ C), ∃ r > 0, IsNormalPushBox F C ν b r)
    (hδc : Continuous δ) (hδ : ∀ b, 0 < δ b) : IsOpenMap (normalCollar F C ν δ) := by
  intro O hO
  set τ := fibreScale (normalCollarWidth F C ν δ) (continuous_normalCollarWidth h hδc)
    (normalCollarWidth_pos h hδ) with hτ
  set ι : ↥(F \ C) × Set.Ioo (-1 : ℝ) 1 → ↥(F \ C) × ℝ := Prod.map id Subtype.val with hι
  have hιo : IsOpenMap ι := IsOpenMap.id.prodMap isOpen_Ioo.isOpenMap_subtype_val
  have hS : IsOpen (τ '' (ι '' O)) := τ.isOpenMap _ (hιo _ hO)
  have himg : normalCollar F C ν δ '' O = normalPush F C ν '' (τ '' (ι '' O)) := by
    rw [Set.image_image, Set.image_image]
    rfl
  rw [himg, isOpen_iff_forall_mem_open]
  rintro y ⟨p, ⟨p', ⟨q, hq, rfl⟩, rfl⟩, rfl⟩
  have hρ := normalPushRadius_pos (h q.1)
  have hbox : IsNormalPushBox F C ν q.1 (3 / 4 * normalPushRadius F C ν q.1) :=
    isNormalPushBox_of_lt_normalPushRadius (h q.1) (by linarith)
  refine ⟨normalPush F C ν ''
      (τ '' (ι '' O) ∩ normalPushBox F C q.1 (3 / 4 * normalPushRadius F C ν q.1)),
    Set.image_mono Set.inter_subset_left,
    hbox.2 _ Set.inter_subset_right (hS.inter (isOpen_normalPushBox _ _)),
    ⟨τ (ι q), ⟨⟨ι q, ⟨q, hq, rfl⟩, rfl⟩, ?_⟩, rfl⟩⟩
  have ht := abs_mul_normalCollarWidth_lt h hδ q
  have hw := normalCollarWidth_le_radius (ν := ν) (δ := δ) q.1
  refine ⟨?_, ?_⟩
  · show dist (q.1 : EuclideanSpace ℝ (Fin 3)) q.1 < _
    rw [dist_self]
    positivity
  · show |(q.2 : ℝ) * normalCollarWidth F C ν δ q.1| < _
    linarith

/-- The map `(b, s) ↦ b + s w(b) ν(b)` is an open embedding of `(F \ C) × (-1, 1)` into `ℝ³`, as
soon as the normal push is locally injective and open. -/
theorem isOpenEmbedding_normalCollar
    (h : ∀ b : ↥(F \ C), ∃ r > 0, IsNormalPushBox F C ν b r) (hδc : Continuous δ)
    (hδ : ∀ b, 0 < δ b) (hunit : ∀ p ∈ F, ‖ν p‖ = 1) (hν : Continuous ν) :
    Topology.IsOpenEmbedding (normalCollar F C ν δ) :=
  Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap (continuous_normalCollar h hδc hν)
    (injective_normalCollar h hδ hunit) (isOpenMap_normalCollar h hδc hδ)

end Collar

/-- Around every point of a smooth surface `F` in `ℝ³` off its boundary curve `C`, with a smooth
field `ν` of unit normal vectors, there is a box on which the normal push is injective and
open. -/
theorem exists_isNormalPushBox_of_surface {F C : Set (EuclideanSpace ℝ (Fin 3))}
    (hC : IsClosed C) (hint : ∀ p ∈ F \ C, IsSurfaceAt F p)
    {ν : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (hν : ContDiff ℝ ∞ ν)
    (hunit : ∀ p ∈ F, ‖ν p‖ = 1)
    (hperp : ∀ (γ : ℝ → EuclideanSpace ℝ (Fin 3)) (w : EuclideanSpace ℝ (Fin 3)),
      (∀ s, 0 ≤ s → γ s ∈ F) → HasDerivWithinAt γ w (Set.Ici 0) 0 → inner ℝ (ν (γ 0)) w = 0)
    (b : ↥(F \ C)) : ∃ r > 0, IsNormalPushBox F C ν b r :=
  exists_isNormalPushBox hC hν hperp b (hint b b.2) fun h0 => by
    have := hunit b b.2.1
    rw [h0, norm_zero] at this
    exact zero_ne_one this

variable {F C : Set (EuclideanSpace ℝ (Fin 3))}
  {ν : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}

/-- **The two-sided collar of a surface.**  Let `F` be a smooth surface in `ℝ³` with boundary
curve `C` and `ν` a smooth field of unit normal vectors of `F`.  For every bound `ε₀ > 0` there
is a continuous positive width function `ε ≤ ε₀` on `F \ C` such that
`(p, s) ↦ p + s ε(p) ν(p)` is an open embedding of `(F \ C) × (-1, 1)` into the complement of
`C`. -/
theorem exists_bicollar (hC : IsClosed C)
    (hint : ∀ p ∈ F \ C, IsSurfaceAt F p)
    (hν : ContDiff ℝ ∞ ν) (hunit : ∀ p ∈ F, ‖ν p‖ = 1)
    (ho : ∀ (γ : ℝ → EuclideanSpace ℝ (Fin 3)) (w : EuclideanSpace ℝ (Fin 3)),
      (∀ s, 0 ≤ s → γ s ∈ F) → HasDerivWithinAt γ w (Set.Ici 0) 0 → inner ℝ (ν (γ 0)) w = 0)
    {ε₀ : ℝ} (hε₀ : 0 < ε₀) :
    ∃ ε : ↥(F \ C) → ℝ, Continuous ε ∧ (∀ p, 0 < ε p ∧ ε p ≤ ε₀) ∧
      ∃ Φ : ↥(F \ C) × Set.Ioo (-1 : ℝ) 1 → ↥(Cᶜ), Topology.IsOpenEmbedding Φ ∧
        ∀ p s, ((Φ (p, s) : ↥(Cᶜ)) : EuclideanSpace ℝ (Fin 3)) =
          (p : EuclideanSpace ℝ (Fin 3)) + ((s : ℝ) * ε p) • ν p := by
  have h := fun b => exists_isNormalPushBox_of_surface hC hint hν hunit ho b
  obtain ⟨δ, hδc, hδpos, hδle, hδC⟩ : ∃ δ : ↥(F \ C) → ℝ, Continuous δ ∧ (∀ b, 0 < δ b) ∧
      (∀ b, δ b ≤ ε₀) ∧ ∀ b : ↥(F \ C), ∀ c ∈ C, δ b ≤ dist (b : EuclideanSpace ℝ (Fin 3)) c := by
    rcases C.eq_empty_or_nonempty with hCe | hCne
    · exact ⟨fun _ => ε₀, continuous_const, fun _ => hε₀, fun _ => le_rfl, fun b c hc => by
        simp [hCe] at hc⟩
    · exact ⟨fun b => min ε₀ (Metric.infDist (b : EuclideanSpace ℝ (Fin 3)) C),
        continuous_const.min ((Metric.continuous_infDist_pt C).comp continuous_subtype_val),
        fun b => lt_min hε₀ ((hC.notMem_iff_infDist_pos hCne).1 b.2.2),
        fun b => min_le_left _ _,
        fun b c hc => (min_le_right _ _).trans (Metric.infDist_le_dist_of_mem hc)⟩
  have hemb := isOpenEmbedding_normalCollar h hδc hδpos hunit hν.continuous
  refine ⟨normalCollarWidth F C ν δ, continuous_normalCollarWidth h hδc,
    fun p => ⟨normalCollarWidth_pos h hδpos p, ?_⟩,
    fun q => ⟨normalCollar F C ν δ q, normalCollar_notMem h hδpos hunit hδC q⟩, ?_,
    fun p s => rfl⟩
  · have h1 := normalCollarWidth_le (ν := ν) (δ := δ) p
    have h2 := hδle p
    have h3 := hδpos p
    linarith
  · refine ⟨hemb.isEmbedding.codRestrict Cᶜ (normalCollar_notMem h hδpos hunit hδC), ?_⟩
    have hrange : Set.range (fun q : ↥(F \ C) × Set.Ioo (-1 : ℝ) 1 =>
        (⟨normalCollar F C ν δ q, normalCollar_notMem h hδpos hunit hδC q⟩ : ↥(Cᶜ))) =
        Subtype.val ⁻¹' Set.range (normalCollar F C ν δ) := by
      ext x
      constructor
      · rintro ⟨q, rfl⟩
        exact ⟨q, rfl⟩
      · rintro ⟨q, hq⟩
        exact ⟨q, Subtype.ext hq⟩
    rw [hrange]
    exact hemb.isOpen_range.preimage continuous_subtype_val

end Knot
