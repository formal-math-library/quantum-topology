/-
Flattening charts of a surface with edge whose last coordinate is the height, at a point where
the surface is transverse to the horizontal plane.
-/
import Canon.Lemmas.Knot.SurfaceVelocity
import Canon.Lemmas.Manifold.AdaptedChart
import Canon.Lemmas.Topology.CompactComponents

/-!
# Charts adapted to a transverse level

Let `F` be a subset of `ℝ³` that is a smooth surface near its point `p`, with or without an edge
`C` through `p`, and suppose that the plane through `p` orthogonal to the first axis is
transverse to it: some velocity of `F` (resp. of the edge `C`) at `p` has non-zero first
coordinate.  Then a flattening chart at `p` can be chosen with the height `x₀ - x₀(p)` as its
last coordinate.  In such a chart the level `x₀ = x₀(p)` of `F` is a straight segment (or a
segment ending on the edge), so the level is a curve near `p`; in particular it is locally
connected, and a compact transverse level has finitely many components.

## Main statements

* `Knot.exists_mem_maximalAtlas_apply_two_eq_sub`: a chart with coordinates `c₀`, `c_j'` and the
  height, from a chart `c` whose inverse moves the height in the `j`-th direction.
* `Knot.IsSurfaceAt.exists_chart_apply_two_eq_sub`,
  `Knot.IsSurfaceWithEdgeAt.exists_chart_apply_two_eq_sub`: the adapted flattening charts.
* `Knot.exists_isOpen_isPreconnected_level_of_transverse`: a transverse level is locally
  connected.
* `Knot.finite_connectedComponents_level_of_transverse`: a compact transverse level has finitely
  many connected components.
-/

open Set
open scoped Manifold ContDiff

namespace Knot

/-- Two charts with nested domains that send the same points into a set `H` flatten the same
sets onto `H`. -/
theorem image_inter_eq_of_mem_iff {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {c φ : OpenPartialHomeomorph X Y} {S : Set X} {H : Set Y} (hsub : φ.source ⊆ c.source)
    (hmem : ∀ q ∈ φ.source, φ q ∈ H ↔ c q ∈ H) (hc : c '' (c.source ∩ S) = c.target ∩ H) :
    φ '' (φ.source ∩ S) = φ.target ∩ H := by
  apply Subset.antisymm
  · rintro _ ⟨q, ⟨hq, hqS⟩, rfl⟩
    have h1 : c q ∈ c.target ∩ H := hc ▸ mem_image_of_mem c ⟨hsub hq, hqS⟩
    exact ⟨φ.map_source hq, (hmem q hq).2 h1.2⟩
  · rintro y ⟨hy, hyH⟩
    have hq : φ.symm y ∈ φ.source := φ.map_target hy
    have h1 : c (φ.symm y) ∈ c.target ∩ H :=
      ⟨c.map_source (hsub hq), (hmem _ hq).1 (by rw [φ.right_inv hy]; exact hyH)⟩
    rw [← hc] at h1
    obtain ⟨q', ⟨hq', hq'S⟩, hqq⟩ := h1
    have : q' = φ.symm y := c.injOn hq' (hsub hq) hqq
    exact ⟨φ.symm y, ⟨hq, this ▸ hq'S⟩, φ.right_inv hy⟩

/-- A linear functional `D` on `ℝ³` that does not vanish on the `j`-th coordinate vector, `j`
one of the last two indices and `j'` the other one, completes the coordinates `x₀` and `x_j'` to
linear coordinates of `ℝ³`. -/
theorem exists_linearEquiv_coords (D : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) {j j' : Fin 3}
    (hj : j = 2 ∧ j' = 1 ∨ j = 1 ∧ j' = 2)
    (hD : D (EuclideanSpace.single j (1 : ℝ)) ≠ 0) :
    ∃ A : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] EuclideanSpace ℝ (Fin 3),
      ∀ x, A x = WithLp.toLp 2 ![x 0, x j', D x] := by
  let A₀ : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) :=
    { toFun := fun x => WithLp.toLp 2 ![x 0, x j', D x]
      map_add' := by
        intro x y; ext i; fin_cases i <;> simp
      map_smul' := by
        intro c x; ext i; fin_cases i <;> simp }
  have hinj : Function.Injective A₀ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    have h0 : x 0 = 0 := by
      simpa [A₀] using congrArg (fun y : EuclideanSpace ℝ (Fin 3) => y 0) hx
    have h1 : x j' = 0 := by
      simpa [A₀] using congrArg (fun y : EuclideanSpace ℝ (Fin 3) => y 1) hx
    have h2 : D x = 0 := by
      simpa [A₀] using congrArg (fun y : EuclideanSpace ℝ (Fin 3) => y 2) hx
    have hx' : x = x j • EuclideanSpace.single j (1 : ℝ) := by
      rcases hj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · ext i; fin_cases i <;> simp [h0, h1]
      · ext i; fin_cases i <;> simp [h0, h1]
    rw [hx', map_smul, smul_eq_mul] at h2
    have hxj : x j = 0 := (mul_eq_zero.1 h2).resolve_right hD
    rw [hx', hxj, zero_smul]
  exact ⟨(LinearEquiv.ofInjectiveEndo A₀ hinj).toContinuousLinearEquiv, fun x => rfl⟩

/-- **A chart whose last coordinate is the height.**  Let `c` be a chart of the smooth structure
of `ℝ³` at `p` and `j` one of the last two indices, `j'` the other one.  If the first coordinate
of `c⁻¹` is not stationary at `c p` in the direction of the `j`-th coordinate vector, then some
chart at `p`, defined inside the domain of `c`, has the coordinates `c₀`, `c_j'` and
`x₀ - x₀(p)`. -/
theorem exists_mem_maximalAtlas_apply_two_eq_sub
    {c : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))}
    (hc : c ∈ IsManifold.maximalAtlas (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3)))
    {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ c.source) {j j' : Fin 3}
    (hj : j = 2 ∧ j' = 1 ∨ j = 1 ∧ j' = 2)
    (hne : fderiv ℝ c.symm (c p) (EuclideanSpace.single j (1 : ℝ)) 0 ≠ 0) :
    ∃ φ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3)), p ∈ φ.source ∧
      φ.source ⊆ c.source ∧
      ∀ q ∈ φ.source, φ q 0 = c q 0 ∧ φ q 1 = c q j' ∧ φ q 2 = q 0 - p 0 := by
  have ha : c p ∈ c.target := c.map_source hp
  have hsymm : ContDiffOn ℝ ∞ c.symm c.target :=
    contMDiffOn_iff_contDiffOn.1 (contMDiffOn_symm_of_mem_maximalAtlas hc)
  have hP : ∀ i : Fin 3, ContDiff ℝ ∞ (fun y : EuclideanSpace ℝ (Fin 3) => y i) := fun i =>
    (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff
  have hP' : ∀ (i : Fin 3) (x : EuclideanSpace ℝ (Fin 3)),
      HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) => y i)
        (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) x := fun i x =>
    (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt
  let D : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ :=
    (EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).comp (fderiv ℝ c.symm (c p))
  obtain ⟨A, hA⟩ := exists_linearEquiv_coords D hj hne
  let G : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
    fun y => WithLp.toLp 2 ![y 0, y j', c.symm y 0 - p 0]
  have hG : ContDiffOn ℝ ∞ G c.target := by
    rw [contDiffOn_euclidean]
    intro i
    fin_cases i
    · simpa [G] using (hP 0).contDiffOn (s := c.target)
    · simpa [G] using (hP j').contDiffOn (s := c.target)
    · have h1 : ContDiffOn ℝ ∞ (fun y => c.symm y 0) c.target :=
        (hP 0).comp_contDiffOn hsymm
      simpa [G] using h1.sub contDiffOn_const
  have hGA : HasFDerivAt G
      (A : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) (c p) := by
    rw [← hasFDerivWithinAt_univ, hasFDerivWithinAt_euclidean]
    intro i
    rw [hasFDerivWithinAt_univ]
    fin_cases i
    · have : (EuclideanSpace.proj (0 : Fin 3)).comp
          (A : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) =
          (EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) := by
        ext x; simp [hA]
      simpa [G, this] using hP' 0 (c p)
    · have : (EuclideanSpace.proj (1 : Fin 3)).comp
          (A : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) =
          (EuclideanSpace.proj j' : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) := by
        ext x; simp [hA]
      simpa [G, this] using hP' j' (c p)
    · have : (EuclideanSpace.proj (2 : Fin 3)).comp
          (A : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) = D := by
        ext x; simp [hA]
      have h1 : HasFDerivAt (fun y => c.symm y 0) D (c p) :=
        (hP' 0 _).comp (c p) (differentiableAt_chart_symm hc ha).hasFDerivAt
      simpa [G, this] using h1.sub_const (p 0)
  obtain ⟨φ, hφ, haφ, hφG⟩ :=
    Manifold.exists_mem_maximalAtlas_comp hc c.open_target Subset.rfl ha hG hGA
  rw [c.left_inv hp] at haφ
  refine ⟨φ, hφ, haφ, fun q hq => (hφG q hq).1, fun q hq => ?_⟩
  obtain ⟨h1, -, h3⟩ := hφG q hq
  refine ⟨by simp [h3, G], by simp [h3, G], ?_⟩
  simp [h3, G, c.left_inv h1]

/-- **A flattening chart whose last coordinate is the height.**  Let `F` be a smooth surface
without boundary near `p` and let some velocity of `F` at `p` have non-zero first coordinate.
Then some chart at `p` flattens `F` onto the plane `y₀ = 0` and has `x₀ - x₀(p)` as its last
coordinate. -/
theorem IsSurfaceAt.exists_chart_apply_two_eq_sub {F : Set (EuclideanSpace ℝ (Fin 3))}
    {p : EuclideanSpace ℝ (Fin 3)} (hF : IsSurfaceAt F p)
    (ht : ∃ w, IsVelocityIn F p w ∧ w 0 ≠ 0) :
    ∃ φ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3)), p ∈ φ.source ∧
      φ '' (φ.source ∩ F) = φ.target ∩ {y : EuclideanSpace ℝ (Fin 3) | y 0 = 0} ∧
      ∀ q ∈ φ.source, φ q 2 = q 0 - p 0 := by
  obtain ⟨c, hc, hpc, hcF⟩ := hF
  obtain ⟨w, hw, hw0⟩ := ht
  have hu0 : fderiv ℝ c p w 0 = 0 :=
    hw.fderiv_chart_apply_eq_zero hc hcF (fun y hy => hy) hpc
  -- the velocity is a combination of the images of the last two coordinate vectors
  have hw' : w 0 = fderiv ℝ c p w 1 *
        fderiv ℝ c.symm (c p) (EuclideanSpace.single 1 (1 : ℝ)) 0 +
      fderiv ℝ c p w 2 * fderiv ℝ c.symm (c p) (EuclideanSpace.single 2 (1 : ℝ)) 0 := by
    have h1 := congrArg (fun z : EuclideanSpace ℝ (Fin 3) => z 0) (eq_fderiv_symm_sum hc hpc w)
    simpa [hu0] using h1
  obtain ⟨j, j', hj, hne⟩ : ∃ j j' : Fin 3, (j = 2 ∧ j' = 1 ∨ j = 1 ∧ j' = 2) ∧
      fderiv ℝ c.symm (c p) (EuclideanSpace.single j (1 : ℝ)) 0 ≠ 0 := by
    by_cases h2 : fderiv ℝ c.symm (c p) (EuclideanSpace.single 2 (1 : ℝ)) 0 = 0
    · refine ⟨1, 2, Or.inr ⟨rfl, rfl⟩, fun h1 => hw0 ?_⟩
      rw [hw', h1, h2, mul_zero, mul_zero, add_zero]
    · exact ⟨2, 1, Or.inl ⟨rfl, rfl⟩, h2⟩
  obtain ⟨φ, hφ, hpφ, hsub, hφc⟩ := exists_mem_maximalAtlas_apply_two_eq_sub hc hpc hj hne
  refine ⟨φ, hφ, hpφ, image_inter_eq_of_mem_iff hsub (fun q hq => ?_) hcF,
    fun q hq => (hφc q hq).2.2⟩
  simp only [mem_ofPred_eq, (hφc q hq).1]

/-- **A flattening chart at an edge point whose last coordinate is the height.**  Let `F` be a
smooth surface with boundary curve `C` near `p` and let some velocity of `C` at `p` have non-zero
first coordinate.  Then some chart at `p` flattens `F` onto the half-plane `y₀ = 0`, `y₁ ≥ 0` and
`C` onto its edge, and has `x₀ - x₀(p)` as its last coordinate. -/
theorem IsSurfaceWithEdgeAt.exists_chart_apply_two_eq_sub
    {F C : Set (EuclideanSpace ℝ (Fin 3))} {p : EuclideanSpace ℝ (Fin 3)}
    (hF : IsSurfaceWithEdgeAt F C p) (ht : ∃ w, IsVelocityIn C p w ∧ w 0 ≠ 0) :
    ∃ φ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3)), p ∈ φ.source ∧
      φ '' (φ.source ∩ F) = φ.target ∩ {y : EuclideanSpace ℝ (Fin 3) | y 0 = 0 ∧ 0 ≤ y 1} ∧
      φ '' (φ.source ∩ C) = φ.target ∩ {y : EuclideanSpace ℝ (Fin 3) | y 0 = 0 ∧ y 1 = 0} ∧
      ∀ q ∈ φ.source, φ q 2 = q 0 - p 0 := by
  obtain ⟨c, hc, hpc, hcF, hcC⟩ := hF
  obtain ⟨w, hw, hw0⟩ := ht
  have hu0 : fderiv ℝ c p w 0 = 0 :=
    hw.fderiv_chart_apply_eq_zero hc hcC (fun y hy => hy.1) hpc
  have hu1 : fderiv ℝ c p w 1 = 0 :=
    hw.fderiv_chart_apply_eq_zero hc hcC (fun y hy => hy.2) hpc
  have hw' : w 0 = fderiv ℝ c p w 2 *
      fderiv ℝ c.symm (c p) (EuclideanSpace.single 2 (1 : ℝ)) 0 := by
    have h1 := congrArg (fun z : EuclideanSpace ℝ (Fin 3) => z 0) (eq_fderiv_symm_sum hc hpc w)
    simpa [hu0, hu1] using h1
  have hne : fderiv ℝ c.symm (c p) (EuclideanSpace.single 2 (1 : ℝ)) 0 ≠ 0 := fun h =>
    hw0 (by rw [hw', h, mul_zero])
  obtain ⟨φ, hφ, hpφ, hsub, hφc⟩ :=
    exists_mem_maximalAtlas_apply_two_eq_sub hc hpc (Or.inl ⟨rfl, rfl⟩) hne
  refine ⟨φ, hφ, hpφ, image_inter_eq_of_mem_iff hsub (fun q hq => ?_) hcF,
    image_inter_eq_of_mem_iff hsub (fun q hq => ?_) hcC, fun q hq => (hφc q hq).2.2⟩
  · simp only [mem_ofPred_eq, (hφc q hq).1, (hφc q hq).2.1]
  · simp only [mem_ofPred_eq, (hφc q hq).1, (hφc q hq).2.1]

/-- **A level of the height is locally connected where a chart with the height as a coordinate
flattens the set onto a convex set.**  Let the chart `φ` at `p` carry the part of `S` in its
domain onto the part of a convex set `H` in its range, and let its last coordinate be
`x₀ - x₀(p)`.  Then the part of `S` on the level of `p` in some neighbourhood of `p` is
preconnected. -/
theorem exists_isOpen_isPreconnected_level_inter
    {φ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))}
    {S H : Set (EuclideanSpace ℝ (Fin 3))} {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ φ.source)
    (hS : φ '' (φ.source ∩ S) = φ.target ∩ H) (hH : Convex ℝ H)
    (h2 : ∀ q ∈ φ.source, φ q 2 = q 0 - p 0) :
    ∃ U : Set (EuclideanSpace ℝ (Fin 3)), IsOpen U ∧ p ∈ U ∧
      IsPreconnected (S ∩ {q : EuclideanSpace ℝ (Fin 3) | q 0 = p 0} ∩ U) := by
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.1 φ.open_target (φ p) (φ.map_source hp)
  refine ⟨φ.source ∩ φ ⁻¹' Metric.ball (φ p) ρ, φ.isOpen_inter_preimage Metric.isOpen_ball,
    ⟨hp, mem_preimage.2 (Metric.mem_ball_self hρ)⟩, ?_⟩
  have hconv : Convex ℝ (Metric.ball (φ p) ρ ∩ H ∩
      {y : EuclideanSpace ℝ (Fin 3) | y 2 = 0}) := by
    refine ((convex_ball _ _).inter hH).inter ?_
    intro x hx y hy a b _ _ _
    simp only [mem_ofPred_eq] at hx hy ⊢
    simp [hx, hy]
  have himg : S ∩ {q : EuclideanSpace ℝ (Fin 3) | q 0 = p 0} ∩
      (φ.source ∩ φ ⁻¹' Metric.ball (φ p) ρ) = φ.symm ''
        (Metric.ball (φ p) ρ ∩ H ∩ {y : EuclideanSpace ℝ (Fin 3) | y 2 = 0}) := by
    apply Subset.antisymm
    · rintro q ⟨⟨hqS, hq0⟩, hqφ, hqB⟩
      have hqH : φ q ∈ φ.target ∩ H := hS ▸ mem_image_of_mem φ ⟨hqφ, hqS⟩
      refine ⟨φ q, ⟨⟨hqB, hqH.2⟩, ?_⟩, φ.left_inv hqφ⟩
      simp only [mem_ofPred_eq] at hq0 ⊢
      rw [h2 q hqφ, hq0, sub_self]
    · rintro _ ⟨y, ⟨⟨hyB, hyH⟩, hy2⟩, rfl⟩
      have hy : y ∈ φ.target ∩ H := ⟨hball hyB, hyH⟩
      rw [← hS] at hy
      obtain ⟨q, ⟨hqφ, hqS⟩, rfl⟩ := hy
      rw [φ.left_inv hqφ]
      refine ⟨⟨hqS, ?_⟩, hqφ, hyB⟩
      simp only [mem_ofPred_eq] at hy2 ⊢
      rw [h2 q hqφ] at hy2
      linarith
  rw [himg]
  exact hconv.isPreconnected.image _
    (φ.continuousOn_symm.mono fun y hy => hball hy.1.1)

/-- **A transverse level is locally connected.**  Let `p` be a point of `F` near which `F` is a
smooth surface, with or without the edge `C` through `p`, and let some velocity of `F` (off the
edge) or of `C` (on the edge) at `p` have non-zero first coordinate.  Then the part of `F` on the
level of `p` in some neighbourhood of `p` is preconnected. -/
theorem exists_isOpen_isPreconnected_level_of_transverse
    {F C : Set (EuclideanSpace ℝ (Fin 3))} {p : EuclideanSpace ℝ (Fin 3)}
    (h1 : p ∉ C → IsSurfaceAt F p) (h2 : p ∈ C → IsSurfaceWithEdgeAt F C p)
    (hF : p ∉ C → ∃ w, IsVelocityIn F p w ∧ w 0 ≠ 0)
    (hC : p ∈ C → ∃ w, IsVelocityIn C p w ∧ w 0 ≠ 0) :
    ∃ U : Set (EuclideanSpace ℝ (Fin 3)), IsOpen U ∧ p ∈ U ∧
      IsPreconnected (F ∩ {q : EuclideanSpace ℝ (Fin 3) | q 0 = p 0} ∩ U) := by
  by_cases hpC : p ∈ C
  · obtain ⟨φ, -, hpφ, hφF, -, hφ2⟩ := (h2 hpC).exists_chart_apply_two_eq_sub (hC hpC)
    refine exists_isOpen_isPreconnected_level_inter hpφ hφF ?_ hφ2
    intro x hx y hy a b ha hb hab
    simp only [mem_ofPred_eq] at hx hy ⊢
    refine ⟨by simp [hx.1, hy.1], ?_⟩
    simpa using add_nonneg (mul_nonneg ha hx.2) (mul_nonneg hb hy.2)
  · obtain ⟨φ, -, hpφ, hφF, hφ2⟩ := (h1 hpC).exists_chart_apply_two_eq_sub (hF hpC)
    refine exists_isOpen_isPreconnected_level_inter hpφ hφF ?_ hφ2
    intro x hx y hy a b _ _ _
    simp only [mem_ofPred_eq] at hx hy ⊢
    simp [hx, hy]

/-- The points of a compact transverse level have neighbourhoods in which the level is
preconnected; this is the hypothesis of the finiteness statements for compact sets. -/
theorem forall_exists_isOpen_isPreconnected_level {F C : Set (EuclideanSpace ℝ (Fin 3))} {a : ℝ}
    (h1 : ∀ p ∈ F \ C, p 0 = a → IsSurfaceAt F p)
    (h2 : ∀ p ∈ C, p 0 = a → IsSurfaceWithEdgeAt F C p)
    (hF : ∀ p ∈ F \ C, p 0 = a → ∃ w, IsVelocityIn F p w ∧ w 0 ≠ 0)
    (hC : ∀ p ∈ C, p 0 = a → ∃ w, IsVelocityIn C p w ∧ w 0 ≠ 0) :
    ∀ p ∈ F ∩ {p : EuclideanSpace ℝ (Fin 3) | p 0 = a}, ∃ U : Set (EuclideanSpace ℝ (Fin 3)),
      IsOpen U ∧ p ∈ U ∧
        IsPreconnected (F ∩ {p : EuclideanSpace ℝ (Fin 3) | p 0 = a} ∩ U) := by
  rintro p ⟨hpF, hpa⟩
  simp only [mem_ofPred_eq] at hpa
  subst hpa
  exact exists_isOpen_isPreconnected_level_of_transverse (fun hpC => h1 p ⟨hpF, hpC⟩ rfl)
    (fun hpC => h2 p hpC rfl) (fun hpC => hF p ⟨hpF, hpC⟩ rfl) (fun hpC => hC p hpC rfl)

/-- **A compact transverse level has finitely many components.**  Let the part of `F` on the
plane `x = a` be compact, let `F` be a smooth surface with boundary curve `C` near the points of
that plane, and let the plane be transverse to the surface and to the curve: at every point of
the level some velocity of `F` (off the curve), resp. of `C`, has non-zero first coordinate.
Then the level `F ∩ {x = a}` has finitely many connected components. -/
theorem finite_connectedComponents_level_of_transverse
    {F C : Set (EuclideanSpace ℝ (Fin 3))} {a : ℝ}
    (hFc : IsCompact (F ∩ {p : EuclideanSpace ℝ (Fin 3) | p 0 = a}))
    (h1 : ∀ p ∈ F \ C, p 0 = a → IsSurfaceAt F p)
    (h2 : ∀ p ∈ C, p 0 = a → IsSurfaceWithEdgeAt F C p)
    (hF : ∀ p ∈ F \ C, p 0 = a → ∃ w, IsVelocityIn F p w ∧ w 0 ≠ 0)
    (hC : ∀ p ∈ C, p 0 = a → ∃ w, IsVelocityIn C p w ∧ w 0 ≠ 0) :
    Finite (ConnectedComponents ↥(F ∩ {p : EuclideanSpace ℝ (Fin 3) | p 0 = a})) :=
  hFc.finite_connectedComponents_of_forall_exists_isPreconnected
    (forall_exists_isOpen_isPreconnected_level h1 h2 hF hC)

end Knot
