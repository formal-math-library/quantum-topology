/-
The strips of a resolution over the origin.
-/
import Canon.Lemmas.FurtherProofs.SeidelSmith.Signs.CrossedCount
import Canon.Lemmas.FurtherProofs.SeidelSmith.Suspension.StraightProduct
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.DiscValues
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Planes.Degrees
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Planes.Discs
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Planes.Embedding
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Planes.VertexSections

/-!
# The strips of a resolution over the origin

Near the origin of the planes a resolution is the product of its part `K` with the lines `x = y`.
The lines `x + y = 0` meet it there only.  Consider the strips between their product with a
submanifold `T` and the resolution.  The coordinates of a strip in the planes are holomorphic
functions between such a line and two quadrants, so they are zero.  Hence the strips are those
between `T` and `K`; they are regular if these are, and they have the same signs.

## Main definitions

* `SymplecticKhovanov.diagonal N`: the product of the lines `x = y`.

## Main results

* `SymplecticKhovanov.IsResolution.isStraightPair`: the pair is straight.
* `SymplecticKhovanov.IsTrace.isCrossedSection`: the manifold over the origin is a crossed
  section.
* `SymplecticKhovanov.IsTrace.exists_isDiscBetween`: the discs lie over the origin.
* `SymplecticKhovanov.IsTrace.isRegularFor`: they are regular.
* `SymplecticKhovanov.IsTrace.exists_signedCohomology_equiv`: the cohomology with signs.
-/

open Set Metric HeegaardFloer EmbeddedKahler SeidelSmith FarFloer.Signs FloerAnalysis Function
open scoped Manifold ContDiff Topology

noncomputable section

namespace SymplecticKhovanov

attribute [local instance] SeidelSmith.instChartedSpaceJoined SeidelSmith.instIsManifoldJoined

/-- The product of `N` lines `x = y`. -/
def diagonal (N : ℕ) : Set (Fin N → ℂ) := {ζ | ∀ k, (ζ k).re = (ζ k).im}

section Product

variable {d N : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {K : Set E}
  {L : (Fin N → Bool) → Set E} {V : Set (PlaneSpace E N)} {r : ℝ}

/-- The part over the origin is compact. -/
theorem IsTrace.isCompact [FiniteDimensional ℂ E] (h : IsTrace d K L V r) : IsCompact K := by
  have := FiniteDimensional.proper ℂ E
  have h0 : K = (fun y => planePoint y (0 : Fin N → ℂ)) ⁻¹' V :=
    ext fun y => (h.mem_zero_iff y).symm
  refine isCompact_of_isClosed_isBounded ?_ (h.isBounded.subset fun y hy =>
    ⟨_, (h.mem_zero_iff y).2 hy, rfl⟩)
  rw [h0]
  exact h.isClosed.preimage (by unfold planePoint; fun_prop)

end Product

/-! ### Lines in the planes -/

variable {d N : ℕ}

/-- Only zero lies on the lines `x + y = 0` and in the quadrants `0 ≤ xy`. -/
theorem eq_zero_of_mem_antidiagonal {ζ : Fin N → ℂ} (h : ζ ∈ antidiagonal N)
    (h' : ∀ k, 0 ≤ (ζ k).re * (ζ k).im) : ζ = 0 := by
  funext k
  have h₁ : (ζ k).im = -(ζ k).re := by linarith [h k]
  have h₂ := h' k
  rw [h₁] at h₂
  have h₃ : (ζ k).re = 0 := by nlinarith [sq_nonneg (ζ k).re]
  exact Complex.ext h₃ (by rw [h₁, h₃]; simp)

/-- The lines `x + y = 0` and `x = y` are straight. -/
theorem isStraightPair_antidiagonal :
    IsStraightPair (d := N) (antidiagonal N) (diagonal N) := by
  let A (c : ℂ) (hc : c ≠ 0) : (Fin N → ℂ) ≃ₜ (Fin N → ℂ) := Homeomorph.smulOfNeZero c hc
  have h0 (c : ℂ) (hc : c ≠ 0) : (A c hc).toOpenPartialHomeomorph ∈
      IsManifold.maximalAtlas 𝓘(ℝ, Fin N → ℂ) (∞ : ℕ∞ω) (Fin N → ℂ) := by
    have h : ∀ c : ℂ, ContMDiff 𝓘(ℝ, Fin N → ℂ) 𝓘(ℝ, Fin N → ℂ) ∞ fun z : Fin N → ℂ => c • z :=
      fun c => (contDiff_const_smul c).contMDiff
    exact OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn _ (h _).contMDiffOn
      (h _).contMDiffOn
  have h1 : (1 + Complex.I : ℂ) ≠ 0 := fun h => by simpa using congrArg Complex.re h
  have h2 : (1 - Complex.I : ℂ) ≠ 0 := fun h => by simpa using congrArg Complex.re h
  have e1 (z : Fin N → ℂ) : z ∈ antidiagonal N ↔ (1 + Complex.I) • z ∈ realVectors N :=
    forall_congr' fun k => by simp [add_comm]
  have e2 (z : Fin N → ℂ) : z ∈ diagonal N ↔ (1 - Complex.I) • z ∈ realVectors N :=
    forall_congr' fun k => by simp [neg_add_eq_zero, add_comm (z k).im]
  refine ⟨fun z _ => ⟨_, h0 _ h1, mem_univ z, fun w _ => e1 w⟩,
    fun z _ => ⟨_, h0 _ h2, mem_univ z, fun w _ => e2 w⟩,
    fun z hz => ⟨_, h0 _ h1, mem_univ z, ?_, fun w _ => ⟨e1 w, ?_⟩⟩⟩
  · have := eq_zero_of_mem_antidiagonal hz.1 fun k => by
      rw [hz.2 k]
      exact mul_self_nonneg _
    exact (congrArg ((1 + Complex.I) • ·) this).trans (smul_zero _)
  · refine forall_congr' fun k => ?_
    change _ ↔ (Complex.I * ((1 + Complex.I) * w k)).im = 0
    simp [sub_eq_zero]

variable (N) in
/-- The multiplication by `1 + i`, which carries the real vectors to the lines `x = y`. -/
def diagonalMap : (Fin N → ℂ) →L[ℝ] (Fin N → ℂ) :=
  ((1 + Complex.I) • ContinuousLinearMap.id ℂ (Fin N → ℂ)).restrictScalars ℝ

/-- The multiplication at a vector. -/
theorem diagonalMap_apply (w : Fin N → ℂ) : diagonalMap N w = (1 + Complex.I) • w := rfl

/-- The multiplication is invertible. -/
theorem isUnit_diagonalMap : IsUnit (diagonalMap N) := by
  have h1 : (1 + Complex.I : ℂ) ≠ 0 := fun h => by simpa using congrArg Complex.re h
  refine ContinuousLinearMap.isUnit_iff_bijective.2 ⟨smul_right_injective _ h1, fun w => ?_⟩
  exact ⟨(1 + Complex.I)⁻¹ • w, smul_inv_smul₀ h1 w⟩

/-- The real vectors go to the lines `x = y`. -/
theorem image_diagonalMap : diagonalMap N '' realVectors N = diagonal N := by
  ext ζ
  constructor
  · rintro ⟨w, hw, rfl⟩ k
    simp [diagonalMap_apply, hw k]
  · refine fun hζ => ⟨fun k => (ζ k).re, fun k => Complex.ofReal_im _, funext fun k => ?_⟩
    exact Complex.ext (by simp [diagonalMap_apply]) (by simpa [diagonalMap_apply] using hζ k)

/-- The real vectors, turned, go to the lines `x + y = 0`. -/
theorem image_diagonalMap_endRotation : diagonalMap N ''
    (TR.endRotation (fun _ => -(Real.pi / 2)) 1 '' realVectors N) = antidiagonal N := by
  rw [image_endRotation_corner]
  ext ζ
  constructor
  · rintro ⟨w, hw, rfl⟩ k
    have h := hw k
    simp only [Pi.smul_apply, smul_eq_mul, Complex.mul_im, Complex.I_re, zero_mul, Complex.I_im,
      one_mul, zero_add] at h
    simp [diagonalMap_apply, h]
  · refine fun hζ => ⟨fun k => (ζ k).im * Complex.I, fun k => by simp, funext fun k => ?_⟩
    exact Complex.ext (by simpa [diagonalMap_apply] using (eq_neg_of_add_eq_zero_left (hζ k)).symm)
      (by simp [diagonalMap_apply])

/-- The tangent vectors of the lines `x = y`. -/
theorem tangentVectors_diagonal :
    tangentVectors (d := N) (diagonal N) (0 : Fin N → ℂ) = diagonal N :=
  tangentVectors_subspace
    { carrier := diagonal N
      add_mem' {v w} hv hw k := congrArg₂ (· + ·) (hv k) (hw k)
      zero_mem' k := rfl
      smul_mem' c v hv k := by simp [hv k] } fun k => rfl

/-! ### The pair over the origin -/

section Pair

variable {M : Type} [TopologicalSpace M] {E : Type} [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] {ι : M → E} {η : E → E [⋀^Fin d]→ₗ[ℂ] ℂ} {K T : Set E} {a : E → ℝ}
  {L : (Fin N → Bool) → Set E} {b : (Fin N → Bool) → E → ℝ} {V : Set (PlaneSpace E N)}
  {θ : PlaneSpace E N → ℝ} {r s : ℝ}

/-- Near the origin of the planes a resolution is, in the manifold, a product with the diagonals. -/
theorem IsTrace.eventually_mem_iff (h : IsTrace d K L V r) (hsc : 0 < s)
    (m : M) : ∀ᶠ p in 𝓝 (m, (0 : Fin N → ℂ)),
      p ∈ planesEmbedding s N ι ⁻¹' V ↔ p ∈ (ι ⁻¹' K) ×ˢ diagonal N := by
  obtain ⟨ρ, hρ, hd⟩ := h.exists_mem_iff
  have h1 : ∀ᶠ ζ in 𝓝 (0 : Fin N → ℂ), ‖s • ζ‖ < ρ :=
    (continuous_const_smul s).norm.continuousAt.eventually_lt continuousAt_const (by simpa using hρ)
  have h2 : ∀ ζ : Fin N → ℂ, s • ζ ∈ diagonal N ↔ ζ ∈ diagonal N := fun ζ =>
    forall_congr' fun k => by simp [hsc.ne']
  filter_upwards [continuous_snd.continuousAt.eventually h1] with p hp
  exact (hd (ι p.1) (s • p.2) fun k => (norm_le_pi_norm _ k).trans hp.le).trans
    (and_congr_right fun _ => h2 p.2)

omit [TopologicalSpace M] in
/-- A resolution lies over the first and the third quadrant of each plane. -/
theorem IsTrace.mul_nonneg (h : IsTrace d K L V r) (hsc : 0 < s)
    {p : M × (Fin N → ℂ)} (hp : p ∈ planesEmbedding s N ι ⁻¹' V) (k : Fin N) :
    0 ≤ (p.2 k).re * (p.2 k).im := by
  have h1 : 0 ≤ (s * (p.2 k).re) * (s * (p.2 k).im) := by
    simpa [planesEmbedding, planePoint] using h.mem_quadrants _ hp k
  refine nonneg_of_mul_nonneg_right (?_ : 0 ≤ s * s * ((p.2 k).re * (p.2 k).im)) (mul_pos hsc hsc)
  linarith [h1]

omit [TopologicalSpace M] in
/-- The lines `x + y = 0` meet a resolution over the origin only. -/
theorem IsTrace.snd_eq_zero (h : IsTrace d K L V r) (hsc : 0 < s)
    {A : Set M} {p : M × (Fin N → ℂ)}
    (hp : p ∈ (A ×ˢ antidiagonal N) ∩ planesEmbedding s N ι ⁻¹' V) : p.2 = 0 :=
  eq_zero_of_mem_antidiagonal hp.1.2 fun k => h.mul_nonneg hsc hp.2 k

omit [TopologicalSpace M] in
/-- Over the origin the resolution is `K`. -/
theorem IsTrace.mem_preimage_iff (h : IsTrace d K L V r) {m : M} :
    (m, (0 : Fin N → ℂ)) ∈ planesEmbedding s N ι ⁻¹' V ↔ m ∈ ι ⁻¹' K := by
  rw [mem_preimage, planesEmbedding, smul_zero]
  exact h.mem_zero_iff (ι m)

omit [TopologicalSpace M] in
/-- The common points are those over the origin. -/
theorem IsTrace.exists_eq (h : IsTrace d K L V r) (hsc : 0 < s)
    {A : Set M} {p : M × (Fin N → ℂ)}
    (hp : p ∈ (A ×ˢ antidiagonal N) ∩ planesEmbedding s N ι ⁻¹' V) :
    ∃ m ∈ A ∩ ι ⁻¹' K, (m, 0) = p := by
  have h1 : (p.1, 0) = p := Prod.ext rfl (h.snd_eq_zero hsc hp).symm
  exact ⟨p.1, ⟨hp.1.1, h.mem_preimage_iff.1 (h1.symm ▸ hp.2)⟩, h1⟩

variable [ChartedSpace (Fin d → ℂ) M] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ M] [FiniteDimensional ℂ E]

/-- **Over the origin the pair is straight**: a product with two lines in each plane. -/
theorem IsResolution.isStraightPair (h : IsResolution (range ι) η K a L b V θ r)
    (hsc : 0 < s)
    (hι : IsKahlerEmbedding (d := d) ι) (hs : IsStraightPair (d := d) (ι ⁻¹' T) (ι ⁻¹' K)) :
    IsStraightPair (d := d + N) ((ι ⁻¹' T) ×ˢ antidiagonal N) (planesEmbedding s N ι ⁻¹' V) := by
  have hp := hs.prod (isStraightPair_antidiagonal (N := N))
  refine ⟨hp.flattened_fst, ?_, ?_⟩
  · have := FiniteDimensional.complexToReal (PlaneSpace E N)
    exact (isStraightPair_preimage (isKahlerEmbedding_planesEmbedding hsc hι)
      h.isGradedLagrangian.2.1 (L₁ := ∅) (fun _ hy => hy.elim) (by
        rw [range_planesEmbedding hsc.ne']
        exact h.isGradedLagrangian.1) (empty_subset _) fun _ hy => hy.2.elim).flattened_fst
  · rintro ⟨m, ζ⟩ hm
    obtain rfl : ζ = 0 := h.snd_eq_zero hsc hm
    obtain ⟨U, hU, hUo, hmU⟩ := _root_.eventually_nhds_iff.1 (h.eventually_mem_iff hsc m)
    obtain ⟨c, hc, hmc, hc0, hcT⟩ := hp.exists_chart (m, 0) ⟨hm.1, (hU _ hmU).1 hm.2⟩
    refine ⟨c.restr U, restr_mem_maximalAtlas (contDiffGroupoid ∞ 𝓘(ℝ, Fin (d + N) → ℂ)) hc hUo,
      ?_, hc0, fun z hz => ?_⟩
    · rw [OpenPartialHomeomorph.restr_source, hUo.interior_eq]
      exact ⟨hmc, hmU⟩
    · rw [OpenPartialHomeomorph.restr_source, hUo.interior_eq] at hz
      exact ⟨(hcT z hz.1).1, (hU z hz.2).trans (hcT z hz.1).2⟩

/-! ### The crossed section -/

omit [FiniteDimensional ℂ E] in
/-- **The manifold over the origin is a crossed section.** -/
theorem IsTrace.isCrossedSection (h : IsTrace d K L V r) (hsc : 0 < s)
    (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) M) :
    IsCrossedSection (joinSplitting d N) (fun _ => -(Real.pi / 2)) (fibreInclusion 0)
      (fun _ => (joinSplitting d N).inr.comp (diagonalMap N)) J (withPlanes N J) (ι ⁻¹' T)
      (ι ⁻¹' K) ((ι ⁻¹' T) ×ˢ antidiagonal N) (planesEmbedding s N ι ⁻¹' V) := by
  have h₁ : MapsTo (fibreInclusion (0 : Fin N → ℂ)) (ι ⁻¹' T) ((ι ⁻¹' T) ×ˢ antidiagonal N) :=
    fun m hm => ⟨hm, fun k => add_zero _⟩
  have h₂ : MapsTo (fibreInclusion (0 : Fin N → ℂ)) (ι ⁻¹' K) (planesEmbedding s N ι ⁻¹' V) :=
    fun m hm => h.mem_preimage_iff.2 hm
  have h₃ (w : Fin N → ℂ) : diagonalMap N (Complex.I • w) = Complex.I • diagonalMap N w :=
    smul_comm (1 + Complex.I) Complex.I w
  have h₄ (s : ℝ) (_ : s ∈ Icc (0 : ℝ) 1) (m : M) : withPlanes N J s (m, 0) =
      (blockMap (joinSplitting d N) (J s m) (Gauge.mulI N) :
        (Fin (d + N) → ℂ) →L[ℝ] Fin (d + N) → ℂ) := prodPath_apply _ _ _ _
  have h₅ (m : M) (_ : m ∈ ι ⁻¹' T) : tangentVectors (d := d + N) ((ι ⁻¹' T) ×ˢ antidiagonal N)
      (m, 0) = joinEquiv d N '' (tangentVectors (ι ⁻¹' T) m ×ˢ (diagonalMap N ''
        (TR.endRotation (fun _ => -(Real.pi / 2)) 1 '' realVectors N))) := by
    rw [tangentVectors_prod, image_diagonalMap_endRotation,
      tangentVectors_antidiagonal fun k => by simp]
  have h₆ (m : M) (_ : m ∈ ι ⁻¹' K) : tangentVectors (d := d + N) (planesEmbedding s N ι ⁻¹' V)
      (m, 0) = joinEquiv d N '' (tangentVectors (ι ⁻¹' K) m ×ˢ (diagonalMap N ''
        realVectors N)) := by
    rw [tangentVectors_congr (h.eventually_mem_iff hsc m), tangentVectors_prod, image_diagonalMap,
      tangentVectors_diagonal]
  exact isCrossedSection_fibreInclusion (isGeneric_corner N) isUnit_diagonalMap h₃ h₄ h₁ h₂ h₅ h₆

/-! ### The discs -/

omit [FiniteDimensional ℂ E]

variable {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) M}

/-- The products of structures with the planes are sheared. -/
theorem isSheared_withPlanes (hJ : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) J)
    (O : Set (M × (Fin N → ℂ))) : IsSheared (fun _ => J) O (withPlanes N J) := by
  have h (t : ℝ) (p : M × (Fin N → ℂ)) : withPlanes N J t p = shearedMap (J t p.1) 0 := by
    refine ContinuousLinearMap.ext fun v => ?_
    obtain ⟨⟨a, t⟩, rfl⟩ := (joinEquiv d N).surjective v
    refine Eq.trans ?_ (shearedMap_joinEquiv _ _ _ _).symm
    exact (congrArg (fun w : (Fin d → ℂ) × (Fin N → ℂ) =>
      joinEquiv d N (J _ p.1 w.1, Complex.I • w.2)) ((joinEquiv d N).symm_apply_apply (a, t))).trans
        (by rw [zero_apply, add_zero]; rfl)
  exact ⟨isAlmostComplexPath_prodPath hJ ComplexStructurePath.isAlmostComplexPath_smul_I,
    fun t _ p => ⟨0, h t p⟩, fun t _ p _ => h t p⟩

variable (h : IsTrace d K L V r) (hsc : 0 < s)
  (hJ : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) J)
include h hsc hJ

/-- **The discs lie over the origin.** -/
theorem IsTrace.exists_isDiscBetween {p q : M × (Fin N → ℂ)}
    {u : C(closedBall (0 : ℂ) 1, M × (Fin N → ℂ))}
    (hu : IsDiscBetween ((ι ⁻¹' T) ×ˢ antidiagonal N) (planesEmbedding s N ι ⁻¹' V)
      (withPlanes N J) p q u) :
    ∃ w, IsDiscBetween (ι ⁻¹' T) (ι ⁻¹' K) J p.1 q.1 w ∧ (fibreInclusion 0).comp w = u := by
  have hA := isSheared_withPlanes hJ (∅ : Set (M × (Fin N → ℂ)))
  have h0 (z : closedBall (0 : ℂ) 1) : (u z).2 = 0 := by
    funext k
    have hc : ContinuousOn (fun z => (diskExtension u z).2 k) (closedBall 0 1) :=
      ((continuous_apply k).comp continuous_snd).comp_continuousOn (continuousOn_diskExtension u)
    have h1 := eq_zero_of_line_quadrants hc (fun z hz => (differentiableWithinAt_pi.1
      (hA.differentiableOn_snd hu.isHolomorphicDisk z hz)) k) (fun w hw hr => ?_)
      (fun w hw hr => ?_) z.2
    · rwa [diskExtension_apply] at h1
    · have h2 := hu.isWhitneyDisk.2.2.1 ⟨w, sphere_subset_closedBall hw⟩ (by simpa using hw) hr
      rw [diskExtension_apply u ⟨w, sphere_subset_closedBall hw⟩]
      exact h2.2 k
    · have h2 := hu.isWhitneyDisk.2.2.2 ⟨w, sphere_subset_closedBall hw⟩ (by simpa using hw) hr
      rw [diskExtension_apply u ⟨w, sphere_subset_closedBall hw⟩]
      exact h.mul_nonneg hsc h2 k
  obtain ⟨w, rfl⟩ : ∃ w : C(closedBall (0 : ℂ) 1, M), (fibreInclusion 0).comp w = u :=
    ⟨ContinuousMap.fst.comp u, ContinuousMap.ext fun z => Prod.ext rfl (h0 z).symm⟩
  obtain ⟨hp, hq, ⟨h1, h2, h3, h4⟩, hol⟩ := hu
  obtain ⟨p, hp', rfl⟩ := h.exists_eq hsc hp
  obtain ⟨q, hq', rfl⟩ := h.exists_eq hsc hq
  exact ⟨w, ⟨hp', hq', ⟨fun z hz => congrArg Prod.fst (h1 z hz),
    fun z hz => congrArg Prod.fst (h2 z hz), fun z hz hr => (h3 z hz hr).1,
    fun z hz hr => h.mem_preimage_iff.1 (h4 z hz hr)⟩,
    ((hA.isHolomorphicDisk_iff (v := .const _ 0) fun z => ⟨notMem_empty _, rfl⟩).1 hol).1⟩, rfl⟩

omit h hsc in
/-- Linearised equations of the manifold over the origin are linearised equations of the product. -/
theorem isLinearization_crossedRep_origin {L₀ L₁ : Set M} {x y : M} {φ : WhitneyClass L₀ L₁ x y}
    {r : StripRep d M} (hr : r.IsOver φ) (hl : r.IsLinearization J) :
    (crossedRep (joinSplitting d N) (fun _ => -(Real.pi / 2)) (fibreInclusion 0)
      (fun _ => (joinSplitting d N).inr.comp (diagonalMap N)) r).IsLinearization
        (withPlanes N J) :=
  isLinearization_crossedRep_fibreInclusion (PlaneModel.isAlmostComplexPath_smul_I N)
    isUnit_diagonalMap (Sα := antidiagonal N) (Sβ := diagonal N) (fun k => by simp) (fun k => rfl)
    ((tangentVectors_antidiagonal fun k => by simp).trans image_diagonalMap_endRotation.symm)
    (tangentVectors_diagonal.trans image_diagonalMap.symm) hJ hr hl

/-- **The strips over the origin are regular in the product.** -/
theorem IsTrace.isRegularFor (hr : IsRegularFor J (ι ⁻¹' T) (ι ⁻¹' K)) :
    IsRegularFor (withPlanes N J) ((ι ⁻¹' T) ×ˢ antidiagonal N)
      (planesEmbedding s N ι ⁻¹' V) := by
  intro x hx y hy φ u hu
  obtain ⟨hu', rfl⟩ := (mem_moduliSpace_iff (isSheared_withPlanes hJ ∅).isAlmostComplexPath
    hx hy).1 hu
  obtain ⟨w, hw, rfl⟩ := h.exists_isDiscBetween hsc hJ hu'
  obtain ⟨x, -, rfl⟩ := h.exists_eq hsc hx
  obtain ⟨y, -, rfl⟩ := h.exists_eq hsc hy
  obtain ⟨n, hn⟩ := hr x hw.left_mem y hw.right_mem _ w
    ((mem_moduliSpace_iff hJ hw.left_mem hw.right_mem).2 ⟨hw, rfl⟩)
  exact ⟨n, (h.isCrossedSection hsc J).isCutOutWithIndex_comp hn fun r hr hl =>
    isLinearization_crossedRep_origin hJ hr hl⟩

/-- There are finitely many rigid strips in the product if there are finitely many over the
origin. -/
theorem IsTrace.finite_rigidStrips (hr : IsRegularFor J (ι ⁻¹' T) (ι ⁻¹' K))
    (hfin : ∀ x ∈ ι ⁻¹' T ∩ ι ⁻¹' K, ∀ y ∈ ι ⁻¹' T ∩ ι ⁻¹' K,
      (rigidStrips J (ι ⁻¹' T) (ι ⁻¹' K) x y).Finite) {x y : M × (Fin N → ℂ)}
    (hx : x ∈ ((ι ⁻¹' T) ×ˢ antidiagonal N) ∩ planesEmbedding s N ι ⁻¹' V)
    (hy : y ∈ ((ι ⁻¹' T) ×ˢ antidiagonal N) ∩ planesEmbedding s N ι ⁻¹' V) :
    (rigidStrips (withPlanes N J) ((ι ⁻¹' T) ×ˢ antidiagonal N) (planesEmbedding s N ι ⁻¹' V)
      x y).Finite := by
  have hA := (isSheared_withPlanes hJ (∅ : Set (M × (Fin N → ℂ)))).isAlmostComplexPath
  have hc := h.isCrossedSection (ι := ι) (T := T) hsc J
  obtain ⟨x, hx', rfl⟩ := h.exists_eq hsc hx
  obtain ⟨y, hy', rfl⟩ := h.exists_eq hsc hy
  refine ((hfin x hx' y hy').image fun O => (fibreInclusion 0).comp '' O).subset fun O hO => ?_
  obtain ⟨φ, hO', u, hu, -⟩ := id hO
  obtain ⟨rfl, hu'⟩ := GLUB.eq_setOf_isTranslate hO' hu
  obtain ⟨w, hw, rfl⟩ := h.exists_isDiscBetween hsc hJ ((mem_moduliSpace_iff hA hx hy).1 hu').1
  exact ⟨_, hc.mem_rigidStrips_of_comp hA hJ hr hw (fun _ _ hr hl =>
    isLinearization_crossedRep_origin hJ hr hl) hO, (setOf_isTranslate_comp _).symm⟩

/-- **The strips of the product are those over the origin**, with the signs that they have there. -/
theorem IsTrace.exists_signedCohomology_equiv (hr : IsRegularFor J (ι ⁻¹' T) (ι ⁻¹' K))
    (hfin : ∀ x ∈ ι ⁻¹' T ∩ ι ⁻¹' K, ∀ y ∈ ι ⁻¹' T ∩ ι ⁻¹' K,
      (rigidStrips J (ι ⁻¹' T) (ι ⁻¹' K) x y).Finite)
    (o : CoherentOrientation
      ({withPlanes N J} : Set (EndomorphismPath 𝓘(ℝ, Fin (d + N) → ℂ) (M × (Fin N → ℂ))))
      ((ι ⁻¹' T) ×ˢ antidiagonal N) (planesEmbedding s N ι ⁻¹' V)) :
    ∃ o' : CoherentOrientation ({J} : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) M)) (ι ⁻¹' T) (ι ⁻¹' K),
      ∀ (R : Type) [CommRing R],
        (signedDifferential R o' J ∘ₗ signedDifferential R o' J = 0 ↔
          signedDifferential R o (withPlanes N J) ∘ₗ signedDifferential R o (withPlanes N J) = 0) ∧
        ∀ (deg : M × (Fin N → ℂ) → ℤ) (k : ℤ),
          Nonempty (SignedCohomology R o (withPlanes N J) deg k ≃ₗ[R]
            SignedCohomology R o' J (fun m => deg (m, 0)) k) := by
  have hA := (isSheared_withPlanes hJ (∅ : Set (M × (Fin N → ℂ)))).isAlmostComplexPath
  have hc := h.isCrossedSection (ι := ι) (T := T) hsc J
  obtain ⟨o', ho⟩ := hc.exists_isRestriction (mem_singleton _) hA o
  exact ⟨o', fun R _ => ho.signedCohomology_equiv (mem_singleton _) hA hJ
    (fun _ _ h => congrArg Prod.fst h) (fun x hx => h.exists_eq hsc hx)
    (fun x hx y hy => h.finite_rigidStrips hsc hJ hr hfin hx hy)
    (fun x hx y hy u hu => h.exists_isDiscBetween hsc hJ hu)
    (fun x y w hw => hc.mem_rigidStrips_of_comp hA hJ hr hw fun _ _ hr hl =>
      isLinearization_crossedRep_origin hJ hr hl)
    (fun x y φ r hr hl => isLinearization_crossedRep_origin hJ hr hl) R⟩

end Pair

end SymplecticKhovanov
