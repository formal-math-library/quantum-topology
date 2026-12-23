/-
One piece of a pairing map as a map of a closed part of the sphere with controlled distortion.
-/
import Canon.Lemmas.Kleinian.Gluing.Pairing.PieceDerivative

/-!
# Controlled maps of closed parts of the sphere

The chordal behaviour of a piece is read off from the products of null vectors: with a positive
factor `μ` the squared distance of two images, multiplied by the two factors, is comparable to the
squared distance of the two points.  The part of the plane over the cone is cut out by finitely
many circles and lines, so its frontier is null, and off them the map reverses the orientation if
the change of charts does.

## Main definitions and results

* `Kleinian.Gluing.Pairing.Piece.sphereSource`, `Kleinian.Gluing.Pairing.Piece.sphereMap`: a piece
  on the sphere.
* `Kleinian.Gluing.Pairing.Controlled`: controlled maps of closed parts of the sphere.
* `Kleinian.Gluing.Pairing.Piece.controlled`: a piece is controlled.
-/

open Set Filter Topology MeasureTheory Complex
open Hyperbolic Hyperbolic.UpperHalfSpace
open scoped OnePoint ComplexConjugate

noncomputable section

namespace Kleinian.Gluing.Pairing

/-- A map is controlled on a closed part of the sphere with null frontier if it is continuous
there, changes the distances between finite points with finite images by factors comparable to
`1 / √(μ z * μ w)` for a continuous positive `μ`, and does not preserve the orientation. -/
structure Controlled (K : ℝ) (f : OnePoint ℂ → OnePoint ℂ) (C : Set (OnePoint ℂ)) : Prop where
  /-- The part is closed. -/
  isClosed : IsClosed C
  /-- The map is continuous on it. -/
  continuousOn : ContinuousOn f C
  /-- Its frontier in the plane is null. -/
  null_frontier : volume (frontier ((↑) ⁻¹' C : Set ℂ)) = 0
  /-- The distortion of the distances. -/
  exists_factor : ∃ μ : ℂ → ℝ, ContinuousOn μ {z : ℂ | (z : OnePoint ℂ) ∈ C ∧ f z ≠ ∞} ∧
    (∀ z : ℂ, (z : OnePoint ℂ) ∈ C → f z ≠ ∞ → 0 < μ z) ∧
    ∀ z w : ℂ, (z : OnePoint ℂ) ∈ C → f z ≠ ∞ → (w : OnePoint ℂ) ∈ C → f w ≠ ∞ →
      μ z * μ w * ‖(f z).getD 0 - (f w).getD 0‖ ^ 2 ≤ K * ‖z - w‖ ^ 2 ∧
      ‖z - w‖ ^ 2 ≤ K * (μ z * μ w * ‖(f z).getD 0 - (f w).getD 0‖ ^ 2)
  /-- Followed by conjugation the map does not reverse the orientation. -/
  jacobian_nonneg : ∀ᵐ z : ℂ, z ∈ interior ((↑) ⁻¹' C : Set ℂ) → f z ≠ ∞ →
    DifferentiableAt ℝ (fun x : ℂ => conj ((f x).getD 0)) z →
    0 ≤ (fderiv ℝ (fun x : ℂ => conj ((f x).getD 0)) z 1).re *
        (fderiv ℝ (fun x : ℂ => conj ((f x).getD 0)) z I).im -
      (fderiv ℝ (fun x : ℂ => conj ((f x).getD 0)) z 1).im *
        (fderiv ℝ (fun x : ℂ => conj ((f x).getD 0)) z I).re

/-- A controlled map is controlled with any larger bound. -/
theorem Controlled.mono {K K' : ℝ} {f : OnePoint ℂ → OnePoint ℂ} {C : Set (OnePoint ℂ)}
    (h : Controlled K f C) (hK : K ≤ K') : Controlled K' f C where
  isClosed := h.isClosed
  continuousOn := h.continuousOn
  null_frontier := h.null_frontier
  jacobian_nonneg := h.jacobian_nonneg
  exists_factor := by
    obtain ⟨μ, hc, hp, hb⟩ := h.exists_factor
    refine ⟨μ, hc, hp, fun z w hz hz' hw hw' => ?_⟩
    obtain ⟨h1, h2⟩ := hb z w hz hz' hw hw'
    exact ⟨h1.trans (mul_le_mul_of_nonneg_right hK (sq_nonneg _)), h2.trans
      (mul_le_mul_of_nonneg_right hK (mul_nonneg (mul_nonneg (hp z hz hz').le (hp w hw hw').le)
        (sq_nonneg _)))⟩

/-- A part of the plane cut out by finitely many circles and lines has null frontier. -/
theorem volume_frontier_setOf_forall_nullLift {ι : Type*} [Finite ι]
    (φ : ι → (Fin 4 → ℝ) →ₗ[ℝ] ℝ) (hφ : ∀ i, φ i ≠ 0) :
    volume (frontier {z : ℂ | ∀ i, 0 ≤ φ i (nullLift (z : OnePoint ℂ))}) = 0 := by
  have hc : ∀ i, Continuous fun z : ℂ => φ i (nullLift (z : OnePoint ℂ)) := fun i =>
    (φ i).continuous_of_finiteDimensional.comp continuous_nullLift_coe
  refine measure_mono_null (fun z hz => ?_)
    (measure_iUnion_null fun i => volume_setOf_nullLift_eq_zero (hφ i))
  have hcl : IsClosed {z : ℂ | ∀ i, 0 ≤ φ i (nullLift (z : OnePoint ℂ))} := by
    simp only [ofPred_forall]
    exact isClosed_iInter fun i => isClosed_le continuous_const (hc i)
  rw [hcl.frontier_eq] at hz
  by_contra h
  simp only [mem_iUnion, mem_ofPred_eq, not_exists] at h
  refine hz.2 (mem_interior_iff_mem_nhds.2 (eventually_all.2 fun i => ?_))
  filter_upwards [(hc i).continuousAt.eventually_const_lt ((hz.1 i).lt_of_ne' (h i))]
    with w hw using hw.le

namespace Piece

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {κ : Type*} [Fintype κ]
  (P : Piece E κ)

/-- The points of the sphere over the cone. -/
def sphereSource : Set (OnePoint ℂ) := {w | unitLift w ∈ P.source}

/-- The map of the points over the cone. -/
def sphereMap (w : OnePoint ℂ) : OnePoint ℂ := nullPoint (P.map (unitLift w))

/-- A point is over the cone when its null vector is. -/
theorem mem_sphereSource_iff {w : OnePoint ℂ} :
    w ∈ P.sphereSource ↔ nullLift w ∈ P.source := by
  obtain ⟨c, hc, e⟩ := unitLift_eq_smul w
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have := P.smul_mem_source (show c • nullLift w ∈ P.source from e ▸ h) (inv_nonneg.2 hc.le)
    rwa [smul_smul, inv_mul_cancel₀ hc.ne', one_smul] at this
  · show unitLift w ∈ P.source
    rw [e]
    exact P.smul_mem_source h hc.le

/-- The image of the null vector of a point is a null vector of the image point. -/
theorem exists_map_nullLift {w : OnePoint ℂ} (hw : w ∈ P.sphereSource) :
    ∃ c > (0 : ℝ), P.map (nullLift w) = c • nullLift (P.sphereMap w) := by
  obtain ⟨c, hc, e⟩ := unitLift_eq_smul w
  have hv := P.mem_sphereSource_iff.1 hw
  have hne : nullLift w ≠ 0 := fun h => (nullLift_zero_pos w).ne' (by rw [h]; rfl)
  obtain ⟨d, hd, h⟩ := exists_smul_nullLift (P.map_mem_source hv).2.2
    (P.symm.zero_lt_of_mem (P.map_mem_source hv) (P.map_ne_zero hv hne))
  refine ⟨d, hd, ?_⟩
  rwa [sphereMap, e, P.map_smul hc.ne', nullPoint_smul hc.ne']

/-- The image of a point over the cone is over the cone of the second surface. -/
theorem sphereMap_mem {w : OnePoint ℂ} (hw : w ∈ P.sphereSource) :
    P.sphereMap w ∈ P.symm.sphereSource := by
  obtain ⟨c, hc, e⟩ := P.exists_map_nullLift hw
  have := P.symm.smul_mem_source (P.map_mem_source (P.mem_sphereSource_iff.1 hw))
    (inv_nonneg.2 hc.le)
  rw [e, smul_smul, inv_mul_cancel₀ hc.ne', one_smul] at this
  exact P.symm.mem_sphereSource_iff.2 this

/-- The points over the cone form a closed set. -/
theorem isClosed_sphereSource : IsClosed P.sphereSource :=
  P.isClosed_source.preimage continuous_unitLift

/-- The map is continuous on the points over the cone. -/
theorem continuousOn_sphereMap [FiniteDimensional ℝ E] :
    ContinuousOn P.sphereMap P.sphereSource := by
  refine continuousOn_nullPoint.comp
    (P.continuousOn_map.comp continuous_unitLift.continuousOn fun w hw => hw) fun w hw => ?_
  refine ⟨(P.map_mem_source hw).2.2, P.symm.zero_lt_of_mem (P.map_mem_source hw)
    (P.map_ne_zero hw fun h => ?_)⟩
  obtain ⟨c, hc, e⟩ := unitLift_eq_smul w
  exact (mul_pos hc (nullLift_zero_pos w)).ne' (by simpa [e] using congrFun h 0)

/-- The factor at a finite point with finite image. -/
theorem map_nullLift_eq {z : ℂ} (hz : (z : OnePoint ℂ) ∈ P.sphereSource)
    (hfin : P.sphereMap z ≠ ∞) :
    0 < P.map (nullLift (z : OnePoint ℂ)) 0 - P.map (nullLift (z : OnePoint ℂ)) 3 ∧
      P.map (nullLift (z : OnePoint ℂ)) =
        (P.map (nullLift (z : OnePoint ℂ)) 0 - P.map (nullLift (z : OnePoint ℂ)) 3) •
          nullLift (((P.sphereMap z).getD 0 : ℂ) : OnePoint ℂ) := by
  obtain ⟨c, hc, e⟩ := P.exists_map_nullLift hz
  obtain ⟨y, hy⟩ : ∃ y : ℂ, P.sphereMap z = y := by
    revert hfin
    generalize P.sphereMap z = v
    induction v using OnePoint.rec with
    | infty => simp
    | coe y => exact fun _ => ⟨y, rfl⟩
  rw [hy] at e ⊢
  have h : P.map (nullLift (z : OnePoint ℂ)) 0 - P.map (nullLift (z : OnePoint ℂ)) 3 = c := by
    rw [e]
    simp
    ring
  rw [h]
  exact ⟨hc, e⟩

/-- The points over a cone cut out by finitely many linear inequalities have null frontier. -/
theorem volume_frontier_sphereSource {ι : Type*} [Finite ι]
    (ℓ : ι → E →ₗ[ℝ] ℝ) (hcone : P.cone = {a | ∀ j, 0 ≤ ℓ j a}) (hℓ : ∀ j, ℓ j ≠ 0) :
    volume (frontier ((↑) ⁻¹' P.sphereSource : Set ℂ)) = 0 := by
  let φ : ι ⊕ κ → (Fin 4 → ℝ) →ₗ[ℝ] ℝ := Sum.elim
    (fun j => ℓ j ∘ₗ LinearMap.fst ℝ E (κ → ℝ) ∘ₗ
      (P.chart.symm : (Fin 4 → ℝ) →ₗ[ℝ] E × (κ → ℝ)))
    fun i => LinearMap.proj i ∘ₗ LinearMap.snd ℝ E (κ → ℝ) ∘ₗ
      (P.chart.symm : (Fin 4 → ℝ) →ₗ[ℝ] E × (κ → ℝ))
  have hφ : ∀ k, φ k ≠ 0 := by
    classical
    rintro (j | i) h
    · refine hℓ j (LinearMap.ext fun a => ?_)
      simpa [φ] using LinearMap.congr_fun h (P.chart (a, 0))
    · simpa [φ] using LinearMap.congr_fun h (P.chart (0, Pi.single i 1))
  rw [show ((↑) ⁻¹' P.sphereSource : Set ℂ) =
      {z : ℂ | ∀ k, 0 ≤ φ k (nullLift (z : OnePoint ℂ))} by
    ext z
    simp [mem_sphereSource_iff, source, hcone, φ, lorentz_nullLift_self, -nullLift_coe]]
  exact volume_frontier_setOf_forall_nullLift φ hφ

/-- The distortion of the distances by a piece. -/
theorem sphereMap_distortion {z w : ℂ} (hz : (z : OnePoint ℂ) ∈ P.sphereSource)
    (hz' : P.sphereMap z ≠ ∞) (hw : (w : OnePoint ℂ) ∈ P.sphereSource) (hw' : P.sphereMap w ≠ ∞) :
    (P.map (nullLift (z : OnePoint ℂ)) 0 - P.map (nullLift (z : OnePoint ℂ)) 3) *
        (P.map (nullLift (w : OnePoint ℂ)) 0 - P.map (nullLift (w : OnePoint ℂ)) 3) *
        ‖(P.sphereMap z).getD 0 - (P.sphereMap w).getD 0‖ ^ 2 ≤ 3 * P.L ^ 2 * ‖z - w‖ ^ 2 ∧
      ‖z - w‖ ^ 2 ≤ 3 * P.L ^ 2 *
        ((P.map (nullLift (z : OnePoint ℂ)) 0 - P.map (nullLift (z : OnePoint ℂ)) 3) *
          (P.map (nullLift (w : OnePoint ℂ)) 0 - P.map (nullLift (w : OnePoint ℂ)) 3) *
          ‖(P.sphereMap z).getD 0 - (P.sphereMap w).getD 0‖ ^ 2) := by
  have hez := (P.map_nullLift_eq hz hz').2
  have hew := (P.map_nullLift_eq hw hw').2
  have hz1 := P.mem_sphereSource_iff.1 hz
  have hw1 := P.mem_sphereSource_iff.1 hw
  have h1 := P.neg_lorentz_map_le hz1 hw1
  have h2 := P.symm.neg_lorentz_map_le (P.map_mem_source hz1) (P.map_mem_source hw1)
  rw [P.map_map_symm hz1, P.map_map_symm hw1, show P.symm.L = P.L from rfl] at h2
  have e : lorentz (P.map (nullLift (z : OnePoint ℂ))) (P.map (nullLift (w : OnePoint ℂ))) =
      (P.map (nullLift (z : OnePoint ℂ)) 0 - P.map (nullLift (z : OnePoint ℂ)) 3) *
        (P.map (nullLift (w : OnePoint ℂ)) 0 - P.map (nullLift (w : OnePoint ℂ)) 3) *
        -(‖(P.sphereMap z).getD 0 - (P.sphereMap w).getD 0‖ ^ 2 / 2) := by
    conv_lhs => rw [hez, hew]
    simp only [LinearMap.map_smul, LinearMap.smul_apply, smul_eq_mul, lorentz_nullLift]
    ring
  rw [e, lorentz_nullLift] at h1 h2
  constructor <;> linarith

/-- Followed by conjugation a piece does not reverse the orientation inside the points over its
cone if the change of charts does. -/
theorem jacobian_nonneg [FiniteDimensional ℝ E] [Nonempty κ]
    (hdet : LinearMap.det (P.chart.symm.trans P.chart' : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ)) < 0)
    {f : OnePoint ℂ → OnePoint ℂ} (hf : EqOn f P.sphereMap P.sphereSource) :
    ∀ᵐ z : ℂ, z ∈ interior ((↑) ⁻¹' P.sphereSource : Set ℂ) → f z ≠ ∞ →
    DifferentiableAt ℝ (fun x : ℂ => conj ((f x).getD 0)) z →
    0 ≤ (fderiv ℝ (fun x : ℂ => conj ((f x).getD 0)) z 1).re *
        (fderiv ℝ (fun x : ℂ => conj ((f x).getD 0)) z I).im -
      (fderiv ℝ (fun x : ℂ => conj ((f x).getD 0)) z 1).im *
        (fderiv ℝ (fun x : ℂ => conj ((f x).getD 0)) z I).re := by
  obtain ⟨i⟩ := ‹Nonempty κ›
  have hnull : ∀ᵐ z : ℂ, (P.chart.symm (nullLift (z : OnePoint ℂ))).2 i ≠ 0 := by
    classical
    rw [ae_iff]
    simp only [not_not]
    exact volume_setOf_nullLift_eq_zero (φ := LinearMap.proj i ∘ₗ LinearMap.snd ℝ E (κ → ℝ) ∘ₗ
      (P.chart.symm : (Fin 4 → ℝ) →ₗ[ℝ] E × (κ → ℝ)))
      fun h => by simpa using LinearMap.congr_fun h (P.chart (0, Pi.single i 1))
  filter_upwards [hnull] with z hi hint hfin hd
  set g : ℂ → ℂ := fun x => (f x).getD 0
  have hzC : (z : OnePoint ℂ) ∈ P.sphereSource := mem_preimage.1 (interior_subset hint)
  set a := (P.chart.symm (nullLift (z : OnePoint ℂ))).1
  have hacone : a ∈ P.cone := (P.mem_sphereSource_iff.1 hzC).1
  have hp : 0 < P.form a a := by
    rw [P.form_eq_sum_sq (lorentz_nullLift_self _)]
    exact Finset.sum_pos' (fun j _ => sq_nonneg _) ⟨i, Finset.mem_univ i, by positivity⟩
  have hp' : 0 < P.form' a a := by
    have := P.comparable.ge a hacone a hacone
    nlinarith [P.comparable.one_le]
  have hev : ∀ᶠ x : ℂ in 𝓝 z, (x : OnePoint ℂ) ∈ P.sphereSource ∧ f x ≠ ∞ := by
    have hnhds := mem_interior_iff_mem_nhds.1 hint
    refine Filter.Eventually.and hnhds ?_
    refine ContinuousAt.eventually_ne ?_ hfin
    exact ((P.continuousOn_sphereMap.congr hf).comp OnePoint.continuous_coe.continuousOn
      fun x hx => hx).continuousAt hnhds
  have hgd : DifferentiableAt ℝ g z := by
    simpa [g, Function.comp_def] using conjCLE.differentiableAt.comp z hd
  have hfd : fderiv ℝ (fun x : ℂ => conj ((f x).getD 0)) z =
      (conjCLE : ℂ →L[ℝ] ℂ).comp (fderiv ℝ g z) :=
    (conjCLE.hasFDerivAt.comp z hgd.hasFDerivAt).fderiv
  simp only [hfd, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, conjCLE_apply,
    conj_re, conj_im]
  by_cases hne : (fderiv ℝ g z 1).re * (fderiv ℝ g z I).im -
    (fderiv ℝ g z 1).im * (fderiv ℝ g z I).re = 0
  · linarith
  have hpos := P.jacobian_mul_det_pos (g := g) hp hp'
    (hev.mono fun x hx => by
      have h := (P.map_nullLift_eq hx.1 (hf hx.1 ▸ hx.2)).2
      rwa [← hf hx.1] at h)
    (P.map_nullLift_eq hzC (hf hzC ▸ hfin)).1 hgd hne
  nlinarith [neg_of_mul_pos_left hpos hdet.le]

/-- **A piece is controlled** on the points over its cone if the cone is cut out by finitely many
linear inequalities and the change of charts reverses the orientation. -/
theorem controlled [FiniteDimensional ℝ E] [Nonempty κ] {ι : Type*} [Finite ι]
    (ℓ : ι → E →ₗ[ℝ] ℝ) (hcone : P.cone = {a | ∀ j, 0 ≤ ℓ j a}) (hℓ : ∀ j, ℓ j ≠ 0)
    (hdet : LinearMap.det (P.chart.symm.trans P.chart' : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ)) < 0)
    {f : OnePoint ℂ → OnePoint ℂ} (hf : EqOn f P.sphereMap P.sphereSource) :
    Controlled (3 * P.L ^ 2) f P.sphereSource where
  isClosed := P.isClosed_sphereSource
  continuousOn := P.continuousOn_sphereMap.congr hf
  null_frontier := P.volume_frontier_sphereSource ℓ hcone hℓ
  jacobian_nonneg := P.jacobian_nonneg hdet hf
  exists_factor := by
    refine ⟨fun z => P.map (nullLift (z : OnePoint ℂ)) 0 - P.map (nullLift (z : OnePoint ℂ)) 3,
      ?_, fun z hz hz' => (P.map_nullLift_eq hz (hf hz ▸ hz')).1, fun z w hz hz' hw hw' => ?_⟩
    · have h := P.continuousOn_map.comp continuous_nullLift_coe.continuousOn
        fun z (hz : z ∈ {z : ℂ | (z : OnePoint ℂ) ∈ P.sphereSource ∧ f z ≠ ∞}) =>
          P.mem_sphereSource_iff.1 hz.1
      exact (continuousOn_pi.1 h 0).sub (continuousOn_pi.1 h 3)
    · rw [hf hz, hf hw]
      exact P.sphereMap_distortion hz (hf hz ▸ hz') hw (hf hw ▸ hw')

end Piece

end Kleinian.Gluing.Pairing
