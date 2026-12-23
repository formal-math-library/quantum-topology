/-
Charts that show subsets of space to be locally planar.
-/
import Canon.Knot.LocallyPlanar
import Canon.Lemmas.Knot.Stereographic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Algebra.Module.Equiv
import Mathlib.Topology.OpenPartialHomeomorph.Constructions

/-!
# Locally planar subsets of space

## Main results

* `Knot.IsLocallyPlanar.mono`, `Knot.IsLocallyPlanar.image`: subsets and images under open
  embeddings of locally planar sets are locally planar.
* `Knot.isLocallyPlanar_plane`: the plane `z = 0` is locally planar.
* `Knot.isLocallyPlanar_sphere_norm`: the surface of the cube is locally planar.
* `Knot.isLocallyPlanar_squareTube`: the surface of a square tube is locally planar.
* `Knot.interior_eq_empty_of_isLocallyPlanar`: a locally planar set has empty interior.
-/

open Set Topology

namespace Knot

variable {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z] {A B : Set Y}

/-- A subset of a locally planar set is locally planar. -/
theorem IsLocallyPlanar.mono (hA : IsLocallyPlanar A) (h : B ⊆ A) : IsLocallyPlanar B :=
  fun x hx => (hA x (h hx)).imp fun _ hφ => ⟨hφ.1, fun y hy => hφ.2 y ⟨hy.1, h hy.2⟩⟩

/-- The image of a locally planar set under an open embedding is locally planar. -/
theorem IsLocallyPlanar.image (hA : IsLocallyPlanar A) {f : Y → Z} (hf : IsOpenEmbedding f) :
    IsLocallyPlanar (f '' A) := by
  rintro _ ⟨x, hx, rfl⟩
  have : Nonempty Y := ⟨x⟩
  obtain ⟨φ, hxφ, hφ⟩ := hA x hx
  set ψ := (hf.toOpenPartialHomeomorph f).symm with hψ
  refine ⟨ψ.trans φ, ⟨⟨x, ⟨⟩, rfl⟩, ?_⟩, ?_⟩
  · show ψ (f x) ∈ φ.source
    rwa [hψ, hf.toOpenPartialHomeomorph_left_inv]
  · rintro _ ⟨⟨-, hy⟩, z, hz, rfl⟩
    have hz' : ψ (f z) = z := by rw [hψ, hf.toOpenPartialHomeomorph_left_inv]
    show (φ (ψ (f z))).2 = 0
    rw [hz']
    exact hφ z ⟨by simpa [hz'] using hy, hz⟩

/-- The plane `z = 0` of space is locally planar. -/
theorem isLocallyPlanar_plane : IsLocallyPlanar {p : (ℝ × ℝ) × ℝ | p.2 = 0} :=
  fun _ _ => ⟨OpenPartialHomeomorph.refl _, mem_univ _, fun _ hy => hy.2⟩

/-- A locally planar subset of any space has empty interior. -/
theorem interior_eq_empty_of_isLocallyPlanar (hA : IsLocallyPlanar A) : interior A = ∅ := by
  refine eq_empty_iff_forall_notMem.2 fun x hx => ?_
  obtain ⟨φ, hxφ, hφ⟩ := hA x (interior_subset hx)
  have ho : IsOpen (φ '' (φ.source ∩ interior A)) :=
    φ.isOpen_image_of_subset_source (φ.open_source.inter isOpen_interior) inter_subset_left
  have hsub : φ '' (φ.source ∩ interior A) ⊆ {p : (ℝ × ℝ) × ℝ | p.2 = 0} := by
    rintro _ ⟨y, hy, rfl⟩
    exact hφ y ⟨hy.1, interior_subset hy.2⟩
  have hmem : φ x ∈ interior {p : (ℝ × ℝ) × ℝ | p.2 = 0} :=
    interior_maximal hsub ho ⟨x, ⟨hxφ, hx⟩, rfl⟩
  have : {p : (ℝ × ℝ) × ℝ | p.2 = 0} = (univ : Set (ℝ × ℝ)) ×ˢ ({0} : Set ℝ) := by
    ext p
    simp
  rw [this, interior_prod_eq, interior_singleton, prod_empty] at hmem
  exact hmem

/-- The inverse stereographic projection, on triples, is an open embedding of space into the
3-sphere. -/
theorem isOpenEmbedding_stereoInv_triple :
    IsOpenEmbedding fun p : (ℝ × ℝ) × ℝ =>
      stereoInv (!₂[p.1.1, p.1.2, p.2] : EuclideanSpace ℝ (Fin 3)) := by
  have hto : Continuous fun p : (ℝ × ℝ) × ℝ =>
      (!₂[p.1.1, p.1.2, p.2] : EuclideanSpace ℝ (Fin 3)) := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
    fin_cases i <;> simp <;> fun_prop
  let h : (ℝ × ℝ) × ℝ ≃ₜ EuclideanSpace ℝ (Fin 3) :=
    { toFun := fun p => !₂[p.1.1, p.1.2, p.2]
      invFun := fun x => ((x 0, x 1), x 2)
      left_inv := fun p => by simp
      right_inv := fun x => by
        ext i
        fin_cases i <;> simp
      continuous_toFun := hto
      continuous_invFun := by fun_prop }
  exact isOpenEmbedding_stereoInv.comp h.isOpenEmbedding

/-! ### Level sets of homogeneous functions -/

variable (N : (ℝ × ℝ) × ℝ → ℝ) (hN : Continuous N)
  (hhom : ∀ c : ℝ, 0 < c → ∀ p, N (c • p) = c * N p)
  (hpos : ∀ p : (ℝ × ℝ) × ℝ, 0 < p.2 → 0 < N p)

/-- Radial coordinates on the half space `z > 0` for a positive homogeneous function `N`: the
point `p` goes to its ray, given by `(x / z, y / z)`, and to `log (N p)`. -/
noncomputable def radialChart : OpenPartialHomeomorph ((ℝ × ℝ) × ℝ) ((ℝ × ℝ) × ℝ) where
  toFun p := (p.2⁻¹ • p.1, Real.log (N p))
  invFun q := (Real.exp q.2 / N (q.1, 1)) • (q.1, (1 : ℝ))
  source := {p | 0 < p.2}
  target := univ
  map_source' _ _ := mem_univ _
  map_target' q _ := by
    have h1 := hpos (q.1, 1) one_pos
    show 0 < Real.exp q.2 / N (q.1, 1) * 1
    positivity
  left_inv' p hp := by
    have hp' : 0 < p.2 := hp
    have hNp := hpos p hp'
    have hray : (p.2⁻¹ • p.1, (1 : ℝ)) = p.2⁻¹ • p := by
      ext <;> simp [hp'.ne']
    simp only [hray, hhom _ (inv_pos.2 hp') p, Real.exp_log hNp, smul_smul]
    rw [show N p / (p.2⁻¹ * N p) * p.2⁻¹ = 1 by field_simp, one_smul]
  right_inv' q _ := by
    have h1 := hpos (q.1, 1) one_pos
    have hc : 0 < Real.exp q.2 / N (q.1, 1) := by positivity
    refine Prod.ext ?_ ?_
    · show (Real.exp q.2 / N (q.1, 1) * 1)⁻¹ • (Real.exp q.2 / N (q.1, 1)) • q.1 = q.1
      rw [mul_one, smul_smul, inv_mul_cancel₀ hc.ne', one_smul]
    · show Real.log (N ((Real.exp q.2 / N (q.1, 1)) • (q.1, (1 : ℝ)))) = q.2
      rw [hhom _ hc, div_mul_cancel₀ _ h1.ne', Real.log_exp]
  open_source := isOpen_lt continuous_const continuous_snd
  open_target := isOpen_univ
  continuousOn_toFun := by
    refine ContinuousOn.prodMk ?_ (hN.continuousOn.log fun p hp => (hpos p hp).ne')
    exact (continuousOn_snd.inv₀ fun p hp => ne_of_gt hp).smul continuousOn_fst
  continuousOn_invFun := by
    refine Continuous.continuousOn ?_
    have hq : Continuous fun q : (ℝ × ℝ) × ℝ => (q.1, (1 : ℝ)) :=
      continuous_fst.prodMk continuous_const
    exact ((Real.continuous_exp.comp continuous_snd).div (hN.comp hq)
      fun q => (hpos (q.1, 1) one_pos).ne').smul hq

include hN hhom in
/-- The level set `N = 1` of a positively homogeneous function is locally planar, provided each
of its points lies on the positive side of a coordinate system whose last coordinate is bounded
by `N`. -/
theorem isLocallyPlanar_level
    (hL : ∀ x, N x = 1 → ∃ L : ((ℝ × ℝ) × ℝ) ≃L[ℝ] (ℝ × ℝ) × ℝ,
      0 < (L x).2 ∧ ∀ p, |(L p).2| ≤ N p) :
    IsLocallyPlanar {p | N p = 1} := by
  intro x hx
  obtain ⟨L, hLx, hLN⟩ := hL x hx
  have hN' : Continuous fun q => N (L.symm q) := hN.comp L.symm.continuous
  have hh' : ∀ c : ℝ, 0 < c → ∀ q, N (L.symm (c • q)) = c * N (L.symm q) := fun c hc q => by
    rw [map_smul, hhom c hc]
  have hp' : ∀ q : (ℝ × ℝ) × ℝ, 0 < q.2 → 0 < N (L.symm q) := fun q hq => by
    have := hLN (L.symm q)
    rw [L.apply_symm_apply] at this
    exact hq.trans_le ((le_abs_self _).trans this)
  refine ⟨L.toHomeomorph.toOpenPartialHomeomorph.trans
    (radialChart (fun q => N (L.symm q)) hN' hh' hp'), ⟨mem_univ _, hLx⟩, ?_⟩
  rintro y ⟨-, hy⟩
  show Real.log (N (L.symm (L y))) = 0
  rw [L.symm_apply_apply, show N y = 1 from hy, Real.log_one]

/-- The coordinates of space in the order `(y, z, x)`. -/
def cycleAxes : ((ℝ × ℝ) × ℝ) ≃L[ℝ] (ℝ × ℝ) × ℝ where
  toFun p := ((p.1.2, p.2), p.1.1)
  invFun p := ((p.2, p.1.1), p.1.2)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- Some signed coordinate of space is positive at a point of which one coordinate is not
zero. -/
theorem exists_coord_pos {x : (ℝ × ℝ) × ℝ} {N : (ℝ × ℝ) × ℝ → ℝ}
    (h : (x.1.1 ≠ 0 ∧ ∀ p : (ℝ × ℝ) × ℝ, |p.1.1| ≤ N p) ∨
      (x.1.2 ≠ 0 ∧ ∀ p : (ℝ × ℝ) × ℝ, |p.1.2| ≤ N p) ∨
      (x.2 ≠ 0 ∧ ∀ p : (ℝ × ℝ) × ℝ, |p.2| ≤ N p)) :
    ∃ L : ((ℝ × ℝ) × ℝ) ≃L[ℝ] (ℝ × ℝ) × ℝ, 0 < (L x).2 ∧ ∀ p, |(L p).2| ≤ N p := by
  have key : ∀ L : ((ℝ × ℝ) × ℝ) ≃L[ℝ] (ℝ × ℝ) × ℝ, (L x).2 ≠ 0 → (∀ p, |(L p).2| ≤ N p) →
      ∃ L : ((ℝ × ℝ) × ℝ) ≃L[ℝ] (ℝ × ℝ) × ℝ, 0 < (L x).2 ∧ ∀ p, |(L p).2| ≤ N p := by
    intro L h0 hle
    rcases lt_or_gt_of_ne h0 with h0 | h0
    · exact ⟨L.trans (ContinuousLinearEquiv.neg ℝ), by simpa using h0,
        fun p => by simpa using hle p⟩
    · exact ⟨L, h0, hle⟩
  rcases h with ⟨h, hle⟩ | ⟨h, hle⟩ | ⟨h, hle⟩
  · exact key cycleAxes h hle
  · exact key (cycleAxes.trans cycleAxes) h hle
  · exact key (ContinuousLinearEquiv.refl ℝ _) h hle

/-- The surface of the cube, the unit sphere of the sup norm of space, is locally planar. -/
theorem isLocallyPlanar_sphere_norm : IsLocallyPlanar {p : (ℝ × ℝ) × ℝ | ‖p‖ = 1} := by
  refine isLocallyPlanar_level _ continuous_norm
    (fun c hc p => by rw [norm_smul, Real.norm_of_nonneg hc.le]) fun x hx => exists_coord_pos ?_
  have h11 : ∀ p : (ℝ × ℝ) × ℝ, |p.1.1| ≤ ‖p‖ := fun p =>
    (le_max_left _ _).trans (le_max_left _ _)
  have h12 : ∀ p : (ℝ × ℝ) × ℝ, |p.1.2| ≤ ‖p‖ := fun p =>
    (le_max_right _ _).trans (le_max_left _ _)
  have h2 : ∀ p : (ℝ × ℝ) × ℝ, |p.2| ≤ ‖p‖ := fun p => le_max_right _ _
  by_contra h
  have e : x = 0 := by
    simp only [h11, h12, h2, implies_true, and_true, not_or, ne_eq, not_not] at h
    exact Prod.ext (Prod.ext h.1 h.2.1) h.2.2
  simp [e] at hx

/-- The surface of the square tube round the `x`-axis is locally planar. -/
theorem isLocallyPlanar_squareTube :
    IsLocallyPlanar {p : (ℝ × ℝ) × ℝ | max |p.1.2| |p.2| = 1} := by
  refine isLocallyPlanar_level _ (by fun_prop)
    (fun c hc p => ?_) fun x hx => exists_coord_pos ?_
  · show max |c * p.1.2| |c * p.2| = c * max |p.1.2| |p.2|
    rw [abs_mul, abs_mul, abs_of_pos hc, mul_max_of_nonneg _ _ hc.le]
  · right
    by_contra h
    simp only [le_max_left, le_max_right, implies_true, and_true, not_or, ne_eq, not_not] at h
    simp [h.1, h.2] at hx

end Knot
