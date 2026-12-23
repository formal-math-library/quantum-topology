/-
Orientations of the Cauchy-Riemann operators on the triangle in normal form.
-/
import Canon.Lemmas.FloerApplications.Signs.Triangle.Gauge.Setting
import Canon.Lemmas.FloerApplications.Signs.Triangle.NormalForm.TriangleSign
import Canon.Lemmas.Links2.Proofs.DetOrientation.ModelSign

/-!
# Orientations of the operators on the triangle in normal form

The proofs about the signs of holomorphic triangles orient the Cauchy-Riemann operators on the
triangle in normal form, whose terms of order zero tend to given limits at the three ends.  With the
topology of uniform convergence in the cylindrical coordinates of the ends these terms form a space.
For generic ends the operators are a continuous family of Fredholm operators over this space, and
the signs of the proofs are the official orientations of its determinant line bundle.

## Main definitions and results

* `Published2.Links.DetOrientation.Potential`: the space of the terms of order zero.
* `Published2.Links.DetOrientation.isTriangleModelSign_iff`
-/

open Set Filter Topology SingularInstanton FarFloer.Signs FloerAnalysis.Orientation
open FarFloer.ContactIndependence (triangleStrip triangleWeight triangleSections triangleTargets
  triangleForms)
open scoped UniformConvergence

namespace Published2.Links.DetOrientation

variable {d : ℕ}

/-- The potentials on the triangle with the ends `a`, `b` and `c`. -/
@[ext]
structure Potential (a b c : Fin d → ℝ) where
  /-- The field of matrices. -/
  toFun : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)
  /-- The field has the given ends. -/
  isTrianglePotential : IsTrianglePotential a b c toFun

variable {a b c : Fin d → ℝ}

/-- A potential in the cylindrical coordinates of the three ends, as a function on the triangle. -/
noncomputable def Potential.weighted (S : Potential a b c) :
    triangleStrip →ᵤ ((Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) :=
  UniformFun.ofFun fun p => triangleWeight p • S.toFun p

/-- The topology of uniform convergence in the cylindrical coordinates of the three ends. -/
noncomputable instance : TopologicalSpace (Potential a b c) :=
  .induced Potential.weighted inferInstance

/-- A family of potentials is continuous exactly if it is continuous in the sense of the proofs. -/
theorem Potential.continuousOn_iff {P : Type*} [TopologicalSpace P] {S : P → Potential a b c}
    {K : Set P} : ContinuousOn S K ↔ IsTriangleSupContinuous (fun τ => (S τ).toFun) K := by
  refine forall₂_congr fun τ hτ => ?_
  rw [ContinuousWithinAt, nhds_induced, tendsto_comap_iff, UniformFun.tendsto_iff_tendstoUniformly,
    Metric.tendstoUniformly_iff]
  constructor
  · intro h ε hε
    filter_upwards [h ε hε] with σ hσ p hp
    rw [smul_sub, ← dist_eq_norm, dist_comm]
    exact (hσ ⟨p, hp⟩).le
  · intro h ε hε
    filter_upwards [h (ε / 2) (half_pos hε)] with σ hσ p
    have h2 := hσ p p.2
    rw [smul_sub, ← dist_eq_norm, dist_comm] at h2
    exact h2.trans_lt (half_lt_self hε)

/-- The space of potentials is locally path connected: nearby potentials are joined by segments. -/
instance : LocallyPathConnectedSpace (Potential a b c) := by
  have hB (S : Potential a b c) : (𝓝 S).HasBasis (fun ε : ℝ => 0 < ε) fun ε =>
      {S' | ∀ p ∈ triangleStrip,
        dist (triangleWeight p • S.toFun p) (triangleWeight p • S'.toFun p) < ε} := by
    rw [nhds_induced]
    refine ((UniformFun.hasBasis_nhds_of_basis _ _ _ Metric.uniformity_basis_dist).comap
      _).to_hasBasis (fun ε hε => ⟨ε, hε, fun S' h p => h p p.2⟩)
        fun ε hε => ⟨ε, hε, fun S' h p hp => h ⟨p, hp⟩⟩
  refine .of_bases hB fun S ε hε => ⟨S, fun p _ => by simpa using hε, fun {S'} hS' => ?_⟩
  have hS0 : ∀ t ∈ Icc (0 : ℝ) 1, IsTrianglePotential a b c ((1 - t) • S.toFun + t • S'.toFun) :=
    fun t ht => convex_isTrianglePotential a b c S.2 S'.2 (sub_nonneg.2 ht.2) ht.1
      (sub_add_cancel 1 t)
  have hc : IsTriangleSupContinuous
      (fun t : unitInterval => (1 - (t : ℝ)) • S.toFun + (t : ℝ) • S'.toFun) univ :=
    isTriangleSupContinuous_segment continuous_subtype_val.continuousOn S.2 S'.2
  refine ⟨⟨⟨fun t => ⟨_, hS0 t t.2⟩, continuousOn_univ.1 (Potential.continuousOn_iff.2 hc)⟩,
    Potential.ext (funext fun p => ?_), Potential.ext (funext fun p => ?_)⟩, fun t p hp => ?_⟩
  · show (1 - (0 : ℝ)) • S.toFun p + (0 : ℝ) • S'.toFun p = S.toFun p
    module
  · show (1 - (1 : ℝ)) • S.toFun p + (1 : ℝ) • S'.toFun p = S'.toFun p
    module
  · have e : triangleWeight p • S.toFun p - triangleWeight p •
        ((1 - (t : ℝ)) • S.toFun p + (t : ℝ) • S'.toFun p) =
          (t : ℝ) • (triangleWeight p • S.toFun p - triangleWeight p • S'.toFun p) := by
      module
    show dist (triangleWeight p • S.toFun p)
      (triangleWeight p • ((1 - (t : ℝ)) • S.toFun p + (t : ℝ) • S'.toFun p)) < ε
    rw [dist_eq_norm, e, norm_smul, Real.norm_of_nonneg t.2.1, ← dist_eq_norm]
    exact (mul_le_of_le_one_left dist_nonneg t.2.2).trans_lt (hS' p hp)

/-- **Orientations.**  The signs `sgn` are an orientation of the normal forms on the triangle with
the generic ends `a`, `b` and `c` in the sense of the proofs exactly if they are an official
orientation of the determinant line bundle of these operators. -/
theorem isTriangleModelSign_iff (ha : IsGeneric a) (hb : IsGeneric b) (hc : IsGeneric c)
    {sgn : (ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) → HeegaardFloer.StripBorder d → ℤ} :
    IsTriangleModelSign a b c sgn ↔
      DetOrientation.IsOrientation (fun S : Potential a b c => triangleModelOperator S.toFun)
        (triangleSections d) (triangleTargets d) (triangleForms d) fun S => sgn S.toFun := by
  constructor
  · refine fun h => ⟨DetOrientation.isFredholmFamily_of_realises (triangleSpaces d)
      (fun S => realises_triangleModelMap ha hb hc S.2)
      (fun S => isFredholm_triangleModelMap S.2 ha hb hc) (continuousOn_univ.1
        (continuousOn_triangleModelMap (fun S _ => S.2)
          (Potential.continuousOn_iff.1 continuous_id.continuousOn))),
      fun S f hf => h.eq_one_or S.1 f S.2 hf, fun S T γ f g σ hf hg hσ => ?_⟩
    have key := h.transport (fun τ => (γ.extend τ).toFun) f g σ (fun τ _ => (γ.extend τ).2)
      (Potential.continuousOn_iff.1 γ.continuous_extend.continuousOn)
      (by rwa [γ.extend_zero]) (by rwa [γ.extend_one]) hσ
    rwa [γ.extend_zero, γ.extend_one] at key
  · refine fun h => ⟨fun S f hS hf => h.eq_one_or ⟨S, hS⟩ f hf, fun S f g hS hf hg => ?_,
      fun S f g σ hS hc hf hg hσ => ?_⟩
    · refine (h.transport ⟨S, hS⟩ ⟨S, hS⟩ (Path.refl _) f g _ hf hg ?_).trans (mul_comm _ _)
      exact FarFloer.Taubes.transportSign_const (U0 := triangleSectionSubmodule d)
        (T0 := triangleTargetSubmodule d) (isLinearMap_triangleFieldOperator _ _) hg
    · have hc' : IsTriangleSupContinuous (fun t : unitInterval => S t) univ := fun τ₀ _ ε hε => by
        have h' := hc τ₀ τ₀.2 ε hε
        rw [nhdsWithin_eq_map_subtype_coe τ₀.2, eventually_map] at h'
        rwa [nhdsWithin_univ]
      let γ : Path (⟨S 0, hS 0 (left_mem_Icc.2 zero_le_one)⟩ : Potential a b c)
          ⟨S 1, hS 1 (right_mem_Icc.2 zero_le_one)⟩ :=
        { toFun := fun t => ⟨S t, hS t t.2⟩
          continuous_toFun := continuousOn_univ.1 (Potential.continuousOn_iff.2 hc')
          source' := rfl
          target' := rfl }
      refine h.transport _ _ γ f g σ hf hg
        (FloerAnalysis.Orientation.transportSign_congr (fun τ hτ u _ => ?_) hσ)
      rw [γ.extend_apply hτ]
      rfl

end Published2.Links.DetOrientation
