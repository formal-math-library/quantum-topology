import Canon.Lemmas.FurtherTheory.SymplecticKhovanov.Gradings.Frames
import Canon.Lemmas.FundamentalGroup.Sphere
import Canon.SymplecticKhovanov.Invariant.SpherePower
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.Topology.Homotopy.Product

/-!
# Gradings of simply connected Lagrangian submanifolds

A volume form does not vanish on the bases of a Lagrangian plane.  So the tangent planes of a
Lagrangian submanifold have a continuous squared phase, and the submanifold has a grading if it is
simply connected, as a product of two-spheres is.
-/

open Set Module EmbeddedKahler Filter Topology
open scoped InnerProductSpace

namespace FurtherTheory.SymplecticKhovanov

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {d : ℕ}

/-- A complex form of top degree that is not zero does not vanish on a real basis of a Lagrangian
plane. -/
theorem apply_ne_zero_of_isotropic {T : Submodule ℂ E} [FiniteDimensional ℂ T]
    (hT : finrank ℂ T = d) {η : E [⋀^Fin d]→ₗ[ℂ] ℂ} {w : Fin d → E} (hw : ∀ i, w i ∈ T)
    (hη : η w ≠ 0) {v : Fin d → E} (hv : LinearIndependent ℝ v) (hvT : ∀ i, v i ∈ T)
    (hω : ∀ i j, symplecticForm (v i) (v j) = 0) : η v ≠ 0 := by
  have hiso : ∀ x ∈ Submodule.span ℝ (range v), ∀ y ∈ Submodule.span ℝ (range v),
      (⟪x, y⟫_ℂ).im = 0 := fun x hx y hy => by
    obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun (R := ℝ)).1 hx
    obtain ⟨b, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun (R := ℝ)).1 hy
    simp only [sum_inner, inner_sum, ← Complex.coe_smul, inner_smul_left, inner_smul_right,
      Complex.conj_ofReal, Complex.im_sum, Complex.im_ofReal_mul]
    have h1 : ∀ i j, (⟪v i, v j⟫_ℂ).im = 0 := hω
    simp [h1]
  have hle : Submodule.span ℝ (range v) ≤ T.restrictScalars ℝ :=
    Submodule.span_le.2 (range_subset_iff.2 hvT)
  obtain ⟨e, he, heT, hev⟩ := exists_orthonormal_basis_of_isotropic hT hle
    (by rw [finrank_span_eq_card hv, Fintype.card_fin]) hiso
  have hspan : T ≤ Submodule.span ℂ (range v) := by
    rw [← heT, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    have h1 : e i ∈ Submodule.span ℝ (range v) := hev ▸ Submodule.subset_span (mem_range_self i)
    exact Submodule.span_le_restrictScalars ℝ ℂ (range v) h1
  let v' : Fin d → T := fun i => ⟨v i, hvT i⟩
  have htop : ⊤ ≤ Submodule.span ℂ (range v') := fun x _ => by
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun (R := ℂ)).1 (hspan x.2)
    exact (Submodule.mem_span_range_iff_exists_fun (R := ℂ)).2
      ⟨c, Subtype.ext (by simpa [v'] using hc)⟩
  let b : Basis (Fin d) ℂ T := basisOfTopLeSpanOfCardEqFinrank v' htop (by simp [hT])
  have hb : ⇑b = v' := coe_basisOfTopLeSpanOfCardEqFinrank ..
  intro h0
  let f := η.compLinearMap T.subtype
  have hf : f = 0 := (f.map_basis_eq_zero_iff b).1 (by rw [hb]; exact h0)
  exact hη (DFunLike.congr_fun hf fun i => (⟨w i, hw i⟩ : T))

/-- The squared phase of a submanifold is continuous. -/
theorem exists_continuousMap_phase_tangent [FiniteDimensional ℂ E] {L : Set E}
    (hL : HigherBord.IsSubmanifold d L) {η : E → E [⋀^Fin d]→ₗ[ℂ] ℂ}
    (hη : ContinuousOn (fun p : E × (Fin d → E) => η p.1 p.2)
      {p | p.1 ∈ L ∧ ∀ i, p.2 i ∈ tangent L p.1})
    (h0 : ∀ y ∈ L, ∀ v : Fin d → E, LinearIndependent ℝ v → (∀ i, v i ∈ tangent L y) →
      η y v ≠ 0) :
    ∃ f : C(L, Circle), ∀ y : L, HasSquaredPhase (η y) (tangent L y) (f y) := by
  refine exists_continuousMap_phase fun x => ?_
  obtain ⟨v, hv, h⟩ := exists_frame_tangent hL x
  have hmem : ∀ᶠ y : L in 𝓝 x, ((y : E), v y) ∈ {p : E × (Fin d → E) | p.1 ∈ L ∧
      ∀ i, p.2 i ∈ tangent L p.1} := h.mono fun y hy =>
    ⟨y.2, fun i => hy.2 ▸ Submodule.subset_span (mem_range_self i)⟩
  refine ⟨v, ?_, h.mono fun y hy => ⟨h0 y y.2 _ hy.1 fun i =>
    hy.2 ▸ Submodule.subset_span (mem_range_self i), hy⟩⟩
  exact (hη _ hmem.self_of_nhds).tendsto.comp (tendsto_nhdsWithin_iff.2
    ⟨(continuous_subtype_val.continuousAt.prodMk hv).tendsto, hmem⟩)

/-- A product of two-spheres is simply connected and locally path connected. -/
theorem simplyConnected_of_isSpherePower {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {n : ℕ} {L : Set V} (h : _root_.SymplecticKhovanov.IsSpherePower n L) :
    SimplyConnectedSpace L ∧ LocallyPathConnectedSpace L := by
  obtain ⟨f, g, hf, hg, hb, hi⟩ := h
  let S := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
  have : SimplyConnectedSpace S := EuclideanSpace.simplyConnectedSpace_sphere (n := 2) le_rfl
  have : LocallyPathConnectedSpace S :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2)) S
  have h1 : SimplyConnectedSpace (Fin n → S) := by
    rw [simply_connected_iff_paths_homotopic]
    refine ⟨inferInstance, fun x y => ⟨fun p q => ?_⟩⟩
    rw [← Path.Homotopic.pi_proj p, ← Path.Homotopic.pi_proj q]
    exact congrArg _ (funext fun i => Subsingleton.elim _ _)
  have h2 : LocallyPathConnectedSpace (Fin n → S) := inferInstance
  let e : (Fin n → S) ≃ₜ L :=
    { toFun := fun x => ⟨f fun i => (x i).1, hb.mapsTo fun i _ => (x i).2⟩
      invFun := fun y => fun i => ⟨g y i, (hi.1.mapsTo hb.surjOn y.2 : _) i trivial⟩
      left_inv := fun x => funext fun i => Subtype.ext
        (congrFun (hi.1 fun i _ => (x i).2 : g (f fun i => (x i).1) = fun i => (x i).1) i)
      right_inv := fun y => Subtype.ext (hi.2 y.2)
      continuous_toFun := by
        refine Continuous.subtype_mk (hf.continuous.comp ?_) _
        fun_prop
      continuous_invFun := by
        refine continuous_pi fun i => Continuous.subtype_mk ?_ _
        exact (continuous_apply i).comp (hg.continuous.comp continuous_subtype_val) }
  exact ⟨e.symm.toHomotopyEquiv.simplyConnectedSpace,
    e.isQuotientMap.locallyPathConnectedSpace⟩

/-- A simply connected submanifold has a grading, if the form does not vanish on the bases of its
tangent spaces. -/
theorem exists_isGrading [FiniteDimensional ℂ E] {L : Set E}
    (hL : HigherBord.IsSubmanifold d L) [SimplyConnectedSpace L] [LocallyPathConnectedSpace L]
    {η : E → E [⋀^Fin d]→ₗ[ℂ] ℂ}
    (hη : ContinuousOn (fun p : E × (Fin d → E) => η p.1 p.2)
      {p | p.1 ∈ L ∧ ∀ i, p.2 i ∈ tangent L p.1})
    (h0 : ∀ y ∈ L, ∀ v : Fin d → E, LinearIndependent ℝ v → (∀ i, v i ∈ tangent L y) →
      η y v ≠ 0) : ∃ θ : E → ℝ, IsGrading η L θ := by
  classical
  obtain ⟨f, hf⟩ := exists_continuousMap_phase_tangent hL hη h0
  obtain ⟨θ, hθ⟩ := exists_lift f
  have h1 : ∀ y : L, (if h : (y : E) ∈ L then θ ⟨y, h⟩ else 0) = θ y := fun y => dif_pos y.2
  refine ⟨fun y => if h : y ∈ L then θ ⟨y, h⟩ else 0, ?_, fun y hy => ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    exact θ.continuous.congr fun y => (h1 y).symm
  · have h2 := hf ⟨y, hy⟩
    rw [← hθ, ← h1] at h2
    exact h2

end FurtherTheory.SymplecticKhovanov
