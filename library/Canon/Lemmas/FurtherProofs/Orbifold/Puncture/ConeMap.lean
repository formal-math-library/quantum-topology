/-
Isometries near a point at which an orbifold is a cone.
-/
import Canon.Lemmas.Manifold.CutSurgeryModel
import Canon.Lemmas.FurtherProofs.Orbifold.Companion.Equations
import Canon.Lemmas.FurtherProofs.Orbifold.Puncture.Cone

/-!
# Isometries carry cones to cones

## Main results

* `FurtherProofs.Orbifold.OrbifoldSpace.IsLift.exists_rays`: coordinates in which the lines of an
  end are rays are carried by diffeomorphisms.
* `FurtherProofs.Orbifold.QuaternionBundle.IsConeAt.map`
-/

open scoped Manifold ContDiff Quaternion Topology Matrix
open Set Filter
open FurtherProofs.PropertyP (FormSpace)
open FurtherProofs.InstantonKnot (formMap formMap_apply_eq formMap_formMap formMap_one_id
  re_apply_of_map_mul)

/-- **Rays are carried**: in the coordinates `P` the lines of an end are rays from its limit `x`,
and the map `j` has a lift near `x`. -/
theorem FurtherProofs.Orbifold.OrbifoldSpace.IsLift.exists_rays {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M]
    {E₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [FiniteDimensional ℝ E₀] {H₀ : Type*}
    [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ E₀ H₀} {M₀ : Type*} [TopologicalSpace M₀]
    [OrbifoldSpace I₀ M₀] [T2Space M₀] {j : OpenPartialHomeomorph M₀ M} {x : M₀}
    {e : OpenPartialHomeomorph (Cover I₀ M₀) (Cover I M)} (he : OrbifoldSpace.IsLift j x e)
    {P : EuclideanSpace ℝ (Fin 4) → Cover I₀ M₀}
    (hP : _root_.IsLocalDiffeomorphAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) I₀ ∞ P 0) {N : Type*}
    {c : ℝ × N → M₀} (hc : Tendsto c (comap Prod.fst atTop) (𝓝 x)) {r : ℝ}
    (h : ∀ θ, ‖θ‖ = 1 → ∃ y, ∀ t, 0 < t → proj (P ((r * Real.exp (-t)) • θ)) = c (t, y)) :
    ∃ P' : EuclideanSpace ℝ (Fin 4) → Cover I M,
      _root_.IsLocalDiffeomorphAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) I ∞ P' 0 ∧ ∀ θ, ‖θ‖ = 1 →
        ∃ y, ∀ t, 0 < t → proj (P' ((r * Real.exp (-t)) • θ)) = j (c (t, y)) := by
  have hx : proj (P 0) = x := by
    obtain ⟨y, hy⟩ := h (EuclideanSpace.single 0 1) (by simp)
    refine tendsto_nhds_unique (f := fun t : ℝ => c (t, y)) (l := atTop) ?_
      (hc.comp (tendsto_comap_iff.2 tendsto_id))
    have h1 := (Real.tendsto_exp_neg_atTop_nhds_zero.const_mul r).smul_const
      (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 4))
    rw [mul_zero, zero_smul] at h1
    refine ((continuous_proj.tendsto _).comp (hP.contMDiffAt.continuousAt.tendsto.comp
      h1)).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with t ht using hy t ht
  let m := base (P 0)
  let e' := (move m).symm ≫ₕ e
  have h1 : (move m).symm (P 0) = lift x := by
    rw [← hx, ← (move m).left_inv (OrbifoldSpace.lift_mem_source (P 0)), move_base]
  have h2 : P 0 ∈ e'.source := by
    refine ⟨?_, ?_⟩
    · rw [← move_base (P 0)]
      exact (move m).map_source (OrbifoldSpace.lift_mem_source (P 0))
    · change (move m).symm (P 0) ∈ e.source
      rw [h1]
      exact he.lift_mem_source
  have h3 {v : Cover I₀ M₀} (hv : v ∈ e'.source) : proj (e' v) = j (proj v) := by
    refine (he.proj_apply hv.2).trans (congrArg j ?_)
    change proj ((move m).symm v) = proj v
    rw [← proj_move m ((move m).map_target hv.1), (move m).right_inv hv.1]
  have h4 : _root_.IsLocalDiffeomorphAt I₀ I ∞ e' (P 0) :=
    ⟨{ toPartialEquiv := e'.toPartialEquiv
       open_source := e'.open_source
       open_target := e'.open_target
       contMDiffOn_toFun := he.contMDiffOn.comp ((contMDiffOn_move_symm m).mono fun v hv => hv.1)
         fun v hv => hv.2
       contMDiffOn_invFun := (contMDiffOn_move m).comp (he.contMDiffOn_symm.mono fun v hv => hv.1)
         fun v hv => hv.2 }, h2, fun _ _ => rfl⟩
  classical
  refine ⟨fun v => if P v ∈ e'.source then e' (P v) else lift (j (proj (P v))),
    (hP.comp (hg := h4)).congr_of_eventuallyEq ?_,
    fun θ hθ => (h θ hθ).imp fun y hy t ht => ?_⟩
  · filter_upwards [hP.contMDiffAt.continuousAt.preimage_mem_nhds (e'.open_source.mem_nhds h2)]
      with v hv using if_pos hv
  · refine Eq.trans ?_ (congrArg j (hy t ht))
    beta_reduce
    split_ifs with hv
    exacts [h3 hv, proj_lift _]

namespace FurtherProofs.Orbifold.QuaternionBundle

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*}
  [TopologicalSpace M] [OrbifoldSpace I M] [T2Space M]
  {E₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [FiniteDimensional ℝ E₀]
  {H₀ : Type*} [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ E₀ H₀} [I₀.Boundaryless] {M₀ : Type*}
  [TopologicalSpace M₀] [OrbifoldSpace I₀ M₀] [T2Space M₀]
  {T : MetricFrame I M 4} {T₀ : MetricFrame I₀ M₀ 4} {F : QuaternionBundle T}
  {F₀ : QuaternionBundle T₀} {j : OpenPartialHomeomorph M₀ M} {U : M₀ → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
  {B : M₀ → Matrix (Fin 4) (Fin 4) ℝ} {b : M₀ → FormSpace} {q : M₀} {K : Set M₀}

omit [T2Space M₀] in
/-- On a compact set a connection is carried along an isomorphism of bundles. -/
private theorem IsBundleMap.exists_isConnection (h : F₀.IsBundleMap F j U B b)
    (hj : T₀.IsPositive T j) (hK : IsCompact K) (hKj : K ⊆ j.source) {A₀ : M₀ → FormSpace}
    (hA₀ : F₀.IsConnection A₀) :
    ∃ A, F.IsConnection A ∧ ∀ x ∈ K, formMap (B x) (U x).symm (A (j x)) + b x = A₀ x := by
  have h2 := h.symm hj
  obtain ⟨A, hA, hAC⟩ := exists_isConnection_eqOn (F := F)
    (hK.image_of_continuousOn (j.continuousOn.mono hKj)).isClosed j.open_target
    (image_subset_iff.2 fun x hx => j.map_source (hKj hx))
    (A := fun y => formMap (B (j.symm y))⁻¹ (U (j.symm y)).symm.symm (A₀ (j.symm y)) +
      -formMap (B (j.symm y))⁻¹ (U (j.symm y) : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (b (j.symm y))) fun y hy => by
    refine ⟨(h2.isSmoothAt_form hy (hA₀.1.isSmoothAt _)).add (h2.isSmoothAt_shift hy), fun i => ?_⟩
    have h3 := h2.re_eq_zero y i
    rw [PiLp.add_apply, Quaternion.re_add, h3, add_zero, formMap_apply_eq,
      LinearIsometryEquiv.symm_symm, re_apply_of_map_mul (h.map_mul _)]
    exact InstantonKnot.QuaternionBundle.re_sum_eq_zero fun l => by simp [hA₀.2]
  refine ⟨A, hA, fun x hx => ?_⟩
  have h3 : ((U x).symm : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) ∘L (U x : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) = .id ℝ _ := by
    ext1 p
    exact (U x).symm_apply_apply p
  rw [hAC (mem_image_of_mem j hx)]
  beta_reduce
  rw [j.left_inv (hKj hx), LinearIsometryEquiv.symm_symm, ← sub_eq_add_neg, ← map_sub,
    formMap_formMap, Matrix.mul_nonsing_inv _ (h.det_pos hj (hKj hx)).ne'.isUnit, h3,
    formMap_one_id]
  exact sub_add_cancel _ _

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {N : SliceDatum J} {c : OpenPartialHomeomorph (ℝ × N.Slice) M₀}
  {r : ℝ}

/-- **Isometries carry cones to cones**: `j` is an isometry under an isomorphism of bundles, and
its domain contains a compact set with the cone and its apex. -/
theorem IsConeAt.map (hc : F₀.IsConeAt N q c r) (hjT : T₀.IsIsometry T j)
    (h : F₀.IsBundleMap F j U B b) (hK : IsCompact K) (hKj : K ⊆ j.source) (hcK : c.target ⊆ K)
    (hq : q ∈ K) : F.IsConeAt N (j q) (c ≫ₕ j) r := by
  have hs : (c ≫ₕ j).source = c.source :=
    inter_eq_left.2 fun p hp => hKj (hcK (c.map_source hp))
  have hp (p : ℝ × N.Slice) : p ∈ c.source ↔ 0 < p.1 := by rw [hc.source_eq]; rfl
  have hcj {p : ℝ × N.Slice} (h0 : 0 < p.1) : c p ∈ K := hcK (c.map_source ((hp p).2 h0))
  refine ⟨hs.trans hc.source_eq, ?_, fun R => ?_, ?_, ?_, hc.radius_pos, ?_, ?_⟩
  · intro h1
    obtain ⟨y, hy, hyq⟩ : ∃ y ∈ c.target, j y = j q :=
      ⟨j.symm (j q), h1.2, j.right_inv (j.map_source (hKj hq))⟩
    exact hc.notMem (j.injOn (hKj (hcK hy)) (hKj hq) hyq ▸ hy)
  · have h1 := j.image_mem_nhds (hKj hq) (hc.mem_nhds R)
    rwa [image_insert_eq, image_image] at h1
  · exact (j.continuousAt (hKj hq)).tendsto.comp hc.tendsto
  · exact hc.isPositive.trans hjT.isPositive
  · obtain ⟨P, hP, hPc⟩ := hc.exists_rays
    obtain ⟨e, he, -⟩ := hjT q (hKj hq)
    exact he.exists_rays hP hc.tendsto hPc
  · obtain ⟨U₀, B₀, b₀, h0, hB₀, A₀, β, hA₀, hβ⟩ := hc.exists_static
    obtain ⟨A, hA, hA'⟩ := h.exists_isConnection hjT.isPositive hK hKj hA₀
    refine ⟨_, _, _, h0.trans h, fun p hp0 => ?_, A, β, hA, fun p hp0 => ?_⟩
    · have h1 := h.mem_specialOrthogonalGroup hjT (hKj (hcj hp0))
      rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (B (c p)),
        mul_eq_one_comm.1 (InstantonKnot.transpose_mul_of_mem h1), one_mul, hB₀ p hp0]
    · rw [← hβ p hp0, ← hA' (c p) (hcj hp0), map_add, formMap_formMap, add_assoc,
        add_comm (b₀ p)]
      rfl

end FurtherProofs.Orbifold.QuaternionBundle
