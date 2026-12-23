/-
The vector fields of an almost complex structure on the ends of a cobordism.
-/
import Canon.Lemmas.FurtherTheory.OrientedCurveDirection
import Canon.Lemmas.InstantonFloer.SurfaceTangent
import Canon.Lemmas.InstantonFloer.TangentField

/-!
# The vector fields on the ends of a cobordism

An almost complex structure on a cobordism of pairs `(ℝ × S³, S)` that is invariant under
translations on the two ends carries `∂/∂t` there to a vector whose part tangent to the sphere is a
vector field without zeros, and this field is tangent to the link of the end.  So every such
structure belongs to vector fields as in `AlmostComplexStructure`.

## Main result

* `SingularInstanton.exists_almostComplexStructure_iff`
-/

open scoped Manifold Quaternion ContDiff Topology RealInnerProductSpace
open Metric Matrix Filter Set

noncomputable section

namespace SingularInstanton

variable {S : Set (ℝ × ℍ[ℝ])} {J : Gram4}

/-- The tangent vectors of a surface at a point are the combinations of two independent ones. -/
theorem exists_eq_add_of_mem_tangentVectors (hS : IsSurface S) {p : ℝ × ℍ[ℝ]} (hp : p ∈ S)
    {u w c : Fin 4 → ℝ} (hu : u ∈ tangentVectors S p) (hw : w ∈ tangentVectors S p)
    (h : LinearIndependent ℝ ![u, w]) (hc : c ∈ tangentVectors S p) :
    ∃ a b : ℝ, c = a • u + b • w := by
  obtain ⟨U, ζ, hU, hζ⟩ := hS.2 p.1 p.2 (hS.1 p hp)
  rw [hζ.mem_tangentVectors_iff hS hp hU] at hu hw hc
  let L : (Fin 4 → ℝ) →ₗ[ℝ] ℂ :=
    { toFun := surfaceDeriv ζ p
      map_add' := surfaceDeriv_add_right ζ p
      map_smul' := surfaceDeriv_smul_right ζ p }
  have hL : LinearMap.range L = ⊤ := LinearMap.range_eq_top.2 fun z => hζ.2.2.2 p ⟨hp, hU⟩ z
  have h1 : Module.finrank ℝ (LinearMap.ker L) = 2 := by
    have h := L.finrank_range_add_finrank_ker
    rw [hL, finrank_top, Complex.finrank_real_complex, Module.finrank_fin_fun] at h
    omega
  have hs : Submodule.span ℝ (range ![u, w]) ≤ LinearMap.ker L := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    fin_cases i
    exacts [hu, hw]
  have h2 : c ∈ Submodule.span ℝ (range ![u, w]) := by
    rw [Submodule.eq_of_le_of_finrank_eq hs (by rw [finrank_span_eq_card h, h1, Fintype.card_fin])]
    exact hc
  obtain ⟨v, rfl⟩ := Submodule.mem_span_range_iff_exists_fun ℝ |>.1 h2
  exact ⟨v 0, v 1, by simp⟩

variable {n : ℕ} {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}

/-- The velocity of a link in the 3-sphere has components in the frame, not all of them zero. -/
theorem exists_components_link (i : Fin n) (θ : ℝ) : ∃ w : Fin 3 → ℝ, w ≠ 0 ∧
    HasDerivAt (fun s => toQuaternion (K i s)) (∑ k, w k • (toQuaternion (K i θ) * imUnit k)) θ ∧
      ∑ k, w k • (toQuaternion (K i θ) * imUnit k) =
        toQuaternion (deriv (fun s => (K i s : EuclideanSpace ℝ (Fin 4))) θ) := by
  have h1 (s : ℝ) : ‖toQuaternion (K i s)‖ = 1 :=
    (norm_toQuaternion _).trans (mem_sphere_zero_iff_norm.1 (K i s).2)
  have hγ : HasDerivAt (fun s => toQuaternion (K i s))
      (toQuaternion (deriv (fun s => (K i s : EuclideanSpace ℝ (Fin 4))) θ)) θ :=
    Quaternion.linearIsometryEquivTuple.symm.toContinuousLinearEquiv.hasFDerivAt.comp_hasDerivAt θ
      (FurtherTheory.differentiable_coe_link K i θ).hasDerivAt
  set v := toQuaternion (deriv (fun s => (K i s : EuclideanSpace ℝ (Fin 4))) θ)
  have hv : ⟪toQuaternion (K i θ), v⟫ = 0 := by
    have h2 := hγ.norm_sq.unique ((hasDerivAt_const θ (1 : ℝ)).congr_of_eventuallyEq
      (.of_forall fun s => by simp only [h1, one_pow]))
    simpa using h2
  have hv' := sum_inner_smul_mul_imUnit (h1 θ) hv
  refine ⟨fun k => ⟪v, toQuaternion (K i θ) * imUnit k⟫, fun h0 => ?_, hv'.symm ▸ hγ, hv'⟩
  refine FurtherTheory.deriv_coe_link_ne_zero K i θ
    (Quaternion.linearIsometryEquivTuple.symm.injective ((hv'.symm.trans ?_).trans
      (map_zero _).symm))
  exact Finset.sum_eq_zero fun k _ => by
    rw [show ⟪v, toQuaternion (K i θ) * imUnit k⟫ = 0 from congrFun h0 k, zero_smul]

/-- Where the surface is the cylinder over a link, the part of `J(∂/∂t)` tangent to the sphere is a
field tangent to the link. -/
theorem IsAlmostComplex.exists_tangentField (h : IsAlmostComplex S J) {t : ℝ}
    (hS : ∀ᶠ s in 𝓝 t, Prod.mk s ⁻¹' S = {x | ∃ i θ, x = toQuaternion (K i θ)}) :
    ∃ F : TangentField K, ∀ x, ‖x‖ = 1 → ∀ k : Fin 3, F.toFun k x = J t x k.succ 0 := by
  refine ⟨TangentField.ofComponents (fun k x => J t x k.succ 0) (fun k => ?_) (fun x hx => ?_)
    fun i θ => ?_, fun x hx k => TangentField.toFun_ofComponents _ _ _ _ k hx⟩
  · refine (h.contDiffOn k.succ 0).comp (contDiff_const.prodMk contDiff_id).contDiffOn
      fun x hx hx0 => ?_
    have h1 : ‖‖x‖⁻¹ • x‖ = 1 := mem_sphere_zero_iff_norm.1 hx
    simp [show x = 0 from hx0] at h1
  · by_contra h0
    push Not at h0
    have h1 := congrFun₂ (h.mul_self t x hx) 0 0
    rw [Matrix.mul_apply, Fin.sum_univ_succ] at h1
    simp only [h0, mul_zero, Finset.sum_const_zero, add_zero] at h1
    exact absurd (h1.symm ▸ mul_self_nonneg (J t x 0 0)) (by simp)
  · obtain ⟨w, hw0, hw, hw'⟩ := exists_components_link (K := K) i θ
    set x := toQuaternion (K i θ)
    have hmem : ∀ᶠ s in 𝓝 t, ∀ θ', (s, toQuaternion (K i θ')) ∈ S := hS.mono fun s hs θ' =>
      (Set.ext_iff.1 hs _).2 ⟨i, θ', rfl⟩
    have hp : (t, x) ∈ S := hmem.self_of_nhds θ
    have hu : Pi.single 0 1 ∈ tangentVectors S (t, x) := by
      refine ⟨fun s => (t + s, x), by simp, ?_, ?_⟩
      · have h1 := ((hasDerivAt_id (0 : ℝ)).const_add t).prodMk (hasDerivAt_const (0 : ℝ) x)
        simpa [ofComponents] using h1
      · have h1 : Tendsto (fun s : ℝ => t + s) (𝓝 0) (𝓝 t) := by
          simpa using (continuous_const_add t).tendsto (0 : ℝ)
        exact (h1.eventually hmem).mono fun s hs => hs θ
    have hv : vecCons 0 w ∈ tangentVectors S (t, x) := by
      refine ⟨fun s => (t, toQuaternion (K i (θ + s))), by simp [x], ?_, ?_⟩
      · have h1 := HasDerivAt.comp_const_add θ 0 (f := fun s => toQuaternion (K i s))
          (by simpa using hw)
        simpa [ofComponents] using (hasDerivAt_const (0 : ℝ) t).prodMk h1
      · exact .of_forall fun s => hmem.self_of_nhds _
    have hi : LinearIndependent ℝ ![Pi.single 0 1, vecCons 0 w] := by
      obtain ⟨k, hk⟩ := Function.ne_iff.1 hw0
      refine LinearIndependent.pair_iff.2 fun a b h => ?_
      have h0 := congrFun h 0
      have h2 := congrFun h k.succ
      simp at h0 h2
      exact ⟨h0, h2.resolve_right hk⟩
    obtain ⟨a, b, hab⟩ := exists_eq_add_of_mem_tangentVectors h.isSurface hp hu hv hi
      ((isAlmostComplex_iff.1 h).2.2.2 _ hp hu)
    refine ⟨b, ?_⟩
    rw [← hw', Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have h1 := congrFun hab k.succ
    simp only [mulVec_single_one, col_apply, Pi.add_apply, Pi.smul_apply, cons_val_succ,
      smul_eq_mul] at h1
    rw [h1]
    simp [mul_smul]

variable {n₁ n₀ : ℕ} {K₁ : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n₁}
  {K₀ : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n₀}

/-- **Every almost complex structure on a cobordism belongs to vector fields on the ends.**  The
structures of `AlmostComplexStructure S J₁ J₀`, for all fields `J₁` and `J₀` tangent to the links
`K₁` and `K₀`, are the almost complex structures on the pair `(ℝ × S³, S)` that are invariant under
translations on the two ends `t ≤ 0` and `1 ≤ t`, where `S` is the cylinder over `K₁` and `K₀`. -/
theorem exists_almostComplexStructure_iff :
    (∃ (J₁ : TangentField K₁) (J₀ : TangentField K₀) (j : AlmostComplexStructure S J₁ J₀),
        j.toFun = J) ↔
      IsAlmostComplex S J ∧
        HoldsAtEnds (fun t => Prod.mk t ⁻¹' S) (· = {x | ∃ i θ, x = toQuaternion (K₁ i θ)})
          (· = {x | ∃ i θ, x = toQuaternion (K₀ i θ)}) ∧
        HoldsAtEnds J (fun A => ∀ x, ‖x‖ = 1 → A x = J 0 x)
          fun A => ∀ x, ‖x‖ = 1 → A x = J 1 x := by
  constructor
  · rintro ⟨J₁, J₀, j, rfl⟩
    exact ⟨j.isAlmostComplex, j.surface_ends, j.invariant⟩
  · rintro ⟨h, hS, hJ⟩
    obtain ⟨J₁, h₁⟩ := h.exists_tangentField (K := K₁) (t := -1)
      ((gt_mem_nhds (by norm_num : (-1 : ℝ) < 0)).mono fun s hs => hS.1 s hs.le)
    obtain ⟨J₀, h₀⟩ := h.exists_tangentField (K := K₀) (t := 2)
      ((lt_mem_nhds (by norm_num : (1 : ℝ) < 2)).mono fun s hs => hS.2 s hs.le)
    exact ⟨J₁, J₀,
      { toFun := J
        surface_ends := hS
        isAlmostComplex := h
        invariant := hJ
        field₁ := fun x hx => ⟨1, one_pos, fun k => by
          rw [h₁ x hx, hJ.1 (-1) (by norm_num) x hx, one_mul]⟩
        field₀ := fun x hx => ⟨1, one_pos, fun k => by
          rw [h₀ x hx, hJ.2 2 (by norm_num) x hx, one_mul]⟩ }, rfl⟩

end SingularInstanton
