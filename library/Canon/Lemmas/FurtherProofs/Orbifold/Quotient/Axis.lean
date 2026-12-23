/-
Quotients of the three-sphere by groups of rotations with a common axis.
-/
import Mathlib.RepresentationTheory.Character
import Canon.Lemmas.Manifold.Orientation.Sphere
import Canon.Lemmas.FurtherProofs.InstantonKnot.Euler.Wedge
import Canon.Lemmas.FurtherProofs.Orbifold.Hopf.InvariantMetric
import Canon.Lemmas.FurtherProofs.Orbifold.NearlyDouble
import Canon.Lemmas.FurtherProofs.Orbifold.Numbers.FixedPoint
import Canon.Lemmas.FurtherProofs.Orbifold.Quotient.Sphere
import Canon.Lemmas.FurtherProofs.Orbifold.Quotient.Stabilisers
import Canon.Lemmas.FurtherProofs.Orbifold.Quotient.Trivial

/-!
# Rotations with a common axis

A finite group of rotations of order two of Euclidean four-space acts on the three-sphere.  If it
keeps a point `e`, the quotient is an orbifold with at most two vertices, those under `e` and `-e`.
Euclidean space is a part of the cylinder over the sphere, in which the time is the coordinate in
the direction `e`.  So its quotient is a part of the cylinder over that orbifold.

## Main results

* `FurtherProofs.Orbifold.exists_axisQuotient`: the quotient of the three-sphere.
* `FurtherProofs.Orbifold.exists_axisChart`: the part of the cylinder.
-/

open scoped ContDiff Quaternion RealInnerProductSpace Topology
open Metric Module Manifold Set

namespace FurtherProofs.Orbifold

open OrbifoldSpace

/-- Rotations of order two of a space of dimension four which keep a vector have trace zero. -/
private theorem trace_eq_zero {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (hV : finrank ℝ V = 4) {a : V →ₗ[ℝ] V} (ha : ∀ v, a (a v) = v) (hdet : a.det = 1)
    (h : ∃ v, a v ≠ v) {e : V} (he0 : e ≠ 0) (he : a e = e) : LinearMap.trace ℝ V a = 0 := by
  have key {b : V →ₗ[ℝ] V} (hb : ∀ v, b (b v) = v) (hdet : b.det = 1) (h : ∃ v, b v ≠ v) :
      LinearMap.trace ℝ V b ≤ 0 := by
    have h1 : LinearMap.IsProj (LinearMap.eqLocus b LinearMap.id)
        ((1 / 2 : ℝ) • (LinearMap.id + b)) := by
      refine ⟨fun v => ?_, fun v (hv : b v = v) => ?_⟩
      · show b ((1 / 2 : ℝ) • (v + b v)) = (1 / 2 : ℝ) • (v + b v)
        rw [map_smul, map_add, hb, add_comm]
      · show (1 / 2 : ℝ) • (v + b v) = v
        rw [hv]
        module
    have h2 := h1.trace
    rw [map_smul, map_add, LinearMap.trace_id, hV, smul_eq_mul] at h2
    have h3 := finrank_eqLocus_add_two_le hb hdet h
    rw [hV] at h3
    have h4 : (finrank ℝ (LinearMap.eqLocus b LinearMap.id) : ℝ) ≤ 2 := by
      exact_mod_cast Nat.le_of_add_le_add_right h3
    push_cast at h2
    linarith
  refine le_antisymm (key ha hdet h) ?_
  have h1 := key (b := -a) (fun v => by simp [ha]) (by
    rw [← neg_one_smul ℝ a, LinearMap.det_smul, hV, hdet]
    norm_num) ⟨e, fun h => he0 ?_⟩
  · rwa [map_neg, neg_nonpos] at h1
  · have h2 : (2 : ℝ) • e = 0 := by
      rw [two_smul]
      nth_rw 1 [← h, LinearMap.neg_apply, he]
      exact neg_add_cancel e
    simpa using h2

/-- The order of a finite group of rotations of order two of Euclidean four-space which keep a
vector divides four. -/
private theorem card_dvd_four
    {G : Subgroup (EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4))} [Finite G]
    (hG : ∀ g : G, g * g = 1 ∧ LinearMap.det (g.1.toLinearEquiv :
      EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4)) = 1)
    {e : EuclideanSpace ℝ (Fin 4)} (he0 : e ≠ 0) (he : ∀ g : G, g.1 e = e) : Nat.card G ∣ 4 := by
  classical
  have := Fintype.ofFinite G
  let ρ : Representation ℝ G (EuclideanSpace ℝ (Fin 4)) :=
    { toFun := fun g => g.1.toLinearEquiv, map_one' := rfl, map_mul' := fun _ _ => rfl }
  have h0 : (Nat.card G : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Nat.card_pos.ne'
  let _ := invertibleOfNonzero h0
  have h1 := ρ.card_inv_mul_sum_char_eq_finrank
  rw [Finset.sum_eq_single 1 (fun g _ hg => ?_) (by simp), ρ.char_one, finrank_euclideanSpace_fin,
    inv_mul_eq_iff_eq_mul₀ h0] at h1
  · exact ⟨_, by exact_mod_cast h1⟩
  · refine trace_eq_zero finrank_euclideanSpace_fin (fun v => ?_) (hG g).2 ?_ he0 (he g)
    · exact DFunLike.congr_fun (congrArg Subtype.val (hG g).1) v
    · by_contra! h2
      exact hg (Subtype.ext (LinearIsometryEquiv.ext h2))

/-- A rotation of order two of Euclidean four-space which keeps two independent vectors is the
reflection in their span. -/
private theorem eq_reflection_of_involutive
    {g : EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4)}
    (hg : g * g = 1) (hdet : LinearMap.det (g.toLinearEquiv :
      EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4)) = 1) (h1 : g ≠ 1)
    {e u : EuclideanSpace ℝ (Fin 4)} (heu : LinearIndependent ℝ ![e, u]) (he : g e = e)
    (hu : g u = u) : g = (Submodule.span ℝ {e, u}).reflection := by
  set W := Submodule.span ℝ {e, u}
  have hgg (v) : g (g v) = v := DFunLike.congr_fun hg v
  set Z := LinearMap.eqLocus (g.toLinearEquiv :
    EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4)) LinearMap.id
  have hWZ : W = Z := by
    refine Submodule.eq_of_le_of_finrank_le (Submodule.span_le.2 ?_) ?_
    · rintro _ (rfl | rfl)
      exacts [he, hu]
    · have h2 : finrank ℝ Z + 2 ≤ finrank ℝ (EuclideanSpace ℝ (Fin 4)) :=
        finrank_eqLocus_add_two_le hgg hdet (by
          by_contra! h2
          exact h1 (LinearIsometryEquiv.ext h2))
      have h3 := finrank_span_eq_card heu
      rw [Matrix.range_cons_cons_empty, Fintype.card_fin] at h3
      rw [finrank_euclideanSpace_fin] at h2
      exact (Nat.le_of_add_le_add_right h2).trans_eq h3.symm
  have hW {a} (ha : a ∈ W) : g a = a := (hWZ ▸ ha : a ∈ Z)
  refine LinearIsometryEquiv.ext fun v => ?_
  have h2 : v - W.starProjection v ∈ Wᗮ := W.sub_starProjection_mem_orthogonal v
  have h3 : g (v - W.starProjection v) + (v - W.starProjection v) = 0 := by
    refine Submodule.disjoint_def.1 W.orthogonal_disjoint _ ?_ (add_mem ?_ h2)
    · rw [hWZ]
      show g (g _ + _) = g _ + _
      rw [map_add, hgg, add_comm]
    · intro a ha
      rw [← hW ha, g.inner_map_map]
      exact h2 a ha
  rw [W.reflection_apply, ← sub_eq_zero, ← h3, map_sub, hW (W.starProjection_apply_mem v)]
  abel

/-- Off the points `e` and `-e` which all rotations keep, at most two rotations keep a point. -/
private theorem encard_stabilizer_le
    {G : Subgroup (EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4))}
    (hG : ∀ g : G, g * g = 1 ∧ LinearMap.det (g.1.toLinearEquiv :
      EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4)) = 1)
    {e y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} (he : ∀ g : G, g.1 e = e) (h1 : y ≠ e)
    (h2 : y ≠ -e) :
    letI := sphereAction G
    (MulAction.stabilizer G y : Set G).encard ≤ 2 := by
  let _ := sphereAction G
  have h3 : LinearIndependent ℝ ![(e : EuclideanSpace ℝ (Fin 4)), y] := by
    refine (LinearIndependent.pair_iff' (ne_zero_of_mem_unit_sphere e)).2 fun a ha => ?_
    have h4 := congrArg norm ha
    rw [norm_smul, norm_eq_of_mem_sphere, norm_eq_of_mem_sphere, mul_one, Real.norm_eq_abs] at h4
    obtain rfl | rfl := eq_or_eq_neg_of_abs_eq h4
    · exact h1 (Subtype.ext (by rw [← ha, one_smul]))
    · exact h2 (Subtype.ext (by rw [← ha, neg_one_smul]; rfl))
  have h4 : Subtype.val '' (MulAction.stabilizer G y : Set G) ⊆
      {1, (Submodule.span ℝ {(e : EuclideanSpace ℝ (Fin 4)), ↑y}).reflection} := by
    rintro _ ⟨g, hg, rfl⟩
    refine or_iff_not_imp_left.2 fun h1 => ?_
    exact eq_reflection_of_involutive (congrArg Subtype.val (hG g).1) (hG g).2 h1 h3 (he g)
      (congrArg Subtype.val hg)
  rw [← Subtype.val_injective.encard_image]
  refine (encard_le_encard h4).trans ((encard_insert_le _ _).trans_eq ?_)
  rw [encard_singleton, one_add_one_eq_two]

/-- **The quotient of the three-sphere** by a finite group of rotations of order two which keep the
point `e`, with a bundle over it. -/
theorem exists_axisQuotient
    {G : Subgroup (EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4))} [Finite G]
    (hG : ∀ g : G, g * g = 1 ∧ LinearMap.det (g.1.toLinearEquiv :
      EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4)) = 1)
    {e : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} (he : ∀ g : G, g.1 e = e)
    {U : G → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} (hU : ∀ g k q, U (g * k) q = U g (U k q))
    (hUm : ∀ g p q, U g (p * q) = U g p * U g q) :
    ∃ (Y : Type) (_ : TopologicalSpace Y) (_ : CompactSpace Y) (_ : T2Space Y)
      (_ : OrbifoldSpace (𝓡 3) Y) (_ : IsNearlyDouble (𝓡 3) Y) (T : MetricFrame (𝓡 3) Y 3)
      (F : QuaternionBundle T)
      (ψ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ Cover (𝓡 3) Y)
      (R : Cover (𝓡 3) Y → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]),
        (∀ u v, proj (ψ u) = proj (ψ v) ↔ ∃ g : G, sphereEquiv g.1 u = v) ∧
        (∀ z p q, R z (p * q) = R z p * R z q) ∧
        (∀ z s, F.cover.IsSmoothAt s z ↔
          ContMDiffAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun z => R z (s z)) z) ∧
        ∀ (g : G) u, (∀ k : G, sphereEquiv k.1 u = u → k = 1) →
          ∀ q, R (ψ (sphereEquiv g.1 u)) q = U g (R (ψ u) q) := by
  classical
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  let _ := sphereAction G
  have h := isFiniteQuotient_sphere (n := 3) G
  have := h.continuousConstSMul
  obtain ⟨T, -, hT⟩ := exists_forall_isIsometry h (sphereOrientation 3) (fun g =>
    (preserves_sphereEquiv_iff 3 g.1).2 (by rw [(hG g).2]; exact one_pos))
      finrank_euclideanSpace_fin three_pos
  let _ := h.orbifoldSpace
  refine ⟨_, inferInstance, inferInstance, inferInstance, h.orbifoldSpace,
    ⟨h.isSharp, fun y => (h.hasOrderAt y).of_dvd ((Subgroup.card_subgroup_dvd_card _).trans
      (card_dvd_four hG (ne_zero_of_mem_unit_sphere e) he)),
      {Quotient.mk _ e, Quotient.mk _ (-e)}, toFinite _, fun y hy => h.isDoubleAt ?_⟩,
    IsFiniteQuotient.metricFrame hT,
    IsFiniteQuotient.quaternionBundle (F := InstantonKnot.QuaternionBundle.trivial T)
      (IsFiniteQuotient.isAction_trivial hT hU) fun g _ => hUm g,
    Diffeomorph.refl (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∞, fun z => U (h.base z),
    fun u v => h.eq_iff, fun z => hUm _, fun z s => ?_, fun g u hu q => ?_⟩
  · exact encard_stabilizer_le hG he (fun h1 => hy (.inl (congrArg _ h1)))
      fun h1 => hy (.inr (congrArg _ h1))
  · exact IsFiniteQuotient.IsAction.isSmoothAt_coverBundle
      (hU := IsFiniteQuotient.isAction_trivial hT hU)
  · have h1 : U (h.base (g • u)) q = U g (U (h.base u) q) := by
      rw [h.base_smul (.inl hu), hU]
    exact h1

/-- **Euclidean space is a part of the cylinder over its unit sphere**: the coordinate in the
direction `e` is the time, and the other ones are those of the central projection.  Rotations which
keep `e` act on the sphere. -/
theorem exists_axisChart {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {n : ℕ}
    [Fact (finrank ℝ V = n + 1)] (e : sphere (0 : V) 1) :
    ∃ θ : OpenPartialHomeomorph V (ℝ × sphere (0 : V) 1), θ.source = univ ∧ (θ 0).2 = e ∧
      ContMDiff 𝓘(ℝ, V) (𝓘(ℝ, ℝ).prod (𝓡 n)) ∞ θ ∧
      ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ, V) ∞ θ.symm θ.target ∧
      ∀ g : V ≃ₗᵢ[ℝ] V, g e = e → ∀ v, θ (g v) = ((θ v).1, sphereEquiv g (θ v).2) := by
  let c (v : V) : V := v - (⟪(e : V), v⟫ - 1) • (e : V)
  have hee : ⟪(e : V), e⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere, one_pow]
  have hec (v : V) : ⟪(e : V), c v⟫ = 1 := by
    simp only [c, inner_sub_right, inner_smul_right, hee]
    ring
  have hc0 (v : V) : ‖c v‖ ≠ 0 := fun h => by
    have h1 := hec v
    rw [norm_eq_zero.1 h, inner_zero_right] at h1
    exact zero_ne_one h1
  have hc1 (v : V) : ‖c v‖⁻¹ • c v ∈ sphere (0 : V) 1 := by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (hc0 v)]
  have hcs : ContDiff ℝ ∞ c := contDiff_id.sub
    (((contDiff_const.inner ℝ contDiff_id).sub contDiff_const).smul contDiff_const)
  have h1 : ContMDiff 𝓘(ℝ, V) (𝓘(ℝ, ℝ).prod (𝓡 n)) ∞
      (fun v => (⟪(e : V), v⟫, (⟨‖c v‖⁻¹ • c v, hc1 v⟩ : sphere (0 : V) 1))) :=
    (contDiff_const.inner ℝ contDiff_id).contMDiff.prodMk (ContMDiff.codRestrict_sphere
      ((((hcs.norm ℝ fun v => norm_ne_zero_iff.1 (hc0 v)).inv hc0).smul hcs).contMDiff) hc1)
  have h2 : ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ, V) ∞
      (fun p : ℝ × sphere (0 : V) 1 => ⟪(e : V), p.2⟫⁻¹ • (p.2 : V) + (p.1 - 1) • (e : V))
      {p | 0 < ⟪(e : V), p.2⟫} := by
    have h2 : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ, V) ∞ fun p : ℝ × sphere (0 : V) 1 => (p.2 : V) :=
      contMDiff_coe_sphere.comp contMDiff_snd
    have h3 : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × sphere (0 : V) 1 =>
        ⟪(e : V), p.2⟫ := (innerSL ℝ (e : V)).contDiff.contMDiff.comp h2
    exact (h3.contMDiffOn.inv₀ fun p hp => ne_of_gt hp).smul h2.contMDiffOn |>.add
      ((contMDiff_fst.sub contMDiff_const).smul contMDiff_const).contMDiffOn
  refine ⟨{ toFun v := (⟪(e : V), v⟫, ⟨‖c v‖⁻¹ • c v, hc1 v⟩)
            invFun p := ⟪(e : V), p.2⟫⁻¹ • (p.2 : V) + (p.1 - 1) • (e : V)
            source := univ
            target := {p | 0 < ⟪(e : V), p.2⟫}
            map_source' v _ := ?_
            map_target' _ _ := trivial
            left_inv' v _ := ?_
            right_inv' p hp := ?_
            open_source := isOpen_univ
            open_target := ?_
            continuousOn_toFun := h1.continuous.continuousOn
            continuousOn_invFun := h2.continuousOn }, rfl, ?_, h1, h2, fun g hg v => ?_⟩
  · show 0 < ⟪(e : V), ‖c v‖⁻¹ • c v⟫
    rw [inner_smul_right, hec, mul_one]
    exact inv_pos.2 ((norm_nonneg _).lt_of_ne' (hc0 v))
  · show ⟪(e : V), ‖c v‖⁻¹ • c v⟫⁻¹ • (‖c v‖⁻¹ • c v) + (⟪(e : V), v⟫ - 1) • (e : V) = v
    rw [inner_smul_right, hec, mul_one, inv_inv, smul_inv_smul₀ (hc0 v)]
    exact sub_add_cancel _ _
  · have hp' : 0 < ⟪(e : V), p.2⟫ := hp
    have h3 : ⟪(e : V), ⟪(e : V), p.2⟫⁻¹ • (p.2 : V) + (p.1 - 1) • (e : V)⟫ = p.1 := by
      rw [inner_add_right, inner_smul_right, inner_smul_right, hee, inv_mul_cancel₀ hp'.ne']
      ring
    have h4 : c (⟪(e : V), p.2⟫⁻¹ • (p.2 : V) + (p.1 - 1) • (e : V)) =
        ⟪(e : V), p.2⟫⁻¹ • (p.2 : V) := by
      simp only [c, h3, add_sub_cancel_right]
    refine Prod.ext h3 (Subtype.ext ?_)
    dsimp only
    rw [h4, norm_smul, norm_eq_of_mem_sphere, mul_one, norm_inv, inv_inv,
      Real.norm_of_nonneg hp'.le, smul_inv_smul₀ hp'.ne']
  · exact isOpen_lt continuous_const (continuous_const.inner
      (continuous_subtype_val.comp continuous_snd))
  · refine Subtype.ext ?_
    show ‖c 0‖⁻¹ • c 0 = e
    have h3 : c 0 = e := by simp [c]
    rw [h3, norm_eq_of_mem_sphere, inv_one, one_smul]
  · have h3 : ⟪(e : V), g v⟫ = ⟪(e : V), v⟫ := by
      rw [← g.inner_map_map (e : V) v, hg]
    have h4 : c (g v) = g (c v) := by
      simp only [c, h3, map_sub, map_smul, hg]
    refine Prod.ext h3 (Subtype.ext ?_)
    show ‖c (g v)‖⁻¹ • c (g v) = g (‖c v‖⁻¹ • c v)
    rw [h4, g.norm_map, map_smul]

end FurtherProofs.Orbifold
