/-
Maps to the circle on the exterior of a knot.
-/
import Canon.Lemmas.Knot.ExteriorRetraction
import Canon.Lemmas.Knot.LinkFilling
import Canon.Lemmas.Knot.TubeExteriorMap
import Canon.Lemmas.FurtherProofs.InstantonKnot.Crossings.CircleClass
import Canon.Sutured.KnotExterior

/-!
# Maps to the circle on the exterior of a knot

The meridians of a knot of the 3-sphere generate the fundamental group of its complement up to
conjugation.  So the class of a map from the exterior to the circle is given by its degree on a
meridian.

## Main results

* `InstantonKnot.exists_log_complement`: a map of degree zero on a meridian has a logarithm.
* `InstantonKnot.sameClassOn_of_turnsPositively`: two maps which turn once, positively, round the
  meridians have one class.
* `InstantonKnot.sameClassOn_comp_of_turnsPositively`: the same for two exteriors of one knot.
-/

open Set Function Topology Knot
open scoped Manifold ContDiff unitInterval

noncomputable section

namespace FurtherProofs.InstantonKnot

attribute [local instance] Manifold.fact_finrank_euclideanSpace_succ

section General

variable {Z : Type*} [TopologicalSpace Z] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Z] [T2Space Z]
  {K : Link (𝓡 3) Z 1}

/-- A parallel of a tube, as a loop in the complement of the knot. -/
private def parallelPath (T : Tube K) {b : K.complement}
    (hb : (b : Z) = T 0 (0, 1)) : Path b b where
  toFun s := ⟨T 0 (2 * Real.pi * s, 1), T.mem_complement 0 _ one_ne_zero⟩
  continuous_toFun := ((T.continuous 0).comp (by fun_prop)).subtype_mk _
  source' := Subtype.ext (by simp [hb])
  target' := Subtype.ext (by
    rw [hb, ← T.periodic 0 0 1]
    simp)

/-- A map to the circle turns equally often round the meridians of two tubes. -/
theorem degree_meridian_eq [IsManifold (𝓡 3) ∞ Z] {oZ : Manifold.Orientation (𝓡 3) Z}
    {T T' : Tube K} (hT : T.PreservesOrientation oZ) (hT' : T'.PreservesOrientation oZ)
    {c c' : C(Circle, K.complement)} (hc : ∀ z : Circle, (c z : Z) = T 0 (0, z))
    (hc' : ∀ z : Circle, (c' z : Z) = T' 0 (0, z))
    (f : C(K.complement, Circle)) : Circle.degree (f.comp c) = Circle.degree (f.comp c') := by
  have hexp (s : I) : ((Circle.exp (2 * Real.pi * s) : Circle) : ℂ) =
      Complex.exp (2 * Real.pi * s * Complex.I) := by
    rw [Circle.coe_exp]
    push_cast
    rfl
  obtain ⟨k, γ, h, -⟩ := T.exists_path_meridian_parallel T' hT hT' 0
    (FundamentalGroup.circleLoop c) (parallelPath T ((hc 1).trans (by simp)))
    (FundamentalGroup.circleLoop c') (parallelPath T' ((hc' 1).trans (by simp)))
    (fun s => (hc _).trans (by rw [hexp])) (fun s => rfl) (fun s => (hc' _).trans (by rw [hexp]))
    fun s => rfl
  exact FundamentalGroup.RepresentsLoop.degree_comp_eq ⟨γ, h⟩
    (FundamentalGroup.representsLoop_circleClass c') f

open Sutured.SuturedManifold

variable {M : Type*} [TopologicalSpace M] {j : M → Z} {T : Tube K} {g : M → ℂ}

/-- A map to the circle on the exterior of a knot extends to the complement. -/
theorem exists_extension_complement (hj : IsEmbedding j) (hr : range j = T.exterior)
    (hg : Continuous g) (hn : ∀ x, ‖g x‖ = 1) :
    ∃ f : C(K.complement, Circle), ∀ (x : K.complement) y, x.1 = j y → (f x : ℂ) = g y := by
  let e : M ≃ₜ T.exterior := hj.toHomeomorph.trans (Homeomorph.setCongr hr)
  refine ⟨⟨fun x => ⟨g (e.symm (T.exteriorRetraction x)), mem_sphere_zero_iff_norm.2 (hn _)⟩,
    (hg.comp (e.symm.continuous.comp T.exteriorRetraction.continuous)).subtype_mk _⟩,
    fun x y h => congrArg g (e.symm_apply_eq.2 ?_)⟩
  rw [← T.exteriorRetraction_exteriorInclusion (e y)]
  exact congrArg _ (Subtype.ext h)

omit [TopologicalSpace M] in
/-- The degree on a meridian. -/
theorem degree_eq_one_of_turnsPositively (hr : range j = T.exterior) {f : C(K.complement, Circle)}
    (hf : ∀ (x : K.complement) y, x.1 = j y → (f x : ℂ) = g y)
    (h : TurnsPositively T j g) {c : C(Circle, K.complement)}
    (hc : ∀ z : Circle, (c z : Z) = T 0 (0, z)) :
    Circle.degree (f.comp c) = 1 := by
  obtain ⟨F, hF⟩ := Circle.exists_lift (f.comp c)
  have hm (z : Circle) : T 0 (0, z) ∈ range j := hr ▸ T.apply_mem_exterior_iff.2 z.norm_coe.ge
  choose m hm using hm
  have hpi := Real.two_pi_pos.ne'
  refine Circle.degree_eq_of_lift F.continuous hF (t := 0) ?_
  have h1 := h 0 (fun s => m (Circle.exp (2 * Real.pi * s)))
    (fun s => F (2 * Real.pi * s) / (2 * Real.pi)) (by fun_prop)
    (fun s => (hm _).trans (by rw [Circle.coe_exp])) (fun s => ?_) 0
  · rw [zero_add, mul_one, mul_zero] at h1
    field_simp at h1
    rw [zero_add, h1]
    push_cast
    ring
  · rw [mul_div_cancel₀ _ hpi, ← Circle.coe_exp, hF]
    exact (hf _ _ ((hc _).trans (hm _).symm)).symm

end General

variable {K : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}

/-- A map to the circle on the complement of a knot has a logarithm if it does not turn round a
meridian. -/
theorem exists_log_complement (T : Tube K) (f : C(K.complement, Circle))
    {c : C(Circle, K.complement)}
    (hc : ∀ z : Circle, (c z : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) = T 0 (0, z))
    (h : Circle.degree (f.comp c) = 0) : ∃ G : C(K.complement, ℝ), ∀ x, f x = Circle.exp (G x) := by
  have : SimplyConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
  have := K.pathConnectedSpace_complement_knot
  have : LocallyPathConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) _
  have hset : (K.complementOf Finset.univ : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) =
      K.complement := by
    ext x
    rw [SetLike.mem_coe, SetLike.mem_coe, K.mem_complementOf, K.mem_complement]
    simp
  let e : ↥(K.complementOf Finset.univ) ≃ₜ ↥K.complement := Homeomorph.setCongr hset
  have : PathConnectedSpace ↥(K.complementOf Finset.univ) :=
    e.symm.surjective.pathConnectedSpace e.symm.continuous
  have : LocallyPathConnectedSpace ↥(K.complementOf Finset.univ) :=
    (K.complementOf Finset.univ).isOpen.locallyPathConnectedSpace
  let f' : C(K.complementOf Finset.univ, Circle) := f.comp (e : C(_, _))
  obtain ⟨x₀⟩ : Nonempty ↥(K.complementOf Finset.univ) := inferInstance
  have htriv : FundamentalGroup.map f' x₀ = 1 := MonoidHom.ext
    (T.eq_one_of_forall_meridianOf Finset.univ _ fun i _ => by
      refine FundamentalGroup.KillsLoop.comp_map (ψ := MonoidHom.id _) f'
        (FundamentalGroup.killsLoop_of_nullhomotopic _ ?_)
      rw [show f'.comp (T.meridianOf Finset.univ i) = f.comp c from ContinuousMap.ext fun z =>
        congrArg f (Subtype.ext (by rw [hc, Fin.eq_zero i]; rfl))]
      exact Circle.degree_eq_zero_iff_nullhomotopic.1 h)
  obtain ⟨G, ⟨-, hG⟩, -⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts_of_range_le
    (f := f') (a₀ := x₀) (e₀ := Complex.arg (f' x₀)) (Circle.exp_arg _) (by
      rw [htriv]
      rintro _ ⟨a, rfl⟩
      exact one_mem _)
  exact ⟨G.comp (e.symm : C(_, _)), fun x => (congrArg f (e.apply_symm_apply x)).symm.trans
    (congrFun hG (e.symm x)).symm⟩

open Sutured.SuturedManifold

variable {M : Type*} [TopologicalSpace M] {j : M → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
  {T T' : Tube K} {g g' : M → ℂ}

/-- **Maps to the circle on the exterior of a knot.**  Two maps which turn once, positively, round
the meridians have one class. -/
theorem sameClassOn_of_turnsPositively (hj : IsEmbedding j)
    (hT : T.PreservesOrientation (Manifold.sphereOrientation 3))
    (hT' : T'.PreservesOrientation (Manifold.sphereOrientation 3)) (hr : range j = T.exterior)
    (hr' : range j = T'.exterior) (hg : Continuous g) (hn : ∀ x, ‖g x‖ = 1) (hg' : Continuous g')
    (hn' : ∀ x, ‖g' x‖ = 1) (h : TurnsPositively T j g) (h' : TurnsPositively T' j g') :
    SameClassOn univ g g' := by
  obtain ⟨f, hf⟩ := exists_extension_complement hj hr hg hn
  obtain ⟨f', hf'⟩ := exists_extension_complement hj hr hg' hn'
  have hmer (T : Tube K) : ∃ c : C(Circle, K.complement), ∀ z : Circle,
      (c z : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) = T 0 (0, z) :=
    ⟨⟨fun z => ⟨T 0 (0, z), T.mem_complement 0 _ z.coe_ne_zero⟩,
      ((T.continuous 0).comp (by fun_prop)).subtype_mk _⟩, fun _ => rfl⟩
  obtain ⟨c, hc⟩ := hmer T
  obtain ⟨c', hc'⟩ := hmer T'
  have hd : Circle.degree ((f⁻¹ * f').comp c) = 0 := by
    have h1 := Circle.degree_zpow_mul_zpow (f.comp c) (f'.comp c) (-1) 1
    rw [degree_eq_one_of_turnsPositively hr hf h hc, degree_meridian_eq hT hT' hc hc' f',
      degree_eq_one_of_turnsPositively hr' hf' h' hc'] at h1
    rw [← sub_self (1 : ℤ)]
    refine Eq.trans (congrArg _ (ContinuousMap.ext fun z => ?_)) (h1.trans (by ring))
    simp
  obtain ⟨G, hG⟩ := exists_log_complement T (f⁻¹ * f') hc hd
  have hm (x : M) : j x ∈ K.complement :=
    T.exterior_subset_coe_complement (hr ▸ mem_range_self x)
  refine ⟨fun x => G ⟨j x, hm x⟩, (G.continuous.comp
    (hj.continuous.subtype_mk hm)).continuousOn, fun x _ => ?_⟩
  have h1 := congrArg (fun z : Circle => (f ⟨j x, hm x⟩ * z : ℂ)) (hG ⟨j x, hm x⟩)
  simp only [ContinuousMap.mul_apply, ContinuousMap.inv_apply, ← Circle.coe_mul,
    mul_inv_cancel_left] at h1
  rw [← hf' ⟨j x, hm x⟩ x rfl, h1, Circle.coe_mul, hf ⟨j x, hm x⟩ x rfl, Circle.coe_exp]

/-- A diffeomorphism of the sphere that fixes the knot carries tubes to tubes. -/
theorem exists_tube_diffeomorph (hT : T.PreservesOrientation (Manifold.sphereOrientation 3))
    {Ξ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    (hΞ : (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) Ξ)
    (hK : ∀ t, Ξ (K 0 t) = K 0 t) :
    ∃ U : Tube K, U.PreservesOrientation (Manifold.sphereOrientation 3) ∧
      U.exterior = Ξ '' T.exterior ∧ ∀ p, U 0 p = Ξ (T 0 p) := by
  have h : K.mapDiffeo Ξ = K := Link.ext fun i t => by
    rw [Fin.eq_zero i]
    exact hK t
  have h1 : ∃ U : Tube (K.mapDiffeo Ξ),
      U.PreservesOrientation (Manifold.sphereOrientation 3) ∧ U.exterior = Ξ '' T.exterior ∧
        ∀ p, U 0 p = Ξ (T 0 p) :=
    ⟨T.mapDiffeo Ξ, hT.mapDiffeo hΞ, T.exterior_mapDiffeo Ξ, fun _ => rfl⟩
  rwa [h] at h1

/-- **The comparison of two exteriors keeps the class** of the maps that turn once, positively,
round the meridians. -/
theorem sameClassOn_comp_of_turnsPositively {M' : Type*} [TopologicalSpace M']
    {j' : M' → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} {μ : M ≃ₜ M'}
    {Ξ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    (hΞ : (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) Ξ)
    (hK : ∀ t, Ξ (K 0 t) = K 0 t) (hμ : ∀ x, j' (μ x) = Ξ (j x)) (hj' : IsEmbedding j')
    (hT : T.PreservesOrientation (Manifold.sphereOrientation 3))
    (hT' : T'.PreservesOrientation (Manifold.sphereOrientation 3)) (hr : range j = T.exterior)
    (hr' : range j' = T'.exterior) (hg : Continuous g) (hn : ∀ x, ‖g x‖ = 1) {g' : M' → ℂ}
    (hg' : Continuous g') (hn' : ∀ x, ‖g' x‖ = 1) (h : TurnsPositively T j g)
    (h' : TurnsPositively T' j' g') : SameClassOn univ g (g' ∘ μ) := by
  obtain ⟨U, hU, hUe, hUT⟩ := exists_tube_diffeomorph hT hΞ hK
  have hμ' (y : M') : Ξ (j (μ.symm y)) = j' y := by rw [← hμ, μ.apply_symm_apply]
  have h1 : SameClassOn univ (g ∘ μ.symm) g' := by
    refine sameClassOn_of_turnsPositively hj' hU hT' ?_ hr' (hg.comp μ.symm.continuous)
      (fun _ => hn _) hg' hn' (fun t₀ c φ hφ hc => h t₀ (μ.symm ∘ c) φ hφ fun s => ?_) h'
    · rw [hUe, ← hr, ← range_comp, ← μ.symm.surjective.range_comp]
      exact congrArg range (funext fun y => (hμ' y).symm)
    · exact Ξ.injective ((hμ' _).trans ((hc s).trans (hUT _)))
  refine (h1.comp μ.continuous.continuousOn (mapsTo_univ _ _)).congr (fun x _ => ?_) fun _ _ => rfl
  exact congrArg g (μ.symm_apply_apply x)

end FurtherProofs.InstantonKnot
