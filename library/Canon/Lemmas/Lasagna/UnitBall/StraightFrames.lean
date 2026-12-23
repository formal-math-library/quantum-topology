/-
The oriented bases of a straight collar.
-/
import Canon.Lemmas.Lasagna.UnitBall.Straight
import Canon.Lemmas.Manifold.ImmersionFactor
import Canon.Lemmas.Manifold.Orientation.PreservesAt
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# The oriented bases of a straight collar

Where the surface of a diagram is the product of its output link with `[a, 1]`, its tangent planes
are spanned by the radial vector and the direction of the link, and this pair is positive: it is
so on the unit sphere, and the sign cannot change along a segment.

* `Lasagna.Diagram.IsStraight.frames_inter`: the positive bases of a straight collar.
* `Lasagna.Diagram.IsRadial.exists_isStraight`: a radial diagram is straight.
-/

open scoped Manifold ContDiff Topology RealInnerProductSpace
open Set Filter Function Module Metric

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [CompactSpace M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- The velocity of a curve in the image of an embedding of a compact manifold is a value of the
differential of the embedding. -/
theorem mem_range_mfderiv_of_hasDerivWithinAt {f : M → F} (hf : Continuous f)
    (hinj : Injective f) {m : M} (hd : MDifferentiableAt I 𝓘(ℝ, F) f m)
    (hi : Injective (mfderiv I 𝓘(ℝ, F) f m)) {γ : ℝ → F} {v : F} {T : Set ℝ} {t : ℝ}
    (hT : UniqueDiffWithinAt ℝ T t) (ht : t ∈ T) (hγ : HasDerivWithinAt γ v T t)
    (hsub : MapsTo γ T (range f)) (hm : f m = γ t) :
    ∃ x : E, mfderiv I 𝓘(ℝ, F) f m x = v := by
  classical
  obtain ⟨ρ, hρ⟩ := (mfderiv I 𝓘(ℝ, F) f m).toLinearMap.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 hi)
  let ρc : F →L[ℝ] E := LinearMap.toContinuousLinearMap (ρ : F →ₗ[ℝ] E)
  have hlift : ∀ s, ∃ y, s ∈ T → f y = γ s := fun s => by
    by_cases hs : s ∈ T
    · obtain ⟨y, hy⟩ := hsub hs
      exact ⟨y, fun _ => hy⟩
    · exact ⟨m, fun h => absurd h hs⟩
  choose Φ hΦ using hlift
  have hΦt : Φ t = m := hinj ((hΦ t ht).trans hm.symm)
  have hΦc : ContinuousWithinAt Φ T t := by
    rw [(hf.isClosedEmbedding hinj).isEmbedding.isInducing.continuousWithinAt_iff]
    exact hγ.continuousWithinAt.congr (fun s hs => hΦ s hs) (hΦ t ht)
  set x₀ := extChartAt I m m with hx₀
  let g : E → F := f ∘ (extChartAt I m).symm
  have hgd : HasFDerivWithinAt g (mfderiv I 𝓘(ℝ, F) f m) (range I) x₀ := by
    simpa only [writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_coe,
      Function.id_comp] using hd.hasMFDerivAt.2
  let κ : ℝ → E := fun s => extChartAt I m (Φ s)
  have hκt : κ t = x₀ := by simp [κ, hΦt, x₀]
  have hκc : Tendsto κ (𝓝[T] t) (𝓝[range I] (κ t)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun s => ?_⟩
    · have h : ContinuousAt (extChartAt I m) (Φ t) := by
        rw [hΦt]
        exact continuousAt_extChartAt m
      exact h.comp_continuousWithinAt hΦc
    · simp [κ]
  have hev : ∀ᶠ s in 𝓝[T] t, g (κ s) = γ s := by
    have hsrc : (extChartAt I m).source ∈ 𝓝 (Φ t) := by
      rw [hΦt]
      exact extChartAt_source_mem_nhds m
    filter_upwards [hΦc.preimage_mem_nhdsWithin hsrc, self_mem_nhdsWithin] with s hs hsT
    show f ((extChartAt I m).symm (extChartAt I m (Φ s))) = γ s
    rw [(extChartAt I m).left_inv hs, hΦ s hsT]
  have hgt : g (κ t) = γ t := by
    simp [g, hκt, x₀, hm]
  have hG : HasFDerivWithinAt (fun x => ρc (g x))
      ((ContinuousLinearEquiv.refl ℝ E : E ≃L[ℝ] E) : E →L[ℝ] E) (range I) (κ t) := by
    rw [hκt]
    refine (ρc.hasFDerivAt.comp_hasFDerivWithinAt _ hgd).congr_fderiv ?_
    ext x
    exact LinearMap.congr_fun hρ x
  have hB : HasFDerivWithinAt ((fun x => ρc (g x)) ∘ κ)
      (ρc.comp (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) v)) T t := by
    refine (ρc.hasFDerivAt.comp_hasFDerivWithinAt t hγ.hasFDerivWithinAt).congr_of_eventuallyEq
      ?_ (by simp [hgt])
    filter_upwards [hev] with s hs
    simp [hs]
  have hκd := hasFDerivWithinAt_of_comp_left hκc hG hB
  have hgd' := hgd
  rw [← hκt] at hgd'
  have hcomp := hgd'.comp t hκd fun s _ => by simp [κ]
  have hγ' : HasFDerivWithinAt γ _ T t := hcomp.congr_of_eventuallyEq
    (hev.mono fun s hs => hs.symm) hgt.symm
  have he := DFunLike.congr_fun (hT.eq hγ' hγ.hasFDerivWithinAt) (1 : ℝ)
  exact ⟨ρc ((1 : ℝ) • v), he.trans (one_smul ℝ v)⟩

end Manifold

namespace Lasagna

/-- The space `ℝ⁴` of the diagrams. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

/-- The coordinate plane. -/
private abbrev E2 : Type := EuclideanSpace ℝ (Fin 2)

/-- A direction of a link of the sphere is tangent to it and not zero, and it is the velocity of
a curve in the points of the link. -/
theorem SphereLink.exists_curve_of_mem_tangents {L : SphereLink}
    {v : TangentBundle (𝓡 3) (sphere (0 : E4) 1)} (hv : v ∈ L.tangents) :
    ∃ (c : ℝ → E4) (θ : ℝ), c θ = (v.proj : E4) ∧ HasDerivAt c (sphereVec v) θ ∧
      (∀ s, c s ∈ Subtype.val '' L.carrier) ∧ ⟪(v.proj : E4), sphereVec v⟫ = 0 ∧
      sphereVec v ≠ 0 := by
  have : Fact (finrank ℝ E4 = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  obtain ⟨n, K, ν, -, -, -, -, htan, -⟩ := L.exists_parametrization'
  have hcar : ∀ i s, ((K i s : sphere (0 : E4) 1) : E4) ∈ Subtype.val '' L.carrier := fun i s => by
    refine ⟨_, ⟨⟨K i s, (1 : ℝ) • mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (K i) s (1 : ℝ)⟩, ?_, rfl⟩, rfl⟩
    rw [htan]
    exact ⟨i, s, 1, one_pos, rfl⟩
  rw [htan] at hv
  obtain ⟨i, θ, b, hb, rfl⟩ := hv
  have hK : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 3) (K i) θ :=
    ((K.contMDiff i).mdifferentiable (by simp)) θ
  have hc : MDifferentiableAt (𝓡 3) 𝓘(ℝ, E4)
      ((↑) : sphere (0 : E4) 1 → E4) (K i θ) :=
    ((contMDiff_coe_sphere (m := ∞)).mdifferentiable (by simp)) _
  let u : E4 := mfderiv (𝓡 3) 𝓘(ℝ, E4) ((↑) : sphere (0 : E4) 1 → E4) (K i θ)
    (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (K i) θ (1 : ℝ))
  have h : HasDerivAt (fun r => ((K i r : sphere (0 : E4) 1) : E4)) u θ := by
    have h' : HasFDerivAt (fun r => ((K i r : sphere (0 : E4) 1) : E4))
        ((mfderiv (𝓡 3) 𝓘(ℝ, E4) ((↑) : sphere (0 : E4) 1 → E4) (K i θ)).comp
          (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (K i) θ) : ℝ →L[ℝ] E4) θ :=
      (hc.hasMFDerivAt.comp θ hK.hasMFDerivAt).hasFDerivAt
    exact hasDerivAt_iff_hasFDerivAt.2 (h'.congr_fderiv
      (ContinuousLinearMap.ext_ring (one_smul ℝ u).symm))
  refine ⟨fun s => ((K i (θ + b * (s - θ)) : sphere (0 : E4) 1) : E4), θ, by simp, ?_,
    fun s => hcar i _, ?_, ?_⟩
  · have hlin : HasDerivAt (fun s => θ + b * (s - θ)) b θ := by
      simpa using (((hasDerivAt_id θ).sub_const θ).const_mul b).const_add θ
    have hθ : θ + b * (θ - θ) = θ := by ring
    refine (HasDerivAt.scomp θ (by rw [hθ]; exact h) hlin).congr_deriv ?_
    exact (map_smul (mfderiv (𝓡 3) 𝓘(ℝ, E4) ((↑) : sphere (0 : E4) 1 → E4) (K i θ)) b
      (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (K i) θ (1 : ℝ))).symm
  · exact Submodule.mem_orthogonal_singleton_iff_inner_right.1
      (range_mvfderiv_subtypeVal (n := 3) (K i θ) ▸ ⟨_, rfl⟩)
  · intro h0
    have h1 := injective_mvfderiv_subtypeVal_sphere (n := 3) (K i θ)
      (a₁ := b • mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (K i) θ (1 : ℝ)) (a₂ := 0) (h0.trans (map_zero _).symm)
    rcases smul_eq_zero.1 h1 with hb0 | hK0
    · exact hb.ne' hb0
    · exact K.mfderiv_ne_zero i θ (ContinuousLinearMap.ext_ring hK0)

/-- For a basis `b` of a plane and an isomorphism `A` onto the plane `ℝ²`, the orientation of
`b` is carried to the standard one exactly when the image basis has positive determinant. -/
theorem map_orientation_eq_euclidean_iff {V : Type*} [AddCommGroup V] [Module ℝ V]
    (b : Basis (Fin 2) ℝ V) (A : V ≃ₗ[ℝ] E2) :
    _root_.Orientation.map (Fin 2) A b.orientation =
        (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.orientation ↔
      0 < (A (b 0)) 0 * (A (b 1)) 1 - (A (b 0)) 1 * (A (b 1)) 0 := by
  rw [← Basis.orientation_map, eq_comm, Basis.orientation_eq_iff_det_pos, Basis.det_apply,
    Matrix.det_fin_two]
  simp [Basis.toMatrix_apply, mul_comm]

/-- Where a map of a surface to the plane preserves orientation, a basis is positive exactly when
its image has positive determinant. -/
theorem preservesAt_euclidean_iff {S : Type} [TopologicalSpace S]
    [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) 1 S]
    (o : Manifold.Orientation (𝓡∂ 2) S) {ψ : S → E2} {s : S}
    (b : Basis (Fin 2) ℝ (TangentSpace (𝓡∂ 2) s)) :
    o.PreservesAt (Manifold.Orientation.euclidean 2) ψ s →
      (b.orientation = _root_.Orientation.reindex ℝ (TangentSpace (𝓡∂ 2) s)
          (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2))) (o.toFun s) ↔
        0 < (show E2 from mfderiv (𝓡∂ 2) (𝓡 2) ψ s (b 0)) 0 *
            (show E2 from mfderiv (𝓡∂ 2) (𝓡 2) ψ s (b 1)) 1 -
          (show E2 from mfderiv (𝓡∂ 2) (𝓡 2) ψ s (b 0)) 1 *
            (show E2 from mfderiv (𝓡∂ 2) (𝓡 2) ψ s (b 1)) 0) := by
  rintro ⟨A, hA, hA'⟩
  let L : TangentSpace (𝓡∂ 2) s ≃ₗ[ℝ] E2 := A
  have e := map_orientation_eq_euclidean_iff b L
  rw [show L (b 0) = (show E2 from mfderiv (𝓡∂ 2) (𝓡 2) ψ s (b 0)) from hA _,
    show L (b 1) = (show E2 from mfderiv (𝓡∂ 2) (𝓡 2) ψ s (b 1)) from hA _] at e
  rw [← e]
  have hstd : _root_.Orientation.map (Fin 2) L
      (_root_.Orientation.reindex ℝ (TangentSpace (𝓡∂ 2) s)
        (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2))) (o.toFun s)) =
      (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.orientation := by
    refine (Manifold.Orientation.reindex_map_apply L
      (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2))) (o.toFun s)).symm.trans ?_
    have h2 := congrArg (_root_.Orientation.reindex ℝ E2
      (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2)))) hA'
    refine Eq.trans ?_ (h2.trans ?_)
    · exact congrArg _ (Manifold.Orientation.reindex_finCongr_self _ _).symm
    · exact (_root_.Orientation.reindex ℝ E2 _).apply_symm_apply _
  rw [← hstd]
  exact (_root_.Orientation.map (Fin 2) L).injective.eq_iff.symm

/-- The coordinates of the plane of two orthogonal vectors. -/
theorem exists_planeCoordinates {p u : E4} (hp : ‖p‖ = 1) (hpu : ⟪p, u⟫ = 0) (hu : u ≠ 0) :
    ∃ ρ : E4 →L[ℝ] E2, ∀ a b : ℝ, ρ (a • p + b • u) = !₂[a, b] := by
  refine ⟨(innerSL ℝ p).smulRight (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) +
    ((‖u‖ ^ 2)⁻¹ • innerSL ℝ u).smulRight (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)),
    fun a b => ?_⟩
  have hu2 : ‖u‖ ^ 2 ≠ 0 := by positivity
  ext i
  fin_cases i <;> simp [inner_add_right, inner_smul_right, hp, hpu,
    real_inner_comm p u]
  field_simp

/-- **The positive bases of a product.**  Where a surface which crosses the unit sphere along a
link is the product of the link with an interval of radii containing `1`, it has the orientation
of the product, whatever its framing. -/
theorem Surface.frames_inter_of_carrier_inter {T : SphereLink} (M : Surface (𝓡 4) E4)
    (hMX : M.Crosses Ball.standard T) {J : Set ℝ} (hpos : ∀ t ∈ J, 0 < t) (hJd : UniqueDiffOn ℝ J)
    (hJ : IsPreconnected J) (h1J : (1 : ℝ) ∈ J)
    (hcone : M.carrier ∩ {x | ‖x‖ ∈ J} =
      {x | ∃ p ∈ T.carrier, ∃ t ∈ J, x = t • (p : E4)}) :
    M.frames ∩ {w | ‖w.1.proj‖ ∈ J} =
      {w | ∃ v ∈ T.tangents, ∃ t ∈ J, ∃ α β γ δ : ℝ, 0 < α * δ - β * γ ∧
        w = (⟨t • (v.proj : E4), α • (v.proj : E4) + β • sphereVec v⟩,
          ⟨t • (v.proj : E4), γ • (v.proj : E4) + δ • sphereVec v⟩)} := by
  obtain ⟨S, _, _, _, _, _, oS, j, ν, hj, hinj, hdj, -, -, -, hcar, -, hfr, -⟩ :=
    M.exists_parametrization'
  have hjd : ∀ s, MDifferentiableAt (𝓡∂ 2) (𝓡 4) j s := hj.mdifferentiable (by simp)
  have hsub : {x | ∃ p ∈ T.carrier, ∃ t ∈ J, x = t • (p : E4)} ⊆ range j := fun x hx =>
    hcar ▸ (hcone.symm ▸ hx : x ∈ M.carrier ∩ {x | ‖x‖ ∈ J}).1
  have hne : J ⊆ {t | 0 < t} := hpos
  -- the tangent plane and its sign along one segment
  have key : ∀ v ∈ T.tangents, ∀ t ∈ J, ∀ s, j s = t • (v.proj : E4) →
      ∃ ρ : E4 →L[ℝ] E2, ∃ (x y : TangentSpace (𝓡∂ 2) s),
        (∀ c d : ℝ, ρ (c • (v.proj : E4) + d • sphereVec v) = !₂[c, d]) ∧
        mfderiv (𝓡∂ 2) (𝓡 4) j s x = (v.proj : E4) ∧
        mfderiv (𝓡∂ 2) (𝓡 4) j s y = sphereVec v ∧
        (∀ z, ∃ c d : ℝ, (mfderiv (𝓡∂ 2) (𝓡 4) j s z : E4) =
          c • (v.proj : E4) + d • sphereVec v) ∧
        oS.PreservesAt (Manifold.Orientation.euclidean 2) (ρ ∘ j) s ∧
        Bijective (mfderiv (𝓡∂ 2) (𝓡 2) (ρ ∘ j) s) ∧
        ∀ z, mfderiv (𝓡∂ 2) (𝓡 2) (ρ ∘ j) s z = ρ (mfderiv (𝓡∂ 2) (𝓡 4) j s z) := by
    intro v hv
    obtain ⟨c, θ, hcθ, hc, hcmem, hpu, hu⟩ := SphereLink.exists_curve_of_mem_tangents hv
    have hp : ‖(v.proj : E4)‖ = 1 := mem_sphere_zero_iff_norm.1 v.proj.2
    obtain ⟨ρ, hρ⟩ := exists_planeCoordinates hp hpu hu
    have hcone : ∀ t ∈ J, ∀ r,
        t • c r ∈ {x | ∃ p ∈ T.carrier, ∃ t ∈ J, x = t • (p : E4)} := fun t ht r => by
      obtain ⟨q, hq, e⟩ := hcmem r
      exact ⟨q, hq, t, ht, by rw [e]⟩
    have hchain : ∀ s z, mfderiv (𝓡∂ 2) (𝓡 2) (ρ ∘ j) s z =
        ρ (mfderiv (𝓡∂ 2) (𝓡 4) j s z) := fun s z => by
      rw [((ρ.hasFDerivAt.hasMFDerivAt (x := j s)).comp s (hjd s).hasMFDerivAt).mfderiv]
      rfl
    -- the lift of the segment
    have hlift : ∀ t : J, ∃ s, j s = (t : ℝ) • (v.proj : E4) := fun t => by
      have := hsub (hcone t t.2 θ)
      rwa [hcθ] at this
    choose σ hσ using hlift
    have hσc : Continuous σ := by
      rw [(hj.continuous.isClosedEmbedding hinj).isEmbedding.continuous_iff,
        show j ∘ σ = fun t : J => (t : ℝ) • (v.proj : E4) from funext hσ]
      fun_prop
    have htang : ∀ t : J, ∃ x y : TangentSpace (𝓡∂ 2) (σ t),
        mfderiv (𝓡∂ 2) (𝓡 4) j (σ t) x = (v.proj : E4) ∧
        mfderiv (𝓡∂ 2) (𝓡 4) j (σ t) y = sphereVec v := by
      intro t
      obtain ⟨x, hx⟩ := Manifold.mem_range_mfderiv_of_hasDerivWithinAt hj.continuous hinj
        (hjd _) (hdj _) (hJd (t : ℝ) t.2) t.2
        (((hasDerivAt_id (t : ℝ)).smul_const (v.proj : E4)).hasDerivWithinAt)
        (fun r hr => hsub (by simpa [hcθ] using hcone r hr θ)) (hσ t)
      obtain ⟨y, hy⟩ := Manifold.mem_range_mfderiv_of_hasDerivWithinAt hj.continuous hinj
        (hjd _) (hdj _) (T := univ) uniqueDiffWithinAt_univ (mem_univ θ)
        ((hc.const_smul (t : ℝ)).hasDerivWithinAt) (fun r _ => hsub (hcone t t.2 r))
        ((hσ t).trans (by simp [hcθ]))
      refine ⟨x, ((t : ℝ)⁻¹ • y : TangentSpace (𝓡∂ 2) (σ t)), hx.trans (one_smul ℝ _), ?_⟩
      exact ((mfderiv (𝓡∂ 2) (𝓡 4) j (σ t)).map_smul _ y).trans
        ((congrArg ((t : ℝ)⁻¹ • ·) hy).trans (inv_smul_smul₀ (hne t.2).ne' _))
    choose X Y hX hY using htang
    have hbij : ∀ t, Bijective (mfderiv (𝓡∂ 2) (𝓡 2) (ρ ∘ j) (σ t)) := fun t => by
      have hsurj : Surjective (mfderiv (𝓡∂ 2) (𝓡 2) (ρ ∘ j) (σ t)) := by
        intro (w : E2)
        refine ⟨w 0 • X t + w 1 • Y t, ?_⟩
        rw [hchain, map_add, map_smul, map_smul, hX, hY]
        refine (hρ _ _).trans ?_
        ext i
        fin_cases i <;> rfl
      exact ⟨(LinearMap.injective_iff_surjective
        (f := show E2 →ₗ[ℝ] E2 from (mfderiv (𝓡∂ 2) (𝓡 2) (ρ ∘ j) (σ t)).toLinearMap)).2 hsurj,
        hsurj⟩
    have hspan : ∀ t, ∀ z, ∃ c d : ℝ, (mfderiv (𝓡∂ 2) (𝓡 4) j (σ t) z : E4) =
        c • (v.proj : E4) + d • sphereVec v := fun t z => by
      let w : E2 := mfderiv (𝓡∂ 2) (𝓡 2) (ρ ∘ j) (σ t) z
      refine ⟨w 0, w 1, ?_⟩
      have hz : z = w 0 • X t + w 1 • Y t := (hbij t).1 <| by
        rw [hchain _ (_ + _), map_add, map_smul, map_smul, hX, hY]
        refine Eq.symm ((hρ _ _).trans ?_)
        ext i
        fin_cases i <;> rfl
      conv_lhs => rw [hz]
      rw [map_add, map_smul, map_smul, hX, hY]
      rfl
    -- the sign
    have hψ : ∀ s, ContMDiffAt (𝓡∂ 2) (𝓡 2) 1 (ρ ∘ j) s := fun s =>
      (ρ.contMDiff.comp (hj.of_le (by simp))).contMDiffAt
    set P := fun t => oS.PreservesAt (Manifold.Orientation.euclidean 2) (ρ ∘ j) (σ t) with hP
    have hopen : IsOpen {t | P t} := isOpen_iff_mem_nhds.2 fun t ht =>
      hσc.continuousAt.eventually (ht.eventually (hψ _))
    have hopen' : IsOpen {t | ¬ P t} := isOpen_iff_mem_nhds.2 fun t ht => by
      have hn := (Manifold.Orientation.preservesAt_or_neg oS _ (hbij t)).resolve_left ht
      filter_upwards [hσc.continuousAt.eventually (hn.eventually (hψ _))] with r hr hr'
      exact hr'.not_neg hr
    have h1 : (1 : ℝ) ∈ J := h1J
    have htop : P ⟨1, h1⟩ := by
      obtain ⟨w, hw, hmem⟩ := hMX.2.1 v hv
      rw [hfr] at hmem
      obtain ⟨s, b, hb, e⟩ := hmem
      obtain ⟨e0, e1⟩ := Prod.ext_iff.1 e
      have hs : s = σ ⟨1, h1⟩ := hinj <| by
        rw [hσ]
        simpa [Ball.standard] using (congrArg Bundle.TotalSpace.proj e0).symm
      subst hs
      have hw0 : mfderiv (𝓡∂ 2) (𝓡 4) j (σ ⟨1, h1⟩) (b 0) = w := by
        refine (eq_of_heq (Bundle.TotalSpace.ext_iff.1 e0).2).symm.trans ?_
        rw [show Ball.standard.toFun = id from rfl, mfderiv_id]
        rfl
      have hw1 : mfderiv (𝓡∂ 2) (𝓡 4) j (σ ⟨1, h1⟩) (b 1) = sphereVec v :=
        (eq_of_heq (Bundle.TotalSpace.ext_iff.1 e1).2).symm
      obtain ⟨α, β, hαβ⟩ := hspan ⟨1, h1⟩ (b 0)
      rw [hw0] at hαβ
      have hα : 0 < α := by
        have : ⟪w, (v.proj : E4)⟫ = α := by
          rw [hαβ, inner_add_left, real_inner_smul_left, real_inner_smul_left,
            real_inner_self_eq_norm_sq, hp, real_inner_comm, hpu]
          ring
        rwa [this] at hw
      rcases Manifold.Orientation.preservesAt_or_neg oS (Manifold.Orientation.euclidean 2)
        (hbij ⟨1, h1⟩) with hyes | hno
      · exact hyes
      · exfalso
        obtain ⟨A, hA, hA'⟩ := hno
        let L : TangentSpace (𝓡∂ 2) (σ ⟨1, h1⟩) ≃ₗ[ℝ] E2 := A
        have hpos : 0 < (L (b 0)) 0 * (L (b 1)) 1 - (L (b 0)) 1 * (L (b 1)) 0 := by
          rw [show L (b 0) = ρ w from (hA _).trans ((hchain _ _).trans (congrArg ρ hw0)),
            show L (b 1) = ρ (sphereVec v) from
              (hA _).trans ((hchain _ _).trans (congrArg ρ hw1)), hαβ, hρ,
            show sphereVec v = (0 : ℝ) • (v.proj : E4) + (1 : ℝ) • sphereVec v by simp, hρ]
          simpa using hα
        have e2 := (map_orientation_eq_euclidean_iff b L).2 hpos
        rw [hb, ← Manifold.Orientation.reindex_map_apply] at e2
        have h3 := congrArg (_root_.Orientation.reindex ℝ E2
          (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2)))) hA'
        have h4 : _root_.Orientation.reindex ℝ E2
            (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2)))
            ((-Manifold.Orientation.euclidean 2).toFun ((ρ ∘ j) (σ ⟨1, h1⟩))) =
            -(EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.orientation := by
          refine (_root_.Orientation.reindex_neg _ _).trans (congrArg Neg.neg ?_)
          exact (_root_.Orientation.reindex ℝ E2 _).apply_symm_apply _
        refine Module.Ray.ne_neg_self _ (e2.symm.trans (Eq.trans ?_ (h3.trans h4)))
        exact congrArg _ (Manifold.Orientation.reindex_finCongr_self _ _).symm
    have hall : ∀ t, P t := by
      have : PreconnectedSpace (J) :=
        Subtype.preconnectedSpace hJ
      have hcl : IsClopen {t | P t} := ⟨⟨hopen'⟩, hopen⟩
      exact fun t => (hcl.eq_univ ⟨_, htop⟩).symm.subset (mem_univ t)
    intro t ht s hs
    obtain rfl : s = σ ⟨t, ht⟩ := hinj (hs.trans (hσ ⟨t, ht⟩).symm)
    exact ⟨ρ, X _, Y _, hρ, hX _, hY _, hspan _, hall _, hbij _, hchain _⟩
  ext ⟨w₁, w₂⟩
  constructor
  · rintro ⟨hw, ha⟩
    rw [hfr] at hw
    obtain ⟨s, b, hb, e⟩ := hw
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 e
    obtain ⟨q, hq, t, ht, hs⟩ := (hcone.subset ⟨hcar.symm ▸ mem_range_self s, ha⟩ :
      j s ∈ {x | ∃ p ∈ T.carrier, ∃ t ∈ J, x = t • (p : E4)})
    obtain ⟨v, hv, rfl⟩ := hq
    obtain ⟨ρ, x, y, hρ, -, -, hspan, hP, hbij, hchain⟩ := key v hv t ht s hs
    obtain ⟨α, β, h0⟩ := hspan (b 0)
    obtain ⟨γ, δ, h1⟩ := hspan (b 1)
    have hd := (preservesAt_euclidean_iff oS b hP).1 hb
    rw [hchain, hchain, h0, h1, hρ, hρ] at hd
    exact ⟨v, hv, t, ht, α, β, γ, δ, by simpa using hd,
      Prod.ext (Bundle.TotalSpace.ext hs (heq_of_eq h0))
        (Bundle.TotalSpace.ext hs (heq_of_eq h1))⟩
  · rintro ⟨v, hv, t, ht, α, β, γ, δ, hdet, e⟩
    have hq : t • (v.proj : E4) ∈ {x | ∃ p ∈ T.carrier, ∃ t ∈ J, x = t • (p : E4)} :=
      ⟨v.proj, mem_image_of_mem _ hv, t, ht, rfl⟩
    obtain ⟨s, hs⟩ := hsub hq
    obtain ⟨ρ, x, y, hρ, hx, hy, -, hP, hbij, hchain⟩ := key v hv t ht s hs
    let f : Fin 2 → TangentSpace (𝓡∂ 2) s := ![α • x + β • y, γ • x + δ • y]
    have hf : ∀ i, mfderiv (𝓡∂ 2) (𝓡 4) j s (f i) =
        ![α • (v.proj : E4) + β • sphereVec v, γ • (v.proj : E4) + δ • sphereVec v] i := by
      intro i
      fin_cases i <;> simp only [f, Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero,
        Matrix.cons_val_one, map_add, map_smul, hx, hy] <;> rfl
    have hli : LinearIndependent ℝ f := by
      let Lψ : TangentSpace (𝓡∂ 2) s →ₗ[ℝ] E2 :=
        (mfderiv (𝓡∂ 2) (𝓡 2) (ρ ∘ j) s).toLinearMap
      refine LinearIndependent.of_comp Lψ ?_
      have e2 : Lψ ∘ f = ![(!₂[α, β] : E2), !₂[γ, δ]] := by
        funext i
        refine ((hchain _).trans (congrArg ρ (hf i))).trans ?_
        fin_cases i <;> simp [hρ] <;> rfl
      rw [e2, LinearIndependent.pair_iff]
      intro c d hcd
      have h0 := congrArg (fun z : E2 => z 0) hcd
      have h1 := congrArg (fun z : E2 => z 1) hcd
      simp at h0 h1
      exact ⟨(mul_eq_zero.1 (by linear_combination δ * h0 - γ * h1 :
          c * (α * δ - β * γ) = 0)).resolve_right hdet.ne',
        (mul_eq_zero.1 (by linear_combination α * h1 - β * h0 :
          d * (α * δ - β * γ) = 0)).resolve_right hdet.ne'⟩
    have : FiniteDimensional ℝ (TangentSpace (𝓡∂ 2) s) :=
      inferInstanceAs (FiniteDimensional ℝ E2)
    let b := basisOfLinearIndependentOfCardEqFinrank hli (by
      rw [Fintype.card_fin]
      exact (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2)).symm)
    have hb0 : ∀ i, b i = f i := fun i => by simp [b]
    refine ⟨?_, ?_⟩
    · rw [hfr, e]
      refine ⟨s, b, (preservesAt_euclidean_iff oS b hP).2 ?_, ?_⟩
      · rw [hchain, hchain, hb0, hb0, hf, hf]
        simpa [hρ] using hdet
      · rw [hb0, hb0]
        exact Prod.ext (Bundle.TotalSpace.ext hs.symm (heq_of_eq (hf 0).symm))
          (Bundle.TotalSpace.ext hs.symm (heq_of_eq (hf 1).symm))
    · rw [e]
      show ‖t • (v.proj : E4)‖ ∈ J
      rw [norm_smul, mem_sphere_zero_iff_norm.1 v.proj.2, mul_one, Real.norm_of_nonneg
        (hne ht).le]
      exact ht

/-- The same for a diagram which is a product outside the radius `a`. -/
theorem Diagram.frames_inter_of_carrier_inter {ι : Type} [Finite ι] {L : ι → SphereLink}
    {T : SphereLink} (D : Diagram L T) {a : ℝ} (hpos : 0 < a) (hlt : a < 1)
    (hcone : D.surface.carrier ∩ {x | a ≤ ‖x‖} = T.cone a) :
    D.surface.frames ∩ {w | a ≤ ‖w.1.proj‖} = T.coneFrames a := by
  have hin : ∀ x ∈ D.surface.carrier, a ≤ ‖x‖ ↔ ‖x‖ ∈ Icc a 1 := fun x hx =>
    ⟨fun h => ⟨h, mem_closedBall_zero_iff.1 (D.carrier_subset' hx)⟩, fun h => h.1⟩
  have h := D.surface.frames_inter_of_carrier_inter D.crosses_standard'
    (fun t ht => hpos.trans_le ht.1) (uniqueDiffOn_Icc hlt) isPreconnected_Icc ⟨hlt.le, le_rfl⟩
    ((Set.ext fun x => and_congr_right fun hx => (hin x hx).symm).trans hcone)
  refine Eq.trans (Set.ext fun w => and_congr_right fun hw => hin _ ?_) h
  obtain ⟨S, _, _, _, _, _, oS, j, ν, -, -, -, -, -, -, hcar, -, hfr, -⟩ :=
    D.surface.exists_parametrization'
  rw [hfr] at hw
  obtain ⟨s, b, -, rfl⟩ := hw
  rw [hcar]
  exact mem_range_self s

/-- **The positive bases of a straight collar.** -/
theorem Diagram.IsStraight.frames_inter {ι : Type} [Finite ι] {L : ι → SphereLink} {T : SphereLink}
    {D : Diagram L T} {a : ℝ} (h : D.IsStraight a) :
    D.surface.frames ∩ {w | a ≤ ‖w.1.proj‖} = T.coneFrames a :=
  D.frames_inter_of_carrier_inter h.pos h.lt_one h.carrier_inter

/-- **A radial diagram is straight.** -/
theorem Diagram.IsRadial.exists_isStraight {K : SphereLink} {D : Diagram (fun _ : Unit => K) K}
    (h : D.IsRadial) :
    ∃ r, D.IsStraight r ∧
      ∀ q ∈ closedBall (0 : E4) 1, (D.ball ()).toFun q = r • q := by
  obtain ⟨r, h0, h1, hball, hcar, hnorm⟩ := h
  refine ⟨r, ⟨h0, h1, ?_, ?_, ?_⟩, hball⟩
  · rw [hcar]
    refine inter_eq_left.2 ?_
    rintro _ ⟨p, -, t, ht, rfl⟩
    show r ≤ ‖t • (p : E4)‖
    rw [norm_smul, mem_sphere_zero_iff_norm.1 p.2, mul_one,
      Real.norm_of_nonneg (h0.le.trans ht.1)]
    exact ht.1
  · have e : ∀ (t : ℝ) (v : TangentBundle (𝓡 3) (sphere (0 : E4) 1)),
        tangentMap (𝓡 4) (𝓡 4) (fun q : E4 => t • q)
          (tangentMap (𝓡 3) (𝓡 4) (fun q : sphere (0 : E4) 1 => (q : E4)) v) =
        ⟨t • (v.proj : E4), t • sphereVec v⟩ := fun t v => by
      refine Bundle.TotalSpace.ext rfl (heq_of_eq ?_)
      show mfderiv (𝓡 4) (𝓡 4) (fun q : E4 => t • q) (v.proj : E4) (sphereVec v) = _
      have hd : HasFDerivAt (fun q : E4 => t • q) (t • ContinuousLinearMap.id ℝ E4)
          (v.proj : E4) := (hasFDerivAt_id (v.proj : E4)).const_smul t
      rw [mfderiv_eq_fderiv, hd.fderiv]
      rfl
    rw [hnorm]
    ext x
    constructor
    · rintro ⟨⟨v, hv, t, ht, rfl⟩, -⟩
      exact ⟨v, hv, t, ht, e t v⟩
    · rintro ⟨v, hv, t, ht, rfl⟩
      refine ⟨⟨v, hv, t, ht, (e t v).symm⟩, ?_⟩
      show r ≤ ‖t • (v.proj : E4)‖
      rw [norm_smul, mem_sphere_zero_iff_norm.1 v.proj.2, mul_one,
        Real.norm_of_nonneg (h0.le.trans ht.1)]
      exact ht.1
  · rintro ⟨⟩ _ ⟨q, hq, rfl⟩
    rw [hball q hq, mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg h0.le]
    exact mul_le_of_le_one_right h0.le (mem_closedBall_zero_iff.1 hq)

end Lasagna

end
