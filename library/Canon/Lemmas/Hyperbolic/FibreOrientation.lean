/-
A lift of the identity between two oriented hyperbolic structures of a mapping torus has local
degree one.
-/
import Canon.Hyperbolic.FibreHolonomy
import Canon.Lemmas.Hyperbolic.OrientationCharacter
import Canon.Lemmas.Topology.LocalDegree
import Canon.Lemmas.Topology.MappingTorus.Quotient
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Topology.OpenPartialHomeomorph.Basic

/-!
# Orientations of two structures of one mapping torus

`Hyperbolic.IsOrientedFor` compares a structure with the orientation of the fibre through a
parametrisation that is differentiable at one point.  Replacing it by its linear part in a chart,
two such structures have one orientation: a lift of the identity from one to the other has local
degree one at every point.

## Main results

* `IsOrientationPreservingAt.comp_affine_of_hasFDerivAt`: the inner map of a composite may be
  replaced by its affine part, when the outer one is injective near the point.
* `Hyperbolic.isOrientationPreservingAt_coordinateMap_of_isOrientedFor`: the lift.
-/

open Set Filter Topology Metric Module
open scoped Manifold

noncomputable section

/-- If `Ψ ∘ P` has local degree one, `P` has the invertible derivative `L` and `Ψ` is injective
near `P x`, then the composite of `Ψ` with the affine map of linear part `L` has local degree
one. -/
theorem IsOrientationPreservingAt.comp_affine_of_hasFDerivAt {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [FiniteDimensional ℝ V] {Ψ P : V → V} {x : V} {L : V ≃L[ℝ] V}
    (h : IsOrientationPreservingAt (Ψ ∘ P) x) (hP : HasFDerivAt P (L : V →L[ℝ] V) x)
    (hPc : ∀ᶠ y in 𝓝 x, ContinuousAt P y) {U : Set V} (hU : U ∈ 𝓝 (P x))
    (hΨc : ContinuousOn Ψ U) (hΨi : InjOn Ψ U) :
    IsOrientationPreservingAt (fun y => Ψ (P x + L (y - x))) x := by
  obtain ⟨ρ, hρ, hρU⟩ := Metric.mem_nhds_iff.1 hU
  set c : ℝ := ‖(L.symm : V →L[ℝ] V)‖ + 1
  have hc : 0 < c := by positivity
  have hsmall : ∀ᶠ y in 𝓝 x, ‖P y - P x - L (y - x)‖ ≤ 1 / (2 * c) * ‖y - x‖ :=
    hP.isLittleO.def (by positivity)
  have hlin : Continuous fun y => L (y - x) := by fun_prop
  have hnear : ∀ᶠ y in 𝓝 x, L (y - x) ∈ ball (0 : V) ρ ∧ P y - P x ∈ ball (0 : V) ρ := by
    refine (hlin.tendsto' x 0 (by simp)).eventually (ball_mem_nhds _ hρ) |>.and ?_
    have h0 : Tendsto (fun y => P y - P x) (𝓝 x) (𝓝 0) :=
      tendsto_sub_nhds_zero_iff.2 hP.continuousAt
    exact h0.eventually (ball_mem_nhds _ hρ)
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1 (hsmall.and (hnear.and hPc))
  let pt : ℝ × V → V := fun q => P x + ((1 - q.1) • L (q.2 - x) + q.1 • (P q.2 - P x))
  have hptU : ∀ t ∈ Icc (0 : ℝ) 1, ∀ y ∈ ball x ε, pt (t, y) ∈ U := fun t ht y hy => hρU <| by
    have := convex_ball (0 : V) ρ (hball y hy).2.1.1 (hball y hy).2.1.2 (sub_nonneg.2 ht.2) ht.1
      (sub_add_cancel 1 t)
    simpa [pt, mem_ball, dist_eq_norm] using this
  have hPon : ContinuousOn P (ball x ε) := fun y hy => (hball y hy).2.2.continuousWithinAt
  have hpt : ContinuousOn pt (Icc (0 : ℝ) 1 ×ˢ ball x ε) :=
    continuousOn_const.add (((continuousOn_const.sub continuousOn_fst).smul
      (hlin.comp continuous_snd).continuousOn).add (continuousOn_fst.smul
      ((hPon.comp continuousOn_snd fun q hq => hq.2).sub continuousOn_const)))
  refine Hyperbolic.isOrientationPreservingAt_of_deformation h ?_ hε
    (fun t y => Ψ (pt (t, y)) - Ψ (P x))
    (((hΨc.comp hpt fun q hq => hptU _ hq.1 _ hq.2).sub continuousOn_const).mono
      (Set.prod_mono subset_rfl sdiff_subset)) (fun y _ => by simp [pt]) (fun y _ => by simp [pt])
    fun t ht y hy hzero => ?_
  · refine ContinuousAt.comp (g := Ψ) ?_ (by fun_prop)
    simpa using hΨc.continuousAt hU
  · have h1 := hΨi (hptU t ht y hy.1) (mem_of_mem_nhds hU) (sub_eq_zero.1 hzero)
    simp only [pt, add_eq_left] at h1
    have h2 : L (y - x) = -(t • (P y - P x - L (y - x))) := by
      rw [← sub_eq_zero, ← h1]; module
    have h3 : ‖y - x‖ ≤ c * ‖L (y - x)‖ := by
      calc ‖y - x‖ = ‖(L.symm : V →L[ℝ] V) (L (y - x))‖ := by simp
        _ ≤ ‖(L.symm : V →L[ℝ] V)‖ * ‖L (y - x)‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ c * ‖L (y - x)‖ := by gcongr; simp [c]
    have h4 : ‖L (y - x)‖ ≤ 1 / (2 * c) * ‖y - x‖ := by
      rw [h2, norm_neg, norm_smul, Real.norm_of_nonneg ht.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans (hball y hy.1).1
    have hpos : 0 < ‖y - x‖ := norm_pos_iff.2 (sub_ne_zero.2 hy.2)
    have h5 : ‖y - x‖ ≤ c * (1 / (2 * c) * ‖y - x‖) :=
      h3.trans (mul_le_mul_of_nonneg_left h4 hc.le)
    have h6 : c * (1 / (2 * c) * ‖y - x‖) = ‖y - x‖ / 2 := by field_simp
    linarith

universe u

namespace Hyperbolic

open UpperHalfSpace

variable {S : Type u} [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℝ, ℂ) 1 S]
  {o : Manifold.Orientation 𝓘(ℝ, ℂ) S} {φ : S ≃ₜ S}

/-- An oriented structure, read near a point of the mapping torus in a chart of the fibre: a local
homeomorphism `W` to hyperbolic space over the chart that has local degree one after a linear
isomorphism `L` carrying the orientation of `ℂ` to that of the fibre. -/
theorem IsOrientedFor.exists_lifted_chart {K : CompleteStructure (MappingTorusB φ)}
    (hK : IsOrientedFor o φ K) (c : S) (t : ℝ) :
    ∃ (W : OpenPartialHomeomorph (ℂ × ℝ) (ℂ × ℝ)) (L : ℂ ≃L[ℝ] ℂ),
      (chartAt ℂ c c, t) ∈ W.source ∧
      (∀ b ∈ W.source, ∃ q, coords q = W b ∧
        K.proj q = MappingTorusB.mk φ ((chartAt ℂ c).symm b.1, b.2)) ∧
      _root_.Orientation.map (Fin (finrank ℝ ℂ)) L.toLinearEquiv (_root_.Orientation.reindex ℝ ℂ
        (finCongr Complex.finrank_real_complex.symm) Complex.orientation) = o.toFun c ∧
      IsOrientationPreservingAt
        (fun v => W ((chartAt ℂ c c, t) + (L v.1, v.2))) 0 := by
  obtain ⟨D, e, a, hD, hproj, hea, hec, hpres, hdeg⟩ := hK.2 c t
  obtain ⟨A, hA, hor⟩ := hpres
  have he : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e a := by
    by_contra hnot
    let v : TangentSpace 𝓘(ℝ, ℂ) a := (show ℂ from 1)
    have h1 := hA v
    rw [mfderiv_zero_of_not_mdifferentiableAt hnot] at h1
    exact one_ne_zero (α := ℂ) (A.injective (h1.trans (map_zero A).symm))
  subst hea
  set χ := chartAt ℂ (e a)
  let L : ℂ ≃L[ℝ] ℂ := (show ℂ ≃ₗ[ℝ] ℂ from A).toContinuousLinearEquiv
  have hu : HasFDerivAt (χ ∘ e) (L : ℂ →L[ℝ] ℂ) a := by
    have h1 : HasFDerivWithinAt (writtenInExtChartAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) a e) (L : ℂ →L[ℝ] ℂ)
        (range 𝓘(ℝ, ℂ)) (extChartAt 𝓘(ℝ, ℂ) a a) := by
      rw [show (L : ℂ →L[ℝ] ℂ) = (show ℂ →L[ℝ] ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e a) from
        ContinuousLinearMap.ext hA]
      exact he.hasMFDerivAt.2
    rw [show writtenInExtChartAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) a e = χ ∘ e from
        funext fun y => by simp [writtenInExtChartAt, χ, chartAt_self_eq],
      show range 𝓘(ℝ, ℂ) = univ by simp, show extChartAt 𝓘(ℝ, ℂ) a a = a by simp [chartAt_self_eq]] at h1
    exact hasFDerivWithinAt_univ.1 h1
  obtain ⟨κ, hκ, hκe⟩ := K.proj_isQuotientCoveringMap.isCoveringMap.isLocalHomeomorph (D (e a, t))
  obtain ⟨m, hm, hme⟩ :=
    (MappingTorusB.isPresentation_mk (φ := φ)).isCoveringMap.isLocalHomeomorph (e a, t)
  let co := UpperHalfSpace.isOpenEmbedding_coords.toOpenPartialHomeomorph coords
  let W := ((χ.symm.prod (OpenPartialHomeomorph.refl ℝ)).trans m).trans (κ.symm.trans co)
  have hκD : κ (D (e a, t)) = MappingTorusB.mk φ (e a, t) := by
    rw [← hκe]; exact hproj.self_of_nhds
  have hχ : e a ∈ χ.source := mem_chart_source ℂ _
  have hmk : ∀ z, MappingTorusB.mk φ z = m z := fun z => congrFun hme z
  have hWs : (χ (e a), t) ∈ W.source := by
    refine ⟨⟨⟨χ.map_source hχ, trivial⟩, ?_⟩, ⟨?_, ?_⟩⟩
    · show (χ.symm (χ (e a)), t) ∈ m.source
      rwa [χ.left_inv hχ]
    · show m (χ.symm (χ (e a)), t) ∈ κ.target
      rw [χ.left_inv hχ, ← hmk, ← hκD]
      exact κ.map_source hκ
    · simp [co]
  -- the parametrised lift is `W` after the parametrisation read in the chart
  have hev : (fun y : ℂ × ℝ => ((D (e y.1, y.2)).z, (D (e y.1, y.2)).t)) =ᶠ[𝓝 (a, t)]
      W ∘ Prod.map (χ ∘ e) id := by
    have hcont : ContinuousAt (fun y : ℂ × ℝ => (e y.1, y.2)) (a, t) :=
      (hec.self_of_nhds.comp continuousAt_fst).prodMk continuousAt_snd
    filter_upwards [hcont.preimage_mem_nhds (hD.preimage_mem_nhds (κ.open_source.mem_nhds hκ)),
      hcont.eventually hproj,
      (continuous_fst.tendsto' (a, t) a rfl).eventually
        (hec.self_of_nhds.preimage_mem_nhds (χ.open_source.mem_nhds hχ))] with y h1 h2 h3
    show coords (D (e y.1, y.2)) = coords (κ.symm (m (χ.symm (χ (e y.1)), y.2)))
    rw [χ.left_inv h3, ← hmk, ← h2, hκe, κ.left_inv h1]
  have hdeg' : IsOrientationPreservingAt (W ∘ Prod.map (χ ∘ e) id) (a, t) := hdeg.congr hev
  let L' : (ℂ × ℝ) ≃L[ℝ] ℂ × ℝ := L.prodCongr (ContinuousLinearEquiv.refl ℝ ℝ)
  have hPd : HasFDerivAt (Prod.map (χ ∘ e) (id : ℝ → ℝ)) (L' : ℂ × ℝ →L[ℝ] ℂ × ℝ) (a, t) :=
    (hu.prodMap (a, t) (hasFDerivAt_id t))
  have hPc : ∀ᶠ y in 𝓝 (a, t), ContinuousAt (Prod.map (χ ∘ e) (id : ℝ → ℝ)) y := by
    filter_upwards [(continuous_fst.tendsto' (a, t) a rfl).eventually
      (hec.and (hec.self_of_nhds.preimage_mem_nhds (χ.open_source.mem_nhds hχ)))] with y hy
    exact (((χ.continuousAt hy.2).comp hy.1).comp continuousAt_fst).prodMk continuousAt_snd
  have hlin := hdeg'.comp_affine_of_hasFDerivAt hPd hPc (W.open_source.mem_nhds hWs)
    W.continuousOn W.injOn
  refine ⟨W, L, hWs, fun b hb => ⟨κ.symm (m (χ.symm b.1, b.2)), rfl, ?_⟩, ?_, ?_⟩
  · have hb2 : m (χ.symm b.1, b.2) ∈ κ.target := hb.2.1
    rw [hκe, κ.right_inv hb2, hmk]
  · exact hor
  · have h := IsOrientationPreservingAt.comp (g := fun v : ℂ × ℝ => v + (a, t)) (x := 0)
      (by rw [zero_add]; exact hlin) (isOrientationPreservingAt_add_right _ _)
    refine h.congr (Eventually.of_forall fun v => ?_)
    simp [L', Prod.map, add_comm t]

/-- A lift of the identity from one oriented structure of the mapping torus to another has local
degree one in coordinates at every point. -/
theorem isOrientationPreservingAt_coordinateMap_of_isOrientedFor
    {K K' : CompleteStructure (MappingTorusB φ)} (hK : IsOrientedFor o φ K)
    (hK' : IsOrientedFor o φ K') (f : C(UpperHalfSpace, UpperHalfSpace))
    (hf : ∀ p, K'.proj (f p) = K.proj p) (p : UpperHalfSpace) :
    IsOrientationPreservingAt (coordinateMap f) (coords p) := by
  obtain ⟨⟨c, t⟩, hct⟩ := MappingTorusB.mk_surjective (φ := φ) (K.proj p)
  obtain ⟨W, L, hs, hW, hL, hdeg⟩ := hK.exists_lifted_chart c t
  obtain ⟨W', L', hs', hW', hL', hdeg'⟩ := hK'.exists_lifted_chart c t
  obtain ⟨q₀, hq₀, hq₀p⟩ := hW _ hs
  -- it is enough to treat the point of `W` over `(c, t)`
  obtain ⟨γ, hγ⟩ := K.proj_isQuotientCoveringMap.apply_eq_iff_mem_orbit.1
    (show K.proj p = K.proj q₀ by
      rw [hq₀p, ← hct, (chartAt ℂ c).left_inv (mem_chart_source ℂ c)])
  obtain ⟨B, hB⟩ := hK.1 γ.2
  have hpγ : moebius B q₀ = p := (congrArg (fun g : _ ≃ᵢ _ => g q₀) hB).trans hγ
  let g : C(UpperHalfSpace, UpperHalfSpace) := f.comp ⟨moebius B, (moebius B).continuous⟩
  have hg : ∀ q, K'.proj (g q) = K.proj q := fun q => (hf _).trans <|
    K.proj_isQuotientCoveringMap.apply_eq_iff_mem_orbit.2 ⟨γ, by
      show γ.1 q = moebius B q
      rw [hB]⟩
  suffices key : IsOrientationPreservingAt (coordinateMap g) (coords q₀) by
    have hinv : coordinateMap (moebius B⁻¹) (coords p) = coords q₀ := by
      rw [coordinateMap_coords, map_inv, ← hpγ, IsometryEquiv.inv_apply_self]
    refine (IsOrientationPreservingAt.comp (g := coordinateMap (moebius B⁻¹)) (by rw [hinv]; exact key)
      (isOrientationPreservingAt_moebius B⁻¹ (x := coords p) p.t_pos)).congr ?_
    filter_upwards [UpperHalfSpace.isOpenEmbedding_coords.isOpen_range.mem_nhds ⟨p, rfl⟩] with y hy
    obtain ⟨q, rfl⟩ := hy
    rw [Function.comp_apply, coordinateMap_coords, coordinateMap_coords, coordinateMap_coords]
    show coords (f (moebius B (moebius B⁻¹ q))) = _
    rw [map_inv, IsometryEquiv.apply_inv_self]
  -- both structures read through the linear isomorphism of the second
  let M : (ℂ × ℝ) ≃L[ℝ] ℂ × ℝ := (L'.trans L.symm).prodCongr (ContinuousLinearEquiv.refl ℝ ℝ)
  have hM : 0 < (M : ℂ × ℝ →L[ℝ] ℂ × ℝ).det := by
    have h1 : 0 < LinearMap.det ((L'.trans L.symm).toLinearEquiv : ℂ →ₗ[ℝ] ℂ) := by
      refine (_root_.Orientation.map_eq_iff_det_pos (_root_.Orientation.reindex ℝ ℂ
        (finCongr Complex.finrank_real_complex.symm) Complex.orientation) _
        (Fintype.card_fin _)).1 ?_
      have hcomp : ∀ (f g : ℂ ≃ₗ[ℝ] ℂ) (x : _root_.Orientation ℝ ℂ (Fin (finrank ℝ ℂ))),
          _root_.Orientation.map _ (f.trans g) x =
            _root_.Orientation.map _ g (_root_.Orientation.map _ f x) := fun f g x => by
        induction x using Module.Ray.ind
        rfl
      refine (_root_.Orientation.map (Fin (finrank ℝ ℂ)) L.toLinearEquiv).injective ?_
      rw [← hcomp, hL]
      rwa [show (L'.trans L.symm).toLinearEquiv.trans L.toLinearEquiv = L'.toLinearEquiv from
        LinearEquiv.ext fun v => L.apply_symm_apply (L' v)]
    show 0 < LinearMap.det (LinearMap.prodMap ((L'.trans L.symm).toLinearEquiv : ℂ →ₗ[ℝ] ℂ)
      (LinearMap.id : ℝ →ₗ[ℝ] ℝ))
    rwa [LinearMap.det_prodMap, LinearMap.det_id, mul_one]
  let T : ℂ × ℝ ≃ₜ ℂ × ℝ := (L'.prodCongr (ContinuousLinearEquiv.refl ℝ ℝ)).toHomeomorph.trans
    (Homeomorph.addLeft (chartAt ℂ c c, t))
  let Φ := T.toOpenPartialHomeomorph.trans W
  have hΦ : IsOrientationPreservingAt Φ 0 := by
    have h := IsOrientationPreservingAt.comp (g := (M : ℂ × ℝ →L[ℝ] ℂ × ℝ)) (x := 0)
      (by rw [map_zero]; exact hdeg) ((M : ℂ × ℝ →L[ℝ] ℂ × ℝ).isOrientationPreservingAt_of_det_pos hM 0)
    refine h.congr (Eventually.of_forall fun v => ?_)
    simp [Φ, T, M]
  have hT0 : T 0 = (chartAt ℂ c c, t) := by simp [T]
  have hΦ0 : (0 : ℂ × ℝ) ∈ Φ.source := ⟨trivial, by simpa [hT0] using hs⟩
  have hΦval : Φ 0 = coords q₀ := by simp [Φ, hT0, hq₀]
  -- the lift carries one chart to a translate of the other
  obtain ⟨q₁, hq₁, hq₁p⟩ := hW' _ hs'
  obtain ⟨δ, hδ⟩ := K'.proj_isQuotientCoveringMap.apply_eq_iff_mem_orbit.1
    (show K'.proj (g q₀) = K'.proj q₁ by rw [hg, hq₀p, hq₁p])
  obtain ⟨B', hB'⟩ := hK'.1 δ.2
  have hev : coordinateMap g ∘ W =ᶠ[𝓝 (chartAt ℂ c c, t)] coordinateMap (moebius B') ∘ W' := by
    obtain ⟨κ, hκ, hκe⟩ := K'.proj_isQuotientCoveringMap.isCoveringMap.isLocalHomeomorph (g q₀)
    have hcg : ContinuousAt (coordinateMap g ∘ W) (chartAt ℂ c c, t) :=
      (continuousAt_coordinateMap g.continuous (by rw [← hq₀]; exact q₀.t_pos)).comp
        (W.continuousAt hs)
    have hcb : ContinuousAt (coordinateMap (moebius B') ∘ W') (chartAt ℂ c c, t) :=
      (continuousAt_coordinateMap (moebius B').continuous (by rw [← hq₁]; exact q₁.t_pos)).comp
        (W'.continuousAt hs')
    have hN : coords '' κ.source ∈ 𝓝 (coords (g q₀)) :=
      (UpperHalfSpace.isOpenEmbedding_coords.isOpenMap _ κ.open_source).mem_nhds
        (mem_image_of_mem _ hκ)
    have hBq : moebius B' q₁ = g q₀ := (congrArg (fun g : _ ≃ᵢ _ => g q₁) hB').trans hδ
    filter_upwards [W.open_source.mem_nhds hs, W'.open_source.mem_nhds hs',
      hcg.preimage_mem_nhds (by rwa [Function.comp_apply, ← hq₀, coordinateMap_coords]),
      hcb.preimage_mem_nhds (by rwa [Function.comp_apply, ← hq₁, coordinateMap_coords, hBq])]
      with b hb hb' h1 h2
    obtain ⟨q, hq, hqp⟩ := hW b hb
    obtain ⟨q', hq', hqp'⟩ := hW' b hb'
    simp only [mem_preimage, Function.comp_apply, ← hq, ← hq', coordinateMap_coords] at h1 h2 ⊢
    obtain ⟨x, hx, hxe⟩ := h1
    obtain ⟨x', hx', hxe'⟩ := h2
    rw [UpperHalfSpace.coords_injective hxe] at hx
    rw [UpperHalfSpace.coords_injective hxe'] at hx'
    refine congrArg coords (κ.injOn hx hx' ?_)
    rw [← hκe, hg, hqp, ← hqp']
    exact (K'.proj_isQuotientCoveringMap.apply_eq_iff_mem_orbit.2 ⟨δ, by
      show δ.1 q' = moebius B' q'
      rw [hB']⟩).symm
  have hgΦ : IsOrientationPreservingAt (coordinateMap g ∘ Φ) 0 := by
    have hW0 : W' (chartAt ℂ c c, t) = coords q₁ := hq₁.symm
    have h := IsOrientationPreservingAt.comp
      (g := fun v : ℂ × ℝ => W' ((chartAt ℂ c c, t) + (L' v.1, v.2)))
      (k := coordinateMap (moebius B'))
      (isOrientationPreservingAt_moebius B' (by simp [hW0, coords, q₁.t_pos])) hdeg'
    refine h.congr ?_
    filter_upwards [(T.continuous.tendsto' 0 _ hT0).eventually hev] with v hv
    exact hv.symm
  have hΦ' : Φ 0 ∈ Φ.target := Φ.map_source hΦ0
  have hk : IsOrientationPreservingAt Φ.symm (Φ 0) := hΦ.of_leftInverse (Φ.left_inv hΦ0)
    (eventually_of_mem (Φ.open_target.mem_nhds hΦ') fun z hz => Φ.symm.continuousAt hz)
    (eventually_of_mem (Φ.open_target.mem_nhds hΦ') fun z hz => Φ.right_inv hz)
  rw [← hΦval]
  refine (IsOrientationPreservingAt.comp (g := Φ.symm) (by rw [Φ.left_inv hΦ0]; exact hgΦ) hk).congr
    (eventually_of_mem (Φ.open_target.mem_nhds hΦ') fun z hz => ?_)
  simp [Φ.right_inv hz]

end Hyperbolic

end
