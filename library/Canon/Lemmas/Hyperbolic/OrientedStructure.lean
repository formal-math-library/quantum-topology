/-
A structure of a mapping torus with orientation preserving group, or its mirror image, induces a
given orientation.
-/
import Canon.Lemmas.FareySet.DiscModel
import Canon.Lemmas.Hyperbolic.DeckHolonomyFibre
import Canon.Lemmas.Hyperbolic.FibreOrientation
import Canon.Lemmas.Hyperbolic.OrientationSign
import Canon.Lemmas.Manifold.Orientation.Descent
import Canon.Lemmas.Manifold.Orientation.PreservesAt
import Canon.Lemmas.Topology.LocalDegreeTransport
import Mathlib.Geometry.Manifold.ContMDiff.Atlas

/-!
# Orienting a hyperbolic structure of a mapping torus

Let the group of a complete hyperbolic structure of the mapping torus of a homeomorphism of a
connected oriented surface preserve orientation.  Two lifts of the mapping torus near a point
differ by an element of the group, so the local degree of a lift, read in a positive chart of the
surface, is a locally constant sign on the product of the surface with the line.  Hence the
structure or its mirror image induces the orientation, and gives a holonomy on the deck group.

## Main results

* `Hyperbolic.CompleteStructure.exists_isOrientedFor`: the structure or its mirror image.
* `Hyperbolic.CompleteStructure.exists_isDeckHolonomy`: the holonomy of the fibre on the deck
  group.
-/

open Set Filter Topology Module
open scoped Manifold

noncomputable section

universe u

namespace Hyperbolic

open UpperHalfSpace FareySet

/-- Conjugation of the plane, with the identity on heights. -/
abbrev conjHeight : (ℂ × ℝ) ≃L[ℝ] ℂ × ℝ :=
  Complex.conjCLE.prodCongr (ContinuousLinearEquiv.refl ℝ ℝ)

/-- The reflection read in coordinates. -/
theorem coords_reflection (p : UpperHalfSpace) : coords (reflection p) = conjHeight (coords p) :=
  rfl

/-- Conjugation of the plane reverses the orientation of `ℂ × ℝ`. -/
theorem det_conjHeight_neg :
    LinearMap.det (conjHeight.toLinearEquiv : ℂ × ℝ →ₗ[ℝ] ℂ × ℝ) < 0 := by
  show LinearMap.det (LinearMap.prodMap (Complex.conjAe.toLinearEquiv : ℂ →ₗ[ℝ] ℂ)
    (LinearMap.id : ℝ →ₗ[ℝ] ℝ)) < 0
  rw [LinearMap.det_prodMap, LinearMap.det_id, mul_one,
    show LinearMap.det (Complex.conjAe.toLinearEquiv : ℂ →ₗ[ℝ] ℂ) = -1 from Complex.det_conjAe]
  norm_num

/-- The square of the reflection is the identity, so it is its own inverse. -/
theorem reflection_inv : (reflection : UpperHalfSpace ≃ᵢ UpperHalfSpace)⁻¹ = reflection :=
  inv_eq_of_mul_eq_one_right reflection_mul_reflection

/-- The reflection is an involution. -/
theorem reflection_reflection (p : UpperHalfSpace) : reflection (reflection p) = p := by
  rw [← IsometryEquiv.mul_apply, reflection_mul_reflection]
  rfl

/-- A Möbius transformation after a map does not change local degree one. -/
theorem isOrientationPreservingAt_coords_of_moebius (A : Matrix.SpecialLinearGroup (Fin 2) ℂ)
    {F : ℂ × ℝ → UpperHalfSpace} {x : ℂ × ℝ}
    (h : IsOrientationPreservingAt (fun y => coords (moebius A (F y))) x) :
    IsOrientationPreservingAt (fun y => coords (F y)) x := by
  refine ((isOrientationPreservingAt_moebius A⁻¹ (x := coords (moebius A (F x)))
    (moebius A (F x)).t_pos).comp h).congr (Eventually.of_forall fun y => ?_)
  rw [Function.comp_apply, coordinateMap_coords, map_inv, IsometryEquiv.inv_apply_self]

variable {S : Type u} [TopologicalSpace S]

namespace CompleteStructure

variable {φ : S ≃ₜ S}

/-- Through every point over a point of the mapping torus there is a lift of the covering of the
mapping torus that is continuous and injective on a neighbourhood. -/
theorem exists_lift_near (K : CompleteStructure (MappingTorusB φ)) (b : S × ℝ) :
    ∃ (D : S × ℝ → UpperHalfSpace) (N : Set (S × ℝ)), IsOpen N ∧ b ∈ N ∧ ContinuousOn D N ∧
      InjOn D N ∧ ∀ x ∈ N, K.proj (D x) = MappingTorusB.mk φ x := by
  obtain ⟨q, hq⟩ := K.proj_isQuotientCoveringMap.surjective (MappingTorusB.mk φ b)
  obtain ⟨κ, hκ, hκe⟩ := K.proj_isQuotientCoveringMap.isCoveringMap.isLocalHomeomorph q
  obtain ⟨m, hm, hme⟩ :=
    (MappingTorusB.isPresentation_mk (φ := φ)).isCoveringMap.isLocalHomeomorph b
  refine ⟨m.trans κ.symm, (m.trans κ.symm).source, (m.trans κ.symm).open_source, ⟨hm, ?_⟩,
    (m.trans κ.symm).continuousOn, (m.trans κ.symm).injOn, fun x hx => ?_⟩
  · show m b ∈ κ.target
    rw [← congrFun hme b, ← hq, congrFun hκe q]
    exact κ.map_source hκ
  · have hx' : m x ∈ κ.target := hx.2
    show K.proj (κ.symm (m x)) = _
    rw [congrFun hκe, κ.right_inv hx', congrFun hme]

/-- Two lifts near a point differ by an element of the group. -/
theorem exists_eventuallyEq_of_lifts (K : CompleteStructure (MappingTorusB φ)) {b : S × ℝ}
    {D D' : S × ℝ → UpperHalfSpace} (hD : ContinuousAt D b) (hD' : ContinuousAt D' b)
    (hp : ∀ᶠ x in 𝓝 b, K.proj (D x) = MappingTorusB.mk φ x)
    (hp' : ∀ᶠ x in 𝓝 b, K.proj (D' x) = MappingTorusB.mk φ x) :
    ∃ γ ∈ K.Γ, ∀ᶠ x in 𝓝 b, D x = γ (D' x) := by
  obtain ⟨γ, hγ, hγD⟩ := K.proj_eq_iff_exists_mem.1
    (hp'.self_of_nhds.trans hp.self_of_nhds.symm)
  obtain ⟨U, hU, hinj⟩ :=
    K.proj_isQuotientCoveringMap.isCoveringMap.isLocalHomeomorph.isLocallyInjective (D b)
  refine ⟨γ, hγ, ?_⟩
  have h1 : ∀ᶠ x in 𝓝 b, D x ∈ U := hD.eventually_mem (hU.mem_nhds hinj.1)
  have h2 : ∀ᶠ x in 𝓝 b, γ (D' x) ∈ U :=
    (γ.continuous.continuousAt.comp hD').eventually_mem
      (hU.mem_nhds (by rw [Function.comp_apply, hγD]; exact hinj.1))
  filter_upwards [h1, h2, hp, hp'] with x hx1 hx2 hx3 hx4
  exact hinj.2 hx1 hx2 (by rw [K.proj_apply_of_mem hγ, hx3, hx4])

/-- The mirror image of a structure with orientation preserving group has one. -/
theorem moved_reflection_le {K : CompleteStructure (MappingTorusB φ)}
    (h : K.Γ ≤ orientationPreserving) : (K.moved reflection).Γ ≤ orientationPreserving := by
  rintro _ ⟨γ, hγ, rfl⟩
  show reflection * γ * reflection⁻¹ ∈ orientationPreserving
  rw [reflection_inv]
  exact reflection_mul_mul_reflection_mem (h hγ)

variable [ChartedSpace ℂ S] [IsManifold 𝓘(ℝ, ℂ) 1 S] (o : Manifold.Orientation 𝓘(ℝ, ℂ) S)

/-- The structure induces the orientation at one point: the condition of `IsOrientedFor` there. -/
def IsOrientedAt (K : CompleteStructure (MappingTorusB φ)) (b : S × ℝ) : Prop :=
  ∃ (D : S × ℝ → UpperHalfSpace) (e : ℂ → S) (a : ℂ), ContinuousAt D b ∧
    (∀ᶠ x in 𝓝 b, K.proj (D x) = MappingTorusB.mk φ x) ∧ e a = b.1 ∧
    (∀ᶠ z in 𝓝 a, ContinuousAt e z) ∧ DiscModel.plane.PreservesAt o e a ∧
    IsOrientationPreservingAt (fun y : ℂ × ℝ => coords (D (e y.1, y.2))) (a, b.2)

/-- Inducing the orientation at every point. -/
theorem isOrientedFor_iff (K : CompleteStructure (MappingTorusB φ)) :
    IsOrientedFor o φ K ↔ K.Γ ≤ orientationPreserving ∧ ∀ b, K.IsOrientedAt o b :=
  ⟨fun h => ⟨h.1, fun b => h.2 b.1 b.2⟩, fun h => ⟨h.1, fun c t => h.2 (c, t)⟩⟩

end CompleteStructure

variable [ChartedSpace ℂ S] [IsManifold 𝓘(ℝ, ℂ) 1 S] {o : Manifold.Orientation 𝓘(ℝ, ℂ) S}

variable (o) in
/-- Every point of an oriented surface is in a chart that is positive near it. -/
theorem exists_positive_chart (c : S) :
    ∃ Q : OpenPartialHomeomorph ℂ S, c ∈ Q.target ∧ Q.MDifferentiable 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∧
      ∀ᶠ z in 𝓝 (Q.symm c), DiscModel.plane.PreservesAt o Q z := by
  set χ := chartAt ℂ c
  have hc : c ∈ χ.source := mem_chart_source ℂ c
  have ht : χ c ∈ χ.target := χ.map_source hc
  have hd := mdifferentiable_chart (I := 𝓘(ℝ, ℂ)) c
  have hsm : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 χ.symm (χ c) :=
    contMDiffOn_chart_symm.contMDiffAt (χ.open_target.mem_nhds ht)
  rcases Manifold.Orientation.preservesAt_or_neg DiscModel.plane o
    (hd.symm.mfderiv_bijective ht) with h | h
  · exact ⟨χ.symm, hc, hd.symm, h.eventually hsm⟩
  · let cj : OpenPartialHomeomorph ℂ ℂ :=
      Complex.conjLIE.toHomeomorph.toOpenPartialHomeomorph
    have hcjd : cj.MDifferentiable 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) :=
      ⟨fun x _ => (Complex.conjCLE.differentiableAt (x := x)).mdifferentiableAt.mdifferentiableWithinAt,
        fun x _ => (Complex.conjCLE.differentiableAt (x := x)).mdifferentiableAt.mdifferentiableWithinAt⟩
    refine ⟨cj.trans χ.symm, ⟨hc, trivial⟩, hcjd.trans hd.symm, ?_⟩
    show ∀ᶠ z in 𝓝 (cj.symm (χ c)), DiscModel.plane.PreservesAt o (χ.symm ∘ cj) z
    have hcc : cj (cj.symm (χ c)) = χ c := cj.right_inv trivial
    have hcm : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 cj (cj.symm (χ c)) :=
      Complex.conjCLE.contDiff.contDiffAt.contMDiffAt
    have hsm' : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 χ.symm (cj (cj.symm (χ c))) := by rwa [hcc]
    have hcomp : DiscModel.plane.PreservesAt o (χ.symm ∘ cj) (cj.symm (χ c)) := by
      refine Manifold.Orientation.PreservesAt.comp (o' := -DiscModel.plane) (by rw [hcc]; exact h.of_neg_right)
        ?_ (hsm'.mdifferentiableAt one_ne_zero) (hcm.mdifferentiableAt one_ne_zero)
      refine ⟨Complex.conjLIE.toLinearEquiv, fun v => ?_, ?_⟩
      · have hd' : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) cj (cj.symm (χ c))
            (Complex.conjCLE : ℂ →L[ℝ] ℂ) :=
          hasMFDerivAt_iff_hasFDerivAt.2 Complex.conjCLE.hasFDerivAt
        rw [hd'.mfderiv]
        rfl
      · refine (Manifold.Orientation.reindex_finCongr_self _ _).trans ?_
        exact (_root_.Orientation.map_eq_neg_iff_det_neg (M := ℂ) _ Complex.conjLIE.toLinearEquiv
          (by simp)).2 (by rw [DiscModel.det_conj_equiv]; norm_num)
    exact hcomp.eventually (ContMDiffAt.comp _ hsm' hcm)

/-- Local degree one through a positive parametrisation that is differentiable at one point is
local degree one through a positive chart. -/
theorem isOrientationPreservingAt_positive_chart {Q : OpenPartialHomeomorph ℂ S}
    (hQd : Q.MDifferentiable 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ)) {c : S} (hc : c ∈ Q.target)
    (hQp : DiscModel.plane.PreservesAt o Q (Q.symm c)) {e : ℂ → S} {a : ℂ} (hea : e a = c)
    (hec : ∀ᶠ z in 𝓝 a, ContinuousAt e z) (hpres : DiscModel.plane.PreservesAt o e a)
    {G : S × ℝ → ℂ × ℝ} {N : Set (S × ℝ)} (hN : IsOpen N) {t : ℝ} (hb : (c, t) ∈ N)
    (hGc : ContinuousOn G N) (hGi : InjOn G N)
    (h : IsOrientationPreservingAt (fun y : ℂ × ℝ => G (e y.1, y.2)) (a, t)) :
    IsOrientationPreservingAt (fun y : ℂ × ℝ => G (Q y.1, y.2)) (Q.symm c, t) := by
  have he : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e a := by
    obtain ⟨A, hA, -⟩ := hpres
    by_contra hnot
    have h1 := hA (show TangentSpace 𝓘(ℝ, ℂ) a from (1 : ℂ))
    rw [mfderiv_zero_of_not_mdifferentiableAt hnot] at h1
    exact one_ne_zero (α := ℂ) (A.injective (h1.trans (map_zero A).symm))
  subst hea
  set w := Q.symm (e a) with hw
  have hwQ : Q w = e a := Q.right_inv hc
  have hws : w ∈ Q.source := Q.map_target hc
  have hsd : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Q.symm (e a) := hQd.mdifferentiableAt_symm hc
  have hinv : o.PreservesAt DiscModel.plane Q.symm (e a) := by
    rw [← hwQ]
    exact Manifold.Orientation.PreservesAt.of_comp_right hQp
      ((DiscModel.plane.preservesAt_id w).congr_of_eventuallyEq
        ((Q.eventually_left_inverse hws).mono fun y hy => hy.symm))
      (by rw [hwQ]; exact hsd) (hQd.mdifferentiableAt hws)
  -- the change of parametrisation and its derivative
  obtain ⟨A, hA, hAo⟩ := hinv.comp hpres hsd he
  let L₀ : ℂ ≃L[ℝ] ℂ := (show ℂ ≃ₗ[ℝ] ℂ from A).toContinuousLinearEquiv
  have hk : HasFDerivAt (Q.symm ∘ e) (L₀ : ℂ →L[ℝ] ℂ) a := by
    have h1 := hasMFDerivAt_iff_hasFDerivAt.1 (hsd.comp a he).hasMFDerivAt
    exact h1.congr_fderiv (ContinuousLinearMap.ext fun v => (hA v).symm)
  have hdet : 0 < LinearMap.det (L₀.toLinearEquiv : ℂ →ₗ[ℝ] ℂ) :=
    (_root_.Orientation.map_eq_iff_det_pos _ _ (Fintype.card_fin _)).1
      ((Manifold.Orientation.reindex_finCongr_self _ _).symm.trans hAo)
  let L : (ℂ × ℝ) ≃L[ℝ] ℂ × ℝ := L₀.prodCongr (ContinuousLinearEquiv.refl ℝ ℝ)
  have hL : 0 < (L : ℂ × ℝ →L[ℝ] ℂ × ℝ).det := by
    show 0 < LinearMap.det (LinearMap.prodMap (L₀.toLinearEquiv : ℂ →ₗ[ℝ] ℂ)
      (LinearMap.id : ℝ →ₗ[ℝ] ℝ))
    rwa [LinearMap.det_prodMap, LinearMap.det_id, mul_one]
  set x : ℂ × ℝ := (a, t)
  set P : ℂ × ℝ → ℂ × ℝ := Prod.map (Q.symm ∘ e) id with hPdef
  have hP : HasFDerivAt P (L : ℂ × ℝ →L[ℝ] ℂ × ℝ) x := hk.prodMap (a, t) (hasFDerivAt_id t)
  have hPc : ∀ᶠ y in 𝓝 x, ContinuousAt P y := by
    filter_upwards [(continuous_fst.tendsto' x a rfl).eventually
      (hec.and (hec.self_of_nhds.preimage_mem_nhds (Q.open_target.mem_nhds hc)))] with y hy
    exact (((Q.symm.continuousAt hy.2).comp hy.1).comp continuousAt_fst).prodMk continuousAt_snd
  -- the map read in the chart
  set Ψ : ℂ × ℝ → ℂ × ℝ := fun y => G (Q y.1, y.2)
  set U : Set (ℂ × ℝ) := Q.source ×ˢ univ ∩ (fun y : ℂ × ℝ => (Q y.1, y.2)) ⁻¹' N
  have hQc : ContinuousOn (fun y : ℂ × ℝ => (Q y.1, y.2)) (Q.source ×ˢ univ) :=
    (Q.continuousOn.comp continuousOn_fst fun y hy => hy.1).prodMk continuousOn_snd
  have hU : IsOpen U := hQc.isOpen_inter_preimage (Q.open_source.prod isOpen_univ) hN
  have hxU : P x ∈ U := ⟨⟨hws, trivial⟩, by show (Q w, t) ∈ N; rwa [hwQ]⟩
  have hΨc : ContinuousOn Ψ U := hGc.comp (hQc.mono inter_subset_left) fun y hy => hy.2
  have hΨi : InjOn Ψ U := fun y hy z hz hyz => by
    have := hGi hy.2 hz.2 hyz
    exact Prod.ext (Q.injOn hy.1.1 hz.1.1 (congrArg Prod.fst this :)) (congrArg Prod.snd this :)
  have hΨP : IsOrientationPreservingAt (Ψ ∘ P) x := by
    refine h.congr ?_
    filter_upwards [(continuous_fst.tendsto' x a rfl).eventually
      (hec.self_of_nhds.preimage_mem_nhds (Q.open_target.mem_nhds hc))] with y hy
    show G (e y.1, y.2) = G (Q (Q.symm (e y.1)), y.2)
    rw [Q.right_inv hy]
  have hlin := hΨP.comp_affine_of_hasFDerivAt hP hPc (hU.mem_nhds hxU) hΨc hΨi
  set f : ℂ × ℝ → ℂ × ℝ := fun y => P x + L (y - x)
  have hfd : ∀ y, HasFDerivAt f (L : ℂ × ℝ →L[ℝ] ℂ × ℝ) y := fun y =>
    ((L : ℂ × ℝ →L[ℝ] ℂ × ℝ).hasFDerivAt.comp y ((hasFDerivAt_id y).sub_const x)).const_add _
  have hfc : Continuous f := by fun_prop
  have hf : IsOrientationPreservingAt f x :=
    isOrientationPreservingAt_of_hasFDerivAt (hfd x) (Eventually.of_forall fun y => hfc.continuousAt) hL
  have hfin : IsOrientationPreservingAt Ψ (f x) :=
    hlin.of_comp_right hf isOpen_univ hfc.continuousOn
      (fun y _ z _ hyz => sub_left_inj.1 (L.injective (add_left_cancel hyz))) trivial
  simpa [f, P, x] using hfin

namespace CompleteStructure

variable {φ : S ≃ₜ S}

variable (o)

/-- Near every point the structure, or its mirror image, induces the orientation. -/
theorem eventually_isOrientedAt (K : CompleteStructure (MappingTorusB φ)) (b : S × ℝ) :
    (∀ᶠ x in 𝓝 b, K.IsOrientedAt o x) ∨ ∀ᶠ x in 𝓝 b, (K.moved reflection).IsOrientedAt o x := by
  obtain ⟨Q, hcQ, -, hQp⟩ := exists_positive_chart o b.1
  obtain ⟨D, N, hN, hbN, hDc, hDi, hDp⟩ := K.exists_lift_near b
  set G : ℂ × ℝ → ℂ × ℝ := fun y => coords (D (Q y.1, y.2))
  set U : Set (ℂ × ℝ) := Q.source ×ˢ univ ∩ (fun y : ℂ × ℝ => (Q y.1, y.2)) ⁻¹' N
  have hQc : ContinuousOn (fun y : ℂ × ℝ => (Q y.1, y.2)) (Q.source ×ˢ univ) :=
    (Q.continuousOn.comp continuousOn_fst fun y hy => hy.1).prodMk continuousOn_snd
  have hU : IsOpen U := hQc.isOpen_inter_preimage (Q.open_source.prod isOpen_univ) hN
  have hxU : (Q.symm b.1, b.2) ∈ U :=
    ⟨⟨Q.map_target hcQ, trivial⟩, by show (Q (Q.symm b.1), b.2) ∈ N; rwa [Q.right_inv hcQ]⟩
  have hGc : ContinuousOn G U := UpperHalfSpace.continuous_coords.comp_continuousOn
    (hDc.comp (hQc.mono inter_subset_left) fun y hy => hy.2)
  have hGi : InjOn G U := fun y hy z hz hyz => by
    have := hDi hy.2 hz.2 (coords_injective hyz)
    exact Prod.ext (Q.injOn hy.1.1 hz.1.1 (congrArg Prod.fst this :)) (congrArg Prod.snd this :)
  have hf : ContinuousAt (fun x : S × ℝ => (Q.symm x.1, x.2)) b :=
    ((Q.symm.continuousAt hcQ).comp continuousAt_fst).prodMk continuousAt_snd
  have hnear : ∀ᶠ x in 𝓝 b, x ∈ N ∧ x.1 ∈ Q.target ∧ DiscModel.plane.PreservesAt o Q (Q.symm x.1) :=
    (hN.eventually_mem hbN).and <|
      (continuousAt_fst.eventually_mem (Q.open_target.mem_nhds hcQ)).and <|
        ((Q.symm.continuousAt hcQ).comp continuousAt_fst).eventually hQp
  have hQev : ∀ {x : S}, x ∈ Q.target → ∀ᶠ z in 𝓝 (Q.symm x), ContinuousAt Q z := fun hx =>
    (Q.open_source.eventually_mem (Q.map_target hx)).mono fun z hz => Q.continuousAt hz
  rcases LocalDegree.isOrientationPreservingAt_or_comp_of_det_neg
    (by simp [Complex.finrank_real_complex]) hU hGc hGi hxU conjHeight det_conjHeight_neg with h | h
  · refine Or.inl ?_
    filter_upwards [hnear, hf.eventually
      (LocalDegree.eventually_isOrientationPreservingAt' hU hGc hGi hxU h)] with x ⟨h1, h2, h3⟩ hx
    exact ⟨D, Q, Q.symm x.1, hDc.continuousAt (hN.mem_nhds h1),
      eventually_of_mem (hN.mem_nhds h1) hDp, Q.right_inv h2, hQev h2, h3, hx⟩
  · refine Or.inr ?_
    filter_upwards [hnear, hf.eventually (LocalDegree.eventually_isOrientationPreservingAt' hU
      (conjHeight.continuous.comp_continuousOn hGc)
      (fun y hy z hz hyz => hGi hy hz (conjHeight.injective hyz)) hxU h)] with x ⟨h1, h2, h3⟩ hx
    exact ⟨fun y => reflection (D y), Q, Q.symm x.1,
      reflection.continuous.continuousAt.comp (hDc.continuousAt (hN.mem_nhds h1)),
      eventually_of_mem (hN.mem_nhds h1) fun y hy => (proj_moved_apply K reflection _).trans
        (hDp y hy), Q.right_inv h2, hQev h2, h3, hx.congr (Eventually.of_forall fun y => rfl)⟩

/-- A structure with orientation preserving group and its mirror image do not both induce the
orientation at a point. -/
theorem not_isOrientedAt_moved {K : CompleteStructure (MappingTorusB φ)}
    (hK : K.Γ ≤ orientationPreserving) {b : S × ℝ} (h : K.IsOrientedAt o b) :
    ¬ (K.moved reflection).IsOrientedAt o b := by
  rintro ⟨D', e', a', hD', hp', hea', hec', hpres', hdeg'⟩
  obtain ⟨D, e, a, hD, hp, hea, hec, hpres, hdeg⟩ := h
  obtain ⟨Q, hcQ, hQd, hQp⟩ := exists_positive_chart o b.1
  obtain ⟨D₀, N, hN, hbN, hDc, hDi, hDp⟩ := K.exists_lift_near b
  have hD₀ := hDc.continuousAt (hN.mem_nhds hbN)
  have hp₀ := eventually_of_mem (hN.mem_nhds hbN) hDp
  have hsub : ∀ {e : ℂ → S} {a : ℂ}, e a = b.1 → (∀ᶠ z in 𝓝 a, ContinuousAt e z) →
      Tendsto (fun y : ℂ × ℝ => (e y.1, y.2)) (𝓝 (a, b.2)) (𝓝 b) := fun {e a} h1 h2 => by
    have : ContinuousAt (fun y : ℂ × ℝ => (e y.1, y.2)) (a, b.2) :=
      (h2.self_of_nhds.comp continuousAt_fst).prodMk continuousAt_snd
    simpa [ContinuousAt, h1] using this
  -- both read through one lift of the structure
  obtain ⟨γ, hγ, hγD⟩ := K.exists_eventuallyEq_of_lifts hD hD₀ hp hp₀
  obtain ⟨γ', hγ', hγD'⟩ := K.exists_eventuallyEq_of_lifts
    (reflection.continuous.continuousAt.comp hD') hD₀
    (hp'.mono fun x hx => ((proj_moved_apply K reflection (reflection (D' x))).symm.trans
      (by rw [reflection_reflection]; exact hx))) hp₀
  obtain ⟨A, rfl⟩ := hK hγ
  obtain ⟨B, hB⟩ := reflection_mul_mul_reflection_mem (hK hγ')
  have h1 : IsOrientationPreservingAt (fun y : ℂ × ℝ => coords (D₀ (e y.1, y.2))) (a, b.2) := by
    refine isOrientationPreservingAt_coords_of_moebius A (hdeg.congr ?_)
    filter_upwards [(hsub hea hec).eventually hγD] with y hy
    exact congrArg coords hy
  have h2 : IsOrientationPreservingAt
      (fun y : ℂ × ℝ => conjHeight (coords (D₀ (e' y.1, y.2)))) (a', b.2) := by
    refine (isOrientationPreservingAt_coords_of_moebius B
      (F := fun y : ℂ × ℝ => reflection (D₀ (e' y.1, y.2))) (hdeg'.congr ?_))
    filter_upwards [(hsub hea' hec').eventually hγD'] with y hy
    have hy' : reflection (D' (e' y.1, y.2)) = γ' (D₀ (e' y.1, y.2)) := hy
    rw [hB, IsometryEquiv.mul_apply, IsometryEquiv.mul_apply, reflection_reflection, ← hy',
      reflection_reflection]
  have hGi : InjOn (fun x => coords (D₀ x)) N := fun x hx y hy hxy =>
    hDi hx hy (coords_injective hxy)
  have hGc : ContinuousOn (fun x => coords (D₀ x)) N :=
    UpperHalfSpace.continuous_coords.comp_continuousOn hDc
  have e1 := isOrientationPreservingAt_positive_chart hQd hcQ hQp.self_of_nhds hea hec hpres hN
    (t := b.2) hbN hGc hGi h1
  have e2 := isOrientationPreservingAt_positive_chart hQd hcQ hQp.self_of_nhds hea' hec' hpres' hN
    (t := b.2) hbN (G := fun x => conjHeight (coords (D₀ x)))
    (conjHeight.continuous.comp_continuousOn hGc)
    (fun x hx y hy hxy => hGi hx hy (conjHeight.injective hxy)) h2
  set U : Set (ℂ × ℝ) := Q.source ×ˢ univ ∩ (fun y : ℂ × ℝ => (Q y.1, y.2)) ⁻¹' N
  have hQc : ContinuousOn (fun y : ℂ × ℝ => (Q y.1, y.2)) (Q.source ×ˢ univ) :=
    (Q.continuousOn.comp continuousOn_fst fun y hy => hy.1).prodMk continuousOn_snd
  refine LocalDegree.not_isOrientationPreservingAt_comp_of_det_neg
    (hQc.isOpen_inter_preimage (Q.open_source.prod isOpen_univ) hN : IsOpen U)
    (g := fun y : ℂ × ℝ => coords (D₀ (Q y.1, y.2)))
    (hGc.comp (hQc.mono inter_subset_left) fun y hy => hy.2)
    (fun y hy z hz hyz => ?_) ⟨⟨Q.map_target hcQ, trivial⟩, ?_⟩ conjHeight det_conjHeight_neg e1 e2
  · have := hGi hy.2 hz.2 hyz
    exact Prod.ext (Q.injOn hy.1.1 hz.1.1 (congrArg Prod.fst this :)) (congrArg Prod.snd this :)
  · show (Q (Q.symm b.1), b.2) ∈ N
    rwa [Q.right_inv hcQ]

/-- **A structure or its mirror image induces the orientation.** On a connected surface a complete
hyperbolic structure of a mapping torus with orientation preserving group gives one that induces
the orientation and has the same volume. -/
theorem exists_isOrientedFor [ConnectedSpace S] (K : CompleteStructure (MappingTorusB φ))
    (hK : K.Γ ≤ orientationPreserving) :
    ∃ K' : CompleteStructure (MappingTorusB φ), IsOrientedFor o φ K' ∧ K'.volume = K.volume := by
  have hor : ∀ b, K.IsOrientedAt o b ∨ (K.moved reflection).IsOrientedAt o b := fun b =>
    (K.eventually_isOrientedAt o b).imp Eventually.self_of_nhds Eventually.self_of_nhds
  have hclopen : IsClopen {b : S × ℝ | K.IsOrientedAt o b} := by
    refine ⟨⟨isOpen_iff_mem_nhds.2 fun b hb => ?_⟩, isOpen_iff_mem_nhds.2 fun b hb => ?_⟩
    · exact (K.eventually_isOrientedAt o b).elim (fun h => absurd h.self_of_nhds hb)
        fun h => h.mono fun x hx hx' => not_isOrientedAt_moved o hK hx' hx
    · exact (K.eventually_isOrientedAt o b).elim id fun h =>
        absurd h.self_of_nhds (not_isOrientedAt_moved o hK hb)
  rcases isClopen_iff.1 hclopen with h | h
  · refine ⟨K.moved reflection, (isOrientedFor_iff o _).2 ⟨moved_reflection_le hK, fun b =>
      (hor b).resolve_left fun hb => ?_⟩, ?_⟩
    · exact absurd (h ▸ hb : b ∈ (∅ : Set (S × ℝ))) (notMem_empty b)
    · exact (transport_volume _ _).trans (conjugate_volume _ _)
  · exact ⟨K, (isOrientedFor_iff o K).2 ⟨hK, fun b => eq_univ_iff_forall.1 h b⟩, rfl⟩

/-- **The holonomy of the fibre on the deck group exists**, given a complete structure of the
mapping torus with orientation preserving group. -/
theorem exists_isDeckHolonomy [ConnectedSpace S] {E : Type*} [TopologicalSpace E]
    [SimplyConnectedSpace E] {G : Type*} [Group G] [MulAction G E] {p : E → S}
    (hp : IsQuotientCoveringMap p G) (K : CompleteStructure (MappingTorusB φ))
    (hK : K.Γ ≤ orientationPreserving) : ∃ r, IsDeckHolonomy o φ hp r := by
  obtain ⟨K', hK', -⟩ := K.exists_isOrientedFor o hK
  obtain ⟨z⟩ := (inferInstance : Nonempty E)
  obtain ⟨q, hq⟩ := K'.proj_isQuotientCoveringMap.surjective (MappingTorusB.mk φ (p z, 0))
  obtain ⟨r₀, hr₀⟩ := exists_isHolonomyAlong K' hK'.1 hq
  let f := hp.fundamentalGroupEquiv (x := p z) ⟨z, rfl⟩
  let r : G →* Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ :=
    r₀.comp (f.symm.toMonoidHom.comp (MulEquiv.inv' G).toMonoidHom)
  refine ⟨r, isDeckHolonomy_of_isFibreHolonomy (hp := hp) ⟨z, rfl⟩ ⟨K', hK', q, hr₀⟩ fun γ => ?_⟩
  show r₀ (f.symm (MulOpposite.op (MulOpposite.unop (f γ))⁻¹⁻¹)) = r₀ γ
  rw [inv_inv, MulOpposite.op_unop, f.symm_apply_apply]

end CompleteStructure

end Hyperbolic

end
