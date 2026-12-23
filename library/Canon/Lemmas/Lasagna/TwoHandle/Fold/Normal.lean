/-
The framing and the orientation of a surface read in coordinates in which the surface is a plane.
-/
import Canon.Lasagna.Filling
import Canon.Lemmas.Manifold.ImplantOn
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.Manifold.Orientation.Frame
import Canon.Lemmas.Manifold.Orientation.UniformSign

/-!
# A flat part of a surface

Let `q` be an injective local diffeomorphism of an open set `U ⊆ ℂ × ℂ` in which a surface is
`z = 0` and has no boundary.  Then the parameters of the surface over the plane depend smoothly on
the point of the plane; its framing reads as a smooth field along `z = 0`, nowhere tangent to it;
and over a connected part of the plane its positive bases are those of one orientation of the
plane.

## Main results

* `Lasagna.exists_parameter_of_plane`: the parameters.
* `Lasagna.Surface.exists_field_of_plane`: the field.
* `Lasagna.Surface.exists_sign_of_plane`: the orientation.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter Bundle Module

noncomputable section

namespace Lasagna

variable {W : Type} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
  [IsManifold (𝓡∂ 4) ∞ W]

omit [IsManifold (𝓡∂ 4) ∞ W] in
/-- **The parameters of a flat part of an embedded surface** are smooth in the point of the
plane, and the differential of the embedding carries their velocities to those of the plane. -/
theorem exists_parameter_of_plane {T : Type} [TopologicalSpace T] [Nonempty T]
    [ChartedSpace (EuclideanHalfSpace 2) T] [IsManifold (𝓡∂ 2) ∞ T] {j : T → W}
    (hj : ContMDiff (𝓡∂ 2) (𝓡∂ 4) ∞ j) (hji : Injective j)
    (hdj : ∀ x, Injective (mfderiv (𝓡∂ 2) (𝓡∂ 4) j x)) {q : ℂ × ℂ → W} {U : Set (ℂ × ℂ)}
    (hU : IsOpen U) (hq : ∀ p ∈ U, IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) ∞ q p)
    (hqi : InjOn q U) (hplane : ∀ p ∈ U, q p ∈ range j ↔ p.2 = 0)
    (hoff : ∀ w : ℂ, (w, (0 : ℂ)) ∈ U → q (w, 0) ∉ j '' (𝓡∂ 2).boundary T) :
    ∃ σ : ℂ → T, ∀ w : ℂ, (w, (0 : ℂ)) ∈ U →
      j (σ w) = q (w, 0) ∧ ContMDiffAt 𝓘(ℝ, ℂ) (𝓡∂ 2) ∞ σ w ∧
        (𝓡∂ 2).IsInteriorPoint (σ w) ∧
        ∀ u : ℂ, mfderiv (𝓡∂ 2) (𝓡∂ 4) j (σ w) (mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 2) σ w u) =
          mfderiv 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) q (w, 0) (u, 0) := by
  set inv : W → ℂ × ℂ := invFunOn q U with hinv
  have hinvl : ∀ p ∈ U, inv (q p) = p := fun p hp => hqi.leftInvOn_invFunOn hp
  set k : T → ℂ × ℂ := inv ∘ j with hk
  set D : Set T := j ⁻¹' (q '' U) with hD
  have hDo : IsOpen D := (Manifold.isOpen_image_of_isLocalDiffeomorphAt hU hq).preimage hj.continuous
  have hks : ∀ x ∈ D, ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, ℂ × ℂ) ∞ k x := fun x ⟨p, hp, e⟩ =>
    ((e ▸ (Manifold.isLocalDiffeomorphAt_invFunOn hU hqi hp (hq p hp)).contMDiffAt :
      ContMDiffAt (𝓡∂ 4) 𝓘(ℝ, ℂ × ℂ) ∞ inv (j x))).comp x (hj x)
  have hqk : ∀ x ∈ D, q (k x) = j x := fun x hx => invFunOn_eq hx
  have hk2 : ∀ x ∈ D, (k x).2 = 0 := fun x hx =>
    (hplane _ (invFunOn_mem hx)).1 (by
      show q (k x) ∈ range j
      rw [hqk x hx]
      exact mem_range_self x)
  set σ : ℂ → T := fun w => invFun j (q (w, 0)) with hσ
  have hjσ : ∀ w : ℂ, (w, (0 : ℂ)) ∈ U → j (σ w) = q (w, 0) := fun w hw =>
    invFun_eq ((hplane _ hw).2 rfl)
  refine ⟨σ, fun w hw => ?_⟩
  have hsD : σ w ∈ D := by
    show j (σ w) ∈ q '' U
    rw [hjσ w hw]
    exact mem_image_of_mem q hw
  have hint : (𝓡∂ 2).IsInteriorPoint (σ w) := by
    by_contra h
    refine hoff w hw ?_
    rw [← hjσ w hw]
    exact mem_image_of_mem j (((𝓡∂ 2).isBoundaryPoint_iff_not_isInteriorPoint _).2 h)
  let dk : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ × ℂ := mfderiv (𝓡∂ 2) 𝓘(ℝ, ℂ × ℂ) k (σ w)
  have hkd : HasMFDerivAt (𝓡∂ 2) 𝓘(ℝ, ℂ × ℂ) k (σ w) dk :=
    ((hks _ hsD).mdifferentiableAt (by simp)).hasMFDerivAt
  have hdk2 : ∀ a, (dk a).2 = 0 := fun a => by
    have h := ((ContinuousLinearMap.snd ℝ ℂ ℂ).hasMFDerivAt.comp (σ w) hkd).mfderiv
    have hev : (⇑(ContinuousLinearMap.snd ℝ ℂ ℂ) ∘ k) =ᶠ[𝓝 (σ w)] fun _ => (0 : ℂ) :=
      Filter.eventually_of_mem (hDo.mem_nhds hsD) fun x hx => hk2 x hx
    rw [hev.mfderiv_eq, mfderiv_const] at h
    exact (DFunLike.congr_fun h a).symm
  have hdkinj : Injective dk := by
    intro a a' haa
    refine hdj (σ w) ?_
    have hev : j =ᶠ[𝓝 (σ w)] q ∘ k :=
      Filter.eventually_of_mem (hDo.mem_nhds hsD) fun x hx => (hqk x hx).symm
    have h := ((hq (k (σ w)) (invFunOn_mem hsD)).mdifferentiableAt (by simp)).hasMFDerivAt.comp
      (σ w) hkd
    rw [hev.mfderiv_eq, h.mfderiv]
    exact congrArg (fun z => mfderiv 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) q (k (σ w)) z) haa
  have hinj : Injective ((ContinuousLinearMap.fst ℝ ℂ ℂ).comp dk) := fun a a' h =>
    hdkinj (Prod.ext h (by rw [hdk2, hdk2]))
  have hsur : Surjective ((ContinuousLinearMap.fst ℝ ℂ ℂ).comp dk) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := ((ContinuousLinearMap.fst ℝ ℂ ℂ).comp dk).toLinearMap)
      (by rw [finrank_euclideanSpace_fin, Complex.finrank_real_complex])).1 hinj
  have hbij : Bijective (mfderiv (𝓡∂ 2) 𝓘(ℝ, ℂ) (fun x => (k x).1) (σ w)) := by
    have hfd : HasMFDerivAt (𝓡∂ 2) 𝓘(ℝ, ℂ) (fun x => (k x).1) (σ w)
        ((ContinuousLinearMap.fst ℝ ℂ ℂ).comp dk) :=
      (ContinuousLinearMap.fst ℝ ℂ ℂ).hasMFDerivAt.comp (σ w) hkd
    rw [hfd.mfderiv]
    exact ⟨hinj, hsur⟩
  obtain ⟨Φ, hsΦ, hΦ⟩ := Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv
    (n := ∞) (by simp) hint (f := fun x => (k x).1) (by
      filter_upwards [hDo.mem_nhds hsD] with x hx
      exact (ContinuousLinearMap.fst ℝ ℂ ℂ).contMDiff.contMDiffAt.comp x (hks x hx)) hbij
  have hΦw : Φ (σ w) = w := by
    refine (hΦ hsΦ).symm.trans ?_
    show (inv (j (σ w))).1 = w
    rw [hjσ w hw, hinvl _ hw]
  have hwt : w ∈ Φ.target := hΦw ▸ Φ.map_source hsΦ
  have hσs : ContMDiffAt 𝓘(ℝ, ℂ) (𝓡∂ 2) ∞ σ w := by
    refine (Φ.contMDiffOn_invFun.contMDiffAt (Φ.open_target.mem_nhds hwt)).congr_of_eventuallyEq ?_
    have h1 : ∀ᶠ w' in 𝓝 w, (w', (0 : ℂ)) ∈ U :=
      (hU.preimage (continuous_id.prodMk continuous_const)).mem_nhds hw
    have h2 : Φ.target ∩ Φ.symm ⁻¹' D ∈ 𝓝 w := by
      refine (Φ.contMDiffOn_invFun.continuousOn.isOpen_inter_preimage Φ.open_target hDo).mem_nhds
        ⟨hwt, ?_⟩
      show Φ.symm w ∈ D
      rw [← hΦw]
      exact (Φ.left_inv hsΦ).symm ▸ hsD
    filter_upwards [h1, h2] with w' hw' ⟨hw't, hw'D⟩
    refine hji ?_
    rw [hjσ w' hw']
    refine Eq.trans (congrArg q ?_) (hqk _ hw'D)
    refine Prod.ext ?_ (hk2 _ hw'D).symm
    exact ((hΦ (Φ.map_target hw't)).trans (Φ.right_inv hw't)).symm
  refine ⟨hjσ w hw, hσs, hint, fun u => ?_⟩
  let l : ℂ →L[ℝ] ℂ × ℂ := ContinuousLinearMap.inl ℝ ℂ ℂ
  have h1 := mfderiv_comp_apply w (hj.mdifferentiableAt (by simp))
    (hσs.mdifferentiableAt (by simp)) u
  have h2 := mfderiv_comp_apply w ((hq (l w) hw).mdifferentiableAt (by simp))
    l.differentiableAt.mdifferentiableAt u
  have hev : (j ∘ σ) =ᶠ[𝓝 w] (q ∘ l) :=
    Filter.eventually_of_mem ((hU.preimage l.continuous).mem_nhds hw) fun w' hw' => hjσ w' hw'
  have h3 : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ × ℂ) l w u = (u, 0) := by
    rw [mfderiv_eq_fderiv, l.fderiv]
    rfl
  exact h1.symm.trans ((DFunLike.congr_fun hev.mfderiv_eq u).trans
    (h2.trans (congrArg _ h3)))

variable [T2Space W]

/-- **The field of a surface over a flat part of it.** -/
theorem Surface.exists_field_of_plane (S : Surface (𝓡∂ 4) W) {q : ℂ × ℂ → W} {U : Set (ℂ × ℂ)}
    (hU : IsOpen U) (hq : ∀ p ∈ U, IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) ∞ q p)
    (hqi : InjOn q U) (hplane : ∀ p ∈ U, q p ∈ S.carrier ↔ p.2 = 0)
    (hoff : ∀ w : ℂ, (w, (0 : ℂ)) ∈ U → q (w, 0) ∉ S.boundary) :
    ∃ μ : ℂ → ℂ × ℂ, ContDiffOn ℝ ∞ μ {w | (w, (0 : ℂ)) ∈ U} ∧
      ∀ w : ℂ, (w, (0 : ℂ)) ∈ U → (μ w).2 ≠ 0 ∧
        tangentMap 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) q ⟨(w, 0), μ w⟩ ∈ S.normal := by
  obtain ⟨T, _, _, _, _, _, oT, j, ν, hj, hji, hdj, hν, hνp, hνn, hc, hb, -, hn⟩ :=
    S.exists_parametrization'
  rw [hc] at hplane
  rw [hb] at hoff
  rcases isEmpty_or_nonempty T with hT | hT
  · refine ⟨fun _ => 0, contDiffOn_const, fun w hw => ?_⟩
    exact (IsEmpty.false ((hplane _ hw).2 rfl).choose).elim
  obtain ⟨σ, hσ⟩ := exists_parameter_of_plane hj hji hdj hU hq hqi hplane hoff
  set R : Set W := q '' U with hR
  have hRo : IsOpen R := Manifold.isOpen_image_of_isLocalDiffeomorphAt hU hq
  set inv : W → ℂ × ℂ := invFunOn q U with hinv
  have hinvs : ∀ y ∈ R, ContMDiffAt (𝓡∂ 4) 𝓘(ℝ, ℂ × ℂ) ∞ inv y := by
    rintro _ ⟨p, hp, rfl⟩
    exact (Manifold.isLocalDiffeomorphAt_invFunOn hU hqi hp (hq p hp)).contMDiffAt
  set μ : ℂ → ℂ × ℂ := fun w => (tangentMap (𝓡∂ 4) 𝓘(ℝ, ℂ × ℂ) inv (ν (σ w))).2 with hμ
  have hνq : ∀ w : ℂ, (w, (0 : ℂ)) ∈ U →
      ν (σ w) = tangentMap 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) q ⟨(w, 0), μ w⟩ := fun w hw => by
    have hp : (ν (σ w)).proj ∈ R := by
      rw [hνp, (hσ w hw).1]
      exact mem_image_of_mem q hw
    have hev : q ∘ inv =ᶠ[𝓝 (ν (σ w)).proj] id := by
      filter_upwards [hRo.mem_nhds hp] with x hx
      exact invFunOn_eq hx
    have hproj : inv (ν (σ w)).proj = (w, 0) := by
      rw [hνp, (hσ w hw).1]
      exact hqi.leftInvOn_invFunOn hw
    rw [show (⟨(w, 0), μ w⟩ : TangentBundle 𝓘(ℝ, ℂ × ℂ) (ℂ × ℂ)) =
        tangentMap (𝓡∂ 4) 𝓘(ℝ, ℂ × ℂ) inv (ν (σ w)) from TotalSpace.ext hproj.symm HEq.rfl,
      ← tangentMap_comp_at _
      ((hq _ (invFunOn_mem hp)).contMDiffAt.mdifferentiableAt (by simp))
      ((hinvs _ hp).mdifferentiableAt (by simp))]
    refine TotalSpace.ext hev.self_of_nhds.symm (heq_of_eq ?_)
    show (ν (σ w)).2 = mfderiv (𝓡∂ 4) (𝓡∂ 4) (q ∘ inv) (ν (σ w)).proj (ν (σ w)).2
    rw [hev.mfderiv_eq, mfderiv_id]
    rfl
  refine ⟨μ, fun w hw => ?_, fun w hw => ⟨fun h0 => ?_, ?_⟩⟩
  · obtain ⟨hjσ, hσs, -, -⟩ := hσ w hw
    have hy : (ν (σ w)).proj ∈ R := by
      rw [hνp, hjσ]
      exact mem_image_of_mem q hw
    have hT : ContMDiffAt (𝓡∂ 4).tangent 𝓘(ℝ, ℂ × ℂ).tangent ∞
        (tangentMap (𝓡∂ 4) 𝓘(ℝ, ℂ × ℂ) inv) (ν (σ w)) := by
      have hRp : IsOpen (TotalSpace.proj ⁻¹' R : Set (TangentBundle (𝓡∂ 4) W)) :=
        hRo.preimage (FiberBundle.continuous_proj _ (TangentSpace (𝓡∂ 4)))
      have hinv' : ContMDiffOn (𝓡∂ 4) 𝓘(ℝ, ℂ × ℂ) ∞ inv R := fun y hy =>
        (hinvs y hy).contMDiffWithinAt
      refine ((hinv'.contMDiffOn_tangentMapWithin (m := ∞) le_rfl hRo.uniqueMDiffOn).congr
        fun v hv => ?_).contMDiffAt (hRp.mem_nhds hy)
      exact (tangentMapWithin_eq_tangentMap (hRo.uniqueMDiffWithinAt hv)
        ((hinvs _ hv).mdifferentiableAt (by simp))).symm
    exact (contMDiffAt_iff_contDiffAt.1 ((contMDiff_snd_tangentBundle_modelSpace (ℂ × ℂ)
      𝓘(ℝ, ℂ × ℂ)).contMDiffAt.comp w (hT.comp w ((hν _).comp w hσs)))).contDiffWithinAt
  · obtain ⟨hjσ, -, -, hd⟩ := hσ w hw
    refine hνn (σ w) (mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 2) σ w (μ w).1) ?_
    rw [hνq w hw]
    refine TotalSpace.ext hjσ.symm (heq_of_eq ?_)
    show mfderiv 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) q (w, 0) (μ w) = _
    rw [hd, show μ w = ((μ w).1, 0) from Prod.ext rfl h0]
  · rw [← hνq w hw, hn]
    exact mem_range_self _

/-- **The orientation of a surface over a connected flat part of it**: its positive bases there
are those of one orientation of the plane. -/
theorem Surface.exists_sign_of_plane (S : Surface (𝓡∂ 4) W) {q : ℂ × ℂ → W} {U : Set (ℂ × ℂ)}
    (hU : IsOpen U) (hq : ∀ p ∈ U, IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) ∞ q p)
    (hqi : InjOn q U) (hplane : ∀ p ∈ U, q p ∈ S.carrier ↔ p.2 = 0)
    (hoff : ∀ w : ℂ, (w, (0 : ℂ)) ∈ U → q (w, 0) ∉ S.boundary)
    (hconn : IsPreconnected {w : ℂ | (w, (0 : ℂ)) ∈ U}) :
    ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ ∀ w : ℂ, (w, (0 : ℂ)) ∈ U → ∀ u v : ℂ,
      0 < ε * (u.re * v.im - u.im * v.re) →
        (tangentMap 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) q ⟨(w, 0), (u, 0)⟩,
          tangentMap 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) q ⟨(w, 0), (v, 0)⟩) ∈ S.frames := by
  obtain ⟨T, _, _, _, _, _, oT, j, ν, hj, hji, hdj, -, -, -, hc, hb, hf, -⟩ :=
    S.exists_parametrization'
  rw [hc] at hplane
  rw [hb] at hoff
  rcases isEmpty_or_nonempty T with hT | hT
  · exact ⟨1, Or.inl rfl, fun w hw => (IsEmpty.false ((hplane _ hw).2 rfl).choose).elim⟩
  obtain ⟨σ, hσ⟩ := exists_parameter_of_plane hj hji hdj hU hq hqi hplane hoff
  -- the parameters over the oriented plane
  set e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] ℂ :=
    Complex.orthonormalBasisOneI.repr.symm.toContinuousLinearEquiv with he
  have hes : ∀ z : ℂ, (e.symm z) 0 = z.re ∧ (e.symm z) 1 = z.im := fun z => by
    simp [he, Complex.orthonormalBasisOneI]
  set τ : EuclideanSpace ℝ (Fin 2) → T := σ ∘ e with hτ
  set V : Set (EuclideanSpace ℝ (Fin 2)) := e ⁻¹' {w : ℂ | (w, (0 : ℂ)) ∈ U} with hV
  have hV' : IsPreconnected V := by
    have h : V = e.symm '' {w : ℂ | (w, (0 : ℂ)) ∈ U} :=
      ext fun y => ⟨fun hy => ⟨e y, hy, e.symm_apply_apply y⟩, fun ⟨w, hw, hwy⟩ => by
        show (e y, (0 : ℂ)) ∈ U
        rw [← hwy, e.apply_symm_apply]
        exact hw⟩
    exact h ▸ hconn.image e.symm e.symm.continuous.continuousOn
  have hVo : IsOpen V :=
    (hU.preimage (continuous_id.prodMk continuous_const)).preimage e.continuous
  have hτd : ∀ y ∈ V, ∀ a, mfderiv (𝓡 2) (𝓡∂ 2) τ y a =
      mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 2) σ (e y) (e a) := fun y hy a => by
    rw [hτ, mfderiv_comp_apply y ((hσ _ hy).2.1.mdifferentiableAt (by simp))
      e.differentiableAt.mdifferentiableAt, mfderiv_eq_fderiv (f := ⇑e), e.fderiv]
    rfl
  have hτl : ∀ y ∈ V, IsLocalDiffeomorphAt (𝓡 2) (𝓡∂ 2) ∞ τ y := fun y hy => by
    refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      BoundarylessManifold.isInteriorPoint ?_ ?_
    · filter_upwards [hVo.mem_nhds hy] with y' hy'
      exact (hσ _ hy').2.1.comp y' e.contDiff.contMDiff.contMDiffAt
    · have hinj : Injective (mfderiv (𝓡 2) (𝓡∂ 2) τ y) := by
        intro a a' haa
        rw [hτd y hy, hτd y hy] at haa
        have h := congrArg (mfderiv (𝓡∂ 2) (𝓡∂ 4) j (σ (e y))) haa
        rw [(hσ _ hy).2.2.2, (hσ _ hy).2.2.2] at h
        let L : ℂ × ℂ →L[ℝ] EuclideanSpace ℝ (Fin 4) := mfderiv 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) q (e y, 0)
        have hL : Injective L :=
          ((hq _ hy).mfderivToContinuousLinearEquiv (by simp)).injective
        exact e.injective (congrArg Prod.fst (hL h))
      let D : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
        (mfderiv (𝓡 2) (𝓡∂ 2) τ y).toLinearMap
      exact ⟨hinj, LinearMap.injective_iff_surjective (f := D) |>.1 hinj⟩
  set B₂ : Basis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)) :=
    (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis with hB₂
  have hfin := (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2))
  -- the determinant of the differential of `τ` in a positive basis
  have key : ∀ y ∈ V, ∃ (b' : Basis (Fin 2) ℝ (TangentSpace (𝓡∂ 2) (τ y)))
      (A : TangentSpace (𝓡 2) y ≃ₗ[ℝ] TangentSpace (𝓡∂ 2) (τ y)),
      b'.orientation = _root_.Orientation.reindex ℝ (TangentSpace (𝓡∂ 2) (τ y))
          (finCongr hfin) (oT.toFun (τ y)) ∧
        (∀ a, A a = mfderiv (𝓡 2) (𝓡∂ 2) τ y a) ∧
        ((Manifold.Orientation.euclidean 2).PreservesAt oT τ y →
          0 < b'.det fun i => A (B₂ i)) ∧
        ((Manifold.Orientation.euclidean 2).PreservesAt (-oT) τ y →
          (b'.det fun i => A (B₂ i)) < 0) := by
    intro y hy
    let b' : Basis (Fin 2) ℝ (TangentSpace (𝓡∂ 2) (τ y)) :=
      (B₂ : Basis (Fin 2) ℝ (TangentSpace (𝓡∂ 2) (τ y))).adjustToOrientation
        (_root_.Orientation.reindex ℝ (TangentSpace (𝓡∂ 2) (τ y)) (finCongr hfin)
          (oT.toFun (τ y)))
    have hb' : b'.orientation = _root_.Orientation.reindex ℝ (TangentSpace (𝓡∂ 2) (τ y))
        (finCongr hfin) (oT.toFun (τ y)) := Basis.orientation_adjustToOrientation _ _
    have h2 : (B₂.reindex (finCongr hfin.symm)).orientation =
        (Manifold.Orientation.euclidean 2).toFun y := Basis.orientation_reindex _ _
    have hb'' : oT.toFun (τ y) = (b'.reindex (finCongr hfin.symm)).orientation := by
      rw [Basis.orientation_reindex, hb']
      exact ((_root_.Orientation.reindex ℝ (TangentSpace (𝓡∂ 2) (τ y))
        (finCongr hfin)).symm_apply_apply _).symm
    refine ⟨b', ((hτl y hy).mfderivToContinuousLinearEquiv (by simp)).toLinearEquiv, hb',
      fun a => rfl, fun ⟨A, hA, hAo⟩ => ?_, fun ⟨A, hA, hAo⟩ => ?_⟩ <;>
      rw [show (fun i => ((hτl y hy).mfderivToContinuousLinearEquiv (by simp)).toLinearEquiv (B₂ i))
        = fun i => A (B₂ i) from funext fun i => (hA _).symm]
    · refine (Manifold.reindex_map_orientation_eq_iff hfin hfin A.finrank_eq B₂ b' A).1 ?_
      rw [← hb'']
      exact (congrArg (fun x =>
        _root_.Orientation.reindex ℝ (TangentSpace (𝓡∂ 2) (τ y)) (finCongr A.finrank_eq)
          (_root_.Orientation.map _ A x)) h2).trans hAo
    · have hne : ¬ 0 < b'.det fun i => A (B₂ i) := fun hpos => by
        have h1 := (Manifold.reindex_map_orientation_eq_iff hfin hfin A.finrank_eq B₂ b' A).2 hpos
        rw [← hb''] at h1
        exact Module.Ray.ne_neg_self _ (h1.symm.trans ((congrArg (fun x =>
          _root_.Orientation.reindex ℝ (TangentSpace (𝓡∂ 2) (τ y)) (finCongr A.finrank_eq)
            (_root_.Orientation.map _ A x)) h2).trans hAo))
      refine lt_of_le_of_ne (not_lt.1 hne) fun h0 => ?_
      exact (b'.isUnit_det ((B₂ : Basis (Fin 2) ℝ (TangentSpace (𝓡 2) y)).map A)).ne_zero
        ((congrArg b'.det (funext fun i => Basis.map_apply ..)).trans h0)
  obtain ⟨ε, hε, hsign⟩ : ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ ∀ y ∈ V,
      (ε = 1 → (Manifold.Orientation.euclidean 2).PreservesAt oT τ y) ∧
        (ε = -1 → (Manifold.Orientation.euclidean 2).PreservesAt (-oT) τ y) := by
    rcases Manifold.Orientation.forall_preservesAt_or_forall_neg
      (Manifold.Orientation.euclidean 2) oT (n := ∞) (by simp) hV' hτl with h | h
    · exact ⟨1, Or.inl rfl, fun y hy => ⟨fun _ => h y hy, fun e => by norm_num at e⟩⟩
    · exact ⟨-1, Or.inr rfl, fun y hy => ⟨fun e => by norm_num at e, fun _ => h y hy⟩⟩
  refine ⟨ε, hε, fun w hw u v hdet => ?_⟩
  have hy : e.symm w ∈ V := by
    show (e (e.symm w), (0 : ℂ)) ∈ U
    rw [e.apply_symm_apply]
    exact hw
  obtain ⟨b', A, hb', hA, hpos, hneg⟩ := key _ hy
  set a : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![e.symm u, e.symm v] with ha
  have hBa : B₂.det a = u.re * v.im - u.im * v.re := by
    rw [Basis.det_apply, Matrix.det_fin_two]
    simp [ha, hB₂, Basis.toMatrix_apply, (hes u).1, (hes u).2, (hes v).1, (hes v).2]
    ring
  have hdb : b'.det (fun i => A (a i)) = (b'.det fun i => A (B₂ i)) * B₂.det a := by
    have h := congrArg (fun f => f a)
      (AlternatingMap.eq_smul_basis_det B₂ (b'.det.compLinearMap A.toLinearMap))
    rw [AlternatingMap.smul_apply, smul_eq_mul] at h
    exact h
  have hd : 0 < b'.det (fun i => A (a i)) := by
    rw [hdb, hBa]
    rcases hε with rfl | rfl
    · exact mul_pos (hpos ((hsign _ hy).1 rfl)) (by simpa using hdet)
    · exact mul_pos_of_neg_of_neg (hneg ((hsign _ hy).2 rfl)) (by linarith)
  obtain ⟨hli, hsp⟩ := (Basis.is_basis_iff_det b').2 (isUnit_iff_ne_zero.2 hd.ne')
  let c : Basis (Fin 2) ℝ (TangentSpace (𝓡∂ 2) (τ (e.symm w))) := Basis.mk hli hsp.ge
  have hcv : ∀ i, c i = A (a i) := Basis.mk_apply hli hsp.ge
  rw [hf]
  refine ⟨τ (e.symm w), c, ?_, ?_⟩
  · rw [← hb', eq_comm, Basis.orientation_eq_iff_det_pos]
    exact lt_of_lt_of_eq hd (congrArg b'.det (funext fun i => (hcv i).symm))
  · have hτw : τ (e.symm w) = σ w := congrArg σ (e.apply_symm_apply w)
    have hvec : ∀ z : ℂ, (mfderiv (𝓡∂ 2) (𝓡∂ 4) j (τ (e.symm w)) (A (e.symm z)) :
        EuclideanSpace ℝ (Fin 4)) = mfderiv 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) q (w, 0) (z, 0) := fun z => by
      refine (congrArg _ ((hA _).trans ((hτd _ hy _).trans
        (congrArg _ (e.apply_symm_apply z))))).trans (((hσ _ hy).2.2.2 z).trans ?_)
      rw [e.apply_symm_apply]
    have hpt : q (w, 0) = j (τ (e.symm w)) := by rw [hτw, (hσ w hw).1]
    refine Prod.ext ?_ ?_ <;> refine TotalSpace.ext hpt (heq_of_eq ?_)
    · exact ((congrArg _ (hcv 0)).trans (hvec u)).symm
    · exact ((congrArg _ (hcv 1)).trans (hvec v)).symm

end Lasagna

end
