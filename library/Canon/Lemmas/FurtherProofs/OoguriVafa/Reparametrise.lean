/-
The contribution of a bare map does not depend on its parametrisation.
-/
import Canon.Homfly.FramedAnnulus.SkeinCount.Count
import Canon.Lemmas.FurtherProofs.SkeinCount.BoundaryLoop
import Canon.Lemmas.FurtherProofs.SkeinCount.CurveClass
import Canon.Lemmas.FurtherProofs.SkeinCount.HolomorphicMaps
import Canon.Lemmas.SkeinCount.Stability.Transfer

/-!
# Reparametrised bare maps

## Main results

* `SkeinCount.BareMap.tendsto_approach`: convergence of bare maps in another parametrisation.
* `SkeinCount.HasWeight.comp`, `SkeinCount.HasTerm.of_isIsomorphic`: isomorphic bare maps have the
  same weights and contributions.
-/

open AlgebraicTopology Filter Set Topology TopologicalSpace
open BorderedRiemannSurface (IsBiholomorphism IsHolomorphic)
open scoped Manifold ContDiff

noncomputable section

namespace SkeinCount

section Surfaces

variable {S T : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [TopologicalSpace T] [ChartedSpace (EuclideanHalfSpace 2) T]

/-- The restriction of an almost holomorphic map to an open set, in another parametrisation. -/
theorem isHolomorphicUpTo_comp_restrict [BorderedRiemannSurface S] [BorderedRiemannSurface T]
    {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanHalfSpace 2) Y]
    {e : S ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ T} (he : IsHolomorphic e) {O : Opens T} {ψ : T → Y} {δ : ℝ}
    (hψ : IsHolomorphicUpTo δ fun p : O => ψ p) :
    IsHolomorphicUpTo δ fun p : O.comap ⟨e, e.continuous⟩ => ψ (e p) := by
  have := borderedRiemannSurface_opens O
  have := borderedRiemannSurface_opens (O.comap ⟨e, e.continuous⟩)
  exact hψ.comp_diffeomorph (e := restrictOpens e O) (isHolomorphic_of_coe
    (isHolomorphic_comp_coe he _))

end Surfaces

namespace BareMap

variable {X : Type} [TopologicalSpace X] {L : Set X} {u v w : BareMap L}

/-- Close bare maps in another parametrisation. -/
theorem IsCloseOff.comp {e : v.carrier ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ u.carrier} (he : IsBiholomorphism e)
    {W : Set u.carrier} {U : Set (u.carrier × X)} {δ : ℝ} {ψ : u.carrier → w.carrier}
    (h : IsCloseOff W U δ ψ) :
    IsCloseOff (u := v) (e ⁻¹' W) {q | (e q.1, q.2) ∈ U} δ fun p => ψ (e p) := by
  obtain ⟨⟨O, hO, hψ, hh⟩, h1, h2⟩ := h
  refine ⟨⟨O.comap ⟨e, e.continuous⟩, fun p hp => hO hp, ?_,
    isHolomorphicUpTo_comp_restrict he.1 hh⟩, fun p hp => h1 (e p) hp, fun q hq => ?_⟩
  · exact hψ.comp (restrictOpens e O).toHomeomorph.isOpenEmbedding
  · obtain ⟨p, hp, hpq⟩ := h2 q fun ⟨p, hp, hpq⟩ => hq ⟨e.symm p, fun hp' => hp <| by
      rwa [mem_preimage, e.apply_symm_apply] at hp', by
        show ψ (e (e.symm p)) = q
        rwa [e.apply_symm_apply]⟩
    refine ⟨e.symm p, ?_, ?_⟩
    · rwa [mem_preimage, e.apply_symm_apply]
    · rwa [mem_ofPred_eq, e.apply_symm_apply]

/-- **Convergence of bare maps in another parametrisation.** -/
theorem tendsto_approach {e : u.carrier ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ v.carrier} (he : IsBiholomorphism e)
    (h : v.toFun ∘ e = u.toFun) (P : Finset u.carrier) :
    Tendsto (fun q : Σ w : BareMap L, u.carrier → w.carrier =>
        (⟨q.1, fun p => q.2 (e.symm p)⟩ : Σ w : BareMap L, v.carrier → w.carrier))
      (u.approach P) (v.approach (P.map e.toEquiv.toEmbedding)) := by
  simp only [approach, tendsto_iInf, tendsto_principal]
  rintro W ⟨hW, hPW⟩ U ⟨hU, hUv⟩ δ hδ
  have h1 : ∀ p, (p, u.toFun p) ∈ {q : u.carrier × X | (e q.1, q.2) ∈ U} := fun p => by
    have := hUv (e p)
    rwa [show v.toFun (e p) = u.toFun p from congrFun h p] at this
  filter_upwards [eventually_isCloseOff (P := P) (hW.preimage e.continuous)
    (fun p hp => hPW (by simpa using hp))
    (hU.preimage ((e.continuous.comp continuous_fst).prodMk continuous_snd)) h1 hδ] with q hq
  have h2 := IsCloseOff.comp he.symm hq
  simpa [preimage_preimage] using h2

end BareMap

variable {S T : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [BorderedRiemannSurface S] [TopologicalSpace T] [ChartedSpace (EuclideanHalfSpace 2) T]
  [BorderedRiemannSurface T] {e : S ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ T}

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  {J : ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}

section Chain

variable [FiniteDimensional ℝ E]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {HM : Type} [TopologicalSpace HM] {IM : ModelWithCorners ℝ F HM}
  {M : Type} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M]
  {i : M → X} {o : Manifold.Orientation IM M} {ξ : ∀ m : M, TangentSpace IM m}
  {C : FourChain J i o ξ} {u : T → X}

/-- Transversality does not depend on the parametrisation. -/
theorem FourChain.IsTransverse.comp (h : C.IsTransverse u) (he : IsBiholomorphism e) :
    C.IsTransverse (u ∘ e) where
  contMDiff := h.contMDiff.comp e.contMDiff
  exists_linearIndependent p hp := by
    obtain ⟨m, hm, hl⟩ := h.exists_linearIndependent (e p)
      ((BorderedRiemannSurface.apply_mem_boundary_iff e p).2 hp)
    obtain ⟨c, hc, h2⟩ := exists_surfaceDeriv_single_one he hp
    refine ⟨m, hm, ?_⟩
    have h3 : curveDeriv (E := E) (u ∘ e) p (EuclideanSpace.single 1 1) =
        c • curveDeriv (E := E) u (e p) (EuclideanSpace.single 1 1) := by
      rw [curveDeriv_comp, ContinuousLinearMap.comp_apply, h2, ← map_smul]
      congr 1
      ext k
      fin_cases k <;> simp
    rw [LinearIndependent.pair_iff] at hl ⊢
    intro a b hab
    have h4 : (a * c) • curveDeriv (E := E) u (e p) (EuclideanSpace.single 1 1) +
        b • (show E from mfderiv IM 𝓘(ℝ, E) i m (ξ m)) = 0 := by
      rw [mul_smul, ← h3]
      exact hab
    exact ⟨(mul_eq_zero.1 (hl _ _ h4).1).resolve_right hc.ne', (hl _ _ h4).2⟩
  notMem_range p hp := h.notMem_range (e p)
    ((BorderedRiemannSurface.apply_mem_interior_iff e p).2 hp)
  surjective_sumDeriv p hp w hw := by
    have h1 := h.surjective_sumDeriv (e p)
      ((BorderedRiemannSurface.apply_mem_interior_iff e p).2 hp) w hw
    intro y
    obtain ⟨⟨a, b⟩, hab⟩ := h1 y
    refine ⟨(surfaceDeriv e.symm (e p) a, b), Eq.trans ?_ hab⟩
    have h2 : surfaceDeriv e p (surfaceDeriv e.symm (e p) a) = a := by
      have h := DFunLike.congr_fun (surfaceDeriv_symm_comp e.symm (e p)) a
      rwa [e.symm_apply_apply] at h
    have h3 : curveDeriv (E := E) (u ∘ e) p (surfaceDeriv e.symm (e p) a) =
        curveDeriv (E := E) u (e p) a := by
      rw [curveDeriv_comp, ContinuousLinearMap.comp_apply, h2]
    exact (Manifold.sumDeriv_apply ..).trans ((congrArg (· + _) h3).trans
      (Manifold.sumDeriv_apply ..).symm)

/-- The linking number does not depend on the parametrisation. -/
theorem FourChain.linkingNumber_comp (hJ : IsAlmostComplexStructure J)
    (hu : MDifferentiable (𝓡∂ 2) 𝓘(ℝ, E) u) (he : IsBiholomorphism e) :
    C.linkingNumber hJ (u ∘ e) = C.linkingNumber hJ u := by
  rw [linkingNumber, linkingNumber, Manifold.intersectionNumber, Manifold.intersectionNumber,
    ← finsum_comp_equiv (e.toEquiv.prodCongr (Equiv.refl C.carrier))]
  exact finsum_congr fun q => Manifold.intersectionSign_comp_of_preservesAt
    (e.mdifferentiable (by simp) _) (hu _) (preserves_orientation he _)

end Chain

omit [TopologicalSpace X] in
/-- The framed boundary does not depend on the parametrisation. -/
theorem IsBoundaryLink.comp {R : Set ℂ} {i : thickening R → X}
    {ξ : ∀ m : thickening R, TangentSpace (𝓡 3) m} {u : T → X} {D : Homfly.ClosedLink R}
    (h : IsBoundaryLink i ξ u D) (he : IsBiholomorphism e) : IsBoundaryLink i ξ (u ∘ e) D := by
  obtain ⟨γ, h1, h2, h3, h4⟩ := h
  have hb : ∀ j t, e.symm (γ j t) ∈ (𝓡∂ 2).boundary S := fun j t =>
    (BorderedRiemannSurface.apply_mem_boundary_iff e.symm _).2 (h2 j t).1
  refine ⟨fun j t => e.symm (γ j t), fun j => ⟨e.symm.contMDiff.comp (h1 j).1, fun t =>
    congrArg e.symm ((h1 j).2 t)⟩, fun j t => ⟨hb j t, ?_⟩, fun p hp => ?_, fun j t => ?_⟩
  · obtain ⟨c, hc, h5⟩ := exists_surfaceDeriv_single_one he.symm (h2 j t).1
    have hγ := (h1 j).1.mdifferentiable (by simp) t
    have hγ' := e.symm.mdifferentiable (by simp) (γ j t)
    have h6 := mfderiv_eq_boundarySpeed_smul (hγ'.comp t hγ) (hb j t)
    rw [mfderiv_comp t hγ' hγ] at h6
    have h7 : BorderedRiemannSurface.boundarySpeed (γ j) univ t • EuclideanSpace.single 1 c =
        BorderedRiemannSurface.boundarySpeed (e.symm ∘ γ j) univ t •
          EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
      refine Eq.trans ?_ h6
      rw [← h5, ← map_smul]
      exact congrArg (surfaceDeriv e.symm (γ j t))
        (mfderiv_eq_boundarySpeed_smul hγ (h2 j t).1).symm
    refine (mul_pos (h2 j t).2 hc).trans_eq ?_
    simpa [Function.comp_def] using congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) h7
  · obtain ⟨q, hq, hu⟩ := h3 (e p) ((BorderedRiemannSurface.apply_mem_boundary_iff e p).2 hp)
    refine ⟨q, ⟨hq.1, ?_⟩, fun q' hq' => hu q' ⟨hq'.1, ?_⟩⟩
    · exact (congrArg e.symm hq.2).trans (e.symm_apply_apply p)
    · exact (e.apply_symm_apply _).symm.trans (congrArg e hq'.2)
  · obtain ⟨m, hm, h5⟩ := h4 j t
    exact ⟨m, hm.trans (congrArg u (e.apply_symm_apply _).symm), h5⟩

variable [FiniteDimensional ℝ E] {F : Set ℂ} [ConnectedSpace (thickening F)] {i : thickening F → X}
  {p₀ : Manifold.OrientedFrameBundle (thickeningOrientation F)} {𝔰 : Manifold.SpinStructureB _ p₀}
  {B : Brane J i 𝔰} {σ : SymplecticForm 𝓘(ℝ, E) X} {Λ : Perturbation σ J (range i)}
  {u v : BareMap (range i)}

/-- **The weight** does not depend on the parametrisation. -/
theorem HasWeight.comp {e : u.carrier ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ v.carrier} {w : ℚ}
    (hv : HasWeight 𝔰 Λ v w) (he : IsBiholomorphism e) (h : v.toFun ∘ e = u.toFun) :
    HasWeight 𝔰 Λ u w := by
  obtain ⟨π, hπ⟩ := Λ.branch_isomorphic u v e he h
  have hsq (w : BareMap (range i)) (k) (p : w.carrier) (x) :
      (Λ.branch w k p x).comp (Λ.branch w k p x) = -ContinuousLinearMap.id ℝ _ :=
    (Λ.isTamed_branch w k p).comp_self x
  have h' : u.toFun ∘ e.symm = v.toFun := by
    rw [← h]
    exact funext fun q => congrArg v.toFun (e.apply_symm_apply q)
  have hk (k) : u.IsHolomorphic (Λ.branch u k) ↔ v.IsHolomorphic (Λ.branch v (π k)) := by
    have h1 : (fun p => Λ.branch v (π k) (e p)) = Λ.branch u k :=
      funext fun p => funext fun x => hπ k p x
    have h2 : (fun p => Λ.branch u k (e.symm p)) = Λ.branch v (π k) := funext fun p => by
      rw [← congrFun h1, e.apply_symm_apply]
    exact ⟨fun hu => h2 ▸ hu.comp he.symm h' (hsq u k),
      fun hv => h1 ▸ hv.comp he h (hsq v (π k))⟩
  obtain ⟨⟨k₀, h0⟩, J', ε, h2, ⟨O, hO, hvO, h1⟩, rfl⟩ := hv
  refine ⟨⟨π.symm k₀, (hk _).2 (by rwa [π.apply_symm_apply])⟩, fun k => J' (π k),
    fun k => ε (π k), fun k hk' => ⟨fun p x hx => ?_, ?_⟩,
    ⟨{w | ∃ v ∈ O, w.IsIsomorphic v}, ?_, ⟨v, hvO, e, he, h⟩, ?_⟩, ?_⟩
  · rw [← hπ]
    exact (h2 _ ((hk k).1 hk')).1 (e p) x (by rwa [← h] at hx)
  · exact h ▸ (h2 _ ((hk k).1 hk')).2.comp he
  · rintro w ⟨v', hv', e', he', h'⟩ P
    filter_upwards [(BareMap.tendsto_approach he' h' P).eventually (hO v' hv' _)] with q hq hn
    exact ⟨q.1, hq hn, .refl _ _ _, BorderedRiemannSurface.isBiholomorphism_refl, rfl⟩
  · rintro w ⟨v', hv', e', he', h'⟩
    obtain ⟨ρ, hρ⟩ := Λ.branch_isomorphic w v' e' he' h'
    obtain ⟨π', hπ'⟩ := h1 v' hv'
    refine ⟨(π.trans π').trans ρ.symm, fun k hk' p x hx => ?_⟩
    rw [← hρ, Equiv.trans_apply, Equiv.trans_apply, ρ.apply_symm_apply]
    exact hπ' _ ((hk k).1 hk') (e' p) x (by rwa [← h'] at hx)
  · rw [← finsum_comp_equiv π (f := fun k => ∑ᶠ _ : v.IsHolomorphic (Λ.branch v k), (ε k : ℤ))]
    simp only [hk]

/-- **Isomorphic bare maps contribute alike**: the contribution of a bare map to the count does not
depend on its parametrisation. -/
theorem HasTerm.of_isIsomorphic {hJ : IsAlmostComplexStructure J} {y : CountSkein F}
    (hv : HasTerm B Λ v hJ y) (h : u.IsIsomorphic v) : HasTerm B Λ u hJ y := by
  obtain ⟨e, he, h⟩ := h
  obtain ⟨⟨A, -, hA⟩, h1, h2, w, D, h3, h4, rfl⟩ := hv
  refine ⟨⟨A, (h3.comp he h).1, h ▸ (hasClass_comp_iff he).2 hA⟩, h ▸ h1.comp e.injective,
    h ▸ h2.comp he, w, D, h3.comp he h, h ▸ h4.comp he, ?_⟩
  rw [eulerCharacteristic_eq_of_homeomorph e.toHomeomorph, ← h,
    FourChain.linkingNumber_comp hJ (h2.contMDiff.mdifferentiable (by simp)) he]

end SkeinCount
