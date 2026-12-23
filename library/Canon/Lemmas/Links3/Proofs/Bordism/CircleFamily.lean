import Canon.Bridge.Proofs.Manifold.ClosedOriented
import Canon.Bridge.Proofs.QuantumRep.GraphKnotBridge
import Canon.Lemmas.Duality.OrientationToManifold
import Canon.Lemmas.Links3.Bordism.CircleLoop
import Canon.Other.Proofs.Lemmas.TQFT.Surface.SegmentMatching

/-!
# Listings of the circles of a closed oriented one-manifold

`Canon.TQFT.IsCircleFamily X e` says that the maps `e i` of the unit circle list the circles of the
closed oriented one-manifold `X`, with their orientations.
`BordismB.ClosedOrientedManifold.CircleParametrization` is a parametrisation of the components of
such a manifold by the circle `ℝ / ℤ`, in which every circle has a sign, `1` if its orientation is
preserved.

## Main results

* `isCircleFamily_iff`: the listings of circles are exactly the smooth parametrisations with all
  signs `1`, read on the unit circle.
-/

open AlgebraicTopology Function Manifold Set
open scoped Manifold ContDiff

noncomputable section

namespace Published3.Links.CircleFamily

variable {M : BordismB.ClosedOrientedManifold 1} {ι : Type} [Fintype ι]
  {e : ι → Circle → M.carrier} {φ : ι → C(UnitAddCircle, M.carrier)}

/-- Let the circles `e i` fill a closed oriented one-manifold, each point lying on one circle,
once.  The sum of the loops of the circles represents the fundamental class exactly when every
circle has the orientation of the manifold. -/
theorem isFundamentalCycle_loopChain_iff (he : ∀ i, IsLocalDiffeomorph (𝓡 1) (𝓡 1) ∞ (e i))
    (hb : Bijective fun p : ι × Circle => e p.1 p.2) (hφ : ∀ i x, φ i x = e i (toCircle x)) :
    IsFundamentalCycle M.orientation (FiniteGauge.loopChain φ 1) ↔
      ∀ i, Surface.circleOrientation.Preserves M.orientation (e i) := by
  classical
  have hc := isFundamentalCycle_iff.1 isFundamentalCycle_circleLoop
  set c : singularChain Circle 1 := Finsupp.single (SingularSimplex.ofMap circleLoop) 1
  set z := FiniteGauge.loopChain φ 1
  let E (i : ι) : C(Circle, M.carrier) := ⟨e i, (he i).contMDiff.continuous⟩
  have hz : z = ∑ i, singularChainPush 1 (E i) c := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [singularChainPush_single_ofMap, Pi.one_apply, Units.val_one, one_smul]
    congr 2
    ext t
    exact hφ i _
  have hrel (i : ι) (ζ : Circle) :
      HomologousRel {e i ζ}ᶜ (singularChainPush 1 (E i) c) z := by
    refine ⟨0, ∑ j ∈ Finset.univ.erase i, singularChainPush 1 (E j) c,
      Submodule.sum_mem _ fun j hj => singularChainPush_mem_singularChainsIn_of_forall 1 (E j)
        (T := {e i ζ}ᶜ) (fun η (h : e j η = e i ζ) => Finset.ne_of_mem_erase hj
          (congrArg Prod.fst (hb.1 (a₁ := (j, η)) (a₂ := (i, ζ)) h))) c, ?_⟩
    rw [map_zero, hz, ← Finset.add_sum_erase _ _ (Finset.mem_univ i), add_sub_cancel_left, sub_self]
  have hpush (i : ι) (ζ : Circle) {o : Manifold.Orientation (𝓡 1) M.carrier}
      (ho : Surface.circleOrientation.PreservesAt o (e i) ζ) : IsLocalCycleAt o z (e i ζ) :=
    (IsLocalCycleAt.push hc.1 (E i) BoundarylessManifold.isInteriorPoint
      BoundarylessManifold.isInteriorPoint ((he i).mdifferentiable (by simp) ζ) ho
      (fun η h => congrArg Prod.snd (hb.1 (a₁ := (i, η)) (a₂ := (i, ζ)) h))
      (hc.2.2 ζ BoundarylessManifold.isInteriorPoint)).of_homologousRel (hrel i ζ)
  refine ⟨fun h i ζ => ?_, fun h => isFundamentalCycle_iff.2 ⟨hc.1, ?_, fun x _ => ?_⟩⟩
  · refine (Orientation.preservesAt_or_neg _ M.orientation
      ((he i ζ).mfderivToContinuousLinearEquiv (by simp)).bijective).resolve_right fun h' => ?_
    exact (Module.Ray.ne_neg_self _) (Orientation.toFun_eq_of_isLocalCycleAt hc.1 one_ne_zero
      ((isFundamentalCycle_iff.1 h).2.2 _ BoundarylessManifold.isInteriorPoint) (hpush i ζ h'))
  · rw [hz, map_sum]
    refine Submodule.sum_mem _ fun i _ => ?_
    rw [singularChainBoundary_singularChainPush]
    have h0 : (𝓡 1).boundary Circle = ∅ := ModelWithCorners.Boundaryless.boundary_eq_empty
    exact singularChainPush_mem_singularChainsIn _ _
      (fun ζ hζ => (notMem_empty ζ (h0 ▸ hζ)).elim) hc.2.1
  · obtain ⟨⟨i, ζ⟩, rfl⟩ := hb.2 x
    exact hpush i ζ (h i ζ)

/-- **Listings of circles are smooth parametrisations with all signs `1`.**  Maps `e i` from the
unit circle list the circles of the closed oriented one-manifold `X` exactly when they are local
diffeomorphisms and a parametrisation of the components of `X` by circles, all of whose signs are
`1`, consists of the maps `e i`, read on `ℝ / ℤ`. -/
theorem isCircleFamily_iff (X : Canon.ClosedOrientedManifold 1) {n : ℕ}
    (e : Fin n → Circle → X.carrier) :
    Canon.TQFT.IsCircleFamily X e ↔ (∀ i, IsLocalDiffeomorph (𝓡 1) (𝓡 1) ∞ (e i)) ∧
      ∃ (P : (BordismB.ClosedOrientedManifold.ofOther X).CircleParametrization)
        (σ : Fin n ≃ P.ι), (∀ i, P.sign i = 1) ∧ ∀ i x, P.map (σ i) x = e i (toCircle x) := by
  have hpres (i : Fin n) :
      Canon.IsOrientationPreserving Canon.TQFT.circleOrientation X.orientation (e i) ↔
        Surface.circleOrientation.Preserves (Orientation.ofOther X.orientation) (e i) := by
    rw [← Orientation.preserves_toOther_iff, Surface.toOther_circleOrientation]
    rfl
  refine ⟨fun h => ⟨h.isLocalDiffeomorph, ?_⟩, fun ⟨he, P, σ, hs, hP⟩ => ?_⟩
  · let g : (Σ _ : Fin n, UnitAddCircle) → X.carrier := fun p => e p.1 (toCircle p.2)
    have hg : Continuous g := continuous_sigma fun i =>
      (h.isLocalDiffeomorph i).contMDiff.continuous.comp toCircle.continuous
    have hb : Bijective g := h.bijective.comp
      ((Equiv.sigmaEquivProd (Fin n) UnitAddCircle).trans
        ((Equiv.refl _).prodCongr toCircle.toEquiv)).bijective
    exact ⟨⟨Fin n, hg.homeoOfEquivCompactToT2 (f := Equiv.ofBijective g hb), 1,
      (isFundamentalCycle_loopChain_iff (M := .ofOther X) h.isLocalDiffeomorph h.bijective
        fun _ _ => rfl).2 fun i => (hpres i).1 (h.isOrientationPreserving i)⟩,
      Equiv.refl _, fun _ => rfl, fun _ _ => rfl⟩
  · have hb : Bijective fun p : Fin n × Circle => e p.1 p.2 := by
      have h : (fun p : Fin n × Circle => e p.1 p.2) = P.toHomeomorph ∘
          ((σ.prodCongr toCircle.symm.toEquiv).trans (Equiv.sigmaEquivProd _ _).symm) :=
        funext fun p => ((hP p.1 _).trans (congrArg _ (toCircle.apply_symm_apply p.2))).symm
      rw [h]
      exact P.toHomeomorph.bijective.comp (Equiv.bijective _)
    refine ⟨he, fun i => (hpres i).2 ?_, hb, fun i j z w => ⟨fun h => ?_, fun h => ?_⟩⟩
    · have h := (isFundamentalCycle_loopChain_iff (e := fun k => e (σ.symm k)) (φ := P.map)
        (fun k => he _) (hb.comp (σ.symm.prodCongr (Equiv.refl _)).bijective) fun k x => by
          rw [← hP, σ.apply_symm_apply]).1 (by
            have h1 := P.isFundamentalCycle
            rwa [show P.sign = 1 from funext hs] at h1) (σ i)
      rwa [σ.symm_apply_apply] at h
    · have hi : IsClopen (range (e i)) :=
        ⟨(isCompact_range (he i).contMDiff.continuous).isClosed, (he i).isOpen_range⟩
      obtain ⟨η, hη⟩ := hi.connectedComponent_subset (mem_range_self z)
        (ConnectedComponents.coe_eq_coe'.1 h.symm)
      exact congrArg Prod.fst (hb.1 (a₁ := (i, η)) (a₂ := (j, w)) hη)
    · subst h
      exact ConnectedComponents.coe_eq_coe'.2
        ((isPreconnected_range (he i).contMDiff.continuous).subset_connectedComponent
          (mem_range_self w) (mem_range_self z))

end Published3.Links.CircleFamily
