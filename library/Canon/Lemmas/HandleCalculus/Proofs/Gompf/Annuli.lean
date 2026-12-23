/-
Annuli in an oriented surface.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Gompf.HandleSlide
import Canon.Lemmas.HandleCalculus.Proofs.Gompf.HandleTubes
import Canon.Lemmas.Manifold.Orientation.CollarTwist
import Canon.Lemmas.Manifold.RadialSqueeze

/-!
# Annuli in an oriented surface

A positive local diffeomorphism given near a circle, and one to one on it, extends to an annulus.
In a surface with a tube in a four-manifold an annulus gives a circle tube.

## Main results

* `HandleCalculus.Gompf.exists_isAnnulus`: an annulus from its germ.
* `HandleCalculus.Gompf.IsAnnulus.isCircleTube`: the circle tube of an annulus.
* `HandleCalculus.Gompf.tubeParity_congr`: the parity of a circle tube is seen near its core.
-/

open Set Function Filter Topology
open HandleCalculus.Wall (ClosedFour CircleModel IsCircleTube thinCircle)
open scoped Manifold ContDiff

noncomputable section

namespace HandleCalculus.Gompf

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] {o : Manifold.Orientation (𝓡 2) S} {A : Circle × ℝ → S}

/-- **An annulus from its germ.**  A positive local diffeomorphism near a circle, one to one on it,
is near it an open embedding of the whole annulus. -/
theorem exists_isAnnulus [T2Space S]
    (hd : ∀ θ, IsLocalDiffeomorphAt ((𝓡 1).prod 𝓘(ℝ, ℝ)) (𝓡 2) ∞ A (θ, 0))
    (hp : ∀ θ, (Surface.circleOrientation.prod Manifold.lineOrientation).PreservesAt o A (θ, 0))
    (hi : Injective fun θ => A (θ, 0)) {U : Set S} (hU : IsOpen U) (hAU : ∀ θ, A (θ, 0) ∈ U) :
    ∃ B, IsAnnulus o B ∧ range B ⊆ U ∧ ∀ θ, B =ᶠ[𝓝 (θ, 0)] A := by
  set K : Set (Circle × ℝ) := univ ×ˢ {0}
  have hK : IsCompact K := isCompact_univ.prod isCompact_singleton
  have hK' : ∀ p ∈ K, p = (p.1, 0) := fun p hp => Prod.ext rfl hp.2
  have h1 : ∀ᶠ p in 𝓝ˢ K, IsLocalDiffeomorphAt ((𝓡 1).prod 𝓘(ℝ, ℝ)) (𝓡 2) ∞ A p ∧ A p ∈ U := by
    refine eventually_nhdsSet_iff_forall.2 fun p hpK => ?_
    rw [hK' p hpK]
    obtain ⟨Φ, hΦ, hT⟩ := id (hd p.1)
    exact ((Φ.open_source.eventually_mem hΦ).mono fun q hq => ⟨Φ, hq, hT⟩).and
      ((hd p.1).contMDiffAt.continuousAt (hU.mem_nhds (hAU p.1)))
  obtain ⟨O, hO, hOi⟩ := InjOn.exists_mem_nhdsSet (f := A) (s := K)
    (fun p hp q hq h => by
      rw [hK' p hp, hK' q hq] at h ⊢
      rw [hi h]) hK
    (fun p hpK => hK' p hpK ▸ (hd p.1).contMDiffAt.continuousAt) fun p hpK => by
      rw [hK' p hpK]
      obtain ⟨Φ, hΦ, hT⟩ := id (hd p.1)
      exact ⟨Φ.source, Φ.open_source.mem_nhds hΦ, fun a ha b hb h =>
        Φ.injOn ha hb ((hT ha).symm.trans (h.trans (hT hb)))⟩
  obtain ⟨δ, hδ, hball⟩ : ∃ δ > 0, ∀ p : Circle × ℝ, ‖p.2‖ < δ →
      (IsLocalDiffeomorphAt ((𝓡 1).prod 𝓘(ℝ, ℝ)) (𝓡 2) ∞ A p ∧ A p ∈ U) ∧ p ∈ O := by
    have h2 := h1.and (show ∀ᶠ p in 𝓝ˢ K, p ∈ O from hO)
    rw [isCompact_univ.nhdsSet_prod_eq isCompact_singleton, nhdsSet_singleton, nhdsSet_univ,
      ← principal_univ, Filter.prod_comm, eventually_map, eventually_prod_principal_iff] at h2
    obtain ⟨δ, hδ, h3⟩ := Metric.eventually_nhds_iff.1 h2
    exact ⟨δ, hδ, fun p hp => h3 (y := p.2) (by rwa [dist_zero_right]) p.1 trivial⟩
  obtain ⟨w, σ, hw, hσ, hwδ, hσw, hwσ, hw1, -⟩ :=
    Manifold.exists_radialSqueeze (E := ℝ) (b := δ) (c := δ / 2) (by positivity) (by linarith)
  have hwd : IsLocalDiffeomorph 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ w := fun a =>
    ⟨{ toFun := w
       invFun := σ
       source := univ
       target := Metric.ball 0 δ
       map_source' := fun w _ => mem_ball_zero_iff.2 (hwδ w)
       map_target' := fun _ _ => mem_univ _
       left_inv' := fun w _ => hσw w
       right_inv' := fun y hy => hwσ y (mem_ball_zero_iff.1 hy)
       open_source := isOpen_univ
       open_target := Metric.isOpen_ball
       contMDiffOn_toFun := hw.contMDiff.contMDiffOn
       contMDiffOn_invFun := hσ.contMDiffOn }, trivial, fun _ _ => rfl⟩
  have hl : IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℝ)) (𝓡 2) ∞ (A ∘ Prod.map id w) := fun p =>
    (((Diffeomorph.refl (𝓡 1) Circle ∞).isLocalDiffeomorph p.1).prodMap (hwd p.2)).comp _ _
      (hball _ (hwδ p.2)).1.1
  have hg : ∀ θ, A ∘ Prod.map id w =ᶠ[𝓝 (θ, 0)] A := fun θ => by
    filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds
      (Metric.closedBall_mem_nhds (0 : ℝ) (half_pos hδ))] with p hp
    exact congrArg A (Prod.ext rfl (hw1 _ (mem_closedBall_zero_iff.1 hp)))
  refine ⟨A ∘ Prod.map id w, ⟨hl, fun p q h => ?_, fun p => ?_⟩, ?_, hg⟩
  · have h2 := hOi (hball (Prod.map id w p) (hwδ p.2)).2 (hball (Prod.map id w q) (hwδ q.2)).2 h
    obtain ⟨h3, h4⟩ := Prod.ext_iff.1 h2
    exact Prod.ext h3 (by rw [← hσw p.2, ← hσw q.2]; exact congrArg σ h4)
  · exact Manifold.Orientation.PreservesAt.of_isPreconnected_of_isLocalDiffeomorphAt (by simp)
      isPreconnected_univ (fun x _ => hl x) (mem_univ (1, 0))
      ((hp 1).congr_of_eventuallyEq (hg 1).symm) (mem_univ p)
  · rintro _ ⟨p, rfl⟩
    exact (hball (Prod.map id w p) (hwδ p.2)).1.2

/-! ### The circle tubes -/

variable {M : ClosedFour} {t : S × EuclideanSpace ℝ (Fin 2) → M.carrier}

/-- The coordinates of the circle tube of an annulus. -/
def modelEquiv : CircleModel ≃ₘ^∞⟮(𝓡 3).prod (𝓡 1), ((𝓡 1).prod 𝓘(ℝ, ℝ)).prod (𝓡 2)⟯
    (Circle × ℝ) × EuclideanSpace ℝ (Fin 2) :=
  let L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ × EuclideanSpace ℝ (Fin 2) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun v => (-v 2, !₂[v 0, v 1])
        map_add' := fun v w => Prod.ext (neg_add _ _) (by ext i; fin_cases i <;> rfl)
        map_smul' := fun c v => Prod.ext (by simp) (by ext i; fin_cases i <;> rfl) }
  let L' : ℝ × EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun q => !₂[q.2 0, q.2 1, -q.1]
        map_add' := fun v w => by ext i; fin_cases i <;> simp; ring
        map_smul' := fun c v => by ext i; fin_cases i <;> simp }
  { toFun := fun p => ((p.2, -p.1 2), !₂[p.1 0, p.1 1])
    invFun := fun q => (!₂[q.2 0, q.2 1, -q.1.2], q.1.1)
    left_inv := fun p => Prod.ext (by ext i; fin_cases i <;> simp) rfl
    right_inv := fun q => Prod.ext (Prod.ext rfl (by simp)) (by ext i; fin_cases i <;> rfl)
    contMDiff_toFun := (contMDiff_snd.prodMk
      (((ContinuousLinearMap.fst ℝ _ _).comp L).contMDiff.comp contMDiff_fst)).prodMk
        (((ContinuousLinearMap.snd ℝ _ _).comp L).contMDiff.comp contMDiff_fst)
    contMDiff_invFun := by
      refine ContMDiff.prodMk ?_ (contMDiff_fst.comp contMDiff_fst)
      refine (((L'.comp (ContinuousLinearMap.inl ℝ _ _)).contMDiff.comp
        (contMDiff_snd.comp contMDiff_fst)).add
          ((L'.comp (ContinuousLinearMap.inr ℝ _ _)).contMDiff.comp contMDiff_snd)).congr
            fun q => ?_
      show L' (q.1.2, q.2) = L' (q.1.2, 0) + L' (0, q.2)
      rw [← map_add, Prod.mk_add_mk, add_zero, zero_add] }

/-- These coordinates are positive. -/
theorem isPositive_modelEquiv : IsPositive HandleCalculus.Wall.modelOrientation
    ((Surface.circleOrientation.prod Manifold.lineOrientation).prod
      (Manifold.Orientation.euclidean 2)) modelEquiv := by
  have h := isPositive_exp.id_prodMap (o := Surface.circleOrientation) |>.prodMap_id
    (o := Manifold.Orientation.euclidean 2)
  refine ⟨modelEquiv.isLocalDiffeomorph, fun p => ?_⟩
  exact Manifold.Orientation.PreservesAt.of_comp_left (h.2 _) (isPositive_firstModel.2 p)
    ((h.1 _).mdifferentiableAt (by simp))
    ((modelEquiv.isLocalDiffeomorph p).mdifferentiableAt (by simp))

omit [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S] in
/-- The core of the circle tube. -/
theorem annulusTube_zero {X : Type*} (t : S × EuclideanSpace ℝ (Fin 2) → X) (A : Circle × ℝ → S)
    (θ : Circle) : annulusTube t A (0, θ) = t (A (θ, 0), 0) := by
  have h : (!₂[(0 : ℝ), 0] : EuclideanSpace ℝ (Fin 2)) = 0 := by ext i; fin_cases i <;> rfl
  simp [annulusTube, h]

variable (ht : IsLocalDiffeomorph ((𝓡 2).prod (𝓡 2)) (𝓡∂ 4) ∞ t) (hti : Injective t)
  (hto : (o.prod (Manifold.Orientation.euclidean 2)).Preserves M.orientation t)

include ht hti hto in
/-- **The circle tube of an annulus.** -/
theorem IsAnnulus.isCircleTube (hA : IsAnnulus o A) : IsCircleTube M (annulusTube t A) := by
  have h1 : IsPositive ((Surface.circleOrientation.prod Manifold.lineOrientation).prod
      (Manifold.Orientation.euclidean 2)) (o.prod (Manifold.Orientation.euclidean 2))
      (Prod.map A id) := IsPositive.prodMap_id ⟨hA.isLocalDiffeomorph, hA.preserves⟩
  have h2 : IsPositive HandleCalculus.Wall.modelOrientation M.orientation (annulusTube t A) :=
    (IsPositive.comp (g := t) ⟨ht, hto⟩ h1).comp isPositive_modelEquiv
  exact ⟨h2.1, (hti.comp (hA.injective.prodMap injective_id)).comp modelEquiv.injective, h2.2⟩

/-- The parity of a tube is seen near its core. -/
theorem tubeParity_congr {T T' : CircleModel → M.carrier}
    (hT : ∀ᶠ r in 𝓝[>] (0 : ℝ), IsCircleTube M (thinCircle r T))
    (h : ∀ θ, T' =ᶠ[𝓝 (0, θ)] T) : tubeParity T' = tubeParity T := by
  have h1 : ∀ᶠ v : EuclideanSpace ℝ (Fin 3) in 𝓝 0, ∀ θ ∈ (univ : Set Circle),
      T' (v, θ) = T (v, θ) :=
    isCompact_univ.eventually_forall_of_forall_eventually fun θ _ => h θ
  obtain ⟨δ, hδ, h2⟩ := Metric.eventually_nhds_iff.1 h1
  obtain ⟨r, hr, hr0, hrδ⟩ := (hT.and (Ioo_mem_nhdsGT hδ)).exists
  have h3 : thinCircle r T' = thinCircle r T := funext fun p => h2 (by
    rw [dist_zero_right]
    exact (HandleCalculus.Wall.norm_squash_lt hr0 _).trans hrδ) _ trivial
  have h4 : tubeParity T' = 0 ↔ tubeParity T = 0 := by
    rw [tubeParity_eq_zero_iff hr0 hr, tubeParity_eq_zero_iff hr0 (h3 ▸ hr)]
    congr!
  have h5 : ∀ a b : ZMod 2, (a = 0 ↔ b = 0) → a = b := by decide
  exact h5 _ _ h4

end HandleCalculus.Gompf
