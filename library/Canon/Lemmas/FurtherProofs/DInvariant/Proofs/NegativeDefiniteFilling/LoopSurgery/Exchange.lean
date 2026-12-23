import Canon.Lemmas.Manifold.OpenGluing
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Bordism.StableInvariance.Domain
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Bordism.StableInvariance.Profile
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Bordism.ThickenedCircle
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Manifold.OutwardTransfer
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.NegativeDefiniteFilling.LoopSurgery.Basic
import Canon.Manifold.OrientedBoundary

/-!
# Surgery on a loop exists

The complement of the loop is glued to a tube about a sphere along the exchange of meridians.
The result is compact, and its boundary is the boundary of the manifold with the same
orientation.

## Main results

* `FurtherProofs.DInvariant.FloerAnalysis.LoopSurgery.IsLoopTube.exists_exchange`: the exchange
  exists.
* `FurtherProofs.DInvariant.FloerAnalysis.LoopSurgery.IsLoopExchange.isBoundary`: it keeps the
  oriented boundary.
* `FurtherProofs.DInvariant.FloerAnalysis.LoopSurgery.IsLoopExchange.connectedSpace`: it keeps
  connectedness. -/

open Set Function Filter Topology Metric Module

open FurtherProofs.DInvariant.BordismB.SphereDiscModel

open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.DInvariant.FloerAnalysis.LoopSurgery

open FurtherProofs.DInvariant

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]
  [IsManifold (𝓡∂ 4) ∞ X] {oX : Manifold.Orientation (𝓡∂ 4) X}

/-- A tube about a sphere lies in some manifold. -/
private theorem exists_beltTube :
    ∃ (W : BordismB (BordismB.ClosedOrientedManifold.empty 3) BordismB.SphereCircle.manifold)
      (G : BeltModel → W.carrier), IsBeltTube W.orientation G := by
  obtain ⟨A, ιA, hAi, hAs, hAu, hAo, hAr, -⟩ := BordismB.exists_thickenedCircle
  have hA : BordismB.IsDomain ((Manifold.Orientation.euclidean 3).prod Surface.circleOrientation)
      A ιA := ⟨hAi, hAs, hAu, hAo⟩
  obtain ⟨σ, -, hσd, hσi, -, hσr, hσo, -⟩ := Manifold.exists_neckShrink (n := 1) one_pos
  let a : BeltModel → BeltModel := Prod.map id (discMap ∘ σ)
  have hσn : ∀ v, ‖σ v‖ < 2 := fun v => mem_ball_zero_iff.1 (hσr.subset ⟨_, rfl⟩)
  have hc : ‖discCentre‖ = 1 / 2 := by simp [discCentre]
  have hw : ∀ q, 0 < ‖(a q).2‖ ∧ ‖(a q).2‖ < 1 := fun q => by
    have h1 : ‖(1 / 8 : ℝ) • σ q.2‖ < 1 / 4 := by
      rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
      linarith [hσn q.2]
    have h2 := norm_add_le discCentre ((1 / 8 : ℝ) • σ q.2)
    have h3 := norm_sub_norm_le discCentre (-((1 / 8 : ℝ) • σ q.2))
    rw [norm_neg, sub_neg_eq_add] at h3
    show 0 < ‖discCentre + _‖ ∧ ‖discCentre + _‖ < 1
    constructor <;> linarith
  have hane : ∀ q, (a q).2 ≠ 0 := fun q => norm_pos_iff.1 (hw q).1
  have had : IsLocalDiffeomorph ((𝓡 2).prod (𝓡 2)) ((𝓡 2).prod (𝓡 2)) ∞ a := fun q =>
    IsLocalDiffeomorphAt.prodMap ((Diffeomorph.refl (𝓡 2) _ ∞).isLocalDiffeomorph q.1)
      (IsLocalDiffeomorphAt.comp _ _ (hσd q.2) (discMap_spec _).1)
  have hai : Injective a := injective_id.prodMap
    (((add_right_injective discCentre).comp
      (smul_right_injective (EuclideanSpace ℝ (Fin 2)) (by norm_num : (1 / 8 : ℝ) ≠ 0))).comp hσi)
  let G : BeltModel → LoopModel := exchangeInv ∘ a
  have hGd : IsLocalDiffeomorph ((𝓡 2).prod (𝓡 2)) ((𝓡 3).prod (𝓡 1)) ∞ G := fun q =>
    IsLocalDiffeomorphAt.comp _ _ (had q) (exchangeInv_spec (hane q)).1
  have hGi : Injective G := fun p q e => hai
    (by rw [← exchange_exchangeInv (hane p), ← exchange_exchangeInv (hane q)]; exact congrArg exchange e)
  have hGo : ∀ q, ((Manifold.sphereOrientation 2).prod
      (Manifold.Orientation.euclidean 2)).PreservesAt
      ((Manifold.Orientation.euclidean 3).prod Surface.circleOrientation) G q := fun q => by
    refine Manifold.Orientation.PreservesAt.comp (exchangeInv_spec (hane q)).2
      (Manifold.Orientation.PreservesAt.prodMap (Manifold.Orientation.preservesAt_id _ _)
        (Manifold.Orientation.PreservesAt.comp (discMap_spec _).2 (hσo q.2)
          ((discMap_spec _).1.contMDiffAt.mdifferentiableAt (by simp))
          ((hσd q.2).contMDiffAt.mdifferentiableAt (by simp))) mdifferentiableAt_id
        (((discMap_spec _).1.contMDiffAt.mdifferentiableAt (by simp)).comp q.2
          ((hσd q.2).contMDiffAt.mdifferentiableAt (by simp))))
      ((exchangeInv_spec (hane q)).1.contMDiffAt.mdifferentiableAt (by simp))
      ((had q).contMDiffAt.mdifferentiableAt (by simp))
  have hGr : ∀ q, range ιA ∈ 𝓝 (G q) := fun q => by
    rw [hAr]
    refine mem_of_superset ((isOpen_ball.prod isOpen_univ).mem_nhds ⟨?_, mem_univ _⟩)
      (prod_mono ball_subset_closedBall subset_rfl)
    rw [mem_ball_zero_iff, show G q = exchangeInv (a q) from rfl, norm_exchangeInv_fst]
    exact (hw q).2
  have : Nonempty A.carrier := by
    obtain ⟨w, -⟩ := mem_of_mem_nhds (hGr (⟨EuclideanSpace.single 0 1, by simp⟩, 0))
    exact ⟨w⟩
  let F : BeltModel → A.carrier := invFun ιA ∘ G
  have hιF : ∀ q, ιA (F q) = G q := fun q => invFun_eq (mem_of_mem_nhds (hGr q) : G q ∈ range ιA)
  have hιd : ∀ q, IsLocalDiffeomorphAt (𝓡∂ 4) ((𝓡 3).prod (𝓡 1)) ∞ ιA (F q) := fun q =>
    hA.isLocalDiffeomorphAt (by rw [hιF]; exact hGr q)
  have hFd : IsLocalDiffeomorph ((𝓡 2).prod (𝓡 2)) (𝓡∂ 4) ∞ F := fun q =>
    Manifold.isLocalDiffeomorphAt_of_comp_left hAi (hιd q)
      (Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq (hGd q)
        (Eventually.of_forall fun z => (hιF z).symm))
  exact ⟨A, F, hFd, fun p q e => hGi (by rw [← hιF p, ← hιF q, e]), fun q =>
    Manifold.Orientation.PreservesAt.of_comp_left (hAo _)
      ((hGo q).congr_of_eventuallyEq (Eventually.of_forall fun z => (hιF z).symm))
      (hAs.mdifferentiableAt (by simp)) ((hFd q).contMDiffAt.mdifferentiableAt (by simp))⟩

/-- The map of a punctured tube to a tube about a sphere by the exchange of meridians. -/
private theorem exists_tubeMap {W : Type} [TopologicalSpace W]
    [ChartedSpace (EuclideanHalfSpace 4) W] [IsManifold (𝓡∂ 4) ∞ W]
    {oW : Manifold.Orientation (𝓡∂ 4) W} {T : LoopModel → X} {G : BeltModel → W}
    (hT : IsLoopTube oX T) (hG : IsBeltTube oW G) :
    ∃ ρ : X → W, (∀ p, ρ (T p) = G (exchange p)) ∧
      ∀ p : LoopModel, p.1 ≠ 0 → IsLocalDiffeomorphAt (𝓡∂ 4) (𝓡∂ 4) ∞ ρ (T p) ∧
        oX.PreservesAt oW ρ (T p) := by
  have : Nonempty LoopModel := ⟨(0, 1)⟩
  have hρ : ∀ p, (fun z => G (exchange (invFun T z))) (T p) = G (exchange p) :=
    fun p => congrArg (fun q => G (exchange q)) (leftInverse_invFun hT.injective p)
  refine ⟨fun z => G (exchange (invFun T z)), hρ, fun p hp => ?_⟩
  have hd : IsLocalDiffeomorphAt ((𝓡 3).prod (𝓡 1)) (𝓡∂ 4) ∞ (G ∘ exchange) p :=
    IsLocalDiffeomorphAt.comp _ _ (isLocalDiffeomorphAt_exchange hp) (hG.isLocalDiffeomorph _)
  have h := Manifold.isLocalDiffeomorphAt_of_eventually_comp_eq
    (ψ := fun z => G (exchange (invFun T z))) (hT.isLocalDiffeomorph p) hd (Eventually.of_forall hρ)
  refine ⟨h, Manifold.Orientation.PreservesAt.of_comp_right (j := T) (w := p) (hT.preserves p) ?_
    (h.contMDiffAt.mdifferentiableAt (by simp))
    ((hT.isLocalDiffeomorph p).contMDiffAt.mdifferentiableAt (by simp))⟩
  rw [show (fun z => G (exchange (invFun T z))) ∘ T = G ∘ exchange from funext hρ]
  exact Manifold.Orientation.PreservesAt.comp (hG.preserves _)
    (Manifold.preservesAt_meridianSwap hp)
    ((hG.isLocalDiffeomorph _).contMDiffAt.mdifferentiableAt (by simp))
    ((contMDiffAt_exchange hp).mdifferentiableAt (by simp))

/-- **Surgery exists on every loop tube.** -/
theorem IsLoopTube.exists_exchange [T2Space X] [CompactSpace X] {T : LoopModel → X}
    (hT : IsLoopTube oX T) :
    ∃ (X' : Type) (_ : TopologicalSpace X') (_ : T2Space X') (_ : CompactSpace X')
      (_ : ChartedSpace (EuclideanHalfSpace 4) X') (_ : IsManifold (𝓡∂ 4) ∞ X')
      (oX' : Manifold.Orientation (𝓡∂ 4) X') (F : BeltModel → X') (h : X → X'),
      IsLoopExchange oX oX' T F h := by
  obtain ⟨W, G, hG⟩ := exists_beltTube
  obtain ⟨ρ, hρT, hρ⟩ := exists_tubeMap hT hG
  let A : TopologicalSpace.Opens X := ⟨(loopCore T)ᶜ, hT.isClosed_core.isOpen_compl⟩
  let B : TopologicalSpace.Opens W.carrier := ⟨range G, hG.isLocalDiffeomorph.isOpen_range⟩
  let U : TopologicalSpace.Opens A :=
    ⟨Subtype.val ⁻¹' range T, hT.isOpenEmbedding.isOpen_range.preimage continuous_subtype_val⟩
  let G' : BeltModel → B := fun q => ⟨G q, mem_range_self q⟩
  have hA : ∀ p : LoopModel, p.1 ≠ 0 → T p ∈ A := fun p hp hc => hp (hT.mem_core_iff.1 hc)
  have : Nonempty B := ⟨G' (exchange (EuclideanSpace.single 0 1, 1))⟩
  have : Nonempty A := ⟨⟨T (EuclideanSpace.single 0 1, 1), hA _ (by simp)⟩⟩
  classical
  let σ : A → B := fun x =>
    if hx : ρ x ∈ B then ⟨ρ x, hx⟩ else Classical.arbitrary B
  have hσ : ∀ x ∈ U, (σ x : W.carrier) = ρ x := by
    rintro x ⟨p, hp⟩
    exact congrArg Subtype.val (dif_pos (hp ▸ (hρT p).symm ▸ mem_range_self (exchange p)))
  have hU : ∀ x ∈ U, ∃ p : LoopModel, p.1 ≠ 0 ∧ T p = x.1 := by
    rintro x ⟨p, hp⟩
    exact ⟨p, fun h0 => x.2 (hp ▸ hT.mem_core_iff.2 h0), hp⟩
  have hσT : ∀ (p : LoopModel) (hp : p.1 ≠ 0), σ ⟨T p, hA p hp⟩ = G' (exchange p) :=
    fun p _ => Subtype.ext ((hσ _ (mem_range_self p)).trans (hρT p))
  have hσd : ∀ x ∈ U, IsLocalDiffeomorphAt (𝓡∂ 4) (𝓡∂ 4) ∞ σ x ∧
      (oX.restrictOpens A).PreservesAt (W.orientation.restrictOpens B) σ x := by
    intro x hx
    obtain ⟨p, hp, hpx⟩ := hU x hx
    obtain ⟨hd, ho⟩ := hρ p hp
    rw [hpx] at hd ho
    have hev : (fun z : A => ρ z) =ᶠ[𝓝 x] fun z => (σ z : W.carrier) :=
      eventually_of_mem (U.isOpen.mem_nhds hx) fun z hz => (hσ z hz).symm
    have hv := Manifold.isLocalDiffeomorph_subtype_val (I := 𝓡∂ 4) (n := ∞) A x
    have hdσ : IsLocalDiffeomorphAt (𝓡∂ 4) (𝓡∂ 4) ∞ σ x :=
      Manifold.isLocalDiffeomorphAt_of_comp_left Subtype.val_injective
        (Manifold.isLocalDiffeomorph_subtype_val B (σ x))
        (Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq
          (IsLocalDiffeomorphAt.comp _ _ hv hd) hev)
    refine ⟨hdσ, Manifold.Orientation.PreservesAt.of_comp_left
      (g := (Subtype.val : B → W.carrier)) (W.orientation.restrictOpens_preserves B (σ x))
      ((Manifold.Orientation.PreservesAt.comp (g := ρ) ho
        (oX.restrictOpens_preserves A x) (hd.contMDiffAt.mdifferentiableAt (by simp))
        (hv.contMDiffAt.mdifferentiableAt (by simp))).congr_of_eventuallyEq hev)
      ((Manifold.isLocalDiffeomorph_subtype_val (n := ∞) B (σ x)).mdifferentiableAt (by simp))
      (hdσ.mdifferentiableAt (by simp))⟩
  obtain ⟨D, hDU, hDV, hDσ, hD⟩ := Manifold.OpenGluing.exists_of_isLocalDiffeomorphAt U σ
    (fun x hx y hy hxy => Subtype.ext (by
      obtain ⟨p, hp, hpx⟩ := hU x hx
      obtain ⟨q, hq, hqy⟩ := hU y hy
      have := congrArg Subtype.val hxy
      rw [hσ x hx, hσ y hy, ← hpx, ← hqy, hρT, hρT] at this
      rw [← hpx, ← hqy, injOn_exchange hp hq (hG.injective this)])) fun x hx => (hσd x hx).1
  have hDU' : ∀ (p : LoopModel) (hp : p.1 ≠ 0), (⟨T p, hA p hp⟩ : A) ∈ D.U := fun p _ => by
    rw [hDU]
    exact mem_range_self p
  have hV : ∀ q : BeltModel, q.2 ≠ 0 → G' q ∈ D.V := fun q hq => by
    have := hσT _ (exchangeInv_fst_ne hq)
    rw [exchange_exchangeInv hq] at this
    exact hDV.symm.subset ⟨_, mem_range_self _, this⟩
  have hD1 : D.IsSmooth (𝓡∂ 4) 1 :=
    ⟨fun x hx => (hD.1 x hx).of_le (by simp), fun y hy => (hD.2 y hy).of_le (by simp)⟩
  have := Manifold.OpenGluing.isManifold hD
  have : IsManifold (𝓡∂ 4) 1 D.Space := IsManifold.of_le (n := ∞) (by simp)
  have hnorm : ∀ p : LoopModel, ‖(exchange p).2‖ = ‖p.1‖ := fun p => by
    simp [exchange, norm_smul, Manifold.CircleSurgery.norm_circleVector]
  have hK : IsCompact (T '' {p : LoopModel | ‖p.1‖ ≤ 1}) := by
    refine IsCompact.image ?_ hT.isLocalDiffeomorph.contMDiff.continuous
    rw [show {p : LoopModel | ‖p.1‖ ≤ 1} = closedBall 0 1 ×ˢ univ from by ext p; simp]
    exact (isCompact_closedBall _ _).prod isCompact_univ
  have hout : ∀ y : B, ∃ q, G' q = y := fun ⟨_, q, rfl⟩ => ⟨q, rfl⟩
  -- a thinner sphere tube keeps away from the rest
  have : T2Space D.Space := D.t2Space fun x y hx hy => by
    obtain ⟨q, rfl⟩ := hout y
    refine ⟨Subtype.val ⁻¹' (T '' {p | ‖p.1‖ ≤ 1})ᶜ,
      Subtype.val ⁻¹' (G '' {q | ‖q.2‖ < 1}),
      hK.isClosed.isOpen_compl.preimage continuous_subtype_val,
      (hG.isOpenEmbedding.isOpenMap _ (isOpen_lt (by fun_prop) continuous_const)).preimage
        continuous_subtype_val, ?_, ⟨q, ?_, rfl⟩, ?_⟩
    · rintro ⟨p, -, hp⟩
      exact hx (by rw [hDU]; exact ⟨p, hp⟩)
    · show ‖q.2‖ < 1
      rw [show q.2 = 0 from of_not_not fun h0 => hy (hV q h0)]
      simp
    · intro x' hx' hxU ⟨q', hq', hqe⟩
      rw [hDU] at hxU
      obtain ⟨p, hp, hpx⟩ := hU x' hxU
      rw [hDσ, hσ x' hxU, ← hpx, hρT] at hqe
      refine hx' ⟨p, ?_, hpx⟩
      show ‖p.1‖ ≤ 1
      rw [← hnorm, ← hG.injective hqe]
      exact le_of_lt hq'
  have hlt : IsOpen (T '' {p : LoopModel | ‖p.1‖ < 1}) :=
    hT.isOpenEmbedding.isOpenMap _ (isOpen_lt (by fun_prop) continuous_const)
  have : CompactSpace D.Space := by
    refine D.compactSpace (K₁ := Subtype.val ⁻¹' (T '' {p : LoopModel | ‖p.1‖ < 1})ᶜ)
      (K₂ := Subtype.val ⁻¹' (G '' {q : BeltModel | ‖q.2‖ ≤ 1})) ?_ ?_ (fun x => ?_) fun y => ?_
    · rw [Subtype.isCompact_iff, image_preimage_eq_of_subset]
      · exact hlt.isClosed_compl.isCompact
      · refine fun z hz => ⟨⟨z, fun ⟨p, (hp : p.1 = 0), hpe⟩ => hz ⟨p, ?_, hpe⟩⟩, rfl⟩
        simp [hp]
    · rw [Subtype.isCompact_iff, image_preimage_eq_of_subset]
      · refine IsCompact.image ?_ hG.isLocalDiffeomorph.contMDiff.continuous
        rw [show {q : BeltModel | ‖q.2‖ ≤ 1} = univ ×ˢ closedBall 0 1 from by ext q; simp]
        exact isCompact_univ.prod (isCompact_closedBall _ _)
      · rintro _ ⟨q, -, rfl⟩
        exact ⟨G' q, rfl⟩
    · by_cases hx : x.1 ∈ T '' {p | ‖p.1‖ < 1}
      · obtain ⟨p, hp, hpx⟩ := hx
        refine Or.inr ⟨by rw [hDU]; exact ⟨p, hpx⟩, exchange p, ?_, ?_⟩
        · show ‖(exchange p).2‖ ≤ 1
          rw [hnorm]
          exact le_of_lt hp
        · rw [hDσ, hσ x ⟨p, hpx⟩, ← hpx, hρT]
      · exact Or.inl hx
    · obtain ⟨q, rfl⟩ := hout y
      by_cases hq : ‖q.2‖ ≤ 1
      · exact Or.inl ⟨q, hq, rfl⟩
      · have h0 : q.2 ≠ 0 := fun h0 => hq (by simp [h0])
        have hp := exchangeInv_fst_ne h0
        have hτ : D.τ (G' q) = ⟨T (exchangeInv q), hA _ hp⟩ := by
          have h := D.τ_σ _ (hDU' _ hp)
          rwa [hDσ, hσT _ hp, exchange_exchangeInv h0] at h
        refine Or.inr ⟨hV q h0, ?_⟩
        rw [hτ]
        rintro ⟨p, hp', hpe⟩
        refine hq (le_of_lt ?_)
        rw [← norm_exchangeInv_fst, ← hT.injective hpe]
        exact hp'
  obtain ⟨o, hol, hor⟩ := Manifold.OpenGluing.exists_orientation hD1
    (oX.restrictOpens A) (W.orientation.restrictOpens B) fun x hx => by
      rw [hDU] at hx
      rw [hDσ]
      exact (hσd x hx).2
  let h : X → D.Space :=
    extend (Subtype.val : A → X) D.inl fun _ => D.inr (Classical.arbitrary B)
  let F : BeltModel → D.Space := fun q => D.inr (G' q)
  have hh : ∀ x : A, h x = D.inl x := fun x => Subtype.val_injective.extend_apply _ _ x
  have hG'd : ∀ q, IsLocalDiffeomorphAt ((𝓡 2).prod (𝓡 2)) (𝓡∂ 4) ∞ G' q := fun q =>
    Manifold.isLocalDiffeomorphAt_of_comp_left Subtype.val_injective
      (Manifold.isLocalDiffeomorph_subtype_val B (G' q)) (hG.isLocalDiffeomorph q)
  have hF : IsBeltTube o F := ⟨fun q => IsLocalDiffeomorphAt.comp _ _ (hG'd q)
      (Manifold.OpenGluing.isLocalDiffeomorphAt_inr hD _),
    D.inr_injective.comp fun q q' e => hG.injective (congrArg Subtype.val e),
    fun q => Manifold.Orientation.PreservesAt.comp (hor _)
      (Manifold.Orientation.PreservesAt.of_comp_left (g := (Subtype.val : B → W.carrier))
        (W.orientation.restrictOpens_preserves B _) (hG.preserves q)
        ((Manifold.isLocalDiffeomorph_subtype_val (n := ∞) B _).mdifferentiableAt (by simp))
        ((hG'd q).mdifferentiableAt (by simp)))
      ((Manifold.OpenGluing.isLocalDiffeomorphAt_inr hD _).mdifferentiableAt (by simp))
      ((hG'd q).mdifferentiableAt (by simp))⟩
  refine ⟨D.Space, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, o, F, h, hT,
    hF, fun z hz => ?_, fun z hz => ?_, ?_, ?_, fun p hp => ?_⟩
  · exact Manifold.isLocalDiffeomorphAt_of_eventually_comp_eq
      (j := (Subtype.val : A → X)) (w := ⟨z, hz⟩)
      (Manifold.isLocalDiffeomorph_subtype_val A _)
      (Manifold.OpenGluing.isLocalDiffeomorphAt_inl hD _) (Eventually.of_forall hh)
  · refine Manifold.Orientation.PreservesAt.of_comp_right (j := (Subtype.val : A → X))
      (w := ⟨z, hz⟩) (oX.restrictOpens_preserves A _)
      (by rw [show h ∘ Subtype.val = D.inl from funext hh]; exact hol _) ?_
      ((Manifold.isLocalDiffeomorph_subtype_val (n := ∞) A _).mdifferentiableAt (by simp))
    exact (Manifold.isLocalDiffeomorphAt_of_eventually_comp_eq
      (j := (Subtype.val : A → X)) (w := ⟨z, hz⟩)
      (Manifold.isLocalDiffeomorph_subtype_val A _)
      (Manifold.OpenGluing.isLocalDiffeomorphAt_inl hD _)
      (Eventually.of_forall hh)).mdifferentiableAt (by simp)
  · intro x hx y hy hxy
    exact congrArg Subtype.val (D.inl_injective (a₁ := ⟨x, hx⟩) (a₂ := ⟨y, hy⟩)
      (by rw [← hh, ← hh]; exact hxy))
  · refine subset_antisymm ?_ fun w hw => ?_
    · rintro _ ⟨z, hz, rfl⟩ ⟨q, hq, hqe⟩
      have hq' : D.inr (G' q) = D.inl ⟨z, hz⟩ := hqe.trans (hh ⟨z, hz⟩)
      obtain ⟨hzU, hzq⟩ := D.inl_eq_inr_iff.1 hq'.symm
      rw [hDU] at hzU
      rw [hDσ] at hzq
      obtain ⟨p, hp, hpz⟩ := hU _ hzU
      have := congrArg Subtype.val hzq
      rw [hσ _ hzU, ← hpz, hρT] at this
      exact hp (norm_eq_zero.1 ((hnorm p).symm.trans (norm_eq_zero.2
        ((congrArg Prod.snd (hG.injective this)).trans hq))))
    · obtain ⟨x | y, rfl⟩ := D.surjective_proj w
      · exact ⟨x, x.2, hh x⟩
      · obtain ⟨q, rfl⟩ := hout y
        have h0 : q.2 ≠ 0 := fun h0 => hw ⟨q, h0, rfl⟩
        refine ⟨_, hA _ (exchangeInv_fst_ne h0), (hh ⟨_, hA _ (exchangeInv_fst_ne h0)⟩).trans ?_⟩
        rw [← D.inr_σ (hDU' _ (exchangeInv_fst_ne h0)), hDσ, hσT _ (exchangeInv_fst_ne h0),
          exchange_exchangeInv h0]
        rfl
  · refine (hh ⟨T p, hA p hp⟩).trans ?_
    rw [← D.inr_σ (hDU' _ hp), hDσ, hσT _ hp]

section Exchange

variable {X' : Type} [TopologicalSpace X'] [ChartedSpace (EuclideanHalfSpace 4) X']
  [IsManifold (𝓡∂ 4) ∞ X'] {oX' : Manifold.Orientation (𝓡∂ 4) X'} {T : LoopModel → X}
  {F : BeltModel → X'} {h : X → X'} (e : IsLoopExchange oX oX' T F h)

include e

/-- An exchange is continuous off the loop. -/
theorem IsLoopExchange.continuousOn : ContinuousOn h (loopCore T)ᶜ := fun x hx =>
  (e.isLocalDiffeomorphAt x hx).contMDiffAt.continuousAt.continuousWithinAt

/-- **An exchange keeps the oriented boundary.** -/
theorem IsLoopExchange.isBoundary [CompactSpace X] [T2Space X'] {Y : Type} [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
    {o : Manifold.Orientation (𝓡 3) Y} {j : Y → X} (hj : o.IsBoundary j oX) :
    o.IsBoundary (h ∘ j) oX' := by
  obtain ⟨hs, hemb, hr, hinj, hd, hor⟩ := hj
  have hy : ∀ y, j y ∉ loopCore T := fun y =>
    e.loopTube.notMem_core_of_boundary (hr ▸ mem_range_self y)
  have hh : ∀ y, IsLocalDiffeomorphAt (𝓡∂ 4) (𝓡∂ 4) ∞ h (j y) := fun y =>
    e.isLocalDiffeomorphAt _ (hy y)
  have hs' : ContMDiff (𝓡 3) (𝓡∂ 4) 1 (h ∘ j) := fun y =>
    ((hh y).contMDiffAt.of_le (by simp)).comp y (hs y)
  have hcomp : ∀ y v, mfderiv (𝓡 3) (𝓡∂ 4) (h ∘ j) y v =
      mfderiv (𝓡∂ 4) (𝓡∂ 4) h (j y) (mfderiv (𝓡 3) (𝓡∂ 4) j y v) := fun y v => by
    rw [mfderiv_comp y ((hh y).mdifferentiableAt (by simp))
      ((hs y).mdifferentiableAt one_ne_zero)]
    rfl
  have : CompactSpace Y := by
    have hc : IsCompact (range j) := by
      rw [hr]
      exact (ModelWithCorners.isClosed_boundary (I := 𝓡∂ 4) (M := X) (n := ∞) (by simp)).isCompact
    have := isCompact_iff_compactSpace.1 hc
    exact hemb.toHomeomorph.symm.compactSpace
  refine ⟨hs', (hs'.continuous.isClosedEmbedding fun y y' hyy => hemb.injective
      (e.injOn (hy y) (hy y') hyy)).isEmbedding, by rw [range_comp, hr, e.image_boundary],
    fun y v w hvw => ?_, hd, fun y b c hc0 hci => ?_⟩
  · rw [hcomp, hcomp] at hvw
    exact hinj y (((hh y).mfderivToContinuousLinearEquiv (by simp)).injective hvw)
  obtain ⟨A, hA, hAo⟩ := e.preservesAt _ (hy y)
  set c₀ : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 4)))) ℝ (TangentSpace (𝓡∂ 4) (j y)) :=
    c.map A.symm with hc₀
  have hout : Manifold.IsOutwardPointing (𝓡∂ 4) (j y) (c₀ (Fin.cast hd 0)) := by
    have hb : (𝓡∂ 4).IsBoundaryPoint (j y) := by
      have : j y ∈ (𝓡∂ 4).boundary X := hr ▸ mem_range_self y
      exact this
    have hG := (hh y).localInverse_isLocalDiffeomorphAt
    have hGj : (hh y).localInverse (h (j y)) = j y :=
      (hh y).localInverse_left_inv (hh y).localInverse_mem_target
    have key : c₀ (Fin.cast hd 0) =
        mfderiv (𝓡∂ 4) (𝓡∂ 4) (hh y).localInverse (h (j y)) (c (Fin.cast hd 0)) := by
      obtain ⟨v, hv⟩ := A.surjective (c (Fin.cast hd 0))
      have h1 : mfderiv (𝓡∂ 4) (𝓡∂ 4) ((hh y).localInverse ∘ h) (j y) v = v := by
        rw [Filter.EventuallyEq.mfderiv_eq (hh y).localInverse_eventuallyEq_left, mfderiv_id]
        rfl
      rw [mfderiv_comp (j y) (hG.mdifferentiableAt (by simp))
        ((hh y).mdifferentiableAt (by simp))] at h1
      rw [hc₀, Basis.map_apply, ← hv, LinearEquiv.symm_apply_apply, hA v]
      exact h1.symm
    rw [key]
    have := hc0.map_mfderiv (hG.mdifferentiableAt (by simp))
      (hG.mfderivToContinuousLinearEquiv (by simp)).bijective (hGj.symm ▸ hb)
    exact (congrArg (fun p => Manifold.IsOutwardPointing (𝓡∂ 4) p _) hGj).mp this
  refine (hor y b c₀ hout fun i => ?_).trans ?_
  · refine A.injective ?_
    rw [hc₀, Basis.map_apply, LinearEquiv.apply_symm_apply, hA]
    exact (hci i).trans (hcomp y (b i))
  · have hco : c.orientation =
        _root_.Orientation.map (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 4)))) A c₀.orientation := by
      rw [← Basis.orientation_map, hc₀]
      congr 1
      refine Basis.eq_of_apply_eq fun i => ?_
      simp
    have hA' : _root_.Orientation.map (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 4)))) A
        (oX.toFun (j y)) = oX'.toFun (h (j y)) :=
      (congrArg (fun f => f (_root_.Orientation.map _ A (oX.toFun (j y))))
        (show _root_.Orientation.reindex ℝ (TangentSpace (𝓡∂ 4) (h (j y)))
            (finCongr rfl : Fin (finrank ℝ (EuclideanSpace ℝ (Fin 4))) ≃ _) = Equiv.refl _ by
          rw [finCongr_refl, _root_.Orientation.reindex_refl])).symm.trans hAo
    show c₀.orientation = oX.toFun (j y) ↔ c.orientation = oX'.toFun (h (j y))
    rw [hco, ← hA']
    exact (_root_.Orientation.map _ A).injective.eq_iff.symm

/-- **An exchange keeps connectedness.** -/
theorem IsLoopExchange.connectedSpace [T2Space X] [ConnectedSpace X] : ConnectedSpace X' := by
  let s₀ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := ⟨EuclideanSpace.single 0 1, by simp⟩
  have hC : IsOpen (loopCore T)ᶜ := e.loopTube.isClosed_core.isOpen_compl
  have hFP : IsPreconnected (range F) := by
    have : ConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
      Subtype.connectedSpace (isConnected_sphere
        (Module.one_lt_rank_of_one_lt_finrank (by rw [finrank_euclideanSpace_fin]; norm_num)) 0
        zero_le_one)
    exact isPreconnected_range e.beltTube.isLocalDiffeomorph.contMDiff.continuous
  have key : ∀ O : Set X', IsClopen O → range F ⊆ O → O = univ := by
    intro O hO hPO
    have hTO : ∀ w ∈ range T, w ∉ loopCore T → h w ∈ O := by
      rintro _ ⟨p, rfl⟩ hw
      rw [e.map_tube p fun hp => hw ⟨p, hp, rfl⟩]
      exact hPO (mem_range_self _)
    have hcl : IsClopen ((loopCore T)ᶜ ∩ h ⁻¹' O ∪ range T) := by
      refine ⟨⟨?_⟩, (e.continuousOn.isOpen_inter_preimage hC hO.2).union
        e.loopTube.isOpenEmbedding.isOpen_range⟩
      convert e.continuousOn.isOpen_inter_preimage hC hO.1.isOpen_compl using 1
      ext w
      simp only [compl_union, mem_inter_iff, mem_compl_iff, mem_preimage, not_and]
      exact ⟨fun ⟨h1, h2⟩ => have hw : w ∉ loopCore T := fun hw => h2 (image_subset_range _ _ hw)
          ⟨hw, h1 hw⟩, fun ⟨h1, h2⟩ => ⟨fun _ => h2, fun h3 => h2 (hTO w h3 h1)⟩⟩
    rcases isClopen_iff.1 hcl with h0 | h1
    · exact absurd h0 (nonempty_iff_ne_empty.1 ⟨T (0, 1), Or.inr (mem_range_self _)⟩)
    · refine eq_univ_of_forall fun y => ?_
      by_cases hy : y ∈ beltCore F
      · exact hPO (image_subset_range _ _ hy)
      obtain ⟨w, hw, rfl⟩ := e.image_eq.symm.subset hy
      rcases h1.symm.subset (mem_univ w) with h2 | h2
      exacts [h2.2, hTO w h2 hw]
  have : Nonempty X' := ⟨F (s₀, 0)⟩
  refine { toPreconnectedSpace := preconnectedSpace_iff_clopen.2 fun O hO => ?_,
           toNonempty := inferInstance }
  by_cases hs : F (s₀, 0) ∈ O
  · exact Or.inr (key O hO (hFP.subset_isClopen hO ⟨_, mem_range_self _, hs⟩))
  · exact Or.inl (compl_univ_iff.1
      (key Oᶜ hO.compl (hFP.subset_isClopen hO.compl ⟨_, mem_range_self _, hs⟩)))

end Exchange

end FurtherProofs.DInvariant.FloerAnalysis.LoopSurgery
