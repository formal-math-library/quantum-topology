/-
A flat Whitney disc in a spin open set with cyclic fundamental group.
-/
import Canon.Lemmas.Bordism.Covering.Charts
import Canon.Lemmas.FiniteGauge.BaseChange
import Canon.Lemmas.FurtherProofs.CyclicFour.Proofs.DualSphere
import Canon.Lemmas.FurtherProofs.CyclicFour.Proofs.ExteriorCover
import Canon.Lemmas.FurtherProofs.CyclicFour.Proofs.FlatDisc

/-!
# A flat Whitney disc over a cyclic group

Let an open set with a simply connected quotient covering with cyclic group lie in a spin open set
of a closed four-manifold and meet a generic immersed Whitney disc off the two sheets.  The part of
the disc beyond a small ball along its frontier can be exchanged for a flat disc in the exterior of
the ball, with the same tube over its circle.

## Main results

* `FurtherProofs.CyclicFour.exists_flatWhitneyDisc`: the flat disc.
-/

open Set Function Filter Topology Metric Module Manifold
open Canon HandleCalculus.Wall SimplyConnectedFour
open OpenPartialHomeomorph (univUnitBall)
open DiscEmbedding (contMDiff_pushoff)
open scoped Manifold ContDiff
open private modelDisc_mem_closedWedge from
  Canon.Lemmas.SimplyConnectedFour.Proofs.Whitney.Transfer

noncomputable section

namespace FurtherProofs.CyclicFour

/-- The two-sphere. -/
private abbrev S2 : Type := sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

/-- The plane. -/
private abbrev P₂ : Type := EuclideanSpace ℝ (Fin 2)

attribute [local instance] Manifold.fact_finrank_euclideanSpace_succ

variable {X : ClosedFour} {S O : Set X.carrier} {F G : SphereModel → X.carrier}
  {Φ : ℂ × ℂ → X.carrier} {U N : Set (ℂ × ℂ)}

/-- The covering of a subset of a piece. -/
private theorem exists_cover_subset {K : Set X.carrier} (hKS : K ⊆ S) {E Γ : Type*}
    [TopologicalSpace E] [Group Γ] [MulAction Γ E] {q : E → ↥S} (hq : IsQuotientCoveringMap q Γ) :
    ∃ (_ : MulAction Γ ↥(q ⁻¹' (Subtype.val ⁻¹' K : Set ↥S)))
      (p : ↥(q ⁻¹' (Subtype.val ⁻¹' K : Set ↥S)) → ↥K), IsQuotientCoveringMap p Γ ∧
      (∀ (x : Γ) e, ((x • e : ↥(q ⁻¹' (Subtype.val ⁻¹' K : Set ↥S))) : E) = x • (e : E)) ∧
      ∀ e : ↥(q ⁻¹' (Subtype.val ⁻¹' K : Set ↥S)), (q e : X.carrier) = p e := by
  let s : Set ↥S := Subtype.val ⁻¹' K
  let _ := hq.mulActionPreimage s
  let φ : ↥s ≃ₜ ↥K :=
    { toFun := fun x => ⟨x.1, x.2⟩
      invFun := fun y => ⟨⟨y, hKS y.2⟩, y.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  exact ⟨hq.mulActionPreimage s, φ ∘ s.restrictPreimage q,
    (hq.restrictPreimage s).homeomorph_comp φ, fun _ _ => rfl, fun _ => rfl⟩

/-- **A flat Whitney disc.** -/
theorem exists_flatWhitneyDisc (hS : IsOpen S) (hSO : S ⊆ O)
    {u : singularHomology 1 ↥(framesOn X.orientation O) →+ ZMod 2} (hu : IsTurnOdd u)
    (hΦ : IsGenericModel S F G Φ U N) (hUO : MapsTo Φ U O) (hnull : IsContracted S Φ U)
    {E Γ : Type*} [TopologicalSpace E] [SimplyConnectedSpace E] [Group Γ] [IsCyclic Γ]
    [MulAction Γ E] {q : E → ↥S} (hq : IsQuotientCoveringMap q Γ) :
    ∃ (δ r c : ℝ) (e : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 × EuclideanSpace ℝ (Fin 2) →
        X.carrier),
      IsSmallSize (fun _ : Unit => Φ) (fun _ => U) (fun _ => N) δ r ∧ 0 < c ∧ Continuous e ∧
      Injective e ∧ (∀ p, e p ∈ exterior S (fun _ : Unit => Φ) δ) ∧
      ∀ p : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 × EuclideanSpace ℝ (Fin 2),
        ‖(p.1 : EuclideanSpace ℝ (Fin 2))‖ = 1 →
          e p = Φ (beyondTube δ r (p.1, c • univUnitBall p.2)) := by
  classical
  have hΦ' := hΦ.toIsFullModel
  have hdisj : Pairwise (Disjoint on fun _ : Unit => Φ '' U) :=
    fun i j h => (h (Subsingleton.elim i j)).elim
  have : PathConnectedSpace ↥S := hq.surjective.pathConnectedSpace hq.continuous
  -- the covering as a manifold
  set P : E → X.carrier := fun e => (q e : X.carrier) with hPdef
  have hloc : IsLocalHomeomorph P :=
    hS.isOpenEmbedding_subtypeVal.isLocalHomeomorph.comp hq.isCoveringMap.isLocalHomeomorph
  let _ : ChartedSpace (EuclideanHalfSpace 4) E := hloc.pullbackChartedSpace
  have := hloc.isManifold_pullbackChartedSpace (𝓡∂ 4) ∞
  have hP : IsLocalDiffeomorph (𝓡∂ 4) (𝓡∂ 4) ∞ P :=
    hloc.isLocalDiffeomorph_pullbackChartedSpace (𝓡∂ 4) ∞
  have : T2Space E := ⟨fun a b hab => if he : q a = q b
    then hq.isCoveringMap.isSeparatedMap a b he hab else separated_by_continuous hq.continuous he⟩
  have hP1 : ContMDiff (𝓡∂ 4) (𝓡∂ 4) 1 P := hP.contMDiff.of_le (by simp)
  have hPb : ∀ e, Bijective (mfderiv (𝓡∂ 4) (𝓡∂ 4) P e) := fun e =>
    ((hP e).mfderivToContinuousLinearEquiv (by simp)).bijective
  obtain ⟨fl, g, C, hC, hCS, hfl, hPf, hgC, hgd, hfg, hgg, hμ⟩ :=
    exists_dualSphere hS hSO hu hΦ hUO hnull hq hP (X.orientation.comap P hP1 hPb)
  -- the exterior of a small ball, as a manifold
  obtain ⟨δ, ⟨r, hr⟩, hmiss⟩ := ((eventually_exists_isSmallSize (fun _ : Unit => hΦ') hdisj).and
    (eventually_disjoint_closedWedge (fun _ : Unit => hΦ') hC hCS)).exists
  replace hmiss := hmiss ()
  set K := exterior S (fun _ : Unit => Φ) δ with hKdef
  obtain ⟨_, _, hval, hbij, hbd, hlift⟩ := exists_manifold_exterior hS hΦ'
    (hr.closedWedge_subset ()) hr.pos.le hr.lt_one
  have hval1 : ContMDiff (𝓡∂ 4) (𝓡∂ 4) 1 (Subtype.val : ↥K → X.carrier) := hval.of_le (by simp)
  obtain ⟨T, hTgen, hTN, hT⟩ := hr.exists_thickenedDisc (fun _ : Unit => hΦ) hval hbij hbd hlift ()
  have hgK : ∀ p, P (g.toFun p) ∈ K := fun p => ⟨hCS (hgC p), fun h => by
    obtain ⟨_, hl⟩ := mem_iUnion.1 h
    exact disjoint_left.1 hmiss (hgC p) (image_mono (wedge_subset_closedWedge δ) hl)⟩
  -- its covering
  obtain ⟨_, p, hp, hsmul, hqp⟩ := exists_cover_subset (K := K) sdiff_subset hq
  have : SimplyConnectedSpace ↥(q ⁻¹' (Subtype.val ⁻¹' K : Set ↥S)) :=
    isSimplyConnected_preimage_exterior hq.isCoveringMap
      hq.surjective hΦ' (hr.closedWedge_subset ()) hr.pos.le hr.lt_one
  -- the lifts of the disc and of the sphere to it
  have hR : 0 < beyondRadius δ 0 := beyondRadius_pos hr.pos hr.lt_one 0
  have hTP : ∀ w, (T (univUnitBall w, 0) : X.carrier) =
      modelDisc Φ (beyondRadius δ 0 • univUnitBall w) := fun w => by
    have hw := (univUnitBall (E := P₂)).map_source (mem_univ w)
    rw [hT (univUnitBall w, 0) (mem_closedBall_zero_iff.1 (ball_subset_closedBall hw)),
      beyondTube_zero, modelDisc, map_smul]
  let fl' : P₂ → ↥(q ⁻¹' (Subtype.val ⁻¹' K : Set ↥S)) := fun w =>
    ⟨fl (beyondRadius δ 0 • univUnitBall w), by
      show P _ ∈ K
      rw [show P _ = _ from hPf _, ← hTP]
      exact (T _).2⟩
  let gl : S2 × P₂ → ↥(q ⁻¹' (Subtype.val ⁻¹' K : Set ↥S)) := fun a => ⟨g.toFun a, hgK a⟩
  have hPG : ∀ (x : Γ) e, P (x • e) = P e := fun x e =>
    congrArg Subtype.val (hq.apply_eq_iff_mem_orbit.2 ⟨x, rfl⟩)
  have horb : ∀ a b : E, P a = P b → ∃ x : Γ, x • a = b := fun a b h =>
    hq.apply_eq_iff_mem_orbit.1 (Subtype.ext h.symm)
  have := hq.toContinuousConstSMul
  have hPs : IsLocalDiffeomorph (𝓡∂ 4) (𝓡∂ 4) 1 P :=
    hloc.isLocalDiffeomorph_pullbackChartedSpace (𝓡∂ 4) 1
  have hfs : ∀ x : Γ, ContMDiff (𝓡 2) (𝓡∂ 4) 1 fun a => x • fl a := fun x =>
    (hPs.contMDiff_comp_iff_left (f := fun a => x • fl a) (hfl.const_smul x)).1 (by
      rw [show (P ∘ fun a => x • fl a) = modelDisc Φ from
        funext fun a => (hPG x _).trans (hPf a)]
      exact (modelDisc_properties hΦ').1)
  have hcs : ∀ x : Γ, ContMDiff (𝓡 2) (𝓡∂ 4) 1 fun a => x • g.core a := fun x =>
    (hPs.contMDiff_comp_iff_left (f := fun a => x • g.core a)
      ((contMDiff_pushoff g 0).continuous.const_smul x)).1 (by
      rw [show (P ∘ fun a => x • g.core a) = P ∘ g.core from funext fun a => hPG x _]
      exact hP1.comp ((contMDiff_pushoff g 0).of_le (by simp)))
  have hgs : ContMDiff ((𝓡 2).prod (𝓡 2)) (𝓡∂ 4) ∞ (P ∘ g.toFun) := hP.contMDiff.comp g.contMDiff
  have hgp : P ∘ g.toFun = Subtype.val ∘ fun a => p (gl a) := funext fun a => hqp (gl a)
  have hint : ∀ a, p (gl a) ∈ (𝓡∂ 4).interior ↥K := fun a =>
    ((𝓡∂ 4).isInteriorPoint_iff_not_isBoundaryPoint _).2 fun h => by
      obtain ⟨_, hl⟩ := mem_iUnion.1 ((hbd _).1 h)
      rw [← hqp] at hl
      exact disjoint_left.1 hmiss (hgC a) (image_mono sdiff_subset hl)
  have hout : ∀ w, beyondRadius δ 0 ≤ ‖w‖ → ∀ a, P (fl w) ≠ P (g.toFun a) := fun w hw a he =>
    disjoint_left.1 hmiss (hgC a) (by
      rw [show (q (g.toFun a) : X.carrier) = modelDisc Φ w from he.symm.trans (hPf w)]
      exact modelDisc_mem_closedWedge hr.pos Φ hw)
  have := (𝓡∂ 4).secondCountableTopology
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace 4) X.carrier
  obtain ⟨e, ρ, he, hei, hρ, hρi, hρ0, heT⟩ := exists_flatDisc_piece hp X.orientation hval1 hbij hP1
    hPb Subtype.val_injective Subtype.val_injective hsmul hPG horb hqp hTgen hTN (gl := gl) (g := g)
    (g.contMDiff.continuous.subtype_mk _) (fun _ => rfl) (fun a => hlift (hgp ▸ hgs a)) hint hgd
    (fl := fl) (fl' := fl') ((hfl.comp ((continuous_const_smul _).comp
      (OpenPartialHomeomorph.contDiff_univUnitBall (n := 0)).continuous)).subtype_mk _) hR
    (fun _ => rfl) (fun w => Subtype.ext ((hqp _).symm.trans ((hPf _).trans (hTP w).symm)))
    hout (fun x => (hfs x).mdifferentiable one_ne_zero)
    (fun x => (hcs x).mdifferentiable one_ne_zero) hfg hgg hμ
  obtain ⟨c, s, hc, hs, hsi, hρs⟩ := exists_comp_eq_univUnitBall hρ hρi hρ0
  refine ⟨δ, r, c, fun p => e (p.1, s p.2), hr, hc, ?_, ?_, fun p => (e _).2, fun p hp => ?_⟩
  · exact continuous_subtype_val.comp (he.comp (continuous_fst.prodMk (hs.comp continuous_snd)))
  · exact Subtype.val_injective.comp (hei.comp (injective_id.prodMap hsi))
  · show (e (p.1, s p.2) : X.carrier) = _
    rw [heT _ _ hp, hT (_, ρ (s p.2)) hp.le, hρs]

end FurtherProofs.CyclicFour
