/-
The vertical lifts of a plane diagram are its framed links with the blackboard framing.
-/
import Canon.Diagram.Blackboard
import Canon.Lemmas.Diagram.BlackboardWitness
import Canon.Lemmas.Links2.Proofs.PlaneDiagram.Basic
import Canon.Lemmas.Skein.ChebyshevFrobenius.CrossDescent
import Canon.Other.Proofs.Lemmas.Knot.PlaneLifts

/-!
# Vertical lifts and the blackboard framing

The proofs lift a plane diagram to a link of vertical bands in `ℝ² × ℝ`
(`Canon.PlaneDiagram.verticalLift`): its curves get heights that put the upper branch higher at each
crossing.  The official notion `Diagram.PlaneDiagram.IsBlackboardProjectionOf` says which framed
links of `ℝ³` a plane diagram presents: those over the diagram that are framed by a horizontal
normal field.  The two notions agree up to isotopy, for any diagram and any heights.

## Main definitions and results

* `Published2.Links.PlaneDiagram.isHeight_iff`: the heights over a diagram are the third coordinates
  of the links over it.
* `Published2.Links.PlaneDiagram.annuli`: a framed link of `ℝ³` as a link of annuli in `ℝ² × ℝ`.
* `Published2.Links.PlaneDiagram.exists_annuli_eq_verticalLift`: every vertical lift is a framed
  link of `ℝ³`, isotopic to the framed links that the diagram presents.
-/

noncomputable section

open scoped ContDiff Manifold Real
open Skein.KCF (spaceSplit)

namespace Published2.Links.PlaneDiagram

variable {n : ℕ} {D : Diagram.PlaneDiagram n}

/-- The heights over a plane diagram are the third coordinates of the links over it. -/
theorem isHeight_iff {z : Fin n → ℝ → ℝ} : (toPeriodOne D).IsHeight z ↔
    ∃ L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n,
      D.IsProjectionOf L ∧ ∀ i t, L i (2 * π * t) 2 = z i t := by
  have hp : ∀ t : ℝ, (2 * π)⁻¹ * (2 * π * t) = t := inv_mul_cancel_left₀ (by positivity)
  have hq : ∀ t : ℝ, 2 * π * ((2 * π)⁻¹ * t) = t := mul_inv_cancel_left₀ (by positivity)
  constructor
  · intro hz
    have hD : ∀ i t, (toPeriodOne D).curve i ((2 * π)⁻¹ * t) = planeCoord (D i t) := fun i t => by
      change planeCoord (D i (2 * π * ((2 * π)⁻¹ * t))) = _
      rw [hq]
    have hO : ∀ i t, (toPeriodOne D).IsOver i ((2 * π)⁻¹ * t) ↔ D.IsOver i t := fun i t => by
      change D.IsOver i (2 * π * ((2 * π)⁻¹ * t)) ↔ _
      rw [hq]
    let γ : Fin n → ℝ → EuclideanSpace ℝ (Fin 3) := fun i t =>
      spaceSplit.symm (planeCoord (D i t), z i ((2 * π)⁻¹ * t))
    have hv : ∀ i t, planeCoord.symm (spaceSplit (γ i t)).1 = D i t := fun i t => by
      rw [spaceSplit.apply_symm_apply, planeCoord.symm_apply_apply]
    have hγ : ∀ i, ContDiff ℝ ∞ (γ i) := fun i => spaceSplit.symm.contDiff.comp
      ((planeCoord.contDiff.comp (D.contDiff i)).prodMk
        ((hz.smooth i).comp (contDiff_const.mul contDiff_id)))
    refine ⟨.ofContDiff γ hγ (fun i t => ?_) (fun i t h => ?_) fun i j s t h => ?_,
      ⟨fun i t => (hv i t).symm, fun i j s t h hne => ?_⟩, fun i t => ?_⟩
    · simp only [γ, D.periodic i t, mul_add, inv_mul_cancel₀ (by positivity : (2 * π) ≠ 0),
        hz.periodic i _]
    · refine D.deriv_ne_zero i t ?_
      have h' := (planeCoord.symm.toContinuousLinearMap.comp ((ContinuousLinearMap.fst ℝ _ _).comp
        spaceSplit.toContinuousLinearMap)).hasFDerivAt.comp_hasDerivAt t
          ((hγ i).differentiable (by simp) t).hasDerivAt
      rw [h, map_zero] at h'
      exact (h'.congr_of_eventuallyEq (.of_forall fun u => (hv i u).symm)).deriv
    · have h' := spaceSplit.symm.injective h
      by_contra hne
      exact hz.ne (i, (2 * π)⁻¹ * s) (j, (2 * π)⁻¹ * t)
        ((hD i s).trans ((congrArg Prod.fst h').trans (hD j t).symm))
        (fun h'' => hne (sameParam_inv_iff.1 h'')) (congrArg Prod.snd h')
    · exact (hO i s).symm.trans (hz.over (i, (2 * π)⁻¹ * s) (j, (2 * π)⁻¹ * t)
        ((hD i s).trans ((congrArg planeCoord h).trans (hD j t).symm))
        fun h'' => hne (sameParam_inv_iff.1 h''))
    · change z i ((2 * π)⁻¹ * (2 * π * t)) = _
      rw [hp]
  · rintro ⟨L, hL, hz⟩
    obtain rfl : (fun i t => L i (2 * π * t) 2) = z := funext fun i => funext (hz i)
    refine ⟨fun i => ?_, fun i t => ?_, fun p q h hne h' => hne (sameParam_iff.2 (L.injective ?_)),
      fun p q h hne => hL.2 _ _ _ _ (planeCoord.injective h) fun h' => hne (sameParam_iff.2 h')⟩
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.comp
        ((L.contDiff i).comp (contDiff_const.mul contDiff_id))
    · simp only [mul_add, mul_one, L.periodic i _]
    · have h₂ := congrArg planeCoord ((hL.1 p.1 _).symm.trans
        ((planeCoord.injective h).trans (hL.1 q.1 _)))
      ext k
      fin_cases k
      exacts [congrArg Prod.fst h₂, congrArg Prod.snd h₂, h']

/-- An official framed link of `ℝ³`, read with period one in `ℝ² × ℝ`, as a link of annuli of the
proofs. -/
def annuli (K : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) n) :
    Canon.BandLink 𝓘(ℝ, (ℝ × ℝ) × ℝ) ((ℝ × ℝ) × ℝ) where
  numComponents := n
  band i t := ⟨spaceSplit (K.toFun i (2 * π * t)), spaceSplit (K.framing i (2 * π * t))⟩
  isBandFamily := by
    refine ⟨fun i => ?_, fun i => .inl fun t => ?_, fun i j s t h => ?_, fun i t => ?_⟩
    · exact (contMDiff_tangentBundleModelSpaceHomeomorph_symm
        (I := 𝓘(ℝ, (ℝ × ℝ) × ℝ)) (n := ∞)).comp (contMDiff_iff_contDiff.2
          ((spaceSplit.contDiff.comp ((K.toLink.contDiff i).comp
            (contDiff_const.mul contDiff_id))).prodMk (spaceSplit.contDiff.comp
              ((K.contDiff_framing i).comp (contDiff_const.mul contDiff_id)))) :
            ContMDiff 𝓘(ℝ) 𝓘(ℝ, ((ℝ × ℝ) × ℝ) × ((ℝ × ℝ) × ℝ)) ∞ _)
    · have ht : 2 * π * (t + 1) = 2 * π * t + 2 * π := by ring
      rw [ht]
      exact Bundle.TotalSpace.ext (congrArg spaceSplit (K.toLink.periodic i _))
        (heq_of_eq (congrArg spaceSplit (K.periodic_framing i _)))
    · exact sameParam_iff.2 (K.toLink.injective (spaceSplit.injective h))
    · have e : (Canon.curveVelocity 𝓘(ℝ, (ℝ × ℝ) × ℝ)
          (fun u => spaceSplit (K.toFun i (2 * π * u))) t : (ℝ × ℝ) × ℝ) =
          spaceSplit ((2 * π) • deriv (K.toFun i) (2 * π * t)) := by
        rw [Canon.curveVelocity, mfderiv_eq_fderiv]
        refine (fderiv_apply_one_eq_deriv (𝕜 := ℝ)
          (f := fun u => spaceSplit (K.toFun i (2 * π * u))) (x := t)).trans ?_
        rw [← deriv_comp_mul_left (2 * π) (K.toFun i) t]
        exact deriv_equiv_comp spaceSplit _ t
      change LinearIndependent ℝ (M := (ℝ × ℝ) × ℝ) ![Canon.curveVelocity 𝓘(ℝ, (ℝ × ℝ) × ℝ)
        (fun u => spaceSplit (K.toFun i (2 * π * u))) t, spaceSplit (K.framing i (2 * π * t))]
      rw [e]
      refine (LinearIndependent.pair_iff' (K := ℝ) (V := (ℝ × ℝ) × ℝ) (spaceSplit.map_ne_zero_iff.2
        (smul_ne_zero (by positivity) (K.toLink.deriv_ne_zero i _)))).2 fun a h => ?_
      rw [← map_smul, smul_smul] at h
      exact K.not_tangent i _ _ (spaceSplit.injective h).symm

/-- **Vertical lifts have the blackboard framing**: for every plane diagram and all heights over it,
the vertical lift is a framed link of `ℝ³`, and this framed link is isotopic to those whose official
picture is the diagram with its blackboard framing; there is one such framed link with the same
curves. -/
theorem exists_annuli_eq_verticalLift {z : Fin n → ℝ → ℝ} (hz : (toPeriodOne D).IsHeight z) :
    ∃ K : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) n,
      annuli K = (toPeriodOne D).verticalLift hz ∧
      (∃ K' : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) n,
        K'.toLink = K.toLink ∧ D.IsBlackboardProjectionOf K') ∧
      ∀ K' : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) n,
        D.IsBlackboardProjectionOf K' → K.IsotopicB K' := by
  obtain ⟨L, hL, h⟩ := isHeight_iff.1 hz
  refine ⟨.blackboard L Diagram.vertical hL.vertical_ne_smul_deriv, ?_,
    ⟨Diagram.horizontalFramed L hL.deriv_horizontal, rfl, hL, fun i t =>
      ⟨rfl, Diagram.inner_leftNormal_self _⟩⟩, fun K' hK' =>
      hL.blackboard_isotopic_horizontalFramed.trans ((hL.horizontalFramed_isotopic hK'.1).trans
        (hK'.1.isotopic_horizontalFramed hK'.2).symm)⟩
  refine (Canon.BandLink.mk.injEq ..).mpr ⟨rfl, heq_of_eq (funext fun i => funext fun t => ?_)⟩
  refine Bundle.TotalSpace.ext (Prod.ext (congrArg planeCoord (hL.1 i (2 * π * t))).symm (h i t))
    (heq_of_eq ?_)
  change ((Diagram.vertical 0, Diagram.vertical 1), Diagram.vertical 2) = ((0, 0), 1)
  simp [Diagram.vertical]

end Published2.Links.PlaneDiagram
