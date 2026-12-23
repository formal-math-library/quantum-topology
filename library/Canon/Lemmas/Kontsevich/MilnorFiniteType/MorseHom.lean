/-
The holonomy homomorphism of the group of a Morse string link, normalised on the top meridians.
-/
import Canon.Lemmas.Kontsevich.Milnor.FormBound
import Canon.Lemmas.Kontsevich.Milnor.HolonomyExists
import Canon.Lemmas.Kontsevich.Milnor.MilnorSide
import Canon.Lemmas.Kontsevich.Milnor.StringPictureExists
import Canon.Lemmas.Kontsevich.Milnor.WirtingerKZExists

/-!
# Holonomy homomorphisms of Morse string links

The flat connection of a solution of the Wirtinger–KZ system of a Morse string link gives a
homomorphism from the group of the string link to the units of the completed free algebra.  In
the top face the connection only knows the end points `p l`, so the values on the meridians are
the same for all Morse string links over the same end points.

## Main results

* `Kontsevich.Milnor.StringPicture.IsHolonomy.hol_meridianLoop_eq`: the holonomies of the
  meridian loops of two string links over the same end points agree.
* `Kontsevich.Milnor.exists_holonomyHom_of_isMorse`: the homomorphisms, with common values on
  the meridians, whose linear terms on the meridians of both faces are the variables.
-/

open Set unitInterval GradedCompletion FreeAlgebra TangleB

noncomputable section

namespace Kontsevich

namespace Milnor

variable {m : ℕ} {p : Fin m → ℝ}

namespace StringPicture

namespace IsHolonomy

variable {M M' : StringPicture m} {Θ : Fin M.c → ℝ → List (Fin m) → ℂ}
  {Θ' : Fin M'.c → ℝ → List (Fin m) → ℂ} {T T' : TangleB m 0} {ι ι' : Type*}
  {c : Topology.LocalPrimitives ι ↥T.complement
    (GradedCompletion (gradedPart ℂ (Fin m)))ˣ}
  {c' : Topology.LocalPrimitives ι' ↥T'.complement
    (GradedCompletion (gradedPart ℂ (Fin m)))ˣ}

/-- Along the segments in the top faces of two string links over the same end points that have
the same horizontal positions the holonomies agree. -/
theorem seriesCoeff_hol_top_eq (hc : M.IsHolonomy T p Θ c) (hc' : M'.IsHolonomy T' p Θ' c')
    (hT : T.IsStringLink p) {a b a' b' u u' : ℝ} (hu : u = a) (hu' : u' = a')
    (h : ∀ t : I, segPoint (a, b, T.height) (a', b', T.height) t ∈ T.complement)
    (h' : ∀ t : I, segPoint (u, b, T'.height) (u', b', T'.height) t ∈ T'.complement) :
    seriesCoeff (c.hol (segPath _ _ h) : GradedCompletion (gradedPart ℂ (Fin m))) =
      seriesCoeff (c'.hol (segPath _ _ h') : GradedCompletion (gradedPart ℂ (Fin m))) := by
  subst hu hu'
  obtain ⟨G, hG, hG1⟩ := hc.top _ _ h rfl rfl
  obtain ⟨G', hG', hG1'⟩ := hc'.top _ _ h' rfl rfl
  rw [faceRate_congr p wordGen (x := (u, b, T'.height)) (x' := (u, b, T.height))
    (y := (u', b', T'.height)) (y' := (u', b', T.height)) rfl rfl rfl rfl] at hG'
  funext w
  have e1 := hG1 w
  have e2 := hG1' w
  have key := IsWordTransport.agreeTo_faceRate (n := w.length)
    (fun l s hs => hT.planePhase_ne_zero_of_mem_complement_face l
      (h ⟨s, hs⟩) (Or.inr (segPoint_height rfl rfl s))) hG hG'
    (fun l => by simp [wordGen]) (fun _ _ _ => rfl)
  change wordCoeff ℂ w _ = wordCoeff ℂ w _
  rw [← e1, ← e2]
  exact key.low w le_rfl

/-- The holonomies of the meridian loops of two string links over the same end points agree. -/
theorem hol_meridianLoop_eq (hc : M.IsHolonomy T p Θ c) (hc' : M'.IsHolonomy T' p Θ' c')
    (hT : T.IsStringLink p) (hT' : T'.IsStringLink p) (j : Fin m) :
    c.hol (hT.meridianLoop j) = c'.hol (hT'.meridianLoop j) := by
  have hw : T.width = T'.width := hT.1.trans hT'.1.symm
  obtain ⟨h₁, h₂, h₃, h₄, h₅, e⟩ := hT.exists_meridianLoop_eq j
  obtain ⟨h₁', h₂', h₃', h₄', h₅', e'⟩ := hT'.exists_meridianLoop_eq j
  refine Units.ext (seriesCoeff_injective ?_)
  rw [e, e']
  refine ((seriesCoeff_hol_trans₅ _ _ _ _ _).trans ?_).trans (seriesCoeff_hol_trans₅ _ _ _ _ _).symm
  have hw2 : T'.width / 2 = T.width / 2 := by rw [hw]
  refine congrArg₂ wordMul (hc.seriesCoeff_hol_top_eq hc' hT hw2 rfl h₁ h₁')
    (congrArg₂ wordMul (hc.seriesCoeff_hol_top_eq hc' hT rfl rfl h₂ h₂')
      (congrArg₂ wordMul (hc.seriesCoeff_hol_top_eq hc' hT rfl rfl h₃ h₃')
        (congrArg₂ wordMul (hc.seriesCoeff_hol_top_eq hc' hT rfl rfl h₄ h₄')
          (hc.seriesCoeff_hol_top_eq hc' hT rfl hw2 h₅ h₅'))))

end IsHolonomy

end StringPicture

/-- Every Morse string link has a string picture, a solution of its Wirtinger–KZ system and a
holonomy system of that solution. -/
theorem exists_isHolonomy_of_isMorse {T : TangleB m 0} (hT : T.IsStringLink p) (hM : T.IsMorse) :
    ∃ (M : StringPicture m) (Θ : Fin M.c → ℝ → List (Fin m) → ℂ) (ι : Type)
      (c : Topology.LocalPrimitives ι ↥T.complement (GradedCompletion (gradedPart ℂ (Fin m)))ˣ),
      M.IsHolonomy T p Θ c ∧ M.IsWirtingerKZ Θ ∧
        M.IsMorseLike T.height (fun i => ((p i : ℝ) : ℂ)) := by
  obtain ⟨M, hMT, hML⟩ := exists_stringPicture hT hM
  have hp : Function.Injective (fun i => ((p i : ℝ) : ℂ)) :=
    Complex.ofReal_injective.comp hT.point_injective
  obtain ⟨C, -, hC⟩ := hML.exists_hasFormBound hp
  obtain ⟨Θ, -, -, -, hΘ, -⟩ := StringPicture.exists_wirtingerKZ hML hC
  obtain ⟨ι, c, hc⟩ := exists_isHolonomy hMT hML hΘ
  exact ⟨M, Θ, ι, c, hc, hΘ, hML⟩

/-- **Holonomy homomorphisms of Morse string links.**  For given end points there are units
`top i` with constant term `1` and the variable `X_i` as linear term such that every Morse string
link over these points has a homomorphism from its group to the series with constant term `1`
that sends the `i`-th meridian to `top i` and the meridian of the bottom face, carried up along
the front edge, to a series with the variable as linear term. -/
theorem exists_holonomyHom_of_isMorse (p : Fin m → ℝ) :
    ∃ top : Fin m → (GradedCompletion (gradedPart ℂ (Fin m)))ˣ,
      (∀ i, component (gradedPart ℂ (Fin m)) 0
          (top i : GradedCompletion (gradedPart ℂ (Fin m))) = 1 ∧
        component (gradedPart ℂ (Fin m)) 1
          (top i : GradedCompletion (gradedPart ℂ (Fin m))) = ι ℂ i) ∧
      ∀ (T : TangleB m 0) (hT : T.IsStringLink p), T.IsMorse →
        ∃ φ : (FundamentalGroup ↥T.complement T.basePoint)ᵐᵒᵖ →*
            (GradedCompletion (gradedPart ℂ (Fin m)))ˣ,
          (∀ g, component (gradedPart ℂ (Fin m)) 0
            (φ g : GradedCompletion (gradedPart ℂ (Fin m))) = 1) ∧
          (∀ i, φ (hT.meridianHom (FreeGroup.of i)) = top i) ∧
          ∀ j, component (gradedPart ℂ (Fin m)) 1
            (φ (MulOpposite.op (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
              (T.frontEdge.trans ((hT.meridianLoopBottom j).trans T.frontEdge.symm))))) :
                GradedCompletion (gradedPart ℂ (Fin m))) = ι ℂ j := by
  by_cases h : ∃ T : TangleB m 0, T.IsStringLink p ∧ T.IsMorse
  · obtain ⟨T₀, hT₀, hM₀⟩ := h
    obtain ⟨M₀, Θ₀, ι₀, c₀, hc₀, -, -⟩ := exists_isHolonomy_of_isMorse hT₀ hM₀
    refine ⟨fun i => c₀.hol (hT₀.meridianLoop i), fun i => ⟨hc₀.component_zero_hol _,
      component_one_eq_ι_iff.2 (hc₀.seriesCoeff_hol_meridianLoop hT₀ i)⟩, fun T hT hM => ?_⟩
    obtain ⟨M, Θ, ι', c, hc, hΘ, hML⟩ := exists_isHolonomy_of_isMorse hT hM
    refine ⟨c.holHom T.basePoint, fun g => ?_, fun i => ?_, fun j => ?_⟩
    · induction g using MulOpposite.rec' with | _ g => ?_
      induction g using Path.Homotopic.Quotient.ind with | mk γ => ?_
      exact hc.component_zero_hol γ
    · rw [IsStringLink.meridianHom, FreeGroup.lift_apply_of, Topology.LocalPrimitives.holHom_apply]
      exact hc.hol_meridianLoop_eq hc₀ hT hT₀ i
    · rw [Topology.LocalPrimitives.holHom_apply, c.hol_trans, c.hol_trans, c.hol_symm,
        ← mul_assoc]
      refine component_one_eq_ι_iff.2 fun x => ?_
      rw [Units.val_mul, Units.val_mul, seriesCoeff_mul, seriesCoeff_mul]
      have hinv : wordMul
          (seriesCoeff (c.hol T.frontEdge : GradedCompletion (gradedPart ℂ (Fin m))))
          (seriesCoeff ((c.hol T.frontEdge)⁻¹ : (GradedCompletion (gradedPart ℂ (Fin m)))ˣ))
          [x] = 0 := by
        rw [← seriesCoeff_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, seriesCoeff_one]
        simp [wordOne]
      have h1 := hc.seriesCoeff_hol_nil T.frontEdge
      have h2 := hc.seriesCoeff_hol_nil (hT.meridianLoopBottom j)
      have h3 := hc.seriesCoeff_hol_nil T.frontEdge.symm
      rw [c.hol_symm] at h3
      have h4 := hc.seriesCoeff_hol_meridianLoopBottom hT (hΘ.bottomValue_nil hML)
        (hΘ.bottomValue_singleton hML) j x
      simp [wordMul, Finset.sum_range_succ, h1, h2, h3, h4] at hinv ⊢
      linear_combination hinv
  · refine ⟨fun i => FreeGroup.magnus ℂ (Fin m) (FreeGroup.of i), fun i => ?_,
      fun T hT hM => absurd ⟨T, hT, hM⟩ h⟩
    rw [FreeGroup.component_magnus_of, FreeGroup.component_magnus_of]
    simp

end Milnor

end Kontsevich

end
