/-
Coordinates at the marks of the stable curves.
-/
import Canon.Lemmas.GromovWitten.CurveBundle.Section
import Canon.Lemmas.GromovWitten.MarkCoordinates.Bundle

/-!
# Coordinates at the marks

Every stable curve gets a coordinate at each of its marks, of derivative one in the preferred chart.
Up to a given order isomorphisms of curves carry these coordinates to each other, multiplied by the
derivative, and over the model families their Taylor coefficients are continuous.

## Main definitions

* `GromovWitten.IsMarkCoordinates`: such coordinates.

## Main results

* `GromovWitten.exists_isMarkCoordinates`.
-/

open Set Metric Filter Topology StableMappingClass StableMappingClass.Moduli Asymptotics
open scoped Manifold

noncomputable section

namespace GromovWitten

variable {g n : ℕ}

/-- The functions `z C i` are coordinates at the marks of the stable curves, with values in the
tangent lines there and the identity as derivative, which up to order `N` isomorphisms of curves
respect and which up to this order are continuous over the model families. -/
structure IsMarkCoordinates (N : ℕ) (z : ∀ C : StableNodalCurve g n, Fin n → C.carrier → ℂ) :
    Prop where
  mdifferentiableAt : ∀ C i, ∀ᶠ y in 𝓝 (C.mark i), MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (z C i) y
  apply_mark : ∀ C i, z C i (C.mark i) = 0
  curveDeriv_mark : ∀ C i, Recon.curveDeriv (z C i) (C.mark i) 1 = 1
  isBigO_map : ∀ {C C' : StableNodalCurve g n} {e}, IsNodalIso C C' e → ∀ i,
    (fun y => z C' i (e.toEquiv y) - markDeriv i e (z C i y)) =O[𝓝 (C.mark i)]
      fun y => (chartAt ℂ (C.mark i) y - chartAt ℂ (C.mark i) (C.mark i)) ^ (N + 1)
  continuousOn : ∀ {C : StableNodalCurve g n} (F : CoverDiscs C) (hN) (i), ∀ j ≤ N,
    ContinuousOn (fun a => markFrame F hN i a (iteratedDeriv j (fun ζ => z (F.curveFamily hN a) i
      (discPoint F (F.familyParam a) (F.norm_familyParam_lt a) i ζ)) ((F.familyParam a).2.2 i)))
      {a | ‖F.paramEquiv a‖ < 1 / 8}

/-- The jets of derivative one form a convex set. -/
theorem convex_jetDeriv {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] (N : ℕ) (x : X) :
    Convex ℝ {b : Jet (N + 1) x | jetDeriv N x b = 1} := fun b hb b' hb' s t _ _ hst => by
  rw [mem_ofPred_eq] at hb hb' ⊢
  rw [map_add, LinearMap.map_smul_of_tower, LinearMap.map_smul_of_tower, hb, hb', ← add_smul, hst,
    one_smul]

/-- **There are such coordinates** up to every positive order. -/
theorem exists_isMarkCoordinates (g n N : ℕ) :
    ∃ z : ∀ C : StableNodalCurve g n, Fin n → C.carrier → ℂ, IsMarkCoordinates (N + 1) z := by
  have h : ∀ i : Fin n, ∃ s : ∀ C : StableNodalCurve g n, Jet (N + 1) (C.mark i),
      (jetBundle (N + 1) i).IsSectionOn univ s ∧ ∀ C, jetDeriv N (C.mark i) (s C) = 1 := fun i =>
    CurveBundle.exists_section (V := jetBundle (N + 1) i)
      (A := fun C => {b : Jet (N + 1) (C.mark i) | jetDeriv N (C.mark i) b = 1})
      (fun C => convex_jetDeriv N (C.mark i))
      (fun e he b hb => (jetDeriv_jetMap (he.2 i).symm b).trans hb)
      fun F hN => ⟨univ, univ_mem, fun a => (jetFrame F hN i a (N + 1)).symm (Pi.single 0 1),
        continuousOn_const.congr fun a _ => (jetFrame F hN i a (N + 1)).apply_symm_apply _,
        fun a _ => (jetFrame_zero F hN i a _).symm.trans (by
          rw [LinearEquiv.apply_symm_apply, Pi.single_eq_same])⟩
  choose s hs hs1 using h
  choose f hf using fun C i => Submodule.Quotient.mk_surjective _ (s i C)
  refine ⟨fun C i => (f C i).1, fun C i => (f C i).2.1, fun C i => (f C i).2.2, fun C i => ?_,
    fun {C C' e} he i => ?_, fun F hN i j hj => ?_⟩
  · exact (congrArg (jetDeriv N _) (hf C i)).trans (hs1 i C)
  · have h1 := (hs i).map_eq e he (mem_univ _)
    rw [← hf, ← hf] at h1
    have h2 := isBigO_comp (e.mdifferentiable_toFun _) (he.2 i).symm
      ((Submodule.Quotient.eq _).1 h1)
    refine h2.neg_left.congr_left fun y => ?_
    change -(Recon.curveDeriv e.toEquiv (C.mark i) 1 * (f C i).1 (e.toEquiv.symm (e.toEquiv y)) -
      (f C' i).1 (e.toEquiv y)) = _
    rw [e.toEquiv.symm_apply_apply, markDeriv_eq_mul, neg_sub]
  · cases j with
    | zero =>
      refine (continuousOn_const (c := (0 : ℂ))).congr fun a _ => ?_
      rw [iteratedDeriv_zero, discPoint_mark]
      exact (congrArg _ (f _ i).2.2).trans (map_zero _)
    | succ j =>
      intro a ha
      have h1 := ((continuous_apply (⟨j, hj⟩ : Fin (N + 1))).continuousAt.comp
        ((hs i).continuousAt F hN a ⟨mem_univ _, ha⟩ (mem_univ _))).const_mul
          ((j + 1).factorial : ℂ)
      refine (h1.congr (Eventually.of_forall fun b => ?_)).continuousWithinAt
      change ((j + 1).factorial : ℂ) * jetFrame F hN i b (N + 1) (s i _) ⟨j, hj⟩ = _
      rw [← hf, jetFrame_mk, ← smul_eq_mul, ← map_smul, smul_eq_mul, mul_div_cancel₀ _
        (by exact_mod_cast (j + 1).factorial_ne_zero), iteratedDeriv_comp_familyPatch]

end GromovWitten
