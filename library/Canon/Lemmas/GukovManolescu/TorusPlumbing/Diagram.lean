import Canon.Lemmas.FurtherTheory.PlumbedComplement.Torus
import Canon.Lemmas.GukovManolescu.TorusLegs
import Canon.Lemmas.Manifold3.SlamDunk.Basic

/-!
# The plumbing diagram of a torus knot

The weight of a leaf twists the tube of its plumbed knot complement.  So among the leaves at the
centre of the star with the legs of `T(a, b)`, the leaf of weight `-a b` is the one that presents
the torus knot with its Seifert framing.

## Main results

* `FurtherTheory.IsPlumbedKnotComplement.twist_leaf`: the weight of a leaf twists the tube.
* `Plumbing.exists_isZeroFramed_twoLegGraph`: the diagram presents the torus knot with its Seifert
  framing.
* `Plumbing.eq_twoLegGraph_iff_isZeroFramed`: no other weight of the leaf does so.
-/

open Metric Knot
open scoped Manifold ContDiff

namespace FurtherTheory

variable {s : ℕ} {Γ : Plumbing.Graph s} {v : Fin s} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M} {K : Link (𝓡 3) M 1} {U : Tube K}

/-- **The weight of a leaf twists the tube.**  If `k` is added to the weight of the leaf, its knot
complement is that of the tube twisted `k` times. -/
theorem IsPlumbedKnotComplement.twist_leaf {m : ℤ}
    (h : IsPlumbedKnotComplement (Γ.attachChain v ![m]) (Fin.last s) o U) (k : ℤ) :
    IsPlumbedKnotComplement (Γ.attachChain v ![m + k]) (Fin.last s) o (U.twist fun _ => k) := by
  obtain ⟨L, T, φ, ⟨hL, hw⟩, hT, hφ, hU⟩ := h
  refine ⟨L, T.twist (Pi.single (Fin.last s) k), φ, ⟨hL, fun i => ?_⟩,
    fun i => (Tube.twist_preserves_iff _).2 (hT i),
    hφ.of_equiv _ (Equiv.refl _) fun i ⟨t, w⟩ => ?_, fun t w hw => ?_⟩
  · rw [Tube.sphereLinkingNumber_corePair_twist_of_preservesOrientation hT, hw]
    induction i using Fin.lastCases with
    | last =>
      have e (n : ℤ) : (Γ.attachChain v ![n]).weight (Fin.last s) = n :=
        Γ.weight_attachChain_natAdd v ![n] 0
      rw [e, e, Pi.single_eq_same]
    | cast i =>
      have e (n : ℤ) : (Γ.attachChain v ![n]).weight i.castSucc = Γ.weight i :=
        Γ.weight_attachChain_castAdd v ![n] i
      rw [e, e, Pi.single_eq_of_ne (Fin.castSucc_ne_last i), add_zero]
  · have hi : Fin.succAboveEmb (Fin.last s) i ≠ Fin.last s := Fin.succAbove_ne _ i
    change T.twist _ _ _ = T _ _
    rw [Tube.twist_apply, Pi.single_eq_of_ne hi, Int.cast_zero, zero_mul, zero_mul,
      Complex.exp_zero, one_mul]
    rfl
  · have h1 : ‖Complex.exp (k * (t : ℂ) * Complex.I) * w‖ ≤ 1 := by
      rwa [norm_mul, ← Complex.ofReal_intCast, ← Complex.ofReal_mul,
        Complex.norm_exp_ofReal_mul_I, one_mul]
    rw [Tube.twist_apply, Tube.twist_apply, Pi.single_eq_same, hU _ _ h1]

end FurtherTheory

namespace Plumbing

variable {a b l₁ l₂ : ℕ} {k₁ : Fin (l₁ + 1) → ℤ} {k₂ : Fin (l₂ + 1) → ℤ}

/-- **The graph framing is the Seifert framing in the plumbing diagram alone**: of the leaves at the
centre of the star with the legs of `T(a, b)`, only the one of weight `-a b` has a zero-framed tube
around its knot. -/
theorem eq_twoLegGraph_iff_isZeroFramed (h : IsTorusKnotLegs a b k₁ k₂) (ha : 0 < a) (hb : 0 < b)
    {m : ℤ} {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {U : Tube K}
    (hU : FurtherTheory.IsPlumbedKnotComplement
      ((twoLegStar k₁ k₂).attachChain (starCentre l₁ l₂) ![m]) (Fin.last _)
      (Manifold.sphereOrientation 3) U) :
    (twoLegStar k₁ k₂).attachChain (starCentre l₁ l₂) ![m] = twoLegGraph h ↔ U.IsZeroFramed := by
  have h0 := hU.twist_leaf (-m)
  rw [add_neg_cancel] at h0
  have hdet := h0.isPlumbedKnot.isUnit_det_linkingMatrix.ne_zero
  have hm := hU.framing_eq hdet
  rw [FurtherTheory.inv_linkingMatrix_twoLegStar ha hb h hdet, sub_neg_eq_add] at hm
  have hm' : (U.corePair 0).sphereLinkingNumber 0 1 = m + a * b := by exact_mod_cast hm
  have hw (n : ℤ) : ((twoLegStar k₁ k₂).attachChain (starCentre l₁ l₂) ![n]).weight (Fin.last _) =
      n := Graph.weight_attachChain_natAdd _ _ ![n] 0
  rw [U.isZeroFramed_iff_sphereLinkingNumber_corePair, Fin.forall_fin_one, hm', twoLegGraph_eq]
  refine ⟨fun e => ?_, fun e => by rw [eq_neg_of_add_eq_zero_left e]⟩
  rw [← hw m, e, hw, neg_add_cancel]

/-- **The plumbing diagram of `T(a, b)` presents the torus knot with its Seifert framing.**  A
zero-framed tube around the torus knot cuts out the knot complement of the diagram. -/
theorem exists_isZeroFramed_twoLegGraph (ha : 2 ≤ a) (hb : 2 ≤ b)
    (hab : Int.gcd (a : ℤ) (b : ℤ) = 1) (h : IsTorusKnotLegs a b k₁ k₂) :
    ∃ U : Tube (torusKnot a b hab), U.IsZeroFramed ∧
      FurtherTheory.IsPlumbedKnotComplement (twoLegGraph h) (Fin.last _)
        (Manifold.sphereOrientation 3) U := by
  obtain ⟨n₁, n₂, w₁, w₂, hw, -, U, -, hU⟩ :=
    FurtherTheory.exists_isPlumbedKnotComplement_torusKnot ha hb hab
  obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 ((existsUnique_isTorusKnotLegs ha hb
    ((Int.gcd_natCast_natCast a b).symm.trans hab)).unique
      (y₁ := (⟨n₁, w₁⟩, ⟨n₂, w₂⟩)) (y₂ := (⟨l₁, k₁⟩, ⟨l₂, k₂⟩)) hw h)
  cases h₁
  cases h₂
  have hU' := hU.twist_leaf (-(a * b))
  rw [zero_add] at hU'
  exact ⟨_, (eq_twoLegGraph_iff_isZeroFramed h (by omega) (by omega) hU').1 rfl, hU'⟩

end Plumbing
