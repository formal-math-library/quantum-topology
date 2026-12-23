import Canon.Lemmas.FurtherTheory.PlumbedComplement.Existence
import Canon.Lemmas.FurtherTheory.PlumbedComplement.Framing
import Canon.Lemmas.GukovManolescu.PlumbedUnimodular
import Canon.Lemmas.GukovManolescu.TorusPlumbing.Main

/-!
# The graph framing of a torus knot

The torus knot `T(a, b)` is the fibre over the centre of a star with two legs.  The leaf of weight
`0` at the centre has the linking number `a b` with its parallel: the fibration of the complement of
the two axes by torus knots gives the parallel.

## Main results

* `FurtherTheory.exists_isPlumbedKnotComplement_torusKnot`: the torus knot with its graph framing.
-/

open Metric Knot Matrix
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheory

variable {a b l₁ l₂ : ℕ} {k₁ : Fin (l₁ + 1) → ℤ} {k₂ : Fin (l₂ + 1) → ℤ}

/-- The entry at the centre of the inverse linking matrix of the star of a torus knot. -/
theorem inv_linkingMatrix_twoLegStar (ha : 0 < a) (hb : 0 < b)
    (h : Plumbing.IsTorusKnotLegs a b k₁ k₂)
    (hdet : (Plumbing.twoLegStar k₁ k₂).linkingMatrix.det ≠ 0) :
    ((Plumbing.twoLegStar k₁ k₂).linkingMatrix.map (Int.cast : ℤ → ℚ))⁻¹
      (Plumbing.starCentre l₁ l₂) (Plumbing.starCentre l₁ l₂) = -((a : ℚ) * b) := by
  obtain ⟨hk₁, hk₂, α, β, he, hc₁, hc₂⟩ := h
  set x : ℚ := (a : ℚ) * b with hxdef
  have hx : 0 < x := by positivity
  obtain ⟨y₁, -, hr₁, hf₁⟩ := Plumbing.exists_chainRow_eq_zero k₁ hk₁ x hx
  obtain ⟨y₂, -, hr₂, hf₂⟩ := Plumbing.exists_chainRow_eq_zero k₂ hk₂ x hx
  set M : Matrix (Fin (1 + (l₁ + 1) + (l₂ + 1))) (Fin (1 + (l₁ + 1) + (l₂ + 1))) ℚ :=
    (Plumbing.twoLegStar k₁ k₂).linkingMatrix.map (Int.cast : ℤ → ℚ)
  set v : Fin (1 + (l₁ + 1) + (l₂ + 1)) → ℚ := Fin.append (Fin.append (fun _ => x) y₁) y₂
  have hM : M *ᵥ v = -Pi.single (Plumbing.starCentre l₁ l₂) 1 := by
    have hne : ∀ (m : ℕ) (i : Fin (m + 1)), Fin.natAdd 1 i ≠ Fin.castAdd (m + 1) (0 : Fin 1) :=
      fun m i => (Plumbing.Graph.castAdd_ne_natAdd (0 : Fin 1) i).symm
    funext i
    rw [Pi.neg_apply, Pi.single_apply]
    induction i using Fin.addCases with
    | left i =>
      simp only [M, v, Plumbing.twoLegStar, Plumbing.starCentre, Fin.castAdd_inj,
        Plumbing.Graph.linkingMatrix_attachChain_mulVec_castAdd]
      induction i using Fin.addCases with
      | left i =>
        obtain rfl := Fin.fin_one_eq_zero i
        have h1 : ((((⟨⊥, fun _ => -1⟩ : Plumbing.Graph 1).linkingMatrix.map
            (Int.cast : ℤ → ℚ))).mulVec fun _ => x) 0 = -x := by
          simp [Plumbing.Graph.linkingMatrix, mulVec, dotProduct]
        rw [Plumbing.Graph.linkingMatrix_attachChain_mulVec_castAdd, h1, hf₁, hf₂, hc₁, hc₂,
          if_pos rfl, if_pos rfl, if_pos rfl, neg_div_neg_eq, neg_div_neg_eq,
          div_div_eq_mul_div, div_div_eq_mul_div, hxdef]
        have he' : (α : ℚ) * b + β * a + 1 = a * b := by exact_mod_cast he
        field_simp
        linarith
      | right i =>
        rw [Plumbing.Graph.linkingMatrix_attachChain_mulVec_natAdd, hr₁, if_neg (hne _ _),
          if_neg (hne _ _), add_zero, neg_zero]
    | right i =>
      simp only [M, v, Plumbing.twoLegStar, Plumbing.starCentre, Fin.append_left,
        Plumbing.Graph.linkingMatrix_attachChain_mulVec_natAdd]
      rw [hr₂, if_neg (Plumbing.Graph.castAdd_ne_natAdd _ _).symm, neg_zero]
  have hu : IsUnit M.det := by
    rw [isUnit_iff_ne_zero, show M.det = (((Plumbing.twoLegStar k₁ k₂).linkingMatrix.det : ℤ) : ℚ)
      from ((Int.castRingHom ℚ).map_det _).symm]
    exact Int.cast_ne_zero.2 hdet
  have hv : v = -(M⁻¹ *ᵥ Pi.single (Plumbing.starCentre l₁ l₂) 1) := by
    rw [← mulVec_neg, ← hM, mulVec_mulVec, nonsing_inv_mul _ hu, one_mulVec]
  have := congrFun hv (Plumbing.starCentre l₁ l₂)
  rw [Pi.neg_apply, mulVec_single_one, eq_neg_iff_add_eq_zero, add_comm,
    ← eq_neg_iff_add_eq_zero] at this
  refine this.trans ?_
  simp [v, x]

/-- **The torus knot with its graph framing.**  The torus knot `T(a, b)` is the fibre over the
centre of the negative definite star with its two legs, and for a leaf of weight `0` there the
graph framing is `a b` from the Seifert framing. -/
theorem exists_isPlumbedKnotComplement_torusKnot {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b)
    (hab : Int.gcd (a : ℤ) (b : ℤ) = 1) :
    ∃ (l₁ l₂ : ℕ) (k₁ : Fin (l₁ + 1) → ℤ) (k₂ : Fin (l₂ + 1) → ℤ),
      Plumbing.IsTorusKnotLegs a b k₁ k₂ ∧ (Plumbing.twoLegStar k₁ k₂).IsNegativeDefinite ∧
        ∃ U : Tube (torusKnot a b hab), (U.corePair 0).sphereLinkingNumber 0 1 = a * b ∧
          IsPlumbedKnotComplement
            ((Plumbing.twoLegStar k₁ k₂).attachChain (Plumbing.starCentre l₁ l₂) ![0])
            (Fin.last _) (Manifold.sphereOrientation 3) U := by
  obtain ⟨l₁, l₂, k₁, k₂, hlegs, hneg, hK⟩ :=
    Plumbing.exists_isTorusKnotLegs_isPlumbedKnot ha hb hab
  obtain ⟨U, hU⟩ := exists_isPlumbedKnotComplement hK
  refine ⟨l₁, l₂, k₁, k₂, hlegs, hneg, U, ?_, hU⟩
  have hdet := hK.isUnit_det_linkingMatrix.ne_zero
  have h := hU.framing_eq hdet
  rw [inv_linkingMatrix_twoLegStar (by omega) (by omega) hlegs hdet] at h
  have h' : (((U.corePair 0).sphereLinkingNumber 0 1 : ℤ) : ℚ) = ((a * b : ℤ) : ℚ) := by
    rw [h]
    push_cast
    ring
  exact_mod_cast h'

end FurtherTheory

end
