/-
The Casson–Gordon invariant `τ` is zero or not independently of the bounding pair.
-/
import Canon.Knot.CassonGordonTau
import Canon.Lemmas.CassonGordon.Obstruction.SignatureExists
import Canon.Lemmas.CassonGordon.Uniqueness.ChangeOfOrder
import Canon.Lemmas.CassonGordon.Uniqueness.Main
import Canon.Lemmas.TopologicalTheories.CG.WittCircle.Signature
import Canon.Lemmas.Knot.MetabolicSignature

/-!
# Independence of the bounding pair

For prime power degree and order the signature invariants of a character do not depend on the
bounding pair, and a nonsingular hermitian form over `ℂ(t)` is metabolic exactly when its
signatures vanish at almost all points of the circle.  Together: one bounding pair has a
metabolic multiple of the difference of forms exactly when every bounding pair has, with every
twisted matrix and every multiple, and exactly when all signature invariants are zero.

## Main results

* `FurtherTheory.CassonGordonTau.hasZero_iff_isMetabolicForm`: every single pair decides.
* `FurtherTheory.CassonGordonTau.hasZero_iff_forall_isCassonGordonSignature_zero`.
* `FurtherTheory.CassonGordonTau.hasZero_comp_inclusion_iff`: the order in which the values of
  the character are read does not matter.
-/

open scoped Manifold ContDiff LaurentPolynomial Topology
open CategoryTheory AlgebraicTopology Metric Filter
open SingularHomology (integralH1)
open Knot (Link IsSmoothCyclicBranchedCover IsCassonGordonBoundingPair
  IsTwistedIntersectionMatrix IsCassonGordonSignature HasZeroCassonGordonTau)
open Knot.HasZeroCassonGordonTau (IsMetabolicForm differenceMatrix)
open Knot.IsCassonGordonSignature (hermitianSignature)
open FarTopology.CG.WittCircle (ev circleArgs)

noncomputable section

namespace FurtherTheory.CassonGordonTau

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
  {o : Manifold.Orientation (𝓡 3) M} {p : M → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
  {n m : ℕ} {χ : integralH1 M →+ ZMod m}

section Pair

variable {W : Type} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
  [IsManifold (𝓡∂ 4) ∞ W] {oW : Manifold.Orientation (𝓡∂ 4) W} {r : ℕ} {z : singularChain W 4}
  {a : singularCochain W (ZMod m × ℤ) 1} {k : ℕ} {A : Matrix (Fin k) (Fin k) ℂ[T;T⁻¹]} {s : ℤ}

/-- If all signature invariants vanish then in every bounding pair the twisted signature is the
ordinary one at almost every point of the circle. -/
theorem eventually_hermitianSignature_eq (hn : IsPrimePow n) (hm : IsPrimePow m)
    (hc : IsSmoothCyclicBranchedCover n K o p)
    (h : IsCassonGordonBoundingPair K o p χ oW r z a)
    (hA : IsTwistedIntersectionMatrix oW a z A) (hs : Manifold.IsSignature 1 oW s)
    (h0 : ∀ (ζ : Circle) (σ : ℚ), IsCassonGordonSignature K o p χ ζ σ → σ = 0) :
    ∀ᶠ x in circleArgs, hermitianSignature (A.map (ev x)) = s := by
  have hdet := (h.det_ne_zero_and_isHermitian hn hm hc hA).1
  have hherm := IsTwistedIntersectionMatrix.isHermitian hA.2.2.1.2.1 hA.2.2.2
  filter_upwards [FarTopology.CG.WittCircle.eventually_ev_ne_zero hdet] with x hx
  have hcont : Continuous fun y => A.map (ev y) :=
    continuous_matrix fun i j => Knot.IsCassonGordonSignature.continuous_eval_exp (A i j)
  have hev := Knot.IsCassonGordonSignature.eventually_hermitianSignature_eq
    (fun y => IsTwistedIntersectionMatrix.isHermitian_map_eval hherm (Circle.exp y))
    hcont.continuousAt (show (A.map (ev x)).det ≠ 0 by
      rwa [← RingHom.mapMatrix_apply, ← RingHom.map_det])
  set v := hermitianSignature (A.map (ev x))
  have hσ : IsCassonGordonSignature K o p χ (Circle.exp x) (((v : ℚ) - s) / r) :=
    ⟨W, _, _, ‹_›, oW, r, z, a, k, A, s, h, hA, hs, v,
      ⟨x, v, v, rfl, hev.filter_mono nhdsWithin_le_nhds, hev.filter_mono nhdsWithin_le_nhds,
        by ring⟩, rfl⟩
  rcases div_eq_zero_iff.1 (h0 _ _ hσ) with h1 | h1
  · exact_mod_cast sub_eq_zero.1 h1
  · exact absurd (Nat.cast_eq_zero.1 h1) h.2.1.ne'

/-- If all signature invariants vanish then in every bounding pair every multiple of the
difference of the forms is metabolic. -/
theorem isMetabolicForm_of_signature_eq_zero (hn : IsPrimePow n) (hm : IsPrimePow m)
    (hc : IsSmoothCyclicBranchedCover n K o p)
    (h : IsCassonGordonBoundingPair K o p χ oW r z a)
    (hA : IsTwistedIntersectionMatrix oW a z A) (hs : Manifold.IsSignature 1 oW s)
    (h0 : ∀ (ζ : Circle) (σ : ℚ), IsCassonGordonSignature K o p χ ζ σ → σ = 0) (N : ℕ) :
    IsMetabolicForm (differenceMatrix A s N) :=
  FarTopology.CG.WittCircle.isMetabolicForm_differenceMatrix
    (IsTwistedIntersectionMatrix.isHermitian hA.2.2.1.2.1 hA.2.2.2)
    (h.det_ne_zero_and_isHermitian hn hm hc hA).1
    (eventually_hermitianSignature_eq hn hm hc h hA hs h0) N

/-- **Every single bounding pair decides whether `τ` is zero**: with any twisted intersection
matrix of it, any signature and any positive number of copies. -/
theorem hasZero_iff_isMetabolicForm (hn : IsPrimePow n) (hm : IsPrimePow m)
    (hc : IsSmoothCyclicBranchedCover n K o p)
    (h : IsCassonGordonBoundingPair K o p χ oW r z a)
    (hA : IsTwistedIntersectionMatrix oW a z A) (hs : Manifold.IsSignature 1 oW s)
    {N : ℕ} (hN : 0 < N) :
    HasZeroCassonGordonTau K o p χ ↔ IsMetabolicForm (differenceMatrix A s N) :=
  ⟨fun h' => isMetabolicForm_of_signature_eq_zero hn hm hc h hA hs
      (fun ζ _ hσ => hσ.unique hn hc (Knot.HasZeroCassonGordonTau.isCassonGordonSignature_zero
        h' ζ)) N,
    fun hmet => ⟨⟨n, hn, hc⟩, hm, W, ‹_›, ‹_›, ‹_›, oW, r, z, a, k, A, s, N, h, hA, hs, hN,
      hmet⟩⟩

end Pair

/-- **`τ` is zero exactly when all signature invariants are zero.** -/
theorem hasZero_iff_forall_isCassonGordonSignature_zero (hn : IsPrimePow n) (hm : IsPrimePow m)
    (hc : IsSmoothCyclicBranchedCover n K o p) :
    HasZeroCassonGordonTau K o p χ ↔ ∀ ζ, IsCassonGordonSignature K o p χ ζ 0 := by
  refine ⟨fun h ζ => Knot.HasZeroCassonGordonTau.isCassonGordonSignature_zero h ζ, fun h0 => ?_⟩
  obtain ⟨W, _, _, _, oW, r, z, a, k, A, s, h, hA, hs, -⟩ := h0 1
  exact (hasZero_iff_isMetabolicForm hn hm hc h hA hs one_pos).2
    (isMetabolicForm_of_signature_eq_zero hn hm hc h hA hs
      (fun ζ _ hσ => hσ.unique hn hc (h0 ζ)) 1)

/-- `τ` is zero when the character has some invariant and all its invariants are zero. -/
theorem hasZero_of_forall_eq_zero (hn : IsPrimePow n) (hm : IsPrimePow m)
    (hc : IsSmoothCyclicBranchedCover n K o p)
    (hex : ∀ ζ, ∃ σ, IsCassonGordonSignature K o p χ ζ σ)
    (h0 : ∀ (ζ : Circle) (σ : ℚ), IsCassonGordonSignature K o p χ ζ σ → σ = 0) :
    HasZeroCassonGordonTau K o p χ :=
  (hasZero_iff_forall_isCassonGordonSignature_zero hn hm hc).2 fun ζ => by
    obtain ⟨σ, hσ⟩ := hex ζ
    exact h0 ζ σ hσ ▸ hσ

/-- **The order does not matter**: a character with an invariant has `τ` zero exactly when its
composite with an inclusion `ℤ/m → ℤ/(k m)` has. -/
theorem hasZero_comp_inclusion_iff {m' k : ℕ} (hn : IsPrimePow n) (hm : IsPrimePow m)
    (hm2 : IsPrimePow m') (hc : IsSmoothCyclicBranchedCover n K o p)
    (hk : k ≠ 0) (hkm : m' = k * m) (ι : ZMod m →+ ZMod m')
    (hι : ∀ x, ι x = ((k * x.val : ℕ) : ZMod m'))
    (hex : ∀ ζ, ∃ σ, IsCassonGordonSignature K o p χ ζ σ) :
    HasZeroCassonGordonTau K o p (ι.comp χ) ↔ HasZeroCassonGordonTau K o p χ := by
  rw [hasZero_iff_forall_isCassonGordonSignature_zero hn hm2 hc,
    hasZero_iff_forall_isCassonGordonSignature_zero hn hm hc]
  refine ⟨fun h ζ => ?_, fun h ζ => (h ζ).comp_inclusion hk hkm ι hι⟩
  obtain ⟨σ, hσ⟩ := hex ζ
  exact (hσ.comp_inclusion hk hkm ι hι).unique hn hc (h ζ) ▸ hσ

end FurtherTheory.CassonGordonTau
