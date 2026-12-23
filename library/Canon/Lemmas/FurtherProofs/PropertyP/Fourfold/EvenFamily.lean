/-
The limits of families of solutions on halves with even degree.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.EndCharge
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.EvenCharge
import Canon.Lemmas.FurtherProofs.PropertyP.Neck.NeckTerm

/-!
# Limits on halves with even degree

Let the neck of a half of a twisted space be that of genus two.  The charges of solutions are even,
and so the number of negative signs of the limit is even if the degree of the half is.

## Main results

* `FurtherProofs.PropertyP.TwistedHalf.IsSolutionFamily.exists_charge_eq_two_mul`: the charges.
* `FurtherProofs.PropertyP.TwistedHalf.IsSolutionFamily.apply_zero_eq`: the limits.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold

noncomputable section

namespace FurtherProofs.PropertyP

open InstantonFloer.Closed (Form OrientedFrame chernSimons)

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [CompactSpace N] [MeasurableSpace N] [BorelSpace N] [T2Space N]
  [MulAction (Fin 2 → ℤˣ) N] {A : N → Matrix (Fin 4) (Fin 4) ℝ} {c : N → ℍ[ℝ]}
  {o : Manifold.Orientation (𝓡 3) N} {f : OrientedFrame o}
  {d d' : Fin 3 → Fin 2 → ℤˣ} {up low : ℝ × ℂ → N} {S : SliceTerm f.isFrame pairTwist} {V : Set N}
  {L : TwistedHalf f.toFun A c} [MeasurableSpace L.toPiece] [BorelSpace L.toPiece] {ϑ : Type}
  [Fintype ϑ] {l : List (Place L.toPiece)} {P : Perturbation (I := 𝓡 4) L.toPiece.frame pairTwist}
  {C : Insertions L.toPiece.frame (Fin 2 → ℤˣ) (Fin l.length) ϑ ℂ} {K : Type} {x : K → Form N}
  {m : K → ℝ} {a : ℝ} {Z : Type} [Fintype Z] {k : Z → K}
  {z : Z → (Fin 4 → L.toPiece → ℍ[ℝ]) × (Fin l.length → L.toPiece)}
  {ξ : Z → Fin 4 → L.toPiece → ℍ[ℝ]} {w : Z → N → ℍ[ℝ]}

/-- The charges of the solutions of a family are even, if the Chern-Simons function is even at the
limits. -/
theorem TwistedHalf.IsSolutionFamily.exists_charge_eq_two_mul
    (h : L.IsSolutionFamily S V x m a P C k z ξ w) (ht : IsTwist f.toFun pairTwist)
    (hx : ∀ k, IsConnection (𝓡 3) pairTwist (x k))
    (hx0 : ∀ k, InstantonFloer.Closed.starCurvature f (x k) = 0)
    (hx2 : ∀ k, ∃ n : ℤ, chernSimons f (x k) = 2 * n) (v : Z) :
    ∃ n : ℤ, charge L.toPiece.isLocalFrameOn (z v).1 = 2 * n := by
  obtain ⟨r, U, n, -, h2⟩ := h.isRegularData.isCountData.exists_isSlicedBy
  have h1 := h.hasRegularLimit v
  have h3 := h1.isRegularToward.isSolution
  refine L.exists_charge_eq_two_mul ht h3.isConnection h3.integrable ⟨r + 1, fun y hy i => ?_⟩
    (hx (k v)) (hx0 _) (hx2 _) ⟨w v, h.mem_gaugeGroup v, 1, one_mem _, fun x _ => rfl, ?_⟩
  · have h4 := h3.selfDualCurvature_add i y
    rwa [P.eq_zero i fun h => (lt_add_one r).not_ge (hy.trans (h2.le_of_mem y h)), add_zero] at h4
  · rw [gaugeTransform_one]
    exact h1.hasExpLimit

/-- **The number of negative signs of the limit is even** if the degree `2 * e` of the half is: the
signs `s` for the two families of loops are equal. -/
theorem TwistedHalf.IsSolutionFamily.apply_zero_eq
    (h : L.IsSolutionFamily S V x m a P C k z ξ w) (hN : IsGenusTwoNeck (𝓡 3) d d' up low)
    (ht : IsTwist f.toFun pairTwist) (hq : IsNeckTwist pairTwist d d')
    (hx : ∀ k, IsConnection (𝓡 3) pairTwist (x k)) {s : K → Fin 3 → ℤˣ}
    (hs : ∀ k, ∃ g g', IsNeckFrame f.isFrame pairTwist d d' up low (x k) (s k) g g') {e : ℤ}
    (hm : ∀ k, ∃ n : ℤ, m k - a = 4 * n - Finset.card {i : Fin 2 | s k (![1, 0] i) = -1} -
      2 * chernSimons f (x k) + 2 * e) (v : Z) : s (k v) 0 = s (k v) 1 := by
  have h1 : ∀ k, ∃ n : ℤ, chernSimons f (x k) = 2 * n := fun k => by
    obtain ⟨g, g', hs⟩ := hs k
    obtain ⟨n, hn, -⟩ := hs.exists_chernSimons_eq hN ht hq (hx k)
    rw [IsKleinFour.card_four] at hn
    push_cast at hn
    exact ⟨n, by linarith⟩
  obtain ⟨c, hc⟩ := h.exists_charge_eq_two_mul ht hx (fun k => by
    obtain ⟨g, g', hs⟩ := hs k
    obtain ⟨T, hT, -, -⟩ := hs.exists_isTrivialisation hN ht (hx k)
    exact hT.starCurvature_eq_zero (hx k)) h1 v
  obtain ⟨n, hn⟩ := hm (k v)
  obtain ⟨b, hb⟩ := h1 (k v)
  have h2 := h.two_mul_charge_add_sub v
  rw [hc, add_sub_assoc, hn, hb] at h2
  have h3 : 2 * (2 * c) + (4 * n - Finset.card {i : Fin 2 | s (k v) (![1, 0] i) = -1} -
      2 * (2 * b) + 2 * e) = 2 * (l.length : ℤ) := by
    exact_mod_cast h2
  have key : ∀ p : Fin 3 → ℤˣ, Finset.card {i : Fin 2 | p (![1, 0] i) = -1} ≠ 1 → p 0 = p 1 := by
    decide
  exact key _ fun h4 => by omega

end FurtherProofs.PropertyP
