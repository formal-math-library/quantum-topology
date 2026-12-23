/-
The charge of solutions on halves of twisted spaces with two ends.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.SolutionFamily
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.SumLevel
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.TrivialCharge

/-!
# The charge on halves with two ends

A half of a twisted space without torus ends has two ends, which are copies of a three-manifold.
The charge of a solution is the difference of the values of the Chern-Simons function at its limits,
up to multiples of four.

## Main results

* `FurtherProofs.PropertyP.chernSimons_eq_sub`: the Chern-Simons function on two ends.
* `FurtherProofs.PropertyP.TwistedHalf.IsSolutionFamily.exists_charge_eq`: the charge.
* `FurtherProofs.PropertyP.TwistedHalf.IsSolutionFamily.two_mul_charge_add_sub`: the index.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold Function

noncomputable section

namespace FurtherProofs.PropertyP

open InstantonFloer.Closed (Form OrientedFrame chernSimons starCurvature)

section Limits

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {o : Manifold.Orientation (𝓡 3) N} {f : OrientedFrame o}
  [MulAction (Fin 2 → ℤˣ) N] {K : Type} [TopologicalSpace K]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) K] [IsManifold (𝓡 3) ∞ K] [MulAction (Fin 2 → ℤˣ) K]
  {oK : Manifold.Orientation (𝓡 3) K} {g : OrientedFrame oK} {χ : ℤˣ → N → K}
  (hχ : ∀ s : ℤˣ, IsFrameEmbedding (𝓡 3) (𝓡 3) (Fin 2 → ℤˣ)
    (fun i y => -((s : ℤ) : ℝ) • f.toFun i y) g.toFun (χ s))
  (hχb : Bijective fun p : ℤˣ × N => χ p.1 p.2) {β : Fin 3 → K → ℍ[ℝ]} {γ : ℤˣ → Form N}
  (hβ : IsConnection (𝓡 3) pairTwist β)
  (hβγ : ∀ (s : ℤˣ) i y, β i (χ s y) = -((s : ℤ) : ℝ) • γ s i y)
include hχ hχb hβ hβγ

/-- A connection on two copies of a three-manifold is flat if it is flat on both. -/
theorem starCurvature_eq_zero_of_ends (h0 : ∀ s, starCurvature f (γ s) = 0) :
    starCurvature g β = 0 := by
  have h1 : ∀ {e : Fin 3 → (y : N) → TangentSpace (𝓡 3) y} {φ : N → K}
      (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ),
        IsFrameEmbedding (𝓡 3) (𝓡 3) (Fin 2 → ℤˣ) e g.toFun φ → ∀ k y,
          starCurvature g β k (φ y) = curvature he (fun i y => β i (φ y)) (k + 1) (k + 2) y :=
    fun he hφ k y => (curvature_eq_of_mfderiv g.isFrame he hφ.isLocalDiffeomorph.contMDiff
      (fun y i => hφ.mfderiv_eq i y) (fun i => (hβ i).1.mdifferentiableAt (by simp)) _ _).symm
  funext k z
  obtain ⟨⟨s, y⟩, rfl⟩ := hχb.2 z
  rcases Int.units_eq_one_or s with rfl | rfl
  · have h2 : (fun i y => β i (χ 1 y)) = -γ 1 := by
      funext i y
      simp [hβγ]
    rw [h1 (isLocalFrameOn_neg_fun f.isFrame) (by simpa using hχ 1), h2,
      curvature_neg_frame f.isFrame]
    exact congrFun (congrFun (h0 1) k) y
  · have h2 : (fun i y => β i (χ (-1) y)) = γ (-1) := by
      funext i y
      simp [hβγ]
    rw [h1 f.isFrame (by simpa using hχ (-1)), h2]
    exact congrFun (congrFun (h0 (-1)) k) y

/-- **The Chern-Simons function on two ends** is the difference of the values. -/
theorem chernSimons_eq_sub [MeasurableSpace N] [BorelSpace N] [CompactSpace N] [MeasurableSpace K]
    [BorelSpace K] :
    chernSimons g β = chernSimons f (γ (-1)) - chernSimons f (γ 1) := by
  have h1 : ∀ s : ℤˣ, ∃ (o' : Manifold.Orientation (𝓡 3) N) (e : OrientedFrame o'),
      e.toFun = fun i y => -((s : ℤ) : ℝ) • f.toFun i y := fun s => by
    refine exists_orientedFrame ?_
    rcases Int.units_eq_one_or s with rfl | rfl
    · simpa using isLocalFrameOn_neg_fun f.isFrame
    · simpa using f.isFrame
  choose o' e he using h1
  have h2 : Bijective fun p : Σ _ : ℤˣ, N => χ p.1 p.2 :=
    hχb.comp (Equiv.sigmaEquivProd ℤˣ N).bijective
  rw [chernSimons_eq_sum (e := e) (fun s => (he s).symm ▸ hχ s) h2 hβ,
    show (Finset.univ : Finset ℤˣ) = {1, -1} from rfl, Finset.sum_pair (by decide)]
  have h3 : (fun i y => β i (χ 1 y)) = -γ 1 := by
    funext i y
    simp [hβγ]
  have h4 : (fun i y => β i (χ (-1) y)) = γ (-1) := by
    funext i y
    simp [hβγ]
  have h5 : ∀ {o' : Manifold.Orientation (𝓡 3) N} {e : OrientedFrame o'}, e.toFun = f.toFun →
      ∀ A, chernSimons e A = chernSimons f A := fun {o' e} h A => by
    obtain ⟨e', h', h''⟩ := e
    obtain rfl : e' = _ := h
    rfl
  rw [h3, h4, chernSimons_neg_frame (f := f) (by simp [he]), h5 (e := e (-1)) (by simp [he])]
  ring

end Limits

section Family

variable {K : Type} [TopologicalSpace K] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) K]
  [IsManifold (𝓡 3) ∞ K] [MeasurableSpace K] [BorelSpace K] [T2Space K] [CompactSpace K]
  [MulAction (Fin 2 → ℤˣ) K] {oK : Manifold.Orientation (𝓡 3) K} {g : OrientedFrame oK}
  {B : K → Matrix (Fin 4) (Fin 4) ℝ} {b : K → ℍ[ℝ]} {L : TwistedHalf g.toFun B b}
  [MeasurableSpace L.toPiece] [BorelSpace L.toPiece] {S : SliceTerm g.isFrame pairTwist}
  {V : Set K} {κ' ϑ : Type} [Fintype ϑ] {X : κ' → Form K} {m : κ' → ℝ} {a : ℝ}
  {l : List (Place L.toPiece)} {P : Perturbation (I := 𝓡 4) L.toPiece.frame pairTwist}
  {C : Insertions L.toPiece.frame (Fin 2 → ℤˣ) (Fin l.length) ϑ ℂ} {Z : Type} [Fintype Z]
  {k : Z → κ'} {z : Z → (Fin 4 → L.toPiece → ℍ[ℝ]) × (Fin l.length → L.toPiece)}
  {ξ : Z → Fin 4 → L.toPiece → ℍ[ℝ]} {w : Z → K → ℍ[ℝ]}

/-- **The charge of a solution on a half without torus ends** is the value of the Chern-Simons
function at its limit, up to multiples of four. -/
theorem TwistedHalf.IsSolutionFamily.exists_charge_eq
    (h : L.IsSolutionFamily S V X m a P C k z ξ w) (hL : L.card = 0)
    (ht : IsTwist g.toFun pairTwist) (hX : ∀ k, IsConnection (𝓡 3) pairTwist (X k))
    (hX0 : ∀ k, starCurvature g (X k) = 0) (v : Z) :
    ∃ n : ℤ, charge L.toPiece.isLocalFrameOn (z v).1 = chernSimons g (X (k v)) + 4 * n := by
  have h1 := h.hasRegularLimit v
  have h2 := h1.isRegularToward.isSolution
  refine L.exists_charge_eq_chernSimons_add ht h2.isConnection h2.integrable ?_ (hX _) (hX0 _)
    ⟨w v, h.mem_gaugeGroup v, 1, one_mem _, fun x _ => rfl, ?_⟩
  · have h3 : {x | 0 < L.time x} = ∅ := eq_empty_of_forall_notMem fun x hx => by
      obtain ⟨n, -⟩ := L.exists_toFun_eq x hx
      exact (Fin.cast hL n).elim0
    refine ⟨1, 0, fun x hx => (h3.subset hx).elim, ?_, 0, fun x hx => (h3.subset hx).elim⟩
    rw [h3, MeasureTheory.Measure.restrict_empty]
    exact MeasureTheory.memLp_measure_zero
  · rw [gaugeTransform_one]
    exact h1.hasExpLimit

omit [T2Space K] [CompactSpace K] in
/-- **The index of a solution** of a family is twice the number of its insertions. -/
theorem TwistedHalf.IsSolutionFamily.two_mul_charge_add_sub
    (h : L.IsSolutionFamily S V X m a P C k z ξ w) (v : Z) :
    2 * charge L.toPiece.isLocalFrameOn (z v).1 + m (k v) - a = 2 * (l.length : ℝ) := by
  classical
  have h1 := ((h.isSolutionSystem (k v) ((2 * l.length - m (k v) + a) / 2) (by
    rw [Fintype.card_fin]
    ring)).1 (z v) (Finset.mem_image_of_mem _ (by simp))).2.2.2.1
  rw [h1]
  ring

end Family

end FurtherProofs.PropertyP
