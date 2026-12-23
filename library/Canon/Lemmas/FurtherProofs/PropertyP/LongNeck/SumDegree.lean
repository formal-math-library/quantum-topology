/-
The degree of a disjoint union of halves of twisted spaces.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Count.Finite
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.RegularFamily
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.SumJets
import Mathlib.LinearAlgebra.Quotient.Pi

/-!
# The degree of a disjoint union

The index of a finite family of linear maps is the sum of their indices.  Hence the degree of the
disjoint union of finitely many halves of twisted spaces is the sum of their degrees, and so are the
constants in the index on the unions of such halves.

## Main results

* `FurtherProofs.PropertyP.index_eq_sum`: the index of a family.
* `FurtherProofs.PropertyP.TwistedHalf.IsSum.degree_eq_sum`: the degree of a disjoint union.
* `FurtherProofs.PropertyP.TwistedHalf.IsSum.hasUnionIndex_later`: the index on unions.
-/

open scoped Manifold ContDiff Quaternion NNReal
open Set Manifold MeasureTheory Function
open FurtherProofs.PropertyP.Piece (ae_sigma_iff)
open FarTopology.InstantonClosed SpectralFlow
open InstantonFloer.Closed (OrientedFrame)

noncomputable section

namespace FurtherProofs.PropertyP

attribute [local instance] instNormedSpaceRealFormSpace

/-- **The index of a family** of linear maps is the sum of their indices. -/
theorem index_eq_sum {k α X Y : Type*} [Field k] [Fintype α] [AddCommGroup X] [Module k X]
    [AddCommGroup Y] [Module k Y] {E F : α → Type*} [∀ a, AddCommGroup (E a)] [∀ a, Module k (E a)]
    [∀ a, AddCommGroup (F a)] [∀ a, Module k (F a)] {D : X →ₗ[k] Y} {D' : ∀ a, E a →ₗ[k] F a}
    (T : X ≃ₗ[k] ∀ a, E a) (S : Y ≃ₗ[k] ∀ a, F a) (h : ∀ x a, S (D x) a = D' a (T x a))
    (hk : ∀ a, FiniteDimensional k (LinearMap.ker (D' a)))
    (hc : ∀ a, FiniteDimensional k (F a ⧸ LinearMap.range (D' a))) :
    D.index = ∑ a, (D' a).index := by
  classical
  have h1 : LinearMap.ker D ≃ₗ[k] ∀ a, LinearMap.ker (D' a) :=
    { toFun := fun x a => ⟨T x a, by rw [LinearMap.mem_ker, ← h, x.2, map_zero, Pi.zero_apply]⟩
      map_add' := fun x y => by ext; simp
      map_smul' := fun c x => by ext; simp
      invFun := fun y => ⟨T.symm fun a => y a, S.injective (funext fun a => by simp [h])⟩
      left_inv := fun x => by simp
      right_inv := fun y => by simp }
  have h2 : (LinearMap.range D).map (S : Y →ₗ[k] ∀ a, F a) =
      Submodule.pi univ fun a => LinearMap.range (D' a) := by
    ext y
    constructor
    · rintro ⟨_, ⟨x, rfl⟩, rfl⟩ a -
      exact ⟨T x a, (h x a).symm⟩
    · intro hy
      choose x hx using fun a => hy a trivial
      exact ⟨_, ⟨T.symm x, rfl⟩, funext fun a => by simp [h, hx]⟩
  have h3 := (Submodule.Quotient.equiv _ _ S h2).trans
    (Submodule.quotientPi fun a => LinearMap.range (D' a))
  rw [LinearMap.index, h1.finrank_eq, h3.finrank_eq, Module.finrank_pi_fintype,
    Module.finrank_pi_fintype, Nat.cast_sum, Nat.cast_sum, ← Finset.sum_sub_distrib]
  rfl

namespace TwistedHalf

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [MulAction (Fin 2 → ℤˣ) N] {f : Fin 3 → (y : N) → TangentSpace (𝓡 3) y}
  {A : N → Matrix (Fin 4) (Fin 4) ℝ} {c : N → ℍ[ℝ]}

/-- The operator with a weight at a point. -/
private theorem coeFn_weightedOperator (L : TwistedHalf f A c) [MeasurableSpace L.toPiece]
    [BorelSpace L.toPiece] (δ : ℝ)
    (J : TwistedJets (twistForm pairTwist) imaginaryForms L.toPiece.isLocalFrameOn) :
    (L.weightedOperator δ J).1 =ᵐ[frameVolume L.toPiece.frame] fun x =>
      ∑ k, deformationSymbol k ((J.1.1 x).2 k) +
        deformationPotential L.toPiece.isLocalFrameOn 0 x (J.1.1 x).1 +
          symbolAt L.toPiece.frame deformationSymbol (fun x => δ * L.neckTime x) x (J.1.1 x).1 := by
  have h := L.isNeckTimeFunction.isWeightFunction δ
  filter_upwards [Lp.coeFn_add (deformationOperator L.toPiece.isTwist (isConnection_zero _)
      L.memLp_top_deformationPotential_zero J).1 (L.neckTerm δ (twistedValue (twistForm pairTwist)
        imaginaryForms L.toPiece.isLocalFrameOn J)).1,
    coeFn_deformationOperator L.toPiece.isTwist (isConnection_zero _)
      L.memLp_top_deformationPotential_zero J,
    coeFn_twistedField (h.memLp_top L.toPiece.isLocalFrameOn) (h.isTwistedField L.toPiece.isTwist)
      (twistedValue (twistForm pairTwist) imaginaryForms L.toPiece.isLocalFrameOn J),
    SeibergWitten.coeFn_jetValue L.toPiece.isLocalFrameOn J.1] with x h1 h2 h3 h4
  refine h1.trans (congrArg₂ (· + ·) h2 (h3.trans ?_))
  exact congrArg _ h4

variable {α : Type*} [Fintype α] {K : α → Type} [∀ a, TopologicalSpace (K a)]
  [∀ a, ChartedSpace (EuclideanSpace ℝ (Fin 3)) (K a)] [∀ a, MulAction (Fin 2 → ℤˣ) (K a)]
  {e : ∀ a, Fin 3 → (y : K a) → TangentSpace (𝓡 3) y} {B : ∀ a, K a → Matrix (Fin 4) (Fin 4) ℝ}
  {b : ∀ a, K a → ℍ[ℝ]} {L : TwistedHalf f A c} {M : ∀ a, TwistedHalf (e a) (B a) (b a)}
  {φ : ∀ a, K a → N} {j : ∀ a, (M a).toPiece → L.toPiece} [MeasurableSpace L.toPiece]
  [BorelSpace L.toPiece] [∀ a, MeasurableSpace (M a).toPiece] [∀ a, BorelSpace (M a).toPiece]

/-- **The degree of a disjoint union** is the sum of the degrees. -/
theorem IsSum.degree_eq_sum (h : L.IsSum M φ j) {δ : ℝ}
    (hF : ∀ a, ((M a).weightedOperator δ).IsFredholm) : L.degree δ = ∑ a, (M a).degree δ := by
  obtain ⟨T, hT⟩ := Piece.exists_sigma_jets h.isEmbedding h.bijective (twistForm pairTwist)
    imaginaryForms
  obtain ⟨S, hS⟩ := Piece.exists_sigma_lp h.isEmbedding h.bijective (twistForm pairTwist)
    imaginaryForms
  have key : ∀ J a, S (L.weightedOperator δ J) a = (M a).weightedOperator δ (T J a) := fun J a => by
    refine Subtype.ext (Lp.ext ?_)
    filter_upwards [hS (L.weightedOperator δ J) a, (ae_sigma_iff h.isEmbedding h.bijective).1
      (L.coeFn_weightedOperator δ J) a, (M a).coeFn_weightedOperator δ (T J a), hT J a]
      with x h1 h2 h3 h4
    have : Nonempty (M a).toPiece := ⟨x⟩
    obtain ⟨i, hi, his, -, hij⟩ := (h.isEmbedding a).exists_identification
    have hL := L.isNeckTimeFunction.isWeightFunction δ
    have h5 : deformationPotential (M a).toPiece.isLocalFrameOn 0 x =
        deformationPotential L.toPiece.isLocalFrameOn 0 (j a x) :=
      (deformationPotential_comp hij (his ▸ mem_univ x) fun _ => rfl).trans
        (congrArg _ (congrFun hi x))
    have h6 : symbolAt (M a).toPiece.frame deformationSymbol (fun x => δ * (M a).neckTime x) x =
        symbolAt L.toPiece.frame deformationSymbol (fun x => δ * L.neckTime x) (j a x) :=
      Finset.sum_congr rfl fun k _ => by
        rw [(h.isEmbedding a).frameDeriv_comp hL.contMDiff]
        simp only [h.neckTime_eq]
    let F (P Q : FormSpace →L[ℝ] FormSpace) (v : FormSpace × (Fin 4 → FormSpace)) : FormSpace :=
      ∑ k, deformationSymbol k (v.2 k) + P v.1 + Q v.1
    exact h1.trans (h2.trans (.trans (congr (congrArg₂ F h5 h6) h4).symm h3.symm))
  exact index_eq_sum T.toLinearEquiv S.toLinearEquiv key (fun a => (hF a).finite_ker)
    fun a => (hF a).finite_coker

/-- **The index on unions of disjoint unions**: the constants of the parts are added. -/
theorem IsSum.hasUnionIndex_later [IsManifold (𝓡 3) ∞ N] [CompactSpace N] [MeasurableSpace N]
    [BorelSpace N] [T2Space N] [Nonempty N] {o : Manifold.Orientation (𝓡 3) N}
    {f : OrientedFrame o} {A' : N → Matrix (Fin 4) (Fin 4) ℝ} {L : TwistedHalf f.toFun A c}
    {j : ∀ a, (M a).toPiece → L.toPiece} [MeasurableSpace L.toPiece] [BorelSpace L.toPiece]
    (h : L.IsSum M φ j) {β : Type*} [Fintype β] {K' : β → Type} [∀ r, TopologicalSpace (K' r)]
    [∀ r, ChartedSpace (EuclideanSpace ℝ (Fin 3)) (K' r)] [∀ r, MulAction (Fin 2 → ℤˣ) (K' r)]
    {e' : ∀ r, Fin 3 → (y : K' r) → TangentSpace (𝓡 3) y}
    {B' : ∀ r, K' r → Matrix (Fin 4) (Fin 4) ℝ} {b' : ∀ r, K' r → ℍ[ℝ]}
    {R : TwistedHalf (fun i y => -f.toFun i y) A' c} {M' : ∀ r, TwistedHalf (e' r) (B' r) (b' r)}
    {φ' : ∀ r, K' r → N} {j' : ∀ r, (M' r).toPiece → R.toPiece} [MeasurableSpace R.toPiece]
    [BorelSpace R.toPiece] [∀ r, MeasurableSpace (M' r).toPiece] [∀ r, BorelSpace (M' r).toPiece]
    (h' : R.IsSum M' φ' j') {ht : IsTwist f.toFun pairTwist} {δ : ℝ}
    (hδ : Function.Injective (perturbed (twistedValue (twistForm pairTwist) imaginaryForms
      f.isFrame) (sliceOperator ht f.isFrame) (δ • ContinuousLinearMap.id ℝ _)))
    (hF : ∀ a, ((M a).weightedOperator δ).IsFredholm)
    (hF' : ∀ r, ((M' r).weightedOperator (-δ)).IsFredholm) (d d' : ℝ≥0) :
    (L.later d).HasUnionIndex (R.later d') (∑ a, -((M a).degree δ : ℝ))
      (∑ r, -((M' r).degree (-δ) : ℝ)) := by
  have h1 := TwistedHalf.hasUnionIndex_later L R hδ d d'
  rwa [h.degree_eq_sum hF, h'.degree_eq_sum hF', Int.cast_sum, Int.cast_sum,
    ← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib] at h1

end TwistedHalf

end FurtherProofs.PropertyP
