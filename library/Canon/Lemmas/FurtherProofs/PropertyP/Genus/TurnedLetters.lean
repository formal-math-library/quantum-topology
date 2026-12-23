/-
Solutions with one insertion on tubes over the neck of genus two.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.EndCharge
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.NetUnion
import Canon.Lemmas.FurtherProofs.PropertyP.Neck.MovedLevel
import Canon.Lemmas.FurtherProofs.PropertyP.Neck.NextSigns

/-!
# Letters

A half of a twisted space has two ends, which are copies of the neck of genus two.  The term on each
end is one of two opposite terms.  Then the critical point at the end of a solution with one
insertion, at which the index is as small as possible, is determined by that at its start.

## Main definition

* `FurtherProofs.PropertyP.HasSignLevels`: the critical points for two opposite terms.

## Main results

* `FurtherProofs.PropertyP.HasSignLevels.eq_nextSigns`: the limits.
* `FurtherProofs.PropertyP.IsFramedNeck.hasSignLevels`: the terms of the loops.
-/

open scoped Manifold ContDiff Quaternion NNReal
open Set Manifold Function

noncomputable section

namespace FurtherProofs.PropertyP

open FarTopology.InstantonClosed
open InstantonFloer.Closed (Form OrientedFrame chernSimons matForm starCurvature)

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {o : Manifold.Orientation (𝓡 3) N} {f : OrientedFrame o}
  [MeasurableSpace N] [BorelSpace N] [T2Space N] [CompactSpace N] [MulAction (Fin 2 → ℤˣ) N]
  {d d' : Fin 3 → Fin 2 → ℤˣ} {up low : ℝ × ℂ → N}
  (hN : IsFramedNeck (𝓡 3) f.toFun pairTwist d d' up low)

section Level

variable {K : ↥(twistedLp (twistForm pairTwist) imaginaryForms 2 (frameVolume f.toFun)) →L[ℝ]
    ↥(twistedLp (twistForm pairTwist) imaginaryForms 2 (frameVolume f.toFun))} (hK : K ∈ symmOps _)
include hK

/-- The level of the trivial connection for a term and its opposite. -/
private theorem level_zero_eq {κ : Fin 2 → ℝ → ℝ → ℝ} (hκ : IsLoopProfile κ)
    (hκ' : IsSmallProfile κ) (h0 : ∀ k t r, 0 ≤ κ k t r) :
    (hN.term f.isFrame (hκ.const_mul fun _ => -1)).level hN.isTwist K (isConnection_zero _) =
      (hN.term f.isFrame hκ).level hN.isTwist K (isConnection_zero _) + 2 := by
  have h1 := hN.isTwist.isNeckFrame_zero f.isFrame d d' up low
  have h2 := hN.level_eq_boundedFlow (isConnection_zero _) h1 (hκ := hκ) hK
  have h3 := hN.level_eq_boundedFlow (isConnection_zero _) h1
    (hκ := hκ.const_mul fun _ => -1) hK
  have h4 : ∑ k, loopSign 1 k • hN.loopOperator (hκ.const_mul fun _ => -1) k =
      ∑ k, loopSign (-1) k • hN.loopOperator hκ k := Finset.sum_congr rfl fun k _ => by
    rw [hN.loopOperator_const_mul (hκ := hκ) (fun _ => -1), smul_smul]
    simp [loopSign]
  rw [hN.boundedFlow_eq_add hK h0 hκ'] at h2
  refine h3.trans ((congrArg Int.cast ((congrArg (boundedFlow _ _ K) h4).trans
    (hN.boundedFlow_eq_add hK h0 hκ'))).trans ?_)
  rw [h2]
  simp

/-- **The levels of the critical points** for a term and its opposite are given by the numbers of
signs which are that of the term. -/
theorem IsFramedNeck.exists_level_eq_card {κ : ℤˣ → Fin 2 → ℝ → ℝ → ℝ}
    {hκ : ∀ σ, IsLoopProfile (κ σ)} (hκ' : IsSmallProfile (κ 1)) (hκ0 : ∀ k t r, κ 1 k t r ≤ 0)
    (hκ1 : ∀ k t r, κ (-1) k t r = -κ 1 k t r) {x : (Fin 3 → ℤˣ) → Form N}
    (hx : ∀ s, IsConnection (𝓡 3) pairTwist (x s))
    (h : ∀ s, ∃ g g', IsNeckFrame f.isFrame pairTwist d d' up low (x s) s g g') :
    ∃ c : ℝ, ∀ σ s, (hN.term f.isFrame (hκ σ)).level hN.isTwist K (hx s) =
      c + Finset.card {k : Fin 2 | s (![1, 0] k) = σ} := by
  have h1 : ∀ k t r, 0 ≤ κ (-1) k t r := fun k t r => by
    rw [hκ1]
    exact neg_nonneg.2 (hκ0 k t r)
  have h2 : IsSmallProfile (κ (-1)) := by
    have h2 := hκ'.const_mul (c := fun _ => -1) fun _ => by simp
    rwa [show (fun k t r => -1 * κ 1 k t r) = κ (-1) from
      funext fun k => funext fun t => funext fun r => by rw [hκ1, neg_one_mul]] at h2
  have h3 : ∀ {κ₀ : Fin 2 → ℝ → ℝ → ℝ} (h₀ : IsLoopProfile κ₀),
      (κ₀ = fun k t r => -1 * κ (-1) k t r) →
        (hN.term f.isFrame h₀).level hN.isTwist K (isConnection_zero _) =
          (hN.term f.isFrame (hκ (-1))).level hN.isTwist K (isConnection_zero _) + 2 := by
    rintro _ _ rfl
    exact level_zero_eq hN hK (hκ (-1)) h2 h1
  refine ⟨(hN.term f.isFrame (hκ (-1))).level hN.isTwist K (isConnection_zero _), fun σ s => ?_⟩
  obtain ⟨g, g', hs⟩ := h s
  rcases Int.units_eq_one_or σ with rfl | rfl
  · have h4 : Finset.card {k : Fin 2 | s (![1, 0] k) = -1} +
        Finset.card {k : Fin 2 | s (![1, 0] k) = 1} = 2 := by
      clear hs
      revert s
      decide
    have h5 : (Finset.card {k : Fin 2 | s (![1, 0] k) = -1} : ℝ) +
        Finset.card {k : Fin 2 | s (![1, 0] k) = 1} = 2 := by exact_mod_cast h4
    rw [hN.level_eq_of_nonpos (hx s) hs hK hκ0 hκ', h3 (hκ 1) (funext fun k => funext fun t =>
      funext fun r => by rw [hκ1]; ring)]
    linarith
  · exact hN.level_eq (hx s) hs hK h1 h2

end Level

section Letters

variable {T : ℤˣ → NeckTerm f.isFrame (Fin 3 → ℤˣ)}

variable (T) in
/-- **The critical points for two opposite terms** `T σ` on a neck of genus two are flat.  The
values of the Chern-Simons function and the levels are given by the signs. -/
structure HasSignLevels : Prop where
  starCurvature_eq_zero (σ : ℤˣ) (s : Fin 3 → ℤˣ) : starCurvature f ((T σ).point s) = 0
  exists_chernSimons_eq (σ : ℤˣ) (s : Fin 3 → ℤˣ) :
    ∃ i : ℤ, (Odd i ↔ s 2 = -1) ∧ chernSimons f ((T σ).point s) = 2 * i
  exists_level_eq : ∃ c : ℝ, ∀ σ s, (T σ).level s = c + Finset.card {k : Fin 2 | s (![1, 0] k) = σ}

omit [T2Space N] in
/-- **The limits of solutions with one insertion** between the terms `T (σ 1)` and `T (σ (-1))`. -/
theorem HasSignLevels.eq_nextSigns (hT : HasSignLevels T) {ϑ : Type} [Fintype ϑ]
    {p : NetPiece ϑ N ℤˣ (Fin 3 → ℤˣ)} {A : ℤˣ → N → Matrix (Fin 4) (Fin 4) ℝ} {c : ℤˣ → N → ℍ[ℝ]}
    (hp : p.HasEnds f.toFun (fun s => -s) A c) (hc : p.half.card = 0) (hl : p.places.length = 1)
    {r : ℝ≥0} {σ : ℤˣ → ℤˣ} {V : Set N}
    (h : p.IsRegular r (fun s => -s) (fun s => T (σ s)) V 0) (v : p.solutions) :
    p.point v 1 1 = p.point v 1 0 ∧
      p.point v (-1) = nextSigns (σ 1) (σ (-1)) (p.point v 1) := by
  obtain ⟨S, X, hX, ⟨ht, -⟩, hS, hF⟩ := h
  obtain ⟨o', ⟨e, he, he'⟩, hF'⟩ := exists_orientedFrame p.isFrame
  obtain rfl : e = p.frame := hF'
  have hneg : ∀ s : ℤˣ, (((-s : ℤˣ) : ℤ) : ℝ) = -((s : ℤ) : ℝ) := fun s => by
    rw [Units.val_neg, Int.cast_neg]
  have hχ : ∀ s : ℤˣ, IsFrameEmbedding (𝓡 3) (𝓡 3) (Fin 2 → ℤˣ)
      (fun i y => -((s : ℤ) : ℝ) • f.toFun i y) p.frame (p.copy s) := fun s => by
    simpa only [hneg] using hp.isFrameEmbedding s
  have hXx : ∀ k (s : ℤˣ) i y, X k i (p.copy s y) =
      -((s : ℤ) : ℝ) • (T (σ s)).point (k s) i y := fun k s i y => by
    rw [hX.form_eq, hneg]
  have hXc : ∀ k, IsConnection (𝓡 3) pairTwist (X k) := fun k => (hS.isQuietSystem.isCritical k).1
  obtain ⟨n, hn⟩ := hF.exists_charge_eq (g := ⟨p.frame, he, he'⟩) hc ht hXc (fun k =>
    starCurvature_eq_zero_of_ends (g := ⟨p.frame, he, he'⟩) hχ hp.bijective (hXc k) (hXx k)
      fun s => hT.starCurvature_eq_zero _ _) v
  rw [chernSimons_eq_sub (g := ⟨p.frame, he, he'⟩) hχ hp.bijective (hXc _) (hXx _)] at hn
  obtain ⟨c, hc⟩ := hT.exists_level_eq
  obtain ⟨i, hi, hi'⟩ := hT.exists_chernSimons_eq (σ 1) (p.point v 1)
  obtain ⟨j, hj, hj'⟩ := hT.exists_chernSimons_eq (σ (-1)) (p.point v (-1))
  have h2 := hF.two_mul_charge_add_sub (g := ⟨p.frame, he, he'⟩) v
  refine PropertyP.eq_nextSigns (m := n) hi hj ?_
  rw [hn, hi', hj', hl, UnitsInt.univ, Finset.sum_pair (by decide), hc, hc] at h2
  have h4 : ((2 * (2 * j - 2 * i + 4 * n) +
      (Finset.card {k : Fin 2 | p.point v (-1) (![1, 0] k) = σ (-1)} -
        Finset.card {k : Fin 2 | p.point v 1 (![1, 0] k) = σ 1} : ℤ) : ℤ) : ℝ) = 2 := by
    push_cast at h2 ⊢
    linarith
  exact_mod_cast h4


/-- **The terms of the loops** on the neck of genus two in any frame `f`. -/
theorem IsFramedNeck.hasSignLevels {e : OrientedFrame o}
    (hN : IsFramedNeck (𝓡 3) e.toFun pairTwist d d' up low) {ht : IsTwist f.toFun pairTwist}
    {κ : ℤˣ → Fin 2 → ℝ → ℝ → ℝ} {hκ : ∀ σ, IsLoopProfile (κ σ)} (hκ' : IsSmallProfile (κ 1))
    (hκ0 : ∀ k t r, κ 1 k t r ≤ 0) (hκ1 : ∀ k t r, κ (-1) k t r = -κ 1 k t r)
    {x : (Fin 3 → ℤˣ) → Form N} (hx : ∀ s, IsConnection (𝓡 3) pairTwist (x s))
    (hx' : ∀ s, IsConnection (𝓡 3) pairTwist (matForm (e.transition f) (x s)))
    (h : ∀ s, ∃ g g', IsNeckFrame e.isFrame pairTwist d d' up low (x s) s g g')
    {K₀ : ↥(twistedLp (twistForm pairTwist) imaginaryForms 2 (frameVolume f.toFun)) →L[ℝ]
      ↥(twistedLp (twistForm pairTwist) imaginaryForms 2 (frameVolume f.toFun))}
    (hK₀ : K₀ ∈ symmOps _) (hT : ∀ σ s, (T σ).point s = matForm (e.transition f) (x s))
    (hT' : ∀ σ s, (T σ).level s =
      ((hN.term e.isFrame (hκ σ)).moved hN.isTwist ht).level ht K₀ (hx' s)) :
    HasSignLevels T where
  starCurvature_eq_zero σ s := by
    obtain ⟨g, g', hs⟩ := h s
    obtain ⟨F, hF, -, -⟩ := hs.exists_isTrivialisation hN.toIsGenusTwoNeck hN.isTwist (hx s)
    rw [hT]
    exact (hF.matForm f).starCurvature_eq_zero (hx' s)
  exists_chernSimons_eq σ s := by
    obtain ⟨g, g', hs⟩ := h s
    obtain ⟨i, hi, hi'⟩ := hs.exists_chernSimons_eq hN.toIsGenusTwoNeck hN.isTwist
      hN.toIsNeckTwist (hx s)
    rw [IsKleinFour.card_four] at hi
    push_cast at hi
    refine ⟨i, hi', ?_⟩
    rw [hT, chernSimons_matForm e f fun i => ⟨(hx s i).1, (hx s i).2.1⟩]
    linarith
  exists_level_eq := by
    obtain ⟨c, hc⟩ := hN.exists_level_eq_card (K := 0) zero_mem_symmOps (hκ := hκ) hκ' hκ0 hκ1 hx h
    obtain ⟨c', hc'⟩ := hN.exists_level_moved_eq (ht := ht) (hκ := hκ) (K := 0) hκ' hκ0 hκ1
      zero_mem_symmOps hK₀
    refine ⟨c + c', fun σ s => ?_⟩
    obtain ⟨g, g', hs⟩ := h s
    rw [hT', hc' σ (hx s) (hx' s) hs, hc]
    ring

end Letters

end FurtherProofs.PropertyP
