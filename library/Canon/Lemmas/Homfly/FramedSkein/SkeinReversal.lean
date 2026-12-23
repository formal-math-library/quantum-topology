/-
Reversing all the components of links as a map of the framed HOMFLYPT skein.
-/
import Canon.Homfly.FramedSkein
import Canon.Lemmas.Manifold.SmoothDomain
import Canon.Lemmas.Homfly.FramedSkein.Reversal

/-!
# Reversing all components

Reversing every component of a link respects isotopy and the three relations of the framed
HOMFLYPT skein: a half turn of the ball of a crossing, of a twist or of a trivial circle brings
the reversed pieces to the standard ones.

## Main results

* `Homfly.FramedSkein.exists_reverse`: the linear map which reverses all components.
-/

noncomputable section

open scoped Manifold ContDiff
open Skein

namespace Homfly

/-- The half turn about the axis with the given number. -/
def halfTurnAxis (k : Fin 3) : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) where
  toFun q := WithLp.toLp 2 fun l => if l = k then q l else -q l
  map_add' q q' := by
    ext l
    by_cases h : l = k <;> simp [h, add_comm]
  map_smul' r q := by
    ext l
    by_cases h : l = k <;> simp [h]

/-- The coordinates of a point after a half turn. -/
theorem halfTurnAxis_apply (k : Fin 3) (q : EuclideanSpace ℝ (Fin 3)) (l : Fin 3) :
    halfTurnAxis k q l = if l = k then q l else -q l :=
  rfl

/-- A half turn is an involution. -/
theorem halfTurnAxis_halfTurnAxis (k : Fin 3) (q : EuclideanSpace ℝ (Fin 3)) :
    halfTurnAxis k (halfTurnAxis k q) = q := by
  ext l
  by_cases h : l = k <;> simp [halfTurnAxis_apply, h]

/-- A half turn keeps the orientation. -/
theorem det_halfTurnAxis (k : Fin 3) : 0 < LinearMap.det (halfTurnAxis k) := by
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis, Matrix.det_fin_three]
  fin_cases k <;> simp [LinearMap.toMatrix_apply, halfTurnAxis_apply]

/-- The image of the standard ball after a half turn. -/
theorem image_halfTurnAxis_standardBall (k : Fin 3) :
    halfTurnAxis k '' standardBall = standardBall := by
  have h : ∀ q ∈ standardBall, halfTurnAxis k q ∈ standardBall := fun q hq l => by
    by_cases hl : l = k <;> simp [halfTurnAxis_apply, hl, hq _]
  exact Set.Subset.antisymm (Set.image_subset_iff.2 h)
    fun q hq => ⟨_, h q hq, halfTurnAxis_halfTurnAxis k q⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {o : Manifold.Orientation I M}

/-- A half turn of an oriented ball is an oriented ball. -/
theorem isOrientedBall_halfTurnAxis {φ : EuclideanSpace ℝ (Fin 3) → M}
    (hφ : IsOrientedBall o φ) (k : Fin 3) : IsOrientedBall o (φ ∘ halfTurnAxis k) := by
  set L := LinearMap.toContinuousLinearMap (halfTurnAxis k) with hL
  refine ⟨hφ.1.comp (L.contDiff (n := ∞)).contMDiff, fun x => ?_, fun p hp q hq he => ?_⟩
  · exact Manifold.Orientation.PreservesAt.comp (hφ.2.1 (L x))
      (Manifold.Orientation.preservesAt_ofModel_of_det_pos _ (by
        rw [show (⇑(halfTurnAxis k)) = ⇑L from rfl, L.fderiv]
        exact det_halfTurnAxis k))
      (hφ.1.mdifferentiableAt (by simp))
      ((L.contDiff (n := ∞)).contMDiff.mdifferentiableAt (by simp))
  · have h := hφ.2.2 ((image_halfTurnAxis_standardBall k).le ⟨p, hp, rfl⟩)
      ((image_halfTurnAxis_standardBall k).le ⟨q, hq, rfl⟩) he
    rw [← halfTurnAxis_halfTurnAxis k p, ← halfTurnAxis_halfTurnAxis k q, h]

omit [TopologicalSpace M] in
/-- Reversal does not change the set of a family of bands. -/
theorem bandSet_reverse {n : ℕ} (b : Fin n → ℝ × ℝ → M) :
    bandSet (fun i p => b i (-p.1, p.2)) = bandSet b := by
  ext x
  constructor <;> rintro ⟨i, s, t, ht, rfl⟩
  · exact ⟨i, -s, t, ht, rfl⟩
  · exact ⟨i, -s, t, ht, by simp⟩

omit [TopologicalSpace M] in
/-- Reversed bands run along reversed bands. -/
theorem RunsAlong.reverse {n m : ℕ} {U : Set M} {b : Fin n → ℝ × ℝ → M}
    {b' : Fin m → ℝ × ℝ → M} (h : RunsAlong U b b') :
    RunsAlong U (fun i p => b i (-p.1, p.2)) fun i p => b' i (-p.1, p.2) := by
  intro i s hs
  obtain ⟨j, ε, ρ, hε, hρ, he⟩ := h i (-s) hs
  refine ⟨j, ε, fun u => -ρ (-u), hε, fun u hu w hw huw => ?_, fun u hu => ?_⟩
  · exact neg_lt_neg (hρ ⟨by linarith [hw.2], by linarith [hw.1]⟩
      ⟨by linarith [hu.2], by linarith [hu.1]⟩ (neg_lt_neg huw))
  · simpa using he (-u) ⟨by linarith [hu.2], by linarith [hu.1]⟩

/-- The reversal of a triple is a triple. -/
theorem IsFramedSkeinTriple.reverse {n m : ℕ} {bp bm : Fin n → ℝ × ℝ → M}
    {bz : Fin m → ℝ × ℝ → M} (h : IsFramedSkeinTriple o bp bm bz) :
    IsFramedSkeinTriple o (fun i p => bp i (-p.1, p.2)) (fun i p => bm i (-p.1, p.2))
      fun i p => bz i (-p.1, p.2) := by
  obtain ⟨φ, hφ, hp, hm, hz, ⟨i, t₀, c, e, hc, he, hover⟩, ⟨j, t₁, c', e', hc', he', hunder⟩,
    h1, h2, h3, h4, h5, h6⟩ := h
  have hball : (φ ∘ halfTurnAxis 2) '' standardBall = φ '' standardBall := by
    rw [Set.image_comp, image_halfTurnAxis_standardBall]
  have hset : ∀ S : Set (EuclideanSpace ℝ (Fin 3)), (∀ q ∈ S, halfTurnAxis 2 q ∈ S) →
      (φ ∘ halfTurnAxis 2) '' (S ∩ standardBall) = φ '' (S ∩ standardBall) := fun S hS => by
    rw [Set.image_comp]
    congr 1
    ext q
    constructor
    · rintro ⟨p, ⟨hpS, hpB⟩, rfl⟩
      exact ⟨hS p hpS, (image_halfTurnAxis_standardBall 2).le ⟨p, hpB, rfl⟩⟩
    · exact fun ⟨hqS, hqB⟩ => ⟨_, ⟨hS q hqS, (image_halfTurnAxis_standardBall 2).le ⟨q, hqB, rfl⟩⟩,
        halfTurnAxis_halfTurnAxis 2 q⟩
  have hcross : ∀ q ∈ crossingTangle, halfTurnAxis 2 q ∈ crossingTangle := fun q hq => by
    simpa [crossingTangle, halfTurnAxis_apply, hill] using hq
  have hzero : ∀ q ∈ zeroSmoothing, halfTurnAxis 2 q ∈ zeroSmoothing := fun q hq => by
    have h0 : halfTurnAxis 2 q 0 = -q 0 := rfl
    have h1 : halfTurnAxis 2 q 1 = -q 1 := rfl
    have h2 : halfTurnAxis 2 q 2 = q 2 := rfl
    simp only [zeroSmoothing, Set.mem_ofPred_eq, h0, h1, h2] at hq ⊢
    rw [show -q 1 - -q 0 = -(q 1 - q 0) by ring, abs_neg, show -q 0 + -q 1 = -(q 0 + q 1) by ring,
      smoothAbs, neg_mul_neg]
    exact hq
  refine ⟨φ ∘ halfTurnAxis 2, isOrientedBall_halfTurnAxis hφ 2, hp.comp_reverse, hm.comp_reverse,
    hz.comp_reverse, ⟨i, -t₀, c, -e, hc, by rwa [abs_neg], fun t ht s hs => ?_⟩,
    ⟨j, -t₁, c', -e', hc', by rwa [abs_neg], fun t ht s hs => ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h := hover (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩ (-s)
      ⟨by linarith [hs.2], by linarith [hs.1]⟩
    have hs' : ∀ x : ℝ, -(-t₀ + c * x) = t₀ + c * -x := fun x => by ring
    simp only [hs', Function.comp_apply, show -e * s = e * -s by ring]
    refine ⟨h.1.trans (congrArg φ ?_), h.2.trans (congrArg φ ?_)⟩ <;>
      · ext l
        fin_cases l <;>
          simp [overStrip, oppositeUnderStrip, halfTurnAxis_apply, hill, neg_div]
  · have h := hunder (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩ (-s)
      ⟨by linarith [hs.2], by linarith [hs.1]⟩
    have hs' : ∀ x : ℝ, -(-t₁ + c' * x) = t₁ + c' * -x := fun x => by ring
    simp only [hs', Function.comp_apply, show -e' * s = e' * -s by ring]
    refine ⟨h.1.trans (congrArg φ ?_), h.2.trans (congrArg φ ?_)⟩ <;>
      · ext l
        fin_cases l <;>
          simp [underStrip, oppositeOverStrip, halfTurnAxis_apply, hill, neg_div]
  · rw [bandSet_reverse, hball, hset _ hcross, h1]
  · intro k s t ht hs
    rw [hball] at hs
    exact h2 k (-s) t ht hs
  · rw [bandSet_reverse, hball, hset _ hzero, h3]
  · rw [bandSet_reverse, bandSet_reverse, hball, h4]
  · rw [hball]; exact h5.reverse
  · rw [hball]; exact h6.reverse

omit [IsManifold I ∞ M] in
/-- Reversal respects isotopy of bands. -/
theorem orientedLinkClass_reverse {n n' : ℕ} {b : Fin n → ℝ × ℝ → M}
    {b' : Fin n' → ℝ × ℝ → M} {hb : IsBandFamily I b} {hb' : IsBandFamily I b'}
    (h : OrientedLinkClass.mk b hb = OrientedLinkClass.mk b' hb') :
    OrientedLinkClass.mk _ hb.comp_reverse = OrientedLinkClass.mk _ hb'.comp_reverse := by
  let r : OrientedFramedLink I M → OrientedLinkClass I M :=
    fun L => OrientedLinkClass.mk _ L.2.2.comp_reverse
  suffices hr : ∀ L L' : OrientedFramedLink I M, OrientedFramedLink.Isotopic L L' → r L = r L' from
    hr ⟨n, b, hb⟩ ⟨n', b', hb'⟩ (Quotient.exact h)
  intro L L' hL
  induction hL with
  | rel L L' hLL =>
    obtain ⟨F, σ, e, hF, hfam, he, h0, h1⟩ := hLL
    refine Quotient.sound (Relation.EqvGen.rel _ _ ⟨fun u i p => F u i (-p.1, p.2), σ, e,
      fun i => ?_, fun u hu => (hfam u hu).comp_reverse, he, ?_, fun i s t => h1 i (-s) t⟩)
    · exact (hF i).comp (contMDiff_iff_contDiff.2
        (contDiff_fst.prodMk ((contDiff_fst.comp contDiff_snd).neg.prodMk
          (contDiff_snd.comp contDiff_snd))))
    · funext i p
      exact congrFun (congrFun h0 i) (-p.1, p.2)
  | refl L => rfl
  | symm L L' _ ih => exact ih.symm
  | trans L L' L'' _ _ ih ih' => exact ih.trans ih'

namespace FramedSkein

variable {R : Type*} [CommRing R] {a z δ : R}

/-- **Reversing all components is a linear map of the skein.** -/
theorem exists_reverse : ∃ Φ : FramedSkein o a z δ →ₗ[R] FramedSkein o a z δ,
    ∀ (n : ℕ) (b : Fin n → ℝ × ℝ → M) (hb : IsBandFamily I b),
      Φ (mk o a z δ b hb) = mk o a z δ _ hb.comp_reverse := by
  classical
  let f : OrientedLinkClass I M → FramedSkein o a z δ := Quotient.lift
    (fun L => mk o a z δ _ L.2.2.comp_reverse) fun L L' h => mk_congr o a z δ
      (orientedLinkClass_reverse (hb := L.2.2) (hb' := L'.2.2) (Quotient.sound h))
  refine ⟨lift f (fun n m bp bm bz hp hm hz h => mk_triple _ _ _ h.reverse) ?_ ?_,
    fun n b hb => lift_mk f _ _ _ b hb⟩
  · rintro n b k c hb hc ⟨hb', hc', ⟨ρ, hρ, hρs⟩, L, L', hL, hL', htw⟩
    have e : (fun i p => Function.update b k c i (-p.1, p.2)) =
        Function.update (fun i (p : ℝ × ℝ) => b i (-p.1, p.2)) k fun p => c (-p.1, p.2) := by
      funext i p
      rcases eq_or_ne i k with rfl | hi
      · simp
      · simp [hi]
    have hc'' : IsBandFamily I
        (Function.update (fun i (p : ℝ × ℝ) => b i (-p.1, p.2)) k fun p => c (-p.1, p.2)) :=
      e ▸ hc.comp_reverse
    refine (mk_congr o a z δ (hb' := hc'') (by congr 1)).trans
      (mk_twist hb.comp_reverse hc'' ⟨hb.comp_reverse, hc'', ⟨fun s => -ρ (-s), fun s s' h => ?_,
        fun s => by simpa using hρs (-s)⟩, L, L', ?_, ?_, htw⟩)
    · exact neg_lt_neg (hρ (neg_lt_neg h))
    · rw [bandSet_reverse, hL]
    · rw [← e, bandSet_reverse, hL']
  · intro n b φ hb hb' hφ hd
    have e : (fun i (p : ℝ × ℝ) => Fin.append b (circleBand φ) i (-p.1, p.2)) =
        Fin.append (fun i p => b i (-p.1, p.2)) (circleBand (φ ∘ halfTurnAxis 0)) := by
      funext i p
      induction i using Fin.addCases with
      | left i => simp
      | right i =>
        simp only [Fin.append_right, circleBand, Function.comp_apply]
        refine congrArg φ ?_
        ext l
        fin_cases l <;> simp [flatRing, halfTurnAxis_apply]
    have hb'' : IsBandFamily I
        (Fin.append (fun i (p : ℝ × ℝ) => b i (-p.1, p.2))
          (circleBand (φ ∘ halfTurnAxis 0))) := e ▸ hb'.comp_reverse
    refine (mk_congr o a z δ (hb' := hb'') (by congr 1)).trans
      (mk_circle hb.comp_reverse hb'' (isOrientedBall_halfTurnAxis hφ 0) ?_)
    rwa [Set.image_comp, image_halfTurnAxis_standardBall, bandSet_reverse]

end FramedSkein

end Homfly
