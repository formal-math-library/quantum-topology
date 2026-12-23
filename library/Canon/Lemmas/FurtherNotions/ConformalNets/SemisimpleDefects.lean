/-
The evaluation and the coevaluation of a finite conformal net are semisimple.
-/
import Canon.ConformalNet.Dual
import Canon.ConformalNet.FullyDualizable
import Canon.Lemmas.ConformalNet.Dual.Double
import Canon.Lemmas.ConformalNet.FiniteSummands
import Canon.Lemmas.ConformalNet.TrivialNet
import Canon.Lemmas.FurtherNotions.ConformalNets.DefectSummand
import Canon.Lemmas.VonNeumann.FactorTypes

/-!
# Semisimple defects from finite nets

A defect whose algebras are those of a finite net on certain intervals, its maps being those of
embeddings of these intervals, is semisimple: the central projections of the net cut it into
irreducible defects. The evaluation and the coevaluation of a finite conformal net are of this kind.

## Main results

* `FurtherNotions.ConformalNets.isSemisimple_defect_of_isFinite`: defects read from a finite net.
* `FurtherNotions.ConformalNets.isSemisimple_of_isEvaluation`: the evaluation.
* `FurtherNotions.ConformalNets.isSemisimple_of_isCoevaluation`: the coevaluation.
-/

open VonNeumannAlgebra ConformalNet

noncomputable section

namespace FurtherNotions.ConformalNets

attribute [local instance] instElementsAddCommMonoid instElementsModule instElementsMul
  instElementsOne instElementsStar instHomCoe instElementsCoe instElementsRepCoe

variable {A B : Net} {D : BicolouredNet A B}

/-- A summand of a defect is irreducible when an isomorphism carries its projection to that of an
irreducible summand of a net. -/
theorem isFactor_summandAlg {C : Net} {I : BiInterval} {K : Interval} (Q : DefectProjections D)
    (P : Net.CentralFamily C) {e : (D.alg I).Elements →⋆ₐ[ℂ] (C.alg K).Elements}
    (he : Function.Bijective e) (hp : e (Q.proj I) = P.proj K)
    (hP : (P.summandAlg K).alg.IsFactor) : (Q.summandAlg I).alg.IsFactor := by
  refine isFactor_iff_isFactorB.2 fun z hz hz' => ?_
  let y : (Q.summandAlg I).Elements := ⟨z, hz⟩
  have hy : ∀ w, Commute w (Q.extend I y) := fun w => Subtype.ext (mem_commutant_iff.1
    (cornerExtend_mem_commutant (Q.proj_mem_centreAlgebra I) (Q.isStarProjection_coe I)
      (c := y) hz') _ w.2)
  obtain ⟨c, hc⟩ := isFactor_iff_isFactorB.1 hP _ (P.projection K (e (Q.extend I y))).2
    (mem_commutant_iff.2 fun g hg => by
      obtain ⟨v, hv⟩ := P.projection_surjective K ⟨g, hg⟩
      obtain ⟨w, rfl⟩ := he.2 v
      have h := congrArg (P.projection K) (((hy w).map e).eq)
      rw [map_mul, map_mul, hv] at h
      exact congrArg Subtype.val h)
  have hc' : P.projection K (e (Q.extend I y)) = c • 1 := Subtype.ext hc
  have h := congrArg (P.extend K) hc'
  rw [P.extend_projection, ← hp, ← map_mul, map_smul, ← P.projection_proj, P.extend_projection,
    (P.isStarProjection K).isIdempotentElem.eq, ← hp, ← map_smul] at h
  have h' := congrArg (Q.projection I) (he.1 h)
  rw [map_mul, Q.projection_extend, Q.projection_proj, mul_one, map_smul, Q.projection_proj] at h'
  exact ⟨c, congrArg Subtype.val h'⟩

/-- **Defects read from a finite net are semisimple**: the algebras are those of the net on certain
intervals and the maps are those of embeddings of these. -/
theorem isSemisimple_defect_of_isFinite {C : Net} (hC : C.IsFinite) (hA : A.SatisfiesAxioms)
    (hB : B.SatisfiesAxioms) (hD : D.IsDefect) {K : BiInterval → Interval}
    (e : ∀ I, (D.alg I).Elements →⋆ₐ[ℂ] (C.alg (K I)).Elements)
    (he : ∀ I, Function.Bijective (e I))
    (hn : ∀ {I J : BiInterval} (f : BiInterval.Emb I J), ∃ G : Interval.Emb (K I) (K J),
      ∀ x, e J (D.map f x) = C.map G (e I x)) : D.IsSemisimple := by
  obtain ⟨n, P, hP, ho, hone⟩ := hC.exists_centralFamily
  choose p hp using fun i I => (he I).2 ((P i).proj (K I))
  let Q : Fin n → DefectProjections D := fun i =>
    { proj := p i
      commute := fun I x => (he I).1 (by
        rw [map_mul, map_mul, hp]
        exact ((P i).commute _ _).eq)
      isStarProjection := fun I => ⟨(he I).1 (by
        rw [map_mul, hp]
        exact ((P i).isStarProjection _).isIdempotentElem.eq), (he I).1 (by
        rw [map_star, hp]
        exact ((P i).isStarProjection _).isSelfAdjoint.star_eq)⟩
      map_proj := fun {I J} f => by
        obtain ⟨G, hG⟩ := hn f
        exact (he J).1 (by rw [hG, hp, hp, (P i).map_proj]) }
  refine ⟨hD, n, fun i => (Q i).summand, fun i I => (Q i).projection I,
    fun i => ⟨(Q i).isDefect_summand hA hB hD, fun I =>
      isFactor_summandAlg (Q i) (P i) (he I) (hp i I) ((hP i).2 _)⟩,
    DefectProjections.bijective_projection Q (fun i j hij I => (he I).1 ?_) fun I => (he I).1 ?_,
    fun i I => ⟨fun f x => (Q i).projection_map f x, fun g x => (Q i).projection_white g x,
      fun g x => (Q i).projection_black g x⟩⟩
  · rw [map_mul, hp, hp, ho i j hij, map_zero]
  · rw [map_sum, map_one, ← hone]
    exact Finset.sum_congr rfl fun i _ => hp i I

variable {T : Net}

/-- **The evaluation of a finite conformal net is semisimple.** -/
theorem isSemisimple_of_isEvaluation (hA : A.IsFinite) (hT : T.SatisfiesAxioms)
    {τ : Net.TensorProduct A A.reverse T} {r : BicolouredNet T Net.trivial}
    (hr : Net.IsEvaluation τ r) (hD : r.IsDefect) : r.IsSemisimple := by
  obtain ⟨e, he, hn, -⟩ := hr
  exact isSemisimple_defect_of_isFinite hA hT Net.isConformal_trivial.toSatisfiesAxioms hD
    (K := fun I => I.mirrorWhite.oriented) (fun I => (e I).toStarAlgHom) he
    fun f => ⟨_, hn f _ f.isWhiteDouble_whiteDouble⟩

/-- **The coevaluation of a finite conformal net is semisimple.** -/
theorem isSemisimple_of_isCoevaluation (hA : A.IsFinite) (hT : T.SatisfiesAxioms)
    {τ : Net.TensorProduct A.reverse A T} {s : BicolouredNet Net.trivial T}
    (hs : Net.IsCoevaluation τ s) (hD : s.IsDefect) : s.IsSemisimple := by
  obtain ⟨e, he, hn, -⟩ := hs
  exact isSemisimple_defect_of_isFinite hA Net.isConformal_trivial.toSatisfiesAxioms hT hD
    (K := fun I => I.mirrorBlack.oriented) (fun I => (e I).toStarAlgHom) he
    fun f => ⟨_, hn f _ f.isBlackDouble_blackDouble⟩

end FurtherNotions.ConformalNets
