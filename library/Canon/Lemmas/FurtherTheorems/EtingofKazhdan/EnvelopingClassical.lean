/-
The classical laws in the enveloping algebra of a Lie bialgebra over the power series ring.
-/
import Canon.Lemmas.FurtherTheorems.EtingofKazhdan.EnvelopingModel
import Canon.Lemmas.FurtherTheorems.EtingofKazhdan.EnvelopingRealisation
import Canon.Lemmas.FurtherTheorems.EtingofKazhdan.SeriesTruncation
import Canon.Lemmas.FurtherTheorems.EtingofKazhdan.TermRealisation

/-!
# Classical laws in the enveloping algebra

The structure maps of the enveloping algebra of a Lie bialgebra over `k⟦ħ⟧` satisfy all laws that
hold for the constant terms of deformed Hopf monoids: modulo `ħⁿ` the enveloping algebra is a
quotient of the enveloping algebra of a Lie bialgebra over `k⟦ħ⟧ ⧸ ħⁿ`, which has a quantisation.

## Main results

* `FurtherTheorems.EtingofKazhdan.Enveloping.isClassical_maps`: the classical laws.
-/

noncomputable section

universe u v

open CategoryTheory MonoidalCategory FormalHom
open FormalHom.SeriesModule (envObj)
open scoped TensorProduct PowerSeries Polynomial MonObj

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

namespace FurtherTheorems.EtingofKazhdan

/-- The realisation by constant terms is strong. -/
theorem isStrong_constantRealisation (K : Type u) [CommRing K] :
    (constantRealisation.{u, v} K).IsStrong where
  tensorMap_bijective X Y := by
    have h : (constantRealisation K).tensorMap X Y = LinearMap.id :=
      TensorProduct.ext' fun x y => rfl
    rw [h]
    exact Function.bijective_id
  one_bijective := by
    refine ⟨fun c d h => ?_, fun c => ⟨c.down, ?_⟩⟩
    · exact (mul_one c).symm.trans ((congrArg ULift.down h).trans (mul_one d))
    · exact ULift.down_injective (mul_one c.down)

variable {k : Type u} [CommRing k]

/-- The realisation by formal series is linear over the power series. -/
theorem seriesRealisation_map_smul {V W : SeriesModule.{u, v} k} (p : k⟦X⟧) (f : V ⟶ W)
    (x : (seriesRealisation k).obj V) :
    (seriesRealisation k).map (p • f) x = p • (seriesRealisation k).map f x :=
  LinearMap.congr_fun (Series.ofHom_comp (FormalHom.scalar W.carrier p) f.series) x

variable [Algebra ℚ k]

/-- The realisation by series modulo `ħⁿ` is linear over the rational numbers. -/
theorem truncRealisation_map_smul {V W : SeriesModule.{u, v} k} {n : ℕ} (r : ℚ) (f : V ⟶ W)
    (x : (truncRealisation k n).obj V) :
    (truncRealisation k n).map ((Polynomial.C r : ℚ[X]) • f) x =
      algebraMap ℚ (TruncSeries k n) r • (truncRealisation k n).map f x := by
  obtain ⟨x, rfl⟩ := Realisation.quotientMk_surjective _ _ x
  rw [Realisation.map_quotientMk, Realisation.map_quotientMk, polynomial_smul,
    seriesRealisation_map_smul, map_smulₛₗ]
  congr 1
  exact RingHom.congr_fun (Subsingleton.elim ((Ideal.Quotient.mk _).comp
    ((polynomialToSeries ℚ k).comp Polynomial.C)) (algebraMap ℚ (TruncSeries k n))) r

/-- The realisation by constant terms forgets the variable. -/
theorem constantRealisation_map_smul {V W : SeriesModule.{u, v} k} (p : ℚ[X]) (f : V ⟶ W)
    (x : (constantRealisation k).obj V) :
    (constantRealisation k).map (p • f) x =
      algebraMap ℚ k (p.coeff 0) • (constantRealisation k).map f x := by
  refine (congrArg (fun f => f x) (SeriesModule.series_smul_apply (polynomialToSeries ℚ k p) f
    0)).trans ?_
  rw [Finset.Nat.antidiagonal_zero, Finset.sum_singleton]
  have h : PowerSeries.coeff 0 (polynomialToSeries ℚ k p) = algebraMap ℚ k (p.coeff 0) := by
    simp [polynomialToSeries]
  rw [h]
  rfl

/-- The realisation by constant terms kills the multiples of the variable. -/
theorem constantRealisation_map_X_smul {V W : SeriesModule.{u, v} k} (f : V ⟶ W)
    (x : (constantRealisation k).obj V) :
    (constantRealisation k).map ((Polynomial.X : ℚ[X]) • f) x = 0 := by
  rw [constantRealisation_map_smul, Polynomial.coeff_X_zero, map_zero, zero_smul]

namespace Enveloping

variable {V A : SeriesModule.{u, v} k} [LieBialgObj V] [MonObj A] (P : Enveloping V A)

/-- The homomorphism from the enveloping algebra of the Lie algebra modulo `ħⁿ`, as a linear map
from the constant terms of a module of formal series. -/
def truncMap (n : ℕ) : (constantRealisation (TruncSeries k n)).obj
    (envObj (TruncSeries k n) ((truncRealisation k n).obj V)) →ₗ[TruncSeries k n]
      (truncRealisation k n).obj A :=
  (P.realise (truncRealisation k n)).toLinearMap

/-- Modulo `ħⁿ` the enveloping algebra receives a map from the constant terms of a deformed Hopf
monoid. -/
theorem exists_isReductionMap (n : ℕ) :
    ∃ M : HopfMaps (envObj (TruncSeries k n) ((truncRealisation k n).obj V)),
      HopfMaps.IsModel.{max u v} M (RingHom.id ℚ[X]) Polynomial.X ∧
      (truncRealisation k n).IsReductionMap (isStrong_constantRealisation (TruncSeries k n))
        (P.truncMap n) M P.maps := by
  obtain ⟨B, hB⟩ := (truncRealisation k n).exists_lieBialgebra V
    fun X Y => tensorMap_truncRealisation_bijective n
  obtain ⟨M, δ, hM, hM₀, hS, hS', hδ, hδ', hδι⟩ := exists_envelopingModel B
  let E : Realisation (SeriesModule.{u, v} k) (TruncSeries k n) := truncRealisation k n
  let L := envObj (TruncSeries k n) ((truncRealisation k n).obj V)
  let g : (constantRealisation (TruncSeries k n)).obj (L ⊗ L) →ₗ[TruncSeries k n] E.obj (A ⊗ A) :=
    (P.realisePair E).toLinearMap
  have hpair : ∀ t, E.wordMap (isStrong_constantRealisation (TruncSeries k n)) (P.truncMap n)
      (.tensor .letter .letter) t = P.realisePair E t :=
    LinearMap.congr_fun ((isStrong_constantRealisation (TruncSeries k n)).ext_pair (g := g)
      fun x y => (E.wordMap_pair _ (P.truncMap n) .letter .letter x y).trans
        (P.realisePair_tmul E x y).symm)
  have hincl : ∀ t, P.realisePair E (TensorProduct.map
      (UniversalEnvelopingAlgebra.ι (TruncSeries k n) : E.obj V →ₗ⁅TruncSeries k n⁆ _).toLinearMap
      (UniversalEnvelopingAlgebra.ι (TruncSeries k n) : E.obj V →ₗ⁅TruncSeries k n⁆ _).toLinearMap
      t) = E.map (P.incl ⊗ₘ P.incl) (E.tensorMap V V t) :=
    LinearMap.congr_fun (f := (P.realisePair E).toLinearMap ∘ₗ TensorProduct.map _ _)
      (g := E.map (P.incl ⊗ₘ P.incl) ∘ₗ E.tensorMap V V) (TensorProduct.ext' fun x y => by
        simp [-UniversalEnvelopingAlgebra.ι_apply])
  refine ⟨M, hM,
    { mul := fun x y => ?_
      one := ?_
      comul := fun x => ?_
      counit := fun x => ?_
      antipode := fun x => ?_
      antipodeInv := fun x => ?_
      cobracket := fun x => ?_ }⟩
  · exact (congrArg (P.truncMap n) (LinearMap.congr_fun hM₀.mul (x ⊗ₜ y))).trans
      (RingHom.map_mul (P.realise E).toRingHom x y)
  · exact (congrArg (P.truncMap n) hM₀.one).trans (map_one (P.realise E))
  · exact (hpair _).trans ((congrArg (P.realisePair E) (LinearMap.congr_fun hM₀.comul x)).trans
      (P.map_comul_realise E x).symm)
  · have h1 : (constantRealisation (TruncSeries k n)).map M.counit x =
        UniversalEnvelopingAlgebra.hopfAlgebra.counit _ _ x •
          (constantRealisation (TruncSeries k n)).one :=
      ULift.down_injective ((hM₀.counit x).trans (mul_one _).symm)
    exact (congrArg (E.wordMap _ (P.truncMap n) .unit) h1).trans ((map_smul _ _ _).trans
      ((congrArg _ (E.wordMap_one _ (P.truncMap n))).trans (P.map_counit_realise E x).symm))
  · exact (congrArg (P.truncMap n) (hS x)).trans (P.map_antipode_realise E x).symm
  · exact (congrArg (P.truncMap n) (hS' x)).trans (P.map_antipode_realise E x).symm
  · refine (hpair _).trans ((congrArg (P.realisePair E) (LinearMap.congr_fun hδ x)).trans
      (P.map_cobracket_realise E hδ' (fun x => ?_) x).symm)
    rw [hδι, map_neg, hincl, hB, map_neg, neg_neg, ← E.map_comp]

/-- If the enveloping algebra modulo `ħⁿ` is generated by the Lie bialgebra, its structure maps
satisfy the classical laws. -/
theorem isClassical_maps_of_surjective (h : ∀ n, Function.Surjective (P.truncMap n)) :
    HopfMaps.IsClassical.{max u v} P.maps (constantPart ℚ) Polynomial.X := by
  intro a b s t hst
  obtain ⟨e, he⟩ := Reduction.red_eq_iff.1 hst
  induction e using Universal.ind with | _ r
  refine hom_ext_truncRealisation fun n x => ?_
  obtain ⟨M, hM, hα⟩ := P.exists_isReductionMap n
  obtain ⟨x, rfl⟩ := (truncRealisation k n).wordMap_surjective
    (isStrong_constantRealisation (TruncSeries k n)) (h n)
    (fun _ _ => tensorMap_truncRealisation_surjective n)
    (toSpanSingleton_truncRealisation_surjective n) a x
  have h1 : M.eval (RingHom.id ℚ[X]) s = M.eval (RingHom.id ℚ[X]) t +
      (Polynomial.X : ℚ[X]) • M.eval (RingHom.id ℚ[X]) r := hM s (.add t (.smul Polynomial.X r)) he
  have h2 : ∀ t : HopfTerm.{max u v} ℚ[X] a b, _ := fun t =>
    hα.eval (k := ℚ) (fun r {_ _} f x => truncRealisation_map_smul r f x)
      (fun r {_ _} f x => constantRealisation_map_smul r f x) t x
  rw [← h2 s, ← h2 t, h1, Realisation.map_add, constantRealisation_map_X_smul, add_zero]

variable {g : Type v} [LieRing g] [LieAlgebra k g] [MonObj (envObj k g)]
  {P : Enveloping V (envObj k g)} {e : V.carrier ≃ₗ[k] g}
  (hP : ∀ v m, (seriesRealisation k).map P.incl (constElt V v) ^ m =
    constElt (envObj k g) (UniversalEnvelopingAlgebra.ι k (e v) ^ m))

include hP

/-- Modulo `ħⁿ` the enveloping algebra is generated by the Lie bialgebra. -/
theorem truncMap_surjective (n : ℕ) : Function.Surjective (P.truncMap n) := by
  refine LinearMap.range_eq_top.1 <| eq_top_of_constElt_mem fun u => ?_
  have hu : u ∈ Submodule.span k
      (Set.range fun p : g × ℕ => UniversalEnvelopingAlgebra.ι k p.1 ^ p.2) := by
    rw [UniversalEnvelopingAlgebra.span_range_ι_pow]
    exact Submodule.mem_top
  induction hu using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨⟨x, m⟩, rfl⟩ := hu
    refine ⟨UniversalEnvelopingAlgebra.ι (TruncSeries k n)
      (truncMk V n (constElt V (e.symm x))) ^ m, ?_⟩
    have h := hP (e.symm x) m
    rw [e.apply_symm_apply] at h
    change P.realise (truncRealisation k n) (UniversalEnvelopingAlgebra.ι (TruncSeries k n)
      (truncMk V n (constElt V (e.symm x))) ^ m) =
        truncMk (envObj k g) n (constElt (envObj k g) (UniversalEnvelopingAlgebra.ι k x ^ m))
    rw [map_pow, realise_ι, Realisation.map_quotientMk, ← h, truncMk_pow]
  | zero => exact ⟨0, by rw [map_zero, map_zero, map_zero]⟩
  | add u u' _ _ hu hu' =>
    obtain ⟨y, hy⟩ := hu
    obtain ⟨y', hy'⟩ := hu'
    exact ⟨y + y', by rw [map_add, map_add, map_add, hy, hy']⟩
  | smul c u _ hu =>
    obtain ⟨y, hy⟩ := hu
    exact ⟨Ideal.Quotient.mk _ (PowerSeries.C c) • y, by rw [map_smul, map_smulₛₗ, map_smulₛₗ, hy]⟩

/-- **The structure maps of the enveloping algebra of a Lie bialgebra over `k⟦ħ⟧` satisfy the
classical laws.** -/
theorem isClassical_maps : HopfMaps.IsClassical.{max u v} P.maps (constantPart ℚ) Polynomial.X :=
  P.isClassical_maps_of_surjective (truncMap_surjective hP)

end Enveloping

end FurtherTheorems.EtingofKazhdan
