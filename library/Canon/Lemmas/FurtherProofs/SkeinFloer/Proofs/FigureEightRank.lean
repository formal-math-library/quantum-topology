/-
The rank of the skein module of a surgery of slope four on the figure-eight knot.
-/
import Canon.Bridge.Proofs.FigureEightSkein.CoeffRelations
import Canon.Lemmas.Knot.ClaspCurve
import Canon.Lemmas.FurtherProofs.SkeinFloer.CoeffRank
import Canon.Lemmas.FurtherProofs.SkeinFloer.FillingKernel
import Canon.Lemmas.FurtherProofs.SkeinFloer.FillingRank
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.RingTheory.Localization.Module

/-!
# The skein module of the surgery of slope four on the figure-eight knot

Over the field of fractions `F` of `ℂ[A, A⁻¹]` the pairing with the coloured longitudes sends the
skein module of the complement of the figure-eight knot to the combinations of three sequences.  So
`seven_le_rank` applies to the filling of slope four, and the rank over `ℚ(A)` is not smaller.

## Main results

* `FurtherProofs.SkeinFloer.exists_pairing_field`: the pairing over `F`.
* `FurtherProofs.SkeinFloer.seven_le_rank_figureEight_surgery`: the skein module of the surgery has
  rank at least seven, if all its relations come from the filling.
-/

open scoped Manifold ContDiff LaurentPolynomial
open LaurentPolynomial (C T)
open Metric DAHA.RankOne DAHA.RankOne.FigureEight Skein Skein.QuantumTorus

noncomputable section

namespace FurtherProofs.SkeinFloer

section Sequences

variable {F : Type*} [Field F] [Algebra ℂ[T;T⁻¹] F] [IsFractionRing ℂ[T;T⁻¹] F]
  {t : ℂ[T;T⁻¹]ˣ}

/-- The three sequences are independent over the Laurent polynomials with coefficients in the field
of fractions. -/
theorem combination_param_injective (ht : (t : ℂ[T;T⁻¹]) = T 1) :
    Function.Injective (combination F (param F t)) := by
  let B := Pi.basis fun _ : Fin 3 => AddMonoidAlgebra.basis ℤ ℂ[T;T⁻¹]
  let B' := Pi.basis fun _ : Fin 3 => AddMonoidAlgebra.basis ℤ F
  have h := B.linearIndependent.map' _ (LinearMap.ker_eq_bot.2 (combination_injective (F := F) t ht))
  have e : combination F (param F t) ∘ B' = combination F t ∘ B := funext fun ⟨j, i⟩ => by
    simp only [Function.comp_apply, B, B', Pi.basis_apply, AddMonoidAlgebra.basis_apply]
    show ∑ k, seqEval F (param F t) ((Pi.single j (T i) : Fin 3 → F[T;T⁻¹]) k) *
      basisSeq F (param F t) k =
        ∑ k, seqEval F t ((Pi.single j (T i) : Fin 3 → ℂ[T;T⁻¹][T;T⁻¹]) k) * basisSeq F t k
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [show basisSeq F (param F t) k = basisSeq F t k by simp only [basisSeq, param_self]]
    obtain rfl | hk := eq_or_ne k j
    · rw [Pi.single_eq_same, Pi.single_eq_same]
      congr 1
      funext n
      rw [seqEval_T, seqEval_T, seqPoint_param]
    · rw [Pi.single_eq_of_ne hk, Pi.single_eq_of_ne hk, map_zero, map_zero]
  refine LinearMap.injective_of_linearIndependent B'.span_eq ?_
  rw [e]
  exact (LinearIndependent.iff_fractionRing ℂ[T;T⁻¹] F).1 h

omit [IsFractionRing ℂ[T;T⁻¹] F] in
/-- Combinations with coefficients in the ring are combinations with coefficients in the field. -/
theorem mem_range_param {w : ℤ → F} (hw : w ∈ LinearMap.range (combination F t)) :
    w ∈ LinearMap.range (combination F (param F t)) := by
  obtain ⟨g, rfl⟩ := hw
  show ∑ j, seqEval F t (g j) * basisSeq F t j ∈ _
  refine Submodule.sum_mem _ fun j _ => ?_
  induction g j using LaurentPolynomial.induction_on' with
  | add a b ha hb => rw [map_add, add_mul]; exact add_mem ha hb
  | C_mul_T i r =>
    have e : seqEval F t (C r * T i) * basisSeq F t j =
        seqEval F (param F t) (C (algebraMap ℂ[T;T⁻¹] F r) * T i) * basisSeq F (param F t) j := by
      rw [show basisSeq F (param F t) j = basisSeq F t j by simp only [basisSeq, param_self]]
      funext n
      simp [seqEval_C, seqEval_T, seqPoint_param]
    rw [e]
    exact mul_mem_range _ _ (basisSeq_mem _ j)

end Sequences

variable {F : Type} [Field F] [Algebra ℂ[T;T⁻¹] F] [IsFractionRing ℂ[T;T⁻¹] F]
  {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {N : Knot.Tube K}

/-- **The pairing over the field of fractions.**  Its values are combinations of the three
sequences. -/
theorem exists_pairing_field (hK : K.IsotopicB Knot.figureEight.toSphere) (hN : N.IsZeroFramed)
    (h : IsCollarOfEnd Surface.torusOrientation
      ((Manifold.sphereOrientation 3).restrictOpens K.complement) (tubeCollar N))
    {t : ℂ[T;T⁻¹]ˣ} (ht : (t : ℂ[T;T⁻¹]) = T 1) {Q : Fˣ} (hQ : Q = param F t) :
    ∃ Ψ : KnotSkeinModule K F Q →ₗ[F] (ℤ → F), (∀ v, (seqRep F Q).s (Ψ v) = Ψ v) ∧
      (∀ w v, Ψ (peripheralAction h F Q w v) =
        (seqRep F Q).crossedHom (ofTorus Q (w : QuantumTorus F Q detForm)) (Ψ v)) ∧
      Ψ (KnotSkeinModule.empty K F Q) = FigureEight.empty Q ∧
      ∀ v, Ψ v ∈ LinearMap.range (combination F Q) := by
  have hu : ∀ m : ℤ, m ≠ 0 → Q ^ m ≠ 1 := hQ ▸ param_zpow_ne_one t ht
  have : CharZero F := charZero_of_injective_ringHom
    ((algebraMap ℂ[T;T⁻¹] F).comp LaurentPolynomial.C).injective
  let _ : Invertible (2 : F) := invertibleOfNonzero two_ne_zero
  obtain ⟨Ψ, hs, hw, h0⟩ := exists_pairing_sequences (R := F) (F := F) hK
    (ρ := peripheralAction h F Q) ⟨N, hN, h, rfl⟩ (pow_four_sub_one_ne_zero hu)
  have h0' : Ψ (KnotSkeinModule.empty K F Q) = FigureEight.empty Q :=
    h0.trans (congrArg FigureEight.empty param_self)
  have hA : algebraMap ℂ[T;T⁻¹] F (t : ℂ[T;T⁻¹]) = (Q : F) := by rw [hQ]; rfl
  let c := knotCoeffChange (algebraMap ℂ[T;T⁻¹] F) hA K
  let g : KnotSkeinModule K ℂ[T;T⁻¹] t →ₗ[ℂ[T;T⁻¹]] (ℤ → F) :=
    { toFun := fun v => Ψ (c v)
      map_add' := fun u v => by rw [map_add, map_add]
      map_smul' := fun a v => by
        rw [map_smulₛₗ, map_smul, algebraMap_smul]
        rfl }
  have hm : ∀ i k w, (seqRep F Q).mono i k w = (seqRep F t).mono i k w := fun i k w => by
    funext n
    rw [seqRep_mono_apply, seqRep_mono_apply, hQ, seqPoint_param]
  have hgw : ∀ w v, g (peripheralAction h ℂ[T;T⁻¹] t w v) =
      (seqRep F t).crossedHom (ofTorus t (w : QuantumTorus ℂ[T;T⁻¹] t detForm)) (g v) := by
    intro w v
    have hwm : w ∈ Submodule.span ℂ[T;T⁻¹] (insert (1 : symmetricSubalgebra t detForm)
        (Set.range fun x : ℤ × ℤ => threaded t detForm x)) := by
      rw [span_threaded_pair]
      trivial
    induction hwm using Submodule.span_induction with
    | mem w hw' =>
      rcases hw' with rfl | ⟨a, rfl⟩
      · simp
      · have e : c (peripheralAction h ℂ[T;T⁻¹] t (threaded t detForm a) v) =
            peripheralAction h F Q (threaded Q detForm a) (c v) := knotCoeffChange_threaded _ hA h a v
        have e1 : g (peripheralAction h ℂ[T;T⁻¹] t (threaded t detForm a) v) =
          Ψ (c (peripheralAction h ℂ[T;T⁻¹] t (threaded t detForm a) v)) := rfl
        have e2 : ((Q ^ (-(a.1 * a.2)) : Fˣ) : F) =
            algebraMap ℂ[T;T⁻¹] F ((t ^ (-(a.1 * a.2)) : ℂ[T;T⁻¹]ˣ) : ℂ[T;T⁻¹]) := by
          rw [hQ, ← map_zpow]
          rfl
        rw [e1, e, hw, TorusRep.crossedHom_threaded, TorusRep.crossedHom_threaded,
          LinearMap.smul_apply, LinearMap.smul_apply, e2, algebraMap_smul, TorusRep.symm,
          TorusRep.symm, LinearMap.add_apply, LinearMap.add_apply, hm, hm]
        rfl
    | zero => simp
    | add a b _ _ ha hb => simp only [map_add, LinearMap.add_apply, ha, hb, Subalgebra.coe_add]
    | smul r a _ ha => simp only [map_smul, LinearMap.smul_apply, ha, Subalgebra.coe_smul]
  have hgs : ∀ v, (seqRep F t).s (g v) = g v := fun v => funext fun n => by
    rw [seqRep_s_apply]
    exact congrFun (hs (c v)) n
  have hg0 : g (KnotSkeinModule.empty K ℂ[T;T⁻¹] t) = FigureEight.empty (param F t) := by
    have e : c (KnotSkeinModule.empty K ℂ[T;T⁻¹] t) = KnotSkeinModule.empty K F Q :=
      knotCoeffChange_empty _ hA
    have e1 : g (KnotSkeinModule.empty K ℂ[T;T⁻¹] t) =
      Ψ (c (KnotSkeinModule.empty K ℂ[T;T⁻¹] t)) := rfl
    rw [e1, e, h0', hQ]
  obtain ⟨S, -, -, hL⟩ := exists_isLattice_range hK ⟨N, hN, h, rfl⟩ hgs hgw hg0
  obtain ⟨r, hr0, hr⟩ := hL.exists_smul_mem_combination ht
  have hgr : ∀ u, g u ∈ LinearMap.range (combination F Q) := fun u => by
    have h1 := mem_range_param (hr _ ((seqRep F t).le_lift hL.fixed hL.symm_mem ⟨u, rfl⟩))
    have h2 : algebraMap ℂ[T;T⁻¹] F r ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective ℂ[T;T⁻¹] F)).2 hr0
    rw [← hQ, ← algebraMap_smul F] at h1
    exact (Submodule.smul_mem_iff _ h2).1 h1
  refine ⟨Ψ, hs, hw, h0', fun v => ?_⟩
  have hv : v ∈ Submodule.span F (Set.range c) := by
    rw [span_range_knotCoeffChange]
    trivial
  induction hv using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨u, rfl⟩ := hv
    exact hgr u
  | zero => rw [map_zero]; exact zero_mem _
  | add u v _ _ hu hv => rw [map_add]; exact add_mem hu hv
  | smul a u _ hu => rw [map_smul]; exact Submodule.smul_mem _ a hu

/-- **The surgery of slope four.**  If the relations of the filling are all the relations, then the
skein module of the surgery of slope four on the figure-eight knot has rank at least seven over
`ℚ(A)`. -/
theorem seven_le_rank_figureEight_surgery {N : Knot.Tube Knot.figureEight.toSphere}
    (hN : N.IsZeroFramed) {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {oM : Manifold.Orientation (𝓡 3) M}
    (hM : Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3) N ![4] ![1] oM)
    {t : ℂ[T;T⁻¹]ˣ} (ht : (t : ℂ[T;T⁻¹]) = T 1) {Q : Fˣ} (hQ : Q = param F t)
    (hker : ∀ (L : Knot.Link (𝓡 3) M 1) (N : Knot.Tube L),
      (∀ ℓ, (thickenedOrientation annulusOrientation).Preserves oM (tubeFill N (Real.exp (-ℓ)))) →
        LinearMap.ker (SkeinModule.map (oM.restrictOpens L.complement) oM F Q Subtype.val) ≤
          fillingRelations oM N F Q) :
    7 ≤ Module.rank (RatFunc ℚ)
      (SkeinModule oM (RatFunc ℚ) (Units.mk0 RatFunc.X RatFunc.X_ne_zero)) := by
  have : CharZero F := charZero_of_injective_ringHom
    ((algebraMap ℂ[T;T⁻¹] F).comp LaurentPolynomial.C).injective
  obtain ⟨h, ε, r, s, hdet, -, hk⟩ := exists_fillingMap_of_ker_le (p := 4) hM F Q hker
  obtain ⟨Ψ, hs, hw, h0, hr⟩ := exists_pairing_field (Knot.Link.IsotopicB.refl _)
    ((Knot.Tube.isZeroFramed_conj_iff N).2 hN) h ht hQ
  have h7 := seven_le_rank hw (hQ ▸ param_zpow_ne_one t ht) (hQ ▸ combination_param_injective ht) hs
    ⟨_, h0⟩ hr hdet ε hk
  refine h7.trans (rank_skeinModule_le_ratFunc oM ?_)
  have e : ∀ P : Polynomial ℚ, Polynomial.aeval (Q : F) P =
      algebraMap ℂ[T;T⁻¹] F (Polynomial.toLaurent (P.map (algebraMap ℚ ℂ))) := fun P => by
    induction P using Polynomial.induction_on' with
    | add P P' h h' => simp only [map_add, Polynomial.map_add, h, h']
    | monomial n a =>
      have e : algebraMap ℚ F a = algebraMap ℂ[T;T⁻¹] F (C (algebraMap ℚ ℂ a)) :=
        RingHom.congr_fun (RingHom.ext_rat (algebraMap ℚ F)
          ((algebraMap ℂ[T;T⁻¹] F).comp (LaurentPolynomial.C.comp (algebraMap ℚ ℂ)))) a
      rw [Polynomial.aeval_monomial, Polynomial.map_monomial, Polynomial.toLaurent_C_mul_T, map_mul,
        e, hQ, ← mul_one (n : ℤ), ← LaurentPolynomial.T_pow, map_pow, ← ht]
      rfl
  refine (injective_iff_map_eq_zero _).2 fun P hP => ?_
  rw [e, map_eq_zero_iff _ (IsFractionRing.injective ℂ[T;T⁻¹] F)] at hP
  exact (Polynomial.map_eq_zero _).1 (Polynomial.toLaurent_eq_zero.1 hP)

end FurtherProofs.SkeinFloer

end
