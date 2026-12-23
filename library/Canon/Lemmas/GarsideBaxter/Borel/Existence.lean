/-
Simple highest weight modules of every highest ℓ-weight.
-/
import Canon.Lemmas.GarsideBaxter.Borel.Action
import Canon.Lemmas.GarsideBaxter.Borel.VermaPolynomial
import Canon.Lemmas.QuantumGroup.QuantumAffine.LoweringGrading
import Canon.QuantumGroup.QuantumAffineBorel
import Mathlib.Algebra.Category.ModuleCat.Algebra
import Mathlib.RingTheory.Ideal.Maximal

/-!
# Simple modules over the Borel algebra with a given highest ℓ-weight

The lowering words modulo their radical are modules over the quantum loop algebra with highest
ℓ-weights whose constant terms are integral powers of the `q_i`.  The identities that would make
the left ideal of another highest ℓ-weight improper are polynomial in the parameters, so that
ideal is proper for every ℓ-weight with invertible constant terms, and a maximal left ideal above
it gives the simple module.

## Main statements

* `GarsideBaxter.Borel.exists_isSimpleOfLWeight`.
-/

open Module QuantumGroup QuantumGroup.QuantumAffine QuantumGroup.QuantumAffine.LoweringWord
open scoped ModuleCat

namespace GarsideBaxter.Borel

variable {I : Type} [DecidableEq I] {C : CartanDatum I} {q : ℂˣ}

variable (C q) in
/-- The action of the loop algebra on the lowering words modulo their radical. -/
noncomputable def loopVerma (p : VermaParam I) :
    QuantumLoop C q →ₐ[ℂ] Module.End ℂ (WordSpace I ⧸ radical C q p.1 p.2 (wordBasis I)) :=
  RingQuot.liftAlgHom ℂ
    ⟨LoweringWord.toEnd (C := C) (q := q) (wt := p.1) (η := p.2) (e := wordBasis I), by
      rintro _ _ ⟨rfl, rfl⟩
      rw [map_one]
      simp [LoweringWord.toEnd, cHalf, freeC, genBar, gen]
      exact map_one (onQuotient _)⟩

/-- The action of the image of an element. -/
theorem loopVerma_toLoop (p : VermaParam I) (u : QuantumAffine C q) :
    loopVerma C q p (toLoop C q u) =
      LoweringWord.toEnd (C := C) (q := q) (wt := p.1) (η := p.2) (e := wordBasis I) u :=
  RingQuot.liftAlgHom_mkAlgHom_apply _ _ _ _

/-- The class of a word under a word in the generators. -/
theorem loopVerma_toLoop_mk (p : VermaParam I) (u : FreeAlgebra ℂ (Gen I)) (y : WordSpace I) :
    loopVerma C q p (toLoop C q (QuantumAffine.mk C q u)) (Submodule.Quotient.mk y) =
      Submodule.Quotient.mk (FreeAlgebra.lift ℂ (gen C q p.1 p.2 (wordBasis I)) u y) := by
  rw [loopVerma_toLoop, LoweringWord.toEnd, lift_mk, lift_genBar, onQuotient_mk]

variable (C q) in
/-- The component at the highest vector of an element applied to the highest vector. -/
noncomputable def vermaCoord (p : VermaParam I) : QuantumLoop C q →ₗ[ℂ] ℂ :=
  (coordBar (C := C) (q := q) (wt := p.1) (η := p.2) (e := wordBasis I)).comp
    ((LinearMap.applyₗ (vacBar C q p.1 p.2 (wordBasis I))).comp (loopVerma C q p).toLinearMap)

/-- The component is polynomial in the parameters. -/
theorem exists_onParams_eq_vermaCoord (a : QuantumLoop C q) :
    ∃ P, ∀ p, onParams C q P p = vermaCoord C q p a := by
  obtain ⟨u, rfl⟩ := RingQuot.mkAlgHom_surjective ℂ (LoopRel C q) a
  obtain ⟨u, rfl⟩ := QuantumAffine.mk_surjective (C := C) (q := q) u
  obtain ⟨P, hP⟩ := exists_onParams_eq_coord
    (lift_gen_mem_polyOp (C := C) (q := q) u _ (word_mem_polyVec []))
  refine ⟨P, fun p => ?_⟩
  change _ = coordBar (loopVerma C q p (toLoop C q _) (vacBar C q p.1 p.2 (wordBasis I)))
  rw [hP, vacBar, loopVerma_toLoop_mk]
  rfl

/-- The value of the series `φ^+_i` on the highest vector. -/
noncomputable def vermaTop (C : CartanDatum I) (q : ℂˣ) (p : VermaParam I) (i : I) (m : ℕ) : ℂ :=
  (wordBasis I).coord [] (cartan C q p.1 p.2 (wordBasis I) 1 i m (wordBasis I []))

omit [DecidableEq I] in
/-- The highest vector is an eigenvector of the Cartan modes. -/
theorem cartan_nil (p : VermaParam I) (i : I) (m : ℕ) :
    cartan C q p.1 p.2 (wordBasis I) 1 i m (wordBasis I []) =
      vermaTop C q p i m • wordBasis I [] := by
  have h : cartan C q p.1 p.2 (wordBasis I) 1 i m ∈
      preserving (Submodule.span ℂ {wordBasis I []}) := by
    have hvac : wordBasis I [] ∈ Submodule.span ℂ {wordBasis I []} :=
      Submodule.mem_span_singleton_self _
    refine cartan_mem_subalgebra _ (fun s i => ?_) (fun i r => ?_) 1 i m <;> intro y hy <;>
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hy <;> rw [map_smul] <;>
      refine Submodule.smul_mem _ _ ?_
    · rw [kOp_basis]
      exact Submodule.smul_mem _ _ hvac
    · rw [imag, Basis.constr_basis]
      exact Submodule.smul_mem _ _ hvac
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 (h _ (Submodule.mem_span_singleton_self _))
  rw [vermaTop, ← hc, map_smul, Basis.coord_apply, Basis.repr_self, Finsupp.single_eq_same,
    smul_eq_mul, mul_one]

omit [DecidableEq I] in
/-- The constant term is the weight. -/
theorem vermaTop_zero (p : VermaParam I) (i : I) :
    vermaTop C q p i 0 = ((qPow C q i ^ p.1 i : ℂˣ) : ℂ) := by
  rw [vermaTop, Nat.cast_zero, cartan_zero, coord_nil_kOp]
  simp [Basis.coord_apply]

omit [DecidableEq I] in
/-- The recursion of the exponential for the values of `φ^+_i`. -/
theorem vermaTop_succ (p : VermaParam I) (i : I) (n : ℕ) :
    ((n + 1 : ℕ) : ℂ) * vermaTop C q p i (n + 1) = ∑ t ∈ Finset.range (n + 1),
      ((t + 1 : ℕ) : ℂ) * ((qPow C q i : ℂ) - ((qPow C q i)⁻¹ : ℂˣ)) * p.2 i (t + 1 : ℕ) *
        vermaTop C q p i (n - t) := by
  set G := imagSeries C q p.2 (wordBasis I) 1 i with hG
  have hexp := QuantumLoop.natCast_smul_expCoeff (K := ℂ) (G := G) (by simp [hG, imagSeries])
    (fun a b => by
      simp only [hG, imagSeries, PowerSeries.coeff_mk]
      split_ifs
      exacts [Commute.zero_left _, Commute.zero_left _, Commute.zero_right _,
        ((imag_comm i i _ _).smul_left _).smul_right _]) (n + 1)
  have htop : ∀ m : ℕ, vermaTop C q p i m = ((qPow C q i ^ p.1 i : ℂˣ) : ℂ) *
      (wordBasis I).coord [] (QuantumLoop.expCoeff ℂ G m (wordBasis I [])) := fun m => by
    rw [vermaTop, cartan, if_pos (by simp), Module.End.mul_apply, coord_nil_kOp]
    simp [hG]
  have h := congrArg (fun f : Module.End ℂ (WordSpace I) =>
    (wordBasis I).coord [] (f (wordBasis I []))) hexp
  simp only [LinearMap.smul_apply, map_smul, LinearMap.sum_apply, map_sum, Module.End.mul_apply,
    smul_eq_mul] at h
  rw [htop, mul_left_comm, h, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [htop, hG, imagSeries, PowerSeries.coeff_mk, if_neg t.succ_ne_zero, LinearMap.smul_apply,
    map_smul, coord_nil_imag, Nat.add_sub_cancel, smul_eq_mul]
  simp only [Units.val_one, Int.cast_one, one_mul]
  ring

/-- The scalars `η (n + 1)` whose exponential series, times `a 0`, is `a`. -/
noncomputable def logCoeff (w : ℂ) (a : ℕ → ℂ) : ℕ → ℂ
  | n => (((n + 1 : ℕ) : ℂ) * a (n + 1) -
      ∑ t : Fin n, ((t.1 + 1 : ℕ) : ℂ) * w * logCoeff w a t.1 * a (n - t.1)) /
        (((n + 1 : ℕ) : ℂ) * w * a 0)
  decreasing_by exact t.isLt

/-- The defining equation of `logCoeff`. -/
theorem sum_logCoeff {w : ℂ} (hw : w ≠ 0) {a : ℕ → ℂ} (ha : a 0 ≠ 0) (n : ℕ) :
    ((n + 1 : ℕ) : ℂ) * a (n + 1) =
      ∑ t ∈ Finset.range (n + 1), ((t + 1 : ℕ) : ℂ) * w * logCoeff w a t * a (n - t) := by
  rw [Finset.sum_range_succ, Nat.sub_self,
    ← Fin.sum_univ_eq_sum_range fun t => ((t + 1 : ℕ) : ℂ) * w * logCoeff w a t * a (n - t)]
  conv_rhs => arg 2; rw [logCoeff]
  have : ((n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 n.succ_ne_zero
  have hden : ((n + 1 : ℕ) : ℂ) * w * a 0 ≠ 0 := mul_ne_zero (mul_ne_zero this hw) ha
  rw [mul_assoc (((n + 1 : ℕ) : ℂ) * w), mul_comm ((_ - _) / _) (a 0), ← mul_assoc,
    mul_div_cancel₀ _ hden, add_sub_cancel]

/-- The class of a word in the loop algebra that kills the highest vector. -/
theorem vermaCoord_mul_x (p : VermaParam I) (a : QuantumLoop C q) (i : I) :
    vermaCoord C q p (a * toLoop C q (x C q 1 i 0)) = 0 := by
  change coordBar (loopVerma C q p (a * _) (vacBar C q p.1 p.2 (wordBasis I))) = 0
  have h : loopVerma C q p (toLoop C q (x C q 1 i 0)) (vacBar C q p.1 p.2 (wordBasis I)) = 0 := by
    rw [QuantumAffine.x, vacBar, loopVerma_toLoop_mk]
    simp only [freeX, FreeAlgebra.lift_ι_apply, gen, if_true]
    rw [raise_basis_nil, Submodule.Quotient.mk_zero]
  rw [map_mul, Module.End.mul_apply, h, map_zero, map_zero]

/-- The series `φ^+_i` multiply the components by their values. -/
theorem vermaCoord_mul_phi (p : VermaParam I) (a : QuantumLoop C q) (i : I) (m : ℕ) :
    vermaCoord C q p (a * toLoop C q (phi C q 1 i m)) =
      vermaTop C q p i m * vermaCoord C q p a := by
  change coordBar (loopVerma C q p (a * _) (vacBar C q p.1 p.2 (wordBasis I))) = _ * coordBar _
  have h : loopVerma C q p (toLoop C q (phi C q 1 i m)) (vacBar C q p.1 p.2 (wordBasis I)) =
      vermaTop C q p i m • vacBar C q p.1 p.2 (wordBasis I) := by
    rw [phi, vacBar, loopVerma_toLoop_mk, lift_gen_freePhi, cartan_nil, Submodule.Quotient.mk_smul]
  rw [map_mul, Module.End.mul_apply, h, map_smul, map_smul, smul_eq_mul]
  rfl

/-- The component of `1` is `1`. -/
theorem vermaCoord_one (p : VermaParam I) : vermaCoord C q p 1 = 1 := by
  change coordBar (loopVerma C q p 1 (vacBar C q p.1 p.2 (wordBasis I))) = 1
  rw [map_one, Module.End.one_apply, vacBar, coordBar, Submodule.liftQ_apply]
  simp [Basis.coord_apply]

omit [DecidableEq I] in
/-- The values of the series `φ^+_i` as polynomials that take every prescribed value with
invertible constant term. -/
theorem exists_vermaTop_eval [Finite I] (hq : ∀ i, ¬ IsOfFinOrder (qPow C q i))
    (Ψ : I → PowerSeries ℂ) (hΨ : ∀ i, PowerSeries.constantCoeff (Ψ i) ≠ 0) :
    ∃ (K : I → ℂˣ) (η : I → ℤ → ℂ), ∀ (i : I) (m : ℕ) (P : VermaPoly I),
      (∀ p, onParams C q P p = vermaTop C q p i m) →
        MvPolynomial.eval (vermaPoint K η) P = PowerSeries.coeff m (Ψ i) := by
  set w : I → ℂ := fun i => (qPow C q i : ℂ) - ((qPow C q i)⁻¹ : ℂˣ) with hwdef
  have hw : ∀ i, w i ≠ 0 := fun i h => hq i <| by
    refine isOfFinOrder_iff_pow_eq_one.2 ⟨2, two_pos, ?_⟩
    rw [sq, ← eq_inv_iff_mul_eq_one]
    exact Units.ext (sub_eq_zero.1 h)
  set a : I → ℕ → ℂ := fun i m => PowerSeries.coeff m (Ψ i)
  have ha : ∀ i, a i 0 ≠ 0 := fun i => by simpa [a] using hΨ i
  set η : I → ℤ → ℂ := fun i r => logCoeff (w i) (a i) (r.toNat - 1) with hη
  refine ⟨fun i => Units.mk0 _ (ha i), η, fun i m => ?_⟩
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro P hP
    rcases m with _ | n
    · have h := eval_verma_eq_zero hq (P := P - MvPolynomial.X (Sum.inl (i, 1)))
        (funext fun p => ?_) (fun i => Units.mk0 _ (ha i)) η
      · rw [map_sub, sub_eq_zero, MvPolynomial.eval_X] at h
        rw [h]
        simp [vermaPoint, a]
      · rw [map_sub, Pi.sub_apply, hP, onParams_apply, vermaTop_zero]
        simp [vermaPoint]
    · have hPt : ∀ t : ℕ, ∃ Q, ∀ p, onParams C q Q p = vermaTop C q p i t := fun t =>
        exists_onParams_eq_coord (cartan_mem_polyOp (C := C) (q := q) 1 i t _ (word_mem_polyVec []))
      choose Q hQ using hPt
      have h := eval_verma_eq_zero hq
        (P := MvPolynomial.C (((n + 1 : ℕ)) : ℂ) * P - ∑ t ∈ Finset.range (n + 1),
          MvPolynomial.C (((t + 1 : ℕ) : ℂ) * w i) *
            MvPolynomial.X (Sum.inr (i, ((t + 1 : ℕ) : ℤ))) *
            Q (n - t))
        (funext fun p => ?_) (fun i => Units.mk0 _ (ha i)) η
      · rw [map_sub, map_mul, map_sum, sub_eq_zero, MvPolynomial.eval_C] at h
        refine mul_left_cancel₀ (Nat.cast_ne_zero.2 n.succ_ne_zero : ((n + 1 : ℕ) : ℂ) ≠ 0)
          (h.trans ?_)
        rw [sum_logCoeff (hw i) (ha i) n]
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [map_mul, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X,
          ih (n - t) (by omega) (Q (n - t)) (hQ _)]
        simp [vermaPoint, hη, a]
      · simp only [map_sub, map_mul, map_sum, Pi.sub_apply, Pi.mul_apply, Finset.sum_apply,
          Pi.zero_apply, hP, hQ, sub_eq_zero]
        simpa [onParams, vermaPoint, w] using vermaTop_succ p i n

variable [Fintype I]

/-- **Simple highest weight modules exist** for every highest ℓ-weight with invertible constant
terms, rational or not. -/
theorem exists_isSimpleOfLWeight (hq : ∀ i, ¬ IsOfFinOrder (qPow C q i))
    (hφ : ∀ (i : I) (m : ℕ), toLoop C q (phi C q 1 i m) ∈ borel C q)
    (Ψ : I → PowerSeries ℂ) (hΨ : ∀ i, PowerSeries.constantCoeff (Ψ i) ≠ 0) :
    ∃ L : ModuleCat.{0} (borel C q), Borel.IsSimpleOfLWeight C q L Ψ := by
  obtain ⟨K, η, hev⟩ := exists_vermaTop_eval hq Ψ hΨ
  set gens : Set (borel C q) := Set.range (Borel.e C q) ∪ Set.range fun x : I × ℕ =>
    (⟨_, hφ x.1 x.2⟩ : borel C q) - algebraMap ℂ (borel C q) (PowerSeries.coeff x.2 (Ψ x.1))
  set J : Ideal (borel C q) := Submodule.span (borel C q) gens
  -- at the point of `Ψ` the component of every element of `J` vanishes
  have key : ∀ a ∈ J, ∀ (b : borel C q) (P : VermaPoly I),
      (∀ p, onParams C q P p = vermaCoord C q p ((b * a : borel C q) : QuantumLoop C q)) →
        MvPolynomial.eval (vermaPoint K η) P = 0 := by
    intro a ha
    induction ha using Submodule.span_induction with
    | mem a ha =>
      intro b P hP
      rcases ha with ⟨i, rfl⟩ | ⟨⟨i, m⟩, rfl⟩
      · refine eval_verma_eq_zero hq (funext fun p => ?_) K η
        rw [hP, Subalgebra.coe_mul]
        exact vermaCoord_mul_x p _ i
      · obtain ⟨Pb, hPb⟩ := exists_onParams_eq_vermaCoord (C := C) (q := q) (b : QuantumLoop C q)
        obtain ⟨Q, hQ⟩ := exists_onParams_eq_coord
          (cartan_mem_polyOp (C := C) (q := q) 1 i m _ (word_mem_polyVec []))
        have h := eval_verma_eq_zero hq
          (P := P - (Q - MvPolynomial.C (PowerSeries.coeff m (Ψ i))) * Pb) (funext fun p => ?_) K η
        · rwa [map_sub, map_mul, map_sub, hev i m Q hQ, MvPolynomial.eval_C, sub_self, zero_mul,
            sub_zero] at h
        · simp only [map_sub, map_mul, Pi.sub_apply, Pi.mul_apply, Pi.zero_apply, hP, hQ, hPb,
            Subalgebra.coe_mul, Subalgebra.coe_sub, mul_sub,
            Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one,
            vermaCoord_mul_phi]
          simp [onParams, vermaTop, sub_mul]
    | zero =>
      intro b P hP
      exact eval_verma_eq_zero hq (funext fun p => by simp [hP]) K η
    | add a a' _ _ ha ha' =>
      intro b P hP
      obtain ⟨Q, hQ⟩ :=
        exists_onParams_eq_vermaCoord (C := C) (q := q) ((b * a : borel C q) : QuantumLoop C q)
      obtain ⟨Q', hQ'⟩ :=
        exists_onParams_eq_vermaCoord (C := C) (q := q) ((b * a' : borel C q) : QuantumLoop C q)
      have h := eval_verma_eq_zero hq (P := P - Q - Q') (funext fun p => by
        simp only [map_sub, Pi.sub_apply, hP, hQ, hQ', mul_add, Subalgebra.coe_add, map_add,
          Pi.zero_apply]
        ring) K η
      rwa [map_sub, map_sub, ha b Q hQ, ha' b Q' hQ', sub_zero, sub_zero] at h
    | smul c a _ ha =>
      intro b P hP
      exact ha (b * c) P (by simpa [smul_eq_mul, mul_assoc] using hP)
  have hJ : J ≠ ⊤ := fun h => one_ne_zero (α := ℂ) <| by
    simpa using key 1 (h ▸ Submodule.mem_top) 1 1 fun p => by simp [vermaCoord_one]
  obtain ⟨M, hM, hJM⟩ := Ideal.exists_le_maximal J hJ
  have : IsSimpleModule (borel C q) (borel C q ⧸ M) :=
    isSimpleModule_iff_isCoatom.2 (Ideal.isMaximal_def.1 hM)
  refine ⟨ModuleCat.of (borel C q) (borel C q ⧸ M), this,
    isHighestLWeight_of_generator (V := borel C q ⧸ M) (v := Submodule.Quotient.mk 1)
      (fun h => (Ideal.ne_top_iff_one M).1 hM.ne_top ((Submodule.Quotient.mk_eq_zero M).1 h)) ?_
      (fun i => ?_) fun i m => ⟨hφ i m, ?_⟩⟩
  · rw [Submodule.eq_top_iff']
    intro z
    obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective M z
    refine Submodule.mem_span_singleton.2 ⟨b, ?_⟩
    rw [← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one]
  · rw [← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one]
    exact (Submodule.Quotient.mk_eq_zero M).2 (hJM (Submodule.subset_span (Or.inl ⟨i, rfl⟩)))
  · change _ • Submodule.Quotient.mk (p := M) 1 = algebraMap ℂ (borel C q) _ • _
    rw [← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_smul]
    refine (Submodule.Quotient.eq M).2 ?_
    rw [smul_eq_mul, smul_eq_mul, mul_one, mul_one]
    exact hJM (Submodule.subset_span (Or.inr ⟨(i, m), rfl⟩))

end GarsideBaxter.Borel
