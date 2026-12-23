import Canon.FoamCategories.Webster.Coevaluation
import Canon.Lemmas.FoamCategories.Webster.ZeroObjects
import Canon.Lemmas.KLR.OneBlackStrand

/-!
# A cap with a zero bimodule

For the labels `1` and `0` at the two ends of a cap with one letter, a black strand between them
slides past the end labelled `0`, so the module of the box and with it the bimodule of the cap
are zero. This is the simplest case in which a functor of a cup exists and the cap has black
strands.

## Main results

* `FoamCat.Webster.subsingleton_coevaluationBimodule_degenerate`: the bimodule is zero.
* `FoamCat.Webster.isDerivedTensor_cup_degenerate`,
  `FoamCat.Webster.isDerivedTensor_cap_degenerate`:
  the constant zero functors are the derived tensor products with it and with its reflection.
-/

universe u v

open scoped TensorProduct

namespace FoamCat.Webster

open KLR KLR.CupCap QuantumGroup
open StendhalTriple (onePos)

variable {I : Type u} [Fintype I] [DecidableEq I] (C : CartanDatum I) (D : ℕ) (i : I)
  {k : Type v} [Field k] (Q : I → I → MvPolynomial (Fin 2) k)

/-- A tensor of two elements of degree `0` has degree `0`. -/
theorem tmul_mem_sumGrading {A B : Type*} [Ring A] [Algebra k A] [Ring B] [Algebra k B]
    (P : ℤ → Submodule k A) (R : ℤ → Submodule k B) {a : A} {b : B} (ha : a ∈ P 0) (hb : b ∈ R 0) :
    a ⊗ₜ[k] b ∈ sumGrading P R 0 :=
  Submodule.subset_span ⟨0, 0, add_zero 0, a, ha, b, hb, rfl⟩

/-- The labels of the two ends of the cap. -/
def degenerateEnds : Fin 2 → I → ℕ := ![fun _ => 1, fun _ => 0]

omit [Fintype I] [DecidableEq I] in
/-- Everything is killed in the module of the box for the labels `1` and `0`. -/
theorem span_killed_degenerate [Fact (IsParameterPolynomials C Q)] :
    Submodule.span (Block C Q [i] (fun _ => 1) (fun _ => 0))
      (killed C Q D [i] (fun _ => 1) (fun _ => 0) :
        Set (Block C Q [i] (fun _ => 1) (fun _ => 0))) = ⊤ := by
  let lam : Fin 2 → I → ℕ := ![fun _ => 1, fun _ => 0]
  let A := TensorProductAlgebra Q lam ({i} : Multiset I)
  let box : A := boxIdem C Q [i] (fun _ => 1) (fun _ => 0)
  let S : Submodule A A :=
    Submodule.span A (killed C Q D [i] (fun _ => 1) (fun _ => 0) : Set A)
  change S = ⊤
  let e : ℕ → A := fun p => TensorProductAlgebra.idem Q lam (onePos lam i p)
  have h1 : 1 - box ∈ S := Submodule.subset_span (Or.inl rfl)
  have hr : ∀ (n : ℤ) (y : A), y ∈ TensorProductAlgebra.grading (form C D) (symmetrizer C D) Q lam
      ({i} : Multiset I) n → e 2 * y ∈ S := fun n y hy => by
    have h2 : e 2 * y * box ∈ S := Submodule.subset_span (Or.inr ⟨onePos lam i 2,
      (StendhalTriple.onePos_kappa (lam := lam) (i := i) 2 1).trans_lt Nat.one_pos, n, y, hy, rfl⟩)
    have h3 := S.add_mem h2 (S.smul_mem (e 2 * y) h1)
    rwa [smul_eq_mul, mul_sub, mul_one, add_sub_cancel] at h3
  have e2 : e 2 ∈ S := by
    simpa using hr 0 1 (TensorProductAlgebra.one_mem_grading Q lam _ _)
  have e1 : e 1 ∈ S := by
    have hm := hr _ (TensorProductAlgebra.mk Q lam (StendhalAlgebra.downAt Q lam i 1))
      (Submodule.mem_map_of_mem (f := (TensorProductAlgebra.mk Q lam).toLinearMap) (by
        rw [StendhalAlgebra.downAt, dif_pos Nat.one_lt_two]
        exact StendhalAlgebra.down_mem_grading Q lam (form C D) (symmetrizer C D) _))
    have h := S.smul_mem (TensorProductAlgebra.mk Q lam
      (StendhalAlgebra.upAt Q lam i 1)) hm
    rw [smul_eq_mul] at h
    convert h using 1
    show TensorProductAlgebra.mk Q lam (StendhalAlgebra.idemAt Q lam i 1) =
      TensorProductAlgebra.mk Q lam _ * (TensorProductAlgebra.mk Q lam
        (StendhalAlgebra.idemAt Q lam i 2) * TensorProductAlgebra.mk Q lam _)
    rw [← map_mul, ← map_mul, StendhalAlgebra.idemAt_mul_downAt,
      StendhalAlgebra.upAt_mul_downAt Q lam i Nat.one_lt_two]
    simp [lam]
  refine eq_top_iff.2 fun x _ => ?_
  rw [← mul_one x]
  refine S.smul_mem x ?_
  rw [← TensorProductAlgebra.sum_idem Q lam]
  refine S.sum_mem fun s _ => ?_
  rw [s.eq_onePos]
  have := s.pos_le
  obtain h | h | h : s.pos = 0 ∨ s.pos = 1 ∨ s.pos = 2 := by omega
  · rw [h, TensorProductAlgebra.idem_eq_zero_of_isViolated Q lam
      ((StendhalTriple.onePos_isViolated_iff (Nat.zero_le 2)).2 rfl)]
    exact S.zero_mem
  · rw [h]; exact e1
  · rw [h]; exact e2

omit [Fintype I] in
/-- The bimodule of the cap with the labels `1` and `0` is zero. -/
theorem subsingleton_coevaluationBimodule_degenerate [Fact (IsParameterPolynomials C Q)]
    (ν : Multiset I) :
    Subsingleton (coevaluationBimodule C Q D [i] (degenerateEnds (I := I)) (0 : Fin 1) ν :
      GradedModuleCatB _).carrier := by
  let lam : Fin 2 → I → ℕ := degenerateEnds
  let j : Fin 1 := 0
  let T := TensorProductAlgebra Q (lam ∘ gapSkip j) ν ⊗[k]
    TensorProductAlgebra Q lam (ν + capContent C [i] lam j)
  let S : Submodule T T :=
    Submodule.span T (capKilled C Q D [i] lam j ν : Set T)
  suffices h : (1 : T) ∈ S by
    have hS : S = ⊤ := eq_top_iff.2 fun x _ => by simpa using S.smul_mem x h
    exact Submodule.Quotient.subsingleton_iff.2 hS
  by_cases hν : ν = 0
  swap
  · have := TensorProductAlgebra.subsingleton_of_no_red Q (lam ∘ gapSkip j) hν
    have h0 : ∀ z : T, z = 0 := fun z => TensorProduct.induction_on z rfl
      (fun a b => by rw [Subsingleton.elim a 0, TensorProduct.zero_tmul])
      (fun a b ha hb => by rw [ha, hb, add_zero])
    exact (h0 1).symm ▸ S.zero_mem
  subst hν
  let g := capContent C [i] lam j
  let Sub := {s : StendhalTriple (capPair lam j) g //
    (s.kappa 0 : ℕ) = 0 ∧ (s.kappa 1 : ℕ) = Multiset.card g}
  have hu : ∀ s : Sub, s.1 = onePos (capPair lam j) i 1 := fun s => by
    let t : StendhalTriple (capPair lam j) ({i} : Multiset I) := s.1
    have hk : ∀ m : Fin 2, (t.kappa m : ℕ) = if (m : ℕ) < t.pos then 0 else 1 := fun m => by
      conv_lhs => rw [t.eq_onePos]
      exact StendhalTriple.onePos_kappa t.pos m
    have h0 : (t.kappa 0 : ℕ) = 0 := s.2.1
    have h1 : (t.kappa 1 : ℕ) = 1 := s.2.2
    rw [hk] at h0 h1
    have hp : t.pos = 1 := by
      split_ifs at h0 h1
      omega
    show t = _
    rw [t.eq_onePos, hp]
  let s₀ : Sub := ⟨onePos (capPair lam j) i 1,
    (StendhalTriple.onePos_kappa 1 0).trans (if_pos Nat.one_pos),
    (StendhalTriple.onePos_kappa 1 1).trans (if_neg (lt_irrefl 1))⟩
  have : Subsingleton Sub := ⟨fun s t => Subtype.ext ((hu s).trans (hu t).symm)⟩
  have hidem : ∀ x : CapPlace lam j (0 : Multiset I), capIdem C Q [i] x =
      TensorProductAlgebra.idem Q lam (insertTriple x s₀.1) := fun x =>
    finsum_eq_single _ s₀ fun s hs => absurd (Subsingleton.elim s s₀) hs
  have hid : ∀ {n : ℕ} (wt : Fin n → I → ℕ) {ξ : Multiset I} (s : StendhalTriple wt ξ),
      TensorProductAlgebra.idem Q wt s ∈ grading C Q D wt ξ 0 := fun wt _ s =>
    Submodule.mem_map_of_mem (f := (TensorProductAlgebra.mk Q wt).toLinearMap)
      (StendhalAlgebra.idem_mem_grading Q wt (form C D) (symmetrizer C D) s)
  have hflip : ∀ {n : ℕ} (wt : Fin n → I → ℕ) {ξ : Multiset I} {a : TensorProductAlgebra Q wt ξ},
      a ∈ grading C Q D wt ξ 0 → TensorProductAlgebra.flip Q wt a ∈ grading C Q D wt ξ 0 :=
    fun wt _ _ ha => TensorProductAlgebra.flip_mem_grading Q wt _ _ (form_comm C D) ha
  let deg := capGrading C Q D [i] lam j (0 : Multiset I)
  have mem : ∀ z, IsCapRelation C Q D [i] (lamPlus := lam) (j := j) z → z ∈ deg 0 → z ∈ S :=
    fun z hz h0 => Submodule.subset_span ⟨z, hz, 0, (GradedModule.component_of_mem
      (GradedModuleCatB.regular deg).isInternal h0).symm⟩
  have hdeg : ∀ x : CapPlace lam j (0 : Multiset I), capTensor C Q [i] 1 x 1 ∈ deg 0 := fun x => by
    rw [capTensor, one_mul, mul_one, hidem]
    have ha := hid (lam ∘ gapSkip j) x.triple
    have hb := hflip lam (hid lam (insertTriple x s₀.1))
    exact tmul_mem_sumGrading (grading C Q D (lam ∘ gapSkip j) (0 : Multiset I))
      (grading C Q D lam ((0 : Multiset I) + g)) ha hb
  have htop : ∀ z : Block C Q [i] (lam j.castSucc) (lam j.succ),
      z ∈ Submodule.span (Block C Q [i] (lam j.castSucc) (lam j.succ))
        (killed C Q D [i] (lam j.castSucc) (lam j.succ) :
          Set (Block C Q [i] (lam j.castSucc) (lam j.succ))) := fun z =>
    Submodule.eq_top_iff'.1 (span_killed_degenerate C D i Q) z
  have hbox : ∀ x : CapPlace lam j (0 : Multiset I), capTensor C Q [i] 1 x 1 ∈ S := fun x => by
    refine mem _ ?_ (hdeg x)
    have h := IsCapRelation.box (C := C) (Q := Q) (D := D) (w := [i]) x
      (FreeAlgebra.ι k (Sum.inl s₀.1)) (htop _)
    convert h using 1
    rw [capTensor, capTensor, insertDiagram, FreeAlgebra.lift_ι_apply, mul_one, hidem]
    show _ = _ ⊗ₜ TensorProductAlgebra.flip Q lam (_ * TensorProductAlgebra.idem Q lam _)
    rw [TensorProductAlgebra.idem_mul_idem]
  have hfin : ∀ (p : T → Prop), p 0 → (∀ a b, p a → p b → p (a + b)) →
      (∀ x, p (capTensor C Q [i] 1 x 1)) →
      p (∑ᶠ x : CapPlace lam j (0 : Multiset I), capTensor C Q [i] 1 x 1) :=
    fun p h0 ha hx => finsum_induction p h0 (fun {a b} => ha a b) hx
  have hsum := hfin (· ∈ S) S.zero_mem (fun a b => S.add_mem) hbox
  have hsum0 := hfin (· ∈ deg 0) (deg 0).zero_mem (fun a b => (deg 0).add_mem) hdeg
  have hunit := mem _ IsCapRelation.unit
    ((deg 0).sub_mem (SetLike.GradedOne.one_mem (A := deg)) hsum0)
  simpa using S.add_mem hunit hsum

omit [Fintype I] in
open CategoryTheory in
/-- The zero functor is the derived tensor product with this bimodule. -/
theorem isDerivedTensor_cup_degenerate [Fact (IsParameterPolynomials C Q)] (ν : Multiset I) :
    IsDerivedTensor (cupBimodule C Q D [i] (degenerateEnds (I := I)) (0 : Fin 1) ν)
      ((Functor.const _).obj ((scaledQuasiIso C Q D _ _).Q.obj (zeroCplx C Q D _ _))) :=
  @isDerivedTensor_zero _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (subsingleton_coevaluationBimodule_degenerate C D i Q ν)

omit [Fintype I] in
open CategoryTheory in
/-- The zero functor is the derived tensor product with the reflected bimodule. -/
theorem isDerivedTensor_cap_degenerate [Fact (IsParameterPolynomials C Q)] (ν : Multiset I) :
    IsDerivedTensor (capBimodule C Q D [i] (degenerateEnds (I := I)) (0 : Fin 1) ν)
      ((Functor.const _).obj ((scaledQuasiIso C Q D _ _).Q.obj (zeroCplx C Q D _ _))) :=
  @isDerivedTensor_zero _ _ _ _ _ _ _ _ _ _ _ _ _ _
    ⟨fun a b => Subtype.ext (@Subsingleton.elim _
      (subsingleton_coevaluationBimodule_degenerate C D i Q ν) a.1 b.1)⟩

end FoamCat.Webster
