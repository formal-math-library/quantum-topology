import Canon.Lemmas.FoamCategories.Webster.EmptyCup
import Canon.Lemmas.FoamCategories.Webster.MiddleCharacter
import Canon.Lemmas.KLR.StendhalDividedIdempotent
import Canon.Lemmas.KLR.StrandAdditionFlip
import Mathlib.Tactic.FinCases

/-!
# A cup with two fundamental ends

For one letter and the labels `1`, `1` at the two ends, as for the vector representation of
`𝔰𝔩₂`, the bimodule of a cup below the empty sequence is not zero: its relations are killed by the
character of the middle position, which does not kill the middle idempotent.

## Main results

* `FoamCat.Webster.one_tmul_idem_notMem`: the middle idempotent is not killed in the bimodule.
-/

universe u v

open CategoryTheory
open scoped TensorProduct

namespace FoamCat.Webster

open KLR KLR.CupCap QuantumGroup
open StendhalTriple (onePos)
open TensorProductAlgebra (idem)

variable {I : Type u} (C : CartanDatum I) (D : ℕ) (i : I) {k : Type v} [Field k]
  (Q : I → I → MvPolynomial (Fin 2) k)

/-- The labels `1`, `1` of the two ends. -/
def fundamentalEnds : Fin 2 → I → ℕ := ![fun _ => 1, fun _ => 1]

/-- For one letter of weight `1` the box is the middle idempotent. -/
theorem boxIdem_singleton (mu : I → ℕ) : boxIdem C Q [i] (fun _ => 1) mu =
    (idem Q ![fun _ => 1, mu] (onePos ![fun _ => 1, mu] i 1) :
      TensorProductAlgebra Q ![fun _ => 1, mu] ({i} : Multiset I)) := by
  classical
  let b := StendhalAlgebra.dividedIdem.block (extremalSequence C [i] fun _ => ((1 : ℕ) : ℤ))
    (redPlaces C [i] fun _ => 1)
  let ξ : Fin 3 → Multiset I := fun j => KLRAlgebra.divContent (b j)
  let s : StendhalTriple ![fun _ => 1, mu] (∑ j, ξ j) := onePos ![fun _ => 1, mu] i 1
  have hs : s ∈ StendhalAlgebra.ofTensorKLR.splitTriples ![fun _ => 1, mu] ξ :=
    StendhalAlgebra.ofTensorKLR.mem_splitTriples.2
      ⟨fun m => by fin_cases m <;> rfl, fun j => by fin_cases j <;> rfl⟩
  have hblock : ∀ j, b j = [] ∨ ∃ a, b j = [(a, 1)] := fun j => by
    fin_cases j
    exacts [Or.inl rfl, Or.inr ⟨i, rfl⟩, Or.inl rfl]
  have hlabel : ∀ j, ∀ x ∈ ξ j, x = i := fun j x hx => by
    fin_cases j
    exacts [absurd hx (Multiset.notMem_zero x),
      Multiset.mem_singleton.1 (show x ∈ ({i} : Multiset I) from hx),
      absurd hx (Multiset.notMem_zero x)]
  refine (congrArg (fun z => TensorProductAlgebra.flip Q ![fun _ => 1, mu]
    (TensorProductAlgebra.mk Q ![fun _ => 1, mu] z)) ?_).trans
    (TensorProductAlgebra.flip_idem Q _ s)
  refine (StendhalAlgebra.ofTensorKLR_tprod_dividedSeqIdem_of_forall_single Q _ b hblock).trans
    (Finset.sum_eq_single_of_mem s hs fun t ht hts => absurd
      (StendhalAlgebra.ofTensorKLR.eq_of_mem_splitTriples hs ht fun j a => ?_) hts)
  have hb := StendhalAlgebra.ofTensorKLR.isBlock_splitTriples ![fun _ => 1, mu] ξ j
  exact (hlabel j _ (hb.seq_blockPos_mem ht a)).trans (hlabel j _ (hb.seq_blockPos_mem hs a)).symm

variable [Fintype I] [DecidableEq I] [Fact (IsParameterPolynomials C Q)]

omit [Fintype I] [DecidableEq I] in
/-- The place of the maximum over the empty diagram is the only one. -/
theorem subsingleton_capPlace (lamPlus : Fin 2 → I → ℕ) :
    Subsingleton (CapPlace lamPlus (0 : Fin 1) (0 : Multiset I)) := by
  have := StendhalTriple.subsingleton_zero (lam := lamPlus ∘ gapSkip (0 : Fin 1))
  exact ⟨fun x y => Subtype.ext
    (Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim (α := Fin 1) _ _))⟩

omit [Fintype I] [DecidableEq I] in
/-- Below the maximum over the empty diagram the strands are arranged as at the maximum. -/
theorem insertTriple_eq (lamPlus : Fin 2 → I → ℕ)
    (x : CapPlace lamPlus (0 : Fin 1) (0 : Multiset I))
    (s : StendhalTriple (capPair lamPlus (0 : Fin 1)) ({i} : Multiset I)) :
    (insertTriple x s : StendhalTriple lamPlus ({i} : Multiset I)) = onePos lamPlus i s.pos := by
  let t : StendhalTriple lamPlus ({i} : Multiset I) := insertTriple x s
  have hk : ∀ m : Fin 2, (t.kappa m : ℕ) = s.kappa m := fun m => by
    show insertKappa x s m = s.kappa m
    have hx : x.pos = 0 := Nat.lt_one_iff.1 x.1.2.isLt
    fin_cases m <;> simp [insertKappa, hx]
  show t = _
  rw [t.eq_onePos]
  refine congrArg _ ?_
  simp only [StendhalTriple.pos, hk]

omit [Fintype I] [DecidableEq I] [Fact (IsParameterPolynomials C Q)] in
/-- The strands of the box stand between the two red ends. -/
theorem capIdem_fundamental
    (x : CapPlace (fundamentalEnds (I := I)) (0 : Fin 1) (0 : Multiset I)) :
    (capIdem C Q [i] x : TensorProductAlgebra Q fundamentalEnds ({i} : Multiset I)) =
      idem Q fundamentalEnds (onePos fundamentalEnds i 1) := by
  let lam : Fin 2 → I → ℕ := capPair fundamentalEnds (0 : Fin 1)
  let Sub := {s : StendhalTriple lam ({i} : Multiset I) //
    (s.kappa 0 : ℕ) = 0 ∧ (s.kappa 1 : ℕ) = 1}
  let s₀ : Sub := ⟨onePos lam i 1,
    (StendhalTriple.onePos_kappa 1 0).trans (if_pos Nat.one_pos),
    (StendhalTriple.onePos_kappa 1 1).trans (if_neg (lt_irrefl 1))⟩
  have hpos : ∀ s : Sub, s.1.pos = 1 := fun s => by
    have h0 := (s.1.kappa_eq_zero_iff 0).1 s.2.1
    have h1 : ¬(1 : ℕ) < s.1.pos := fun h =>
      absurd ((s.1.kappa_eq_zero_iff 1).2 h) (by rw [s.2.2]; exact one_ne_zero)
    omega
  have : Subsingleton Sub := ⟨fun s t => Subtype.ext (by
    rw [s.1.eq_onePos, t.1.eq_onePos, hpos, hpos])⟩
  refine (finsum_eq_single _ s₀ fun s hs => absurd (Subsingleton.elim s s₀) hs).trans ?_
  show idem Q fundamentalEnds (insertTriple x s₀.1) = _
  rw [insertTriple_eq i fundamentalEnds x s₀.1, hpos]
  rfl

/-- The character of the middle position, on the block below the cup. -/
noncomputable abbrev fundamentalCharacter :
    TensorProductAlgebra Q (fundamentalEnds (I := I)) ({i} : Multiset I) →ₐ[k] k :=
  middleCharacter C Q D (lam := fundamentalEnds) (i := i) rfl le_rfl

/-- The scalar of an element of a block without black strands and without red ones. -/
noncomputable def emptyScalar (ls : Fin 0 → I → ℕ) :
    TensorProductAlgebra Q ls (0 : Multiset I) →ₐ[k] k :=
  (AlgEquiv.ofBijective (Algebra.ofId k (TensorProductAlgebra Q ls (0 : Multiset I)))
    (TensorProductAlgebra.algebraMap_zero_bijective Q ls)).symm.toAlgHom

/-- Both factors read by their characters. -/
noncomputable def fundamentalValue :
    TensorProductAlgebra Q (fundamentalEnds (I := I) ∘ gapSkip (0 : Fin 1)) (0 : Multiset I) ⊗[k]
      TensorProductAlgebra Q (fundamentalEnds (I := I))
        ((0 : Multiset I) + capContent C [i] fundamentalEnds (0 : Fin 1)) →ₐ[k] k :=
  Algebra.TensorProduct.lift (emptyScalar Q _) (fundamentalCharacter C D i Q) fun _ _ =>
    Commute.all _ _

omit [Fintype I] [DecidableEq I] in
/-- The character does not see the reflection. -/
theorem fundamentalCharacter_flip
    (x : TensorProductAlgebra Q (fundamentalEnds (I := I)) ({i} : Multiset I)) :
    fundamentalCharacter C D i Q (TensorProductAlgebra.flip Q fundamentalEnds x) =
      fundamentalCharacter C D i Q x := by
  let χ := fundamentalCharacter C D i Q
  let ψ : TensorProductAlgebra Q (fundamentalEnds (I := I)) ({i} : Multiset I) →ₐ[k] k :=
    (AlgEquiv.toOpposite k k).symm.toAlgHom.comp
      ((AlgHom.op χ).comp (TensorProductAlgebra.flipHom Q fundamentalEnds))
  suffices h : ψ = χ from DFunLike.congr_fun h x
  have hψ : ∀ y, ψ y = χ (TensorProductAlgebra.flip Q fundamentalEnds y) := fun y => rfl
  refine AlgHom.ext fun y => ?_
  obtain ⟨y, rfl⟩ := TensorProductAlgebra.mk_surjective Q fundamentalEnds y
  obtain ⟨p, rfl⟩ := StendhalAlgebra.mk_surjective Q fundamentalEnds y
  refine DFunLike.congr_fun (?_ :
    ψ.comp ((TensorProductAlgebra.mk Q fundamentalEnds).comp
      (StendhalAlgebra.mk Q fundamentalEnds)) =
    χ.comp ((TensorProductAlgebra.mk Q fundamentalEnds).comp
      (StendhalAlgebra.mk Q fundamentalEnds))) p
  refine FreeAlgebra.hom_ext (funext fun g => ?_)
  obtain ⟨hd, hr⟩ := middleCharacter_gen (C := C) (Q := Q) (D := D) (i := i)
    (lam := fundamentalEnds) rfl le_rfl rfl
  rcases g with s | ⟨b, s⟩ | ⟨y, hy⟩ | ⟨⟨m, s, t⟩, h⟩ | ⟨⟨m, s, t⟩, h⟩
  · show ψ (idem Q fundamentalEnds s) = χ (idem Q fundamentalEnds s)
    rw [hψ, TensorProductAlgebra.flip_idem]
  · show ψ (TensorProductAlgebra.mk Q _ (StendhalAlgebra.dot Q _ b s)) =
      χ (TensorProductAlgebra.mk Q _ (StendhalAlgebra.dot Q _ b s))
    rw [hψ, TensorProductAlgebra.flip_mk, StendhalAlgebra.flip_dot]
  · exact y.1.elim0
  · show ψ (TensorProductAlgebra.mk Q _ (StendhalAlgebra.up Q _ h)) =
      χ (TensorProductAlgebra.mk Q _ (StendhalAlgebra.up Q _ h))
    rw [hψ, TensorProductAlgebra.flip_mk, StendhalAlgebra.flip_up]
    exact ((hr h).2).trans ((hr h).1).symm
  · show ψ (TensorProductAlgebra.mk Q _ (StendhalAlgebra.down Q _ h)) =
      χ (TensorProductAlgebra.mk Q _ (StendhalAlgebra.down Q _ h))
    rw [hψ, TensorProductAlgebra.flip_mk, StendhalAlgebra.flip_down]
    exact ((hr h).1).trans ((hr h).2).symm

omit [Fintype I] [DecidableEq I] in
/-- It gives the diagrams in the middle the values of those of the box. -/
theorem fundamentalCharacter_insertDiagram
    (x : CapPlace (fundamentalEnds (I := I)) (0 : Fin 1) (0 : Multiset I))
    (v : FreeAlgebra k
      (StendhalAlgebra.Gen (capPair (fundamentalEnds (I := I)) (0 : Fin 1)) ({i} : Multiset I))) :
    fundamentalCharacter C D i Q (insertDiagram (Q := Q) x v) =
      fundamentalCharacter C D i Q (TensorProductAlgebra.mk Q _ (StendhalAlgebra.mk Q _ v) :
        TensorProductAlgebra Q (fundamentalEnds (I := I)) ({i} : Multiset I)) := by
  let χ := fundamentalCharacter C D i Q
  refine DFunLike.congr_fun (?_ : χ.comp (insertDiagram (Q := Q) x) =
    χ.comp ((TensorProductAlgebra.mk Q fundamentalEnds).comp
      (StendhalAlgebra.mk Q fundamentalEnds))) v
  refine FreeAlgebra.hom_ext (funext fun g => ?_)
  obtain ⟨hd, hr⟩ := middleCharacter_gen (C := C) (Q := Q) (D := D) (i := i)
    (lam := fundamentalEnds) rfl le_rfl rfl
  have hdot : ∀ b, χ (dotAt Q fundamentalEnds b) = 0 := fun b => by
    rw [dotAt]
    split_ifs with hb
    · exact finsum_induction (fun z => χ z = 0) (map_zero χ)
        (fun {a b} ha hb => by rw [map_add, ha, hb, add_zero]) fun s => hd _ s
    · exact map_zero χ
  have hred : ∀ m, χ (redAt Q fundamentalEnds m) = 0 := fun m =>
    finsum_induction (fun z => χ z = 0) (map_zero χ)
      (fun {a b} ha hb => by rw [map_add, ha, hb, add_zero]) fun s => by
        rw [map_add, (hr s.2).1, (hr s.2).2, add_zero]
  show χ (FreeAlgebra.lift k (insertGen x) (FreeAlgebra.ι k g)) = _
  refine (congrArg χ (FreeAlgebra.lift_ι_apply _ _)).trans ?_
  rcases g with s | ⟨b, s⟩ | ⟨y, hy⟩ | ⟨⟨m, s, t⟩, h⟩ | ⟨⟨m, s, t⟩, h⟩
  · show χ (idem Q fundamentalEnds (insertTriple x s)) =
      χ (idem Q fundamentalEnds (s : StendhalTriple fundamentalEnds ({i} : Multiset I)))
    rw [insertTriple_eq i fundamentalEnds x s]
    exact congrArg (fun z => χ (idem Q fundamentalEnds z))
      (StendhalTriple.eq_onePos (lam := fundamentalEnds) s).symm
  · refine Eq.trans ?_ (hd b s).symm
    exact (map_mul χ _ _).trans (mul_eq_zero_of_left (hdot _) _)
  · exact y.1.elim0
  · refine Eq.trans ?_ (hr h).1.symm
    exact (map_mul χ _ _).trans
      (mul_eq_zero_of_left ((map_mul χ _ _).trans (mul_eq_zero_of_right _ (hred _))) _)
  · refine Eq.trans ?_ (hr h).2.symm
    exact (map_mul χ _ _).trans
      (mul_eq_zero_of_left ((map_mul χ _ _).trans (mul_eq_zero_of_right _ (hred _))) _)

omit [Fintype I] in
/-- The relations of the bimodule are killed. -/
theorem fundamentalValue_eq_zero
    {z : TensorProductAlgebra Q (fundamentalEnds (I := I) ∘ gapSkip (0 : Fin 1))
        (0 : Multiset I) ⊗[k] TensorProductAlgebra Q (fundamentalEnds (I := I))
        ((0 : Multiset I) + capContent C [i] fundamentalEnds (0 : Fin 1))}
    (h : IsCapRelation C Q D [i] (lamPlus := fundamentalEnds) (j := (0 : Fin 1)) z) :
    fundamentalValue C D i Q z = 0 := by
  have hsub := subsingleton_capPlace (I := I) fundamentalEnds
  have hone : ∀ x : CapPlace (fundamentalEnds (I := I)) (0 : Fin 1) (0 : Multiset I),
      ∀ a : TensorProductAlgebra Q (fundamentalEnds (I := I)) ({i} : Multiset I),
      fundamentalValue C D i Q (capTensor C Q [i] 1 x a) = fundamentalCharacter C D i Q a := by
    intro x a
    refine (Algebra.TensorProduct.lift_tmul _ _ _ _ _).trans ?_
    rw [map_mul, map_one, one_mul]
    have h0 : emptyScalar (I := I) Q _ (idem Q _ x.triple) = 1 := by
      have := StendhalTriple.subsingleton_zero
        (lam := fundamentalEnds (I := I) ∘ gapSkip (0 : Fin 1))
      rw [← map_one (emptyScalar (I := I) Q _), ← TensorProductAlgebra.sum_idem Q,
        Fintype.sum_subsingleton _ x.triple]
    rw [h0, one_mul]
    refine (fundamentalCharacter_flip C D i Q _).trans ((map_mul _ _ _).trans ?_)
    rw [capIdem_fundamental C i Q x]
    rw [show fundamentalCharacter C D i Q (idem Q fundamentalEnds (onePos fundamentalEnds i 1)) = 1
      from middleCharacter_idem_one _ _, one_mul]
  have hplace : ∀ x : CapPlace (fundamentalEnds (I := I)) (0 : Fin 1) (0 : Multiset I),
      (∑ᶠ y : CapPlace (fundamentalEnds (I := I)) (0 : Fin 1) (0 : Multiset I),
        capTensor C Q [i] 1 y 1) = capTensor C Q [i] 1 x 1 := fun x =>
    finsum_eq_single _ x fun y hy => absurd (Subsingleton.elim y x) hy
  cases h with
  | unit =>
    obtain ⟨t⟩ : Nonempty (StendhalTriple (fundamentalEnds (I := I) ∘ gapSkip (0 : Fin 1))
        (0 : Multiset I)) := ⟨⟨⟨Fin.elim0, rfl⟩, ⟨Fin.elim0, fun a => a.elim0⟩⟩⟩
    let x₀ : CapPlace (fundamentalEnds (I := I)) (0 : Fin 1) (0 : Multiset I) :=
      ⟨(t, 0), fun m => m.elim0⟩
    rw [hplace x₀, map_sub, map_one]
    exact sub_eq_zero.2 (((hone x₀ 1).trans (map_one _)).symm)
  | box x v hv =>
    refine (hone x _).trans ((fundamentalCharacter_insertDiagram C D i Q x v).trans ?_)
    rw [← fundamentalCharacter_flip]
    refine middleCharacter_eq_zero _ _ (Submodule.span_mono ?_ hv)
    have hb : (boxIdem C Q [i] (fundamentalEnds (Fin.castSucc (0 : Fin 1)))
        (fundamentalEnds (Fin.succ (0 : Fin 1))) :
          TensorProductAlgebra Q (fundamentalEnds (I := I)) ({i} : Multiset I)) =
        idem Q fundamentalEnds (onePos fundamentalEnds i 1) := boxIdem_singleton C i Q _
    rintro y (rfl | ⟨s, hs, n, y, hy, rfl⟩)
    · exact Or.inl (congrArg (fun e : TensorProductAlgebra Q (fundamentalEnds (I := I))
        ({i} : Multiset I) => 1 - e) hb)
    · have hs' : s = onePos _ i 2 := by
        let t : StendhalTriple (fundamentalEnds (I := I)) ({i} : Multiset I) := s
        have h2 := (t.kappa_eq_zero_iff 1).1 (Nat.lt_one_iff.1 hs)
        have := t.pos_le
        show t = onePos _ i 2
        rw [t.eq_onePos]
        exact congrArg _ (by omega)
      exact Or.inr ⟨n, y, hy, congrArg₂ (fun a b : TensorProductAlgebra Q (fundamentalEnds (I := I))
        ({i} : Multiset I) => a *
          (show TensorProductAlgebra Q (fundamentalEnds (I := I)) ({i} : Multiset I) from y) * b)
        (congrArg (idem Q fundamentalEnds) hs') hb⟩
  | dot x b => exact b.elim0
  | cross x y b h hy hpos hb => exact b.elim0
  | up x y m h hpos => exact m.elim0
  | down x y m h hpos => exact m.elim0
  | fromLeft x y b => exact b.elim0
  | fromRight x y b => exact b.elim0

omit [Fintype I] [DecidableEq I] in
/-- An element of a block without black strands and without red ones has degree `0`. -/
theorem emptyScalar_of_mem_grading (ls : Fin 0 → I → ℕ) {n : ℤ} (hn : n ≠ 0)
    {a : TensorProductAlgebra Q ls (0 : Multiset I)} (ha : a ∈ grading C Q D ls 0 n) :
    emptyScalar Q ls a = 0 := by
  obtain ⟨r, rfl⟩ := (TensorProductAlgebra.algebraMap_zero_bijective Q ls).2 a
  have h := (GradedModule.component_of_mem (GradedModuleCatB.regular
    (grading C Q D ls (0 : Multiset I))).isInternal ha).symm.trans
    (GradedModule.component_of_mem_ne (GradedModuleCatB.regular
      (grading C Q D ls (0 : Multiset I))).isInternal
      (SetLike.algebraMap_mem_graded (grading C Q D ls (0 : Multiset I)) r) (Ne.symm hn))
  exact (congrArg (emptyScalar Q ls) h).trans (map_zero _)

omit [Fintype I] in
/-- The middle idempotent is not killed in the bimodule of the cup. -/
theorem one_tmul_idem_notMem :
    let T := TensorProductAlgebra Q (fundamentalEnds (I := I) ∘ gapSkip (0 : Fin 1))
        (0 : Multiset I) ⊗[k] TensorProductAlgebra Q (fundamentalEnds (I := I))
        ((0 : Multiset I) + capContent C [i] fundamentalEnds (0 : Fin 1))
    ((1 : TensorProductAlgebra Q (fundamentalEnds (I := I) ∘ gapSkip (0 : Fin 1)) (0 : Multiset I))
      ⊗ₜ[k] (idem Q fundamentalEnds (onePos fundamentalEnds i 1) :
        TensorProductAlgebra Q (fundamentalEnds (I := I)) ({i} : Multiset I)) : T) ∉
      Submodule.span T (capKilled C Q D [i] fundamentalEnds (0 : Fin 1) 0 : Set T) := by
  intro T h
  let ψ := fundamentalValue C D i Q
  let M := GradedModuleCatB.regular
    (capGrading C Q D [i] fundamentalEnds (0 : Fin 1) (0 : Multiset I))
  have hdeg : ∀ {n : ℤ}, n ≠ 0 → ∀ z : T,
      z ∈ capGrading C Q D [i] fundamentalEnds (0 : Fin 1) (0 : Multiset I) n → ψ z = 0 := by
    intro n hn z hz
    induction hz using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨p, q, hpq, a, ha, b, hb, rfl⟩ := hz
      show fundamentalValue C D i Q (a ⊗ₜ[k] b) = 0
      refine (Algebra.TensorProduct.lift_tmul _ _ _ _ _).trans ?_
      by_cases hp : p = 0
      · exact mul_eq_zero_of_right _
          (middleCharacter_of_mem_grading _ _ (n := q) (by omega) hb)
      · exact mul_eq_zero_of_left (emptyScalar_of_mem_grading C D Q _ hp ha) _
    | zero => exact map_zero ψ
    | add a b _ _ ha hb => rw [map_add, ha, hb, add_zero]
    | smul r a _ ha => rw [map_smul, ha, smul_zero]
  let ψ' : M.carrier →+ k := ψ.toLinearMap.toAddMonoidHom
  have key : ∀ z ∈ Submodule.span T
      (capKilled C Q D [i] fundamentalEnds (0 : Fin 1) 0 : Set T), ψ z = 0 := by
    intro z hz
    induction hz using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨y, hy, n, rfl⟩ := hz
      by_cases hn : n = 0
      · subst hn
        obtain ⟨S, hS⟩ := GradedModule.exists_sum_component M.isInternal y
        have h0 := fundamentalValue_eq_zero C D i Q hy
        by_cases hmem : (0 : ℤ) ∈ S
        · have h1 : ψ' (∑ m ∈ S, GradedModule.component M.isInternal m y) = 0 :=
            (congrArg ψ' hS).trans h0
          rw [map_sum] at h1
          exact (Finset.sum_eq_single_of_mem
            (f := fun m => ψ' (GradedModule.component M.isInternal m y)) (0 : ℤ) hmem fun m _ hm =>
              hdeg hm _ (GradedModule.component_mem M.isInternal m y)).symm.trans h1
        · show ψ' (GradedModule.component M.isInternal 0 y) = 0
          refine (congrArg ψ' ?_).trans (map_zero ψ')
          conv_lhs => rw [← hS]
          rw [map_sum]
          exact Finset.sum_eq_zero fun m hm => GradedModule.component_of_mem_ne M.isInternal
            (GradedModule.component_mem M.isInternal m y) fun e => hmem (e ▸ hm)
      · exact hdeg hn _ (GradedModule.component_mem M.isInternal n y)
    | zero => exact map_zero ψ'
    | add a b _ _ ha hb =>
      exact (map_add ψ' a b).trans ((congrArg₂ (· + ·) ha hb).trans (add_zero 0))
    | smul r a _ ha => exact (map_mul ψ r a).trans (mul_eq_zero_of_right _ ha)
  have h1 := key _ h
  replace h1 := (Algebra.TensorProduct.lift_tmul _ _ _ _ _).symm.trans h1
  rw [map_one, one_mul] at h1
  exact one_ne_zero ((middleCharacter_idem_one (C := C) (D := D) _ _).symm.trans h1)

end FoamCat.Webster
