/-
Three plain Hopf pairings whose contraction changes under a slide.
-/
import Canon.Hopf.DualHopfAlgebra
import Canon.Lemmas.HandleCalculus.CCC.TripleCode.Slide
import Canon.Lemmas.HandleCalculus.Triplets.TraceIntegrals
import Canon.Lemmas.Hopf.DualIntegral
import Canon.Lemmas.Hopf.GroupDouble
import Canon.RingTheory.HopfAlgebra.DualityPairing
import Mathlib.Analysis.Complex.Basic
import Mathlib.RepresentationTheory.Maschke
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra

/-!
# Plain Hopf pairings do not give an invariant of slides

Let `G` be a finite group, `A = ℂ[G]` and `B = C` its dual, with the evaluation between `A` and
either of them and with the product of the counits between `B` and `C`.  All three are plain
Hopf pairings, and they satisfy the identity between three pairings in which the first legs of
`a` and `b` are paired.  Nevertheless a slide of a curve of the first colour changes their
contraction unless `G` is commutative: the contraction counts maps to `G`, and the words read
along the curves of the other two colours are transformed in opposite orders.

## Main results

* `HandleCalculus.PlainPairings.value_eq_sum`: the contraction as a count of maps to `G`.
* `HandleCalculus.PlainPairings.contraction_afterSlide_eq`: for doublets the slide keeps the
  contraction.
* `HandleCalculus.PlainPairings.exists_contraction_slide_ne`: the counterexample.
-/

open Coalgebra WithConv HopfAlgebra TensorProduct

noncomputable section

namespace HandleCalculus.PlainPairings

variable (G : Type) [Group G] [Fintype G]

/-- The group algebra. -/
abbrev GroupAlg := MonoidAlgebra ℂ G

/-- The functions on the group. -/
abbrev FunAlg := Hopf.Dual ℂ (MonoidAlgebra ℂ G)

/-- The evaluation, the group algebra first. -/
def evalFirst : GroupAlg G →ₗ[ℂ] FunAlg G →ₗ[ℂ] ℂ :=
  (Hopf.Dual.linearEquiv ℂ (GroupAlg G)).toLinearMap.flip

/-- The evaluation, the functions first. -/
def evalLast : FunAlg G →ₗ[ℂ] GroupAlg G →ₗ[ℂ] ℂ :=
  (Hopf.Dual.linearEquiv ℂ (GroupAlg G)).toLinearMap

/-- The product of the two counits. -/
def counits : FunAlg G →ₗ[ℂ] FunAlg G →ₗ[ℂ] ℂ :=
  (LinearMap.mul ℂ ℂ).compl₁₂ (counit (R := ℂ)) (counit (R := ℂ))

/-- The average of the group. -/
def average : GroupAlg G :=
  (Fintype.card G : ℂ)⁻¹ • ∑ g : G, MonoidAlgebra.single g 1

/-- The indicator of the unit. -/
def delta : FunAlg G :=
  toConv (Hopf.coeffOne ℂ G)

variable {G}

omit [Group G] [Fintype G] in
@[simp]
theorem evalFirst_apply (x : GroupAlg G) (f : FunAlg G) : evalFirst G x f = f x :=
  rfl

omit [Group G] [Fintype G] in
@[simp]
theorem evalLast_apply (x : GroupAlg G) (f : FunAlg G) : evalLast G f x = f x :=
  rfl

@[simp]
theorem counits_apply (f f' : FunAlg G) : counits G f f' = f 1 * f' 1 :=
  rfl

omit [Fintype G] in
theorem delta_single [DecidableEq G] (g : G) :
    delta G (MonoidAlgebra.single g 1) = if g = 1 then 1 else 0 := by
  exact Hopf.coeffOne_single g (1 : ℂ)

theorem isHopfPairing_evalFirst : IsHopfPairing (evalFirst G) where
  mul_left x y f := (Hopf.Dual.dualDistrib_comul_tmul ℂ (GroupAlg G) f x y).symm.trans
    (Hopf.Dual.mul'_map_eval ℂ (GroupAlg G) (comul (R := ℂ) f) x y).symm
  mul_right _ _ _ := rfl
  one_left _ := rfl
  one_right _ := rfl
  antipode_left _ _ := rfl

theorem isHopfPairing_evalLast : IsHopfPairing (evalLast G) where
  mul_left _ _ _ := rfl
  mul_right f x y := (Hopf.Dual.dualDistrib_comul_tmul ℂ (GroupAlg G) f x y).symm.trans
    (Hopf.Dual.mul'_map_eval ℂ (GroupAlg G) (comul (R := ℂ) f) x y).symm
  one_left _ := rfl
  one_right _ := rfl
  antipode_left _ _ := rfl

theorem isHopfPairing_counits : IsHopfPairing (counits G) := by
  have h : ∀ (f : FunAlg G) (s t : ℂ), LinearMap.mul' ℂ ℂ (TensorProduct.map
      (s • counit (R := ℂ) (A := FunAlg G)) (t • counit) (comul (R := ℂ) f)) =
        s * t * counit f := fun f s t => by
    conv_lhs => rw [← (ℛ ℂ f).eq]
    simp only [map_sum, TensorProduct.map_tmul, LinearMap.mul'_apply, LinearMap.smul_apply,
      smul_eq_mul]
    have e := congrArg (counit (R := ℂ)) (Coalgebra.sum_counit_smul (ℛ ℂ f))
    simp only [map_sum, map_smul, smul_eq_mul] at e
    conv_rhs => rw [← e, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hl : ∀ x : FunAlg G, counits G x = counit (R := ℂ) x • counit (R := ℂ) :=
    fun x => LinearMap.ext fun b => rfl
  have hr : ∀ b : FunAlg G, (counits G).flip b = counit (R := ℂ) b • counit (R := ℂ) :=
    fun b => LinearMap.ext fun x => mul_comm _ _
  constructor
  · intro x y b
    rw [hl, hl x, hl y, h]
    simp
  · intro x b c
    rw [hr b, hr c, h]
    simp [hl]
    ring
  · exact fun a => by simp [hl]
  · exact fun x => by simp [hl]
  · intro x a
    simp [hl, HopfAlgebra.counit_antipode]

/-- The identity in which the first legs of the first two algebras are paired. -/
theorem sum_legs_eq (a : GroupAlg G) (b c : FunAlg G) :
    (∑ i ∈ (ℛ ℂ a).index, ∑ j ∈ (ℛ ℂ b).index, ∑ l ∈ (ℛ ℂ c).index,
      evalFirst G ((ℛ ℂ a).left i) ((ℛ ℂ b).left j) *
        counits G ((ℛ ℂ b).right j) ((ℛ ℂ c).left l) *
        evalLast G ((ℛ ℂ c).right l) ((ℛ ℂ a).right i)) =
    ∑ i ∈ (ℛ ℂ a).index, ∑ j ∈ (ℛ ℂ b).index, ∑ l ∈ (ℛ ℂ c).index,
      evalFirst G ((ℛ ℂ a).right i) ((ℛ ℂ b).right j) *
        counits G ((ℛ ℂ b).left j) ((ℛ ℂ c).right l) *
        evalLast G ((ℛ ℂ c).left l) ((ℛ ℂ a).left i) := by
  have hl : ∀ (f : FunAlg G) (x : GroupAlg G),
      (∑ j ∈ (ℛ ℂ f).index, (ℛ ℂ f).right j x * (ℛ ℂ f).left j 1 = f x) ∧
      ∑ j ∈ (ℛ ℂ f).index, (ℛ ℂ f).left j x * (ℛ ℂ f).right j 1 = f x := fun f x => by
    have key : ∀ u v : GroupAlg G,
        ∑ j ∈ (ℛ ℂ f).index, (ℛ ℂ f).left j u * (ℛ ℂ f).right j v = f (u * v) := fun u v => by
      have e := congrArg (fun t => Hopf.Dual.dualDistrib ℂ (GroupAlg G) t (u ⊗ₜ v)) (ℛ ℂ f).eq
      simp only [map_sum, LinearMap.coe_sum, Finset.sum_apply] at e
      exact e.trans (Hopf.Dual.dualDistrib_comul_tmul ℂ (GroupAlg G) f u v)
    refine ⟨?_, by rw [key, mul_one]⟩
    rw [← one_mul x, ← key, one_mul]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  simp only [evalFirst_apply, evalLast_apply, counits_apply]
  have e : ∀ (u v : GroupAlg G),
      (∑ j ∈ (ℛ ℂ b).index, ∑ l ∈ (ℛ ℂ c).index, (ℛ ℂ b).left j u *
          ((ℛ ℂ b).right j 1 * (ℛ ℂ c).left l 1) * (ℛ ℂ c).right l v = b u * c v) ∧
      ∑ j ∈ (ℛ ℂ b).index, ∑ l ∈ (ℛ ℂ c).index, (ℛ ℂ b).right j u *
          ((ℛ ℂ b).left j 1 * (ℛ ℂ c).right l 1) * (ℛ ℂ c).left l v = b u * c v := fun u v => by
    constructor
    · rw [← (hl b u).2, ← (hl c v).1, Finset.sum_mul_sum]
      exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => by ring
    · rw [← (hl b u).1, ← (hl c v).2, Finset.sum_mul_sum]
      exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => by ring
  simp only [(e _ _).1, (e _ _).2]
  have hsw := congrArg (TensorProduct.lift ((LinearMap.mul ℂ ℂ).compl₁₂
    (Hopf.Dual.linearEquiv ℂ _ b) (Hopf.Dual.linearEquiv ℂ _ c))) (Coalgebra.comm_comul (R := ℂ) a)
  rw [← (ℛ ℂ a).eq] at hsw
  simpa using hsw.symm

section Value

open Trisection.Code (signMap)

variable {gA gB gC : ℕ} {XAB XBC XCA : Type*} [Fintype XAB] [DecidableEq XAB] [Fintype XBC]
  [DecidableEq XBC] [Fintype XCA] [DecidableEq XCA] [DecidableEq G]

omit [Group G] [Fintype G] [DecidableEq G] in
/-- A convolution product of forms at a group element is their product. -/
private theorem prod_single (l : List (WithConv (GroupAlg G →ₗ[ℂ] ℂ))) (g : G) :
    l.prod (MonoidAlgebra.single g 1) =
      (l.map fun f => f (MonoidAlgebra.single g 1)).prod := by
  induction l with
  | nil => simp [LinearMap.convOne_def]
  | cons f l ih => simp [List.prod_cons, ← ih, LinearMap.convMul_apply]

omit [DecidableEq G] in
/-- A convolution product of evaluations at group elements is the evaluation at their product. -/
private theorem prod_eval {X : Type*} (l : List X) (w : X → G) :
    (l.map fun x => toConv (Hopf.Dual.eval ℂ (GroupAlg G) (MonoidAlgebra.single (w x) 1))).prod =
      toConv (Hopf.Dual.eval ℂ (GroupAlg G) (MonoidAlgebra.single (l.map w).prod 1)) := by
  induction l with
  | nil => exact (Hopf.Dual.toConv_eval_one ℂ (GroupAlg G)).symm
  | cons x l ih =>
    rw [List.map_cons, List.prod_cons, ih, Hopf.Dual.toConv_eval_mul, List.map_cons,
      List.prod_cons, MonoidAlgebra.single_mul_single, one_mul]

omit [DecidableEq G] in
/-- The average paired with the forms along the curves of the first colour. -/
private theorem curvesValue_average {X : Type*} [Fintype X] {L : Fin gA → List X}
    (hL : (List.ofFn L).flatten.Nodup ∧ ∀ x, x ∈ (List.ofFn L).flatten) (o : X → Fin gA)
    (ho : ∀ i, ∀ x ∈ L i, o x = i) (h : X → WithConv (GroupAlg G →ₗ[ℂ] ℂ)) :
    curvesValue L (average G) h = ((Fintype.card G : ℂ)⁻¹) ^ gA *
      ∑ s : Fin gA → G, ∏ x, h x (MonoidAlgebra.single (s (o x)) 1) := by
  classical
  simp only [curvesValue, average, map_smul, map_sum, prod_single, List.map_map, smul_eq_mul,
    Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [Fintype.prod_sum]
  refine congrArg _ (Finset.sum_congr rfl fun s _ => ?_)
  have e : (Finset.univ : Finset X) = (List.ofFn L).flatten.toFinset :=
    (Finset.eq_univ_of_forall fun x => List.mem_toFinset.2 (hL.2 x)).symm
  rw [e, List.prod_toFinset _ hL.1, List.map_flatten, List.prod_flatten, List.map_map,
    List.map_ofFn, List.prod_ofFn]
  refine Finset.prod_congr rfl fun i _ => congrArg List.prod (List.map_congr_left fun x hx => ?_)
  rw [ho i x hx]
  rfl

/-- The functions paired with evaluations along curves test whether the words are trivial. -/
private theorem curvesValue_delta {g : ℕ} {X : Type*} (L : Fin g → List X) (w : X → G)
    (h : X → WithConv (FunAlg G →ₗ[ℂ] ℂ))
    (hh : ∀ x, h x = toConv (Hopf.Dual.eval ℂ (GroupAlg G) (MonoidAlgebra.single (w x) 1))) :
    curvesValue L (delta G) h = if ∀ i, ((L i).map w).prod = 1 then 1 else 0 := by
  have e : ∀ i, ((L i).map h).prod (delta G) =
      if ((L i).map w).prod = 1 then 1 else 0 := fun i => by
    rw [List.map_congr_left fun x _ => hh x, prod_eval]
    exact delta_single _
  simp [curvesValue, e, Fintype.prod_boole]

/-- **The contraction counts maps to the group**: an element for each curve of the first colour,
such that along every curve of the other two colours the signed product of those of the curves
crossed is trivial. -/
theorem value_eq_sum (L : TripleCode gA gB gC XAB XBC XCA) (hL : L.IsSimple)
    (o : XAB ⊕ XCA → Fin gA) (ho : ∀ i, ∀ x ∈ L.curveA i, o x = i) :
    L.value (evalFirst G) (counits G) (evalLast G) (average G) (delta G) (delta G) =
      ((Fintype.card G : ℂ)⁻¹) ^ gA * (Finset.univ.filter fun s : Fin gA → G =>
        (∀ i, ((L.curveB i).map (Sum.elim (fun x => s (o (Sum.inl x)) ^ (L.signAB x : ℤ))
          fun _ => 1)).prod = 1) ∧
        ∀ i, ((L.curveC i).map (Sum.elim (fun _ => 1)
          fun z => s (o (Sum.inr z)) ^ (L.signCA z : ℤ))).prod = 1).card := by
  classical
  rw [TripleCode.value_eq_sum_otherForm _ _ _ _ hL]
  simp only [curvesValue_average hL.curveA_once o ho, mul_assoc, ← Finset.mul_sum,
    Finset.sum_mul]
  refine congrArg _ ?_
  rw [Finset.sum_comm, Finset.natCast_card_filter]
  refine Finset.sum_congr rfl fun s _ => ?_
  refine (Kuperberg.multilinear_eq_sum_coord (Module.finBasis ℂ (GroupAlg G))
    (TripleCode.otherForm (evalFirst G) (counits G) (evalLast G) L hL (delta G) (delta G))
    fun x => MonoidAlgebra.single (s (o x)) 1).symm.trans ?_
  rw [TripleCode.otherForm_apply]
  have hS : ∀ (σ : ℤˣ) (g : G), signMap ℂ σ (MonoidAlgebra.single g (1 : ℂ)) =
      MonoidAlgebra.single (g ^ (σ : ℤ)) 1 := fun σ g => by
    rcases Int.units_eq_one_or σ with rfl | rfl <;> simp [signMap]
  have hB : ∀ x, toConv (evalFirst G (signMap ℂ (L.signAB x)
      (MonoidAlgebra.single (s (o (Sum.inl x))) 1))) = toConv (Hopf.Dual.eval ℂ (GroupAlg G)
        (MonoidAlgebra.single (s (o (Sum.inl x)) ^ (L.signAB x : ℤ)) 1)) := fun x => by
    rw [hS]
    rfl
  have hC : ∀ z, toConv ((evalLast G).flip (MonoidAlgebra.single (s (o (Sum.inr z))) 1) ∘ₗ
      signMap ℂ (L.signCA z)) = toConv (Hopf.Dual.eval ℂ (GroupAlg G)
        (MonoidAlgebra.single (s (o (Sum.inr z)) ^ (L.signCA z : ℤ)) 1)) := fun z => by
    rw [← hS]
    rcases Int.units_eq_one_or (L.signCA z) with hz | hz <;> rw [hz] <;>
      simp only [signMap, if_true, neg_units_ne_self, if_false] <;> rfl
  have hQ : ∀ (σ : ℤˣ) (f : FunAlg G), toConv (counits G (signMap ℂ σ f)) =
      counit (R := ℂ) f • toConv (Hopf.Dual.eval ℂ (GroupAlg G) (MonoidAlgebra.single 1 1)) := by
    intro σ f
    have hc : counit (R := ℂ) (signMap ℂ σ f) = counit (R := ℂ) f := by
      rcases Int.units_eq_one_or σ with rfl | rfl <;> simp [signMap]
    rw [← hc]
    rfl
  let uC : XBC ⊕ XCA → Module.Dual ℂ (FunAlg G) := Sum.elim
    (fun _ => Hopf.Dual.eval ℂ (GroupAlg G) (MonoidAlgebra.single 1 1))
    fun z => Hopf.Dual.eval ℂ (GroupAlg G)
      (MonoidAlgebra.single (s (o (Sum.inr z)) ^ (L.signCA z : ℤ)) 1)
  have hCterm : ∀ b : XBC → Fin (Module.finrank ℂ (FunAlg G)),
      curvesValue L.curveC (delta G) (Sum.elim
          (fun y => toConv (counits G (signMap ℂ (L.signBC y)
            (Module.finBasis ℂ (FunAlg G) (b y)))))
          (fun z => toConv ((evalLast G).flip (MonoidAlgebra.single (s (o (Sum.inr z))) 1) ∘ₗ
            signMap ℂ (L.signCA z)))) =
        (∏ y, counit (R := ℂ) (Module.finBasis ℂ (FunAlg G) (b y))) *
          curvesValue L.curveC (delta G) fun x => toConv (uC x) := fun b => by
    let c : XBC ⊕ XCA → ℂ :=
      Sum.elim (fun y => counit (R := ℂ) (Module.finBasis ℂ (FunAlg G) (b y))) fun _ => 1
    have e := (curvesForm L.curveC hL.curveC_once (delta G)).map_smul_univ c uC
    rw [curvesForm_apply, curvesForm_apply, smul_eq_mul, Fintype.prod_sum_type] at e
    simp only [c, Sum.elim_inl, Sum.elim_inr, Finset.prod_const_one, mul_one] at e
    refine Eq.trans ?_ e
    refine Finset.prod_congr rfl fun i _ => congrArg
      (fun l : List (WithConv (FunAlg G →ₗ[ℂ] ℂ)) => l.prod.ofConv (delta G))
      (List.map_congr_left fun x _ => ?_)
    rcases x with y | z
    · exact hQ _ _
    · simp [uC, hC]
  simp only [hCterm, ← mul_assoc, ← Finset.sum_mul]
  let uB : XAB → Module.Dual ℂ (FunAlg G) := fun x => Hopf.Dual.eval ℂ (GroupAlg G)
    (MonoidAlgebra.single (s (o (Sum.inl x)) ^ (L.signAB x : ℤ)) 1)
  let F := (curvesForm L.curveB hL.curveB_once (delta G)).currySum uB
  have hF : ∀ v : XBC → Module.Dual ℂ (FunAlg G), F v = curvesValue L.curveB (delta G)
      (Sum.elim (fun x => toConv (uB x)) fun y => toConv (v y)) := fun v => by
    rw [MultilinearMap.currySum_apply', curvesForm_apply]
    refine Finset.prod_congr rfl fun i _ => congrArg
      (fun l : List (WithConv (FunAlg G →ₗ[ℂ] ℂ)) => l.prod.ofConv (delta G))
      (List.map_congr_left fun x _ => ?_)
    cases x <;> rfl
  have hBterm := Kuperberg.multilinear_dual_eq_sum_apply (Module.finBasis ℂ (FunAlg G)) F
    fun _ => counit (R := ℂ)
  simp only [hF] at hBterm
  simp only [hB, mul_comm (curvesValue L.curveB (delta G) _) (∏ y, _)]
  rw [← hBterm,
    curvesValue_delta L.curveB (Sum.elim (fun x => s (o (Sum.inl x)) ^ (L.signAB x : ℤ))
      fun _ => 1) _ (fun x => ?_),
    curvesValue_delta L.curveC (Sum.elim (fun _ => 1)
      fun z => s (o (Sum.inr z)) ^ (L.signCA z : ℤ)) _ (fun x => ?_)]
  · rw [ite_and]
    split_ifs <;> simp
  · cases x <;> rfl
  · rcases x with x | y
    · rfl
    · refine WithConv.ext (LinearMap.ext fun f => ?_)
      simp
      rfl

end Value

/-- A datum of genus three: the second and third curve of the first colour cross one curve of
each other colour. -/
def beforeSlide : Trisection.Code 3 where
  numAB := 2
  numBC := 0
  numCA := 2
  curveA := ![[], [Sum.inl 0, Sum.inr 0], [Sum.inl 1, Sum.inr 1]]
  curveB := ![[Sum.inl 0, Sum.inl 1], [], []]
  curveC := ![[Sum.inr 0, Sum.inr 1], [], []]
  signAB := fun _ => 1
  signBC := fun _ => 1
  signCA := fun _ => 1
  curveA_once := ⟨by decide, by rintro (x | x) <;> fin_cases x <;> simp [List.ofFn_succ]⟩
  curveB_once := ⟨by decide, by rintro (x | x) <;> fin_cases x <;> simp [List.ofFn_succ]⟩
  curveC_once := ⟨by decide, by rintro (x | x) <;> fin_cases x <;> simp [List.ofFn_succ]⟩

/-- That datum with the first curve of the first colour slid over the second. -/
def afterSlide : Trisection.Code 3 where
  numAB := 3
  numBC := 0
  numCA := 3
  curveA := ![[Sum.inl 2, Sum.inr 2], [Sum.inl 0, Sum.inr 0], [Sum.inl 1, Sum.inr 1]]
  curveB := ![[Sum.inl 0, Sum.inl 2, Sum.inl 1], [], []]
  curveC := ![[Sum.inr 2, Sum.inr 0, Sum.inr 1], [], []]
  signAB := fun _ => 1
  signBC := fun _ => 1
  signCA := fun _ => 1
  curveA_once := ⟨by decide, by rintro (x | x) <;> fin_cases x <;> simp [List.ofFn_succ]⟩
  curveB_once := ⟨by decide, by rintro (x | x) <;> fin_cases x <;> simp [List.ofFn_succ]⟩
  curveC_once := ⟨by decide, by rintro (x | x) <;> fin_cases x <;> simp [List.ofFn_succ]⟩

/-- With doublets the slide keeps the contraction. -/
theorem contraction_afterSlide_eq {k A B C : Type*} [Field k] [Ring A] [HopfAlgebra k A]
    [FiniteDimensional k A] [Ring B] [HopfAlgebra k B] [FiniteDimensional k B] [Ring C]
    [HopfAlgebra k C] [FiniteDimensional k C] (P : A →ₗ[k] B →ₗ[k] k) (Q : B →ₗ[k] C →ₗ[k] k)
    (R : C →ₗ[k] A →ₗ[k] k) (ΛA : A) (ΛB : B) (ΛC : C) (hP : Hopf.IsDoubletPairing P)
    (hR : Hopf.IsDoubletPairing R) (hΛ : IsCotrace k ΛA) :
    afterSlide.stateSum P Q R ΛA ΛB ΛC = beforeSlide.stateSum P Q R ΛA ΛB ΛC := by
  let c : Fin 2 → Fin 3 := Fin.castSucc
  refine TripleCode.value_slide P Q R ΛA ΛB ΛC hP hR hΛ (TripleCode.ofCode beforeSlide)
    (TripleCode.ofCode afterSlide) (TripleCode.isSimple_ofCode _) (TripleCode.isSimple_ofCode _)
    (r := 0) (j := 1) (by decide) true c (fun _ => (2 : Fin 3)) c (fun _ => (2 : Fin 3))
    (by unfold Function.Bijective Function.Injective Function.Surjective; decide)
    (u := []) (v := []) rfl rfl (by decide)
    ![([0, 2] : List (Fin 3)), ([1] : List (Fin 3))] ?_ ?_ ?_
    ![([2, 0] : List (Fin 3)), ([1] : List (Fin 3))] ?_ ?_ ?_ rfl (fun _ => rfl)
    (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl)
  · intro (x : Fin 2) h
    fin_cases x
    all_goals first
      | rfl
      | (rcases List.mem_cons.1 h with h | h
         · cases h
         · rcases List.mem_cons.1 h with h | h
           · cases h
           · exact absurd h List.not_mem_nil)
  · intro (x : Fin 2) h
    fin_cases x
    all_goals first
      | rfl
      | exact (h List.mem_cons_self).elim
  · intro i
    fin_cases i <;> rfl
  · intro (x : Fin 2) h
    fin_cases x
    all_goals first
      | rfl
      | (rcases List.mem_cons.1 h with h | h
         · cases h
         · rcases List.mem_cons.1 h with h | h
           · cases h
           · exact absurd h List.not_mem_nil)
  · intro (x : Fin 2) h
    fin_cases x
    all_goals first
      | rfl
      | exact (h (List.mem_cons_of_mem _ List.mem_cons_self)).elim
  · intro i
    fin_cases i <;> rfl

/-- **Plain Hopf pairings give no invariant of slides**: three semisimple Hopf algebras with
plain Hopf pairings that satisfy the identity pairing the first legs of `a` and `b`, whose
normalised contraction is not zero at the stabilising datum and changes under a slide. -/
theorem exists_contraction_slide_ne :
    ∃ (A B C : Type) (_ : Ring A) (_ : HopfAlgebra ℂ A) (_ : FiniteDimensional ℂ A)
      (_ : Ring B) (_ : HopfAlgebra ℂ B) (_ : FiniteDimensional ℂ B)
      (_ : Ring C) (_ : HopfAlgebra ℂ C) (_ : FiniteDimensional ℂ C)
      (_ : IsSemisimpleRing A) (_ : IsSemisimpleRing B) (_ : IsSemisimpleRing C)
      (P : A →ₗ[ℂ] B →ₗ[ℂ] ℂ) (Q : B →ₗ[ℂ] C →ₗ[ℂ] ℂ) (R : C →ₗ[ℂ] A →ₗ[ℂ] ℂ)
      (ΛA : A) (ΛB : B) (ΛC : C),
      (HopfAlgebra.IsHopfPairing P ∧ HopfAlgebra.IsHopfPairing Q ∧ HopfAlgebra.IsHopfPairing R) ∧
      (∀ a b c,
        (∑ i ∈ (ℛ ℂ a).index, ∑ j ∈ (ℛ ℂ b).index, ∑ l ∈ (ℛ ℂ c).index,
          P ((ℛ ℂ a).left i) ((ℛ ℂ b).left j) * Q ((ℛ ℂ b).right j) ((ℛ ℂ c).left l) *
            R ((ℛ ℂ c).right l) ((ℛ ℂ a).right i)) =
        ∑ i ∈ (ℛ ℂ a).index, ∑ j ∈ (ℛ ℂ b).index, ∑ l ∈ (ℛ ℂ c).index,
          P ((ℛ ℂ a).right i) ((ℛ ℂ b).right j) * Q ((ℛ ℂ b).left j) ((ℛ ℂ c).right l) *
            R ((ℛ ℂ c).left l) ((ℛ ℂ a).left i)) ∧
      ((Hopf.IsLeftIntegral ℂ ΛA ∧ Hopf.IsRightIntegral ℂ ΛA ∧ counit (R := ℂ) ΛA = 1) ∧
        (Hopf.IsLeftIntegral ℂ ΛB ∧ Hopf.IsRightIntegral ℂ ΛB ∧ counit (R := ℂ) ΛB = 1) ∧
        Hopf.IsLeftIntegral ℂ ΛC ∧ Hopf.IsRightIntegral ℂ ΛC ∧ counit (R := ℂ) ΛC = 1) ∧
      Trisection.Code.stabilising.stateSum P Q R ΛA ΛB ΛC ≠ 0 ∧
      beforeSlide.stateSum P Q R ΛA ΛB ΛC ≠ afterSlide.stateSum P Q R ΛA ΛB ΛC := by
  let G := Equiv.Perm (Fin 3)
  have hG : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have : NeZero (Nat.card G : ℂ) := ⟨by rwa [Nat.card_eq_fintype_card]⟩
  have hA : IsSemisimpleRing (GroupAlg G) := inferInstance
  have hD : IsSemisimpleRing (FunAlg G) := isSemisimpleRing_dual ℂ (GroupAlg G)
  have hav : ∀ g : G, MonoidAlgebra.single g 1 * average G = average G ∧
      average G * MonoidAlgebra.single g 1 = average G := fun g => by
    rw [average, mul_smul_comm, smul_mul_assoc]
    refine ⟨congrArg _ ?_, congrArg _ ?_⟩
    · exact (Finset.mul_sum _ _ _).trans
        (Fintype.sum_equiv (Equiv.mulLeft g) _ _ fun _ => by simp)
    · exact (Finset.sum_mul _ _ _).trans
        (Fintype.sum_equiv (Equiv.mulRight g) _ _ fun _ => by simp)
  have hint : Hopf.IsLeftIntegral ℂ (average G) ∧ Hopf.IsRightIntegral ℂ (average G) := by
    constructor <;> intro x <;> induction x using MonoidAlgebra.induction_linear with
    | zero => simp
    | add u v hu hv => simp [add_mul, mul_add, add_smul, hu, hv]
    | single g r =>
      rw [show MonoidAlgebra.single g r = r • MonoidAlgebra.single g (1 : ℂ) by simp]
      simp only [smul_mul_assoc, mul_smul_comm, hav, map_smul, smul_eq_mul]
      simp
  have hdelta : Hopf.IsLeftIntegral ℂ (delta G) ∧ Hopf.IsRightIntegral ℂ (delta G) ∧
      counit (R := ℂ) (delta G) = 1 :=
    ⟨(Hopf.Dual.isLeftIntegral_toConv_iff _).2 Hopf.isLeftIntegralOn_coeffOne,
      (Hopf.Dual.isRightIntegral_toConv_iff _).2 Hopf.isRightIntegralOn_coeffOne,
      (Hopf.Dual.counit_apply ℂ _ _).trans (by
        simpa [MonoidAlgebra.one_def] using delta_single (G := G) 1)⟩
  have hv : ∀ (D : Trisection.Code 3) (o : Fin D.numAB ⊕ Fin D.numCA → Fin 3)
      (ho : ∀ i, ∀ x ∈ D.curveA i, o x = i),
      D.stateSum (evalFirst G) (counits G) (evalLast G) (average G) (delta G) (delta G) =
        ((Fintype.card G : ℂ)⁻¹) ^ 3 * (Finset.univ.filter fun s : Fin 3 → G =>
          (∀ i, ((D.curveB i).map (Sum.elim (fun x => s (o (Sum.inl x)) ^ (D.signAB x : ℤ))
            fun _ => 1)).prod = 1) ∧
          ∀ i, ((D.curveC i).map (Sum.elim (fun _ => 1)
            fun z => s (o (Sum.inr z)) ^ (D.signCA z : ℤ))).prod = 1).card := fun D o ho =>
    (TripleCode.value_ofCode _ _ _ _ _ _ D).symm.trans
      (value_eq_sum (TripleCode.ofCode D) (TripleCode.isSimple_ofCode D) o ho)
  refine ⟨GroupAlg G, FunAlg G, FunAlg G, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    hA, hD, hD, evalFirst G, counits G, evalLast G, average G, delta G, delta G,
    ⟨isHopfPairing_evalFirst, isHopfPairing_counits, isHopfPairing_evalLast⟩, sum_legs_eq,
    ⟨⟨hint.1, hint.2, by simp [average, hG]⟩, hdelta, hdelta⟩, ?_, ?_⟩
  · rw [hv _ (Sum.elim ![0, 1] ![0, 2]) (by decide)]
    refine mul_ne_zero (pow_ne_zero _ (inv_ne_zero hG)) (Nat.cast_ne_zero.2 ?_)
    refine Finset.card_ne_zero_of_mem (a := fun _ => 1) ?_
    simp [Trisection.Code.stabilising, Fin.forall_fin_succ]
  · rw [hv _ (Sum.elim ![1, 2] ![1, 2]) (by decide),
      hv _ (Sum.elim ![1, 2, 0] ![1, 2, 0]) (by decide)]
    refine fun h => ?_
    replace h := Nat.cast_injective (mul_left_cancel₀ (pow_ne_zero _ (inv_ne_zero hG)) h)
    revert h
    simp [beforeSlide, afterSlide, Fin.forall_fin_succ]
    decide

end HandleCalculus.PlainPairings

end
