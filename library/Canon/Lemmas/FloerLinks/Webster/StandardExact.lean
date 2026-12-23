/-
Exactness of standardization functors.
-/
import Canon.Lemmas.Stratified.RegularFiltration

/-!
# Exactness of standardization

Tensoring with a bimodule that is projective as a right module keeps exact sequences exact. In a
standard stratification with an anti-automorphism of the ring that fixes the idempotents, the
bimodules of the strata are projective on the right, so standardization is exact. This is the
abstract form of Proposition 5.7 of Webster.

## Main results

* `FloerLinks.Webster.exact_balancedTensorMap`,
  `FloerLinks.Webster.injective_balancedTensorMap`
* `FloerLinks.Webster.projective_standardBimodule_of_antiautomorphism`
-/

universe u

open MulOpposite

noncomputable section

namespace FloerLinks.Webster

section Tensor

variable {A C N : Type u} [Ring A] [Ring C] [AddCommGroup N] [Module A N] [Module Cᵐᵒᵖ N]
  [SMulCommClass A Cᵐᵒᵖ N] [Module.Projective Cᵐᵒᵖ N]

/-- A projective right module `N` makes `N ⊗ P` a natural retract of a direct sum of copies
of `P`. -/
theorem exists_natural_retract : ∃ (r : ∀ (P : Type u) [AddCommGroup P] [Module C P],
      Bimodule.balancedTensor A C N P →+ (N →₀ P))
    (b : ∀ (P : Type u) [AddCommGroup P] [Module C P],
      (N →₀ P) →+ Bimodule.balancedTensor A C N P),
    (∀ (P : Type u) [AddCommGroup P] [Module C P] (t : Bimodule.balancedTensor A C N P),
      b P (r P t) = t) ∧
    (∀ (P Q : Type u) [AddCommGroup P] [Module C P] [AddCommGroup Q] [Module C Q] (f : P →ₗ[C] Q),
      (∀ t, r Q (Bimodule.balancedTensorMap A C N f t) =
        Finsupp.mapRange f f.map_zero (r P t)) ∧
      ∀ l, b Q (Finsupp.mapRange f f.map_zero l) =
        Bimodule.balancedTensorMap A C N f (b P l)) := by
  obtain ⟨s, hs⟩ := Module.projective_def'.1 (inferInstance : Module.Projective Cᵐᵒᵖ N)
  let aux (P : Type u) [AddCommGroup P] [Module C P] : N →+ P →+ (N →₀ P) :=
    { toFun := fun n =>
        { toFun := fun p => Finsupp.mapRange (fun c => c.unop • p) (by simp) (s n)
          map_zero' := Finsupp.ext fun q => by simp
          map_add' := fun p p' => Finsupp.ext fun q => by simp }
      map_zero' := AddMonoidHom.ext fun p => Finsupp.ext fun q => by simp
      map_add' := fun n n' => AddMonoidHom.ext fun p => Finsupp.ext fun q => by simp [add_smul] }
  have hbal : ∀ (P : Type u) [AddCommGroup P] [Module C P] (c : C) (n : N) (p : P),
      aux P (op c • n) p = aux P n (c • p) := fun P _ _ c n p => Finsupp.ext fun q => by
    simp [aux, mul_smul]
  let back (P : Type u) [AddCommGroup P] [Module C P] :
      (N →₀ P) →+ Bimodule.balancedTensor A C N P :=
    Finsupp.liftAddHom fun m => AddMonoidHom.mk' (Bimodule.balancedTensor.tmul A C m)
      (Bimodule.balancedTensor.tmul_add m)
  refine ⟨fun P _ _ => Bimodule.balancedTensor.liftAddHom (aux P) (hbal P), fun P _ _ => back P,
    fun P _ _ t => ?_, fun P Q _ _ _ _ f => ⟨fun t => ?_, fun l => ?_⟩⟩
  · induction t using Bimodule.balancedTensor.induction_on with
    | zero => simp
    | add t t' ht ht' => rw [map_add, map_add, ht, ht']
    | tmul n p =>
      have key : ∀ l : N →₀ Cᵐᵒᵖ, back P (Finsupp.mapRange (fun c => c.unop • p) (by simp) l) =
          Bimodule.balancedTensor.tmul A C (Finsupp.linearCombination Cᵐᵒᵖ id l) p := by
        intro l
        induction l using Finsupp.induction_linear with
        | zero => simp [Bimodule.balancedTensor.zero_tmul]
        | add l l' hl hl' =>
          rw [Finsupp.mapRange_add (hf' := fun c c' => by simp [add_smul]), map_add, map_add,
            Bimodule.balancedTensor.add_tmul, hl, hl']
        | single q c =>
          simp only [back, Finsupp.mapRange_single, Finsupp.liftAddHom_apply_single,
            Finsupp.linearCombination_single, id_eq]
          exact (Bimodule.balancedTensor.op_smul_tmul c.unop q p).symm
      show back P (Finsupp.mapRange (fun c => c.unop • p) (by simp) (s n)) = _
      rw [key]
      exact congrArg (Bimodule.balancedTensor.tmul A C · p) (LinearMap.congr_fun hs n)
  · induction t using Bimodule.balancedTensor.induction_on with
    | zero => simp
    | add t t' ht ht' =>
      rw [map_add, map_add, map_add, Finsupp.mapRange_add (hf' := f.map_add), ht, ht']
    | tmul n p =>
      refine Finsupp.ext fun q => ?_
      show (s n q).unop • f p = f ((s n q).unop • p)
      rw [map_smul]
  · induction l using Finsupp.induction_linear with
    | zero => simp
    | add l l' hl hl' =>
      rw [map_add, Finsupp.mapRange_add (hf' := f.map_add), map_add, map_add, hl, hl']
    | single q p =>
      simp only [back, Finsupp.mapRange_single, Finsupp.liftAddHom_apply_single]
      rfl

variable {P Q R : Type u} [AddCommGroup P] [Module C P] [AddCommGroup Q] [Module C Q]
  [AddCommGroup R] [Module C R]

/-- Tensoring with a projective right module keeps injective maps injective. -/
theorem injective_balancedTensorMap {f : P →ₗ[C] Q} (hf : Function.Injective f) :
    Function.Injective (Bimodule.balancedTensorMap A C N f) := by
  obtain ⟨r, b, hbr, hnat⟩ := exists_natural_retract (A := A) (C := C) (N := N)
  intro t t' h
  have h' := congrArg (r Q) h
  rw [(hnat P Q f).1, (hnat P Q f).1] at h'
  rw [← hbr P t, ← hbr P t', Finsupp.mapRange_injective f f.map_zero hf h']

/-- Tensoring with a projective right module keeps exact sequences exact. -/
theorem exact_balancedTensorMap {f : P →ₗ[C] Q} {g : Q →ₗ[C] R} (h : Function.Exact f g) :
    Function.Exact (Bimodule.balancedTensorMap A C N f) (Bimodule.balancedTensorMap A C N g) := by
  classical
  obtain ⟨r, b, hbr, hnat⟩ := exists_natural_retract (A := A) (C := C) (N := N)
  intro t
  constructor
  · intro ht
    have h0 : ∀ a, r Q t a ∈ Set.range f := fun a => (h _).1 (by
      have := DFunLike.congr_fun ((hnat Q R g).1 t) a
      simpa [ht] using this.symm)
    choose u hu using h0
    refine ⟨b P (Finsupp.onFinset (r Q t).support (fun a => if r Q t a = 0 then 0 else u a)
      fun a ha => Finsupp.mem_support_iff.2 fun h' => ha (if_pos h')), ?_⟩
    rw [← (hnat P Q f).2]
    conv_rhs => rw [← hbr Q t]
    refine congrArg (b Q) (Finsupp.ext fun a => ?_)
    simp only [Finsupp.mapRange_apply, Finsupp.onFinset_apply]
    split_ifs with h' <;> simp [h', hu]
  · rintro ⟨t, rfl⟩
    rw [← hbr R (Bimodule.balancedTensorMap A C N g _), (hnat Q R g).1, (hnat P Q f).1]
    conv_rhs => rw [← map_zero (b R)]
    refine congrArg (b R) (Finsupp.ext fun a => ?_)
    simp [h.apply_apply_eq_zero]

end Tensor

section Flip

variable {A : Type u} [Ring A] (S : StandardStratification A)

/-- A map that reverses products and fixes the idempotents of the chain keeps its ideals. -/
theorem unop_mem_ideal (ψ : A →+* Aᵐᵒᵖ) (hψ : ∀ j, ψ (S.idem j) = op (S.idem j)) (n : ℕ)
    {a : A} (ha : a ∈ S.ideal n) : (ψ a).unop ∈ S.ideal n := by
  have ha' := TwoSidedIdeal.mem_span_iff_mem_addSubgroup_closure.1 (TwoSidedIdeal.mem_asIdeal.1 ha)
  clear ha
  induction ha' using AddSubgroup.closure_induction with
  | mem x hx =>
    obtain ⟨_, ⟨p, -, _, ⟨j, hj, rfl⟩, rfl⟩, q, -, rfl⟩ := hx
    rw [map_mul, map_mul, hψ, unop_mul, unop_mul, unop_op]
    exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_right _ _
      (TwoSidedIdeal.mem_asIdeal.2 (TwoSidedIdeal.subset_span ⟨j, hj, rfl⟩)))
  | zero => simp
  | add x y _ _ hx hy => rw [map_add, unop_add]; exact add_mem hx hy
  | neg x _ hx => rw [map_neg, unop_neg]; exact neg_mem hx

/-- The map of a quotient by an ideal of the chain induced by one that reverses products. -/
def quotientFlip (ψ : A →+* Aᵐᵒᵖ) (hψ : ∀ j, ψ (S.idem j) = op (S.idem j)) (n : ℕ) :
    A ⧸ S.ideal n →+* (A ⧸ S.ideal n)ᵐᵒᵖ :=
  Ideal.Quotient.lift (S.ideal n) ((RingHom.op (Ideal.Quotient.mk (S.ideal n))).comp ψ)
    fun _ ha => MulOpposite.unop_injective
      (Ideal.Quotient.eq_zero_iff_mem.2 (unop_mem_ideal S ψ hψ n ha))

/-- **Proposition 5.7, abstract form**: with an anti-automorphism that fixes the idempotents, the
bimodules of the strata are projective on the right, so standardization is exact. -/
theorem projective_standardBimodule_of_antiautomorphism (ψ : A ≃+* Aᵐᵒᵖ)
    (hψ : ∀ j, ψ (S.idem j) = op (S.idem j)) (i : Fin S.length) :
    Module.Projective (S.StratumRing i)ᵐᵒᵖ (S.standardBimodule i) := by
  have := S.projective_stratumRightIdeal i
  -- the inverse anti-automorphism
  let χ : A →+* Aᵐᵒᵖ :=
    { toFun := fun a => op (ψ.symm (op a))
      map_one' := by simp
      map_mul' := fun a b => by simp
      map_zero' := by simp
      map_add' := fun a b => by simp }
  have hχ : ∀ j, χ (S.idem j) = op (S.idem j) := fun j =>
    congrArg op ((congrArg ψ.symm (hψ j).symm).trans (ψ.symm_apply_apply _))
  let F := quotientFlip S ψ.toRingHom hψ i
  let G := quotientFlip S χ hχ i
  have hFG : ∀ x, (F (G x).unop).unop = x := fun x => by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    show Ideal.Quotient.mk _ (ψ (ψ.symm (op a))).unop = _
    rw [ψ.apply_symm_apply, unop_op]
  have hGF : ∀ x, (G (F x).unop).unop = x := fun x => by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    show Ideal.Quotient.mk _ (ψ.symm (op (ψ a).unop)) = _
    rw [op_unop, ψ.symm_apply_apply]
  have hFe : (F (S.stratumIdem i)).unop = S.stratumIdem i :=
    congrArg (fun b => Ideal.Quotient.mk (S.ideal i) b.unop) (hψ i)
  have hGe : (G (S.stratumIdem i)).unop = S.stratumIdem i :=
    congrArg (fun b => Ideal.Quotient.mk (S.ideal i) b.unop) (hχ i)
  have hFm : ∀ x y, (F (x * y)).unop = (F y).unop * (F x).unop := fun x y => by
    rw [map_mul, unop_mul]
  have hGm : ∀ x y, (G (x * y)).unop = (G y).unop * (G x).unop := fun x y => by
    rw [map_mul, unop_mul]
  have hFl : ∀ {x}, x * S.stratumIdem i = x → S.stratumIdem i * (F x).unop = (F x).unop :=
    fun {x} hx => (congrArg (· * (F x).unop) hFe.symm).trans
      ((hFm _ _).symm.trans (congrArg (fun z => (F z).unop) hx))
  have hFr : ∀ {x}, S.stratumIdem i * x = x → (F x).unop * S.stratumIdem i = (F x).unop :=
    fun {x} hx => (congrArg ((F x).unop * ·) hFe.symm).trans
      ((hFm _ _).symm.trans (congrArg (fun z => (F z).unop) hx))
  have hGl : ∀ {x}, x * S.stratumIdem i = x → S.stratumIdem i * (G x).unop = (G x).unop :=
    fun {x} hx => (congrArg (· * (G x).unop) hGe.symm).trans
      ((hGm _ _).symm.trans (congrArg (fun z => (G z).unop) hx))
  have hGr : ∀ {x}, S.stratumIdem i * x = x → (G x).unop * S.stratumIdem i = (G x).unop :=
    fun {x} hx => (congrArg ((G x).unop * ·) hGe.symm).trans
      ((hGm _ _).symm.trans (congrArg (fun z => (G z).unop) hx))
  have hcorner := fun c : S.StratumRing i =>
    (Subsemigroup.mem_corner_iff (S.isIdempotentElem_stratumIdem i)).1 c.2
  let σ : S.StratumRing i ≃+* (S.StratumRing i)ᵐᵒᵖ :=
    { toFun := fun c => op ⟨(F c.1).unop, (Subsemigroup.mem_corner_iff
        (S.isIdempotentElem_stratumIdem i)).2
        ⟨hFl (hcorner c).2, hFr (hcorner c).1⟩⟩
      invFun := fun c => ⟨(G c.unop.1).unop, (Subsemigroup.mem_corner_iff
        (S.isIdempotentElem_stratumIdem i)).2
        ⟨hGl (hcorner c.unop).2, hGr (hcorner c.unop).1⟩⟩
      left_inv := fun c => Subtype.ext (hGF _)
      right_inv := fun c => unop_injective (Subtype.ext (hFG _))
      map_mul' := fun c d => unop_injective (Subtype.ext (hFm _ _))
      map_add' := fun c d => unop_injective (Subtype.ext (congrArg unop (map_add F c.1 d.1))) }
  have : RingHomInvPair σ.toRingHom σ.symm.toRingHom := RingHomInvPair.of_ringEquiv σ
  have : RingHomInvPair σ.symm.toRingHom σ.toRingHom := RingHomInvPair.symm _ _
  let e : S.stratumRightIdeal i ≃ₛₗ[σ.toRingHom] S.standardBimodule i :=
    { toFun := fun y => ⟨(F y.1).unop, hFr y.2⟩
      invFun := fun x => ⟨(G x.1).unop, hGl x.2⟩
      left_inv := fun y => Subtype.ext (hGF _)
      right_inv := fun x => Subtype.ext (hFG _)
      map_add' := fun y z => Subtype.ext (congrArg unop (map_add F y.1 z.1))
      map_smul' := fun c y => Subtype.ext (hFm _ _) }
  exact Module.Projective.of_equiv e

end Flip

end FloerLinks.Webster

end
