/-
The actions of tensor product algebras on the bimodule of crossed red strands, after Webster,
Knot invariants and higher representation theory, §6.1.
-/
import Canon.KLR.BraidingBimodule

/-!
# The actions of `T^λ` on `B_w`

A straight diagram with a black strand leftmost acts as zero on `B_w` at either end, so the two
actions of `T̃` descend to an action of `T^λ` at the top and of `T^{w·λ}` at the bottom.

## Main results

* `KLR.BraidingBimodule.top_idem` and `KLR.BraidingBimodule.bottom_idem`: the violated
  idempotents act as zero.
* instances of `Module` and `SMulCommClass` for the two tensor product algebras.
-/

universe u v

open scoped TensorProduct

namespace KLR.BraidingBimodule

open WStendhalDiagram (toSpan rawGen rawGenBottom genPieces)

variable {I : Type u} {k : Type v} [CommRing k] {l : ℕ} {Q : I → I → MvPolynomial (Fin 2) k}
  {lam : Fin l → I → ℕ} {w : Equiv.Perm (Fin l)} {ν : Multiset I}

/-- A violated idempotent at the top sends every diagram into the span of the violated
diagrams. -/
theorem top_idem_mem (s : StendhalTriple lam ν) (hs : s.IsViolated)
    (y : WStendhalModule k lam w ν) :
    FreeAlgebra.lift k (WStendhalModule.topValue k lam w ν).gen (StendhalAlgebra.idemF s) y ∈
      WStendhalDiagram.violatedSubmodule k lam w ν := by
  induction y using WStendhalModule.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add]; exact add_mem ha hb
  | smul y c =>
    rw [map_smul]
    refine Submodule.smul_mem _ c ?_
    obtain ⟨b, t, D⟩ := y
    induction D using Quot.ind with
    | mk D =>
      rw [StendhalAlgebra.idemF, FreeAlgebra.lift_ι_apply,
        ← show toSpan (k := k) w (Finsupp.single (b.relabel lam, D.1, t) 1) =
          WStendhalModule.of ⟨b, t, Quot.mk _ D⟩ from
        (WStendhalDiagram.toSpan_of D.2.1 D.2.2).trans rfl,
        ← LinearMap.comp_apply, WStendhalDiagram.topGen_comp_toSpan, LinearMap.comp_apply]
      classical
      simp only [rawGen, Finsupp.linearCombination_single, one_smul]
      split_ifs with ht
      · refine Submodule.subset_span ⟨_, _, _, ?_, rfl⟩
        have hv : t.IsViolated := ht ▸ hs
        have hD := D.2.1
        rcases hl : D.1 with _ | ⟨p, D₀⟩
        · rw [hl] at hD
          exact Or.inl ((show b.relabel lam = t from hD) ▸ hv)
        · rw [hl] at hD
          exact Or.inr ⟨p, by simp [genPieces, Sum3.in₀], hD.2.1 ▸ hv⟩
      · simp

/-- A violated idempotent at the bottom sends every diagram into the span of the violated
diagrams. -/
theorem bottom_idem_mem (s : StendhalTriple (lam ∘ ⇑w⁻¹) ν) (hs : s.IsViolated)
    (y : WStendhalModule k lam w ν) :
    (FreeAlgebra.lift k (WStendhalModule.bottomValue k lam w ν).gen
      (StendhalAlgebra.idemF s)).unop y ∈ WStendhalDiagram.violatedSubmodule k lam w ν := by
  induction y using WStendhalModule.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add]; exact add_mem ha hb
  | smul y c =>
    rw [map_smul]
    refine Submodule.smul_mem _ c ?_
    obtain ⟨b, t, D⟩ := y
    induction D using Quot.ind with
    | mk D =>
      rw [StendhalAlgebra.idemF, FreeAlgebra.lift_ι_apply,
        ← show toSpan (k := k) w (Finsupp.single (b.relabel lam, D.1, t) 1) =
          WStendhalModule.of ⟨b, t, Quot.mk _ D⟩ from
        (WStendhalDiagram.toSpan_of D.2.1 D.2.2).trans rfl,
        ← LinearMap.comp_apply, WStendhalDiagram.bottomGen_comp_toSpan, LinearMap.comp_apply]
      classical
      simp only [rawGenBottom, Finsupp.linearCombination_single, one_smul]
      split_ifs with hb
      · exact Submodule.subset_span ⟨_, _, _, Or.inl hs, rfl⟩
      · simp

/-- A violated idempotent at the top acts as zero on `B_w`. -/
theorem top_idem (s : StendhalTriple lam ν) (hs : s.IsViolated)
    (m : BraidingBimodule Q lam w ν) :
    (StendhalAlgebra.idem Q lam s ⊗ₜ[k]
      (1 : (StendhalAlgebra Q (lam ∘ ⇑w⁻¹) ν)ᵐᵒᵖ)) • m = 0 := by
  obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective (LocalWQuotient.violatedSubbimodule Q lam w ν) m
  obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ x
  refine (Submodule.Quotient.mk_eq_zero (LocalWQuotient.violatedSubbimodule Q lam w ν)).2 ?_
  refine ⟨_, top_idem_mem s hs y, ?_⟩
  show LocalWQuotient.mk _ = LocalWQuotient.topAction Q lam w ν (StendhalAlgebra.idem Q lam s)
    (AlgHom.opComm (LocalWQuotient.bottomAction Q lam w ν) 1 (LocalWQuotient.mk y))
  rw [map_one]
  exact (LocalWQuotient.topAction_mk _ y).symm

/-- A violated idempotent at the bottom acts as zero on `B_w`. -/
theorem bottom_idem (s : StendhalTriple (lam ∘ ⇑w⁻¹) ν) (hs : s.IsViolated)
    (m : BraidingBimodule Q lam w ν) :
    ((1 : StendhalAlgebra Q lam ν) ⊗ₜ[k]
      MulOpposite.op (StendhalAlgebra.idem Q (lam ∘ ⇑w⁻¹) s)) • m = 0 := by
  obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective (LocalWQuotient.violatedSubbimodule Q lam w ν) m
  obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ x
  refine (Submodule.Quotient.mk_eq_zero (LocalWQuotient.violatedSubbimodule Q lam w ν)).2 ?_
  refine ⟨_, bottom_idem_mem s hs y, ?_⟩
  show LocalWQuotient.mk _ = LocalWQuotient.topAction Q lam w ν 1
    ((LocalWQuotient.bottomAction Q lam w ν (StendhalAlgebra.idem Q (lam ∘ ⇑w⁻¹) s)).unop
      (LocalWQuotient.mk y))
  rw [map_one]
  exact (LocalWQuotient.bottomAction_mk _ y).symm

/-- The two factors of a tensor product of algebras commute. -/
theorem tmul_one_mul_one_tmul {A B : Type*} [Ring A] [Algebra k A] [Ring B] [Algebra k B]
    (p : A) (q : B) :
    (p ⊗ₜ[k] (1 : B)) * ((1 : A) ⊗ₜ[k] q) = ((1 : A) ⊗ₜ[k] q) * (p ⊗ₜ[k] 1) := by
  simp

variable (Q lam w ν)

/-- The relations of `T^λ` hold for the action at the top. -/
theorem topHom_rel (p q : StendhalAlgebra Q lam ν) (h : TensorProductAlgebra.Rel Q lam ν p q) :
    (Module.toAddMonoidEnd (StendhalAlgebra Q lam ν ⊗[k] (StendhalAlgebra Q (lam ∘ ⇑w⁻¹) ν)ᵐᵒᵖ)
        (BraidingBimodule Q lam w ν)).comp Algebra.TensorProduct.includeLeftRingHom p =
      (Module.toAddMonoidEnd (StendhalAlgebra Q lam ν ⊗[k] (StendhalAlgebra Q (lam ∘ ⇑w⁻¹) ν)ᵐᵒᵖ)
        (BraidingBimodule Q lam w ν)).comp Algebra.TensorProduct.includeLeftRingHom q := by
  obtain ⟨s, hs, hp, hq⟩ := h
  subst hp hq
  exact (AddMonoidHom.ext fun m => top_idem s hs m).trans (map_zero _).symm

/-- The action of `T^λ` at the top. -/
noncomputable def topHom :
    TensorProductAlgebra Q lam ν →+* AddMonoid.End (BraidingBimodule Q lam w ν) :=
  RingQuot.lift ⟨_, topHom_rel Q lam w ν⟩

/-- The relations of `T^{w·λ}` hold for the action at the bottom. -/
theorem bottomHom_rel (p q : StendhalAlgebra Q (lam ∘ ⇑w⁻¹) ν)
    (h : TensorProductAlgebra.Rel Q (lam ∘ ⇑w⁻¹) ν p q) :
    ((RingHom.op ((Module.toAddMonoidEnd
      (StendhalAlgebra Q lam ν ⊗[k] (StendhalAlgebra Q (lam ∘ ⇑w⁻¹) ν)ᵐᵒᵖ)
      (BraidingBimodule Q lam w ν)).comp Algebra.TensorProduct.includeRight.toRingHom)).comp
      (RingEquiv.opOp _).toRingHom) p =
      ((RingHom.op ((Module.toAddMonoidEnd
      (StendhalAlgebra Q lam ν ⊗[k] (StendhalAlgebra Q (lam ∘ ⇑w⁻¹) ν)ᵐᵒᵖ)
      (BraidingBimodule Q lam w ν)).comp Algebra.TensorProduct.includeRight.toRingHom)).comp
      (RingEquiv.opOp _).toRingHom) q := by
  obtain ⟨s, hs, hp, hq⟩ := h
  subst hp hq
  exact (MulOpposite.unop_injective
    (AddMonoidHom.ext fun m => bottom_idem s hs m : _ = (0 : AddMonoid.End _))).trans
    (map_zero _).symm

/-- The action of `T^{w·λ}` at the bottom, in the opposite order. -/
noncomputable def bottomHom :
    TensorProductAlgebra Q (lam ∘ ⇑w⁻¹) ν →+*
      (AddMonoid.End (BraidingBimodule Q lam w ν))ᵐᵒᵖ :=
  RingQuot.lift ⟨_, bottomHom_rel Q lam w ν⟩

noncomputable instance instModuleTop : Module (TensorProductAlgebra Q lam ν) (BraidingBimodule Q lam w ν) :=
  Module.compHom _ (topHom Q lam w ν)

noncomputable instance instModuleBottom :
    Module (TensorProductAlgebra Q (lam ∘ ⇑w⁻¹) ν)ᵐᵒᵖ (BraidingBimodule Q lam w ν) :=
  Module.compHom _ ((RingEquiv.opOp _).symm.toRingHom.comp (RingHom.op (bottomHom Q lam w ν)))

instance : SMulCommClass (TensorProductAlgebra Q lam ν)
    (TensorProductAlgebra Q (lam ∘ ⇑w⁻¹) ν)ᵐᵒᵖ (BraidingBimodule Q lam w ν) :=
  ⟨fun a b m => by
    obtain ⟨p, rfl⟩ := RingQuot.mkRingHom_surjective _ a
    obtain ⟨b, rfl⟩ := MulOpposite.op_surjective b
    obtain ⟨q, rfl⟩ := RingQuot.mkRingHom_surjective _ b
    show topHom Q lam w ν (RingQuot.mkRingHom _ p)
        ((bottomHom Q lam w ν (RingQuot.mkRingHom _ q)).unop m) =
      (bottomHom Q lam w ν (RingQuot.mkRingHom _ q)).unop
        (topHom Q lam w ν (RingQuot.mkRingHom _ p) m)
    unfold topHom bottomHom
    erw [RingQuot.lift_mkRingHom_apply, RingQuot.lift_mkRingHom_apply]
    show (p ⊗ₜ[k] (1 : (StendhalAlgebra Q (lam ∘ ⇑w⁻¹) ν)ᵐᵒᵖ)) •
        ((1 : StendhalAlgebra Q lam ν) ⊗ₜ[k] MulOpposite.op q) • m =
      ((1 : StendhalAlgebra Q lam ν) ⊗ₜ[k] MulOpposite.op q) •
        (p ⊗ₜ[k] (1 : (StendhalAlgebra Q (lam ∘ ⇑w⁻¹) ν)ᵐᵒᵖ)) • m
    rw [← mul_smul, ← mul_smul]
    exact congrArg (· • m) (tmul_one_mul_one_tmul p (MulOpposite.op q))⟩

end KLR.BraidingBimodule
