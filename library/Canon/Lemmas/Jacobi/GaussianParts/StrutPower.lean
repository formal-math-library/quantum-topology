import Canon.Lemmas.Jacobi.GaussianParts.Recolour
import Canon.Lemmas.RingTheory.GradedCompletionLogExp

/-!
# Powers of a combination of struts

The power of a combination of struts is the sum, over the colours of the ends of numbered struts,
of the products of the coefficients times the class of the struts.

## Main definitions and results

* `Jacobi.GaussianParts.strutsGraph U`: struts numbered by `U`.
* `Jacobi.GaussianParts.strutsSum_eq_pow`: the power.
* `Jacobi.GaussianParts.component_quadraticExp`: the exponential of the quadratic.
-/

noncomputable section

namespace Jacobi

namespace GaussianParts

open Diagram TangleSpace TangleDiagram SmallDiagram

/-- Struts numbered by `U`: no vertices, the two ends `(u, b)` of each strut joined. -/
def strutsGraph (U : Type) [Fintype U] : Diagram Empty (U × Bool) where
  pair := Equiv.sumCongr (Equiv.refl _) (Equiv.prodCongr (Equiv.refl U) (Bool.involutive_not.toPerm _))
  pair_pair := by rintro (⟨v, _⟩ | ⟨u, b⟩) <;> simp
  pair_ne := by
    rintro (⟨v, _⟩ | ⟨u, b⟩)
    · exact v.elim
    · simp

/-- Every component of struts has a leg. -/
theorem allLinked_strutsGraph (U : Type) [Fintype U] : AllLinked (strutsGraph U) :=
  fun v => v.elim

/-- The colour of an end for the colours of the ends of the struts. -/
def endColour {U ι : Type*} (ξ : U → ι × ι) (x : U × Bool) : ι :=
  cond x.2 (ξ x.1).2 (ξ x.1).1

variable {k : Type*} [Field k] [CharZero k] {p : ℕ}

/-- The sum over the colours of numbered struts of the products of the entries times the class of
the struts. -/
def strutsSum (Λ : Matrix (Colour p) (Colour p) k) (U : Type) [Fintype U] [DecidableEq U] :
    TangleSpace k (colourKinds p) :=
  ∑ ξ : U → Colour p × Colour p, (∏ u, Λ (ξ u).1 (ξ u).2) •
    openClass k (endColour ξ) ((strutsGraph U).cls k)

variable (Λ : Matrix (Colour p) (Colour p) k) {U W : Type} [Fintype U] [DecidableEq U] [Fintype W]
  [DecidableEq W]

omit [CharZero k] in
/-- The sum of struts does not depend on their names. -/
theorem strutsSum_congr (e : U ≃ W) : strutsSum Λ W = strutsSum Λ U := by
  refine (Fintype.sum_equiv (e.arrowCongr (Equiv.refl _)) _ _ fun ξ => ?_).symm
  have h : (strutsGraph W).cls k =
      Space.relabelLegs k (Equiv.prodCongr e (Equiv.refl Bool)) ((strutsGraph U).cls k) := by
    rw [Space.relabelLegs_cls]
    refine congrArg (fun G : Diagram Empty (W × Bool) => G.cls k) (Diagram.ext fun x => ?_)
    rcases x with ⟨v, _⟩ | ⟨w, b⟩
    · exact v.elim
    · obtain ⟨u, rfl⟩ := e.surjective w
      simp [Diagram.relabelLegs, strutsGraph, Diagram.map, Diagram.legEquiv]
  rw [h, openClass_relabelLegs _ (endColour ξ) _ (fun l => by simp [endColour]), ← e.prod_comp]
  simp

omit [CharZero k] in
/-- The sum over a disjoint union of struts is the product. -/
theorem strutsSum_sum : strutsSum Λ (U ⊕ W) = strutsSum Λ U * strutsSum Λ W := by
  rw [strutsSum, strutsSum, strutsSum, Finset.sum_mul_sum, ← Fintype.sum_prod_type']
  refine Fintype.sum_equiv (Equiv.sumArrowEquivProdArrow U W _) _ _ fun ξ => ?_
  have h : (strutsGraph (U ⊕ W)).cls k =
      Space.relabelLegs k (Equiv.sumProdDistrib U W Bool).symm
        (Space.union k ((strutsGraph U).cls k) ((strutsGraph W).cls k)) := by
    rw [Space.union_cls_cls, Space.relabelLegs_cls,
      ← Diagram.cls_relabel _ (Equiv.sumEmpty Empty Empty)]
    refine congrArg (fun G : Diagram Empty ((U ⊕ W) × Bool) => G.cls k)
      (Diagram.ext fun x => ?_)
    rcases x with ⟨v, _⟩ | ⟨u | w, b⟩
    · exact v.elim
    all_goals simp [Diagram.relabelLegs, Diagram.relabel, strutsGraph, Diagram.map,
      Diagram.legEquiv, Diagram.vertexEquiv, Diagram.sum, Diagram.ofPerm, Diagram.sumEquiv]
  rw [h, openClass_relabelLegs _ (Sum.elim (endColour fun u => ξ (Sum.inl u))
      (endColour fun w => ξ (Sum.inr w))) _ (by rintro (⟨u, b⟩ | ⟨w, b⟩) <;> rfl),
    openClass_union, Fintype.prod_sum_type, smul_mul_smul_comm]
  rfl

omit [CharZero k] in
/-- The sum over no strut is one. -/
theorem strutsSum_of_isEmpty [IsEmpty U] : strutsSum Λ U = 1 := by
  rw [strutsSum, Fintype.sum_unique, Finset.univ_eq_empty, Finset.prod_empty, one_smul,
    colouredOpenAlgebra.one_def, of_eq_openClass]
  have e : (TangleDiagram.empty (Colour p)).graph.cls k =
      Space.relabelLegs k (Equiv.equivOfIsEmpty (U × Bool) Empty) ((strutsGraph U).cls k) := by
    rw [Space.relabelLegs_cls]
    refine congrArg (fun G : Diagram Empty Empty => G.cls k) (Diagram.ext fun x => ?_)
    rcases x with ⟨v, _⟩ | v <;> exact v.elim
  rw [e]
  exact (openClass_relabelLegs _ _ _ (fun l => isEmptyElim l) _).symm

omit [CharZero k] in
/-- The sum over one strut is the combination of coloured struts with the entries as coefficients.
-/
theorem strutsSum_unit :
    strutsSum Λ Unit = ∑ x, ∑ y, Λ x y • colouredStrut k x y := by
  rw [← Fintype.sum_prod_type', strutsSum]
  refine Fintype.sum_equiv (Equiv.funUnique Unit _) _ _ fun ξ => ?_
  rw [Fintype.prod_unique]
  refine congrArg (_ • ·) ?_
  rw [colouredStrut, of_eq_openClass]
  let g : Unit × Bool ≃ Fin 2 := (Equiv.punitProd Bool).trans finTwoEquiv.symm
  have h : (strandChord (ξ default).1 (ξ default).2).graph.cls k =
      Space.relabelLegs k g ((strutsGraph Unit).cls k) := by
    rw [Space.relabelLegs_cls]
    refine congrArg (fun G : Diagram Empty (Fin 2) => G.cls k) (Diagram.ext fun x => ?_)
    rcases x with ⟨v, _⟩ | l
    · exact v.elim
    · fin_cases l <;> rfl
  change _ = openClass k _ ((strandChord (ξ default).1 (ξ default).2).graph.cls k)
  rw [h]
  refine (openClass_relabelLegs g _ _ (fun l => ?_) _).symm
  obtain ⟨u, b⟩ := l
  refine (TangleDiagram.site_eq_of_mem _ ?_)
  cases b
  · exact List.mem_append_left _ (by simp [g, endColour, finTwoEquiv]; exact List.mem_singleton.mpr rfl)
  · exact List.mem_append_right _ (by simp [g, endColour, finTwoEquiv]; exact List.mem_singleton.mpr rfl)

omit [CharZero k] in
/-- The power of a combination of struts. -/
theorem strutsSum_eq_pow :
    strutsSum Λ U = (∑ x, ∑ y, Λ x y • colouredStrut k x y) ^ Fintype.card U := by
  have key : ∀ n, strutsSum Λ (Fin n) = (∑ x, ∑ y, Λ x y • colouredStrut k x y) ^ n := fun n => by
    induction n with
    | zero => rw [pow_zero, strutsSum_of_isEmpty]
    | succ n ih =>
      rw [strutsSum_congr Λ (finSumFinEquiv (m := n) (n := 1)), strutsSum_sum, ih, pow_succ,
        strutsSum_congr Λ (Equiv.ofUnique Unit (Fin 1)), strutsSum_unit]
  rw [strutsSum_congr Λ (Fintype.equivFin U).symm, key]

/-- The term of degree `n` of the exponential of the quadratic. -/
theorem component_quadraticExp (n : ℕ) :
    GradedCompletion.component _ n (quadraticExp Λ) =
      (((n.factorial : k)⁻¹ * (2 : k)⁻¹ ^ n) •
        (∑ x, ∑ y, Λ x y • colouredStrut k x y) ^ n) := by
  rw [quadraticExp, GradedCompletion.component_exp_ofHomogeneous_one, smul_pow, smul_smul,
    map_inv₀, map_natCast]

end GaussianParts

end Jacobi

end
