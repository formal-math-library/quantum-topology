import Canon.FoamCategories.Webster.Braiding
import Canon.Lemmas.FoamCategories.Webster.CrossingFinite
import Canon.Lemmas.ShortProofs.Webster.ProjectiveTensor

/-!
# Tensoring a projective with the bimodule of a crossing

In any block, with any black strands, tensoring the projective of an arrangement `t` with the
bimodule of a red crossing gives `e(t) B`. When the bare crossing on top of `t` is not zero in
`B`, this value has a vector that is not zero in the degree of the crossing, at the arrangement
`t` with the labels exchanged. The projective of a violated arrangement has the value zero.

## Main results

* `KhovanovStudies.WebsterDerived.exists_tensorWith_crossing_projective`: that vector.
* `KhovanovStudies.WebsterDerived.tensorWith_projective_eq_zero`: violated arrangements give zero.
-/

universe u v

open MulOpposite

namespace KhovanovStudies.WebsterDerived

open FoamCat.Webster KLR KLR.CupCap KLR.WStendhalDiagram QuantumGroup

variable {I : Type u} [Fintype I] [DecidableEq I] {C : CartanDatum I} {D : ℕ} [NeZero D]
  {k : Type v} [Field k] {Q : I → I → MvPolynomial (Fin 2) k}
  [Fact (IsParameterPolynomials C Q)] {l : ℕ} {lam : Fin l → I → ℕ} {ν : Multiset I}

/-- In any block a bare crossing of red strands that is not zero in the bimodule gives the value
at the projective of its arrangement a vector that is not zero, in the degree `-D⟨λ, λ'⟩` and at
the arrangement with the two labels exchanged. -/
theorem exists_tensorWith_crossing_projective (i : Fin (l - 1))
    [Module.Finite k
      (RestrictScalars k (TensorProductAlgebra Q lam ν) (crossingBimodule C D Q lam i ν).carrier)]
    (t : StendhalTriple lam ν)
    (hne : stackClass (crossingPerm i) Q (t, [redCross i t], t) ≠ 0) :
    ∃ x : ((tensorWith (crossingBimodule C D Q lam i ν)).obj
        ⟨_, ShortProofs.Webster.isFiniteDimensional_projModule t⟩).obj,
      x ≠ 0 ∧
        x ∈ ((tensorWith (crossingBimodule C D Q lam i ν)).obj
          ⟨_, ShortProofs.Webster.isFiniteDimensional_projModule t⟩).obj.deg
            (-redPair C D lam (KLRAlgebra.lo i) (KLRAlgebra.hi i)) ∧
        TensorProductAlgebra.idem Q (lam ∘ ⇑(crossingPerm i)⁻¹) (t.relabel _) • x = x := by
  obtain ⟨f, hf, hdeg, hadd, hact⟩ :=
    ShortProofs.Webster.bijective_tensorOf_projModule (crossingBimodule C D Q lam i ν) t
  let p : (crossingBimodule C D Q lam i ν).carrier :=
    stackClass (crossingPerm i) Q (t, [redCross i t], t)
  have hp : TensorProductAlgebra.idem Q lam t • p = p :=
    gen_smul_stackClass Q (Sum.inl t : StendhalAlgebra.Gen lam ν) t [redCross i t]
  have hps : op (TensorProductAlgebra.idem Q (lam ∘ ⇑(crossingPerm i)⁻¹) (t.relabel _)) • p = p :=
    op_gen_smul_stackClass Q
      (Sum.inl (t.relabel _) : StendhalAlgebra.Gen (lam ∘ ⇑(crossingPerm i)⁻¹) ν) t [redCross i t]
  have hd : p ∈ (crossingBimodule C D Q lam i ν).deg
      (-redPair C D lam (KLRAlgebra.lo i) (KLRAlgebra.hi i)) := by
    have h := BraidingBimodule.mk_toSpan_mem_deg (C := scaledDatum C D) (pair := redPair C D lam)
      (Q := Q) (w := crossingPerm i) (t, [redCross i t], t)
    have e : stackDegree (scaledDatum C D) (redPair C D lam) 1 [redCross i t] =
        -redPair C D lam (KLRAlgebra.lo i) (KLRAlgebra.hi i) := by
      simp [stackDegree, Piece.degree, redCross]
    rw [e] at h
    exact h
  refine ⟨f p, fun h => hne ?_, hdeg _ p hd, (hact _ p).trans ?_⟩
  · have h0 : f 0 = 0 := left_eq_add.1 ((congrArg f (add_zero 0).symm).trans (hadd 0 0))
    exact congrArg Subtype.val (hf.1 (a₁ := ⟨p, hp⟩) (a₂ := ⟨0, smul_zero _⟩) (h.trans h0.symm))
  · refine congrArg f ((congrArg (· • p) ?_).trans hps)
    exact (op_unop _).symm.trans (congrArg op (TensorProductAlgebra.flip_idem Q _ _))

omit [Fintype I] [DecidableEq I] [NeZero D] in
/-- Tensoring the projective of an arrangement whose idempotent is zero, as that of a violated
one is, gives zero. -/
theorem tensorWith_projective_eq_zero {l' : ℕ} {ls' : Fin l' → I → ℕ} {ν' : Multiset I}
    (P : RightGradedModuleCat.GradedBimodule (grading C Q D lam ν) (grading C Q D ls' ν') ℤ)
    [Module.Finite k (RestrictScalars k (TensorProductAlgebra Q lam ν) P.carrier)]
    (t : StendhalTriple lam ν) (h : TensorProductAlgebra.idem Q lam t = 0)
    (x : ((tensorWith P).obj ⟨_, ShortProofs.Webster.isFiniteDimensional_projModule t⟩).obj) :
    x = 0 := by
  obtain ⟨f, hf, -, hadd, -⟩ := ShortProofs.Webster.bijective_tensorOf_projModule P t
  obtain ⟨⟨p, hp⟩, rfl⟩ := hf.2 x
  have hp0 : p = 0 := hp.symm.trans ((congrArg (· • p) h).trans (zero_smul _ p))
  have h0 : f 0 = 0 := by simpa using hadd 0 0
  exact (congrArg f hp0).trans h0

end KhovanovStudies.WebsterDerived
