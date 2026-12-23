import Canon.FoamCategories.Webster.Decategorification
import Canon.Lemmas.KLR.TensorProductBlocks
import Canon.Lemmas.KTheory.EulerForm

/-!
# Degrees in units of `1 / D`

With the degrees of all diagrams multiplied by `D` the part of degree `D n` of a block of `T^λ` is
the part of degree `n`, and the other degrees are empty. So the graded dimensions `gram` are the
graded dimensions of the corners in the degrees of the source.

## Main results

* `FloerLinks.Webster.grading_mul`, `FloerLinks.Webster.grading_eq_bot`
* `FloerLinks.Webster.coeff_gram_mul`, `FloerLinks.Webster.coeff_gram_eq_zero`
-/

universe u v

namespace FloerLinks.Webster

open KLR KLR.CupCap QuantumGroup FoamCat.Webster IdemModule

variable {I : Type u} {C : CartanDatum I} {k : Type v} [Field k]
  {Q : I → I → MvPolynomial (Fin 2) k} {D : ℕ} {l : ℕ} {ls : Fin l → I → ℕ} {ν : Multiset I}

/-- The degree of a generator in units of `1 / D` is `D` times its degree. -/
theorem genDegree_scale (g : StendhalAlgebra.Gen ls ν) :
    StendhalAlgebra.genDegree (form C D) (symmetrizer C D) ls g =
      D * StendhalAlgebra.genDegree C.pairing (fun i => (C.d i : ℤ)) ls g := by
  rcases g with g | g | g | g | g <;>
    simp only [StendhalAlgebra.genDegree, Sum.elim_inl, Sum.elim_inr, form, symmetrizer] <;> ring

/-- The degree of a word in units of `1 / D` is `D` times its degree. -/
theorem sum_genDegree_scale (w : List (StendhalAlgebra.Gen ls ν)) :
    (w.map (StendhalAlgebra.genDegree (form C D) (symmetrizer C D) ls)).sum =
      D * (w.map (StendhalAlgebra.genDegree C.pairing (fun i => (C.d i : ℤ)) ls)).sum := by
  rw [← List.sum_map_mul_left]
  exact congrArg List.sum (List.map_congr_left fun g _ => genDegree_scale g)

/-- The part of degree `D n` in units of `1 / D` is the part of degree `n`. -/
theorem grading_mul [NeZero D] (n : ℤ) :
    grading C Q D ls ν (D * n) =
      TensorProductAlgebra.grading C.pairing (fun i => (C.d i : ℤ)) Q ls ν n := by
  refine congrArg (Submodule.map _) (congrArg (Submodule.span k) (Set.ext fun y => ?_))
  refine exists_congr fun w => and_congr_left fun _ => ?_
  rw [sum_genDegree_scale]
  exact mul_right_inj' (Int.natCast_ne_zero.2 (NeZero.ne D))

/-- The degrees that are not multiples of `D` are empty. -/
theorem grading_eq_bot {j : ℤ} (h : ¬ (D : ℤ) ∣ j) : grading C Q D ls ν j = ⊥ := by
  rw [FoamCat.Webster.grading, TensorProductAlgebra.grading, StendhalAlgebra.grading]
  have : {y : StendhalAlgebra Q ls ν | ∃ w : List (StendhalAlgebra.Gen ls ν),
      (w.map (StendhalAlgebra.genDegree (form C D) (symmetrizer C D) ls)).sum = j ∧
        y = (w.map fun g => StendhalAlgebra.mk Q ls (FreeAlgebra.ι k g)).prod} = ∅ :=
    Set.eq_empty_iff_forall_notMem.2 fun y ⟨w, hw, _⟩ =>
      h ⟨_, (sum_genDegree_scale w).symm.trans hw |>.symm⟩
  rw [this, Submodule.span_empty, Submodule.map_bot]

variable [Fact (IsParameterPolynomials C Q)]

omit [Fact (IsParameterPolynomials C Q)] in
/-- The graded piece of `T^λ` cut by two idempotents is the corner. -/
theorem map_cutMap_grading [NeZero D] (s t : StendhalTriple ls ν) (n : ℤ) :
    (grading C Q D ls ν (D * n)).map (cutMap Q ls s t) =
      corner (TensorProductAlgebra.grading C.pairing (fun i => (C.d i : ℤ)) Q ls ν)
        (TensorProductAlgebra.idem Q ls s) (TensorProductAlgebra.idem Q ls t) n := by
  rw [grading_mul]
  refine le_antisymm ?_ fun x ⟨hx, hxn⟩ => ⟨x, hxn, hx⟩
  rintro _ ⟨x, hx, rfl⟩
  refine ⟨?_, ?_⟩
  · show TensorProductAlgebra.idem Q ls s * (TensorProductAlgebra.idem Q ls s * x *
      TensorProductAlgebra.idem Q ls t) * TensorProductAlgebra.idem Q ls t = _
    simp only [cutMap, LinearMap.coe_mk, AddHom.coe_mk, ← mul_assoc,
      TensorProductAlgebra.idem_mul_idem Q ls s]
    rw [mul_assoc (_ * x), TensorProductAlgebra.idem_mul_idem Q ls t]
  · have h := SetLike.mul_mem_graded (SetLike.mul_mem_graded
      (TensorProductAlgebra.idem_mem_grading C.pairing (fun i => (C.d i : ℤ)) Q ls s) hx)
      (TensorProductAlgebra.idem_mem_grading C.pairing (fun i => (C.d i : ℤ)) Q ls t)
    rw [zero_add, add_zero] at h
    exact h

variable (C Q D) in
/-- The dimension of the part of degree `j` of `e(s) T^λ e(t)`, degrees in units of `1 / D`. -/
noncomputable def gramDim (s t : StendhalTriple ls ν) (j : ℤ) : ℕ :=
  Module.finrank k ((grading C Q D ls ν j).map (cutMap Q ls s t))

/-- The coefficient of `q^(-j/D)` of `gram` is the dimension of the degree `j`. -/
theorem coeff_gram (s t : StendhalTriple ls ν) (j : ℤ) :
    QSeries.coeff (gram C Q D ls s t) j = (gramDim C Q D s t j : ℤ) := by
  classical
  obtain ⟨S, hS⟩ := @GradedModuleCatB.exists_degree_bound k _ _ _ _ _ _
    (GradedModuleCatB.regular (grading C Q D ls ν)) (isFiniteDimensional_regular C Q D ls ν)
  have h0 : ∀ i ∉ S, gramDim C Q D s t i = 0 := fun i hi => by
    have hb : grading C Q D ls ν i = ⊥ := (Submodule.eq_bot_iff _).2 fun x hx => by
      rw [← hS x]
      exact Finset.sum_eq_zero fun n hn => GradedModule.component_of_mem_ne _ hx
        fun h => hi (h ▸ hn)
    rw [gramDim, hb, Submodule.map_bot, finrank_bot]
  rw [gram, finsum_eq_sum_of_support_subset _ (s := S) fun i hi => by
    by_contra hc
    refine hi ?_
    show QSeries.single i _ = 0
    rw [show Module.finrank k ((grading C Q D ls ν i).map (cutMap Q ls s t)) = 0 from h0 i hc]
    exact HahnSeries.single_eq_zero]
  show HahnSeries.coeff (∑ i ∈ S, (HahnSeries.single i (gramDim C Q D s t i : ℤ) :
    LaurentSeries ℤ)) j = _
  rw [HahnSeries.coeff_sum]
  simp only [HahnSeries.coeff_single]
  exact (Finset.sum_eq_single j (fun i _ hi => if_neg fun h => hi h.symm)
    fun h => by rw [if_pos rfl, h0 j h, Nat.cast_zero]).trans (if_pos rfl)

/-- The coefficient of `q^(-D n / D)` of `gram` is the dimension of the corner in degree `n`. -/
theorem coeff_gram_mul [NeZero D] (s t : StendhalTriple ls ν) (n : ℤ) :
    QSeries.coeff (gram C Q D ls s t) (D * n) =
      (Module.finrank k (corner (TensorProductAlgebra.grading C.pairing (fun i => (C.d i : ℤ)) Q
        ls ν) (TensorProductAlgebra.idem Q ls s) (TensorProductAlgebra.idem Q ls t) n) : ℤ) := by
  rw [coeff_gram, gramDim, map_cutMap_grading]

/-- The other coefficients of `gram` vanish. -/
theorem coeff_gram_eq_zero (s t : StendhalTriple ls ν) {j : ℤ} (h : ¬ (D : ℤ) ∣ j) :
    QSeries.coeff (gram C Q D ls s t) j = 0 := by
  rw [coeff_gram, gramDim, grading_eq_bot h, Submodule.map_bot, finrank_bot, Nat.cast_zero]

end FloerLinks.Webster
