/-
Positive frames of the algebras of an ordered quiver over the reals.
-/
import Canon.Lemmas.KLR.Positivity.CentredFrame
import Canon.Lemmas.KLR.Positivity.OperatorsIso
import Canon.Lemmas.KLR.Split
import Canon.Lemmas.QuantumGroup.Positivity.Objects.CentredOfSymmetric

/-!
# Positive frames over the reals

For a quiver whose arrows go upwards in an order of the vertices, the matrices of entries carry
`R(ν)` over the reals bijectively, degree by degree, onto the matrices of operators between
words, which have a complete centred family.  So `R(ν)` has a positive frame.

* `KLRAlgebra.operatorMatrixHom`: the matrix of entries.
* `KLRAlgebra.map_operatorMatrixHom`: its values on the elements of a degree.
* `KLRAlgebra.hasPositiveFrame_real`: the positive frame.
-/

open MvPolynomial QuantumGroup QuantumGroup.PositivityRoute

noncomputable section

universe w

namespace KLRAlgebra

variable {I : Type} [Fintype I] [LinearOrder I] (Γ : Quiver.{w} I) {ν : Multiset I}

attribute [local instance] fintype_word

/-- Every word of the weight of `ν` is the word of exactly one sequence. -/
theorem seqWord_bijective : Function.Bijective (seqWord (ν := ν)) := by
  refine ⟨fun i j h => Subtype.ext (List.ofFn_injective (congrArg Subtype.val h)), fun w => ?_⟩
  have hlen : w.1.length = Multiset.card ν := (length_word w).trans (sum_seqWeight ν)
  have hl : List.ofFn (fun a : Fin (Multiset.card ν) => w.1[(a : ℕ)]'
      (lt_of_lt_of_eq a.2 hlen.symm)) = w.1 :=
    List.ext_getElem (by simp [hlen]) fun n h1 h2 => by simp
  refine ⟨⟨fun a => w.1[(a : ℕ)]'(lt_of_lt_of_eq a.2 hlen.symm), ?_⟩, Subtype.ext hl⟩
  rw [Fin.univ_val_map, hl]
  exact Multiset.ext' fun x => (Multiset.coe_count x w.1).trans (w.2 x)

/-- The sequences as the words. -/
def seqWordEquiv : Seq ν ≃ Word (seqWeight ν) := Equiv.ofBijective _ seqWord_bijective

/-- The matrix of the entries of an element, indexed by the words. -/
def operatorMatrixHom : KLRAlgebra (orientedDatum (k := ℝ) Γ) ν →ₐ[ℝ]
    Matrix (Word (seqWeight ν)) (Word (seqWeight ν)) (Module.End ℝ (Pol (seqWeight ν))) :=
  AlgHom.ofLinearMap
    { toFun := fun a => Matrix.of fun x y =>
        operatorEntry Γ (seqWordEquiv.symm x) (seqWordEquiv.symm y) a
      map_add' := fun a b => Matrix.ext fun x y => by simp
      map_smul' := fun r a => Matrix.ext fun x y => by simp }
    (Matrix.ext fun x y => by
      classical
      refine (operatorEntry_one Γ _ _).trans ?_
      rw [Matrix.one_apply]
      simp)
    fun a b => Matrix.ext fun x y => by
      refine (operatorEntry_mul Γ _ _ a b).trans ?_
      rw [Matrix.mul_apply]
      exact (Fintype.sum_equiv seqWordEquiv.symm _ _ fun _ => rfl).symm

theorem operatorMatrixHom_apply (a : KLRAlgebra (orientedDatum (k := ℝ) Γ) ν) (j i : Seq ν) :
    operatorMatrixHom Γ a (seqWord j) (seqWord i) = operatorEntry Γ j i a := by
  simp only [operatorMatrixHom, AlgHom.ofLinearMap_apply, LinearMap.coe_mk, AddHom.coe_mk,
    Matrix.of_apply]
  rw [show seqWordEquiv.symm (seqWord j) = j from seqWordEquiv.symm_apply_apply j,
    show seqWordEquiv.symm (seqWord i) = i from seqWordEquiv.symm_apply_apply i]

/-- An element is determined by its entries. -/
theorem operatorMatrixHom_injective : Function.Injective (operatorMatrixHom (ν := ν) Γ) := by
  classical
  refine fun a b h => quiverRep_injective Γ (LinearMap.pi_ext fun i p => funext fun j => ?_)
  have h1 := DFunLike.congr_fun (congrFun (congrFun h (seqWord j)) (seqWord i))
    (rename (seqPlace i).symm p)
  rw [operatorMatrixHom_apply, operatorMatrixHom_apply, operatorEntry_apply, operatorEntry_apply,
    rename_rename, Equiv.self_comp_symm, rename_id_apply] at h1
  exact rename_injective _ (Equiv.injective _) h1

/-- The matrix of the idempotent of a sequence. -/
theorem operatorMatrixHom_idem (s : Seq ν) :
    operatorMatrixHom Γ (idem _ s) = Matrix.single (seqWord s) (seqWord s) 1 := by
  classical
  refine Matrix.ext fun x y => ?_
  obtain ⟨j, rfl⟩ := seqWord_bijective.2 x
  obtain ⟨i, rfl⟩ := seqWord_bijective.2 y
  simp only [operatorMatrixHom_apply, operatorEntry_idem, Matrix.single_apply,
    seqWord_bijective.1.eq_iff, eq_comm]

variable (C : CartanDatum I) (hΓ : ∀ x y, x ≠ y → Nat.card (Γ.Hom x y) = arrows C x y)
  (hC : ∀ x, C.pairing x x = 2) (c : I → I → ℤ) (hc : ∀ x y, c x y = C.pairing x y)

include hΓ hC hc in
/-- The matrices of the elements of a degree are the matrices of operators of this degree. -/
theorem map_operatorMatrixHom [Fact (IsHomogeneous c (orientedDatum (k := ℝ) Γ))] (n : ℤ) :
    (grading c (orientedDatum (k := ℝ) Γ) ν n).map (operatorMatrixHom Γ).toLinearMap =
      operatorMatrices C (seqWeight ν) n := by
  refine le_antisymm ?_ fun M hM => ?_
  · rintro _ ⟨a, ha, rfl⟩ x y
    obtain ⟨j, rfl⟩ := seqWord_bijective.2 x
    obtain ⟨i, rfl⟩ := seqWord_bijective.2 y
    rw [AlgHom.toLinearMap_apply, operatorMatrixHom_apply]
    exact operatorEntry_mem_gradedOperators Γ C hΓ hC c hc ha j i
  choose b hb using fun j i => (operatorEntryEquiv Γ c C hΓ hC hc j i n).surjective
    ⟨M (seqWord j) (seqWord i), hM _ _⟩
  refine ⟨∑ j, ∑ i, (b j i : KLRAlgebra _ ν), Submodule.sum_mem _ fun j _ => ?_,
    Matrix.ext fun x y => ?_⟩
  · exact Submodule.sum_mem _ fun i _ => (b j i).2.2
  obtain ⟨j, rfl⟩ := seqWord_bijective.2 x
  obtain ⟨i, rfl⟩ := seqWord_bijective.2 y
  rw [AlgHom.toLinearMap_apply, operatorMatrixHom_apply, map_sum, Finset.sum_eq_single j
    (fun j' _ h => ?_) (fun h => absurd (Finset.mem_univ j) h), map_sum,
    Finset.sum_eq_single i (fun i' _ h => ?_) (fun h => absurd (Finset.mem_univ i) h)]
  · exact congrArg Subtype.val (hb j i)
  · rw [← (b j i').2.1, operatorEntry_mul]
    exact Finset.sum_eq_zero fun m _ => by
      rw [operatorEntry_idem, if_neg fun e => h e.2.symm, mul_zero]
  · rw [map_sum]
    exact Finset.sum_eq_zero fun i' _ =>
      operatorEntry_eq_zero_of_ne Γ c (b j' i').2 h.symm i

include hΓ hC hc in
/-- **`R(ν)` of an ordered quiver over the reals has a positive frame.** -/
theorem hasPositiveFrame_real [Fact (IsHomogeneous c (orientedDatum (k := ℝ) Γ))] :
    Submodule.HasPositiveFrame (grading c (orientedDatum (k := ℝ) Γ) ν) := by
  obtain ⟨κ, _, p, z, g, hg, hgc, hne, -, -⟩ := hasCentredDecomposition C (seqWeight ν)
  have hsym : ∀ x y, c x y = c y x := fun x y => by
    rcases eq_or_ne x y with rfl | h
    · rfl
    rw [hc, hc, pairing_eq_neg_arrows_add C h, pairing_eq_neg_arrows_add C h.symm, add_comm]
  have hpos : ∀ x, 0 < c x x := fun x => by rw [hc, hC]; exact two_pos
  obtain ⟨-, -, hfin⟩ := exists_grading_eq_bot_and_finite
    (c := c) (Q := orientedDatum (k := ℝ) Γ) (ν := ν) fun x _ => hpos x
  exact hg.hasPositiveFrame hgc hne (operatorMatrixHom Γ) (map_operatorMatrixHom Γ C hΓ hC c hc)
    (fun _ a _ h => operatorMatrixHom_injective Γ (h.trans (map_zero _).symm))
    (isSplit c _ hsym hpos ν) hfin

end KLRAlgebra

end
