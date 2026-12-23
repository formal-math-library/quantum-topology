import Canon.Lemmas.FoamCategories.Webster.CrossingFinite
import Canon.Lemmas.FoamCategories.Webster.ScalarBlocks
import Canon.Lemmas.FoamCategories.Webster.ZeroObjects
import Canon.Lemmas.KLR.TensorProductFinite
import Canon.Lemmas.KhovanovStudies.WebsterNegativeCrossing.CornerEquivalence
import Canon.Lemmas.KhovanovStudies.WebsterNegativeCrossing.OneZeroBlocks

/-!
# A crossing that is not trivial and its inverse

With one letter and red labels `0` and `1` the bimodule of the crossing is a full corner on the
blocks with at most one black strand, and the other blocks are zero. So a positive crossing is an
equivalence, a negative crossing exists and the two undo each other, whenever the crossing without
black strands and the one with a black strand on the right are not zero in the bimodule.

## Main results

* `KhovanovStudies.WebsterNegativeCrossing.exists_isNegativeCrossing_zero_one`: that statement.
-/

universe u v

open CategoryTheory Limits MulOpposite

namespace KhovanovStudies.WebsterNegativeCrossing

open FoamCat.Webster KLR KLR.CupCap QuantumGroup WStendhalDiagram WStendhalExamples

variable {I : Type u} [Fintype I] [DecidableEq I] (C : CartanDatum I) (D : ℕ) [NeZero D]
  {k : Type v} [Field k] (Q : I → I → MvPolynomial (Fin 2) k)
  [Fact (IsParameterPolynomials C Q)]

/-- The labels `0` and `1` of two red strands. -/
abbrev zeroOne : Fin 2 → I → ℕ := ![fun _ => 0, fun _ => 1]

/-- The labels below the crossing. -/
abbrev oneZero : Fin 2 → I → ℕ := zeroOne ∘ ⇑(crossingPerm (l := 2) (0 : Fin (2 - 1)))⁻¹

omit [Fintype I] [DecidableEq I] in
/-- A bare crossing away from the right of both red strands is zero in the bimodule. -/
theorem stackClass_redCross_eq_zero {lam : Fin 2 → I → ℕ} {w : Equiv.Perm (Fin 2)} {ν : Multiset I}
    (m : Fin (2 - 1)) (t : StendhalTriple lam ν)
    (ht : ¬ ((t.kappa 0 : ℕ) = 0 ∧ (t.kappa 1 : ℕ) = 0)) :
    stackClass w Q (t, [redCross m t], t) = 0 := by
  have : Subsingleton (Fin (2 - 1)) := inferInstanceAs (Subsingleton (Fin 1))
  obtain rfl : m = 0 := Subsingleton.elim _ _
  by_cases hv : t.IsViolated
  · exact (Submodule.Quotient.mk_eq_zero _).2
      ⟨_, Submodule.subset_span ⟨t, t, _, Or.inl hv, rfl⟩, rfl⟩
  · rw [stackClass, toSpan_of_not]
    · rfl
    · rintro ⟨⟨hp, -, -⟩, -⟩
      have e : (t.kappa 0 : ℕ) = t.kappa 1 := congrArg Fin.val hp
      exact hv (isViolated_of_kappa_zero_ne_zero lam t fun h => ht ⟨h, e ▸ h⟩)

/-- The bimodule of the crossing on a block with the vector of the arrangement on the right of
both red strands, when the idempotent of that arrangement has scalar corner and is full. -/
noncomputable def crossingCorner [Subsingleton I] {ν : Multiset I}
    (s : StendhalTriple (zeroOne (I := I)) ν) (hs0 : (s.kappa 0 : ℕ) = 0)
    (hs1 : (s.kappa 1 : ℕ) = 0)
    (hne : stackClass (crossingPerm (l := 2) 0) Q (s, [redCross (0 : Fin 1) s], s) ≠ 0)
    (hcorner : (∀ z : TensorProductAlgebra Q oneZero ν, ∃ r : k,
        TensorProductAlgebra.idem Q oneZero (s.relabel oneZero) * z *
            TensorProductAlgebra.idem Q oneZero (s.relabel oneZero) =
          algebraMap k _ r * TensorProductAlgebra.idem Q oneZero (s.relabel oneZero)) ∧
      ∃ l : List (TensorProductAlgebra Q oneZero ν × TensorProductAlgebra Q oneZero ν),
        (l.map fun q => q.1 * TensorProductAlgebra.idem Q oneZero (s.relabel oneZero) * q.2).sum
          = 1) :
    CornerData (TensorProductAlgebra.flipHom Q oneZero (ν := ν))
      (crossingBimodule C D Q zeroOne (0 : Fin (2 - 1)) ν) where
  scalars := by
    have hs := surjective_algebraMap_zero_one Q (zeroOne (I := I)) (fun _ => rfl) (fun _ => rfl) ν
    refine ⟨(injective_iff_map_eq_zero _).2 fun r hr => by_contra fun hr0 => hne ?_, hs⟩
    have h1 : (1 : TensorProductAlgebra Q zeroOne ν) = 0 := by
      rw [← map_one (algebraMap k (TensorProductAlgebra Q zeroOne ν)), ← inv_mul_cancel₀ hr0,
        map_mul, hr, mul_zero]
    exact ((one_smul (TensorProductAlgebra Q zeroOne ν) _).symm.trans
      (congrArg (· • stackClass (crossingPerm (l := 2) 0) Q (s, [redCross (0 : Fin 1) s], s))
        h1)).trans (zero_smul _ _)
  involutive b := TensorProductAlgebra.flip_flip Q oneZero b
  e := TensorProductAlgebra.idem Q oneZero (s.relabel oneZero)
  idem := TensorProductAlgebra.idem_mul_idem Q oneZero _
  e_mem := TensorProductAlgebra.mk_mem_grading Q oneZero (form C D) (symmetrizer C D)
    (StendhalAlgebra.idem_mem_grading Q oneZero (form C D) (symmetrizer C D) _)
  reflect := (op_unop _).symm.trans
    (congrArg op (TensorProductAlgebra.flip_idem Q oneZero (s.relabel oneZero)))
  p := stackClass (crossingPerm (l := 2) 0) Q (s, [redCross (0 : Fin 1) s], s)
  p_mem := by
    have h := BraidingBimodule.mk_toSpan_mem_deg (C := scaledDatum C D)
      (pair := redPair C D (zeroOne (I := I))) (Q := Q) (w := crossingPerm (l := 2) 0)
      (s, [redCross (0 : Fin 1) s], s)
    have e : stackDegree (scaledDatum C D) (redPair C D (zeroOne (I := I))) 1
        [redCross (0 : Fin 1) s] = 0 := by
      simp [stackDegree, Piece.degree, redCross, redPair, CartanDatum.scaledWeightForm,
        KLRAlgebra.lo, KLRAlgebra.hi]
    rw [e] at h
    exact h
  p_ne := hne
  fixed := op_gen_smul_stackClass (w := crossingPerm (l := 2) 0) Q
    (Sum.inl (s.relabel oneZero) : StendhalAlgebra.Gen oneZero ν) s [redCross (0 : Fin 1) s]
  generates x := by
    let p := stackClass (crossingPerm (l := 2) 0) Q (s, [redCross (0 : Fin 1) s], s)
    let f : TensorProductAlgebra Q oneZero ν →ₗ[k]
        BraidingBimodule Q zeroOne (crossingPerm (l := 2) 0) ν :=
      { toFun := fun b => op b • p
        map_add' := fun b b' => by rw [MulOpposite.op_add, add_smul]
        map_smul' := fun r b => BraidingBimodule.smul_bottom_smul r b p }
    suffices h : ⊤ ≤ LinearMap.range f by
      let y : BraidingBimodule Q zeroOne (crossingPerm (l := 2) 0) ν := x
      exact (h (Submodule.mem_top (x := y)) : ∃ b, f b = y)
    rw [← crossingSpan_eq_top (lam := zeroOne (I := I)) (ν := ν) Q (inversions_swap_lo_hi 0)]
    refine iSup_le fun ⟨m, t⟩ => Submodule.map₂_le.2 fun a _ b _ => ?_
    show a • op b • stackClass (crossingPerm (l := 2) 0) Q (t, [redCross m t], t) ∈ _
    by_cases ht : (t.kappa 0 : ℕ) = 0 ∧ (t.kappa 1 : ℕ) = 0
    swap
    · rw [stackClass_redCross_eq_zero Q m t ht, smul_zero, smul_zero]
      exact zero_mem _
    have : Subsingleton (Fin (2 - 1)) := inferInstanceAs (Subsingleton (Fin 1))
    obtain rfl : m = 0 := Subsingleton.elim _ _
    obtain rfl : t = s := StendhalTriple.ext (Subtype.ext (funext fun _ => Subsingleton.elim _ _))
      (OrderHom.ext _ _ (funext fun m => Fin.ext (by fin_cases m <;> simp_all)))
    obtain ⟨r, rfl⟩ := surjective_algebraMap_zero_one Q (zeroOne (I := I)) (fun _ => rfl)
      (fun _ => rfl) ν a
    refine ⟨b * algebraMap k _ r, ?_⟩
    show op (b * algebraMap k _ r) • p = _
    rw [op_mul, mul_smul]
    exact (BraidingBimodule.central r _).symm
  corner := hcorner.1
  full := hcorner.2

omit [Fintype I] [DecidableEq I] [NeZero D] in
/-- Over a block without nonzero elements every object is zero. -/
theorem isZero_of_subsingleton_algebra {l : ℕ} {ls : Fin l → I → ℕ} {ν : Multiset I}
    (h : Subsingleton (TensorProductAlgebra Q ls ν)) (X : ScaledDerivedCategory C Q D ls ν) :
    IsZero X := by
  rw [← (Localization.Construction.objEquiv (scaledQuasiIso C Q D ls ν)).apply_symm_apply X]
  exact isZero_of_subsingleton C Q D ls ν _ fun _ =>
    Module.subsingleton (TensorProductAlgebra Q ls ν) _

/-- On every block the derived tensor product with the bimodule of the crossing is an
equivalence. -/
theorem exists_equivalence_crossing [Subsingleton I]
    (hne₀ : stackClass (crossingPerm (l := 2) 0) Q
      (bare (zeroOne (I := I)), [redCross (0 : Fin 1) (bare zeroOne)], bare zeroOne) ≠ 0)
    (hne₁ : ∀ i : I, stackClass (crossingPerm (l := 2) 0) Q
      (last (zeroOne (I := I)) i, [redCross (0 : Fin 1) (last zeroOne i)], last zeroOne i) ≠ 0)
    (ν : Multiset I) :
    ∃ E : ScaledDerivedCategory C Q D (zeroOne (I := I)) ν ≌
        ScaledDerivedCategory C Q D (oneZero (I := I)) ν,
      IsDerivedTensor (crossingBimodule C D Q zeroOne (0 : Fin (2 - 1)) ν) E.functor := by
  classical
  have hfin := finite_carrier_crossingBimodule Q C D (zeroOne (I := I)) (0 : Fin (2 - 1)) ν
  rcases Nat.lt_or_ge (Multiset.card ν) 2 with hν | hν
  · rcases Nat.eq_zero_or_pos (Multiset.card ν) with h | h
    · obtain rfl := Multiset.card_eq_zero.1 h
      refine (crossingCorner C D Q (bare zeroOne) rfl rfl hne₀ ?_).exists_equivalence
      have he : TensorProductAlgebra.idem Q oneZero ((bare (zeroOne (I := I))).relabel oneZero)
          = 1 := by
        rw [← TensorProductAlgebra.mk_idem, StendhalAlgebra.idem_eq_one_zero, map_one]
      refine ⟨fun z => ?_, [(1, 1)], by simp [he]⟩
      obtain ⟨r, rfl⟩ := (TensorProductAlgebra.algebraMap_zero_bijective Q (oneZero (I := I))).2 z
      exact ⟨r, by rw [he, one_mul]⟩
    · obtain ⟨i, rfl⟩ := Multiset.card_eq_one.1 (show Multiset.card ν = 1 by omega)
      exact (crossingCorner C D Q (last zeroOne i) rfl rfl (hne₁ i)
        (exists_corner_one_zero Q oneZero i (fun _ => rfl) fun _ => rfl)).exists_equivalence
  · have hA := subsingleton_of_two_le_card Q (zeroOne (I := I)) (fun _ => rfl) (fun _ => rfl) hν
    have hB := subsingleton_one_zero Q (oneZero (I := I)) (fun _ => rfl) (fun _ => rfl) hν
    have hs : Function.Surjective (algebraMap k (TensorProductAlgebra Q (zeroOne (I := I)) ν)) :=
      fun x => ⟨0, Subsingleton.elim _ _⟩
    let Z := (scaledQuasiIso C Q D (zeroOne (I := I)) ν).Q.obj (zeroCplx C Q D zeroOne ν)
    exact ⟨CategoryTheory.Equivalence.mk
      (scalarTensor (crossingBimodule C D Q zeroOne (0 : Fin (2 - 1)) ν) hs)
      ((Functor.const _).obj Z)
      (NatIso.ofComponents (fun X => (isZero_of_subsingleton_algebra C D Q hA X).iso
          (isZero_of_subsingleton_algebra C D Q hA _))
        fun f => (isZero_of_subsingleton_algebra C D Q hA _).eq_of_src _ _)
      (NatIso.ofComponents (fun X => (isZero_of_subsingleton_algebra C D Q hB _).iso
          (isZero_of_subsingleton_algebra C D Q hB X))
        fun f => (isZero_of_subsingleton_algebra C D Q hB _).eq_of_src _ _),
      isDerivedTensor_scalarTensor _ hs⟩

/-- With one letter and the labels `0`, `1` there are functors of a positive and of a negative
crossing and they undo each other, when the bare crossings on the right are not zero in the
bimodule. -/
theorem exists_isNegativeCrossing_zero_one [Subsingleton I]
    (hne₀ : stackClass (crossingPerm (l := 2) 0) Q
      (bare (zeroOne (I := I)), [redCross (0 : Fin 1) (bare zeroOne)], bare zeroOne) ≠ 0)
    (hne₁ : ∀ i : I, stackClass (crossingPerm (l := 2) 0) Q
      (last (zeroOne (I := I)) i, [redCross (0 : Fin 1) (last zeroOne i)], last zeroOne i) ≠ 0) :
    ∃ Φ Ψ, IsPositiveCrossing C D Q (zeroOne (I := I)) (0 : Fin (2 - 1)) Φ ∧
      IsNegativeCrossing C D Q (zeroOne (I := I)) (0 : Fin (2 - 1)) Ψ ∧
      Nonempty (Φ ⋙ Ψ ≅ 𝟭 _) ∧ Nonempty (Ψ ⋙ Φ ≅ 𝟭 _) := by
  choose E hE using exists_equivalence_crossing C D Q hne₀ hne₁
  let F : Cat C Q D (zeroOne (I := I)) ≌ Cat C Q D (oneZero (I := I)) :=
    CategoryTheory.Equivalence.pi E
  have hF : IsPositiveCrossing C D Q (zeroOne (I := I)) (0 : Fin (2 - 1)) F.functor :=
    fun ν => ⟨(E ν).functor, hE ν, ⟨Iso.refl _⟩⟩
  exact ⟨F.functor, F.inverse, hF, ⟨F.functor, hF, ⟨F.toAdjunction⟩⟩,
    ⟨F.unitIso.symm⟩, ⟨F.counitIso⟩⟩

end KhovanovStudies.WebsterNegativeCrossing
