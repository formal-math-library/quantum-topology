/-
The S-move of a red strand of weight one, on the ground field.
-/
import Canon.Lemmas.KhovanovStudies.WebsterCapBeside.Value
import Canon.Lemmas.KhovanovStudies.WebsterSMove.Resolution

/-!
# The S-move on the ground field

A cup on the right of a red strand of weight one, followed by the cap that joins that strand with
the left end of the cup, sends the ground field to a line in bidegree `(0, 0)`, as the straight
strand does: the shifts of the cup undo those of the cap.

## Main results

* `KhovanovStudies.WebsterSMove.finrank_cohomology_smove`
-/

universe u

open CategoryTheory Limits
open scoped TensorProduct

noncomputable section

namespace KhovanovStudies.WebsterSMove

open KLR KLR.CupCap QuantumGroup FoamCat.Webster
open WebsterCapBeside (allOnes)
open FloerLinks.Webster (bimoduleCorner)
open StendhalTriple (onePos)

variable {I k : Type u} [Fintype I] [DecidableEq I] (C : CartanDatum I) (D : ℕ) [Field k]
  (Q : I → I → MvPolynomial (Fin 2) k) [Fact (IsParameterPolynomials C Q)] (i : I)

/-- The bimodule of the cap that joins the first two of three strands. -/
abbrev capLine : RightGradedModuleCat.GradedBimodule
    (grading C Q D (allOnes (I := I) 1) ({i} : Multiset I))
    (grading C Q D (allOnes (I := I) 1 ∘ gapSkip (0 : Fin 2)) (0 : Multiset I)) ℤ :=
  capBimodule C Q D [i] (allOnes (I := I) 1) (0 : Fin 2) 0

omit [Fintype I] in
/-- It is finite-dimensional. -/
theorem finite_capLine : Module.Finite k (RestrictScalars k
    (TensorProductAlgebra Q (allOnes (I := I) 1) ({i} : Multiset I)) (capLine C D Q i).carrier) :=
  finite_capBimodule C D Q [i] (allOnes (I := I) 1) (0 : Fin 2) 0

omit [Fintype I] in
/-- The positions outside the cap act as zero on its bimodule. -/
theorem posIdem_smul_capLine {q : ℕ} (hq : q ≤ 3) (h : q ≠ 1) (p : (capLine C D Q i).carrier) :
    posIdem Q 1 i q • p = 0 := by
  let T := WebsterCapBeside.CapAlgebra Q i (0 : Fin 2) C
  let S : Submodule T T :=
    Submodule.span T (capKilled C Q D [i] (allOnes 1) (0 : Fin 2) 0 : Set T)
  let y : T ⧸ S := p.1
  obtain ⟨z, hz⟩ := S.mkQ_surjective y
  refine Subtype.ext ?_
  let g : T := (1 : TensorProductAlgebra Q (allOnes (I := I) 1 ∘ gapSkip (0 : Fin 2))
    (0 : Multiset I)) ⊗ₜ[k] (show TensorProductAlgebra Q (allOnes (I := I) 1)
      ((0 : Multiset I) + capContent C [i] (allOnes 1) (0 : Fin 2)) from posIdem Q 1 i q)
  have hg : WebsterCapBeside.value Q i 0 C g = 0 := by
    refine (Algebra.TensorProduct.lift_tmul _ _ _ _ _).trans ?_
    rw [map_one, one_mul]
    exact (WebsterCapBeside.positionCharacter_idem Q _ i _ _ _ _).trans
      (if_neg (by rw [StendhalTriple.pos_onePos hq]; simpa using h))
  show g • y = 0
  rw [← hz]
  refine (S.mkQ.map_smul g z).symm.trans ((Submodule.Quotient.mk_eq_zero S).2 ?_)
  have hm := WebsterCapBeside.sub_value_smul_one_mem Q i 0 C D (g * z)
  rw [map_mul, hg, zero_mul, zero_smul, sub_zero] at hm
  exact hm

omit [Fintype I] in
/-- The two outer positions act on it as the position between the ends. -/
theorem outer_smul_capLine (p : (capLine C D Q i).carrier) :
    outer Q i • p = posIdem Q 1 i 1 • p := by
  rw [add_smul, posIdem_smul_capLine C D Q i (q := 3) le_rfl (by omega) p, add_zero]

omit [Fintype I] in
/-- The middle projective is killed by the cap. -/
theorem isZero_tensorWith_middleProj (a : ℤ) :
    haveI := finite_capLine C D Q i
    IsZero ((tensorWith (capLine C D Q i)).obj (middleProj Q C D i a)) :=
  haveI := finite_capLine C D Q i
  isZero_tensorWith_idemProj _ (TensorProductAlgebra.flip_idem Q _ _)
    fun p => posIdem_smul_capLine C D Q i (q := 2) (by omega) (by omega) p

omit [Fintype I] in
/-- The outer projective becomes a line in degree `0`. -/
theorem finrank_piece_tensorWith_outerProj
    (s : StendhalTriple (allOnes (I := I) 1 ∘ gapSkip (0 : Fin 2)) (0 : Multiset I)) (d : ℤ) :
    haveI := finite_capLine C D Q i
    Module.finrank k ((piece C Q D (allOnes (I := I) 1 ∘ gapSkip (0 : Fin 2)) s d).obj
      ((tensorWith (capLine C D Q i)).obj (outerProj Q C D i))) = if d = 0 then 1 else 0 := by
  have := finite_capLine C D Q i
  rw [finrank_piece_tensorWith_idemProj (capLine C D Q i)
    (by rw [map_add, TensorProductAlgebra.flip_idem, TensorProductAlgebra.flip_idem])
    (onePos (allOnes (I := I) 1) i 1) (outer_smul_capLine C D Q i) s d, sub_zero]
  refine (WebsterCapBeside.finrank_bimoduleCorner C D Q i (0 : Fin 2) (p := 1) (by omega) s d).trans
    ?_
  exact if_congr (and_iff_right rfl) rfl rfl

omit [Fintype I] in
/-- The tensor product of the resolution with the cap vanishes outside degree `0`. -/
theorem isZero_tensorWith_resolutionX {n : ℤ} (hn : n ≠ 0) :
    haveI := finite_capLine C D Q i
    IsZero ((tensorWith (capLine C D Q i)).obj ((resolution Q C D i).obj.X n)) := by
  have := finite_capLine C D Q i
  show IsZero ((tensorWith (capLine C D Q i)).obj (resolutionX Q C D i n))
  match n, hn with
  | 1, _ => exact isZero_tensorWith_middleProj C D Q i _
  | 0, h => exact absurd rfl h
  | -1, _ => exact isZero_tensorWith_middleProj C D Q i _
  | (_ + 2 : ℕ), _ => exact (tensorWith _).map_isZero WebsterDerived.isZero_fdZero
  | Int.negSucc (_ + 1), _ => exact (tensorWith _).map_isZero WebsterDerived.isZero_fdZero

omit [Fintype I] in
/-- A derived tensor product with the cap takes the resolution to a line in bidegree `(0, 0)`. -/
theorem finrank_cohomology_derivedTensor_resolution [NeZero D]
    {K : ScaledDerivedCategory C Q D (allOnes (I := I) 1) ({i} : Multiset I) ⥤
      ScaledDerivedCategory C Q D (allOnes (I := I) 1 ∘ gapSkip (0 : Fin 2)) (0 : Multiset I)}
    (hK : IsDerivedTensor (capLine C D Q i) K)
    (s : StendhalTriple (allOnes (I := I) 1 ∘ gapSkip (0 : Fin 2)) (0 : Multiset I)) (n d : ℤ) :
    Module.finrank k ((cohomology C Q D _ s n d).obj
      (K.obj ((scaledQuasiIso C Q D _ _).Q.obj (resolution Q C D i)))) =
      if n = 0 ∧ d = 0 then 1 else 0 := by
  have := finite_capLine C D Q i
  obtain ⟨e⟩ := ShortProofs.Webster.nonempty_iso_of_isDerivedTensor
    (WebsterDerived.hasUpperResolutions_oneBlack (C := C) (D := D) i
      (WebsterCapBeside.one_le_allOnes 1 i)) (capLine C D Q i) hK
    (isProjectiveCplx_resolution Q C D i)
  rw [((cohomology C Q D _ s n d).mapIso e).toLinearEquiv.finrank_eq]
  let L := (termwise (tensorWith (capLine C D Q i))
    (isDegreeBounded_tensorWith C Q D (capLine C D Q i))).obj (resolution Q C D i)
  have hd : ∀ p q, L.obj.d p q = 0 := fun p q => by
    by_cases hp : p = 0
    · by_cases hq : q = 0
      · exact L.obj.shape p q fun h => by
          have : p + 1 = q := h
          omega
      · exact (isZero_tensorWith_resolutionX C D Q i hq).eq_of_tgt _ _
    · exact (isZero_tensorWith_resolutionX C D Q i hp).eq_of_src _ _
  by_cases hn : n = 0
  · subst hn
    rw [← finrank_piece_tensorWith_outerProj C D Q i s d |>.trans
      (if_congr (and_iff_right (rfl : (0 : ℤ) = 0)).symm rfl rfl)]
    refine LinearEquiv.finrank_eq (Iso.toLinearEquiv ?_)
    exact (ShortComplex.HomologyData.ofZeros
      ((((piece C Q D _ s d).mapHomologicalComplex (ComplexShape.up ℤ)).obj L.obj).sc 0)
      ((congrArg (piece C Q D _ s d).map (hd _ _)).trans ((piece C Q D _ s d).map_zero _ _))
      ((congrArg (piece C Q D _ s d).map (hd _ _)).trans
        ((piece C Q D _ s d).map_zero _ _))).left.homologyIso
  · rw [if_neg fun h => hn h.1]
    have := ModuleCat.isZero_iff_subsingleton.1
      ((isZero_cohomology_iff_of_d_eq_zero C D Q L hd s n d).2
        ((piece C Q D _ s d).map_isZero (isZero_tensorWith_resolutionX C D Q i hn)))
    exact Module.finrank_zero_of_subsingleton

omit [Fintype I] in
/-- The shifts of the cup. -/
theorem cupComplex_eq_cupTarget :
    WebsterCupValue.cupComplex C D [i] Q (allOnes (I := I) 1) (1 : Fin 2)
        (D * twoRho C [i] (allOnes (I := I) 1 (Fin.castSucc (1 : Fin 2))))
        (-(twoRhoCheck C [i] (allOnes (I := I) 1 (Fin.castSucc (1 : Fin 2))) : ℤ)) =
      cupTarget Q C D i := by
  rw [show twoRho C [i] (allOnes (I := I) 1 (Fin.castSucc (1 : Fin 2))) = C.d i from
      Nat.mul_one (C.d i),
    show twoRhoCheck C [i] (allOnes (I := I) 1 (Fin.castSucc (1 : Fin 2))) = 1 from rfl]
  rfl

omit [Fintype I] in
/-- **The S-move on the ground field.** The cup on the right of a strand of weight one followed
by the cap on its left gives a line in homological degree `0` and internal degree `0`. -/
theorem finrank_cohomology_smove [NeZero D]
    {Φ : Cat C Q D (allOnes (I := I) 1 ∘ gapSkip (1 : Fin 2)) ⥤ Cat C Q D (allOnes (I := I) 1)}
    {Ψ : Cat C Q D (allOnes (I := I) 1) ⥤ Cat C Q D (allOnes (I := I) 1 ∘ gapSkip (0 : Fin 2))}
    (hΦ : IsCup C D Q [i] (allOnes (I := I) 1) (1 : Fin 2) Φ)
    (hΨ : IsCap C D Q [i] (allOnes (I := I) 1) (0 : Fin 2) Ψ)
    (s : StendhalTriple (allOnes (I := I) 1 ∘ gapSkip (0 : Fin 2)) (0 : Multiset I)) (n d : ℤ) :
    Module.finrank k ((cohomology C Q D _ s n d).obj
      ((Ψ.obj (Φ.obj (unitObj C Q D _))) (0 : Multiset I))) =
      if n = 0 ∧ d = 0 then 1 else 0 := by
  obtain ⟨K, hK, ⟨e⟩⟩ := hΨ 0
  obtain ⟨g⟩ := WebsterCupValue.nonempty_iso_isCup C D [i] Q (allOnes (I := I) 1) hΦ
  obtain ⟨h⟩ := nonempty_iso_resolution_cupComplex Q C D i
  let c : (Φ.obj (unitObj C Q D _)) ((0 : Multiset I) + capContent C [i] (allOnes 1) (0 : Fin 2)) ≅
      (scaledQuasiIso C Q D _ _).Q.obj (resolution Q C D i) :=
    g ≪≫ eqToIso (congrArg (scaledQuasiIso C Q D _ _).Q.obj (cupComplex_eq_cupTarget C D Q i)) ≪≫
      h.symm
  let f : (Ψ.obj (Φ.obj (unitObj C Q D _))) (0 : Multiset I) ≅
      K.obj ((scaledQuasiIso C Q D _ _).Q.obj (resolution Q C D i)) :=
    e.app (Φ.obj (unitObj C Q D _)) ≪≫ K.mapIso c
  rw [((cohomology C Q D _ s n d).mapIso f).toLinearEquiv.finrank_eq]
  exact finrank_cohomology_derivedTensor_resolution C D Q i hK s n d

end KhovanovStudies.WebsterSMove

end
