import Canon.Lemmas.FoamCategories.Webster.TrivialCapValue
import Canon.Lemmas.KhovanovStudies.WebsterDiagramExamples.Unique

/-!
# The unknot of the trivial colour

The diagram of a cup under a cap is a diagram of the unknot. For the trivial colour it has a
functor from `𝒱^∅` to `𝒱^∅`, and every functor of it sends the ground field to an object with
cohomology in homological and internal degree `0` and in no other homological degree: the
invariant of the unknot of that colour is `1`.

## Main results

* `KhovanovStudies.WebsterDiagram.exists_isDiagramFunctor_trivialUnknot`: existence.
* `KhovanovStudies.WebsterDiagram.cohomology_trivialUnknot`: the value at the ground field.
-/

universe u v

open CategoryTheory Limits MulOpposite

open scoped TensorProduct

namespace KhovanovStudies.WebsterDiagram

open FoamCat.Webster KLR KLR.CupCap QuantumGroup
open TensorProductAlgebra (idem regularZero)

variable {I : Type u} [Fintype I] [DecidableEq I] (C : CartanDatum I) (D : ℕ) [NeZero D]
  {k : Type v} [Field k] (Q : I → I → MvPolynomial (Fin 2) k)
  [Fact (IsParameterPolynomials C Q)] (i : I)

omit [NeZero D] [Fintype I] [DecidableEq I] [Fact (IsParameterPolynomials C Q)] in
/-- A strand of the trivial colour has the label `0` at both ends. -/
theorem labels_trivial {r : Fin 2 → (I → ℕ) × Bool} (hr : ∀ a, (r a).1 = fun _ => 0) :
    labels C [i] r = trivialEnds := by
  funext a x
  have h0 : dualWeight C [i] (fun _ => 0) x = 0 := by
    simp [dualWeight, CartanDatum.simpleReflection]
  fin_cases a <;> simp [labels, hr, trivialEnds, apply_ite (fun f : I → ℕ => f x), h0]

section Terms

variable {l l' : ℕ} {ls : Fin l → I → ℕ} {ls' : Fin l' → I → ℕ} {ν ν' : Multiset I}

omit [Fintype I] [DecidableEq I] [NeZero D] in
/-- The terms of a functor applied termwise. -/
theorem termwise_obj_X (F : Mod C Q D ls ν ⥤ Mod C Q D ls' ν') [F.Additive]
    (hF : IsDegreeBounded C Q D F) (K : Cplx C Q D ls ν) (p : ℤ) :
    ((termwise F hF).obj K).obj.X p = F.obj (K.obj.X p) :=
  rfl

omit [Fintype I] [DecidableEq I] [NeZero D] in
/-- The terms of a shifted complex. -/
theorem shiftComplex_obj_X (a t : ℤ) (K : Cplx C Q D ls ν) (p : ℤ) :
    ((shiftComplex C Q D ls ν a t).obj K).obj.X p =
      (gradingShift C Q D ls ν (-a)).obj (K.obj.X (p + t)) :=
  rfl

omit [Fintype I] [DecidableEq I] [NeZero D] in
/-- The shift by `0` keeps the nonzero elements of degree `0`. -/
theorem exists_mem_gradingShift_zero (M : Mod C Q D ls ν)
    (h : ∃ x ∈ M.obj.deg 0, x ≠ 0) :
    ∃ x ∈ ((gradingShift C Q D ls ν (-(0 : ℤ))).obj M).obj.deg 0, x ≠ 0 := by
  obtain ⟨x, hx, hx0⟩ := h
  refine ⟨x, ?_, hx0⟩
  show x ∈ M.obj.deg (0 - -0)
  rwa [neg_zero, sub_zero]

omit [Fintype I] [DecidableEq I] [NeZero D] in
/-- The tensor product of a trivial module with a bimodule is trivial. -/
theorem subsingleton_tensorWith
    (P : RightGradedModuleCat.GradedBimodule (grading C Q D ls ν) (grading C Q D ls' ν') ℤ)
    [Module.Finite k (RestrictScalars k (TensorProductAlgebra Q ls ν) P.carrier)]
    (M : Mod C Q D ls ν) (hM : Subsingleton M.obj) :
    Subsingleton ((tensorWith P).obj M).obj :=
  subsingleton_bimoduleFunctor (TensorProductAlgebra.flipHom Q _) (unop_flipHom_mem C Q D)
    (TensorProductAlgebra.flipHom Q _) (unop_flipHom_mem C Q D) P M.obj

omit [Fintype I] [DecidableEq I] [NeZero D] in
/-- A shift does not change the elements. -/
theorem subsingleton_gradingShift (a : ℤ) (M : Mod C Q D ls ν) (hM : Subsingleton M.obj) :
    Subsingleton ((gradingShift C Q D ls ν a).obj M).obj :=
  hM

end Terms

/-- The ground field after the cup of the trivial colour, with the shift `(0)[0]`. -/
noncomputable def cupUnit :
    Cplx C Q D (trivialEnds (I := I))
      ((0 : Multiset I) + capContent C [i] trivialEnds (0 : Fin 1)) :=
  haveI := finite_cupBimodule C D Q [i] (trivialEnds (I := I)) (0 : Fin 1) 0
  (shiftComplex C Q D trivialEnds _ 0 0).obj
    ((termwise (tensorWith (cupBimodule C Q D [i] trivialEnds (0 : Fin 1) 0))
      (isDegreeBounded_tensorWith C Q D _)).obj (emptyUnit C D Q trivialEnds))

/-- The ground field after the cup and the cap of the trivial colour. -/
noncomputable def unknotUnit :
    Cplx C Q D (trivialEnds (I := I) ∘ gapSkip (0 : Fin 1)) (0 : Multiset I) :=
  haveI := finite_capBimodule C D Q [i] (trivialEnds (I := I)) (0 : Fin 1) 0
  (termwise (tensorWith (capBimodule C Q D [i] trivialEnds (0 : Fin 1) 0))
    (isDegreeBounded_tensorWith C Q D _)).obj (cupUnit C D Q i)

omit [Fintype I] [NeZero D] in
/-- The ground field after the cup has differentials zero. -/
theorem cupUnit_d (p q : ℤ) : (cupUnit C D Q i).obj.d p q = 0 := by
  have := finite_cupBimodule C D Q [i] (trivialEnds (I := I)) (0 : Fin 1) 0
  show (gradingShift C Q D _ _ (-(0 : ℤ))).map ((0 : ℤ).negOnePow •
    (tensorWith (cupBimodule C Q D [i] trivialEnds (0 : Fin 1) 0)).map (0 : _ ⟶ _)) = 0
  rw [Functor.map_zero, smul_zero, Functor.map_zero]

omit [Fintype I] [NeZero D] in
/-- Its differentials are zero. -/
theorem unknotUnit_d (p q : ℤ) : (unknotUnit C D Q i).obj.d p q = 0 := by
  have := finite_capBimodule C D Q [i] (trivialEnds (I := I)) (0 : Fin 1) 0
  show (tensorWith (capBimodule C Q D [i] trivialEnds (0 : Fin 1) 0)).map
    ((cupUnit C D Q i).obj.d p q) = 0
  rw [cupUnit_d, Functor.map_zero]

omit [Fintype I] [NeZero D] in
/-- Away from degree `0` its terms are trivial. -/
theorem subsingleton_unknotUnit_X {p : ℤ} (hp : p ≠ 0) :
    Subsingleton ((unknotUnit C D Q i).obj.X p).obj := by
  have hM : Subsingleton ((emptyUnit C D Q (trivialEnds (I := I))).obj.X (p + 0)).obj := by
    show Subsingleton (if p + 0 = 0 then regularZero (form C D) (symmetrizer C D) Q _
      else GradedModuleCatB.fdZero k _).obj
    rw [if_neg (by simpa using hp)]
    exact ⟨fun _ _ => PUnit.ext _ _⟩
  have := finite_cupBimodule C D Q [i] (trivialEnds (I := I)) (0 : Fin 1) 0
  have := finite_capBimodule C D Q [i] (trivialEnds (I := I)) (0 : Fin 1) 0
  have hN : Subsingleton ((cupUnit C D Q i).obj.X p).obj := by
    unfold cupUnit
    rw [shiftComplex_obj_X, termwise_obj_X]
    exact subsingleton_gradingShift C D Q _ _ (subsingleton_tensorWith C D Q _ _ hM)
  unfold unknotUnit
  rw [termwise_obj_X]
  exact subsingleton_tensorWith C D Q _ _ hN

omit [Fintype I] [NeZero D] in
/-- The bimodule of the trivial colour has a nonzero generator in degree `0`. -/
theorem exists_generator :
    ∃ p : coevaluationBimodule C Q D [i] (trivialEnds (I := I)) (0 : Fin 1) 0,
      p ∈ (coevaluationBimodule C Q D [i] (trivialEnds (I := I)) (0 : Fin 1) 0).deg 0 ∧ p ≠ 0 := by
  let T := TensorProductAlgebra Q (trivialEnds (I := I) ∘ gapSkip (0 : Fin 1)) (0 : Multiset I)
    ⊗[k] TensorProductAlgebra Q (trivialEnds (I := I))
      ((0 : Multiset I) + capContent C [i] trivialEnds (0 : Fin 1))
  let S : Submodule T T := Submodule.span T (capKilled C Q D [i] trivialEnds (0 : Fin 1) 0 : Set T)
  refine ⟨S.mkQ 1, ⟨(1 : T), ?_, rfl⟩, fun h =>
    one_notMem_capKilled C D i Q ((Submodule.Quotient.mk_eq_zero S).1 h)⟩
  have hb : boxShift C [i] ((trivialEnds (I := I)) (Fin.castSucc (0 : Fin 1))) = 0 :=
    Nat.mul_zero (C.d i)
  show (1 : T) ∈ (GradedModuleCatB.regular
    (capGrading C Q D [i] trivialEnds (0 : Fin 1) (0 : Multiset I))).deg (0 - -_)
  rw [hb, Nat.cast_zero, mul_zero, neg_zero, sub_zero]
  exact tmul_mem_sumGrading _ _ (TensorProductAlgebra.one_mem_grading Q _ _ _)
    (TensorProductAlgebra.one_mem_grading Q _ _ _)

/-- The term in homological degree `0` of `cupUnit`. -/
noncomputable abbrev cupZero :=
  haveI := finite_cupBimodule C D Q [i] (trivialEnds (I := I)) (0 : Fin 1) 0
  (gradingShift C Q D (trivialEnds (I := I))
      ((0 : Multiset I) + capContent C [i] trivialEnds (0 : Fin 1)) (-(0 : ℤ))).obj
    ((tensorWith (cupBimodule C Q D [i] trivialEnds (0 : Fin 1) 0)).obj
      (regularZero (form C D) (symmetrizer C D) Q (trivialEnds (I := I) ∘ gapSkip (0 : Fin 1))))

omit [Fintype I] [NeZero D] in
/-- It is that term. -/
theorem cupUnit_X_zero : (cupUnit C D Q i).obj.X 0 = cupZero C D Q i := by
  have := finite_cupBimodule C D Q [i] (trivialEnds (I := I)) (0 : Fin 1) 0
  unfold cupUnit
  rw [shiftComplex_obj_X, termwise_obj_X]
  have h : ∀ q : ℤ, q = 0 → (emptyUnit C D Q (trivialEnds (I := I))).obj.X q =
      regularZero (form C D) (symmetrizer C D) Q (trivialEnds (I := I) ∘ gapSkip (0 : Fin 1)) :=
    fun q hq => if_pos hq
  rw [h (0 + 0) (add_zero 0)]

omit [Fintype I] [NeZero D] in
/-- The cup of the trivial colour has a nonzero element in degree `0`. -/
theorem exists_cupUnit : ∃ x ∈ (cupZero C D Q i).obj.deg 0, x ≠ 0 := by
  have : Module.Finite k (RestrictScalars k (TensorProductAlgebra Q
      (trivialEnds (I := I) ∘ gapSkip (0 : Fin 1)) (0 : Multiset I))
      (bimoduleOfLeft (TensorProductAlgebra.flipHom Q trivialEnds) (unop_flipHom_mem C Q D)
        (coevaluationBimodule C Q D [i] trivialEnds (0 : Fin 1) 0)).carrier) :=
    finite_cupBimodule C D Q [i] (trivialEnds (I := I)) (0 : Fin 1) 0
  obtain ⟨p, hp0, hp⟩ := exists_generator C D Q i
  obtain ⟨x, hx, -, hx0⟩ := exists_tensor_fixed (TensorProductAlgebra.flipHom Q _)
    (unop_flipHom_mem C Q D) (TensorProductAlgebra.flipHom Q _) (unop_flipHom_mem C Q D) _
    (surjective_algebraMap_empty Q _ _)
    (regularZero (form C D) (symmetrizer C D) Q (trivialEnds (I := I) ∘ gapSkip (0 : Fin 1))).obj
    (m := (1 : TensorProductAlgebra Q (trivialEnds (I := I) ∘ gapSkip (0 : Fin 1))
      (0 : Multiset I)))
    (fun r hr => (TensorProductAlgebra.algebraMap_zero_bijective Q
      (trivialEnds (I := I) ∘ gapSkip (0 : Fin 1))).1
        (((mul_one _).symm.trans hr).trans (map_zero _).symm))
    (TensorProductAlgebra.one_mem_grading Q _ (form C D) (symmetrizer C D)) 1
    (by
      refine (congrArg (· • p) ?_).trans (one_smul _ p)
      rw [map_one, unop_one, map_one, unop_one]
      rfl)
    hp0 hp
  have := finite_cupBimodule C D Q [i] (trivialEnds (I := I)) (0 : Fin 1) 0
  exact exists_mem_gradingShift_zero C D Q
    ((tensorWith (cupBimodule C Q D [i] trivialEnds (0 : Fin 1) 0)).obj
      (regularZero (form C D) (symmetrizer C D) Q
        (trivialEnds (I := I) ∘ gapSkip (0 : Fin 1)))) ⟨x, hx, hx0⟩

omit [Fintype I] [NeZero D] in
/-- It has cohomology in homological and internal degree `0`. -/
theorem not_isZero_cohomology_unknotUnit
    (s : StendhalTriple (trivialEnds (I := I) ∘ gapSkip (0 : Fin 1)) (0 : Multiset I)) :
    ¬IsZero ((cohomology C Q D _ s 0 0).obj
      ((scaledQuasiIso C Q D _ _).Q.obj (unknotUnit C D Q i))) := by
  have := finite_capBimodule C D Q [i] (trivialEnds (I := I)) (0 : Fin 1) 0
  rw [isZero_cohomology_iff_of_d_eq_zero C D Q _ (unknotUnit_d C D Q i),
    show (unknotUnit C D Q i).obj.X 0 =
      (tensorWith (capBimodule C Q D [i] trivialEnds (0 : Fin 1) 0)).obj
        ((cupUnit C D Q i).obj.X 0) from termwise_obj_X C D Q _ _ _ 0,
    cupUnit_X_zero, ModuleCat.isZero_iff_subsingleton]
  intro h
  obtain ⟨m, hm0, hm⟩ := exists_cupUnit C D Q i
  obtain ⟨p, hp0, hp⟩ := exists_generator C D Q i
  have : Module.Finite k (RestrictScalars k (TensorProductAlgebra Q (trivialEnds (I := I))
        ((0 : Multiset I) + capContent C [i] trivialEnds (0 : Fin 1)))
      (bimoduleOfLeftSwap (TensorProductAlgebra.flipHom Q (trivialEnds (I := I) ∘ gapSkip 0))
        (unop_flipHom_mem C Q D)
        (coevaluationBimodule C Q D [i] trivialEnds (0 : Fin 1) 0)).carrier) :=
    finite_capBimodule C D Q [i] (trivialEnds (I := I)) (0 : Fin 1) 0
  obtain ⟨x, hx, hx0⟩ := exists_tensor_swap (TensorProductAlgebra.flipHom Q _)
    (unop_flipHom_mem C Q D) (TensorProductAlgebra.flipHom Q _) (unop_flipHom_mem C Q D)
    (coevaluationBimodule C Q D [i] (trivialEnds (I := I)) (0 : Fin 1) 0)
    (TensorProductAlgebra.algebraMap_zero_bijective Q (trivialEnds (I := I))).2
    (cupZero C D Q i).obj (m := m) (fun r hr => by
      by_contra h0
      refine hm ?_
      have h1 := congrArg (algebraMap k (TensorProductAlgebra Q (trivialEnds (I := I))
        ((0 : Multiset I) + capContent C [i] trivialEnds (0 : Fin 1))) r⁻¹ • ·) hr
      simpa [smul_smul, ← map_mul, inv_mul_cancel₀ h0] using h1) hm0 hp0 hp
  let N := (tensorWith (capBimodule C Q D [i] trivialEnds (0 : Fin 1) 0)).obj (cupZero C D Q i)
  let x' : N.obj := x
  have hs : idem Q _ s • x' = x' := by rw [idem_eq_one, one_smul]
  exact hx0 (congrArg Subtype.val (h.elim
    (⟨x', hx, hs⟩ : pieceSubspace C Q D _ s 0 N) (0 : pieceSubspace C Q D _ s 0 N)))

omit [Fintype I] [NeZero D] in
/-- In the other homological degrees it has none. -/
theorem isZero_cohomology_unknotUnit {p : ℤ} (hp : p ≠ 0) (j : ℤ)
    (s : StendhalTriple (trivialEnds (I := I) ∘ gapSkip (0 : Fin 1)) (0 : Multiset I)) :
    IsZero ((cohomology C Q D _ s p j).obj
      ((scaledQuasiIso C Q D _ _).Q.obj (unknotUnit C D Q i))) := by
  rw [isZero_cohomology_iff_of_d_eq_zero C D Q _ (unknotUnit_d C D Q i),
    ModuleCat.isZero_iff_subsingleton]
  exact ⟨fun x y => Subtype.ext ((subsingleton_unknotUnit_X C D Q i hp).elim x.1 y.1)⟩

omit [Fintype I] [NeZero D] in
/-- A cup and a cap of the trivial colour take the ground field to the complex `unknotUnit`. -/
theorem nonempty_iso_of_isCup_isCap {ls : Fin 2 → I → ℕ} (hls : ls = trivialEnds)
    {Φ₁ : Cat C Q D (ls ∘ gapSkip (0 : Fin 1)) ⥤ Cat C Q D ls}
    {Φ₂ : Cat C Q D ls ⥤ Cat C Q D (ls ∘ gapSkip (0 : Fin 1))}
    (h₁ : IsCup C D Q [i] ls (0 : Fin 1) Φ₁) (h₂ : IsCap C D Q [i] ls (0 : Fin 1) Φ₂)
    (s : StendhalTriple (ls ∘ gapSkip (0 : Fin 1)) (0 : Multiset I)) :
    ¬IsZero ((cohomology C Q D _ s 0 0).obj
        ((Φ₂.obj (Φ₁.obj (unitObj C Q D _))) (0 : Multiset I))) ∧
      ∀ p : ℤ, p ≠ 0 → ∀ j : ℤ, IsZero ((cohomology C Q D _ s p j).obj
        ((Φ₂.obj (Φ₁.obj (unitObj C Q D _))) (0 : Multiset I))) := by
  subst hls
  have := finite_cupBimodule C D Q [i] (trivialEnds (I := I)) (0 : Fin 1) 0
  obtain ⟨K, hK, ⟨e⟩⟩ := h₁.1 0
  obtain ⟨L, hL, ⟨e'⟩⟩ := h₂ 0
  have ha : (D * twoRho C [i] ((trivialEnds (I := I)) (Fin.castSucc (0 : Fin 1))) : ℤ) = 0 := by
    simp [twoRho, extremalSequence, trivialEnds]
  have ht : (-(twoRhoCheck C [i] ((trivialEnds (I := I)) (Fin.castSucc (0 : Fin 1))) : ℤ)) =
      0 := by
    simp [twoRhoCheck, extremalSequence, trivialEnds]
  have h : unitObj C Q D (trivialEnds (I := I) ∘ gapSkip (0 : Fin 1)) (0 : Multiset I) =
      (scaledQuasiIso C Q D _ _).Q.obj (emptyUnit C D Q trivialEnds) := by
    rw [unitObj, dif_pos rfl]
    rfl
  obtain ⟨f⟩ := nonempty_iso_termwise_of_isDerivedTensor
    (cupBimodule C Q D [i] trivialEnds (0 : Fin 1) 0) (surjective_algebraMap_empty Q _ _) hK
    (emptyUnit C D Q trivialEnds)
  have g₁ : (Φ₁.obj (unitObj C Q D _)) ((0 : Multiset I) + capContent C [i] trivialEnds
      (0 : Fin 1)) ≅ (scaledQuasiIso C Q D _ _).Q.obj (cupUnit C D Q i) :=
    e.app (unitObj C Q D _) ≪≫
      (shift C Q D _ _ _ _).mapIso (eqToIso (congrArg K.obj h) ≪≫ f) ≪≫
      eqToIso (by rw [ha, ht, shift_obj_Q]; unfold cupUnit; rfl)
  have := finite_capBimodule C D Q [i] (trivialEnds (I := I)) (0 : Fin 1) 0
  obtain ⟨f'⟩ := nonempty_iso_termwise_of_isDerivedTensor
    (capBimodule C Q D [i] trivialEnds (0 : Fin 1) 0)
    (TensorProductAlgebra.algebraMap_zero_bijective Q (trivialEnds (I := I))).2 hL
    (cupUnit C D Q i)
  have g : (Φ₂.obj (Φ₁.obj (unitObj C Q D _))) (0 : Multiset I) ≅
      (scaledQuasiIso C Q D _ _).Q.obj (unknotUnit C D Q i) := by
    unfold unknotUnit
    exact e'.app (Φ₁.obj (unitObj C Q D _)) ≪≫ L.mapIso g₁ ≪≫ f'
  exact ⟨fun hz => not_isZero_cohomology_unknotUnit C D Q i s
    (hz.of_iso ((cohomology C Q D _ s 0 0).mapIso g).symm),
    fun p hp j => (isZero_cohomology_unknotUnit C D Q i hp j s).of_iso
      ((cohomology C Q D _ s p j).mapIso g)⟩

omit [Fintype I] [NeZero D] in
/-- A cap of the trivial colour has a functor. -/
theorem exists_isCap {ls : Fin 2 → I → ℕ} (hls : ls = trivialEnds) :
    ∃ Φ, IsCap C D Q [i] ls (0 : Fin 1) Φ := by
  subst hls
  exact ⟨trivialCap C D Q i,
    fun ν => ⟨_, isDerivedTensor_trivialCapBlock C D Q i ν, ⟨Iso.refl _⟩⟩⟩

/-- The diagram of the unknot of the trivial colour, in either orientation, has a functor. -/
theorem exists_isDiagramFunctor_trivialUnknot {r : Fin 2 → (I → ℕ) × Bool}
    (hr : ∀ a, (r a).1 = fun _ => 0)
    (h : r (0 : Fin 1).succ = ((r (0 : Fin 1).castSucc).1, !(r (0 : Fin 1).castSucc).2)) :
    ∃ Φ, IsDiagramFunctor C D Q [i] (.cup r 0 h (.cap r 0 h (.nil _))) Φ := by
  obtain ⟨Φ₂, h₂⟩ := exists_isCap C D Q i (labels_trivial C i hr)
  let a : ℤ := D * twoRho C [i] (labels C [i] r (0 : Fin 1).castSucc)
  let t : ℤ := -(twoRhoCheck C [i] (labels C [i] r (0 : Fin 1).castSucc) : ℤ)
  exact ⟨emptyCup C D Q [i] (labels C [i] r) a t ⋙ Φ₂, .cup 0 h _
    (emptyCup C D Q [i] (labels C [i] r) a t) Φ₂ _
    ⟨fun ν => ⟨_, isDerivedTensor_emptyCupBlock C D Q [i] _ ν,
      ⟨eqToIso (emptyCup_comp_eval C D Q [i] _ a t ν)⟩⟩,
      fun _ hμ X => isZero_emptyCup C D Q [i] _ a t hμ X⟩
    (.cap 0 h _ Φ₂ (𝟭 _) Φ₂ h₂ (.nil _ _ (Iso.refl _)) Φ₂.rightUnitor.symm) (Iso.refl _)⟩

/-- **The unknot of the trivial colour.** Every functor of its diagram takes the ground field to
cohomology in homological and internal degree `0`, and to none in the other homological
degrees. -/
theorem cohomology_trivialUnknot {r : Fin 2 → (I → ℕ) × Bool} (hr : ∀ a, (r a).1 = fun _ => 0)
    (h : r (0 : Fin 1).succ = ((r (0 : Fin 1).castSucc).1, !(r (0 : Fin 1).castSucc).2))
    {Φ : Cat C Q D (labels C [i] (r ∘ gapSkip (0 : Fin 1))) ⥤
      Cat C Q D (labels C [i] (r ∘ gapSkip (0 : Fin 1)))}
    (hΦ : IsDiagramFunctor C D Q [i] (.cup r 0 h (.cap r 0 h (.nil _))) Φ)
    (s : StendhalTriple (labels C [i] (r ∘ gapSkip (0 : Fin 1))) (0 : Multiset I)) :
    ¬IsZero ((cohomology C Q D _ s 0 0).obj ((Φ.obj (unitObj C Q D _)) (0 : Multiset I))) ∧
      ∀ p : ℤ, p ≠ 0 → ∀ j : ℤ,
        IsZero ((cohomology C Q D _ s p j).obj ((Φ.obj (unitObj C Q D _)) (0 : Multiset I))) := by
  obtain ⟨Φ₁, Φ', h₁, h', ⟨e⟩⟩ := factors_of_isDiagramFunctor hΦ
  obtain ⟨Φ₂, Φ₃, h₂, h₃, ⟨e'⟩⟩ := factors_of_isDiagramFunctor h'
  obtain ⟨e₃⟩ := factors_of_isDiagramFunctor h₃
  have key := nonempty_iso_of_isCup_isCap C D Q i (labels_trivial C i hr) h₁ h₂ s
  have g := (Pi.eval _ (0 : Multiset I)).mapIso
    ((e ≪≫ Functor.isoWhiskerLeft Φ₁ (e' ≪≫ Functor.isoWhiskerLeft Φ₂ e₃ ≪≫
      Φ₂.rightUnitor)).app (unitObj C Q D _))
  exact ⟨fun hz => key.1 (hz.of_iso ((cohomology C Q D _ s 0 0).mapIso g).symm),
    fun p hp j => (key.2 p hp j).of_iso ((cohomology C Q D _ s p j).mapIso g)⟩

end KhovanovStudies.WebsterDiagram
