import Canon.Lemmas.FoamCategories.Webster.DegenerateCup
import Canon.Lemmas.FoamCategories.Webster.FundamentalCup

/-!
# The coevaluation of the ground field for two fundamental ends

For one letter and the labels `1`, `1` at the two ends the tensor product of the ground field with
the bimodule of the cup has a nonzero element in internal degree `0` between the two red strands.
With a shift `(a)[t]` it has cohomology in homological degree `-t` and internal degree `-a`, and
none in the other homological degrees.

## Main results

* `FoamCat.Webster.not_isZero_cohomology_shift_fundamental`,
  `FoamCat.Webster.isZero_cohomology_shift_fundamental`: the cohomology of the tensor product with
  a shift.
* `FoamCat.Webster.nonempty_iso_shift_unitObj`: it computes the derived tensor products.
-/

universe u v

open CategoryTheory Limits MulOpposite
open scoped TensorProduct

namespace FoamCat.Webster

open KLR KLR.CupCap QuantumGroup
open StendhalTriple (onePos)
open TensorProductAlgebra (idem regularZero)
open RightGradedModuleCat.GradedBimodule (tmulHom rightAct rightAct_tmul balanced_ext)

variable {I : Type u} [Fintype I] [DecidableEq I] (C : CartanDatum I) (D : ℕ) (i : I)
  {k : Type v} [Field k] (Q : I → I → MvPolynomial (Fin 2) k)
  [Fact (IsParameterPolynomials C Q)]

section Cohomology

variable {l : ℕ} {ls : Fin l → I → ℕ} {ν : Multiset I}

omit [Fintype I] [DecidableEq I] in
/-- The cohomology of a complex without differentials is its pieces. -/
theorem isZero_cohomology_iff_of_d_eq_zero (K : Cplx C Q D ls ν)
    (hd : ∀ p q, K.obj.d p q = 0) (s : StendhalTriple ls ν) (p j : ℤ) :
    IsZero ((cohomology C Q D ls s p j).obj ((scaledQuasiIso C Q D ls ν).Q.obj K)) ↔
      IsZero ((piece C Q D ls s j).obj (K.obj.X p)) := by
  have h : ∀ q r, (((piece C Q D ls s j).mapHomologicalComplex (ComplexShape.up ℤ)).obj
      K.obj).d q r = 0 := fun q r => by
    show (piece C Q D ls s j).map (K.obj.d q r) = 0
    rw [hd, Functor.map_zero]
  exact (HomologicalComplex.exactAt_iff_isZero_homology _ p).symm.trans
    (ShortComplex.HomologyData.ofZeros _ (h _ _) (h _ _)).exact_iff

omit [Fintype I] [DecidableEq I] in
/-- A shift of a complex is the shifted complex. -/
theorem shift_obj_Q (K : Cplx C Q D ls ν) (a t : ℤ) :
    (shift C Q D ls ν a t).obj ((scaledQuasiIso C Q D ls ν).Q.obj K) =
      (scaledQuasiIso C Q D ls ν).Q.obj ((shiftComplex C Q D ls ν a t).obj K) :=
  rfl

end Cohomology

section Generic

variable {k : Type v} [Field k] {A B : Type u} [Ring A] [Algebra k A] [Ring B] [Algebra k B]
  {𝒜 : ℤ → Submodule k A} [GradedAlgebra 𝒜] {ℬ : ℤ → Submodule k B} [GradedAlgebra ℬ]
  (φ : A →ₐ[k] Aᵐᵒᵖ) (hφ : ∀ n, ∀ a ∈ 𝒜 n, unop (φ a) ∈ 𝒜 n)
  (ψ : B →ₐ[k] Bᵐᵒᵖ) (hψ : ∀ n, ∀ b ∈ ℬ n, unop (ψ b) ∈ ℬ n)

/-- The tensor product of a trivial module is trivial. -/
theorem subsingleton_bimoduleFunctor (P : RightGradedModuleCat.GradedBimodule 𝒜 ℬ ℤ)
    (M : GradedModuleCatB 𝒜) [Subsingleton M] :
    Subsingleton ((bimoduleFunctor φ hφ ψ hψ P).obj M) := by
  have : Subsingleton ((toRight φ hφ).obj M).carrier := inferInstanceAs (Subsingleton M)
  have h : ∀ z : (bimoduleFunctor φ hφ ψ hψ P).obj M, z = 0 := fun z =>
    DFunLike.congr_fun (balanced_ext (f := AddMonoidHom.id _) (g := 0) fun m p => by
      have hm : (m : M) = 0 := Subsingleton.elim _ 0
      show tmulHom (A := A) (M := ((toRight φ hφ).obj M : Type u)) m p = 0
      rw [show m = 0 from hm, map_zero, AddMonoidHom.zero_apply]) z
  exact ⟨fun x y => (h x).trans (h y).symm⟩

/-- An element of the bimodule of a left module gives a nonzero tensor with an element whose
scalar multiples are zero only for the scalar zero. -/
theorem tensorOf_ne_zero (P : RightGradedModuleCat.GradedBimodule 𝒜 ℬ ℤ)
    [Module.Finite k (RestrictScalars k A P.carrier)]
    (hA : Function.Surjective (algebraMap k A)) (M : GradedModuleCatB 𝒜) (m : M)
    (hm : ∀ r : k, algebraMap k A r • m = 0 → r = 0) (p : P.carrier) (hp : p ≠ 0) :
    tensorOf φ hφ ψ hψ P M m p ≠ 0 := fun h => by
  obtain ⟨_, ⟨b⟩⟩ := exists_basis_restrictScalars P
  refine hp ((b.forall_coord_eq_zero_iff (x := (p : RestrictScalars k A P.carrier))).1 fun a => ?_)
  refine hm _ ?_
  rw [← tensorFormMap_tensorOf φ hφ ψ hψ P hA (b.coord a) M m p, h, map_zero]

/-- An element of a left module read as a bimodule, fixed by `1 ⊗ b'` for the reflection `b'` of
`b`, gives a tensor fixed by `b`. -/
theorem smul_tensorOf_bimoduleOfLeft (N : GradedModuleCatB (Submodule.tensorGrading 𝒜 ℬ))
    (M : GradedModuleCatB 𝒜) (m : M) (b : B) (p : N)
    (hb : ((1 : A) ⊗ₜ[k] unop (ψ (unop (ψ b)))) • p = p) :
    b • tensorOf φ hφ ψ hψ (bimoduleOfLeft ψ hψ N) M m p =
      tensorOf φ hφ ψ hψ (bimoduleOfLeft ψ hψ N) M m p :=
  (rightAct_tmul (A := A) (P := (bimoduleOfLeft ψ hψ N).carrier) (ψ b)
    (asRight φ hφ M m) p).trans (congrArg (tensorOf φ hφ ψ hψ (bimoduleOfLeft ψ hψ N) M m) hb)

/-- The tensor of elements of degrees `a` and `b` has degree `a + b`. -/
theorem tensorOf_mem_deg (P : RightGradedModuleCat.GradedBimodule 𝒜 ℬ ℤ) (M : GradedModuleCatB 𝒜)
    {a b : ℤ} {m : M} (hm : m ∈ M.deg a) {p : P.carrier} (hp : p ∈ P.deg b) :
    tensorOf φ hφ ψ hψ P M m p ∈ ((bimoduleFunctor φ hφ ψ hψ P).obj M).deg (a + b) :=
  AddSubgroup.subset_closure ⟨a, b, asRight φ hφ M m, hm, p, hp, rfl, rfl⟩

/-- An element of degree `0` of a left module that is not zero and is fixed by `1 ⊗ b'`, for the
double reflection `b'` of `b`, gives one in its tensor product with a module with a free element. -/
theorem exists_tensor_fixed (N : GradedModuleCatB (Submodule.tensorGrading 𝒜 ℬ))
    [Module.Finite k (RestrictScalars k A (bimoduleOfLeft ψ hψ N).carrier)]
    (hA : Function.Surjective (algebraMap k A)) (M : GradedModuleCatB 𝒜) {m : M}
    (hm : ∀ r : k, algebraMap k A r • m = 0 → r = 0) (hm0 : m ∈ M.deg 0) (b : B) {p : N}
    (hb : ((1 : A) ⊗ₜ[k] unop (ψ (unop (ψ b)))) • p = p) (hp0 : p ∈ N.deg 0) (hp : p ≠ 0) :
    ∃ x ∈ ((bimoduleFunctor φ hφ ψ hψ (bimoduleOfLeft ψ hψ N)).obj M).deg 0,
      b • x = x ∧ x ≠ 0 := by
  refine ⟨tensorOf φ hφ ψ hψ (bimoduleOfLeft ψ hψ N) M m p, ?_,
    smul_tensorOf_bimoduleOfLeft φ hφ ψ hψ N M m b p hb,
    tensorOf_ne_zero φ hφ ψ hψ (bimoduleOfLeft ψ hψ N) hA M m hm p hp⟩
  have h := tensorOf_mem_deg φ hφ ψ hψ (bimoduleOfLeft ψ hψ N) M hm0
    (show (p : (bimoduleOfLeft ψ hψ N).carrier) ∈ (bimoduleOfLeft ψ hψ N).deg 0 from hp0)
  rwa [add_zero] at h

end Generic

/-- The arrangement below the cup with the strand between the two red ends. -/
noncomputable abbrev middleTriple : StendhalTriple (fundamentalEnds (I := I))
    ((0 : Multiset I) + capContent C [i] fundamentalEnds (0 : Fin 1)) :=
  onePos fundamentalEnds i 1

/-- The ground field, as a complex over the empty sequence. -/
noncomputable def emptyUnit (lamPlus : Fin 2 → I → ℕ) :
    Cplx C Q D (lamPlus ∘ gapSkip (0 : Fin 1)) (0 : Multiset I) :=
  ⟨_, scaledComplexes_unit C Q D (lamPlus ∘ gapSkip (0 : Fin 1))⟩

/-- The tensor product of the ground field with the bimodule of the cup with two fundamental
ends, with a shift. -/
noncomputable def fundamentalComplex (a t : ℤ) :
    Cplx C Q D (fundamentalEnds (I := I))
      ((0 : Multiset I) + capContent C [i] fundamentalEnds (0 : Fin 1)) :=
  haveI := finite_cupBimodule C D Q [i] (fundamentalEnds (I := I)) (0 : Fin 1) 0
  (shiftComplex C Q D fundamentalEnds _ a t).obj
    ((termwise (tensorWith (cupBimodule C Q D [i] fundamentalEnds (0 : Fin 1) 0))
      (isDegreeBounded_tensorWith C Q D _)).obj (emptyUnit C D Q fundamentalEnds))

omit [Fintype I] in
/-- Its differentials are zero. -/
theorem fundamentalComplex_d (a t : ℤ) (p q : ℤ) :
    (fundamentalComplex C D i Q a t).obj.d p q = 0 := by
  have := finite_cupBimodule C D Q [i] (fundamentalEnds (I := I)) (0 : Fin 1) 0
  show (gradingShift C Q D _ _ (-a)).map (t.negOnePow •
    (tensorWith (cupBimodule C Q D [i] fundamentalEnds (0 : Fin 1) 0)).map (0 : _ ⟶ _)) = 0
  rw [Functor.map_zero, smul_zero, Functor.map_zero]

omit [Fintype I] in
/-- Its terms are the tensor products of those of the ground field, shifted. -/
theorem fundamentalComplex_X (a t p : ℤ) :
    haveI := finite_cupBimodule C D Q [i] (fundamentalEnds (I := I)) (0 : Fin 1) 0
    (fundamentalComplex C D i Q a t).obj.X p =
      (gradingShift C Q D _ _ (-a)).obj
        ((tensorWith (cupBimodule C Q D [i] fundamentalEnds (0 : Fin 1) 0)).obj
          ((emptyUnit C D Q fundamentalEnds).obj.X (p + t))) :=
  rfl

omit [Fintype I] in
/-- The bimodule has an element of degree `0` between the two red strands that is not zero. -/
theorem exists_middle :
    ∃ p : coevaluationBimodule C Q D [i] (fundamentalEnds (I := I)) (0 : Fin 1) 0,
      p ∈ (coevaluationBimodule C Q D [i] (fundamentalEnds (I := I)) (0 : Fin 1) 0).deg 0 ∧
      ((1 : TensorProductAlgebra Q (fundamentalEnds (I := I) ∘ gapSkip (0 : Fin 1))
          (0 : Multiset I)) ⊗ₜ[k] idem Q fundamentalEnds (middleTriple C i)) • p = p ∧ p ≠ 0 := by
  let T := TensorProductAlgebra Q (fundamentalEnds (I := I) ∘ gapSkip (0 : Fin 1)) (0 : Multiset I)
    ⊗[k] TensorProductAlgebra Q (fundamentalEnds (I := I))
      ((0 : Multiset I) + capContent C [i] fundamentalEnds (0 : Fin 1))
  let z : T := (1 : TensorProductAlgebra Q (fundamentalEnds (I := I) ∘ gapSkip (0 : Fin 1))
    (0 : Multiset I)) ⊗ₜ[k] idem Q fundamentalEnds (middleTriple C i)
  let S : Submodule T T :=
    Submodule.span T (capKilled C Q D [i] fundamentalEnds (0 : Fin 1) 0 : Set T)
  let ε : TensorProductAlgebra Q (fundamentalEnds (I := I))
      ((0 : Multiset I) + capContent C [i] fundamentalEnds (0 : Fin 1)) →ₐ[k] T :=
    Algebra.TensorProduct.includeRight
  have hz : z * z = z := (map_mul ε _ _).symm.trans
    (congrArg ε (TensorProductAlgebra.idem_mul_idem Q _ (middleTriple C i)))
  refine ⟨S.mkQ z, ⟨z, ?_, rfl⟩, (S.mkQ.map_smul z z).symm.trans (congrArg S.mkQ hz),
    fun h => one_tmul_idem_notMem C D i Q ((Submodule.Quotient.mk_eq_zero S).1 h)⟩
  have hb : boxShift C [i] ((fundamentalEnds (I := I)) (Fin.castSucc (0 : Fin 1))) = 0 :=
    Nat.mul_zero (C.d i)
  show z ∈ (GradedModuleCatB.regular
    (capGrading C Q D [i] fundamentalEnds (0 : Fin 1) (0 : Multiset I))).deg (0 - -_)
  rw [hb, Nat.cast_zero, mul_zero, neg_zero, sub_zero]
  exact tmul_mem_sumGrading _ _ (TensorProductAlgebra.one_mem_grading Q _ _ _)
    (Submodule.mem_map_of_mem (StendhalAlgebra.idem_mem_grading Q _ _ _ _))

omit [Fintype I] in
/-- In internal degree `0` the tensor product of the ground field with the bimodule has an element
between the two red strands that is not zero. -/
theorem exists_tensor_middle :
    haveI := finite_cupBimodule C D Q [i] (fundamentalEnds (I := I)) (0 : Fin 1) 0
    ∃ x ∈ ((tensorWith (cupBimodule C Q D [i] fundamentalEnds (0 : Fin 1) 0)).obj
        (regularZero (form C D) (symmetrizer C D) Q
          (fundamentalEnds (I := I) ∘ gapSkip (0 : Fin 1)))).obj.deg 0,
      idem Q fundamentalEnds (middleTriple C i) • x = x ∧ x ≠ 0 := by
  have : Module.Finite k (RestrictScalars k (TensorProductAlgebra Q
      (fundamentalEnds (I := I) ∘ gapSkip (0 : Fin 1)) (0 : Multiset I))
      (bimoduleOfLeft (TensorProductAlgebra.flipHom Q fundamentalEnds) (unop_flipHom_mem C Q D)
        (coevaluationBimodule C Q D [i] fundamentalEnds (0 : Fin 1) 0)).carrier) :=
    finite_cupBimodule C D Q [i] (fundamentalEnds (I := I)) (0 : Fin 1) 0
  obtain ⟨p, hp0, hb, hp⟩ := exists_middle C D i Q
  refine exists_tensor_fixed (TensorProductAlgebra.flipHom Q _) (unop_flipHom_mem C Q D)
    (TensorProductAlgebra.flipHom Q _) (unop_flipHom_mem C Q D) _
    (surjective_algebraMap_empty Q _ _) _
    (m := (1 : TensorProductAlgebra Q (fundamentalEnds (I := I) ∘ gapSkip (0 : Fin 1))
      (0 : Multiset I))) (fun r hr => ?_) ?_ _ ?_ hp0 hp
  · refine (TensorProductAlgebra.algebraMap_zero_bijective Q
      (fundamentalEnds (I := I) ∘ gapSkip (0 : Fin 1))).1 ?_
    rw [map_zero, ← mul_one (algebraMap k (TensorProductAlgebra Q
      (fundamentalEnds (I := I) ∘ gapSkip (0 : Fin 1)) (0 : Multiset I)) r)]
    exact hr
  · exact TensorProductAlgebra.one_mem_grading Q _ (form C D) (symmetrizer C D)
  · refine (congrArg (fun b => ((1 : TensorProductAlgebra Q
      (fundamentalEnds (I := I) ∘ gapSkip (0 : Fin 1)) (0 : Multiset I)) ⊗ₜ[k] b) • p) ?_).trans hb
    exact TensorProductAlgebra.flip_flip Q _ _

omit [Fintype I] in
/-- The shifted tensor product has cohomology in homological degree `-t` and internal degree
`-a`, between the two red strands. -/
theorem not_isZero_cohomology_shift_fundamental (a t p : ℤ) (hp : p + t = 0) :
    ¬ IsZero ((cohomology C Q D fundamentalEnds
      (middleTriple C i) p (-a)).obj
      ((scaledQuasiIso C Q D _ _).Q.obj (fundamentalComplex C D i Q a t))) := by
  have := finite_cupBimodule C D Q [i] (fundamentalEnds (I := I)) (0 : Fin 1) 0
  rw [isZero_cohomology_iff_of_d_eq_zero C D Q _ (fundamentalComplex_d C D i Q a t),
    fundamentalComplex_X, show (emptyUnit C D Q (fundamentalEnds (I := I))).obj.X (p + t) =
      regularZero (form C D) (symmetrizer C D) Q (fundamentalEnds ∘ gapSkip (0 : Fin 1)) from
    if_pos hp, ModuleCat.isZero_iff_subsingleton]
  intro h
  obtain ⟨x, hx, hex, hx0⟩ := exists_tensor_middle C D i Q
  let N := (gradingShift C Q D _ _ (-a)).obj
    ((tensorWith (cupBimodule C Q D [i] fundamentalEnds (0 : Fin 1) 0)).obj
      (regularZero (form C D) (symmetrizer C D) Q (fundamentalEnds (I := I) ∘ gapSkip (0 : Fin 1))))
  refine hx0 (congrArg Subtype.val (h.elim
    (⟨x, ?_, hex⟩ : pieceSubspace C Q D fundamentalEnds (middleTriple C i) (-a) N)
    (0 : pieceSubspace C Q D fundamentalEnds (middleTriple C i) (-a) N)))
  show x ∈ ((tensorWith (cupBimodule C Q D [i] fundamentalEnds (0 : Fin 1) 0)).obj
      (regularZero (form C D) (symmetrizer C D) Q
        (fundamentalEnds (I := I) ∘ gapSkip (0 : Fin 1)))).obj.deg (-a - -a)
  rw [sub_self]
  exact hx

omit [Fintype I] in
/-- In the other homological degrees it has none. -/
theorem isZero_cohomology_shift_fundamental (a t p j : ℤ) (hp : p + t ≠ 0)
    (s : StendhalTriple (fundamentalEnds (I := I))
      ((0 : Multiset I) + capContent C [i] fundamentalEnds (0 : Fin 1))) :
    IsZero ((cohomology C Q D fundamentalEnds s p j).obj
      ((scaledQuasiIso C Q D _ _).Q.obj (fundamentalComplex C D i Q a t))) := by
  have := finite_cupBimodule C D Q [i] (fundamentalEnds (I := I)) (0 : Fin 1) 0
  rw [isZero_cohomology_iff_of_d_eq_zero C D Q _ (fundamentalComplex_d C D i Q a t),
    fundamentalComplex_X, ModuleCat.isZero_iff_subsingleton]
  have hM : Subsingleton ((emptyUnit C D Q (fundamentalEnds (I := I))).obj.X (p + t)).obj := by
    show Subsingleton (if p + t = 0 then regularZero (form C D) (symmetrizer C D) Q _
      else GradedModuleCatB.fdZero k _).obj
    rw [if_neg hp]
    exact ⟨fun _ _ => PUnit.ext _ _⟩
  have hT := subsingleton_bimoduleFunctor (TensorProductAlgebra.flipHom Q _)
    (unop_flipHom_mem C Q D) (TensorProductAlgebra.flipHom Q _) (unop_flipHom_mem C Q D)
    (cupBimodule C Q D [i] (fundamentalEnds (I := I)) (0 : Fin 1) 0)
    ((emptyUnit C D Q (fundamentalEnds (I := I))).obj.X (p + t)).obj
  exact ⟨fun x y => Subtype.ext (@Subsingleton.elim _ hT x.1 y.1)⟩

omit [Fintype I] in
/-- A derived tensor product with the bimodule, shifted, is computed termwise on the ground
field. -/
theorem nonempty_iso_shift_unitObj
    {K : ScaledDerivedCategory C Q D ((fundamentalEnds (I := I)) ∘ gapSkip (0 : Fin 1))
        (0 : Multiset I) ⥤ ScaledDerivedCategory C Q D fundamentalEnds
          ((0 : Multiset I) + capContent C [i] fundamentalEnds (0 : Fin 1))}
    (hK : IsDerivedTensor (cupBimodule C Q D [i] fundamentalEnds (0 : Fin 1) 0) K) (a t : ℤ) :
    Nonempty ((shift C Q D fundamentalEnds _ a t).obj
        (K.obj (unitObj C Q D _ (0 : Multiset I))) ≅
      (scaledQuasiIso C Q D _ _).Q.obj (fundamentalComplex C D i Q a t)) := by
  have := finite_cupBimodule C D Q [i] (fundamentalEnds (I := I)) (0 : Fin 1) 0
  have h : unitObj C Q D (fundamentalEnds (I := I) ∘ gapSkip (0 : Fin 1)) (0 : Multiset I) =
      (scaledQuasiIso C Q D _ _).Q.obj (emptyUnit C D Q fundamentalEnds) := by
    rw [unitObj, dif_pos rfl]
    rfl
  obtain ⟨e⟩ := nonempty_iso_termwise_of_isDerivedTensor
    (cupBimodule C Q D [i] fundamentalEnds (0 : Fin 1) 0) (surjective_algebraMap_empty Q _ _) hK
    (emptyUnit C D Q fundamentalEnds)
  exact ⟨(shift C Q D fundamentalEnds _ a t).mapIso (eqToIso (congrArg K.obj h) ≪≫ e) ≪≫
    eqToIso (shift_obj_Q C D Q _ a t)⟩

end FoamCat.Webster
