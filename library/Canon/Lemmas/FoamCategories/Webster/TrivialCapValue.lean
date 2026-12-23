import Canon.Lemmas.FoamCategories.Webster.FundamentalCupValue
import Canon.Lemmas.FoamCategories.Webster.TrivialCap

/-!
# The evaluation of the ground field for the trivial colour

The tensor product of the ground field with the bimodule of the cap of the trivial colour is not
zero: it has cohomology in homological and internal degree `0` and none in the other homological
degrees. With a shift `(a)[t]` the homological degree is `-t`.

## Main results

* `FoamCat.Webster.not_isZero_cohomology_trivialTensor`,
  `FoamCat.Webster.isZero_cohomology_trivialTensor`: its cohomology.
* `FoamCat.Webster.nonempty_iso_trivialUnit`: it computes the derived tensor products.
-/

universe u v

open CategoryTheory Limits MulOpposite
open scoped TensorProduct

namespace FoamCat.Webster

open KLR KLR.CupCap QuantumGroup
open TensorProductAlgebra (idem regularZero)

section Generic

variable {k : Type v} [Field k] {A B : Type u} [Ring A] [Algebra k A] [Ring B] [Algebra k B]
  {𝒜 : ℤ → Submodule k A} [GradedAlgebra 𝒜] {ℬ : ℤ → Submodule k B} [GradedAlgebra ℬ]
  (φ : A →ₐ[k] Aᵐᵒᵖ) (hφ : ∀ n, ∀ a ∈ 𝒜 n, unop (φ a) ∈ 𝒜 n)
  (ψ : B →ₐ[k] Bᵐᵒᵖ) (hψ : ∀ n, ∀ b ∈ ℬ n, unop (ψ b) ∈ ℬ n)

/-- An element of degree `0` of a left module that is not zero gives one in the tensor product
with the module read as a bimodule with the sides exchanged, for a module with a free element. -/
theorem exists_tensor_swap (N : GradedModuleCatB (Submodule.tensorGrading 𝒜 ℬ))
    [Module.Finite k (RestrictScalars k B (bimoduleOfLeftSwap φ hφ N).carrier)]
    (hB : Function.Surjective (algebraMap k B)) (M : GradedModuleCatB ℬ) {m : M}
    (hm : ∀ r : k, algebraMap k B r • m = 0 → r = 0) (hm0 : m ∈ M.deg 0) {p : N}
    (hp0 : p ∈ N.deg 0) (hp : p ≠ 0) :
    ∃ x ∈ ((bimoduleFunctor ψ hψ φ hφ (bimoduleOfLeftSwap φ hφ N)).obj M).deg 0, x ≠ 0 := by
  let c : B ⊗[k] A ≃ₐ[k] A ⊗[k] B := Algebra.TensorProduct.comm k B A
  let N' := GradedModuleCatB.restrictObj c.toAlgHom.toRingHom.toNonUnitalRingHom
    (fun _ _ ha => Submodule.comm_mem_tensorGrading ha) N
  let q : N' := ⟨p, by
    show c 1 • p = p
    rw [map_one, one_smul]⟩
  have : Module.Finite k (RestrictScalars k B (bimoduleOfLeft φ hφ N').carrier) :=
    ‹Module.Finite k (RestrictScalars k B (bimoduleOfLeftSwap φ hφ N).carrier)›
  obtain ⟨x, hx, -, hx0⟩ := exists_tensor_fixed ψ hψ φ hφ N' hB M hm hm0 (1 : A) (p := q)
    (by rw [map_one, unop_one, map_one, unop_one, ← Algebra.TensorProduct.one_def, one_smul])
    hp0 fun h => hp (congrArg Subtype.val h)
  exact ⟨x, hx, hx0⟩

end Generic

variable {I : Type u} [Fintype I] [DecidableEq I] (C : CartanDatum I) (D : ℕ) (i : I)
  {k : Type v} [Field k] (Q : I → I → MvPolynomial (Fin 2) k)
  [Fact (IsParameterPolynomials C Q)]

/-- The ground field, as a complex over the two ends of the trivial colour. -/
noncomputable def trivialUnit :
    Cplx C Q D (trivialEnds (I := I))
      ((0 : Multiset I) + capContent C [i] trivialEnds (0 : Fin 1)) :=
  ⟨_, scaledComplexes_unit C Q D (trivialEnds (I := I))⟩

/-- The tensor product of the ground field with the bimodule of the cap of the trivial colour. -/
noncomputable def trivialTensor :
    Cplx C Q D (trivialEnds (I := I) ∘ gapSkip (0 : Fin 1)) (0 : Multiset I) :=
  haveI := finite_capBimodule C D Q [i] (trivialEnds (I := I)) (0 : Fin 1) 0
  (termwise (tensorWith (capBimodule C Q D [i] trivialEnds (0 : Fin 1) 0))
    (isDegreeBounded_tensorWith C Q D _)).obj (trivialUnit C D i Q)

omit [Fintype I] in
/-- Its differentials are zero. -/
theorem trivialTensor_d (p q : ℤ) : (trivialTensor C D i Q).obj.d p q = 0 := by
  have := finite_capBimodule C D Q [i] (trivialEnds (I := I)) (0 : Fin 1) 0
  show (tensorWith (capBimodule C Q D [i] trivialEnds (0 : Fin 1) 0)).map (0 : _ ⟶ _) = 0
  rw [Functor.map_zero]

omit [Fintype I] in
/-- Away from degree `0` its terms are trivial. -/
theorem subsingleton_trivialTensor_X {p : ℤ} (hp : p ≠ 0) :
    Subsingleton ((trivialTensor C D i Q).obj.X p).obj := by
  have hM : Subsingleton ((trivialUnit C D i Q).obj.X p).obj := by
    show Subsingleton (if p = 0 then regularZero (form C D) (symmetrizer C D) Q _
      else GradedModuleCatB.fdZero k _).obj
    rw [if_neg hp]
    exact ⟨fun _ _ => PUnit.ext _ _⟩
  exact subsingleton_bimoduleFunctor (TensorProductAlgebra.flipHom Q _)
    (unop_flipHom_mem C Q D) (TensorProductAlgebra.flipHom Q _) (unop_flipHom_mem C Q D)
    (capBimodule C Q D [i] (trivialEnds (I := I)) (0 : Fin 1) 0)
    ((trivialUnit C D i Q).obj.X p).obj

omit [Fintype I] in
/-- The generator of the bimodule is not killed. -/
theorem one_notMem_capKilled :
    let T := TensorProductAlgebra Q (trivialEnds (I := I) ∘ gapSkip (0 : Fin 1))
        (0 : Multiset I) ⊗[k] TensorProductAlgebra Q (trivialEnds (I := I))
        ((0 : Multiset I) + capContent C [i] trivialEnds (0 : Fin 1))
    (1 : T) ∉ Submodule.span T (capKilled C Q D [i] trivialEnds (0 : Fin 1) 0 : Set T) := by
  intro T h
  let χ : T →ₐ[k] k := Algebra.TensorProduct.lift
    (AlgEquiv.ofBijective (Algebra.ofId k _) (TensorProductAlgebra.algebraMap_zero_bijective Q
      (trivialEnds (I := I) ∘ gapSkip (0 : Fin 1)))).symm.toAlgHom
    (AlgEquiv.ofBijective (Algebra.ofId k _) (TensorProductAlgebra.algebraMap_zero_bijective Q
      (trivialEnds (I := I)))).symm.toAlgHom fun _ _ => Commute.all _ _
  have key : ∀ z ∈ Submodule.span T
      (capKilled C Q D [i] trivialEnds (0 : Fin 1) 0 : Set T), z = 0 := fun z hz => by
    induction hz using Submodule.span_induction with
    | mem z hz => exact capKilled_trivialEnds C D Q i z hz
    | zero => rfl
    | add a b _ _ ha hb => rw [ha, hb, add_zero]
    | smul r a _ ha => rw [ha, smul_zero]
  have h1 := key _ h
  exact one_ne_zero ((map_one χ).symm.trans ((congrArg χ h1).trans (map_zero χ)))

omit [Fintype I] in
/-- In internal degree `0` the tensor product of the ground field with the bimodule is not
zero. -/
theorem exists_tensor_trivial :
    haveI := finite_capBimodule C D Q [i] (trivialEnds (I := I)) (0 : Fin 1) 0
    ∃ x ∈ ((tensorWith (capBimodule C Q D [i] trivialEnds (0 : Fin 1) 0)).obj
        (regularZero (form C D) (symmetrizer C D) Q (trivialEnds (I := I)))).obj.deg 0,
      x ≠ 0 := by
  have : Module.Finite k (RestrictScalars k (TensorProductAlgebra Q (trivialEnds (I := I))
        ((0 : Multiset I) + capContent C [i] trivialEnds (0 : Fin 1)))
      (bimoduleOfLeftSwap (TensorProductAlgebra.flipHom Q (trivialEnds (I := I) ∘ gapSkip 0))
        (unop_flipHom_mem C Q D)
        (coevaluationBimodule C Q D [i] trivialEnds (0 : Fin 1) 0)).carrier) :=
    finite_capBimodule C D Q [i] (trivialEnds (I := I)) (0 : Fin 1) 0
  let T := TensorProductAlgebra Q (trivialEnds (I := I) ∘ gapSkip (0 : Fin 1)) (0 : Multiset I)
    ⊗[k] TensorProductAlgebra Q (trivialEnds (I := I))
      ((0 : Multiset I) + capContent C [i] trivialEnds (0 : Fin 1))
  let S : Submodule T T := Submodule.span T (capKilled C Q D [i] trivialEnds (0 : Fin 1) 0 : Set T)
  refine exists_tensor_swap (TensorProductAlgebra.flipHom Q _) (unop_flipHom_mem C Q D)
    (TensorProductAlgebra.flipHom Q _) (unop_flipHom_mem C Q D)
    (coevaluationBimodule C Q D [i] (trivialEnds (I := I)) (0 : Fin 1) 0)
    (TensorProductAlgebra.algebraMap_zero_bijective Q (trivialEnds (I := I))).2 _
    (m := (1 : TensorProductAlgebra Q (trivialEnds (I := I)) (0 : Multiset I)))
    (fun r hr => (TensorProductAlgebra.algebraMap_zero_bijective Q
      (trivialEnds (I := I))).1 (((mul_one _).symm.trans hr).trans (map_zero _).symm))
    (TensorProductAlgebra.one_mem_grading Q _ (form C D) (symmetrizer C D))
    (p := S.mkQ 1) ?_ fun h => one_notMem_capKilled C D i Q ((Submodule.Quotient.mk_eq_zero S).1 h)
  have hb : boxShift C [i] ((trivialEnds (I := I)) (Fin.castSucc (0 : Fin 1))) = 0 :=
    Nat.mul_zero (C.d i)
  refine ⟨(1 : T), ?_, rfl⟩
  show (1 : T) ∈ (GradedModuleCatB.regular
    (capGrading C Q D [i] trivialEnds (0 : Fin 1) (0 : Multiset I))).deg (0 - -_)
  rw [hb, Nat.cast_zero, mul_zero, neg_zero, sub_zero]
  exact tmul_mem_sumGrading _ _ (TensorProductAlgebra.one_mem_grading Q _ _ _)
    (TensorProductAlgebra.one_mem_grading Q _ _ _)

omit [Fintype I] in
/-- The tensor product has cohomology in homological and internal degree `0`. -/
theorem not_isZero_cohomology_trivialTensor
    (s : StendhalTriple (trivialEnds (I := I) ∘ gapSkip (0 : Fin 1)) (0 : Multiset I)) :
    ¬ IsZero ((cohomology C Q D _ s 0 0).obj
      ((scaledQuasiIso C Q D _ _).Q.obj (trivialTensor C D i Q))) := by
  have := finite_capBimodule C D Q [i] (trivialEnds (I := I)) (0 : Fin 1) 0
  rw [isZero_cohomology_iff_of_d_eq_zero C D Q _ (trivialTensor_d C D i Q),
    ModuleCat.isZero_iff_subsingleton]
  intro h
  obtain ⟨x, hx, hx0⟩ := exists_tensor_trivial C D i Q
  let N := (tensorWith (capBimodule C Q D [i] trivialEnds (0 : Fin 1) 0)).obj
    (regularZero (form C D) (symmetrizer C D) Q (trivialEnds (I := I)))
  have hs : idem Q _ s • (x : N.obj) = x := by rw [idem_eq_one, one_smul]
  exact hx0 (congrArg Subtype.val (h.elim
    (⟨x, hx, hs⟩ : pieceSubspace C Q D _ s 0 N) (0 : pieceSubspace C Q D _ s 0 N)))

omit [Fintype I] in
/-- In the other homological degrees it has none. -/
theorem isZero_cohomology_trivialTensor {p : ℤ} (hp : p ≠ 0) (j : ℤ)
    (s : StendhalTriple (trivialEnds (I := I) ∘ gapSkip (0 : Fin 1)) (0 : Multiset I)) :
    IsZero ((cohomology C Q D _ s p j).obj
      ((scaledQuasiIso C Q D _ _).Q.obj (trivialTensor C D i Q))) := by
  rw [isZero_cohomology_iff_of_d_eq_zero C D Q _ (trivialTensor_d C D i Q),
    ModuleCat.isZero_iff_subsingleton]
  exact ⟨fun x y => Subtype.ext ((subsingleton_trivialTensor_X C D i Q hp).elim x.1 y.1)⟩

omit [Fintype I] in
/-- Shifted by `(a)[t]` it has cohomology in homological degree `-t` only. -/
theorem isZero_cohomology_shift_trivialTensor (a t : ℤ) {p : ℤ} (hp : p + t ≠ 0) (j : ℤ)
    (s : StendhalTriple (trivialEnds (I := I) ∘ gapSkip (0 : Fin 1)) (0 : Multiset I)) :
    IsZero ((cohomology C Q D _ s p j).obj
      ((shift C Q D _ _ a t).obj ((scaledQuasiIso C Q D _ _).Q.obj (trivialTensor C D i Q)))) := by
  rw [shift_obj_Q, isZero_cohomology_iff_of_d_eq_zero C D Q _ (fun q r => ?_),
    ModuleCat.isZero_iff_subsingleton]
  · exact ⟨fun x y => Subtype.ext ((subsingleton_trivialTensor_X C D i Q hp).elim x.1 y.1)⟩
  · show (gradingShift C Q D _ _ (-a)).map (t.negOnePow •
      (trivialTensor C D i Q).obj.d (q + t) (r + t)) = 0
    rw [trivialTensor_d, smul_zero, Functor.map_zero]

omit [Fintype I] in
/-- Every derived tensor product with the bimodule takes the ground field to it. -/
theorem nonempty_iso_trivialUnit
    {K : ScaledDerivedCategory C Q D (trivialEnds (I := I))
        ((0 : Multiset I) + capContent C [i] trivialEnds (0 : Fin 1)) ⥤
      ScaledDerivedCategory C Q D (trivialEnds (I := I) ∘ gapSkip (0 : Fin 1)) (0 : Multiset I)}
    (hK : IsDerivedTensor (capBimodule C Q D [i] trivialEnds (0 : Fin 1) 0) K) :
    Nonempty (K.obj (unitObj C Q D (trivialEnds (I := I))
        ((0 : Multiset I) + capContent C [i] trivialEnds (0 : Fin 1))) ≅
      (scaledQuasiIso C Q D _ _).Q.obj (trivialTensor C D i Q)) := by
  have := finite_capBimodule C D Q [i] (trivialEnds (I := I)) (0 : Fin 1) 0
  have h : unitObj C Q D (trivialEnds (I := I))
      ((0 : Multiset I) + capContent C [i] trivialEnds (0 : Fin 1)) =
      (scaledQuasiIso C Q D _ _).Q.obj (trivialUnit C D i Q) := by
    rw [unitObj, dif_pos (show (0 : Multiset I) + capContent C [i] trivialEnds (0 : Fin 1) = 0
      from rfl)]
    rfl
  obtain ⟨e⟩ := nonempty_iso_termwise_of_isDerivedTensor
    (capBimodule C Q D [i] trivialEnds (0 : Fin 1) 0)
    (TensorProductAlgebra.algebraMap_zero_bijective Q (trivialEnds (I := I))).2 hK
    (trivialUnit C D i Q)
  exact ⟨eqToIso (congrArg K.obj h) ≪≫ e⟩

end FoamCat.Webster
