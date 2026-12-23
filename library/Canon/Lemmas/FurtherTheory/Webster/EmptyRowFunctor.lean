import Canon.Lemmas.FoamCategories.Webster.EmptyCup
import Canon.Lemmas.FoamCategories.Webster.FundamentalCupValue

/-!
# Functors below the empty row

Over the empty row of red strands every family of finite-dimensional bimodules gives a functor of
the shape of a cup: block by block the derived tensor product with the bimodule, with a shift, and
zero in the other blocks. Its value at the ground field is the bimodule, so it is not zero at an
arrangement that fixes a nonzero element.

## Main results

* `FurtherTheory.WebsterCups.exists_emptyRow_functor`: the functor.
* `FurtherTheory.WebsterCups.finrank_cohomology_emptyRow_ne_zero`: its value at the ground field.
-/

universe u v

open CategoryTheory Limits
open scoped TensorProduct

namespace FurtherTheory.WebsterCups

open FoamCat.Webster KLR KLR.CupCap QuantumGroup
open TensorProductAlgebra (idem regularZero)

variable {I : Type u} {C : CartanDatum I} {D : ℕ} {k : Type v} [Field k]
  {Q : I → I → MvPolynomial (Fin 2) k} [Fact (IsParameterPolynomials C Q)]
  {ls₀ : Fin 0 → I → ℕ} {n : ℕ} {ls : Fin n → I → ℕ} {ν : Multiset I}

/-- The cohomology of a complex without differentials is its pieces. -/
theorem finrank_cohomology_of_d_eq_zero {K : Cplx C Q D ls ν} (hK : ∀ p q, K.obj.d p q = 0)
    (s : StendhalTriple ls ν) (p j : ℤ) :
    Module.finrank k ((cohomology C Q D ls s p j).obj ((scaledQuasiIso C Q D ls ν).Q.obj K)) =
      Module.finrank k ((piece C Q D ls s j).obj (K.obj.X p)) := by
  have h : ∀ q r, (((piece C Q D ls s j).mapHomologicalComplex (ComplexShape.up ℤ)).obj
      K.obj).d q r = 0 := fun q r => by
    show (piece C Q D ls s j).map (K.obj.d q r) = 0
    rw [hK, Functor.map_zero]
  exact (ShortComplex.HomologyData.ofZeros _ (h _ _)
    (h _ _)).left.homologyIso.toLinearEquiv.finrank_eq

variable [DecidableEq I]

/-- A family of bimodules over the empty row gives a functor of the shape of a cup. -/
theorem exists_emptyRow_functor (c : Multiset I)
    (P : ∀ ν, RightGradedModuleCat.GradedBimodule (grading C Q D ls₀ ν) (grading C Q D ls (ν + c)) ℤ)
    (hP : ∀ ν, Module.Finite k
      (RestrictScalars k (TensorProductAlgebra Q ls₀ ν) (P ν).carrier)) (a t : ℤ) :
    ∃ Φ : Cat C Q D ls₀ ⥤ Cat C Q D ls,
      (∀ ν, ∃ K : ScaledDerivedCategory C Q D ls₀ ν ⥤ ScaledDerivedCategory C Q D ls (ν + c),
        IsDerivedTensor (P ν) K ∧
          Nonempty (Φ ⋙ Pi.eval _ (ν + c) ≅ Pi.eval _ ν ⋙ K ⋙ shift C Q D ls (ν + c) a t)) ∧
      ∀ μ, ¬c ≤ μ → ∀ X, IsZero ((Φ.obj X) μ) := by
  let K : ∀ ν, ScaledDerivedCategory C Q D ls₀ ν ⥤ ScaledDerivedCategory C Q D ls (ν + c) :=
    fun ν => haveI := hP ν
      scalarTensor (P ν) (surjective_algebraMap_empty Q ls₀ ν)
  let F : ∀ μ, Cat C Q D ls₀ ⥤ ScaledDerivedCategory C Q D ls μ := fun μ =>
    if h : c ≤ μ then
      (tsub_add_cancel_of_le h) ▸ (Pi.eval _ (μ - c) ⋙ K (μ - c) ⋙ shift C Q D ls _ a t)
    else (Functor.const _).obj (zeroObj C Q D ls μ)
  have hF : ∀ ν, F (ν + c) = Pi.eval _ ν ⋙ K ν ⋙ shift C Q D ls _ a t := fun ν => by
    have key : ∀ (ν' : Multiset I) (e : ν' + c = ν + c),
        e ▸ (Pi.eval _ ν' ⋙ K ν' ⋙ shift C Q D ls _ a t :
          Cat C Q D ls₀ ⥤ ScaledDerivedCategory C Q D ls (ν' + c)) =
          Pi.eval _ ν ⋙ K ν ⋙ shift C Q D ls _ a t := fun ν' e => by
      obtain rfl := add_right_cancel e
      rfl
    exact (dif_pos (Multiset.le_add_left _ _)).trans (key _ _)
  refine ⟨Functor.pi' F, fun ν => ⟨K ν, ?_, ⟨eqToIso (hF ν)⟩⟩, fun μ hμ X => ?_⟩
  · have := hP ν
    exact isDerivedTensor_scalarTensor _ _
  · show IsZero ((F μ).obj X)
    rw [show F μ = (Functor.const _).obj (zeroObj C Q D ls μ) from dif_neg hμ]
    exact isZero_zeroObj C Q D ls μ

/-- A nonzero element of degree `0` of the bimodule that an arrangement fixes gives cohomology of
the value at the ground field. -/
theorem finrank_cohomology_emptyRow_ne_zero {w : List I} {lamPlus : Fin 2 → I → ℕ}
    (N : GradedModuleCatB (capGrading C Q D w lamPlus (0 : Fin 1) (0 : Multiset I)))
    [Module.Finite k (RestrictScalars k
      (TensorProductAlgebra Q (lamPlus ∘ gapSkip (0 : Fin 1)) (0 : Multiset I))
      (bimoduleOfLeft (TensorProductAlgebra.flipHom Q lamPlus) (unop_flipHom_mem C Q D) N).carrier)]
    {K : ScaledDerivedCategory C Q D (lamPlus ∘ gapSkip (0 : Fin 1)) (0 : Multiset I) ⥤
      ScaledDerivedCategory C Q D lamPlus ((0 : Multiset I) + capContent C w lamPlus (0 : Fin 1))}
    (hK : IsDerivedTensor
      (bimoduleOfLeft (TensorProductAlgebra.flipHom Q lamPlus) (unop_flipHom_mem C Q D) N) K)
    (a t : ℤ) {s : StendhalTriple lamPlus
      ((0 : Multiset I) + capContent C w lamPlus (0 : Fin 1))} {p : N} (hp0 : p ∈ N.deg 0)
    (hp : ((1 : TensorProductAlgebra Q (lamPlus ∘ gapSkip (0 : Fin 1)) (0 : Multiset I)) ⊗ₜ[k]
      idem Q lamPlus s) • p = p) (hne : p ≠ 0) :
    Module.finrank k ((cohomology C Q D lamPlus s (-t) (-a)).obj
      ((shift C Q D lamPlus _ a t).obj (K.obj (unitObj C Q D _ (0 : Multiset I))))) ≠ 0 := by
  let P := bimoduleOfLeft (TensorProductAlgebra.flipHom Q lamPlus) (unop_flipHom_mem C Q D) N
  let L := emptyUnit C D Q lamPlus
  let L' : Cplx C Q D lamPlus _ := (shiftComplex C Q D lamPlus _ a t).obj
    ((termwise (tensorWith P) (isDegreeBounded_tensorWith C Q D _)).obj L)
  have hu : unitObj C Q D _ (0 : Multiset I) = (scaledQuasiIso C Q D _ _).Q.obj L := by
    rw [unitObj, dif_pos rfl]
    rfl
  obtain ⟨e⟩ := nonempty_iso_termwise_of_isDerivedTensor P (surjective_algebraMap_empty Q _ _) hK L
  have e' : (shift C Q D lamPlus _ a t).obj (K.obj (unitObj C Q D _ (0 : Multiset I))) ≅
      (scaledQuasiIso C Q D _ _).Q.obj L' :=
    (shift C Q D lamPlus _ a t).mapIso (eqToIso (congrArg K.obj hu) ≪≫ e) ≪≫
      eqToIso (shift_obj_Q C D Q _ a t)
  have hd : ∀ q r, L'.obj.d q r = 0 := fun q r => by
    show (gradingShift C Q D _ _ (-a)).map (t.negOnePow • (tensorWith P).map (0 : _ ⟶ _)) = 0
    rw [Functor.map_zero, smul_zero, Functor.map_zero]
  rw [((cohomology C Q D lamPlus s (-t) (-a)).mapIso e').toLinearEquiv.finrank_eq,
    finrank_cohomology_of_d_eq_zero hd, show L'.obj.X (-t) =
      (gradingShift C Q D _ _ (-a)).obj ((tensorWith P).obj (L.obj.X (-t + t))) from rfl,
    show L.obj.X (-t + t) = regularZero (form C D) (symmetrizer C D) Q _ from
      if_pos (neg_add_cancel t)]
  obtain ⟨x, hx, hex, hx0⟩ := exists_tensor_fixed (TensorProductAlgebra.flipHom Q _)
    (unop_flipHom_mem C Q D) (TensorProductAlgebra.flipHom Q lamPlus) (unop_flipHom_mem C Q D) N
    (surjective_algebraMap_empty Q _ _)
    (regularZero (form C D) (symmetrizer C D) Q (lamPlus ∘ gapSkip (0 : Fin 1))).obj
    (m := (1 : TensorProductAlgebra Q (lamPlus ∘ gapSkip (0 : Fin 1)) (0 : Multiset I)))
    (fun r hr => by
      refine (TensorProductAlgebra.algebraMap_zero_bijective Q
        (lamPlus ∘ gapSkip (0 : Fin 1))).1 ?_
      rw [map_zero, ← mul_one (algebraMap k (TensorProductAlgebra Q
        (lamPlus ∘ gapSkip (0 : Fin 1)) (0 : Multiset I)) r)]
      exact hr)
    (TensorProductAlgebra.one_mem_grading Q _ (form C D) (symmetrizer C D)) (idem Q lamPlus s)
    ((congrArg (fun b => ((1 : TensorProductAlgebra Q (lamPlus ∘ gapSkip (0 : Fin 1))
      (0 : Multiset I)) ⊗ₜ[k] b) • p) (TensorProductAlgebra.flip_flip Q _ _)).trans hp) hp0 hne
  let M := (gradingShift C Q D _ _ (-a)).obj ((tensorWith P).obj (regularZero (form C D)
    (symmetrizer C D) Q (lamPlus ∘ gapSkip (0 : Fin 1))))
  have hM : Module.Finite k ((toVector C Q D lamPlus).obj M) := M.property
  have hx' : x ∈ pieceSubspace C Q D lamPlus s (-a) M := by
    refine ⟨?_, hex⟩
    show x ∈ ((tensorWith P).obj (regularZero (form C D) (symmetrizer C D) Q
      (lamPlus ∘ gapSkip (0 : Fin 1)))).obj.deg (-a - -a)
    rw [sub_self]
    exact hx
  exact fun h => hx0 ((Submodule.eq_bot_iff _).1 (Submodule.finrank_eq_zero.1 h) x hx')

end FurtherTheory.WebsterCups
