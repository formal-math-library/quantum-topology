import Canon.FoamCategories.Webster.Cups
import Canon.Lemmas.FoamCategories.Webster.FundamentalCupValue

/-!
# The value of any cup on the ground field

For any word and any row, a cup sends the ground field of the block without black strands to a
tensor product that needs no resolution. It lives in homological degree `2ρ^∨(μ)` alone; if the
generator of the coevaluation is not killed, it is nonzero there in internal degree `-D(2⟨μ, ρ⟩ + b)`, for `b` the degree shift
of the box of `L_μ`.

## Main results

* `KhovanovStudies.WebsterCupValue.isZero_cohomology_isCup`: the other homological degrees vanish.
* `KhovanovStudies.WebsterCupValue.exists_not_isZero_cohomology_isCup`: the nonzero one.
-/

universe u v

open CategoryTheory Limits MulOpposite
open scoped TensorProduct

namespace KhovanovStudies.WebsterCupValue

open FoamCat.Webster KLR KLR.CupCap QuantumGroup
open TensorProductAlgebra (idem regularZero)

section Generic

variable {k : Type v} [Field k] {A B : Type u} [Ring A] [Algebra k A] [Ring B] [Algebra k B]
  {𝒜 : ℤ → Submodule k A} [GradedAlgebra 𝒜] {ℬ : ℤ → Submodule k B} [GradedAlgebra ℬ]
  (φ : A →ₐ[k] Aᵐᵒᵖ) (hφ : ∀ n, ∀ a ∈ 𝒜 n, unop (φ a) ∈ 𝒜 n)
  (ψ : B →ₐ[k] Bᵐᵒᵖ) (hψ : ∀ n, ∀ b ∈ ℬ n, unop (ψ b) ∈ ℬ n)

/-- An element of degree `d` of a left module that is not zero and is fixed by `1 ⊗ b'`, for the
double reflection `b'` of `b`, gives one in degree `d` of its tensor product with a module with a
free element of degree `0`. -/
theorem exists_tensor_fixed_deg (N : GradedModuleCatB (Submodule.tensorGrading 𝒜 ℬ))
    [Module.Finite k (RestrictScalars k A (bimoduleOfLeft ψ hψ N).carrier)]
    (hA : Function.Surjective (algebraMap k A)) (M : GradedModuleCatB 𝒜) {m : M}
    (hm : ∀ r : k, algebraMap k A r • m = 0 → r = 0) (hm0 : m ∈ M.deg 0) (b : B) {p : N} {d : ℤ}
    (hb : ((1 : A) ⊗ₜ[k] unop (ψ (unop (ψ b)))) • p = p) (hpd : p ∈ N.deg d) (hp : p ≠ 0) :
    ∃ x ∈ ((bimoduleFunctor φ hφ ψ hψ (bimoduleOfLeft ψ hψ N)).obj M).deg d,
      b • x = x ∧ x ≠ 0 := by
  refine ⟨tensorOf φ hφ ψ hψ (bimoduleOfLeft ψ hψ N) M m p, ?_,
    smul_tensorOf_bimoduleOfLeft φ hφ ψ hψ N M m b p hb,
    tensorOf_ne_zero φ hφ ψ hψ (bimoduleOfLeft ψ hψ N) hA M m hm p hp⟩
  have h := tensorOf_mem_deg φ hφ ψ hψ (bimoduleOfLeft ψ hψ N) M hm0
    (show (p : (bimoduleOfLeft ψ hψ N).carrier) ∈ (bimoduleOfLeft ψ hψ N).deg d from hpd)
  rwa [zero_add] at h

end Generic

variable {I : Type u} [Fintype I] [DecidableEq I] (C : CartanDatum I) (D : ℕ) (w : List I)
  {k : Type v} [Field k] (Q : I → I → MvPolynomial (Fin 2) k)
  [Fact (IsParameterPolynomials C Q)] {l : ℕ} (lamPlus : Fin (l + 2) → I → ℕ)
  {j : Fin (l + 1)}

/-- The ground field, as a complex over a row without black strands. -/
noncomputable def rowUnit (j : Fin (l + 1)) :
    Cplx C Q D (lamPlus ∘ gapSkip j) (0 : Multiset I) :=
  ⟨_, scaledComplexes_unit C Q D (lamPlus ∘ gapSkip j)⟩

/-- The tensor product of the ground field with the bimodule of a cup, with a shift. -/
noncomputable def cupComplex (j : Fin (l + 1)) (a t : ℤ) :
    Cplx C Q D lamPlus ((0 : Multiset I) + capContent C w lamPlus j) :=
  haveI := finite_cupBimodule C D Q w lamPlus j 0
  (shiftComplex C Q D lamPlus _ a t).obj
    ((termwise (tensorWith (cupBimodule C Q D w lamPlus j 0))
      (isDegreeBounded_tensorWith C Q D _)).obj (rowUnit C D Q lamPlus j))

omit [Fintype I] in
/-- Its differentials are zero. -/
theorem cupComplex_d (a t p q : ℤ) : (cupComplex C D w Q lamPlus j a t).obj.d p q = 0 := by
  have := finite_cupBimodule C D Q w lamPlus j 0
  show (gradingShift C Q D _ _ (-a)).map (t.negOnePow •
    (tensorWith (cupBimodule C Q D w lamPlus j 0)).map (0 : _ ⟶ _)) = 0
  rw [Functor.map_zero, smul_zero, Functor.map_zero]

omit [Fintype I] in
/-- Its terms are the tensor products of those of the ground field, shifted. -/
theorem cupComplex_X (a t p : ℤ) :
    haveI := finite_cupBimodule C D Q w lamPlus j 0
    (cupComplex C D w Q lamPlus j a t).obj.X p =
      (gradingShift C Q D _ _ (-a)).obj
        ((tensorWith (cupBimodule C Q D w lamPlus j 0)).obj
          ((rowUnit C D Q lamPlus j).obj.X (p + t))) :=
  rfl

omit [Fintype I] in
/-- A derived tensor product with the bimodule, shifted, is computed termwise on the ground
field. -/
theorem nonempty_iso_shift_unit
    {K : ScaledDerivedCategory C Q D (lamPlus ∘ gapSkip j) (0 : Multiset I) ⥤
      ScaledDerivedCategory C Q D lamPlus
        ((0 : Multiset I) + capContent C w lamPlus j)}
    (hK : IsDerivedTensor (cupBimodule C Q D w lamPlus j 0) K) (a t : ℤ) :
    Nonempty ((shift C Q D lamPlus _ a t).obj (K.obj (unitObj C Q D _ (0 : Multiset I))) ≅
      (scaledQuasiIso C Q D _ _).Q.obj (cupComplex C D w Q lamPlus j a t)) := by
  have := finite_cupBimodule C D Q w lamPlus j 0
  have hu : unitObj C Q D (lamPlus ∘ gapSkip j) (0 : Multiset I) =
      (scaledQuasiIso C Q D _ _).Q.obj (rowUnit C D Q lamPlus j) := by
    rw [unitObj, dif_pos rfl]
    rfl
  obtain ⟨e⟩ := nonempty_iso_termwise_of_isDerivedTensor
    (cupBimodule C Q D w lamPlus j 0) ((TensorProductAlgebra.algebraMap_zero_bijective Q _).2) hK
    (rowUnit C D Q lamPlus j)
  exact ⟨(shift C Q D lamPlus _ a t).mapIso (eqToIso (congrArg K.obj hu) ≪≫ e) ≪≫
    eqToIso (shift_obj_Q C D Q _ a t)⟩

omit [Fintype I] in
/-- The value of a cup on the ground field is the shifted tensor product. -/
theorem nonempty_iso_isCup {Φ : Cat C Q D (lamPlus ∘ gapSkip j) ⥤ Cat C Q D lamPlus}
    (h : IsCup C D Q w lamPlus j Φ) :
    Nonempty ((Φ.obj (unitObj C Q D _))
        ((0 : Multiset I) + capContent C w lamPlus j) ≅
      (scaledQuasiIso C Q D _ _).Q.obj (cupComplex C D w Q lamPlus j
        (D * twoRho C w (lamPlus j.castSucc))
        (-(twoRhoCheck C w (lamPlus j.castSucc) : ℤ)))) := by
  obtain ⟨K, hK, ⟨e⟩⟩ := h.1 0
  obtain ⟨f⟩ := nonempty_iso_shift_unit C D w Q lamPlus hK
    (D * twoRho C w (lamPlus j.castSucc))
    (-(twoRhoCheck C w (lamPlus j.castSucc) : ℤ))
  exact ⟨e.app (unitObj C Q D _) ≪≫ f⟩

omit [Fintype I] in
/-- The image of the ground field under a cup has no cohomology outside homological degree
`2ρ^∨(μ)`. -/
theorem isZero_cohomology_isCup
    {Φ : Cat C Q D (lamPlus ∘ gapSkip j) ⥤ Cat C Q D lamPlus}
    (h : IsCup C D Q w lamPlus j Φ) {p : ℤ}
    (hp : p ≠ (twoRhoCheck C w (lamPlus j.castSucc) : ℤ)) (n : ℤ)
    (s : StendhalTriple lamPlus ((0 : Multiset I) + capContent C w lamPlus j)) :
    IsZero ((cohomology C Q D lamPlus s p n).obj ((Φ.obj (unitObj C Q D _))
      ((0 : Multiset I) + capContent C w lamPlus j))) := by
  obtain ⟨g⟩ := nonempty_iso_isCup C D w Q lamPlus h
  refine IsZero.of_iso ?_ ((cohomology C Q D lamPlus s p n).mapIso g)
  have := finite_cupBimodule C D Q w lamPlus j 0
  rw [isZero_cohomology_iff_of_d_eq_zero C D Q _ (cupComplex_d C D w Q lamPlus _ _),
    cupComplex_X, ModuleCat.isZero_iff_subsingleton]
  have hM : Subsingleton ((rowUnit C D Q lamPlus j).obj.X
      (p + -(twoRhoCheck C w (lamPlus j.castSucc) : ℤ))).obj := by
    show Subsingleton (if p + _ = 0 then regularZero (form C D) (symmetrizer C D) Q _
      else GradedModuleCatB.fdZero k _).obj
    rw [if_neg (by omega)]
    exact ⟨fun _ _ => PUnit.ext _ _⟩
  have hT := subsingleton_bimoduleFunctor (TensorProductAlgebra.flipHom Q _)
    (unop_flipHom_mem C Q D) (TensorProductAlgebra.flipHom Q _) (unop_flipHom_mem C Q D)
    (cupBimodule C Q D w lamPlus j 0)
    ((rowUnit C D Q lamPlus j).obj.X
      (p + -(twoRhoCheck C w (lamPlus j.castSucc) : ℤ))).obj
  exact ⟨fun x y => Subtype.ext (@Subsingleton.elim _ hT x.1 y.1)⟩

/-- The algebra over which the generator of the coevaluation below the empty sequence spans. -/
abbrev CapAlgebra (j : Fin (l + 1)) : Type max u v :=
  TensorProductAlgebra Q (lamPlus ∘ gapSkip j) (0 : Multiset I) ⊗[k]
    TensorProductAlgebra Q lamPlus ((0 : Multiset I) + capContent C w lamPlus j)

omit [Fintype I] in
/-- An arrangement in which the generator is not killed gives a fixed element of degree
`-D b`. -/
theorem exists_fixed (s : StendhalTriple lamPlus
      ((0 : Multiset I) + capContent C w lamPlus j))
    (hs : ((1 : TensorProductAlgebra Q (lamPlus ∘ gapSkip j) (0 : Multiset I)) ⊗ₜ[k]
      idem Q lamPlus s : CapAlgebra C w Q lamPlus j) ∉
      Submodule.span (CapAlgebra C w Q lamPlus j)
        (capKilled C Q D w lamPlus j 0 : Set (CapAlgebra C w Q lamPlus j))) :
    ∃ p : coevaluationBimodule C Q D w lamPlus j 0,
      p ∈ (coevaluationBimodule C Q D w lamPlus j 0).deg
        (-(D * boxShift C w (lamPlus j.castSucc) : ℤ)) ∧
      ((1 : TensorProductAlgebra Q (lamPlus ∘ gapSkip j) (0 : Multiset I)) ⊗ₜ[k]
        idem Q lamPlus s) • p = p ∧ p ≠ 0 := by
  let T := CapAlgebra C w Q lamPlus j
  let z : T := (1 : TensorProductAlgebra Q (lamPlus ∘ gapSkip j) (0 : Multiset I)) ⊗ₜ[k]
    idem Q lamPlus s
  let S : Submodule T T := Submodule.span T (capKilled C Q D w lamPlus j 0 : Set T)
  let ε : TensorProductAlgebra Q lamPlus ((0 : Multiset I) + capContent C w lamPlus j)
      →ₐ[k] T := Algebra.TensorProduct.includeRight
  have hzz : z * z = z :=
    (map_mul ε _ _).symm.trans (congrArg ε (TensorProductAlgebra.idem_mul_idem Q _ s))
  refine ⟨S.mkQ z, ⟨z, ?_, rfl⟩, (S.mkQ.map_smul z z).symm.trans (congrArg S.mkQ hzz),
    fun e => hs ((Submodule.Quotient.mk_eq_zero S).1 e)⟩
  show z ∈ (GradedModuleCatB.regular
    (capGrading C Q D w lamPlus j (0 : Multiset I))).deg (-_ - -_)
  rw [sub_self]
  exact tmul_mem_sumGrading _ _ (TensorProductAlgebra.one_mem_grading Q _ _ _)
    (Submodule.mem_map_of_mem (StendhalAlgebra.idem_mem_grading Q _ _ _ _))

omit [Fintype I] in
/-- In an arrangement in which the generator of the coevaluation is not killed, the image of the
ground field under a cup has cohomology in homological degree `2ρ^∨(μ)` and internal degree
`-D(2⟨μ, ρ⟩ + b)`. -/
theorem not_isZero_cohomology_isCup
    {Φ : Cat C Q D (lamPlus ∘ gapSkip j) ⥤ Cat C Q D lamPlus}
    (h : IsCup C D Q w lamPlus j Φ)
    (s : StendhalTriple lamPlus ((0 : Multiset I) + capContent C w lamPlus j))
    (hs : ((1 : TensorProductAlgebra Q (lamPlus ∘ gapSkip j) (0 : Multiset I)) ⊗ₜ[k]
      idem Q lamPlus s : CapAlgebra C w Q lamPlus j) ∉
      Submodule.span (CapAlgebra C w Q lamPlus j)
        (capKilled C Q D w lamPlus j 0 : Set (CapAlgebra C w Q lamPlus j))) :
    ¬ IsZero ((cohomology C Q D lamPlus s
        (twoRhoCheck C w (lamPlus j.castSucc) : ℤ)
        (-(D * twoRho C w (lamPlus j.castSucc)) -
          D * boxShift C w (lamPlus j.castSucc))).obj
      ((Φ.obj (unitObj C Q D _))
        ((0 : Multiset I) + capContent C w lamPlus j))) := by
  obtain ⟨g⟩ := nonempty_iso_isCup C D w Q lamPlus h
  intro hz
  replace hz := hz.of_iso ((cohomology C Q D lamPlus s _ _).mapIso g).symm
  have : Module.Finite k (RestrictScalars k (TensorProductAlgebra Q
      (lamPlus ∘ gapSkip j) (0 : Multiset I))
      (bimoduleOfLeft (TensorProductAlgebra.flipHom Q lamPlus) (unop_flipHom_mem C Q D)
        (coevaluationBimodule C Q D w lamPlus j 0)).carrier) :=
    finite_cupBimodule C D Q w lamPlus j 0
  rw [isZero_cohomology_iff_of_d_eq_zero C D Q _ (cupComplex_d C D w Q lamPlus _ _),
    cupComplex_X, show (rowUnit C D Q lamPlus j).obj.X
        ((twoRhoCheck C w (lamPlus j.castSucc) : ℤ) +
          -(twoRhoCheck C w (lamPlus j.castSucc) : ℤ)) =
      regularZero (form C D) (symmetrizer C D) Q (lamPlus ∘ gapSkip j) from
    if_pos (by omega), ModuleCat.isZero_iff_subsingleton] at hz
  obtain ⟨p, hpd, hpz, hp⟩ := exists_fixed C D w Q lamPlus s hs
  obtain ⟨x, hxd, hex, hx0⟩ := exists_tensor_fixed_deg (TensorProductAlgebra.flipHom Q _)
    (unop_flipHom_mem C Q D) (TensorProductAlgebra.flipHom Q lamPlus) (unop_flipHom_mem C Q D)
    (coevaluationBimodule C Q D w lamPlus j 0) ((TensorProductAlgebra.algebraMap_zero_bijective Q _).2)
    (regularZero (form C D) (symmetrizer C D) Q (lamPlus ∘ gapSkip j)).obj
    (m := (1 : TensorProductAlgebra Q (lamPlus ∘ gapSkip j) (0 : Multiset I)))
    (fun r hr => by
      refine (TensorProductAlgebra.algebraMap_zero_bijective Q
        (lamPlus ∘ gapSkip j)).1 ?_
      rw [map_zero, ← mul_one (algebraMap k (TensorProductAlgebra Q
        (lamPlus ∘ gapSkip j) (0 : Multiset I)) r)]
      exact hr)
    (TensorProductAlgebra.one_mem_grading Q _ (form C D) (symmetrizer C D))
    (idem Q lamPlus s)
    ((congrArg (fun b => ((1 : TensorProductAlgebra Q (lamPlus ∘ gapSkip j)
      (0 : Multiset I)) ⊗ₜ[k] b) • p) (TensorProductAlgebra.flip_flip Q _ _)).trans hpz) hpd hp
  have := finite_cupBimodule C D Q w lamPlus j 0
  let N := (gradingShift C Q D _ _
      (-(D * twoRho C w (lamPlus j.castSucc)) : ℤ)).obj
    ((tensorWith (cupBimodule C Q D w lamPlus j 0)).obj
      (regularZero (form C D) (symmetrizer C D) Q (lamPlus ∘ gapSkip j)))
  refine hx0 (congrArg Subtype.val (hz.elim
    (⟨x, ?_, hex⟩ : pieceSubspace C Q D lamPlus s _ N) 0))
  show x ∈ ((tensorWith (cupBimodule C Q D w lamPlus j 0)).obj
    (regularZero (form C D) (symmetrizer C D) Q
      (lamPlus ∘ gapSkip j))).obj.deg (_ - _)
  rw [show (-((D : ℤ) * twoRho C w (lamPlus j.castSucc)) -
      D * boxShift C w (lamPlus j.castSucc)) -
      -((D : ℤ) * twoRho C w (lamPlus j.castSucc)) =
      -((D : ℤ) * boxShift C w (lamPlus j.castSucc)) by ring]
  exact hxd

omit [Fintype I] [DecidableEq I] [Fact (IsParameterPolynomials C Q)] in
/-- The unit is the sum of the idempotents of the arrangements below the cup. -/
theorem one_eq_sum_tmul_idem :
    (1 : CapAlgebra C w Q lamPlus j) = ∑ s : StendhalTriple lamPlus
      ((0 : Multiset I) + capContent C w lamPlus j),
      (1 : TensorProductAlgebra Q (lamPlus ∘ gapSkip j) (0 : Multiset I)) ⊗ₜ[k]
        idem Q lamPlus s := by
  let ε : TensorProductAlgebra Q lamPlus ((0 : Multiset I) + capContent C w lamPlus j)
      →ₐ[k] CapAlgebra C w Q lamPlus j := Algebra.TensorProduct.includeRight
  exact ((congrArg ε (TensorProductAlgebra.sum_idem Q lamPlus)).trans (map_one ε)).symm.trans
    (map_sum ε _ _)

omit [Fintype I] in
/-- If the generator of the coevaluation below the empty sequence is not zero, the image of the
ground field under a cup has cohomology in homological degree `2ρ^∨(μ)` and internal degree
`-D(2⟨μ, ρ⟩ + b)`, for `b` the shift of the box. -/
theorem exists_not_isZero_cohomology_isCup
    {Φ : Cat C Q D (lamPlus ∘ gapSkip j) ⥤ Cat C Q D lamPlus}
    (h : IsCup C D Q w lamPlus j Φ)
    (hne : (1 : CapAlgebra C w Q lamPlus j) ∉ Submodule.span (CapAlgebra C w Q lamPlus j)
      (capKilled C Q D w lamPlus j 0 : Set (CapAlgebra C w Q lamPlus j))) :
    ∃ s : StendhalTriple lamPlus ((0 : Multiset I) + capContent C w lamPlus j),
      ¬ IsZero ((cohomology C Q D lamPlus s
          (twoRhoCheck C w (lamPlus j.castSucc) : ℤ)
          (-(D * twoRho C w (lamPlus j.castSucc)) -
            D * boxShift C w (lamPlus j.castSucc))).obj
        ((Φ.obj (unitObj C Q D _))
          ((0 : Multiset I) + capContent C w lamPlus j))) := by
  classical
  by_contra hall
  push Not at hall
  refine hne ?_
  rw [one_eq_sum_tmul_idem C w Q lamPlus]
  refine Submodule.sum_mem _ fun s _ => ?_
  by_contra hs
  exact not_isZero_cohomology_isCup C D w Q lamPlus h s hs (hall s)

end KhovanovStudies.WebsterCupValue
