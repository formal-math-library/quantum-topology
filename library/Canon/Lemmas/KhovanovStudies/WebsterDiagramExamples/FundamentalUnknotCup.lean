import Canon.Lemmas.KhovanovStudies.Webster.InsertDescent
import Canon.Lemmas.KhovanovStudies.WebsterCapValue.Bidegree

/-!
# The value of a cup with two fundamental ends is a simple module

For one letter and the labels `1`, `1` the tensor product of the ground field with the bimodule of
a cup is spanned over the block by an element of degree `0` between the two red strands, and the
crossing of the black strand to the right of both of them kills it: the box relation.

## Main results

* `KhovanovStudies.WebsterDiagram.one_tmul_right_mem_span`: the crossing is killed in the bimodule.
* `KhovanovStudies.WebsterDiagram.exists_cupTensor_generator`: the generator of the value.
-/

universe u

open CategoryTheory MulOpposite
open scoped TensorProduct

noncomputable section

namespace KhovanovStudies.WebsterDiagram

open FoamCat.Webster KLR KLR.CupCap QuantumGroup
open KhovanovStudies.WebsterCapValue (EndsAlgebra blockIdem blockWord twoStep)
open RightGradedModuleCat.GradedBimodule (tmulHom rightAct_tmul balanced_ext)
open StendhalTriple (onePos)
open StendhalAlgebra (downAt upAt)
open TensorProductAlgebra (idem regularZero)

section Generic

variable {k A B : Type u} [Field k] [Ring A] [Algebra k A] [Ring B] [Algebra k B]
  {𝒜 : ℤ → Submodule k A} [GradedAlgebra 𝒜] {ℬ : ℤ → Submodule k B} [GradedAlgebra ℬ]
  (φ : A →ₐ[k] Aᵐᵒᵖ) (hφ : ∀ n, ∀ a ∈ 𝒜 n, unop (φ a) ∈ 𝒜 n)
  (ψ : B →ₐ[k] Bᵐᵒᵖ) (hψ : ∀ n, ∀ b ∈ ℬ n, unop (ψ b) ∈ ℬ n)

/-- An element of the algebra at the bottom acts on a tensor through the double reflection. -/
theorem smul_tensorOf (N : GradedModuleCatB (Submodule.tensorGrading 𝒜 ℬ))
    (M : GradedModuleCatB 𝒜) (m : M) (b : B) (p : N) :
    b • tensorOf φ hφ ψ hψ (bimoduleOfLeft ψ hψ N) M m p =
      tensorOf φ hφ ψ hψ (bimoduleOfLeft ψ hψ N) M m
        (((1 : A) ⊗ₜ[k] unop (ψ (unop (ψ b)))) • p) :=
  rightAct_tmul (A := A) (P := (bimoduleOfLeft ψ hψ N).carrier) (ψ b) (asRight φ hφ M m) p

/-- If a module is the multiples of one element, so is its tensor product the tensors with it. -/
theorem exists_tensorOf_eq (hφφ : ∀ a, unop (φ (unop (φ a))) = a)
    (P : RightGradedModuleCat.GradedBimodule 𝒜 ℬ ℤ)
    (M : GradedModuleCatB 𝒜) (m₁ : M) (hM : ∀ m : M, ∃ a : A, a • m₁ = m)
    (x : (bimoduleFunctor φ hφ ψ hψ P).obj M) :
    ∃ p : P.carrier, tensorOf φ hφ ψ hψ P M m₁ p = x := by
  obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ x
  induction y using TensorProduct.induction_on with
  | zero => exact ⟨0, (map_zero _).trans (map_zero (Submodule.mkQ _)).symm⟩
  | tmul m p =>
    obtain ⟨a, rfl⟩ := hM (show M from m)
    refine ⟨unop (φ a) • p, ?_⟩
    refine ((RightGradedModuleCat.GradedBimodule.tmulHom_smul
      (M := ((toRight φ hφ).obj M : Type u)) (asRight φ hφ M m₁) (unop (φ a)) p).symm).trans ?_
    refine congrArg (fun z => tmulHom (M := ((toRight φ hφ).obj M : Type u)) z p) ?_
    show unop (φ (unop (φ a))) • m₁ = a • m₁
    exact congrArg (· • m₁) (hφφ a)
  | add u v hu hv =>
    obtain ⟨p, hp⟩ := hu
    obtain ⟨q, hq⟩ := hv
    exact ⟨p + q, (map_add _ p q).trans ((congrArg₂ (· + ·) hp hq).trans (map_add _ u v).symm)⟩

/-- **The tensor product with a cyclic bimodule at an idempotent with a line.** An element
fixed by the idempotent `e` of `B` that is not zero spans the tensor product with a module spanned
by `m₁` and is killed by what kills the generator `p₁`. -/
theorem eq_zero_and_span_of_generator (hA : Function.Surjective (algebraMap k A))
    (hφφ : ∀ a, unop (φ (unop (φ a))) = a) (hψψ : ∀ b, unop (ψ (unop (ψ b))) = b)
    (N : GradedModuleCatB (Submodule.tensorGrading 𝒜 ℬ)) (M : GradedModuleCatB 𝒜) (m₁ : M)
    (hM : ∀ m : M, ∃ a : A, a • m₁ = m) (p₁ : N) (hN : ∀ p : N, ∃ z : A ⊗[k] B, z • p₁ = p)
    {e c : B} (he : ((1 : A) ⊗ₜ[k] e) • p₁ = p₁) (hc : ((1 : A) ⊗ₜ[k] c) • p₁ = 0)
    (hline : ∀ y : B, ∃ r : k, e * y * e = r • e)
    {x : (bimoduleFunctor φ hφ ψ hψ (bimoduleOfLeft ψ hψ N)).obj M} (hex : e • x = x)
    (hx : x ≠ 0) :
    c • x = 0 ∧ ∀ n : (bimoduleFunctor φ hφ ψ hψ (bimoduleOfLeft ψ hψ N)).obj M,
      ∃ y : B, y • x = n := by
  let L := (bimoduleFunctor φ hφ ψ hψ (bimoduleOfLeft ψ hψ N)).obj M
  let g : L := tensorOf φ hφ ψ hψ (bimoduleOfLeft ψ hψ N) M m₁ p₁
  have hone : ∀ z : A ⊗[k] B, ∃ y : B, (1 : A) ⊗ₜ[k] y = z := fun z => by
    induction z using TensorProduct.induction_on with
    | zero => exact ⟨0, TensorProduct.tmul_zero _ _⟩
    | tmul a y =>
      obtain ⟨r, rfl⟩ := hA a
      exact ⟨r • y, by rw [Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul]⟩
    | add u v hu hv =>
      obtain ⟨a, rfl⟩ := hu
      obtain ⟨b, rfl⟩ := hv
      exact ⟨a + b, TensorProduct.tmul_add _ _ _⟩
  have hact : ∀ (y : B) (p : N), y • (tensorOf φ hφ ψ hψ (bimoduleOfLeft ψ hψ N) M m₁ p : L) =
      tensorOf φ hφ ψ hψ (bimoduleOfLeft ψ hψ N) M m₁ (((1 : A) ⊗ₜ[k] y) • p) := fun y p => by
    rw [smul_tensorOf, hψψ]
  have hspan : ∀ n : L, ∃ y : B, y • g = n := fun n => by
    obtain ⟨p, rfl⟩ := exists_tensorOf_eq φ hφ ψ hψ hφφ (bimoduleOfLeft ψ hψ N) M m₁ hM n
    obtain ⟨z, rfl⟩ := hN p
    obtain ⟨y, rfl⟩ := hone z
    exact ⟨y, hact y p₁⟩
  have heg : e • g = g := (hact e p₁).trans (by rw [he])
  have hcg : c • g = 0 := (hact c p₁).trans (by
    rw [hc]
    exact map_zero _)
  obtain ⟨y, hy⟩ := hspan x
  obtain ⟨r, hr⟩ := hline y
  have hxr : x = algebraMap k B r • g := by
    calc x = e • y • e • g := by rw [heg, hy, hex]
      _ = (e * y * e) • g := by rw [mul_smul, mul_smul]
      _ = algebraMap k B r • g := by rw [hr, Algebra.smul_def, mul_smul, heg]
  have hr0 : r ≠ 0 := fun h => hx (by rw [hxr, h, map_zero, zero_smul])
  refine ⟨?_, fun n => ?_⟩
  · rw [hxr, ← mul_smul, ← Algebra.commutes, mul_smul, hcg, smul_zero]
  · obtain ⟨y', hy'⟩ := hspan n
    exact ⟨y' * algebraMap k B r⁻¹, by
      rw [hxr, ← mul_smul, mul_assoc, ← map_mul, inv_mul_cancel₀ hr0, map_one, mul_one, hy']⟩

end Generic

variable {I k : Type u} [Fintype I] [DecidableEq I] (C : CartanDatum I) (D : ℕ) [Field k]
  (Q : I → I → MvPolynomial (Fin 2) k) [Fact (IsParameterPolynomials C Q)] (i : I)

/-- The algebra of the empty row, without strands. -/
abbrev EndsTop := TensorProductAlgebra Q (fundamentalEnds (I := I) ∘ gapSkip (0 : Fin 1))
  (0 : Multiset I)

/-- The algebra of the block below a cap with two fundamental ends. -/
abbrev EndsBottom := TensorProductAlgebra Q (fundamentalEnds (I := I))
  ((0 : Multiset I) + capContent C [i] fundamentalEnds (0 : Fin 1))

/-- Its idempotents, arrows and loop, as those of a two-step algebra. -/
abbrev endsTwoStep : WebsterCapValue.TwoStep k (EndsBottom C Q i) := twoStep Q i

omit [Fintype I] [DecidableEq I] [Fact (IsParameterPolynomials C Q)] in
/-- The crossing to the right is the generator of the crossing of the second red strand. -/
theorem blockWord_right :
    blockWord Q i 0 1 2 = TensorProductAlgebra.mk Q _ (downAt Q fundamentalEnds i 1) := by
  refine congrArg (TensorProductAlgebra.mk Q fundamentalEnds) ?_
  rw [StendhalAlgebra.word, pow_zero, one_mul,
    StendhalAlgebra.path_eq_pathRight Q fundamentalEnds i (show 1 ≤ 2 by norm_num)]
  show downAt Q fundamentalEnds i 1 * StendhalAlgebra.idemAt Q fundamentalEnds i 1 = _
  rw [StendhalAlgebra.downAt_mul_idemAt]

omit [Fintype I] [DecidableEq I] [Fact (IsParameterPolynomials C Q)] in
/-- The reflection of the crossing to the left is the crossing to the right. -/
theorem flip_mk_upAt :
    TensorProductAlgebra.flip Q fundamentalEnds
        (TensorProductAlgebra.mk Q _ (upAt Q fundamentalEnds i 1)) = blockWord Q i 0 1 2 := by
  rw [blockWord_right, TensorProductAlgebra.flip_mk, upAt, downAt, dif_pos Nat.one_lt_two,
    dif_pos Nat.one_lt_two, StendhalAlgebra.flip_up]

omit [Fintype I] [DecidableEq I] [Fact (IsParameterPolynomials C Q)] in
/-- The crossing to the right has degree `D d_i`. -/
theorem blockWord_right_mem_grading :
    blockWord Q i 0 1 2 ∈ TensorProductAlgebra.grading (form C D) (symmetrizer C D) Q
      fundamentalEnds ({i} : Multiset I) (D * C.d i) := by
  obtain ⟨-, h1, h2⟩ := WebsterCapValue.lamSum_fundamentalEnds (I := I) i
  have h := StendhalAlgebra.word_mem_grading Q (fundamentalEnds (I := I)) i (form C D)
    (symmetrizer C D) 0 (show 1 ≤ 2 by norm_num) (show 2 ≤ 2 from le_rfl)
  rw [show TensorProductAlgebra.lamSum (fundamentalEnds (I := I)) i 2 = 2 from h2,
    show TensorProductAlgebra.lamSum (fundamentalEnds (I := I)) i 1 = 1 from h1] at h
  have h' := TensorProductAlgebra.mk_mem_grading Q fundamentalEnds (form C D) (symmetrizer C D) h
  convert h' using 2
  simp [symmetrizer]

omit [Fintype I] in
/-- **The box relation.** The bimodule of a cup with two fundamental ends kills the crossing of
the black strand to the right of both red ends. -/
theorem one_tmul_right_mem_span :
    ((1 : TensorProductAlgebra Q (fundamentalEnds (I := I) ∘ gapSkip (0 : Fin 1))
        (0 : Multiset I)) ⊗ₜ[k] blockWord Q i 0 1 2 : EndsAlgebra C Q i) ∈
      Submodule.span (EndsAlgebra C Q i)
        (capKilled C Q D [i] fundamentalEnds (0 : Fin 1) 0 : Set (EndsAlgebra C Q i)) := by
  obtain ⟨t⟩ : Nonempty (StendhalTriple (fundamentalEnds (I := I) ∘ gapSkip (0 : Fin 1))
      (0 : Multiset I)) := ⟨⟨⟨Fin.elim0, rfl⟩, ⟨Fin.elim0, fun a => a.elim0⟩⟩⟩
  let x₀ : CapPlace (fundamentalEnds (I := I)) (0 : Fin 1) (0 : Multiset I) :=
    ⟨(t, 0), fun m => m.elim0⟩
  let lam : Fin 2 → I → ℕ := capPair fundamentalEnds (0 : Fin 1)
  have hstep : (onePos lam i 2).Step ⟨1, Nat.one_lt_two⟩ (onePos lam i 1) :=
    StendhalTriple.onePos_step (lam := lam) Nat.one_lt_two
  let v : FreeAlgebra k (StendhalAlgebra.Gen lam ({i} : Multiset I)) := StendhalAlgebra.upF hstep
  have hflip : TensorProductAlgebra.flip Q lam (TensorProductAlgebra.mk Q lam
      (StendhalAlgebra.mk Q lam v)) = (blockWord Q i 0 1 2 :
        TensorProductAlgebra Q fundamentalEnds ({i} : Multiset I)) := by
    rw [← flip_mk_upAt, upAt, dif_pos Nat.one_lt_two]
    rfl
  have hv : TensorProductAlgebra.flip Q lam (TensorProductAlgebra.mk Q lam
        (StendhalAlgebra.mk Q lam v)) ∈
      Submodule.span (Block C Q [i] (fundamentalEnds (Fin.castSucc (0 : Fin 1)))
          (fundamentalEnds (Fin.succ (0 : Fin 1))))
        (killed C Q D [i] (fundamentalEnds (Fin.castSucc (0 : Fin 1)))
          (fundamentalEnds (Fin.succ (0 : Fin 1))) :
          Set (Block C Q [i] (fundamentalEnds (Fin.castSucc (0 : Fin 1)))
            (fundamentalEnds (Fin.succ (0 : Fin 1))))) := by
    refine Submodule.subset_span (Or.inr ⟨onePos _ i 2, ?_,
      D * C.d i, (blockWord Q i 0 1 2 : TensorProductAlgebra Q fundamentalEnds
        ({i} : Multiset I)), blockWord_right_mem_grading C D Q i, ?_⟩)
    · exact lt_of_eq_of_lt ((StendhalTriple.onePos_kappa (lam := lam) (i := i) 2 1).trans
        (if_pos Nat.one_lt_two)) Nat.one_pos
    · refine hflip.trans (Eq.symm ?_)
      refine (congrArg (fun e : TensorProductAlgebra Q fundamentalEnds ({i} : Multiset I) =>
        blockIdem Q i 2 * blockWord Q i 0 1 2 * e) (boxIdem_singleton C i Q _)).trans ?_
      show (twoStep Q i).f * (twoStep Q i).a * (twoStep Q i).e = (twoStep Q i).a
      rw [(twoStep Q i).f_a, (twoStep Q i).a_e]
  have hins : (insertDiagram (Q := Q) x₀ v :
      TensorProductAlgebra Q fundamentalEnds ({i} : Multiset I)) =
        TensorProductAlgebra.mk Q _ (upAt Q fundamentalEnds i 1) := by
    have h := FloerLinks.Webster.InsertDescent.insertDiagram_eq Q x₀ v
    refine h.trans ?_
    simp only [FloerLinks.Webster.InsertDescent.frameValue, AlgHom.comp_apply, v,
      FloerLinks.Webster.InsertDescent.frameMap_upF]
    exact congrArg _ (StendhalAlgebra.up_eq_upAt (I := I) (lam := fundamentalEnds) (i := i) Q
      (FloerLinks.Webster.InsertDescent.step x₀ hstep))
  have hz : capTensor C Q [i] 1 x₀ (insertDiagram (Q := Q) x₀ v) =
      ((1 : TensorProductAlgebra Q (fundamentalEnds (I := I) ∘ gapSkip (0 : Fin 1))
        (0 : Multiset I)) ⊗ₜ[k] blockWord Q i 0 1 2 : EndsAlgebra C Q i) := by
    rw [capTensor, idem_eq_one, one_mul]
    refine congrArg _ (Eq.trans ?_ (flip_mk_upAt Q i))
    refine congrArg (TensorProductAlgebra.flip Q fundamentalEnds) ?_
    refine (congrArg₂ (fun a b : EndsBottom C Q i => a * b) (capIdem_fundamental C i Q x₀)
      hins).trans ?_
    show (TensorProductAlgebra.mk Q fundamentalEnds (StendhalAlgebra.idemAt Q fundamentalEnds i 1) :
      TensorProductAlgebra Q fundamentalEnds ({i} : Multiset I)) *
        TensorProductAlgebra.mk Q _ (upAt Q fundamentalEnds i 1) = _
    rw [← map_mul, StendhalAlgebra.idemAt_mul_upAt]
  rw [← hz]
  have hrel := IsCapRelation.box (C := C) (Q := Q) (D := D) (w := [i]) x₀ v hv
  obtain ⟨S, hS⟩ := GradedModule.exists_sum_component
    (GradedModuleCatB.regular (capGrading C Q D [i] (fundamentalEnds (I := I)) (0 : Fin 1)
      (0 : Multiset I))).isInternal (capTensor C Q [i] 1 x₀ (insertDiagram (Q := Q) x₀ v))
  rw [← hS]
  exact Submodule.sum_mem _ fun n _ => Submodule.subset_span
    (s := (capKilled C Q D [i] fundamentalEnds (0 : Fin 1) 0 : Set (EndsAlgebra C Q i)))
    ⟨_, hrel, n, rfl⟩

/-- The tensor product of the ground field with the bimodule of a cup with two fundamental
ends. -/
abbrev cupValue : Mod C Q D (fundamentalEnds (I := I))
    ((0 : Multiset I) + capContent C [i] fundamentalEnds (0 : Fin 1)) :=
  haveI := finite_cupBimodule C D Q [i] (fundamentalEnds (I := I)) (0 : Fin 1) 0
  (tensorWith (cupBimodule C Q D [i] fundamentalEnds (0 : Fin 1) 0)).obj
    (regularZero (form C D) (symmetrizer C D) Q (fundamentalEnds (I := I) ∘ gapSkip (0 : Fin 1)))

/-- The left ideal that the bimodule divides by. -/
abbrev capIdeal : Submodule (EndsAlgebra C Q i) (EndsAlgebra C Q i) :=
  Submodule.span (EndsAlgebra C Q i)
    (capKilled C Q D [i] fundamentalEnds (0 : Fin 1) 0 : Set (EndsAlgebra C Q i))

omit [Fintype I] in
/-- The classes in the bimodule are those of the quotient by that left ideal. -/
theorem smul_mkQ_capIdeal (r z : EndsAlgebra C Q i) :
    r • ((capIdeal C D Q i).mkQ z :
        coevaluationBimodule C Q D [i] (fundamentalEnds (I := I)) (0 : Fin 1) 0) =
      (capIdeal C D Q i).mkQ (r * z) :=
  rfl

omit [Fintype I] in
/-- An element of the left ideal kills the class of the unit. -/
theorem smul_mkQ_one_eq_zero {z : EndsAlgebra C Q i} (hz : z ∈ capIdeal C D Q i)
    (p : coevaluationBimodule C Q D [i] (fundamentalEnds (I := I)) (0 : Fin 1) 0)
    (hp : p = (capIdeal C D Q i).mkQ 1) : z • p = 0 := by
  subst hp
  exact ((smul_mkQ_capIdeal C D Q i z 1).trans (congrArg _ (mul_one z))).trans
    ((Submodule.Quotient.mk_eq_zero _).2 hz)

omit [Fintype I] in
/-- An element congruent to one modulo the left ideal fixes the class of the unit. -/
theorem smul_mkQ_one_eq_self {z : EndsAlgebra C Q i} (hz : 1 - z ∈ capIdeal C D Q i)
    (p : coevaluationBimodule C Q D [i] (fundamentalEnds (I := I)) (0 : Fin 1) 0)
    (hp : p = (capIdeal C D Q i).mkQ 1) : z • p = p := by
  have h := smul_mkQ_one_eq_zero C D Q i hz p hp
  rw [sub_smul, one_smul, sub_eq_zero] at h
  exact h.symm

omit [Fintype I] in
/-- The class of the unit spans the bimodule, is fixed by the middle idempotent and is killed by
the crossing to the right. -/
theorem exists_coevaluation_generator :
    ∃ p : coevaluationBimodule C Q D [i] (fundamentalEnds (I := I)) (0 : Fin 1) 0,
      (∀ q, ∃ z : EndsAlgebra C Q i, z • p = q) ∧
        ((1 : EndsTop (I := I) (k := k) Q) ⊗ₜ[k] (endsTwoStep C Q i).e) • p = p ∧
          ((1 : EndsTop (I := I) (k := k) Q) ⊗ₜ[k] (endsTwoStep C Q i).a) • p = 0 := by
  obtain ⟨p, hp⟩ : ∃ p : coevaluationBimodule C Q D [i] (fundamentalEnds (I := I)) (0 : Fin 1) 0,
      p = (capIdeal C D Q i).mkQ 1 := ⟨_, rfl⟩
  refine ⟨p, fun q => ?_, ?_, smul_mkQ_one_eq_zero C D Q i (one_tmul_right_mem_span C D Q i) p hp⟩
  · obtain ⟨z, hz⟩ := Submodule.mkQ_surjective (capIdeal C D Q i) q
    subst hp
    exact ⟨z, ((smul_mkQ_capIdeal C D Q i z 1).trans (by rw [mul_one])).trans hz⟩
  · exact smul_mkQ_one_eq_self C D Q i (WebsterCapValue.one_sub_middle_mem_span C D Q i) p hp

omit [Fintype I] in
/-- **The value of the cup is a simple module.**  It is the multiples of an element of degree `0`
between the two red strands that the crossing to the right kills. -/
theorem exists_cupTensor_generator :
    ∃ x : (cupValue C D Q i).obj, x ∈ (cupValue C D Q i).obj.deg 0 ∧
      (endsTwoStep C Q i).e • x = x ∧ x ≠ 0 ∧ (endsTwoStep C Q i).a • x = 0 ∧
      ∀ n, ∃ y : EndsBottom C Q i, y • x = n := by
  obtain ⟨x, hx0, hex, hx⟩ := exists_tensor_middle C D i Q
  obtain ⟨p, hp, he, ha⟩ := exists_coevaluation_generator C D Q i
  refine ⟨x, hx0, hex, hx, ?_⟩
  exact eq_zero_and_span_of_generator (TensorProductAlgebra.flipHom Q _) (unop_flipHom_mem C Q D)
    (TensorProductAlgebra.flipHom Q _) (unop_flipHom_mem C Q D)
    (TensorProductAlgebra.algebraMap_zero_bijective Q _).2
    (fun a => TensorProductAlgebra.flip_flip Q _ a) (fun b => TensorProductAlgebra.flip_flip Q _ b)
    _ _ (1 : EndsTop (I := I) (k := k) Q)
    (fun m => ⟨(show EndsTop (I := I) (k := k) Q from m),
      mul_one (show EndsTop (I := I) (k := k) Q from m)⟩)
    p hp he ha (endsTwoStep C Q i).exists_smul_e hex hx

end KhovanovStudies.WebsterDiagram
