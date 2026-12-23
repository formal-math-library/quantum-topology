/-
The symplectic form of the twisted character variety on tangent vectors.
-/
import Canon.FurtherTheory.LagrangianFloer.TwistedCharacterVariety
import Canon.Lemmas.TopologicalTheories.SkeinFloer.Forms.Nondegenerate
import Canon.Lemmas.TopologicalTheories.SkeinFloer.Forms.TwistedForm
import Canon.Lemmas.TopologicalTheories.SkeinFloer.InfinitesimalRigidity
import Canon.Lemmas.TopologicalTheories.SkeinFloer.OrbitGerm
import Canon.Lemmas.TopologicalTheories.SkeinFloer.Splitting.TupleArray

/-!
# The form on the tangent vectors of the twisted representations

At a tuple of matrices of determinant one whose product of commutators is `-1` the derivative of
that product is onto, and on the tangent vectors the symplectic form vanishes exactly on the
infinitesimal conjugations.

## Main definitions

* `FurtherTheory.LagrangianFloer.twistedTangent y`: the tangent vectors.

## Main results

* `FurtherTheory.LagrangianFloer.exists_relatorCocycle_eq`: the derivative is onto.
* `FurtherTheory.LagrangianFloer.twistedCharacterForm_conjVector`,
  `FurtherTheory.LagrangianFloer.exists_eq_conjVector`: the radical of the form.
-/

open Matrix FarTopology.SkeinFloer
open scoped MatrixGroups

noncomputable section

namespace FurtherTheory.LagrangianFloer

variable {g : ℕ} {y : SurfaceTuple g}

/-- The prefixes of the relator are those of the stabilised relator. -/
theorem relatorPrefix_eq {j : ℕ} (hj : j ≤ 4 * g) : relatorPrefix (g := g) j = prefixArray j := by
  funext x
  have hl : (surfaceLetters x).length = 4 * g := by
    simp [surfaceLetters, commutatorLetters, List.length_flatten, List.map_ofFn,
      Function.comp_def, mul_comm]
  rw [relatorPrefix, prefixArray, stabilisedLetters, List.take_append_of_le_length (hl ▸ hj)]

/-- The cocycles of a tangent vector along the relator. -/
theorem relatorCocycle_eq {j : ℕ} (hj : j ≤ 4 * g) : relatorCocycle j y = prefixDeriv j y := by
  rw [relatorCocycle, prefixDeriv, relatorPrefix_eq hj]

/-- The last prefix is the product of the commutators. -/
theorem relatorPrefix_last (y : SurfaceTuple g) :
    Matrix.of (relatorPrefix (4 * g) y) = commutatorProduct y := by
  rw [relatorPrefix_eq le_rfl, prefixArray_four_mul]

/-- The form is alternating. -/
theorem twistedCharacterForm_isAlt (y : SurfaceTuple g) : (twistedCharacterForm g y).IsAlt := by
  intro v
  simp [twistedCharacterForm, LinearMap.sum_apply]

/-- **The form by blocks.** -/
theorem two_mul_twistedCharacterForm (hy : ∀ s, (matrixAt y s).det = 1) {v w : SurfaceTuple g}
    (hv : ∀ s, (letterVariation y v s).trace = 0) (hw : ∀ s, (letterVariation y w s).trace = 0) :
    2 * twistedCharacterForm g y v w = surfacePairing y hy v w := by
  have hsplit : ∀ (n : ℕ) (f : ℕ → ℂ),
      ∑ j ∈ Finset.range (4 * n), f j = ∑ i : Fin n, ∑ m ∈ Finset.range 4, f (4 * i.1 + m) := by
    intro n f
    induction n with
    | zero => simp
    | succ n ih =>
      rw [mul_add, mul_one, Finset.sum_range_add, ih, Fin.sum_univ_castSucc]
      rfl
  have h : 2 * twistedCharacterForm g y v w = ∑ j ∈ Finset.range (4 * g),
      (traceForm₂ (prefixDeriv j y v) (prefixDeriv (j + 1) y w) -
        traceForm₂ (prefixDeriv j y w) (prefixDeriv (j + 1) y v)) := by
    simp only [twistedCharacterForm, LinearMap.smul_apply, LinearMap.sum_apply, smul_eq_mul,
      ← mul_assoc, show (2 : ℂ) * (1 / 2) = 1 by norm_num, one_mul]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj := Finset.mem_range.1 hj
    simp only [LinearMap.sub_apply, LinearMap.BilinForm.flip_apply, prefixPairing,
      LinearMap.compl₁₂_apply, relatorCocycle_eq hj.le, relatorCocycle_eq hj]
    rfl
  rw [h, hsplit]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [add_assoc (4 * i.1)]
  exact sum_block _ _ _ _ _ _ _ _ _ (f := fun m => prefixDeriv (4 * i.1 + m) y v)
    (f' := fun m => prefixDeriv (4 * i.1 + m) y w) (fun m hm => prefixDeriv_block hy i hm hv)
    (fun m hm => prefixDeriv_block hy i hm hw)

/-- The trace of the right translate to the identity of a tangent vector at a generator. -/
def letterTrace (y : SurfaceTuple g) (s : Fin g ⊕ Fin g) : SurfaceTuple g →ₗ[ℂ] ℂ :=
  Matrix.traceLinearMap (Fin 2) ℂ ℂ ∘ₗ LinearMap.mulRight ℂ (matrixAt y s).adjugate ∘ₗ
    (Matrix.ofLinearEquiv ℂ).toLinearMap ∘ₗ LinearMap.proj s

/-- The tangent vectors at a tuple of the representations with a given product of commutators: the
letters keep determinant one and the relator its value, to first order. -/
def twistedTangent (y : SurfaceTuple g) : Submodule ℂ (SurfaceTuple g) :=
  (⨅ s, LinearMap.ker (letterTrace y s)) ⊓ LinearMap.ker (relatorCocycle (4 * g) y)

/-- The conditions on a tangent vector. -/
theorem mem_twistedTangent {v : SurfaceTuple g} : v ∈ twistedTangent y ↔
    (∀ s, (letterVariation y v s).trace = 0) ∧ relatorCocycle (4 * g) y v = 0 := by
  rw [twistedTangent, Submodule.mem_inf, Submodule.mem_iInf]
  rfl

/-- The matrix `-1` is its own inverse. -/
theorem adjugate_neg_one : (-1 : Matrix (Fin 2) (Fin 2) ℂ).adjugate = -1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [adjugate_fin_two]

/-- Conjugation by `-1` is trivial. -/
theorem commutatorProduct_conj (hy : y ∈ twistedRepresentations g) (X : Matrix (Fin 2) (Fin 2) ℂ) :
    commutatorProduct y * X * (commutatorProduct y).adjugate = X := by
  rw [hy.2, adjugate_neg_one, neg_one_mul, neg_mul_neg, mul_one]

/-- An infinitesimal conjugation is a tangent vector. -/
theorem conjVector_mem_twistedTangent (hy : y ∈ twistedRepresentations g)
    (X : Matrix (Fin 2) (Fin 2) ℂ) : conjVector y X ∈ twistedTangent y := by
  refine mem_twistedTangent.2 ⟨fun s => ?_, ?_⟩
  · rw [letterVariation_conjVector hy.1, trace_sub, trace_conjAction, sub_self]
  · rw [relatorCocycle_eq le_rfl, prefixDeriv_conjVector hy.1 X g le_rfl, conjAction_apply,
      show (prefixSpecial hy.1 g le_rfl).1 = commutatorProduct y from prefixArray_four_mul y,
      commutatorProduct_conj hy, sub_self]

/-- **The pairing with an infinitesimal conjugation.** -/
theorem twistedCharacterForm_conjVector (hy : y ∈ twistedRepresentations g)
    (X : Matrix (Fin 2) (Fin 2) ℂ) {u : SurfaceTuple g}
    (hu : ∀ s, (letterVariation y u s).trace = 0) :
    twistedCharacterForm g y (conjVector y X) u = traceForm₂ (relatorCocycle (4 * g) y u) X := by
  have h := two_mul_twistedCharacterForm hy.1
    (mem_twistedTangent.1 (conjVector_mem_twistedTangent hy X)).1 hu
  rw [surfacePairing_conjVector hy.1 X hu, commutatorProduct_conj hy, ← two_mul,
    ← relatorCocycle_eq le_rfl] at h
  exact mul_left_cancel₀ two_ne_zero h

/-- A representation which takes an element of the commutator subgroup to `-1` has no common
eigenvector. -/
theorem not_exists_eigenvector {G : Type*} [Group G] {ρ : G →* SL(2, ℂ)} {r : G}
    (hr : r ∈ commutator G) (h : ρ r = -1) :
    ¬ ∃ v : Fin 2 → ℂ, v ≠ 0 ∧ ∀ γ, ∃ μ : ℂ, (ρ γ).1 *ᵥ v = μ • v := by
  rintro ⟨v, hv, hμ⟩
  choose μ hμ using hμ
  have hinj : ∀ {a b : ℂ}, a • v = b • v → a = b := fun e => smul_left_injective ℂ hv e
  let f : G →* ℂ :=
    { toFun := μ
      map_one' := hinj (by rw [← hμ, map_one, SpecialLinearGroup.coe_one, one_mulVec, one_smul])
      map_mul' := fun a b => hinj (by
        rw [← hμ, map_mul, SpecialLinearGroup.coe_mul, ← mulVec_mulVec, hμ, mulVec_smul, hμ,
          smul_smul, mul_comm]) }
  have h1 : μ r = 1 := congrArg Units.val (Abelianization.commutator_subset_ker f.toHomUnits hr)
  have h2 := hμ r
  rw [h, h1, one_smul, SpecialLinearGroup.coe_neg, SpecialLinearGroup.coe_one, neg_mulVec,
    one_mulVec, neg_eq_self] at h2
  exact hv h2

/-- The representation of the free group with given values at the generators. -/
abbrev tupleRep (hy : ∀ s, (matrixAt y s).det = 1) : FreeGroup (Fin g ⊕ Fin g) →* SL(2, ℂ) :=
  FreeGroup.lift (specialAt hy)

/-- A twisted representation has no common eigenvector. -/
theorem tupleRep_not_exists_eigenvector (hy : y ∈ twistedRepresentations g) :
    ¬ ∃ v : Fin 2 → ℂ, v ≠ 0 ∧ ∀ γ, ∃ μ : ℂ, (tupleRep hy.1 γ).1 *ᵥ v = μ • v :=
  not_exists_eigenvector (surfaceRelator_mem_commutator g)
    (Subtype.ext ((commutatorProduct_tupleArray (specialAt hy.1)).symm.trans hy.2))

/-- The infinitesimal conjugation by a traceless matrix is not zero. -/
theorem eq_zero_of_conjVector_eq_zero (hy : y ∈ twistedRepresentations g)
    {X : Matrix (Fin 2) (Fin 2) ℂ} (hX : X.trace = 0) (h : conjVector y X = 0) : X = 0 := by
  refine eq_of_forall_commutator_eq (tupleRep_not_exists_eigenvector hy) hX (trace_zero _ _)
    fun γ => ?_
  rw [zero_mul, mul_zero, sub_zero, sub_eq_zero]
  refine commute_of_forall_generator (s := FreeGroup.of) (FreeGroup.closure_range_of _) _
    (fun s => ?_) γ
  rw [FreeGroup.lift_apply_of]
  exact sub_eq_zero.1 (congrArg Matrix.of (congrFun h s))

/-- A tangent vector which the form pairs to zero with all vectors that keep the letters of
determinant one is zero. -/
theorem eq_zero_of_twistedCharacterForm_eq_zero (hy : ∀ s, (matrixAt y s).det = 1)
    {u : SurfaceTuple g} (hu : u ∈ twistedTangent y)
    (h : ∀ w, (∀ s, (letterVariation y w s).trace = 0) → twistedCharacterForm g y u w = 0) :
    u = 0 := by
  rw [mem_twistedTangent, relatorCocycle_eq le_rfl] at hu
  have h0 := (letterVariation_eq_zero_of_surfacePairing hy hu.1 (fun w hw => by
    rw [← two_mul_twistedCharacterForm hy hu.1 hw, h w hw, mul_zero, hu.2, map_zero,
      LinearMap.zero_apply, add_zero]) g le_rfl).2
  funext s
  have hs : letterVariation y u s = 0 := by
    rcases s with i | i
    exacts [(h0 i i.2).1, (h0 i i.2).2]
  have h' := congrArg (fun M => M * matrixAt y s) hs
  simp only [letterVariation, Matrix.mul_assoc, adjugate_mul, hy s, one_smul, Matrix.mul_one,
    Matrix.zero_mul] at h'
  exact Matrix.of.injective (h'.trans Matrix.of_zero.symm)

/-- The derivative of the product of commutators is traceless. -/
theorem trace_relatorCocycle (hy : ∀ s, (matrixAt y s).det = 1) {w : SurfaceTuple g}
    (hw : ∀ s, (letterVariation y w s).trace = 0) : (relatorCocycle (4 * g) y w).trace = 0 := by
  rw [relatorCocycle_eq le_rfl]
  exact trace_prefixDeriv hy hw g le_rfl

/-- **The derivative of the product of commutators is onto** at a twisted representation. -/
theorem exists_relatorCocycle_eq (hy : y ∈ twistedRepresentations g)
    {Q : Matrix (Fin 2) (Fin 2) ℂ} (hQ : Q.trace = 0) :
    ∃ v : SurfaceTuple g, (∀ s, (letterVariation y v s).trace = 0) ∧
      relatorCocycle (4 * g) y v = Q := by
  by_contra hne
  let S : Submodule ℂ (SurfaceTuple g) := ⨅ s, LinearMap.ker (letterTrace y s)
  have hS : ∀ {v}, v ∈ S ↔ ∀ s, (letterVariation y v s).trace = 0 := Submodule.mem_iInf _
  obtain ⟨φ, hφ, hφS⟩ := Submodule.exists_dual_map_eq_bot_of_notMem
    (p := S.map (relatorCocycle (4 * g) y)) (x := Q)
    (fun ⟨v, hv, hvQ⟩ => hne ⟨v, hS.1 hv, hvQ⟩) inferInstance
  obtain ⟨Z, hZ, hZφ⟩ := exists_traceForm₂_eq φ
  have h0 : conjVector y Z = 0 := eq_zero_of_twistedCharacterForm_eq_zero hy.1
    (conjVector_mem_twistedTangent hy Z) fun w hw => by
      rw [twistedCharacterForm_conjVector hy Z hw, traceForm₂_comm,
        hZφ _ (trace_relatorCocycle hy.1 hw)]
      exact (Submodule.eq_bot_iff _).1 hφS _
        (Submodule.mem_map_of_mem (Submodule.mem_map_of_mem (hS.2 hw)))
  rw [← hZφ Q hQ, eq_zero_of_conjVector_eq_zero hy hZ h0] at hφ
  simp at hφ

/-- **The radical of the form.**  A tangent vector which the form pairs to zero with all tangent
vectors is an infinitesimal conjugation. -/
theorem exists_eq_conjVector (hy : y ∈ twistedRepresentations g) {u : SurfaceTuple g}
    (hu : u ∈ twistedTangent y) (h : ∀ w ∈ twistedTangent y, twistedCharacterForm g y u w = 0) :
    ∃ X : Matrix (Fin 2) (Fin 2) ℂ, X.trace = 0 ∧ u = conjVector y X := by
  let S : Submodule ℂ (SurfaceTuple g) := ⨅ s, LinearMap.ker (letterTrace y s)
  have hS : ∀ {v}, v ∈ S ↔ ∀ s, (letterVariation y v s).trace = 0 := Submodule.mem_iInf _
  let q : S →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ := relatorCocycle (4 * g) y ∘ₗ S.subtype
  obtain ⟨φ, hφ⟩ : (twistedCharacterForm g y u ∘ₗ S.subtype : Module.Dual ℂ S) ∈
      LinearMap.range q.dualMap := by
    rw [LinearMap.range_dualMap_eq_dualAnnihilator_ker, Submodule.mem_dualAnnihilator]
    exact fun w hw => h w (mem_twistedTangent.2 ⟨hS.1 w.2, hw⟩)
  obtain ⟨Z, hZ, hZφ⟩ := exists_traceForm₂_eq φ
  refine ⟨Z, hZ, sub_eq_zero.1 (eq_zero_of_twistedCharacterForm_eq_zero hy.1
    (sub_mem hu (conjVector_mem_twistedTangent hy Z)) fun w hw => ?_)⟩
  rw [map_sub, LinearMap.sub_apply, twistedCharacterForm_conjVector hy Z hw, traceForm₂_comm,
    hZφ _ (trace_relatorCocycle hy.1 hw), sub_eq_zero]
  exact (LinearMap.congr_fun hφ ⟨w, hS.2 hw⟩).symm

/-- Conjugation of the matrices of a tuple. -/
def conjugation (A : SL(2, ℂ)) : SurfaceTuple g →ₗ[ℂ] SurfaceTuple g :=
  LinearMap.pi fun s => (Matrix.ofLinearEquiv ℂ).symm.toLinearMap ∘ₗ conjAction A ∘ₗ
    (Matrix.ofLinearEquiv ℂ).toLinearMap ∘ₗ LinearMap.proj s

/-- The matrices of a conjugated tuple. -/
theorem matrixAt_conjugation (A : SL(2, ℂ)) (y : SurfaceTuple g) (s : Fin g ⊕ Fin g) :
    matrixAt (conjugation A y) s = conjAction A (matrixAt y s) := rfl

/-- Conjugating by a product is conjugating twice. -/
theorem conjugation_conjugation (A B : SL(2, ℂ)) (y : SurfaceTuple g) :
    conjugation A (conjugation B y) = conjugation (A * B) y := by
  funext s
  refine congrArg Matrix.of.symm ?_
  show conjAction A (conjAction B (matrixAt y s)) = conjAction (A * B) (matrixAt y s)
  rw [map_mul, Module.End.mul_apply]

/-- Conjugating by `1` does nothing. -/
theorem conjugation_one (y : SurfaceTuple g) : conjugation 1 y = y := by
  funext s
  refine congrArg Matrix.of.symm ?_
  show conjAction 1 (matrixAt y s) = matrixAt y s
  rw [map_one, Module.End.one_apply]

/-- Conjugation is multiplicative. -/
theorem conjAction_mul (A : SL(2, ℂ)) (X Y : Matrix (Fin 2) (Fin 2) ℂ) :
    conjAction A (X * Y) = conjAction A X * conjAction A Y := by
  simp only [conjAction_apply, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc A.1.adjugate A.1, adjugate_mul, A.2, one_smul, Matrix.one_mul]

/-- Conjugation commutes with the adjugate. -/
theorem adjugate_conjAction (A : SL(2, ℂ)) (X : Matrix (Fin 2) (Fin 2) ℂ) :
    (conjAction A X).adjugate = conjAction A X.adjugate := by
  simp only [conjAction_apply, adjugate_mul_distrib, Matrix.mul_assoc]
  rw [adjugate_adjugate A.1 (by simp)]
  simp [A.2]

/-- Conjugation as a homomorphism of monoids. -/
def conjHom (A : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ →* Matrix (Fin 2) (Fin 2) ℂ where
  toFun := conjAction A
  map_one' := by rw [conjAction_apply, Matrix.mul_one, mul_adjugate, A.2, one_smul]
  map_mul' := conjAction_mul A

/-- The prefixes of the relator at a conjugated tuple. -/
theorem relatorPrefix_conjugation (A : SL(2, ℂ)) (i : ℕ) (y : SurfaceTuple g) :
    Matrix.of (relatorPrefix i (conjugation A y)) =
      conjAction A (Matrix.of (relatorPrefix i y)) := by
  have h : surfaceLetters (conjugation A y) = (surfaceLetters y).map (conjHom A) := by
    simp only [surfaceLetters, List.map_flatten, List.map_ofFn, Function.comp_def,
      commutatorLetters, List.map_cons, List.map_nil, matrixAt_conjugation, adjugate_conjAction]
    rfl
  show ((surfaceLetters (conjugation A y)).take i).prod = conjHom A ((surfaceLetters y).take i).prod
  rw [h, ← List.map_take, map_list_prod]

/-- The cocycles of a conjugated tangent vector. -/
theorem relatorCocycle_conjugation (A : SL(2, ℂ)) (i : ℕ) (y v : SurfaceTuple g) :
    relatorCocycle i (conjugation A y) (conjugation A v) = conjAction A (relatorCocycle i y v) := by
  let c : (Fin 2 → Fin 2 → ℂ) →L[ℂ] (Fin 2 → Fin 2 → ℂ) := LinearMap.toContinuousLinearMap
    ((Matrix.ofLinearEquiv ℂ).symm.toLinearMap ∘ₗ conjAction A ∘ₗ
      (Matrix.ofLinearEquiv ℂ).toLinearMap)
  have h1 := ((differentiable_relatorPrefix i (conjugation A y)).hasFDerivAt.comp y
    (conjugation (g := g) A).toContinuousLinearMap.hasFDerivAt).congr_of_eventuallyEq
      (f₁ := c ∘ relatorPrefix i) (Filter.Eventually.of_forall fun z =>
        congrArg Matrix.of.symm (relatorPrefix_conjugation A i z).symm)
  have h2 := h1.unique (c.hasFDerivAt.comp y (differentiable_relatorPrefix i y).hasFDerivAt)
  have h3 : Matrix.of (fderiv ℂ (relatorPrefix i) (conjugation A y) (conjugation A v)) =
      conjAction A (Matrix.of (fderiv ℂ (relatorPrefix i) y v)) :=
    congrArg (fun L : SurfaceTuple g →L[ℂ] (Fin 2 → Fin 2 → ℂ) => Matrix.of (L v)) h2
  show Matrix.of (fderiv ℂ (relatorPrefix i) (conjugation A y) (conjugation A v)) *
    (Matrix.of (relatorPrefix i (conjugation A y))).adjugate = _
  rw [h3, relatorPrefix_conjugation, adjugate_conjAction, ← conjAction_mul]
  rfl

/-- **The form is invariant under conjugation.** -/
theorem twistedCharacterForm_conjugation (A : SL(2, ℂ)) (y v w : SurfaceTuple g) :
    twistedCharacterForm g (conjugation A y) (conjugation A v) (conjugation A w) =
      twistedCharacterForm g y v w := by
  have h : ∀ j v w, prefixPairing j (conjugation A y) (conjugation A v) (conjugation A w) =
      prefixPairing j y v w := fun j v w => by
    show traceForm₂ (relatorCocycle j _ _) (relatorCocycle (j + 1) _ _) = _
    rw [relatorCocycle_conjugation, relatorCocycle_conjugation, traceForm₂_conjAction]
    rfl
  simp only [twistedCharacterForm, LinearMap.smul_apply, LinearMap.sum_apply, LinearMap.sub_apply,
    LinearMap.BilinForm.flip_apply, h]

/-- Conjugation takes tangent vectors to tangent vectors. -/
theorem conjugation_mem_twistedTangent (A : SL(2, ℂ)) {v : SurfaceTuple g}
    (hv : v ∈ twistedTangent y) : conjugation A v ∈ twistedTangent (conjugation A y) := by
  rw [mem_twistedTangent] at hv ⊢
  refine ⟨fun s => ?_, by rw [relatorCocycle_conjugation, hv.2, map_zero]⟩
  have h : letterVariation (conjugation A y) (conjugation A v) s =
      conjAction A (letterVariation y v s) := by
    rw [letterVariation, matrixAt_conjugation, adjugate_conjAction]
    exact (conjAction_mul A _ _).symm
  rw [h, trace_conjAction, hv.1]

/-- Conjugation takes twisted representations to twisted representations. -/
theorem conjugation_mem_twistedRepresentations (A : SL(2, ℂ))
    (hy : y ∈ twistedRepresentations g) : conjugation A y ∈ twistedRepresentations g := by
  refine ⟨fun s => ?_, ?_⟩
  · rw [matrixAt_conjugation, conjAction_apply, det_mul_right_comm, det_mul, mul_adjugate]
    simp [A.2, hy.1 s]
  · rw [← relatorPrefix_last, relatorPrefix_conjugation, relatorPrefix_last, hy.2, map_neg,
      conjAction_apply, Matrix.mul_one, mul_adjugate, A.2, one_smul]

end FurtherTheory.LagrangianFloer

end
