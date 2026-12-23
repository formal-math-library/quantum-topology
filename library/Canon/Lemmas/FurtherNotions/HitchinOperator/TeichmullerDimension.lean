/-
The dimension of Teichmüller space.
-/
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.Szego.ModuliFamily
import Canon.Lemmas.FurtherTheory.Faithful.Marking.Points
import Canon.Lemmas.FurtherTheory.Faithful.Operator.Coordinates
import Canon.Lemmas.Goldman.Symplectic.RelatorDifferential
import Canon.Lemmas.FurtherNotions.HitchinFormula.InvariantField

/-!
# The dimension of Teichmüller space

The velocities of the matrices of a marking, together with those of its conjugates and the scalars,
are independent solutions of the linearised relation of the surface group.  These have dimension
`8g - 3`, so the coordinates of Teichmüller space are at most `6g - 6`.

## Main result

* `FurtherNotions.HitchinOperator.teichmullerCoordinates_dim_le`
-/

open FurtherTheory.Faithful FurtherTheory.Faithful.Marking FlatConnection
open LowDimensionalTopology.TwistedHodge Goldman Matrix Module FurtherNotions.HitchinFormula QuantumRep.SUn
open scoped MatrixGroups

noncomputable section

namespace FurtherNotions.HitchinOperator

section Conjugation

variable {Γ : Type*} [Group Γ]

/-- The conjugation of matrices by the values of a homomorphism. -/
def conjRep (ι : Γ →* SL(2, ℝ)) : Representation ℝ Γ (Matrix (Fin 2) (Fin 2) ℝ) where
  toFun γ := LinearMap.mulLeftRight ℝ ((ι γ).1, (ι γ)⁻¹.1)
  map_one' := by
    ext X
    simp
  map_mul' γ δ := by
    refine LinearMap.ext fun X => ?_
    simp [mul_assoc]

/-- The conjugation, written out. -/
theorem conjRep_apply (ι : Γ →* SL(2, ℝ)) (γ : Γ) (X : Matrix (Fin 2) (Fin 2) ℝ) :
    conjRep ι γ X = (ι γ).1 * X * (ι γ)⁻¹.1 := rfl

end Conjugation

variable {g N : ℕ}

/-- The first generators of the handles. -/
abbrev handleFirst (g : ℕ) (i : Fin g) : RelatorGroup g := PresentedGroup.of (i, 0)

/-- The second generators of the handles. -/
abbrev handleSecond (g : ℕ) (i : Fin g) : RelatorGroup g := PresentedGroup.of (i, 1)

/-- The product of the commutators of the generators is trivial. -/
theorem commutatorPrefix_handles (g : ℕ) :
    commutatorPrefix (handleFirst g) (handleSecond g) g = 1 := by
  refine Eq.trans ?_ ((congrArg (PresentedGroup.mk {FreeGroup.mk (surfaceWord g)})
    (mk_surfaceWord g)).symm.trans (PresentedGroup.one_of_mem (Set.mem_singleton _)))
  rw [commutatorPrefix_self, commutatorPrefix_self, map_list_prod, List.map_ofFn]
  refine congrArg (fun f => (List.ofFn f).prod) (funext fun i => ?_)
  exact (map_commutatorElement _ _ _).symm

/-- Only scalars commute with the matrices of the generators of a point of Teichmüller space. -/
theorem eq_smul_one_of_generators (hg : 2 ≤ g) {h : SurfaceGroupExtension g →* SL(2, ℝ)}
    (hh : IsTeichmullerPoint h) {X : Matrix (Fin 2) (Fin 2) ℝ}
    (hX : ∀ x, conjRep (markingHom h) (PresentedGroup.of x) X = X) : X = X 0 0 • 1 := by
  refine eq_smul_one_of_conj_eq hg (isProperCocompact_markingHom hg hh) fun γ => ?_
  let H : Subgroup (RelatorGroup g) :=
    { carrier := {γ | conjRep (markingHom h) γ X = X}
      one_mem' := by simp
      mul_mem' := fun {γ δ} hγ hδ => by
        show conjRep _ (γ * δ) X = X
        rw [map_mul, Module.End.mul_apply, hδ, hγ]
      inv_mem' := fun {γ} hγ => by
        show conjRep _ γ⁻¹ X = X
        conv_lhs => rw [← hγ]
        simp }
  exact PresentedGroup.generated_by _ H hX γ

/-- The solutions of the linearised relation have dimension at most `8g - 3`. -/
theorem finrank_ker_add_le (hg : 2 ≤ g) {h : SurfaceGroupExtension g →* SL(2, ℝ)}
    (hh : IsTeichmullerPoint h) :
    finrank ℝ (LinearMap.ker (relatorDifferential (conjRep (markingHom h)) (handleFirst g)
      (handleSecond g))) + 3 ≤ 8 * g := by
  set D := relatorDifferential (conjRep (markingHom h)) (handleFirst g) (handleSecond g)
  let B : LinearMap.BilinForm ℝ (Matrix (Fin 2) (Fin 2) ℝ) :=
    (LinearMap.mul ℝ (Matrix (Fin 2) (Fin 2) ℝ)).compr₂ (traceLinearMap (Fin 2) ℝ ℝ)
  have hB : ∀ X Y, B X Y = (X * Y).trace := fun _ _ => rfl
  have hBs : ∀ X Y, B X Y = B Y X := fun X Y => trace_mul_comm X Y
  have hBc : ∀ γ X Y, B (conjRep (markingHom h) γ X) (conjRep (markingHom h) γ Y) = B X Y :=
    fun γ X Y => by
      have h1 : (markingHom h γ)⁻¹.1 * (markingHom h γ).1 = 1 :=
        congrArg Subtype.val (inv_mul_cancel (markingHom h γ))
      rw [hB, conjRep_apply, conjRep_apply, trace_mul_comm]
      simp only [mul_assoc]
      rw [← mul_assoc _ _ (X * _), h1, one_mul, trace_mul_comm]
      simp only [mul_assoc]
      rw [h1, mul_one]
      exact trace_mul_comm Y X
  have hn0 : ∀ X, (∀ Y, B X Y = 0) → X = 0 := fun X hX =>
    ext_iff_trace_mul_right.2 fun Y => by rw [zero_mul, trace_zero]; exact hX Y
  have hn : B.Nondegenerate := ⟨hn0, fun Y hY => hn0 Y fun X => (hBs Y X).trans (hY X)⟩
  have hr : B.IsRefl := fun X Y h => (hBs Y X).trans h
  have hfix : finrank ℝ (fixedSpace (conjRep (markingHom h)) (handleFirst g) (handleSecond g)) ≤
      1 := by
    refine (Submodule.finrank_mono (t := ℝ ∙ (1 : Matrix (Fin 2) (Fin 2) ℝ)) fun X hX => ?_).trans
      (finrank_span_singleton (one_ne_zero)).le
    refine Submodule.mem_span_singleton.2
      ⟨X 0 0, (eq_smul_one_of_generators hg hh fun x => ?_).symm⟩
    obtain ⟨i, e⟩ := x
    fin_cases e
    exacts [(mem_fixedSpace.1 hX i).1, (mem_fixedSpace.1 hX i).2]
  have h1 := D.finrank_range_add_finrank_ker
  rw [range_relatorDifferential hBc hn hr, LinearMap.BilinForm.finrank_orthogonal hn, finrank_prod,
    finrank_pi_fintype, finrank_matrix] at h1
  simp at h1
  omega

/-- The field `X A - A X` on the matrices `A` of the generators. -/
def conjField (h : SurfaceGroupExtension g →* SL(2, ℝ)) (X : Matrix (Fin 2) (Fin 2) ℝ) :
    Fin g × Fin 2 → Matrix (Fin 2) (Fin 2) ℝ :=
  fun x => X * (markedGenerator h x).1 - (markedGenerator h x).1 * X

/-- The coordinates do not change along conjugation by the unipotent matrices `1 + τ X`. -/
theorem dcoord_conjField_nilpotent (C : TeichmullerCoordinates g N)
    {h : SurfaceGroupExtension g →* SL(2, ℝ)} (hh : IsTeichmullerPoint h) {p q r : ℝ}
    (e : p * p + q * r = 0) : C.dcoord h (conjField h !![p, q; r, -p]) = 0 := by
  let a : ℝ → SL(2, ℝ) := fun τ => ⟨!![1 + τ * p, τ * q; τ * r, 1 - τ * p], by
    rw [det_fin_two_of]
    linear_combination -τ ^ 2 * e⟩
  let c : ℝ → SurfaceGroupExtension g →* SL(2, ℝ) := fun τ =>
    (MulAut.conj (a τ)).toMonoidHom.comp h
  have hc := fun τ => sameMarkedStructure_conj hh (a τ)
  have he : ∀ x i j τ, (markedGenerator (c τ) x).1 i j = (markedGenerator h x).1 i j +
      τ * conjField h !![p, q; r, -p] x i j -
        τ ^ 2 * (!![p, q; r, -p] * (markedGenerator h x).1 * !![p, q; r, -p]) i j :=
    fun x i j τ => by
      have h1 : (markedGenerator (c τ) x).1 = !![1 + τ * p, τ * q; τ * r, 1 - τ * p] *
        (markedGenerator h x).1 * (!![1 + τ * p, τ * q; τ * r, 1 - τ * p]).adjugate := rfl
      simp only [h1, adjugate_fin_two, conjField, Matrix.sub_apply, mul_apply, Fin.sum_univ_two]
      fin_cases i <;> fin_cases j <;> simp <;> ring
  have hs : IsSmoothMarkingCurve c := ⟨fun τ => (hc τ).2.1, fun x i j => by
    rw [funext (he x i j)]
    fun_prop⟩
  have h0 : c 0 = h := MonoidHom.ext fun y => by
    have h1 : a 0 = 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [a]
    simp [c, h1]
  have hv : markingVelocity c 0 = conjField h !![p, q; r, -p] := by
    ext x i j
    rw [markingVelocity, of_apply, funext (he x i j)]
    refine HasDerivAt.deriv ?_
    refine HasDerivAt.congr_deriv (HasDerivAt.sub (((hasDerivAt_id (0 : ℝ)).mul_const
      (conjField h !![p, q; r, -p] x i j)).const_add _)
        (((hasDerivAt_id (0 : ℝ)).pow 2).mul_const _)) ?_
    simp
  have h1 := C.hasDerivAt_coord hs 0
  rw [hv, h0, funext fun τ => (C.coord_congr _ _ (hc τ)).symm] at h1
  exact h1.unique (hasDerivAt_const _ _)

/-- The coordinates do not change along conjugation. -/
theorem dcoord_conjField (C : TeichmullerCoordinates g N)
    {h : SurfaceGroupExtension g →* SL(2, ℝ)} (hh : IsTeichmullerPoint h)
    {X : Matrix (Fin 2) (Fin 2) ℝ} (hX : X.trace = 0) : C.dcoord h (conjField h X) = 0 := by
  have e : conjField h X = X 0 0 • conjField h !![1, -1; 1, -1] +
      (1 : ℝ) • ((X 0 1 + X 0 0) • conjField h !![0, 1; 0, -0] +
        (X 1 0 - X 0 0) • conjField h !![0, 0; 1, -0]) := by
    have h1 : X 1 1 = -X 0 0 := eq_neg_of_add_eq_zero_right ((trace_fin_two X).symm.trans hX)
    ext x i j
    simp only [conjField, Pi.add_apply, Pi.smul_apply, Matrix.add_apply, Matrix.smul_apply,
      Matrix.sub_apply, mul_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> simp [h1] <;> ring
  rw [e, C.dcoord_smul_add_smul, C.dcoord_smul_add_smul,
    dcoord_conjField_nilpotent C hh (by norm_num), dcoord_conjField_nilpotent C hh (by norm_num),
    dcoord_conjField_nilpotent C hh (by norm_num)]
  simp

/-- A cocycle of the conjugation solves the linearised relation. -/
theorem relatorDifferential_cocycle {ι : RelatorGroup g →* SL(2, ℝ)}
    {u : RelatorGroup g → Matrix (Fin 2) (Fin 2) ℝ}
    (hu : ∀ γ δ, u (γ * δ) = u γ + conjRep ι γ (u δ)) :
    relatorDifferential (conjRep ι) (handleFirst g) (handleSecond g)
      (u ∘ handleFirst g, u ∘ handleSecond g) = 0 := by
  rw [← relatorDifferential_apply_cocycle hu, commutatorPrefix_handles, cocycle_one hu]

/-- The velocity of the matrices of the marking in a direction of the coordinates. -/
def markingVariation (C : TeichmullerCoordinates g N) (γ : RelatorGroup g) :
    EuclideanSpace ℝ (Fin N) →ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℝ where
  toFun v := of fun i j => fderiv ℝ (fun y => (markingHom (C.lift y) γ).1 i j) 0 v
  map_add' v w := by
    ext i j
    simp
  map_smul' a v := by
    ext i j
    simp

/-- The matrices of the marking are differentiable in the coordinates. -/
theorem hasFDerivAt_markingHom (hg : 2 ≤ g) (C : TeichmullerCoordinates g N) (γ : RelatorGroup g)
    (i j : Fin 2) : HasFDerivAt (fun y => (markingHom (C.lift y) γ).1 i j)
      (fderiv ℝ (fun y => (markingHom (C.lift y) γ).1 i j) 0) 0 :=
  ((contDiffAt_markingHom hg C.isTeichmullerPoint_lift
    (fun x i j => (C.contDiff_lift x i j).contDiffAt) γ i j).differentiableAt
      (by simp)).hasFDerivAt

/-- The product rule for the matrices of the marking. -/
theorem markingVariation_mul (hg : 2 ≤ g) (C : TeichmullerCoordinates g N) (γ δ : RelatorGroup g)
    (v : EuclideanSpace ℝ (Fin N)) : markingVariation C (γ * δ) v =
      markingVariation C γ v * (markingHom (C.lift 0) δ).1 +
        (markingHom (C.lift 0) γ).1 * markingVariation C δ v := by
  ext i j
  have h1 : (fun y => (markingHom (C.lift y) (γ * δ)).1 i j) = fun y => ∑ k,
      (markingHom (C.lift y) γ).1 i k * (markingHom (C.lift y) δ).1 k j := funext fun y => by
    rw [map_mul]
    rfl
  have h2 := HasFDerivAt.fun_sum (u := Finset.univ) fun k _ =>
    (hasFDerivAt_markingHom hg C γ i k).fun_mul (hasFDerivAt_markingHom hg C δ k j)
  have h3 : markingVariation C (γ * δ) v i j =
      fderiv ℝ (fun y => (markingHom (C.lift y) (γ * δ)).1 i j) 0 v := rfl
  rw [h3, h1, h2.fderiv, Matrix.add_apply, mul_apply, mul_apply, ← Finset.sum_add_distrib,
    _root_.sum_apply]
  exact Finset.sum_congr rfl fun k _ => (add_comm _ _).trans (congrArg₂ _ (mul_comm _ _) rfl)

/-- The velocity of the matrices of the marking is tangent to the group. -/
theorem trace_markingVariation (hg : 2 ≤ g) (C : TeichmullerCoordinates g N) (γ : RelatorGroup g)
    (v : EuclideanSpace ℝ (Fin N)) :
    (markingVariation C γ v * (markingHom (C.lift 0) γ)⁻¹.1).trace = 0 := by
  have h1 : (fun y => (markingHom (C.lift y) γ).1 0 0 * (markingHom (C.lift y) γ).1 1 1 -
      (markingHom (C.lift y) γ).1 0 1 * (markingHom (C.lift y) γ).1 1 0) = fun _ => 1 :=
    funext fun y => (det_fin_two _).symm.trans (markingHom (C.lift y) γ).2
  have h2 := ((hasFDerivAt_markingHom hg C γ 0 0).mul (hasFDerivAt_markingHom hg C γ 1 1)).sub
    ((hasFDerivAt_markingHom hg C γ 0 1).mul (hasFDerivAt_markingHom hg C γ 1 0))
  have h3 := congrArg (fun f => f v) (h2.unique (h1 ▸ hasFDerivAt_const _ _))
  have h4 : (markingHom (C.lift 0) γ)⁻¹.1 = (markingHom (C.lift 0) γ).1.adjugate := rfl
  rw [h4, adjugate_fin_two, trace_fin_two]
  simp [mul_apply, markingVariation] at h3 ⊢
  linarith

/-- The coordinates of the velocity of the matrices of the marking. -/
theorem dcoord_markingVariation (hg : 2 ≤ g) (C : TeichmullerCoordinates g N)
    (v : EuclideanSpace ℝ (Fin N)) :
    C.dcoord (C.lift 0) (fun x => markingVariation C (PresentedGroup.of x) v) = v := by
  have hline : HasDerivAt (fun τ : ℝ => (0 : EuclideanSpace ℝ (Fin N)) + τ • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add 0
  have h0 : (0 : EuclideanSpace ℝ (Fin N)) + (0 : ℝ) • v = 0 := by simp
  have h1 := C.hasDerivAt_coord (C.isSmoothMarkingCurve_line 0 v) 0
  have h2 : markingVelocity (fun τ : ℝ => C.lift (0 + τ • v)) 0 =
      fun x => markingVariation C (PresentedGroup.of x) v := by
    ext x i j
    have h3 := (hasFDerivAt_markingHom hg C (PresentedGroup.of x) i j).comp_hasDerivAt_of_eq
      (0 : ℝ) hline h0.symm
    have h4 : (fun τ : ℝ => (markedGenerator (C.lift (0 + τ • v)) x).1 i j) =
        (fun y => (markingHom (C.lift y) (PresentedGroup.of x)).1 i j) ∘ fun τ => 0 + τ • v :=
      funext fun τ => by rw [Function.comp_apply, markingHom_of hg (C.isTeichmullerPoint_lift _)]
    rw [markingVelocity, of_apply, h4]
    exact h3.deriv
  simp only [h2, C.coord_lift, h0] at h1
  exact h1.unique hline

/-- The linearised relation kills the scalars. -/
theorem relatorDifferential_scalars (ι : RelatorGroup g →* SL(2, ℝ)) (s t : Fin g → ℝ) :
    relatorDifferential (conjRep ι) (handleFirst g) (handleSecond g)
      (fun i => s i • 1, fun i => t i • 1) = 0 := by
  have h1 : ∀ γ, conjRep ι γ 1 = 1 := fun γ => by
    rw [conjRep_apply, mul_one]
    exact congrArg Subtype.val (mul_inv_cancel (ι γ))
  simp only [relatorDifferential, LinearMap.sum_apply, LinearMap.add_apply, LinearMap.comp_apply,
    LinearMap.fst_apply, LinearMap.snd_apply, LinearMap.proj_apply, LinearMap.sub_apply, map_smul,
    h1, sub_self, smul_zero, add_zero, Finset.sum_const_zero]

/-- The velocity of the matrices of the marking is a cocycle. -/
theorem markingVariation_cocycle (hg : 2 ≤ g) (C : TeichmullerCoordinates g N)
    (v : EuclideanSpace ℝ (Fin N)) (γ δ : RelatorGroup g) :
    markingVariation C (γ * δ) v * (markingHom (C.lift 0) (γ * δ))⁻¹.1 =
      markingVariation C γ v * (markingHom (C.lift 0) γ)⁻¹.1 +
        conjRep (markingHom (C.lift 0)) γ
          (markingVariation C δ v * (markingHom (C.lift 0) δ)⁻¹.1) := by
  have h1 : (markingHom (C.lift 0) (γ * δ))⁻¹.1 =
      (markingHom (C.lift 0) δ)⁻¹.1 * (markingHom (C.lift 0) γ)⁻¹.1 := by
    rw [map_mul, _root_.mul_inv_rev]
    rfl
  have h2 : (markingHom (C.lift 0) δ).1 * (markingHom (C.lift 0) δ)⁻¹.1 = 1 :=
    congrArg Subtype.val (mul_inv_cancel (markingHom (C.lift 0) δ))
  rw [markingVariation_mul hg, conjRep_apply, h1, add_mul]
  congr 1
  · rw [mul_assoc, ← mul_assoc _ (markingHom (C.lift 0) δ)⁻¹.1, h2, one_mul]
  · simp only [mul_assoc]

/-- The velocities of the markings, of their conjugates and of the scalars, at the generators. -/
def markingSolution (C : TeichmullerCoordinates g N) (x : Fin g × Fin 2) :
    EuclideanSpace ℝ (Fin N) × LinearMap.ker (traceLinearMap (Fin 2) ℝ ℝ) ×
      (Fin g × Fin 2 → ℝ) →ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℝ :=
  (LinearMap.mulRight ℝ (markingHom (C.lift 0) (PresentedGroup.of x))⁻¹.1 ∘ₗ
    markingVariation C (PresentedGroup.of x)).coprod
      (((LinearMap.id - conjRep (markingHom (C.lift 0)) (PresentedGroup.of x)) ∘ₗ
        Submodule.subtype _).coprod ((LinearMap.toSpanSingleton ℝ _ 1) ∘ₗ LinearMap.proj x))

/-- **The dimension of Teichmüller space** is at most `6g - 6`. -/
theorem teichmullerCoordinates_dim_le (hg : 2 ≤ g) (C : TeichmullerCoordinates g N) :
    N ≤ 6 * g - 6 := by
  have hh := C.isTeichmullerPoint_lift 0
  let Λ := (LinearMap.pi fun i => markingSolution C (i, 0)).prod
    (LinearMap.pi fun i => markingSolution C (i, 1))
  have hker : ∀ w, Λ w ∈ LinearMap.ker (relatorDifferential (conjRep (markingHom (C.lift 0)))
      (handleFirst g) (handleSecond g)) := by
    rintro ⟨v, X, s⟩
    have e1 := relatorDifferential_cocycle (ι := markingHom (C.lift 0))
      (u := fun γ => markingVariation C γ v * (markingHom (C.lift 0) γ)⁻¹.1)
      (markingVariation_cocycle hg C v)
    have e2 := relatorDifferential_cocycle (ι := markingHom (C.lift 0))
      (u := fun γ => X.1 - conjRep (markingHom (C.lift 0)) γ X.1) fun γ δ => by simp
    have e3 := relatorDifferential_scalars (markingHom (C.lift 0)) (fun i => s (i, 0))
      fun i => s (i, 1)
    have e := congrArg₂ (· + ·) e1 (congrArg₂ (· + ·) e2 e3)
    simp only [← map_add, add_zero] at e
    exact e
  have hinj : Function.Injective Λ := by
    refine (injective_iff_map_eq_zero Λ).2 ?_
    rintro ⟨v, X, s⟩ h
    have hX : X.1.trace = 0 := X.2
    have h1 : ∀ x, markingVariation C (PresentedGroup.of x) v *
        (markingHom (C.lift 0) (PresentedGroup.of x))⁻¹.1 +
          (X.1 - conjRep (markingHom (C.lift 0)) (PresentedGroup.of x) X.1 + s x • 1) = 0 := by
      rintro ⟨i, e⟩
      fin_cases e
      exacts [congrFun (congrArg Prod.fst h) i, congrFun (congrArg Prod.snd h) i]
    have hA : ∀ x, (markingHom (C.lift 0) (PresentedGroup.of x))⁻¹.1 *
        (markingHom (C.lift 0) (PresentedGroup.of x)).1 = 1 := fun x =>
      congrArg Subtype.val (inv_mul_cancel (markingHom (C.lift 0) (PresentedGroup.of x)))
    have hs : s = 0 := funext fun x => by
      have h2 := congrArg Matrix.trace (h1 x)
      rw [trace_add, trace_markingVariation hg, trace_add, trace_sub, hX, conjRep_apply,
        trace_mul_comm, ← mul_assoc, hA, one_mul, hX] at h2
      simpa using h2
    have hv : v = 0 := by
      refine (dcoord_markingVariation hg C v).symm.trans ((congrArg _ (funext fun x => ?_)).trans
        (dcoord_conjField C hh (X := -X.1) (by rw [trace_neg, hX, neg_zero])))
      have h2 := congrArg (· * (markingHom (C.lift 0) (PresentedGroup.of x)).1) (h1 x)
      simp only [hs, Pi.zero_apply, zero_smul, add_zero, add_mul, sub_mul, conjRep_apply,
        mul_assoc, hA, mul_one, zero_mul] at h2
      rw [conjField, ← markingHom_of hg hh, neg_mul, mul_neg]
      exact (eq_neg_of_add_eq_zero_left h2).trans (by abel)
    have h2 := eq_smul_one_of_generators hg hh (X := X.1) fun x => by
      have h3 := h1 x
      simp only [hs, hv, Pi.zero_apply, zero_smul, add_zero, map_zero, zero_mul, zero_add] at h3
      exact (sub_eq_zero.1 h3).symm
    have h3 : X.1 0 0 = 0 := by
      rw [h2] at hX
      simpa using hX
    rw [h3, zero_smul] at h2
    exact Prod.ext hv (Prod.ext (Subtype.ext h2) hs)
  have h1 := LinearMap.finrank_le_finrank_of_injective
    (f := Λ.codRestrict _ hker) fun x y e => hinj (congrArg Subtype.val e)
  have h2 := finrank_ker_add_le hg hh
  have h3 : finrank ℝ (LinearMap.ker (traceLinearMap (Fin 2) ℝ ℝ)) + 1 =
      finrank ℝ (Matrix (Fin 2) (Fin 2) ℝ) := Module.Dual.finrank_ker_add_one_of_ne_zero fun h => by
    simpa using congrArg (fun f => f 1) h
  rw [finrank_prod, finrank_prod] at h1
  simp [finrank_matrix] at h1 h3
  omega

end FurtherNotions.HitchinOperator

end
