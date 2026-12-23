import Canon.Lemmas.DerivedGeometry.LinearColimit.FacelessPairs
import Canon.Lemmas.LanglandsStatement.LocalSystemsP1.ShiftPairs
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-!
# The coefficients of a shift by two and their values on triangles

For `C ⊕ N[2] → C` a cycle of degree zero in the kernel with forms is an element of `N` tensor the
two-forms, so a functional on the forms of the triangle gives it a value in `N` there.  When the
functional kills the alternating sums of faces and is one at the last pair, the cycles with all
values zero form a simplicial module in which every faceless simplex is the face `0` of one with
no other face.  The edges between pairs of vertices move continuously from zero to the pairs.

## Main definitions

* `LanglandsStatement.FormalLine.tupleForms`, `LanglandsStatement.FormalLine.tupleValue`
* `LanglandsStatement.FormalLine.valuelessTuples`
* `LanglandsStatement.FormalLine.edgeTuple`

## Main results

* `LanglandsStatement.FormalLine.exists_valueless_filler`
-/

noncomputable section

open CategoryTheory Simplicial Opposite InfinityCat
open scoped TensorProduct

namespace DerivedGeometry.PolynomialForm

universe u

variable {k : Type u} [CommRing k] {m n : ℕ}

/-- The alternating one-form of two vertices. -/
def edgeOneForm (a b : Fin (n + 1)) : PolynomialForm k n :=
  function (vertexCoordinate a) * functionD (vertexCoordinate b) -
    function (vertexCoordinate b) * functionD (vertexCoordinate a)

/-- Its differential is twice the form of the pair. -/
theorem d_edgeOneForm (a b : Fin (n + 1)) :
    d (edgeOneForm (k := k) a b) = pairForm k a b + pairForm k a b := by
  have h : ∀ f g : MvPolynomial (Fin n) k, d (function f * functionD g) =
      functionD f * functionD g := fun f g => by
    rw [d_mul, LinearMap.comp_apply (g := function) (f := d) (x := g), d_d, mul_zero, add_zero]
    rfl
  rw [edgeOneForm, map_sub, h, h, functionD_mul_swap (vertexCoordinate b), sub_neg_eq_add]
  rfl

/-- It has exterior degree one. -/
theorem edgeOneForm_mem (a b : Fin (n + 1)) : edgeOneForm (k := k) a b ∈ deg k n (-1) := by
  refine sub_mem ?_ ?_ <;>
    simpa using deg_mul_mem (function_mem (k := k) _) (functionD_mem (k := k) _)

/-- It pulls back to the sum over the lifts. -/
theorem pullback_edgeOneForm (θ : Fin (m + 1) → Fin (n + 1)) (a b : Fin (n + 1)) :
    pullback θ (edgeOneForm (k := k) a b) = ∑ a' ∈ Finset.univ.filter (fun i => θ i = a),
      ∑ b' ∈ Finset.univ.filter (fun i => θ i = b), edgeOneForm a' b' := by
  simp only [edgeOneForm, Finset.sum_sub_distrib]
  rw [map_sub, map_mul, map_mul, pullback_function, pullback_function, pullback_functionD,
    pullback_functionD, coordinateMap_vertexCoordinate, coordinateMap_vertexCoordinate, map_sum,
    map_sum, map_sum, map_sum, Finset.sum_mul_sum, Finset.sum_mul_sum]
  rw [Finset.sum_comm (s := Finset.univ.filter (fun i => θ i = b))]

end DerivedGeometry.PolynomialForm

namespace LanglandsStatement.FormalLine

open DerivedGeometry DerivedGeometry.DeRhamLine DerivedGeometry.PolynomialForm CommDGAlgCat

universe u

variable {k : Type u} [Field k]

/-- The coordinates in a basis of the first factor commute with maps of the second. -/
theorem coordinates_lTensor {ι V M M' : Type*} [DecidableEq ι] [AddCommGroup V] [Module k V]
    [AddCommGroup M]
    [Module k M] [AddCommGroup M'] [Module k M'] (b : Module.Basis ι k V) (f : M →ₗ[k] M')
    (x : V ⊗[k] M) (i : ι) :
    TensorProduct.equivFinsuppOfBasisLeft b (LinearMap.lTensor V f x) i =
      f (TensorProduct.equivFinsuppOfBasisLeft b x i) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add y z hy hz => simp [hy, hz]
  | tmul v w => simp

/-- A map that kills a tensor kills its coordinates. -/
theorem map_coordinates_eq_zero {ι V M M' : Type*} [DecidableEq ι] [AddCommGroup V] [Module k V]
    [AddCommGroup M]
    [Module k M] [AddCommGroup M'] [Module k M'] (b : Module.Basis ι k V) {f : M →ₗ[k] M'}
    {x : V ⊗[k] M} (h : LinearMap.lTensor V f x = 0) (i : ι) :
    f (TensorProduct.equivFinsuppOfBasisLeft b x i) = 0 := by
  rw [← coordinates_lTensor, h, map_zero, Finsupp.zero_apply]

/-- A tensor is the sum of the basis times its coordinates. -/
theorem eq_sum_basis_tmul_coordinates {ι V M : Type*} [DecidableEq ι] [AddCommGroup V] [Module k V]
    [AddCommGroup M] [Module k M] (b : Module.Basis ι k V) (x : V ⊗[k] M) :
    x = ∑ i ∈ (TensorProduct.equivFinsuppOfBasisLeft b x).support,
      b i ⊗ₜ[k] TensorProduct.equivFinsuppOfBasisLeft b x i :=
  ((TensorProduct.equivFinsuppOfBasisLeft b).symm_apply_apply x).symm.trans
    (TensorProduct.equivFinsuppOfBasisLeft_symm_apply b _)

variable (C N : Type u) [CommRing C] [Algebra k C] [AddCommGroup N]
  [Module k N] [Module C N] [Module Cᵐᵒᵖ N] [IsCentralScalar C N] [IsScalarTower k C N]

/-- The part in the module of an element of the extension. -/
abbrev extensionSnd : (squareZeroShift k C N 2).obj.carrier →ₗ[k] N where
  toFun x := TrivSqZeroExt.snd x
  map_add' x y := TrivSqZeroExt.snd_add x y
  map_smul' a x := TrivSqZeroExt.snd_smul a x

/-- The forms with values in the module of an element with forms. -/
def extensionForms (n : ℕ) : ((tensorForms (squareZeroShift k C N 2)).obj (op ⦋n⦌)).obj.carrier
    →ₗ[k] N ⊗[k] PolynomialForm k n :=
  LinearMap.rTensor (PolynomialForm k n) (extensionSnd C N) ∘ₗ
    (formsCoefficients (squareZeroShift k C N 2) n).toLinearMap

/-- The coefficients of a shift by two in one coordinate. -/
abbrev shiftTuples : SimplicialObject (ModuleCat.{u + 1} k) :=
  kernelTuples (squareZeroShiftFst k C N 2) 1

/-- The forms with values in the module of a tuple. -/
def tupleForms (n : ℕ) :
    ((shiftTuples (k := k) C N).obj (op ⦋n⦌) : Type (u + 1)) →ₗ[k] N ⊗[k] PolynomialForm k n :=
  extensionForms C N n ∘ₗ (kernelForms (squareZeroShiftFst k C N 2) (op ⦋n⦌)).subtype ∘ₗ
    LinearMap.proj (0 : Fin 1) ∘ₗ ULift.moduleEquiv.toLinearMap

/-- The tuple of an element of the module and a closed two-form. -/
def shiftTuple {n : ℕ} (ν : N) (w : PolynomialForm k n) (hw : w ∈ deg k n (-2))
    (hdw : PolynomialForm.d w = 0) : ((shiftTuples (k := k) C N).obj (op ⦋n⦌) : Type (u + 1)) :=
  ULift.up fun _ => ⟨shiftForm C N n ν w, shiftForm_mem C N ν hw hdw⟩

/-- The forms of such a tuple. -/
theorem tupleForms_shiftTuple {n : ℕ} (ν : N) (w : PolynomialForm k n) (hw : w ∈ deg k n (-2))
    (hdw : PolynomialForm.d w = 0) :
    tupleForms C N n (shiftTuple C N ν w hw hdw) = ν ⊗ₜ[k] w := by
  change LinearMap.rTensor _ (extensionSnd C N) (formsCoefficients (squareZeroShift k C N 2) n
    (shiftForm C N n ν w)) = _
  rw [shiftForm, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]
  exact congrArg (· ⊗ₜ[k] w) (TrivSqZeroExt.snd_inr C ν)

/-- A tuple is known by its forms. -/
theorem tupleForms_injective (n : ℕ) : Function.Injective (tupleForms (k := k) C N n) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  refine ULift.down_injective (funext fun i => Subtype.ext ?_)
  obtain rfl : i = 0 := Subsingleton.elim _ _
  let X := squareZeroShift k C N 2
  let p := squareZeroShiftFst k C N 2
  let K := LinearMap.ker p.hom.toAlgHom.toLinearMap
  obtain ⟨-, -, h₃⟩ := mem_kernelCycles.1 (x.down 0).2
  obtain ⟨v, hv⟩ := (Module.Flat.rTensor_exact (PolynomialForm k n)
    (LinearMap.exact_subtype_ker_map p.hom.toAlgHom.toLinearMap)
      (formsCoefficients X n (x.down 0).1)).1 ((formsCoefficients_tensorFormsHom p _).symm.trans
        ((congrArg (formsCoefficients _ n) h₃).trans (map_zero _)))
  have hK : Function.Injective (extensionSnd (k := k) C N ∘ₗ K.subtype) := by
    intro a b h
    exact Subtype.ext (TrivSqZeroExt.ext
      ((LinearMap.mem_ker.1 a.2).trans (LinearMap.mem_ker.1 b.2).symm) h)
  have hv0 : LinearMap.rTensor (PolynomialForm k n) (extensionSnd C N ∘ₗ K.subtype) v = 0 := by
    rw [LinearMap.rTensor_comp_apply, hv]
    exact hx
  obtain rfl : v = 0 := Module.Flat.rTensor_preserves_injective_linearMap _ hK
    (hv0.trans (map_zero _).symm)
  refine (formsCoefficients X n).injective ?_
  rw [← hv, map_zero]
  exact (map_zero _).symm

/-- The forms move with the simplicial operators. -/
theorem tupleForms_map {m n : ℕ} (θ : ⦋m⦌ ⟶ ⦋n⦌)
    (x : ((shiftTuples (k := k) C N).obj (op ⦋n⦌) : Type (u + 1))) :
    tupleForms C N m ((shiftTuples C N).map θ.op x) =
      LinearMap.lTensor N (pullback θ.toOrderHom).toLinearMap (tupleForms C N n x) := by
  let X := squareZeroShift k C N 2
  suffices h : ∀ y, extensionForms C N m (((tensorForms X).map θ.op).hom.toAlgHom
      ((formsCoefficients X n).symm y)) = LinearMap.lTensor N (pullback θ.toOrderHom).toLinearMap
        (extensionForms C N n ((formsCoefficients X n).symm y)) by
    have e := h (formsCoefficients X n (x.down 0).1)
    rw [LinearEquiv.symm_apply_apply] at e
    exact e
  intro y
  induction y using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add y z hy hz => simp only [map_add, hy, hz]
  | tmul s w =>
    have e : ((tensorForms X).map θ.op).hom.toAlgHom (formTerm X n s w) =
        formTerm X m s (pullback θ.toOrderHom w) :=
      CommDGAlgCat.tensorMapLinear_tm (𝟙 X) ((polynomialForms k).map θ.op) s w
    change extensionForms C N m (((tensorForms X).map θ.op).hom.toAlgHom (formTerm X n s w)) =
      LinearMap.lTensor N _ (extensionForms C N n (formTerm X n s w))
    rw [e]
    simp only [extensionForms, LinearMap.comp_apply, LinearEquiv.coe_coe]
    rfl

/-- A functional takes the forms to the form that it makes of the tuple. -/
theorem lid_rTensor_tupleForms (μ : N →ₗ[k] k) (n : ℕ)
    (x : ((shiftTuples (k := k) C N).obj (op ⦋n⦌) : Type (u + 1))) :
    TensorProduct.lid k _ (LinearMap.rTensor (PolynomialForm k n) μ (tupleForms C N n x)) =
      formValue C N μ n (x.down 0).1 := by
  change TensorProduct.lid k _ (LinearMap.rTensor _ μ (LinearMap.rTensor _ (extensionSnd C N)
    (formsCoefficients _ n (x.down 0).1))) = _
  rw [← LinearMap.rTensor_comp_apply]
  rfl

variable (l : PolynomialForm k 2 →ₗ[k] k)

/-- The value of a tuple on the triangle. -/
def tupleValue : ((shiftTuples (k := k) C N).obj (op ⦋2⦌) : Type (u + 1)) →ₗ[k] N :=
  (TensorProduct.rid k N).toLinearMap ∘ₗ LinearMap.lTensor N l ∘ₗ tupleForms C N 2

/-- The value of the tuple of a form. -/
theorem tupleValue_shiftTuple (ν : N) (w : PolynomialForm k 2) (hw : w ∈ deg k 2 (-2))
    (hdw : PolynomialForm.d w = 0) :
    tupleValue C N l (shiftTuple C N ν w hw hdw) = l w • ν := by
  simp [tupleValue, tupleForms_shiftTuple]

/-- The tuples with all values zero. -/
def valueless (d : SimplexCategoryᵒᵖ) :
    Submodule k ((shiftTuples (k := k) C N).obj d : Type (u + 1)) :=
  ⨅ θ : d ⟶ op ⦋2⦌, LinearMap.ker (tupleValue C N l ∘ₗ ((shiftTuples C N).map θ).hom)

variable {C N l} in
/-- Membership. -/
theorem mem_valueless {d : SimplexCategoryᵒᵖ}
    {x : ((shiftTuples (k := k) C N).obj d : Type (u + 1))} :
    x ∈ valueless C N l d ↔
      ∀ θ : d ⟶ op ⦋2⦌, tupleValue C N l ((shiftTuples C N).map θ x) = 0 := by
  simp only [valueless, Submodule.mem_iInf]
  rfl

/-- **The simplicial module of tuples with all values zero.** -/
def valuelessTuples : SimplicialObject (ModuleCat.{u + 1} k) where
  obj d := ModuleCat.of k (valueless C N l d)
  map {d d'} θ := ModuleCat.ofHom (((shiftTuples C N).map θ).hom.restrict fun x hx =>
    mem_valueless.2 fun ψ => by
      rw [← mem_valueless.1 hx (θ ≫ ψ), Functor.map_comp]
      rfl)
  map_id d := ModuleCat.hom_ext (LinearMap.ext fun x => Subtype.ext
    (ConcreteCategory.congr_hom ((shiftTuples C N).map_id d) x.1))
  map_comp θ θ' := ModuleCat.hom_ext (LinearMap.ext fun x => Subtype.ext
    (ConcreteCategory.congr_hom ((shiftTuples C N).map_comp θ θ') x.1))

/-- They lie in the tuples. -/
def valuelessIncl : valuelessTuples C N l ⟶ shiftTuples (k := k) C N where
  app d := ModuleCat.ofHom (valueless C N l d).subtype
  naturality _ _ _ := rfl

variable [Algebra ℚ k] {l}

/-- **A faceless tuple without values is the face `0` of one without values and other faces.** -/
theorem exists_valueless_filler (hl : l (pairForm k (1 : Fin 3) 2) = 1)
    (hl' : ∀ w ∈ deg k 3 (-2), PolynomialForm.d w = 0 →
      l (pullback (Fin.succAbove (0 : Fin 4)) w) - l (pullback (Fin.succAbove (1 : Fin 4)) w) +
        l (pullback (Fin.succAbove (2 : Fin 4)) w) -
        l (pullback (Fin.succAbove (3 : Fin 4)) w) = 0)
    (n : ℕ) (x : ((valuelessTuples C N l).obj (op ⦋n⦌) : Type (u + 1)))
    (hx : ∀ (m : ℕ) (h : n = m + 1) (j : Fin (m + 2)),
      (valuelessTuples C N l).δ j ((h ▸ x :
        ((valuelessTuples C N l).obj (op ⦋m + 1⦌) : Type (u + 1)))) = 0) :
    ∃ y : ((valuelessTuples C N l).obj (op ⦋n + 1⦌) : Type (u + 1)),
      (valuelessTuples C N l).δ 0 y = x ∧
      ∀ j : Fin (n + 2), j ≠ 0 → (valuelessTuples C N l).δ j y = 0 := by
  classical
  let x' : ((shiftTuples (k := k) C N).obj (op ⦋n⦌) : Type (u + 1)) := x.1
  let b := Module.Basis.ofVectorSpace k N
  let w := TensorProduct.equivFinsuppOfBasisLeft b (tupleForms C N n x')
  let s := w.support
  have hs : tupleForms C N n x' = ∑ i ∈ s, b i ⊗ₜ[k] w i := eq_sum_basis_tmul_coordinates b _
  have hwμ : ∀ i, w i = formValue C N (b.coord i) n (x'.down 0).1 := fun i =>
    (TensorProduct.equivFinsuppOfBasisLeft_apply b _ i).trans (lid_rTensor_tupleForms C N _ n x')
  obtain ⟨h₁, h₂, -⟩ := mem_kernelCycles.1 (x'.down 0).2
  have hw : ∀ i, w i ∈ deg k n (-2) ∧ PolynomialForm.d (w i) = 0 := fun i => by
    rw [hwμ i]
    exact ⟨formValue_mem_deg C N _ h₁,
      (formValue_d C N _ n _).symm.trans ((congrArg _ h₂).trans (map_zero _))⟩
  have hwl : ∀ (i) (θ : ⦋2⦌ ⟶ ⦋n⦌), l (pullback θ.toOrderHom (w i)) = 0 := fun i θ => by
    refine map_coordinates_eq_zero b (f := l ∘ₗ (pullback θ.toOrderHom).toLinearMap) ?_ i
    refine (TensorProduct.rid k N).injective ?_
    rw [map_zero, LinearMap.lTensor_comp_apply, ← tupleForms_map]
    exact mem_valueless.1 x.2 θ.op
  have hwf : ∀ i, HasNoFaces (A := formsTensor k k) ((1 : k) ⊗ₜ[k] w i) := fun i => by
    cases n with
    | zero => trivial
    | succ m =>
      intro j
      have h0 : pullback j.succAbove (w i) = 0 := by
        refine map_coordinates_eq_zero b (f := (pullback j.succAbove).toLinearMap) ?_ i
        refine (tupleForms_map C N (SimplexCategory.δ j) x').symm.trans ?_
        exact (congrArg (tupleForms C N m) (congrArg Subtype.val (hx m rfl j))).trans (map_zero _)
      exact (LinearMap.lTensor_tmul k _ 1 (w i)).trans
        ((congrArg ((1 : k) ⊗ₜ[k] ·) h0).trans (TensorProduct.tmul_zero _ _))
  have hlift : ∀ i, ∃ W, ∃ (hW : W ∈ deg k (n + 1) (-2)) (hdW : PolynomialForm.d W = 0),
      (i ∈ s → pullback (Fin.succAbove (0 : Fin (n + 2))) W = w i) ∧
      (∀ j : Fin (n + 2), j ≠ 0 → pullback j.succAbove W = 0) ∧
      ∀ θ : ⦋2⦌ ⟶ ⦋n + 1⦌, l (pullback θ.toOrderHom W) = 0 := fun i => by
    by_cases hi : i ∈ s
    swap
    · exact ⟨0, zero_mem _, map_zero _, fun h => absurd h hi, fun j _ => map_zero _,
        fun θ => by rw [map_zero, map_zero]⟩
    by_cases hn : n ≤ 1
    · refine ⟨0, zero_mem _, map_zero _, fun _ => ?_, fun j _ => map_zero _,
        fun θ => by rw [map_zero, map_zero]⟩
      rw [map_zero]
      obtain h | ⟨q, hq, h⟩ := mem_deg_iff.1 (hw i).1
      · exact h.symm
      · rw [form_eq_bot (by omega)] at h
        exact ((Submodule.mem_bot k).1 h).symm
    obtain ⟨W, hW, hdW, hW0, hWj⟩ :=
      exists_faceZero_closed hl hl' (hw i).1 (hw i).2 (hwf i) (hwl i)
    refine ⟨W, hW, hdW, fun _ => hW0, hWj, fun θ => ?_⟩
    obtain ⟨j, hj⟩ : ∃ j : Fin (n + 2), ∀ a, θ.toOrderHom a ≠ j := by
      by_contra hne
      have hsurj : Function.Surjective θ.toOrderHom := by
        simpa [Function.Surjective] using hne
      have := Fintype.card_le_of_surjective _ hsurj
      simp at this
      omega
    choose g hg using fun a => Fin.exists_succAbove_eq (hj a)
    have hgm : Monotone g := fun a c hac => j.strictMono_succAbove.le_iff_le.1 (by
      rw [hg, hg]; exact θ.toOrderHom.monotone hac)
    let θ' : ⦋2⦌ ⟶ ⦋n⦌ := SimplexCategory.Hom.mk ⟨g, hgm⟩
    have hθ : (θ.toOrderHom : Fin 3 → Fin (n + 2)) = j.succAbove ∘ θ'.toOrderHom :=
      funext fun a => (hg a).symm
    rw [hθ, pullback_comp, AlgHom.comp_apply]
    by_cases h0 : j = 0
    · rw [h0, hW0]
      exact hwl i θ'
    · rw [hWj j h0, map_zero, map_zero]
  choose W hW hdW hW0 hWj hWl using hlift
  let y : ((shiftTuples (k := k) C N).obj (op ⦋n + 1⦌) : Type (u + 1)) :=
    ∑ i ∈ s, shiftTuple C N (b i) (W i) (hW i) (hdW i)
  have hy : tupleForms C N (n + 1) y = ∑ i ∈ s, b i ⊗ₜ[k] W i := by
    simp only [y, map_sum, tupleForms_shiftTuple]
  refine ⟨⟨y, mem_valueless.2 fun θ => ?_⟩, Subtype.ext (tupleForms_injective C N n ?_),
    fun j hj => Subtype.ext (tupleForms_injective C N n ?_)⟩
  · change TensorProduct.rid k N (LinearMap.lTensor N l (tupleForms C N 2
      ((shiftTuples C N).map θ.unop.op y))) = 0
    rw [tupleForms_map, hy, map_sum, map_sum, map_sum]
    exact Finset.sum_eq_zero fun i _ => by simp [hWl]
  · refine (tupleForms_map C N (SimplexCategory.δ 0) y).trans ?_
    rw [hy, map_sum]
    refine Eq.trans (Finset.sum_congr rfl fun i hi => ?_) hs.symm
    exact (LinearMap.lTensor_tmul _ _ _ _).trans (congrArg (b i ⊗ₜ[k] ·) (hW0 i hi))
  · refine (tupleForms_map C N (SimplexCategory.δ j) y).trans ?_
    rw [hy, map_sum]
    refine Eq.trans ?_ (map_zero (tupleForms C N n)).symm
    refine Finset.sum_eq_zero fun i _ => ?_
    exact (LinearMap.lTensor_tmul _ _ _ _).trans
      ((congrArg (b i ⊗ₜ[k] ·) (hWj i j hj)).trans (TensorProduct.tmul_zero _ _))

section Edges

variable {n : ℕ}

/-- The closed two-form between zero and the form of a pair along a map to the interval. -/
def edgeForm (w : Fin (n + 1) → Fin 2) (a b : Fin (n + 1)) : PolynomialForm k n :=
  (2 : k)⁻¹ • PolynomialForm.d
    (pullback w (function (vertexCoordinate (k := k) (1 : Fin 2))) * edgeOneForm a b)

omit [Algebra ℚ k] in
/-- It has exterior degree two. -/
theorem edgeForm_mem (w : Fin (n + 1) → Fin 2) (a b : Fin (n + 1)) :
    edgeForm (k := k) w a b ∈ deg k n (-2) := by
  have h := d_mem_deg (deg_mul_mem
    (pullback_mem_deg w (function_mem (k := k) (vertexCoordinate (1 : Fin 2))))
    (edgeOneForm_mem (k := k) a b))
  exact Submodule.smul_mem _ _ (by simpa using h)

omit [Algebra ℚ k] in
/-- It is closed. -/
theorem d_edgeForm (w : Fin (n + 1) → Fin 2) (a b : Fin (n + 1)) :
    PolynomialForm.d (edgeForm (k := k) w a b) = 0 := by
  rw [edgeForm, map_smul, d_d, smul_zero]

omit [Algebra ℚ k] in
/-- It pulls back to the sum over the lifts. -/
theorem pullback_edgeForm {m : ℕ} (θ : Fin (m + 1) → Fin (n + 1)) (w : Fin (n + 1) → Fin 2)
    (a b : Fin (n + 1)) :
    pullback θ (edgeForm (k := k) w a b) = ∑ a' ∈ Finset.univ.filter (fun i => θ i = a),
      ∑ b' ∈ Finset.univ.filter (fun i => θ i = b), edgeForm (w ∘ θ) a' b' := by
  simp only [edgeForm]
  rw [map_smul, pullback_d, map_mul, ← AlgHom.comp_apply, ← pullback_comp,
    pullback_edgeOneForm]
  simp only [Finset.mul_sum, map_sum, Finset.smul_sum]

omit [Algebra ℚ k] in
/-- At zero it vanishes. -/
theorem edgeForm_const_zero (a b : Fin (n + 1)) : edgeForm (k := k) (fun _ => 0) a b = 0 := by
  rw [edgeForm, pullback_function, coordinateMap_vertexCoordinate,
    Finset.filter_false_of_mem fun i _ => by decide, Finset.sum_empty, map_zero, zero_mul,
    map_zero, smul_zero]

/-- At one it is the form of the pair. -/
theorem edgeForm_const_one (a b : Fin (n + 1)) :
    edgeForm (k := k) (fun _ => 1) a b = pairForm k a b := by
  have h2 : (2 : k) ≠ 0 := by
    simpa using (map_ne_zero (algebraMap ℚ k)).2 (two_ne_zero (α := ℚ))
  rw [edgeForm, pullback_function, coordinateMap_vertexCoordinate,
    Finset.filter_true_of_mem fun i _ => rfl, sum_vertexCoordinate]
  have h1 : function (1 : MvPolynomial (Fin n) k) = (1 : PolynomialForm k n) :=
    map_one (IsScalarTower.toAlgHom k (MvPolynomial (Fin n) k) (PolynomialForm k n))
  rw [h1, one_mul, d_edgeOneForm, ← two_smul k, inv_smul_smul₀ h2]

/-- **The tuples between zero and the pairs.** -/
def edgeTuple (w : Fin (n + 1) → Fin 2) (a b : Fin (n + 1)) :
    N →ₗ[k] ((shiftTuples (k := k) C N).obj (op ⦋n⦌) : Type (u + 1)) where
  toFun ν := shiftTuple C N ν (edgeForm w a b) (edgeForm_mem w a b) (d_edgeForm w a b)
  map_add' ν ν' := tupleForms_injective C N n (by
    simp only [map_add, tupleForms_shiftTuple, TensorProduct.add_tmul])
  map_smul' c ν := tupleForms_injective C N n (by
    simp only [map_smul, tupleForms_shiftTuple, RingHom.id_apply, TensorProduct.smul_tmul'])

/-- They move to the sums over the lifts. -/
theorem map_edgeTuple {m : ℕ} (θ : ⦋m⦌ ⟶ ⦋n⦌) (w : Fin (n + 1) → Fin 2) (a b : Fin (n + 1)) :
    ((shiftTuples (k := k) C N).map θ.op).hom ∘ₗ edgeTuple C N w a b =
      ∑ a' ∈ Finset.univ.filter (fun i => θ.toOrderHom i = a),
        ∑ b' ∈ Finset.univ.filter (fun i => θ.toOrderHom i = b),
          edgeTuple C N (w ∘ θ.toOrderHom) a' b' := by
  refine LinearMap.ext fun ν => tupleForms_injective C N m ?_
  refine (tupleForms_map C N θ _).trans ?_
  simp only [LinearMap.sum_apply, map_sum]
  change LinearMap.lTensor N _ (tupleForms C N n
    (shiftTuple C N ν _ (edgeForm_mem w a b) (d_edgeForm w a b))) = _
  rw [tupleForms_shiftTuple, LinearMap.lTensor_tmul]
  refine (congrArg (ν ⊗ₜ[k] ·) (pullback_edgeForm θ.toOrderHom w a b)).trans ?_
  simp only [TensorProduct.tmul_sum]
  exact Finset.sum_congr rfl fun a' _ => Finset.sum_congr rfl fun b' _ =>
    (tupleForms_shiftTuple C N ν _ (edgeForm_mem _ a' b') (d_edgeForm _ a' b')).symm

omit [Algebra ℚ k] in
/-- At zero they vanish. -/
theorem edgeTuple_const_zero (a b : Fin (n + 1)) :
    edgeTuple (k := k) C N (fun _ => 0) a b = 0 :=
  LinearMap.ext fun ν => tupleForms_injective C N n
    ((tupleForms_shiftTuple C N ν _ (edgeForm_mem _ a b) (d_edgeForm _ a b)).trans (by
    rw [edgeForm_const_zero, TensorProduct.tmul_zero, LinearMap.zero_apply, map_zero]))

/-- Their values at one. -/
theorem tupleValue_edgeTuple_const_one (a b : Fin 3) (ν : N) :
    tupleValue C N l (edgeTuple C N (fun _ => 1) a b ν) = l (pairForm k a b) • ν := by
  refine (tupleValue_shiftTuple C N l ν _ (edgeForm_mem _ a b) (d_edgeForm _ a b)).trans ?_
  rw [edgeForm_const_one]

end Edges

end LanglandsStatement.FormalLine

end
