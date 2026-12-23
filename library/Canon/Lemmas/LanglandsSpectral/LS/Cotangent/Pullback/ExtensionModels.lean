import Canon.DerivedGeometry.CotangentSpace
import Canon.Lemmas.DerivedGeometry.AnimatedDG.StrictPoints
import Canon.Lemmas.LanglandsSpectral.LS.Cotangent.NormalisedCycles
import Canon.Lemmas.LanglandsSpectral.LS.Cotangent.Pullback.CycleClasses
import Mathlib.AlgebraicTopology.DoldKan.Equivalence

/-!
# Models of square-zero extensions by simplicial modules

An algebra `R` receives the extension by a simplicial `K`-module `M` when it receives `K` in
degree zero and the normalised chains of `M` with square-zero image, compatibly with the module
structure and the differential.  A normalised chain `c` of degree `p` then gives the degree-zero
cycle `± c ⊗ w_p ± dc ⊗ v_{p-1}`, with `w_p` the class of the simplex and `v_{p-1}` the form that
it bounds, and by Dold-Kan a map of simplicial algebras from `K ⊕ M` to the cycles of `R ⊗ Ω`.

## Main definitions and results

* `LanglandsSpectral.ExtensionModel`, `LanglandsSpectral.ExtensionModel.toCycles`.
* `LanglandsSpectral.ExtensionModel.toCycles_naturality`.
-/

universe u

open CategoryTheory Limits Simplicial Opposite AlgebraicTopology DirectSum DerivedGeometry
open AlgebraicTopology.NormalizedMooreComplex (objX)
open DerivedGeometry.PolynomialForm (relativeClass relativeLift)

attribute [local instance] rightModule isCentralScalar_rightModule squareZeroAlgebra

noncomputable section

namespace LanglandsSpectral

variable {k : Type u} [CommRing k] {K : CommAlgCat.{u} k}

/-- The normalised chains of a simplicial module, in natural degrees. -/
abbrev mooreChains (M : SimplicialObject (ModuleCat.{u} K)) : ChainComplex (ModuleCat.{u} K) ℕ :=
  (normalizedMooreComplex (ModuleCat.{u} K)).obj M

/-- `K` and the normalised chains of `M` in a dg algebra, the chains squaring to zero. -/
structure ExtensionModel (M : SimplicialObject (ModuleCat.{u} K)) (R : CommDGAlgCat.{u} k) where
  /-- The scalars, as cycles of degree zero. -/
  unit : K →ₐ[k] CommDGAlgCat.zeroCycles R
  /-- The chains. -/
  part : ∀ p : ℕ, (mooreChains M).X p →+ R.obj.carrier
  /-- A chain has its degree. -/
  part_mem : ∀ (p : ℕ) c, part p c ∈ R.obj.deg (p : ℤ)
  /-- The chains are compatible with the scalars. -/
  part_smul : ∀ (p : ℕ) (a : K) c, part p (a • c) = (unit a).1 * part p c
  /-- The chains of degree zero are cycles. -/
  d_part_zero : ∀ c, R.obj.d (part 0 c) = 0
  /-- The differential is that of the normalised chains. -/
  d_part : ∀ (p : ℕ) c, R.obj.d (part (p + 1) c) = part p (((mooreChains M).d (p + 1) p).hom c)
  /-- The chains square to zero. -/
  part_mul_part : ∀ (p q : ℕ) c c', part p c * part q c' = 0

/-- The signs `(-1) ^ (p * (p + 1) / 2)`. -/
def chainSign (p : ℕ) : ℤ := match p with
  | 0 => 1
  | p + 1 => ((((p : ℤ) + 1).negOnePow : ℤˣ) : ℤ) * chainSign p

/-- The signs square to one. -/
theorem chainSign_mul_self (p : ℕ) : chainSign p * chainSign p = 1 := by
  induction p with
  | zero => rfl
  | succ p ih =>
    rw [chainSign, mul_mul_mul_comm, ih, mul_one, ← Units.val_mul, Int.units_mul_self,
      Units.val_one]

/-- Consecutive signs differ by the sign of the degree. -/
theorem chainSign_succ (p : ℕ) :
    chainSign (p + 1) + chainSign p * (((p : ℤ).negOnePow : ℤˣ) : ℤ) = 0 := by
  rw [chainSign, Int.negOnePow_succ, Units.val_neg]
  ring

namespace ExtensionModel

variable {M : SimplicialObject (ModuleCat.{u} K)} {R : CommDGAlgCat.{u} k}
  (E : ExtensionModel M R)

/-- The scalars among the cycles of forms. -/
def scalars (d : SimplexCategoryᵒᵖ) : K →ₐ[k] (cycleAlgebra R).obj d :=
  (CommDGAlgCat.zeroCyclesMap ((constIncl R).app d)).comp E.unit

/-- The scalars are constant. -/
theorem map_scalars {d d' : SimplexCategoryᵒᵖ} (θ : d ⟶ d') (a : K) :
    ((cycleAlgebra R).map θ).hom (E.scalars d a) = E.scalars d' a := by
  refine Subtype.ext (p := fun z => z ∈ CommDGAlgCat.zeroCycles ((tensorForms R).obj d')) ?_
  exact congrArg (fun f : R ⟶ (tensorForms R).obj d' => f.hom.toAlgHom (E.unit a).1)
    (((constIncl R).naturality θ).symm.trans (Category.id_comp _))

/-- The forms with coefficients in the chains. -/
def partForms (d : SimplexCategoryᵒᵖ) : Submodule k (formsAlg R d).carrier :=
  Submodule.span k {x | ∃ (p : ℕ) (c : (mooreChains M).X p) (j : ℤ)
    (w : ((polynomialForms k).obj d).obj.carrier), w ∈ ((polynomialForms k).obj d).obj.deg j ∧
      CommDGAlgCat.tm (E.part p c) w = x}

/-- Forms with coefficients in the chains square to zero. -/
theorem mul_eq_zero_of_mem_partForms {d : SimplexCategoryᵒᵖ} {x y : (formsAlg R d).carrier}
    (hx : x ∈ E.partForms d) (hy : y ∈ E.partForms d) : x * y = 0 := by
  induction hx using Submodule.span_induction with
  | zero => exact zero_mul _
  | add x x' _ _ hx hx' => rw [add_mul, hx, hx', add_zero]
  | smul a x _ hx => rw [Algebra.smul_mul_assoc, hx, smul_zero]
  | mem x hx =>
    induction hy using Submodule.span_induction with
    | zero => exact mul_zero _
    | add y y' _ _ hy hy' => rw [mul_add, hy, hy', add_zero]
    | smul a y _ hy => rw [Algebra.mul_smul_comm, hy, smul_zero]
    | mem y hy =>
      obtain ⟨p, c, j, w, hw, rfl⟩ := hx
      obtain ⟨q, c', i, w', -, rfl⟩ := hy
      refine (CommDGAlgCat.tm_mul (E.part p c) w' hw (E.part_mem q c')).trans ?_
      rw [E.part_mul_part, CommDGAlgCat.zero_tm, smul_zero]
      rfl

/-- Forms with coefficients in the chains are stable under pullback. -/
theorem map_mem_partForms {d d' : SimplexCategoryᵒᵖ} (θ : d ⟶ d') {x : (formsAlg R d).carrier}
    (hx : x ∈ E.partForms d) : (formsAlgMap R θ).toAlgHom x ∈ E.partForms d' := by
  induction hx using Submodule.span_induction with
  | zero => rw [map_zero]; exact zero_mem _
  | add x x' _ _ hx hx' => rw [map_add]; exact add_mem hx hx'
  | smul a x _ hx => rw [map_smul]; exact Submodule.smul_mem _ a hx
  | mem x hx =>
    obtain ⟨p, c, j, w, hw, rfl⟩ := hx
    exact Submodule.subset_span ⟨p, c, j, _, ((polynomialForms k).map θ).hom.map_mem hw,
      (CommDGAlgCat.tensorMapLinear_tm (𝟙 R) ((polynomialForms k).map θ) _ w).symm⟩

/-- A scalar times a form with one coefficient. -/
theorem scalars_mul_formTerm {n : ℕ} (a : K) (p : ℕ) (c : (mooreChains M).X p)
    (w : PolynomialForm k n) :
    Subtype.val (E.scalars (op ⦋n⦌) a : CommDGAlgCat.zeroCycles ((tensorForms R).obj (op ⦋n⦌))) *
      formTerm R n (E.part p c) w = formTerm R n (E.part p (a • c)) w := by
  refine (CommDGAlgCat.tm_mul (A := R) (B := (polynomialForms k).obj (op ⦋n⦌)) (E.unit a).1 w
    (SetLike.one_mem_graded _) (E.part_mem p c)).trans ?_
  rw [zero_mul, Int.negOnePow_zero, Units.val_one, one_smul]
  exact congrArg₂ CommDGAlgCat.tm (E.part_smul p a c).symm
    (one_mul (M := ((polynomialForms k).obj (op ⦋n⦌)).obj.carrier) w)

/-- Forms with coefficients in the chains are stable under the scalars. -/
theorem scalars_mul_mem_partForms {d : SimplexCategoryᵒᵖ} (a : K) {x : (formsAlg R d).carrier}
    (hx : x ∈ E.partForms d) :
    Subtype.val (E.scalars d a : CommDGAlgCat.zeroCycles ((tensorForms R).obj d)) * x ∈
      E.partForms d := by
  induction hx using Submodule.span_induction with
  | zero => rw [mul_zero]; exact zero_mem _
  | add x x' _ _ hx hx' => rw [mul_add]; exact add_mem hx hx'
  | smul b x _ hx => rw [Algebra.mul_smul_comm]; exact Submodule.smul_mem _ b hx
  | mem x hx =>
    obtain ⟨p, c, j, w, hw, rfl⟩ := hx
    exact Submodule.subset_span
      ⟨p, a • c, j, w, hw, (E.scalars_mul_formTerm (n := d.unop.len) a p c w).symm⟩

/-- The cycles of degree zero with coefficients in the chains. -/
def partCycles (d : SimplexCategoryᵒᵖ) :
    AddSubgroup ((additiveGroups (cycleAlgebra R)).obj d) where
  carrier := {z | cycleElt z ∈ E.partForms d}
  zero_mem' := zero_mem (E.partForms d)
  add_mem' hx hy := Submodule.add_mem (E.partForms d) hx hy
  neg_mem' hx := Submodule.neg_mem (E.partForms d) hx

/-- The scalars act on these cycles. -/
instance partCyclesModule (d : SimplexCategoryᵒᵖ) : Module K (E.partCycles d) where
  smul a z := ⟨(E.scalars d a * (show (cycleAlgebra R).obj d from z.1) : (cycleAlgebra R).obj d),
    E.scalars_mul_mem_partForms a z.2⟩
  one_smul z := Subtype.ext (show E.scalars d 1 * (show (cycleAlgebra R).obj d from z.1) = _ by
    rw [map_one, one_mul])
  mul_smul a b z := Subtype.ext (show E.scalars d (a * b) * (show (cycleAlgebra R).obj d from z.1) =
      E.scalars d a * (E.scalars d b * (show (cycleAlgebra R).obj d from z.1)) by
    rw [map_mul, mul_assoc])
  smul_zero a := Subtype.ext (mul_zero (E.scalars d a))
  smul_add a x y := Subtype.ext (mul_add (E.scalars d a) _ _)
  add_smul a b z := Subtype.ext (show E.scalars d (a + b) * (show (cycleAlgebra R).obj d from z.1) =
      E.scalars d a * (show (cycleAlgebra R).obj d from z.1) +
        E.scalars d b * (show (cycleAlgebra R).obj d from z.1) by rw [map_add, add_mul])
  zero_smul z := Subtype.ext (show E.scalars d 0 * (show (cycleAlgebra R).obj d from z.1) =
      (0 : (cycleAlgebra R).obj d) by rw [map_zero, zero_mul])

/-- These cycles, as a simplicial module. -/
def partModule : SimplicialObject (ModuleCat.{u} K) where
  obj d := ModuleCat.of K (E.partCycles d)
  map {d d'} θ := ModuleCat.ofHom
    { toFun := fun z => ⟨(additiveGroups (cycleAlgebra R)).map θ z.1, E.map_mem_partForms θ z.2⟩
      map_add' := fun x y => Subtype.ext (map_add ((additiveGroups (cycleAlgebra R)).map θ).hom _ _)
      map_smul' := fun a z => Subtype.ext (show ((cycleAlgebra R).map θ).hom
          (E.scalars d a * (show (cycleAlgebra R).obj d from z.1)) =
        E.scalars d' a * ((cycleAlgebra R).map θ).hom (show (cycleAlgebra R).obj d from z.1) by
        rw [map_mul, map_scalars]) }
  map_id d := ModuleCat.hom_ext (LinearMap.ext fun z =>
    Subtype.ext (Functor.map_id_apply (additiveGroups (cycleAlgebra R)) d z.1))
  map_comp θ θ' := ModuleCat.hom_ext (LinearMap.ext fun z =>
    Subtype.ext (Functor.map_comp_apply (additiveGroups (cycleAlgebra R)) θ θ' z.1))

/-- An element of the simplicial module, as a form. -/
abbrev partElt {d : SimplexCategoryᵒᵖ} (z : E.partModule.obj d) : (formsAlg R d).carrier :=
  cycleElt (Subtype.val (z : E.partCycles d))

/-- An element of the simplicial module is determined by its form. -/
theorem partElt_injective {d : SimplexCategoryᵒᵖ} :
    Function.Injective (E.partElt : E.partModule.obj d → _) :=
  fun _ _ h => Subtype.ext (cycleElt_injective h)

/-- The form of a normalised chain. -/
def chainForm (p : ℕ) : (mooreChains M).X p → (formsAlg R (op ⦋p⦌)).carrier := match p with
  | 0 => fun c => formTerm R 0 (E.part 0 c) (relativeClass k 0)
  | p + 1 => fun c =>
      chainSign (p + 1) • formTerm R (p + 1) (E.part (p + 1) c) (relativeClass k (p + 1)) +
      chainSign p • formTerm R (p + 1) (E.part p (((mooreChains M).d (p + 1) p).hom c))
        (relativeLift k p)

/-- The form of a chain of positive degree. -/
theorem chainForm_succ (p : ℕ) (c : (mooreChains M).X (p + 1)) :
    E.chainForm (p + 1) c =
      chainSign (p + 1) • formTerm R (p + 1) (E.part (p + 1) c) (relativeClass k (p + 1)) +
        chainSign p • formTerm R (p + 1) (E.part p (((mooreChains M).d (p + 1) p).hom c))
          (relativeLift k p) :=
  rfl

/-- The form of a chain of degree zero. -/
theorem chainForm_zero (c : (mooreChains M).X 0) :
    E.chainForm 0 c = formTerm R 0 (E.part 0 c) (relativeClass k 0) :=
  rfl

/-- It has coefficients in the chains. -/
theorem chainForm_mem_partForms (p : ℕ) (c : (mooreChains M).X p) :
    E.chainForm p c ∈ E.partForms (op ⦋p⦌) := by
  cases p with
  | zero => exact Submodule.subset_span ⟨0, c, _, _, PolynomialForm.relativeClass_mem k 0, rfl⟩
  | succ p =>
    refine add_mem (zsmul_mem (K := E.partForms (op ⦋p + 1⦌)) ?_ _)
      (zsmul_mem (K := E.partForms (op ⦋p + 1⦌)) ?_ _)
    · exact Submodule.subset_span ⟨_, c, _, _, PolynomialForm.relativeClass_mem k _, rfl⟩
    · exact Submodule.subset_span ⟨_, _, _, _, PolynomialForm.relativeLift_mem k p, rfl⟩

/-- It has degree zero. -/
theorem chainForm_mem_deg (p : ℕ) (c : (mooreChains M).X p) :
    E.chainForm p c ∈ (formsAlg R (op ⦋p⦌)).deg 0 := by
  have h₁ : ∀ q (c : (mooreChains M).X q), formTerm R q (E.part q c) (relativeClass k q) ∈
      (formsAlg R (op ⦋q⦌)).deg 0 := fun q c => by
    simpa using formTerm_mem R (E.part_mem q c) (PolynomialForm.relativeClass_mem k q)
  cases p with
  | zero => exact h₁ 0 c
  | succ p =>
    refine add_mem (zsmul_mem (h₁ _ c) _) (zsmul_mem ?_ _)
    simpa using formTerm_mem R (E.part_mem p _) (PolynomialForm.relativeLift_mem k p)

/-- Boundaries of chains are cycles. -/
theorem d_part_d (p : ℕ) (c : (mooreChains M).X (p + 1)) :
    R.obj.d (E.part p (((mooreChains M).d (p + 1) p).hom c)) = 0 := by
  rw [← E.d_part, R.obj.d_d]

/-- It is a cycle. -/
theorem d_chainForm (p : ℕ) (c : (mooreChains M).X p) :
    (formsAlg R (op ⦋p⦌)).d (E.chainForm p c) = 0 := by
  cases p with
  | zero =>
    rw [chainForm_zero, d_formTerm, E.d_part_zero, PolynomialForm.d_relativeClass, formTerm_zero,
      add_zero, formTerm, TensorProduct.zero_tmul, map_zero]
  | succ p =>
    rw [chainForm_succ, map_add, map_zsmul, map_zsmul, d_formTerm, d_formTerm,
      PolynomialForm.d_relativeClass, PolynomialForm.d_relativeLift, formTerm_zero, E.d_part,
      d_part_d, CommDGAlgCat.degreeSign_apply (E.part_mem p _)]
    simp only [formTerm, TensorProduct.zero_tmul, map_zero, add_zero, zero_add,
      ← TensorProduct.smul_tmul', map_zsmul, smul_smul]
    rw [← add_smul, chainSign_succ, zero_smul]

/-- A normalised chain, as an element of the simplicial module. -/
def chainElement (p : ℕ) : (mooreChains M).X p →ₗ[K] E.partModule _⦋p⦌ where
  toFun c := ⟨cycleOfElt (E.chainForm p c) (E.chainForm_mem_deg p c) (E.d_chainForm p c),
    E.chainForm_mem_partForms p c⟩
  map_add' c c' := E.partElt_injective (by
    show E.chainForm p (c + c') = E.chainForm p c + E.chainForm p c'
    cases p <;>
      simp only [chainForm_zero, chainForm_succ, map_add, formTerm, TensorProduct.add_tmul,
        smul_add]
    abel)
  map_smul' a c := E.partElt_injective (by
    show E.chainForm p (a • c) = Subtype.val
      (E.scalars (op ⦋p⦌) a : CommDGAlgCat.zeroCycles ((tensorForms R).obj (op ⦋p⦌))) *
        E.chainForm p c
    cases p with
    | zero => exact (E.scalars_mul_formTerm a 0 c _).symm
    | succ p => simp only [chainForm_succ, map_smul, mul_add, mul_smul_comm, scalars_mul_formTerm])

/-- On a cycle it is a signed multiple of the class. -/
theorem chainForm_of_d_eq_zero (p : ℕ) (c : (mooreChains M).X p)
    (hc : ∀ q (_ : p = q + 1), R.obj.d (E.part p c) = 0) :
    E.chainForm p c = chainSign p • formTerm R p (E.part p c) (relativeClass k p) := by
  cases p with
  | zero => exact (one_smul ℤ _).symm
  | succ p =>
    rw [chainForm_succ, ← E.d_part, hc p rfl]
    simp only [formTerm, TensorProduct.zero_tmul, map_zero, smul_zero, add_zero]

/-- The faces of the form of a chain. -/
theorem δ_chainForm (p : ℕ) (c : (mooreChains M).X (p + 1)) (j : Fin (p + 2)) :
    (formsAlgMap R (SimplexCategory.δ j).op).toAlgHom (E.chainForm (p + 1) c) =
      if j = 0 then E.chainForm p (((mooreChains M).d (p + 1) p).hom c) else 0 := by
  rw [chainForm_succ, map_add, map_zsmul, map_zsmul, formsAlgMap_δ_formTerm, formsAlgMap_δ_formTerm,
    PolynomialForm.pullback_relativeClass, formTerm_zero, smul_zero, zero_add]
  split_ifs with hj
  · subst hj
    rw [PolynomialForm.pullback_zero_relativeLift,
      E.chainForm_of_d_eq_zero p _ fun _ _ => E.d_part_d p c]
  · rw [PolynomialForm.pullback_relativeLift_of_ne k hj, formTerm_zero, smul_zero]

/-- The chain of a normalised element of `M`, as a normalised element of the simplicial module. -/
theorem factors_chainElement (p : ℕ) :
    (objX E.partModule p).Factors (ModuleCat.ofHom (E.chainElement p)) := by
  cases p with
  | zero => exact Subobject.top_factors _
  | succ p =>
    refine (Subobject.finset_inf_factors _).2 fun i _ => kernelSubobject_factors _ _ ?_
    refine ModuleCat.hom_ext (LinearMap.ext fun c => E.partElt_injective ?_)
    exact (E.δ_chainForm p c i.succ).trans (if_neg (Fin.succ_ne_zero i))

/-- The map of normalised chains. -/
def chainMap : mooreChains M ⟶ mooreChains E.partModule where
  f p := (objX E.partModule p).factorThru _ (E.factors_chainElement p)
  comm' := by
    rintro _ p (rfl : p + 1 = _)
    refine ModuleCat.hom_ext (LinearMap.ext fun c =>
      (ModuleCat.mono_iff_injective (objX E.partModule p).arrow).1 inferInstance ?_)
    have h₁ := congr($(arrow_normalizedMooreComplex_d E.partModule p)
      ((((objX E.partModule (p + 1)).factorThru _ (E.factors_chainElement (p + 1))).hom c)))
    have h₂ := congr($(Subobject.factorThru_arrow _ _ (E.factors_chainElement (p + 1))) c)
    have h₃ := congr($(Subobject.factorThru_arrow _ _ (E.factors_chainElement p))
      (((mooreChains M).d (p + 1) p).hom c))
    refine h₁.trans ((congrArg (E.partModule.δ 0).hom h₂).trans (Eq.trans ?_ h₃.symm))
    exact E.partElt_injective ((E.δ_chainForm p c 0).trans (if_pos rfl))

/-- Dold-Kan: normalised chains are fully faithful on simplicial modules. -/
instance isEquivalence_normalizedMooreComplex :
    (normalizedMooreComplex (ModuleCat.{u} K)).IsEquivalence :=
  inferInstanceAs (Abelian.DoldKan.equivalence (A := ModuleCat.{u} K)).functor.IsEquivalence

/-- The value of a map of simplicial modules on normalised chains. -/
theorem normalizedMooreComplex_map_arrow {N N' : SimplicialObject (ModuleCat.{u} K)} (φ : N ⟶ N')
    (p : ℕ) : ((normalizedMooreComplex (ModuleCat.{u} K)).map φ).f p ≫ (objX N' p).arrow =
      (objX N p).arrow ≫ φ.app (op ⦋p⦌) := by
  simp [normalizedMooreComplex_map]
  exact Subobject.factorThru_arrow _ _ _

/-- The module, in the cycles with coefficients in the chains. -/
def toPartModule : M ⟶ E.partModule :=
  (normalizedMooreComplex (ModuleCat.{u} K)).preimage E.chainMap

/-- On normalised elements it is the chain. -/
theorem toPartModule_arrow (p : ℕ) (c : (mooreChains M).X p) :
    E.partElt ((E.toPartModule.app (op ⦋p⦌)).hom ((objX M p).arrow.hom c)) = E.chainForm p c := by
  have h : ∀ φ : M ⟶ E.partModule, ((normalizedMooreComplex (ModuleCat.{u} K)).map φ).f p ≫
      (objX E.partModule p).arrow = (objX M p).arrow ≫ φ.app (op ⦋p⦌) := fun φ =>
    normalizedMooreComplex_map_arrow φ p
  have h' := h E.toPartModule
  rw [toPartModule, Functor.map_preimage] at h'
  exact congrArg E.partElt ((congr($h' c)).symm.trans
    (congr($(Subobject.factorThru_arrow _ _ (E.factors_chainElement p)) c)))

/-- The elements of `M`, as cycles of forms. -/
def moduleCycles (d : SimplexCategoryᵒᵖ) : M.obj d →+ (cycleAlgebra R).obj d :=
  AddMonoidHom.mk' (fun m => ((E.toPartModule.app d).hom m : E.partCycles d).1)
    fun m n => congrArg Subtype.val (map_add (E.toPartModule.app d).hom m n)

/-- The cycles of `M` are linear over the scalars. -/
theorem moduleCycles_smul (d : SimplexCategoryᵒᵖ) (a : K) (m : M.obj d) :
    E.moduleCycles d (a • m) = E.scalars d a * E.moduleCycles d m :=
  congrArg Subtype.val (map_smul (E.toPartModule.app d).hom a m)

/-- The cycles of `M` square to zero. -/
theorem moduleCycles_mul (d : SimplexCategoryᵒᵖ) (m n : M.obj d) :
    E.moduleCycles d m * E.moduleCycles d n = 0 :=
  Subtype.ext (p := fun z => z ∈ CommDGAlgCat.zeroCycles ((tensorForms R).obj d))
    (E.mul_eq_zero_of_mem_partForms ((E.toPartModule.app d).hom m : E.partCycles d).2
      ((E.toPartModule.app d).hom n : E.partCycles d).2)

/-- The cycles of `M` commute with simplicial operators. -/
theorem map_moduleCycles {d d' : SimplexCategoryᵒᵖ} (θ : d ⟶ d') (m : M.obj d) :
    ((cycleAlgebra R).map θ).hom (E.moduleCycles d m) = E.moduleCycles d' ((M.map θ).hom m) :=
  (congrArg Subtype.val (congr($(E.toPartModule.naturality θ) m))).symm

/-- On normalised elements it is the chain. -/
theorem moduleCycles_arrow (p : ℕ) (c : (mooreChains M).X p) :
    cycleElt (R := R) (d := op ⦋p⦌) (E.moduleCycles (op ⦋p⦌) ((objX M p).arrow.hom c)) =
      E.chainForm p c :=
  E.toPartModule_arrow p c

/-- **The map of simplicial algebras from the extension.** -/
def toCycles : M ⋙ squareZeroOfModule K ⟶ cycleAlgebra R where
  app d := CommAlgCat.ofHom
    { toFun := fun (x : TrivSqZeroExt K (M.obj d)) =>
        E.scalars d x.fst + E.moduleCycles d x.snd
      map_one' := by
        rw [TrivSqZeroExt.fst_one, TrivSqZeroExt.snd_one, map_one, map_zero, add_zero]
        rfl
      map_mul' := fun x y => by
        show E.scalars d (x.fst * y.fst) + E.moduleCycles d (x.fst • y.snd + y.fst • x.snd) =
          (E.scalars d x.fst + E.moduleCycles d x.snd) *
            (E.scalars d y.fst + E.moduleCycles d y.snd)
        rw [map_add, moduleCycles_smul, moduleCycles_smul, map_mul]
        linear_combination -(E.moduleCycles_mul d x.snd y.snd)
      map_zero' := by
        rw [TrivSqZeroExt.fst_zero, TrivSqZeroExt.snd_zero, map_zero, map_zero, add_zero]
        rfl
      map_add' := fun x y => by
        rw [TrivSqZeroExt.fst_add, TrivSqZeroExt.snd_add, map_add, map_add]
        abel
      commutes' := fun r => by
        show E.scalars d (algebraMap k K r) + E.moduleCycles d 0 = _
        rw [map_zero, add_zero, AlgHom.commutes]
        rfl }
  naturality d d' θ := CommAlgCat.hom_ext (AlgHom.ext fun (x : TrivSqZeroExt K (M.obj d)) => by
    show E.scalars d' (TrivSqZeroExt.map (M.map θ).hom x).fst +
        E.moduleCycles d' (TrivSqZeroExt.map (M.map θ).hom x).snd =
      ((cycleAlgebra R).map θ).hom (E.scalars d x.fst + E.moduleCycles d x.snd)
    rw [TrivSqZeroExt.fst_map, TrivSqZeroExt.snd_map, map_add, map_scalars, map_moduleCycles])

/-- The map is the sum on the two summands. -/
theorem toCycles_app {d : SimplexCategoryᵒᵖ} (x : TrivSqZeroExt K (M.obj d)) :
    (E.toCycles.app d).hom x = E.scalars d x.fst + E.moduleCycles d x.snd :=
  rfl

section Naturality

variable {M' : SimplicialObject (ModuleCat.{u} K)} {R' : CommDGAlgCat.{u} k}
  (E' : ExtensionModel M' R') (f : M ⟶ M') (g : R ⟶ R')
  (hu : ∀ a, g.hom.toAlgHom (E.unit a).1 = (E'.unit a).1)
  (hp : ∀ p c, g.hom.toAlgHom (E.part p c) =
    E'.part p ((((normalizedMooreComplex (ModuleCat.{u} K)).map f).f p).hom c))

include hu in
/-- A map of models fixes the scalars. -/
theorem tensorFormsHom_scalars (d : SimplexCategoryᵒᵖ) (a : K) :
    ((cycleAlgebraMap g).app d).hom (E.scalars d a) = E'.scalars d a := by
  refine Subtype.ext (p := fun z => z ∈ CommDGAlgCat.zeroCycles ((tensorForms R').obj d)) ?_
  show (CommDGAlgCat.tensorMapLinear g (𝟙 _)) (CommDGAlgCat.tm (E.unit a).1 1) = _
  rw [CommDGAlgCat.tensorMapLinear_tm, hu]
  rfl

include hp in
/-- A map of models preserves forms with coefficients in the chains. -/
theorem tensorFormsHom_mem_partForms {d : SimplexCategoryᵒᵖ} {x : (formsAlg R d).carrier}
    (hx : x ∈ E.partForms d) :
    ((tensorFormsHom g).app d).hom.toAlgHom x ∈ E'.partForms d := by
  induction hx using Submodule.span_induction with
  | zero => rw [map_zero]; exact zero_mem _
  | add x x' _ _ hx hx' => rw [map_add]; exact add_mem hx hx'
  | smul a x _ hx => rw [map_smul]; exact Submodule.smul_mem _ a hx
  | mem x hx =>
    obtain ⟨p, c, j, w, hw, rfl⟩ := hx
    refine Submodule.subset_span
      ⟨p, (((normalizedMooreComplex (ModuleCat.{u} K)).map f).f p).hom c, j, w, hw, ?_⟩
    exact ((CommDGAlgCat.tensorMapLinear_tm g (𝟙 _) _ w).trans (by rw [hp]; rfl)).symm

include hp in
/-- A map of models carries forms of chains to forms of chains. -/
theorem tensorFormsHom_chainForm (p : ℕ) (c : (mooreChains M).X p) :
    ((tensorFormsHom g).app (op ⦋p⦌)).hom.toAlgHom (E.chainForm p c) =
      E'.chainForm p ((((normalizedMooreComplex (ModuleCat.{u} K)).map f).f p).hom c) := by
  have h : ∀ (q n : ℕ) (c : (mooreChains M).X q) (w : PolynomialForm k n),
      ((tensorFormsHom g).app (op ⦋n⦌)).hom.toAlgHom (formTerm R n (E.part q c) w) =
        formTerm R' n (E'.part q ((((normalizedMooreComplex (ModuleCat.{u} K)).map f).f q).hom c))
          w := fun q n c w =>
    (CommDGAlgCat.tensorMapLinear_tm g (𝟙 ((polynomialForms k).obj (op ⦋n⦌))) (E.part q c)
      w).trans (by rw [hp]; rfl)
  cases p with
  | zero => exact h 0 0 c _
  | succ p =>
    rw [chainForm_succ, chainForm_succ, map_add, map_zsmul, map_zsmul, h, h]
    have hd := congr($(((normalizedMooreComplex (ModuleCat.{u} K)).map f).comm (p + 1) p) c)
    rw [show ((mooreChains M').d (p + 1) p).hom
      ((((normalizedMooreComplex (ModuleCat.{u} K)).map f).f (p + 1)).hom c) = _ from hd]
    rfl

/-- The map of cycles with coefficients in the chains. -/
def partModuleMap : E.partModule ⟶ E'.partModule where
  app d := ModuleCat.ofHom
    { toFun := fun z => ⟨(algebraGroupMap (cycleAlgebraMap g)).app d (z : E.partCycles d).1,
        tensorFormsHom_mem_partForms E E' f g hp (z : E.partCycles d).2⟩
      map_add' := fun x y => Subtype.ext (map_add ((algebraGroupMap (cycleAlgebraMap g)).app d).hom
        _ _)
      map_smul' := fun a z => Subtype.ext (show ((cycleAlgebraMap g).app d).hom
          (E.scalars d a * (show (cycleAlgebra R).obj d from (z : E.partCycles d).1)) =
        E'.scalars d a * ((cycleAlgebraMap g).app d).hom
          (show (cycleAlgebra R).obj d from (z : E.partCycles d).1) by
        rw [map_mul, tensorFormsHom_scalars E E' g hu]) }
  naturality d d' θ := ModuleCat.hom_ext (LinearMap.ext fun z => Subtype.ext
    (NatTrans.naturality_apply (algebraGroupMap (cycleAlgebraMap g)) θ (z : E.partCycles d).1))

include hu hp in
/-- **The map from the extension is natural in the model.** -/
theorem toCycles_naturality :
    Functor.whiskerRight f (squareZeroOfModule K) ≫ E'.toCycles =
      E.toCycles ≫ cycleAlgebraMap g := by
  have h : f ≫ E'.toPartModule = E.toPartModule ≫ partModuleMap E E' f g hu hp := by
    refine (normalizedMooreComplex (ModuleCat.{u} K)).map_injective ?_
    refine HomologicalComplex.Hom.ext (funext fun p => ModuleCat.hom_ext (LinearMap.ext fun c =>
      (ModuleCat.mono_iff_injective (objX E'.partModule p).arrow).1 inferInstance ?_))
    rw [Functor.map_comp, Functor.map_comp, toPartModule, toPartModule, Functor.map_preimage,
      Functor.map_preimage]
    have h₁ := congr($(Subobject.factorThru_arrow _ _ (E'.factors_chainElement p))
      ((((normalizedMooreComplex (ModuleCat.{u} K)).map f).f p).hom c))
    have h₂ := congr($(normalizedMooreComplex_map_arrow (partModuleMap E E' f g hu hp) p)
      ((((objX E.partModule p).factorThru _ (E.factors_chainElement p))).hom c))
    have h₃ := congr($(Subobject.factorThru_arrow _ _ (E.factors_chainElement p)) c)
    refine h₁.trans (Eq.trans ?_ (h₂.trans
      (congrArg ((partModuleMap E E' f g hu hp).app (op ⦋p⦌)).hom h₃)).symm)
    exact E'.partElt_injective (tensorFormsHom_chainForm E E' f g hp p c).symm
  refine NatTrans.ext (funext fun d => CommAlgCat.hom_ext (AlgHom.ext
    fun (x : TrivSqZeroExt K (M.obj d)) => ?_))
  show E'.scalars d (TrivSqZeroExt.map (f.app d).hom x).fst +
      E'.moduleCycles d (TrivSqZeroExt.map (f.app d).hom x).snd =
    ((cycleAlgebraMap g).app d).hom (E.scalars d x.fst + E.moduleCycles d x.snd)
  rw [TrivSqZeroExt.fst_map, TrivSqZeroExt.snd_map, map_add, tensorFormsHom_scalars E E' g hu]
  exact congrArg (E'.scalars d x.fst + ·) (congrArg Subtype.val (congr(($h).app d x.snd)))

end Naturality

end ExtensionModel

end LanglandsSpectral

end
