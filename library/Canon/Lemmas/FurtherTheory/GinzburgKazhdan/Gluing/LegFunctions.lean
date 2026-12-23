/-
Balanced functions from linear forms on tensor products of lattices.
-/
import Canon.Lemmas.FurtherTheory.GinzburgKazhdan.Covariants.Cotangent
import Canon.Lemmas.FurtherTheory.GinzburgKazhdan.Gluing.Dictionary

/-!
# The functions of a leg

Let `B` be the tensor product of the lattices of a cyclic family over the factors `γ`.  A linear
form on `L(V) ⊗ B` gives for every vector of `V` a balanced function on `G^(Option γ) × S`, and so
does an equivariant map `B → L(V)` for every linear form on `V`, the new factor being read through
an involution of the group that is `-1` on the centralisers.

## Main definitions

* `FurtherTheory.GinzburgKazhdan.formFunction`: the functions of a form on `L(V) ⊗ B`.
* `FurtherTheory.GinzburgKazhdan.mapFunction`: the functions of an equivariant map `B → L(V)`.
-/

noncomputable section

open HopfAlgebra WithConv SatakeCategory TensorProduct

namespace FurtherTheory.GinzburgKazhdan

variable {G : ComplexAlgebraicGroup} {S : Set (Module.Dual ℂ G.LieAlg)} {α β γ : Type}

/-- A function on `S` is regular. -/
theorem sliceEval_mem_regularFunctions (r : SliceRing S) :
    (fun _ s ↦ sliceEval s r : (α → PointGroup G) → S → ℂ) ∈ regularFunctions S α := by
  obtain ⟨r, hr⟩ := r
  induction hr using Algebra.adjoin_induction with
  | mem r hr =>
    obtain ⟨ξ, rfl⟩ := hr
    exact linear_mem_regularFunctions ξ
  | algebraMap c => exact algebraMap_mem _ c
  | add r r' _ _ hr hr' => exact add_mem hr hr'
  | mul r r' _ _ hr hr' => exact mul_mem hr hr'

/-- A matrix coefficient of one factor is regular. -/
theorem coefficient_mem_regularFunctions (V : FDComod ℂ G.functions) (η : V →ₗ[ℂ] ℂ) (v : V)
    (a : α) : (fun g _ ↦ η (pointAct V (g a)⁻¹ v) : (α → PointGroup G) → S → ℂ) ∈
      regularFunctions S α := by
  simp only [apply_pointAct_inv]
  exact leg_mem_regularFunctions a _

section Unit

/-- The point of `G^(Option γ)` with the unit at the new factor. -/
def unitLeg (g : γ → PointGroup G) (a : Option γ) : PointGroup G :=
  a.elim 1 g

/-- The restriction of a regular function to the unit of the new factor is regular. -/
theorem unitLeg_mem_regularFunctions {F : (Option γ → PointGroup G) → S → ℂ}
    (hF : F ∈ regularFunctions S (Option γ)) :
    (fun g s ↦ F (unitLeg g) s) ∈ regularFunctions S γ :=
  comp_mem_regularFunctions (fun a f ↦ by
    cases a with
    | none => exact algebraMap_mem _ (Coalgebra.counit (R := ℂ) f)
    | some a => exact leg_mem_regularFunctions a f) hF

variable [DecidableEq γ]

/-- The derivatives of the restriction to the unit of the new factor. -/
theorem legDerivative_unitLeg (F : (Option γ → PointGroup G) → S → ℂ) (x : G.LieAlg) (a : γ)
    (g : γ → PointGroup G) (s : S) :
    legDerivative x a (fun g s ↦ F (unitLeg g) s) g s =
      legDerivative x (some a) F (unitLeg g) s := by
  refine congrArg (unitDerivative x) (funext fun h ↦ congrArg (F · s) (funext fun b ↦ ?_))
  cases b with
  | none => simp [unitLeg]
  | some b =>
    rcases eq_or_ne b a with rfl | hb
    · simp [unitLeg]
    · simp [unitLeg, hb]

/-- Moving the new factor to the unit. -/
theorem mulSingle_inv_mul (g : Option γ → PointGroup G) :
    Pi.mulSingle none (g none)⁻¹ * g = unitLeg (g ∘ some) :=
  funext fun a ↦ by cases a <;> simp [unitLeg]

end Unit

variable (hS : HasAbelianCentralisers S)

/-- The form on the lattice of `V` given by a linear form on `V`. -/
def latticeForm {V : FDComod ℂ G.functions} (η : V →ₗ[ℂ] ℂ) :
    Lattice hS V →ₗ[SliceRing S] SliceRing S :=
  Lattice.lift hS (Algebra.linearMap ℂ (SliceRing S) ∘ₗ η)

/-- Values of the form given by a linear form. -/
theorem sliceEval_latticeForm {V : FDComod ℂ G.functions} (η : V →ₗ[ℂ] ℂ) (z : Lattice hS V)
    (s : S) : sliceEval s (latticeForm hS η z) = η (Lattice.value hS V s z) := by
  rw [Lattice.sliceEval_apply, latticeForm, Lattice.lift_const]
  exact (sliceEval s).commutes _

/-- A multilinear form of the translates is a regular function. -/
theorem CyclicFamily.mem_regularFunctions [Fintype α] (C : CyclicFamily G α)
    (z : MultilinearMap (SliceRing S) (fun a ↦ Lattice hS (C.rep a)) (SliceRing S)) :
    (fun g s ↦ sliceEval s (z (C.translate hS g)) : (α → PointGroup G) → S → ℂ) ∈
      regularFunctions S α := by
  classical
  let b (a : α) := Module.finBasis ℂ (C.rep a)
  have h : (fun g s ↦ sliceEval s (z (C.translate hS g)) : (α → PointGroup G) → S → ℂ) =
      ∑ i : ∀ a, Fin (Module.finrank ℂ (C.rep a)),
        (∏ a, fun g _ ↦ (b a).coord (i a) (pointAct (C.rep a) (g a)⁻¹ (C.vec a))) *
        fun _ s ↦ sliceEval s (z fun a ↦ Lattice.const hS (C.rep a) (b a (i a))) := by
    funext g s
    have ht : C.translate hS g = fun a ↦ ∑ i, algebraMap ℂ (SliceRing S)
        ((b a).coord i (pointAct (C.rep a) (g a)⁻¹ (C.vec a))) •
          Lattice.const hS (C.rep a) (b a i) := funext fun a ↦ by
      simp only [algebraMap_smul, ← map_smul, ← map_sum]
      exact congrArg _ ((b a).sum_repr _).symm
    rw [ht, z.map_sum]
    simp only [z.map_smul_univ, smul_eq_mul, map_sum, map_mul, map_prod, AlgHom.commutes,
      Algebra.algebraMap_self_apply, Finset.sum_apply, Pi.mul_apply, Finset.prod_apply]
  rw [h]
  exact sum_mem fun i _ ↦ mul_mem (prod_mem fun a _ ↦
    coefficient_mem_regularFunctions _ _ _ a) (sliceEval_mem_regularFunctions _)

/-- The tensor product of the lattices of a cyclic family. -/
abbrev CyclicFamily.Tensor (C : CyclicFamily G γ) : Type :=
  ⨂[CentraliserAlgebra S] a, Lattice hS (C.rep a)

/-- The tensor product of the translates. -/
def CyclicFamily.point (C : CyclicFamily G γ) (g : γ → PointGroup G) : C.Tensor hS :=
  PiTensorProduct.tprod _ (C.translate hS g)

variable (S) in
/-- Every element of the centraliser of a point of `S` is the value of a section of the
centralisers. -/
def HasCentraliserSections : Prop :=
  ∀ (s : S) (x : G.LieAlg), (∀ y, s.1 ⁅x, y⁆ = 0) → ∃ ξ : centraliserSections S, valueAt s ξ.1 = x

section Option

variable [DecidableEq γ]

/-- Translations of one of the old factors. -/
theorem mul_mulSingle_some (g : Option γ → PointGroup G) (a : γ) (h : PointGroup G) :
    (g * Pi.mulSingle (some a) h : Option γ → PointGroup G) none = g none ∧
      (g * Pi.mulSingle (some a) h : Option γ → PointGroup G) ∘ some =
        (g ∘ some) * Pi.mulSingle a h := by
  refine ⟨by simp, funext fun b ↦ ?_⟩
  rcases eq_or_ne b a with rfl | hb
  · simp
  · simp [hb]

/-- Translations of the new factor. -/
theorem mul_mulSingle_none (g : Option γ → PointGroup G) (h : PointGroup G) :
    (g * Pi.mulSingle none h : Option γ → PointGroup G) none = g none * h ∧
      (g * Pi.mulSingle none h : Option γ → PointGroup G) ∘ some = g ∘ some :=
  ⟨by simp, funext fun b ↦ by simp⟩

variable [Algebra.Smooth ℂ G.functions]

/-- A regular function is balanced if its derivatives along the old factors are those along the
new one. -/
theorem mem_balancedFunctions_of_forall_some {F : (Option γ → PointGroup G) → S → ℂ}
    (hF : F ∈ regularFunctions S (Option γ))
    (h : ∀ (s : S) (x : G.LieAlg), (∀ y, s.1 ⁅x, y⁆ = 0) → ∀ g a,
      legDerivative x (some a) F g s = legDerivative x none F g s) :
    F ∈ balancedFunctions S (Option γ) := by
  refine ⟨hF, fun s x hx g a b ↦ ?_⟩
  have key (a : Option γ) : legDerivative x a F g s = legDerivative x none F g s := by
    cases a with
    | none => rfl
    | some a => exact h s x hx g a
  rw [key a, key b]

end Option

variable [Fintype γ] (C : CyclicFamily G γ) {V : FDComod ℂ G.functions}

variable {hS C} in
/-- The multilinear form of a linear form on the tensor product of a cyclic family. -/
def CyclicFamily.multi (y : C.Tensor hS →ₗ[SliceRing S] SliceRing S) :
    MultilinearMap (SliceRing S) (fun a ↦ Lattice hS (C.rep a)) (SliceRing S) :=
  y.compMultilinearMap
    ((PiTensorProduct.tprod (CentraliserAlgebra S)).restrictScalars (SliceRing S))

section Form

variable {hS C}
  (y : Lattice hS V ⊗[CentraliserAlgebra S] C.Tensor hS →ₗ[SliceRing S] SliceRing S)

/-- The value of a form on the lattice of `V` at a point, for an element of the tensor product. -/
def valueForm (t : C.Tensor hS) (s : S) : V →ₗ[ℂ] ℂ :=
  (sliceEval s).toLinearMap ∘ₗ (leftForm y t).restrictScalars ℂ ∘ₗ Lattice.const hS V

/-- The function of a form on the lattice of `V` and the tensor product of a cyclic family, for a
vector of `V`. -/
def formFunction (v : V) (g : Option γ → PointGroup G) (s : S) : ℂ :=
  valueForm y (C.point hS (g ∘ some)) s (pointAct V (g none)⁻¹ v)

/-- The function of a form is regular. -/
theorem formFunction_mem_regularFunctions (v : V) :
    formFunction y v ∈ regularFunctions S (Option γ) := by
  let b := Module.finBasis ℂ V
  have h : formFunction y v = ∑ i, (fun g _ ↦ b.coord i (pointAct V (g none)⁻¹ v)) *
      fun g s ↦ sliceEval s (CyclicFamily.multi (rightForm y (Lattice.const hS V (b i)))
        (C.translate hS (g ∘ some))) := by
    funext g s
    rw [formFunction, ← b.sum_repr (pointAct V (g none)⁻¹ v), map_sum]
    simp only [map_smul, smul_eq_mul, Finset.sum_apply, Pi.mul_apply, b.coord_apply]
    rfl
  rw [h]
  exact sum_mem fun i _ ↦ mul_mem (coefficient_mem_regularFunctions _ _ _ none)
    (comp_mem_regularFunctions (fun a f ↦ leg_mem_regularFunctions (some a) f)
      (C.mem_regularFunctions hS _))

variable [Algebra.Smooth ℂ G.functions] [DecidableEq γ]

/-- The function of a form is balanced. -/
theorem formFunction_mem_balancedFunctions (hsec : HasCentraliserSections S) (v : V) :
    formFunction y v ∈ balancedFunctions S (Option γ) := by
  refine mem_balancedFunctions_of_forall_some (formFunction_mem_regularFunctions y v)
    fun s x hx g a ↦ ?_
  obtain ⟨ξ, rfl⟩ := hsec s x hx
  set w := pointAct V (g none)⁻¹ v with hw
  set t := C.point hS (g ∘ some) with ht
  let ξ' := SymmetricAlgebra.ι (SliceRing S) (centraliserSections S) ξ
  have h₁ : legDerivative (valueAt s ξ.1) (some a) (formFunction y v) g s =
      -sliceEval s (leftForm y t (ξ' • Lattice.const hS V w)) := by
    have h := C.legDerivative_eq hS (CyclicFamily.multi (rightForm y (Lattice.const hS V w)))
      (fun _ _ ↦ rfl) ξ a (g ∘ some) s
    have h' : CyclicFamily.multi (rightForm y (Lattice.const hS V w)) (Function.update
        (C.translate hS (g ∘ some)) a (ξ' • C.translate hS (g ∘ some) a)) =
          leftForm y t (ξ' • Lattice.const hS V w) := by
      refine congrArg y ?_
      refine (congrArg (Lattice.const hS V w ⊗ₜ[CentraliserAlgebra S] ·)
        ((PiTensorProduct.tprod (CentraliserAlgebra S)).map_update_smul _ a ξ' _)).trans ?_
      rw [Function.update_eq_self, ← smul_tmul]
      rfl
    rw [h'] at h
    refine Eq.trans (congrArg (unitDerivative _) (funext fun h ↦ ?_)) h
    rw [formFunction, (mul_mulSingle_some g a h).1, (mul_mulSingle_some g a h).2]
    rfl
  have h₂ : legDerivative (valueAt s ξ.1) none (formFunction y v) g s =
      -sliceEval s (leftForm y t (ξ' • Lattice.const hS V w)) := by
    have h : (fun h ↦ formFunction y v (g * Pi.mulSingle none h) s) =
        fun h ↦ valueForm y t s (pointAct V h⁻¹ w) := funext fun h ↦ by
      rw [formFunction, (mul_mulSingle_none g h).1, (mul_mulSingle_none g h).2, mul_inv_rev,
        map_mul, Module.End.mul_apply]
    rw [legDerivative, h, unitDerivative_apply_pointAct_inv, Lattice.sliceEval_apply,
      Lattice.value_ι_smul, Lattice.value_const]
    rfl
  rw [h₁, h₂]

end Form

section Map

variable {hS C} (θ : GarsideBaxter.MooreTachikawa.GroupInvolution G)
  (Y : C.Tensor hS →ₗ[CentraliserAlgebra S] Lattice hS V)

/-- The function of an equivariant map from the tensor product of a cyclic family to the lattice of
`V`, for a linear form on `V`, the new factor being read through an involution of the group. -/
def mapFunction (η : V →ₗ[ℂ] ℂ) (g : Option γ → PointGroup G) (s : S) : ℂ :=
  η (pointAct V (involutionPoint θ (g none)) (Lattice.value hS V s (Y (C.point hS (g ∘ some)))))

/-- The form on the tensor product of a cyclic family given by a linear form on `V`. -/
def mapForm (η : V →ₗ[ℂ] ℂ) : C.Tensor hS →ₗ[SliceRing S] SliceRing S :=
  latticeForm hS η ∘ₗ Y.restrictScalars (SliceRing S)

omit [Fintype γ] in
/-- Values of the form. -/
theorem sliceEval_mapForm (η : V →ₗ[ℂ] ℂ) (t : C.Tensor hS) (s : S) :
    sliceEval s (mapForm Y η t) = η (Lattice.value hS V s (Y t)) :=
  sliceEval_latticeForm hS η (Y t) s

/-- The function of an equivariant map is regular. -/
theorem mapFunction_mem_regularFunctions (η : V →ₗ[ℂ] ℂ) :
    mapFunction θ Y η ∈ regularFunctions S (Option γ) := by
  let b := Module.finBasis ℂ V
  have h : mapFunction θ Y η =
      ∑ i, (fun g _ ↦ (g none).ofConv (θ.hom (FDComod.coeffMap V η (b i)))) *
        fun g s ↦ sliceEval s (CyclicFamily.multi (mapForm Y (b.coord i))
          (C.translate hS (g ∘ some))) := by
    funext g s
    rw [mapFunction, ← b.sum_repr (Lattice.value hS V s (Y (C.point hS (g ∘ some)))), map_sum,
      map_sum]
    simp only [map_smul, smul_eq_mul, Finset.sum_apply, Pi.mul_apply,
      apply_pointAct_involutionPoint]
    refine Finset.sum_congr rfl fun i _ ↦ (mul_comm _ _).trans (congrArg (_ * ·) ?_)
    exact (sliceEval_mapForm Y (b.coord i) (C.point hS (g ∘ some)) s).symm
  rw [h]
  exact sum_mem fun i _ ↦ mul_mem (leg_mem_regularFunctions none _)
    (comp_mem_regularFunctions (fun a f ↦ leg_mem_regularFunctions (some a) f)
      (C.mem_regularFunctions hS _))

variable [Algebra.Smooth ℂ G.functions] [DecidableEq γ]

/-- The function of an equivariant map is balanced. -/
theorem mapFunction_mem_balancedFunctions (hsec : HasCentraliserSections S)
    (hθ : ∀ (s : S) (x : G.LieAlg), (∀ y, s.1 ⁅x, y⁆ = 0) → θ.lie x = -x) (η : V →ₗ[ℂ] ℂ) :
    mapFunction θ Y η ∈ balancedFunctions S (Option γ) := by
  refine mem_balancedFunctions_of_forall_some (mapFunction_mem_regularFunctions θ Y η)
    fun s x hx g a ↦ ?_
  obtain ⟨ξ, rfl⟩ := hsec s x hx
  set t := C.point hS (g ∘ some) with ht
  let ξ' := SymmetricAlgebra.ι (SliceRing S) (centraliserSections S) ξ
  let η' : V →ₗ[ℂ] ℂ := η ∘ₗ pointAct V (involutionPoint θ (g none))
  have h₁ : legDerivative (valueAt s ξ.1) (some a) (mapFunction θ Y η) g s =
      -η' (V.lieAction (valueAt s ξ.1) (Lattice.value hS V s (Y t))) := by
    have h := C.legDerivative_eq hS (CyclicFamily.multi (mapForm Y η'))
      (fun _ _ ↦ rfl) ξ a (g ∘ some) s
    have h' : CyclicFamily.multi (mapForm Y η') (Function.update (C.translate hS (g ∘ some)) a
        (ξ' • C.translate hS (g ∘ some) a)) = mapForm Y η' (ξ' • t) := by
      refine congrArg (mapForm Y η')
        (((PiTensorProduct.tprod (CentraliserAlgebra S)).map_update_smul _ a ξ' _).trans ?_)
      rw [Function.update_eq_self]
      rfl
    rw [h', sliceEval_mapForm, map_smul, Lattice.value_ι_smul] at h
    refine Eq.trans (congrArg (unitDerivative _) (funext fun h ↦ ?_)) h
    rw [mapFunction, (mul_mulSingle_some g a h).1, (mul_mulSingle_some g a h).2]
    exact (sliceEval_mapForm Y η' _ s).symm
  have h₂ : legDerivative (valueAt s ξ.1) none (mapFunction θ Y η) g s =
      -η' (V.lieAction (valueAt s ξ.1) (Lattice.value hS V s (Y t))) := by
    have h : (fun h ↦ mapFunction θ Y η (g * Pi.mulSingle none h) s) =
        fun h ↦ η' (pointAct V (involutionPoint θ h) (Lattice.value hS V s (Y t))) :=
      funext fun h ↦ by
        rw [mapFunction, (mul_mulSingle_none g h).1, (mul_mulSingle_none g h).2, map_mul, map_mul,
          Module.End.mul_apply]
        rfl
    rw [legDerivative, h, unitDerivative_apply_pointAct_involutionPoint, hθ s _ hx, map_neg,
      LinearMap.neg_apply, map_neg]
  rw [h₁, h₂]

end Map

end FurtherTheory.GinzburgKazhdan
