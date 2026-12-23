/-
Invariant elements of products of algebras of balanced functions.
-/
import Canon.Lemmas.FurtherTheory.GinzburgKazhdan.Covariants.Legs
import Canon.Lemmas.FurtherTheory.GinzburgKazhdan.Gluing.Contractions
import Canon.Lemmas.FurtherTheory.GinzburgKazhdan.Gluing.MatrixEntries
import Canon.Lemmas.FurtherTheory.GinzburgKazhdan.Gluing.TwoFamilies

/-!
# Pairings

Let the points of a group act on the balanced functions on `G^(Option γ) × S` through the new factor
and on those on `G^(Option δ) × S` through the new factor and an involution of the group that is
`-1` on `S`.  For a representation `V` an equivariant map into the lattice of `V` and a form on this
lattice give an element of the tensor product of the two algebras, which the group fixes.

## Main definitions

* `FurtherTheory.GinzburgKazhdan.IsGluingSlice θ S`: what is used of `S` and of the involution `θ`.
* `FurtherTheory.GinzburgKazhdan.legPairing`: the elements of the tensor product.
* `FurtherTheory.GinzburgKazhdan.twistedIdeal`: the ideal of the moment map of the group.

## Main results

* `FurtherTheory.GinzburgKazhdan.legPairing_comp_sub_mem`: modulo the ideal maps between lattices
  pass from one factor to the other.
* `FurtherTheory.GinzburgKazhdan.legPairing_mem_twistedIdeal`: pairings whose function on
  `G^(γ ⊕ δ) × S` vanishes lie in the ideal.
-/

noncomputable section

open HopfAlgebra WithConv SatakeCategory TensorProduct

namespace FurtherTheory.GinzburgKazhdan

section Separation

variable {M N P : Type*} [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]

/-- Linear forms that separate the elements of a vector space separate tensors, with values in the
other factor. -/
theorem eq_zero_of_forall_rTensor {φ : P → M →ₗ[ℂ] ℂ} (hφ : ∀ m, (∀ p, φ p m = 0) → m = 0)
    {z : M ⊗[ℂ] N} (hz : ∀ p, TensorProduct.lid ℂ N ((φ p).rTensor N z) = 0) : z = 0 := by
  classical
  let b := Module.Basis.ofVectorSpace ℂ N
  have key (z : M ⊗[ℂ] N) (p i) : φ p (TensorProduct.equivFinsuppOfBasisRight b z i) =
      b.repr (TensorProduct.lid ℂ N ((φ p).rTensor N z)) i := by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp [hx, hy]
    | tmul m n => simp [mul_comm]
  refine (TensorProduct.equivFinsuppOfBasisRight b).map_eq_zero_iff.1 (Finsupp.ext fun i ↦
    hφ _ fun p ↦ ?_)
  rw [key, hz, map_zero, Finsupp.zero_apply]

/-- Applying linear forms to the two factors in either order. -/
theorem apply_lid_rTensor (φ : M →ₗ[ℂ] ℂ) (η : N →ₗ[ℂ] ℂ) (t : M ⊗[ℂ] N) :
    η (TensorProduct.lid ℂ N (φ.rTensor N t)) = φ (TensorProduct.rid ℂ M (η.lTensor M t)) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul m n => simp [mul_comm]

end Separation

variable {G : ComplexAlgebraicGroup} [Algebra.Smooth ℂ G.functions]
  {S : Set (Module.Dual ℂ G.LieAlg)}

section Evaluation

variable {α β A B : Type} [DecidableEq α] [DecidableEq β] [CommRing A] [Algebra ℂ A] [CommRing B]
  [Algebra ℂ B] (e : A ≃ₐ[ℂ] balancedFunctions S α) (e' : B ≃ₐ[ℂ] balancedFunctions S β)

/-- The value at a point of an element of an algebra of balanced functions. -/
def pointEval (g : α → PointGroup G) (s : S) : A →ₐ[ℂ] ℂ :=
  (Pi.evalAlgHom ℂ (fun _ ↦ ℂ) s).comp ((Pi.evalAlgHom ℂ (fun _ ↦ S → ℂ) g).comp
    ((balancedFunctions S α).val.comp e.toAlgHom))

/-- The values are those of the function. -/
theorem pointEval_apply (g : α → PointGroup G) (s : S) (x : A) : pointEval e g s x = (e x).1 g s :=
  rfl

/-- The value of an element of a product at a pair of points. -/
def pairEval (g : α → PointGroup G) (s : S) (g' : β → PointGroup G) (s' : S) : A ⊗[ℂ] B →ₐ[ℂ] ℂ :=
  Algebra.TensorProduct.lift (pointEval e g s) (pointEval e' g' s') fun _ _ ↦ Commute.all _ _

/-- The value of a pure tensor. -/
@[simp]
theorem pairEval_tmul (g : α → PointGroup G) (s : S) (g' : β → PointGroup G) (s' : S) (x : A)
    (y : B) : pairEval e e' g s g' s' (x ⊗ₜ y) = (e x).1 g s * (e' y).1 g' s' :=
  Algebra.TensorProduct.lift_tmul ..

/-- The values of a tensor through its values in the second factor. -/
theorem pairEval_lTensor {N : Type*} [AddCommGroup N] [Module ℂ N] (i : N →ₗ[ℂ] B) (t : A ⊗[ℂ] N)
    (g : α → PointGroup G) (s : S) (g' : β → PointGroup G) (s' : S) :
    pairEval e e' g s g' s' (i.lTensor A t) =
      (e' (i (TensorProduct.lid ℂ N ((pointEval e g s).toLinearMap.rTensor N t)))).1 g' s' := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | tmul x y => simp [pointEval_apply]

variable {e e'}

/-- The values of the image of a tensor under two maps that move the points. -/
theorem pairEval_map {φ : A →ₐ[ℂ] A} {φ' : B →ₐ[ℂ] B} {g h : α → PointGroup G} {s : S}
    {g' h' : β → PointGroup G} {s' : S} (hφ : ∀ x, (e (φ x)).1 g s = (e x).1 h s)
    (hφ' : ∀ y, (e' (φ' y)).1 g' s' = (e' y).1 h' s') (z : A ⊗[ℂ] B) :
    pairEval e e' g s g' s' (Algebra.TensorProduct.map φ φ' z) = pairEval e e' h s h' s' z := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul x y => simp only [Algebra.TensorProduct.map_tmul, pairEval_tmul, hφ, hφ']

/-- Elements of a product are determined by their values. -/
theorem ext_pairEval {z z' : A ⊗[ℂ] B}
    (h : ∀ g s g' s', pairEval e e' g s g' s' z = pairEval e e' g s g' s' z') : z = z' := by
  refine sub_eq_zero.1 (eq_zero_of_forall_rTensor
    (φ := fun p : (α → PointGroup G) × S ↦ (pointEval e p.1 p.2).toLinearMap) (fun x hx ↦ ?_)
    fun p ↦ ?_)
  · exact (map_eq_zero_iff e e.injective).1 (Subtype.ext (funext₂ fun g s ↦ hx (g, s)))
  · refine (map_eq_zero_iff e' e'.injective).1 (Subtype.ext (funext₂ fun g' s' ↦ ?_))
    refine (pairEval_lTensor e e' .id (z - z') p.1 p.2 g' s').symm.trans ?_
    rw [LinearMap.lTensor_id, LinearMap.id_apply, map_sub, h, sub_self]
    rfl

end Evaluation

/-- What gluing uses of a set `S` of linear forms on the Lie algebra and an involution of the
group. -/
structure IsGluingSlice (θ : GarsideBaxter.MooreTachikawa.GroupInvolution G)
    (S : Set (Module.Dual ℂ G.LieAlg)) : Prop where
  /-- The centralisers are abelian. -/
  hasAbelianCentralisers : HasAbelianCentralisers S
  /-- The centralisers are the values of their sections. -/
  hasCentraliserSections : HasCentraliserSections S
  /-- The involution is `-1` on the centralisers. -/
  lie_eq_neg : ∀ (s : S) (x : G.LieAlg), (∀ y, s.1 ⁅x, y⁆ = 0) → θ.lie x = -x
  /-- The involution is `-1` on `S`. -/
  apply_lie : ∀ (s : S) (ξ : G.LieAlg), s.1 (θ.lie ξ) = -s.1 ξ
  /-- The functions on `G × S` that are constant along the centralisers are polynomials in the
  moment functions. -/
  mem_adjoin_legMoment : ∀ F ∈ regularFunctions S Unit, (∀ (s : S) (x : G.LieAlg),
    (∀ y, s.1 ⁅x, y⁆ = 0) → ∀ g, legDerivative x () F g s = 0) →
      F ∈ Algebra.adjoin ℂ (Set.range (legMoment S ()))
  /-- The forms on tensor products of lattices are generated by contractions. -/
  hasContractions : HasContractions hasAbelianCentralisers

section Pairing

variable {θ : GarsideBaxter.MooreTachikawa.GroupInvolution G} (hG : IsGluingSlice θ S)
  {γ δ A B : Type} [DecidableEq γ] [Fintype γ] [DecidableEq δ] [Fintype δ]
  [CommRing A] [Algebra ℂ A] [CommRing B] [Algebra ℂ B]
  (e : A ≃ₐ[ℂ] balancedFunctions S (Option γ)) (e' : B ≃ₐ[ℂ] balancedFunctions S (Option δ))
  {C : CyclicFamily G γ} {D : CyclicFamily G δ} {V W : FDComod ℂ G.functions}

/-- The elements of the first factor given by an equivariant map. -/
def mapElement (Y : C.Tensor hG.1 →ₗ[CentraliserAlgebra S] Lattice hG.1 V) (η : V →ₗ[ℂ] ℂ) : A :=
  e.symm ⟨mapFunction θ Y η, mapFunction_mem_balancedFunctions θ Y hG.2 hG.3 η⟩

/-- The elements of the second factor given by a form. -/
def formElement
    (y : Lattice hG.1 V ⊗[CentraliserAlgebra S] D.Tensor hG.1 →ₗ[SliceRing S] SliceRing S) (v : V) :
    B :=
  e'.symm ⟨formFunction y v, formFunction_mem_balancedFunctions y hG.2 v⟩

/-- The element of the product given by an equivariant map and a form. -/
def legPairing (Y : C.Tensor hG.1 →ₗ[CentraliserAlgebra S] Lattice hG.1 V)
    (y : Lattice hG.1 V ⊗[CentraliserAlgebra S] D.Tensor hG.1 →ₗ[SliceRing S] SliceRing S) :
    A ⊗[ℂ] B :=
  ∑ k, mapElement hG e Y ((Module.finBasis ℂ V).coord k) ⊗ₜ
    formElement hG e' y (Module.finBasis ℂ V k)

/-- The values of a pairing. -/
theorem pairEval_legPairing (Y : C.Tensor hG.1 →ₗ[CentraliserAlgebra S] Lattice hG.1 V)
    (y : Lattice hG.1 V ⊗[CentraliserAlgebra S] D.Tensor hG.1 →ₗ[SliceRing S] SliceRing S)
    (g : Option γ → PointGroup G) (s : S) (g' : Option δ → PointGroup G) (s' : S) :
    pairEval e e' g s g' s' (legPairing hG e e' Y y) =
      valueForm y (D.point hG.1 (g' ∘ some)) s' (pointAct V (g' none)⁻¹
        (pointAct V (involutionPoint θ (g none))
          (Lattice.value hG.1 V s (Y (C.point hG.1 (g ∘ some)))))) := by
  simp only [legPairing, map_sum, pairEval_tmul, mapElement, formElement, e.apply_symm_apply,
    e'.apply_symm_apply]
  refine (Finset.sum_congr rfl fun k _ ↦ mul_comm _ _).trans ?_
  exact (apply_eq_sum_coord (Module.finBasis ℂ V)
    (valueForm y (D.point hG.1 (g' ∘ some)) s' ∘ₗ pointAct V (g' none)⁻¹) _).symm

/-- Pairings are additive in the map. -/
theorem legPairing_add_left (Y Y' : C.Tensor hG.1 →ₗ[CentraliserAlgebra S] Lattice hG.1 V)
    (y : Lattice hG.1 V ⊗[CentraliserAlgebra S] D.Tensor hG.1 →ₗ[SliceRing S] SliceRing S) :
    legPairing hG e e' (Y + Y') y = legPairing hG e e' Y y + legPairing hG e e' Y' y :=
  ext_pairEval (e := e) (e' := e') fun g s g' s' ↦ by
    simp only [map_add, pairEval_legPairing, LinearMap.add_apply]

/-- Pairings are additive in the form. -/
theorem legPairing_add_right (Y : C.Tensor hG.1 →ₗ[CentraliserAlgebra S] Lattice hG.1 V)
    (y y' : Lattice hG.1 V ⊗[CentraliserAlgebra S] D.Tensor hG.1 →ₗ[SliceRing S] SliceRing S) :
    legPairing hG e e' Y (y + y') = legPairing hG e e' Y y + legPairing hG e e' Y y' :=
  ext_pairEval (e := e) (e' := e') fun g s g' s' ↦ by
    simp only [map_add, pairEval_legPairing]
    exact map_add (sliceEval s') _ _

/-- The form on two tensor products of lattices given by an equivariant map and a form. -/
def composedForm (Y : C.Tensor hG.1 →ₗ[CentraliserAlgebra S] Lattice hG.1 V)
    (y : Lattice hG.1 V ⊗[CentraliserAlgebra S] D.Tensor hG.1 →ₗ[SliceRing S] SliceRing S) :
    C.Tensor hG.1 ⊗[CentraliserAlgebra S] D.Tensor hG.1 →ₗ[SliceRing S] SliceRing S :=
  y ∘ₗ (Y.rTensor _).restrictScalars (SliceRing S)

/-- The values of a pairing where the paired factors are the unit and the points of `S` agree. -/
theorem pairEval_legPairing_unit (Y : C.Tensor hG.1 →ₗ[CentraliserAlgebra S] Lattice hG.1 V)
    (y : Lattice hG.1 V ⊗[CentraliserAlgebra S] D.Tensor hG.1 →ₗ[SliceRing S] SliceRing S)
    (g : γ ⊕ δ → PointGroup G) (s : S) :
    pairEval e e' (unitLeg (g ∘ Sum.inl)) s (unitLeg (g ∘ Sum.inr)) s
      (legPairing hG e e' Y y) = gluedFunction (composedForm hG Y y) g s := by
  rw [pairEval_legPairing, unitLeg, unitLeg, Option.elim_none, Option.elim_none, map_one, inv_one,
    map_one]
  exact (Lattice.sliceEval_apply (leftForm y (D.point hG.1 (g ∘ Sum.inr))) s
    (Y (C.point hG.1 (g ∘ Sum.inl)))).symm

section Ideal

variable (θ) in
/-- The ideal of the twisted diagonal moment maps. -/
def twistedIdeal (μ : G.LieAlg → A) (μ' : G.LieAlg → B) : Ideal (A ⊗[ℂ] B) :=
  Ideal.span (Set.range fun ξ ↦ μ ξ ⊗ₜ 1 + 1 ⊗ₜ μ' (θ.lie ξ))

variable {e e'} {μ : G.LieAlg → A} {μ' : G.LieAlg → B}
  (hμ : ∀ ξ, (e (μ ξ)).1 = legMoment S none ξ) (hμ' : ∀ ξ, (e' (μ' ξ)).1 = legMoment S none ξ)

include hG hμ hμ' in
omit [Fintype γ] [Fintype δ] in
/-- A polynomial in the moment functions, read on both factors. -/
theorem exists_sub_mem_twistedIdeal {F : (Unit → PointGroup G) → S → ℂ}
    (hF : F ∈ Algebra.adjoin ℂ (Set.range (legMoment S ()))) :
    ∃ (p : A) (q : B), (∀ g s, (e p).1 g s = F (fun _ ↦ involutionPoint θ (g none)) s) ∧
      (∀ g s, (e' q).1 g s = F (fun _ ↦ g none) s) ∧
      p ⊗ₜ 1 - 1 ⊗ₜ q ∈ twistedIdeal θ μ μ' := by
  induction hF using Algebra.adjoin_induction with
  | mem F hF =>
    obtain ⟨ξ, rfl⟩ := hF
    refine ⟨-μ (θ.lie ξ), μ' ξ, fun g s ↦ ?_, fun g s ↦ ?_, ?_⟩
    · rw [map_neg]
      refine (congrArg Neg.neg (congrFun₂ (hμ _) g s)).trans ?_
      rw [legMoment, legMoment, ← hG.apply_lie]
      rw [← map_inv]
      exact congrArg s.1 ((θ.lie_adjoint _ _).trans (by rw [θ.lie_lie]; rfl))
    · rw [hμ']
      rfl
    · have h : μ (θ.lie ξ) ⊗ₜ 1 + 1 ⊗ₜ μ' (θ.lie (θ.lie ξ)) ∈ twistedIdeal θ μ μ' :=
        Ideal.subset_span ⟨θ.lie ξ, rfl⟩
      rw [θ.lie_lie] at h
      rw [neg_tmul, ← neg_add']
      exact neg_mem h
  | algebraMap r =>
    refine ⟨algebraMap ℂ A r, algebraMap ℂ B r, fun g s ↦ ?_, fun g s ↦ ?_, ?_⟩
    · rw [AlgEquiv.commutes]
      rfl
    · rw [AlgEquiv.commutes]
      rfl
    · rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, smul_tmul, sub_self]
      exact zero_mem _
  | add F F' _ _ hF hF' =>
    obtain ⟨p, q, hp, hq, hpq⟩ := hF
    obtain ⟨p', q', hp', hq', hpq'⟩ := hF'
    refine ⟨p + p', q + q', fun g s ↦ ?_, fun g s ↦ ?_, ?_⟩
    · rw [map_add]
      exact congrArg₂ (· + ·) (hp g s) (hp' g s)
    · rw [map_add]
      exact congrArg₂ (· + ·) (hq g s) (hq' g s)
    · rw [add_tmul, tmul_add, add_sub_add_comm]
      exact add_mem hpq hpq'
  | mul F F' _ _ hF hF' =>
    obtain ⟨p, q, hp, hq, hpq⟩ := hF
    obtain ⟨p', q', hp', hq', hpq'⟩ := hF'
    refine ⟨p * p', q * q', fun g s ↦ ?_, fun g s ↦ ?_, ?_⟩
    · rw [map_mul]
      exact congrArg₂ (· * ·) (hp g s) (hp' g s)
    · rw [map_mul]
      exact congrArg₂ (· * ·) (hq g s) (hq' g s)
    · have h : (p * p') ⊗ₜ[ℂ] (1 : B) - 1 ⊗ₜ (q * q') =
          (p ⊗ₜ 1 - 1 ⊗ₜ q) * p' ⊗ₜ 1 + 1 ⊗ₜ q * (p' ⊗ₜ 1 - 1 ⊗ₜ q') := by
        simp only [sub_mul, mul_sub, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]
        abel
      rw [h]
      exact add_mem (Ideal.mul_mem_right _ _ hpq) (Ideal.mul_mem_left _ _ hpq')

include hμ hμ' in
/-- Moving a map of lattices from one factor to the other changes a pairing by an element of the
ideal. -/
theorem legPairing_comp_sub_mem (f : Lattice hG.1 V →ₗ[CentraliserAlgebra S] Lattice hG.1 W)
    (Y : C.Tensor hG.1 →ₗ[CentraliserAlgebra S] Lattice hG.1 V)
    (y : Lattice hG.1 W ⊗[CentraliserAlgebra S] D.Tensor hG.1 →ₗ[SliceRing S] SliceRing S) :
    legPairing hG e e' (f ∘ₗ Y) y - legPairing hG e e' Y (pullForm (f.rTensor _) y) ∈
      twistedIdeal θ μ μ' := by
  let b := Module.finBasis ℂ V
  let c := Module.finBasis ℂ W
  choose p q hp hq hpq using fun m l ↦ exists_sub_mem_twistedIdeal hG hμ hμ'
    (hG.mem_adjoin_legMoment _ (matrixEntry_mem_regularFunctions f (c.coord m) (b l))
      fun s x hx g ↦ legDerivative_matrixEntry f hG.2 (c.coord m) (b l) s x hx g)
  have h₁ (m) : mapElement hG e (f ∘ₗ Y) (c.coord m) =
      ∑ l, p m l * mapElement hG e Y (b.coord l) := by
    refine e.injective (Subtype.ext (funext₂ fun g s ↦ ?_))
    have h := apply_eq_sum_coord b (c.coord m ∘ₗ pointAct W (involutionPoint θ (g none)) ∘ₗ
      Lattice.mapValue f s ∘ₗ pointAct V (involutionPoint θ (g none))⁻¹)
        (pointAct V (involutionPoint θ (g none))
          (Lattice.value hG.1 V s (Y (C.point hG.1 (g ∘ some)))))
    simp only [map_sum, map_mul, mapElement, e.apply_symm_apply, AddSubmonoidClass.coe_finsetSum,
      Finset.sum_apply]
    refine Eq.trans ?_ (h.trans (Finset.sum_congr rfl fun l _ ↦ congrArg (· * _) (hp m l g s).symm))
    simp only [LinearMap.comp_apply, pointAct_inv_pointAct]
    exact congrArg (fun w ↦ c.coord m (pointAct W (involutionPoint θ (g none)) w))
      (Lattice.value_apply f s _)
  have h₂ (l) : formElement hG e' (pullForm (f.rTensor _) y) (b l) =
      ∑ m, q m l * formElement hG e' y (c m) := by
    refine e'.injective (Subtype.ext (funext₂ fun g s ↦ ?_))
    have h := apply_eq_sum_coord c
      (valueForm y (D.point hG.1 (g ∘ some)) s ∘ₗ pointAct W (g none)⁻¹)
        (pointAct W (g none) (Lattice.mapValue f s (pointAct V (g none)⁻¹ (b l))))
    simp only [map_sum, map_mul, formElement, e'.apply_symm_apply, AddSubmonoidClass.coe_finsetSum,
      Finset.sum_apply]
    refine Eq.trans ?_ (h.trans (Finset.sum_congr rfl fun m _ ↦ (mul_comm _ _).trans
      (congrArg (· * _) (hq m l g s).symm)))
    simp only [LinearMap.comp_apply, pointAct_inv_pointAct]
    exact LinearMap.congr_fun (valueForm_pullForm f y _ s) _
  have h : legPairing hG e e' (f ∘ₗ Y) y - legPairing hG e e' Y (pullForm (f.rTensor _) y) =
      ∑ m, ∑ l, (p m l ⊗ₜ 1 - 1 ⊗ₜ q m l) *
        mapElement hG e Y (b.coord l) ⊗ₜ formElement hG e' y (c m) := by
    simp only [legPairing]
    rw [Finset.sum_congr rfl fun m _ ↦ congrArg (· ⊗ₜ[ℂ] _) (h₁ m),
      Finset.sum_congr rfl fun l _ ↦ congrArg (_ ⊗ₜ[ℂ] ·) (h₂ l)]
    simp only [sum_tmul, tmul_sum, sub_mul, Algebra.TensorProduct.tmul_mul_tmul, one_mul,
      Finset.sum_sub_distrib]
    exact congrArg _ Finset.sum_comm
  rw [h]
  exact sum_mem fun m _ ↦ sum_mem fun l _ ↦ Ideal.mul_mem_right _ _ (hpq m l)

include hμ hμ' in
/-- A pairing with vanishing function lies in the ideal. -/
theorem legPairing_mem_twistedIdeal [Nonempty (γ ⊕ δ)]
    (Y : C.Tensor hG.1 →ₗ[CentraliserAlgebra S] Lattice hG.1 V)
    (y : Lattice hG.1 V ⊗[CentraliserAlgebra S] D.Tensor hG.1 →ₗ[SliceRing S] SliceRing S)
    (h : gluedFunction (composedForm hG Y y) = 0) :
    legPairing hG e e' Y y ∈ twistedIdeal θ μ μ' := by
  have h0 := eq_zero_of_gluedFunction_eq_zero h
  refine Ideal.Quotient.eq_zero_iff_mem.1 (hG.hasContractions.eq_zero C.rep D.rep
    (Q := A ⊗[ℂ] B ⧸ twistedIdeal θ μ μ')
    (fun U ↦ AddMonoidHom.mk' (fun Y ↦ AddMonoidHom.mk'
      (fun y ↦ Ideal.Quotient.mk _ (legPairing hG e e' Y y)) fun y y' ↦ ?_) fun Y Y' ↦ ?_)
    (fun U U' f Y y ↦ ?_) V Y y fun u v ↦ ?_)
  · rw [legPairing_add_right, map_add]
  · exact AddMonoidHom.ext fun y ↦
      congrArg (Ideal.Quotient.mk (twistedIdeal θ μ μ')) (legPairing_add_left hG e e' Y Y' y)
  · exact Ideal.Quotient.eq.2 (legPairing_comp_sub_mem hG hμ hμ' f Y y)
  · exact LinearMap.congr_fun h0 (u ⊗ₜ v)

end Ideal

end Pairing

end FurtherTheory.GinzburgKazhdan
