import Canon.Lemmas.SharedLemmasB.Proofs.DrinfeldJimbo
import Canon.Other.Proofs.QuantumGroup.LusztigForm
import Canon.RepresentationTheory.QuantumGroup.HabiroLe.Chevalley

/-!
# The generic quantum group and the Drinfeld–Jimbo quantum group

`Canon.GenericQuantumGroup D` is the quantum group over `ℚ(q)` of a Cartan datum `D`, with the torus
on the root lattice. `QuantumGroup.DrinfeldJimbo k A P C` is given by integer matrices over a finite
index set: the Gram matrix `A` of the simple roots, the pairings `P` of a lattice basis with the
roots, and the coordinates `C` of the roots in that basis. The first is the second for `k = ℚ` and
the root lattice in its basis of simple roots, that is for `P = A` and `C = 1`.

## Main results

* `Published.Links.GenericQuantumGroup.cartanDatumEquiv`: Cartan data are the same as Gram matrices
  of simple roots.
* `Published.Links.GenericQuantumGroup.existsUnique_algEquiv`: exactly one isomorphism `equiv` of
  the two quantum groups matches the generators `E i`, `F i` and `K μ`.
* `Published.Links.GenericQuantumGroup.hopfEquiv`: the isomorphism that exchanges `E i` with `F i`
  and inverts the torus.
* `Published.Links.GenericQuantumGroup.hopfEquiv_map`: this second isomorphism is one of Hopf
  algebras. The comultiplications are written in opposite orders, so `equiv` reverses them.
-/

noncomputable section

open TensorProduct
open QuantumGroup (DrinfeldJimbo)
open QuantumGroup.DrinfeldJimbo.ChevalleyLift (algHom_ext)
open SharedLemmasB.DrinfeldJimbo (gram gram_self_div_two two_mul_gram_div exists_equiv_uqRoot)

namespace Published.Links.GenericQuantumGroup

variable {I : Type*}

/-- An integer matrix is the Gram matrix of simple roots when it is symmetric, its diagonal entries
are positive and even, its other entries are at most zero, and the Cartan integers
`2 (αᵢ, αⱼ) / (αᵢ, αᵢ)` are integers. -/
structure IsGram (A : Matrix I I ℤ) : Prop where
  isSymm : A.IsSymm
  pos (i : I) : 0 < A i i
  even (i : I) : 2 ∣ A i i
  nonpos {i j : I} (h : i ≠ j) : A i j ≤ 0
  dvd (i j : I) : A i i ∣ 2 * A i j

/-- Half the square length of a root times a Cartan integer is an entry of the Gram matrix. -/
theorem IsGram.half_mul_div {A : Matrix I I ℤ} (h : IsGram A) (i j : I) :
    A i i / 2 * (2 * A i j / A i i) = A i j := by
  obtain ⟨c, hc⟩ := h.dvd i j
  obtain ⟨e, he⟩ := h.even i
  have := h.pos i
  rw [hc, Int.mul_ediv_cancel_left _ this.ne', he, Int.mul_ediv_cancel_left _ two_ne_zero]
  rw [he, mul_assoc] at hc
  exact (mul_left_cancel₀ two_ne_zero hc).symm

/-- Cartan data are Gram matrices of simple roots: the datum with the symmetrisers `dᵢ` and the
Cartan integers `aᵢⱼ` has the Gram matrix `dᵢ aᵢⱼ`. -/
def cartanDatumEquiv : Canon.CartanDatum I ≃ {A : Matrix I I ℤ // IsGram A} where
  toFun D := ⟨gram D, {
    isSymm := Matrix.IsSymm.ext fun i j => D.dot_comm j i
    pos := fun i => by have := D.d_pos i; simp [gram]; omega
    even := fun i => ⟨D.d i, D.dot_self i⟩
    nonpos := fun {i j} h => mul_nonpos_of_nonneg_of_nonpos (by positivity) (D.a_nonpos h)
    dvd := fun i j => ⟨D.a i j, by simp [gram, Canon.CartanDatum.dot, D.a_self]; ring⟩ }⟩
  invFun A :=
    { a := fun i j => 2 * A.1 i j / A.1 i i
      d := fun i => (A.1 i i / 2).toNat
      d_pos := fun i => by have := A.2.pos i; have := A.2.even i; omega
      a_self := fun i => Int.mul_ediv_cancel _ (A.2.pos i).ne'
      a_nonpos := fun i j h => by
        have := A.2.nonpos h
        exact Int.ediv_nonpos_of_nonpos_of_neg (by omega) (A.2.pos i)
      symmetrizable := fun i j => by
        have h (i : I) := A.2.pos i
        rw [Int.toNat_of_nonneg (by have := h i; omega),
          Int.toNat_of_nonneg (by have := h j; omega), A.2.half_mul_div, A.2.half_mul_div,
          A.2.isSymm.apply] }
  left_inv D := by
    have ha : (fun i j => 2 * gram D i j / gram D i i) = D.a := by
      funext i j; exact two_mul_gram_div i j
    have hd : (fun i => (gram D i i / 2).toNat) = D.d := by
      funext i; rw [gram_self_div_two, Int.toNat_natCast]
    cases D
    simp_all
  right_inv A := Subtype.ext <| Matrix.ext fun i j => by
    have := A.2.pos i
    refine Eq.trans ?_ (A.2.half_mul_div i j)
    change ((A.1 i i / 2).toNat : ℤ) * _ = _
    rw [Int.toNat_of_nonneg (by omega)]

variable [Fintype I] [DecidableEq I] (D : Canon.CartanDatum I)

/-- The isomorphism of the quantum group of the Gram matrix of a Cartan datum with the generic
quantum group of the datum that matches the generators. -/
def equiv : DrinfeldJimbo ℚ (gram D) (gram D) 1 ≃ₐ[RatFunc ℚ] Canon.GenericQuantumGroup D :=
  (exists_equiv_uqRoot D ℚ).choose

@[simp]
theorem equiv_E (i : I) : equiv D (DrinfeldJimbo.E i) = Canon.QuantumGroup.E i :=
  (exists_equiv_uqRoot D ℚ).choose_spec.1 i

@[simp]
theorem equiv_F (i : I) : equiv D (DrinfeldJimbo.F i) = Canon.QuantumGroup.F i :=
  (exists_equiv_uqRoot D ℚ).choose_spec.2.1 i

@[simp]
theorem equiv_K (μ : I → ℤ) :
    equiv D (DrinfeldJimbo.K μ) = Canon.QuantumGroup.K (Finsupp.equivFunOnFinite.symm μ) := by
  refine ((exists_equiv_uqRoot D ℚ).choose_spec.2.2 μ).trans (congrArg Canon.QuantumGroup.K ?_)
  simp [Finsupp.equivFunOnFinite_symm_eq_sum]

/-- **The generic quantum group is the Drinfeld–Jimbo quantum group.** For a Cartan datum `D` on a
finite set, with Gram matrix `A`, there is exactly one isomorphism of `ℚ(q)`-algebras from
`QuantumGroup.DrinfeldJimbo ℚ A A 1` to `Canon.GenericQuantumGroup D` that matches the generators
`E i`, `F i` and `K μ`, the torus elements being named by the coordinates of `μ` in the basis of
simple roots. -/
theorem existsUnique_algEquiv :
    ∃! e : DrinfeldJimbo ℚ (gram D) (gram D) 1 ≃ₐ[RatFunc ℚ] Canon.GenericQuantumGroup D,
      (∀ i, e (DrinfeldJimbo.E i) = Canon.QuantumGroup.E i) ∧
      (∀ i, e (DrinfeldJimbo.F i) = Canon.QuantumGroup.F i) ∧
      ∀ μ, e (DrinfeldJimbo.K μ) = Canon.QuantumGroup.K (Finsupp.equivFunOnFinite.symm μ) :=
  ⟨equiv D, ⟨equiv_E D, equiv_F D, equiv_K D⟩, fun _ h => AlgEquiv.coe_toAlgHom_injective <|
    algHom_ext (fun i => (h.1 i).trans (equiv_E D i).symm)
      (fun i => (h.2.1 i).trans (equiv_F D i).symm) fun μ => (h.2.2 μ).trans (equiv_K D μ).symm⟩

/-- The isomorphism that exchanges the generators `E i` and `F i` and inverts the torus: the
Chevalley involution, followed by `equiv`. -/
def hopfEquiv : DrinfeldJimbo ℚ (gram D) (gram D) 1 ≃ₐ[RatFunc ℚ] Canon.GenericQuantumGroup D :=
  (QuantumGroup.chevalleyInvolution ℚ (gram D)).toAlgEquiv.trans (equiv D)

@[simp]
theorem hopfEquiv_E (i : I) : hopfEquiv D (DrinfeldJimbo.E i) = Canon.QuantumGroup.F i :=
  (congrArg (equiv D) ((QuantumGroup.chevalleyInvolution ℚ (gram D)).map_E i)).trans (equiv_F D i)

@[simp]
theorem hopfEquiv_F (i : I) : hopfEquiv D (DrinfeldJimbo.F i) = Canon.QuantumGroup.E i :=
  (congrArg (equiv D) ((QuantumGroup.chevalleyInvolution ℚ (gram D)).map_F i)).trans (equiv_E D i)

@[simp]
theorem hopfEquiv_K (μ : I → ℤ) : hopfEquiv D (DrinfeldJimbo.K μ) =
    Canon.QuantumGroup.K (-Finsupp.equivFunOnFinite.symm μ) := by
  refine (congrArg (equiv D) ((QuantumGroup.chevalleyInvolution ℚ (gram D)).map_K μ)).trans
    ((equiv_K D _).trans (congrArg Canon.QuantumGroup.K ?_))
  ext; simp

@[simp]
theorem hopfEquiv_symm_E (i : I) :
    (hopfEquiv D).symm (Canon.QuantumGroup.E i) = DrinfeldJimbo.F i :=
  (hopfEquiv D).symm_apply_eq.2 (hopfEquiv_F D i).symm

@[simp]
theorem hopfEquiv_symm_F (i : I) :
    (hopfEquiv D).symm (Canon.QuantumGroup.F i) = DrinfeldJimbo.E i :=
  (hopfEquiv D).symm_apply_eq.2 (hopfEquiv_E D i).symm

@[simp]
theorem hopfEquiv_symm_K (γ : I →₀ ℤ) :
    (hopfEquiv D).symm (Canon.QuantumGroup.K γ) = DrinfeldJimbo.K (-⇑γ) := by
  refine (hopfEquiv D).symm_apply_eq.2 ((hopfEquiv_K D _).trans (congrArg _ ?_)).symm
  ext; simp

omit [Fintype I] in
/-- The coordinates of a simple root in the basis of simple roots. -/
theorem coe_root (i : I) : ⇑(D.rootLattice.root i) = (1 : Matrix I I ℤ) i := by
  ext j
  simp [Canon.CartanDatum.rootLattice, Matrix.one_apply, Finsupp.single_apply]

/-- The comultiplication of the generic quantum group, carried to the Drinfeld–Jimbo quantum
group. -/
def comul : DrinfeldJimbo ℚ (gram D) (gram D) 1 →ₐ[RatFunc ℚ]
    DrinfeldJimbo ℚ (gram D) (gram D) 1 ⊗[RatFunc ℚ] DrinfeldJimbo ℚ (gram D) (gram D) 1 :=
  (Algebra.TensorProduct.map (hopfEquiv D).symm.toAlgHom (hopfEquiv D).symm.toAlgHom).comp
    ((Canon.QuantumGroup.comulHom D.rootLattice Canon.qVar).comp (hopfEquiv D).toAlgHom)

@[simp]
theorem comul_E (i : I) : comul D (DrinfeldJimbo.E i) =
    DrinfeldJimbo.E i ⊗ₜ 1 + DrinfeldJimbo.K ((1 : Matrix I I ℤ) i) ⊗ₜ DrinfeldJimbo.E i := by
  simp [comul, Canon.QuantumGroup.comulHom_F, coe_root]

@[simp]
theorem comul_F (i : I) : comul D (DrinfeldJimbo.F i) =
    DrinfeldJimbo.F i ⊗ₜ DrinfeldJimbo.K (-(1 : Matrix I I ℤ) i) + 1 ⊗ₜ DrinfeldJimbo.F i := by
  simp [comul, Canon.QuantumGroup.comulHom_E, Canon.QuantumGroup.Ki_eq, coe_root]

@[simp]
theorem comul_K (μ : I → ℤ) : comul D (DrinfeldJimbo.K μ) =
    DrinfeldJimbo.K μ ⊗ₜ DrinfeldJimbo.K μ := by
  simp [comul, Canon.QuantumGroup.comulHom_K]

/-- The counit of the generic quantum group, carried to the Drinfeld–Jimbo quantum group. -/
def counit : DrinfeldJimbo ℚ (gram D) (gram D) 1 →ₐ[RatFunc ℚ] RatFunc ℚ :=
  (Canon.QuantumGroup.counitHom D.rootLattice Canon.qVar).comp (hopfEquiv D).toAlgHom

@[simp]
theorem counit_E (i : I) : counit D (DrinfeldJimbo.E i) = 0 := by
  simp [counit, Canon.QuantumGroup.counitHom_F]

@[simp]
theorem counit_F (i : I) : counit D (DrinfeldJimbo.F i) = 0 := by
  simp [counit, Canon.QuantumGroup.counitHom_E]

@[simp]
theorem counit_K (μ : I → ℤ) : counit D (DrinfeldJimbo.K μ) = 1 := by
  simp [counit, Canon.QuantumGroup.counitHom_K]

/-- The antipode of the generic quantum group, carried to the Drinfeld–Jimbo quantum group. -/
def antipode :
    DrinfeldJimbo ℚ (gram D) (gram D) 1 →ₗ[RatFunc ℚ] DrinfeldJimbo ℚ (gram D) (gram D) 1 :=
  (hopfEquiv D).symm.toLinearMap ∘ₗ HopfAlgebra.antipode (RatFunc ℚ) ∘ₗ (hopfEquiv D).toLinearMap

/-- The Hopf algebra structure of the generic quantum group, carried to the Drinfeld–Jimbo quantum
group along `hopfEquiv`. -/
def hopfStructure : DrinfeldJimbo.HopfStructure ℚ (gram D) (gram D) 1 where
  comul := comul D
  counit := counit D
  antipode := antipode D
  coassoc := congrArg AlgHom.toLinearMap (algHom_ext
    (f := (Algebra.TensorProduct.assoc (RatFunc ℚ) (RatFunc ℚ) (RatFunc ℚ) _ _ _).toAlgHom.comp
      ((Algebra.TensorProduct.map (comul D) (AlgHom.id _ _)).comp (comul D)))
    (g := (Algebra.TensorProduct.map (AlgHom.id _ _) (comul D)).comp (comul D))
    (fun i => by simp [tmul_add, add_tmul, add_assoc, Algebra.TensorProduct.one_def])
    (fun i => by simp [tmul_add, add_tmul, add_assoc, Algebra.TensorProduct.one_def])
    fun μ => by simp)
  rTensor_counit := congrArg AlgHom.toLinearMap (algHom_ext
    (f := (Algebra.TensorProduct.map (counit D) (AlgHom.id _ _)).comp (comul D))
    (g := Algebra.TensorProduct.includeRight)
    (fun i => by simp) (fun i => by simp) fun μ => by simp)
  lTensor_counit := congrArg AlgHom.toLinearMap (algHom_ext
    (f := (Algebra.TensorProduct.map (AlgHom.id _ _) (counit D)).comp (comul D))
    (g := Algebra.TensorProduct.includeLeft)
    (fun i => by simp) (fun i => by simp) fun μ => by simp)
  mul_antipode_rTensor := LinearMap.ext fun x => by
    have h (z : Canon.GenericQuantumGroup D ⊗[RatFunc ℚ] Canon.GenericQuantumGroup D) :
        LinearMap.mul' _ _ ((antipode D).rTensor _ (Algebra.TensorProduct.map
          (hopfEquiv D).symm.toAlgHom (hopfEquiv D).symm.toAlgHom z)) =
        (hopfEquiv D).symm
          (LinearMap.mul' _ _ ((HopfAlgebra.antipode (RatFunc ℚ)).rTensor _ z)) := by
      induction z using TensorProduct.induction_on with
      | zero => simp
      | tmul a b => simp [antipode]
      | add a b ha hb => simp only [map_add, ha, hb]
    exact (h _).trans ((congrArg (hopfEquiv D).symm
      (HopfAlgebra.mul_antipode_rTensor_comul_apply (hopfEquiv D x))).trans
        ((hopfEquiv D).symm.commutes _))
  mul_antipode_lTensor := LinearMap.ext fun x => by
    have h (z : Canon.GenericQuantumGroup D ⊗[RatFunc ℚ] Canon.GenericQuantumGroup D) :
        LinearMap.mul' _ _ ((antipode D).lTensor _ (Algebra.TensorProduct.map
          (hopfEquiv D).symm.toAlgHom (hopfEquiv D).symm.toAlgHom z)) =
        (hopfEquiv D).symm
          (LinearMap.mul' _ _ ((HopfAlgebra.antipode (RatFunc ℚ)).lTensor _ z)) := by
      induction z using TensorProduct.induction_on with
      | zero => simp
      | tmul a b => simp [antipode]
      | add a b ha hb => simp only [map_add, ha, hb]
    exact (h _).trans ((congrArg (hopfEquiv D).symm
      (HopfAlgebra.mul_antipode_lTensor_comul_apply (hopfEquiv D x))).trans
        ((hopfEquiv D).symm.commutes _))
  comul_K := comul_K D
  comul_E := comul_E D
  comul_F := comul_F D
  counit_K := counit_K D
  counit_E := counit_E D
  counit_F := counit_F D

open WithConv in
/-- The Drinfeld–Jimbo quantum group has exactly one Hopf algebra structure with the standard values
on the generators: the one carried over from the generic quantum group. -/
theorem eq_hopfStructure (H : DrinfeldJimbo.HopfStructure ℚ (gram D) (gram D) 1) :
    H = hopfStructure D := by
  have hc : H.comul = comul D := algHom_ext
    (fun i => (H.comul_E i).trans (comul_E D i).symm)
    (fun i => (H.comul_F i).trans (comul_F D i).symm)
    fun μ => (H.comul_K μ).trans (comul_K D μ).symm
  have he : H.counit = counit D := algHom_ext
    (fun i => (H.counit_E i).trans (counit_E D i).symm)
    (fun i => (H.counit_F i).trans (counit_F D i).symm)
    fun μ => (H.counit_K μ).trans (counit_K D μ).symm
  have ha : H.antipode = antipode D := by
    let := H.toHopfAlgebra
    refine toConv_injective (left_inv_eq_right_inv (a := toConv LinearMap.id)
      LinearMap.antipode_mul_id (WithConv.ext ?_))
    have h := (hopfStructure D).mul_antipode_lTensor
    change _ ∘ₗ _ ∘ₗ H.comul.toLinearMap = _ ∘ₗ H.counit.toLinearMap
    rw [hc, he]
    exact h
  cases H
  cases hc
  cases he
  cases ha
  rfl

/-- **The Hopf algebra structures agree.** The Drinfeld–Jimbo quantum group has exactly one Hopf
algebra structure `H` with the standard values on the generators (`eq_hopfStructure`), and
`hopfEquiv` carries its comultiplication, counit and antipode to those of
`Canon.GenericQuantumGroup`. -/
theorem hopfEquiv_map (H : DrinfeldJimbo.HopfStructure ℚ (gram D) (gram D) 1)
    (x : DrinfeldJimbo ℚ (gram D) (gram D) 1) :
    Algebra.TensorProduct.map (hopfEquiv D).toAlgHom (hopfEquiv D).toAlgHom (H.comul x) =
        Coalgebra.comul (R := RatFunc ℚ) (hopfEquiv D x) ∧
      H.counit x = Coalgebra.counit (R := RatFunc ℚ) (hopfEquiv D x) ∧
      hopfEquiv D (H.antipode x) = HopfAlgebra.antipode (RatFunc ℚ) (hopfEquiv D x) := by
  have h (z : Canon.GenericQuantumGroup D ⊗[RatFunc ℚ] Canon.GenericQuantumGroup D) :
      Algebra.TensorProduct.map (hopfEquiv D).toAlgHom (hopfEquiv D).toAlgHom
        (Algebra.TensorProduct.map (hopfEquiv D).symm.toAlgHom (hopfEquiv D).symm.toAlgHom z) =
      z := by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => simp
    | add a b ha hb => rw [map_add, map_add, ha, hb]
  rw [eq_hopfStructure D H]
  exact ⟨h _, rfl, (hopfEquiv D).apply_symm_apply _⟩

end Published.Links.GenericQuantumGroup
