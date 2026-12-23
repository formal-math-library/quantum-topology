import Canon.Lemmas.DerivedGeometry.EtaleLift.SquareZeroShift
import Canon.Lemmas.LanglandsStatement.LocalSystemsP1.OriginCoordinates.SmoothIndecomposables
import Canon.Lemmas.LanglandsStatement.LocalSystemsP1.OriginCoordinates.SplitFibres

/-!
# Coordinates at a rational point of a smooth algebra

Let `H` be a smooth algebra over a field of characteristic zero, for example the Hopf algebra of
a smooth group at its unit, and `f₁, …, fₙ` give a basis of `m/m²` at a rational point. For a map
`p : S → T` of commutative dg algebras with square-zero kernel, such as `C ⊕ N[j] → C`, a lift of
the `fᵢ` induces an equivalence from the fibre at the point of the maps out of the resolution of
`H` to that of the maps out of `k[x₁, …, xₙ]`. A simplex of the latter is a family of `n` cycles
of degree zero in the kernel with forms.

## Main definitions

* `DerivedGeometry.resolutionPointMap`: the point, as a map out of the resolution.
* `DerivedGeometry.squareZeroShiftFst`: the projection `C ⊕ N[j] → C`.

## Main results

* `DerivedGeometry.exists_coordinateMap`: lifts of the coordinates.
* `DerivedGeometry.isWeakEquivalence_fibrePrecomp_resolution`: the equivalence.
* `DerivedGeometry.isWeakEquivalence_fibrePrecomp_squareZeroShift`: the case of `C ⊕ N[j] → C`.
* `DerivedGeometry.eq_of_variableValue`, `DerivedGeometry.exists_variableValue_eq`: the simplices
  of the target are the families of `n` cycles of degree zero in the kernel.
-/

universe u

open CategoryTheory Simplicial Opposite InfinityCat DirectSum TensorProduct

noncomputable section

namespace DerivedGeometry

section SquareZero

variable {k : Type u} [Field k] {S T : CommDGAlgCat.{u} k}

/-- If the kernel of `p` squares to zero, so does that of `p` with forms. -/
theorem mul_eq_zero_of_tensorFormsHom (p : S ⟶ T)
    (hp : ∀ a b, p.hom.toAlgHom a = 0 → p.hom.toAlgHom b = 0 → a * b = 0)
    (d : SimplexCategoryᵒᵖ) (x y : ((tensorForms S).obj d).obj.carrier)
    (hx : ((tensorFormsHom p).app d).hom.toAlgHom x = 0)
    (hy : ((tensorFormsHom p).app d).hom.toAlgHom y = 0) : x * y = 0 := by
  classical
  induction d using Opposite.rec with | _ d => ?_
  induction d using SimplexCategory.rec with | _ m => ?_
  let K := LinearMap.ker p.hom.toAlgHom.toLinearMap
  have hrange : ∀ z : ((tensorForms S).obj (op ⦋m⦌)).obj.carrier,
      ((tensorFormsHom p).app (op ⦋m⦌)).hom.toAlgHom z = 0 →
        ∃ w : K ⊗[k] PolynomialForm k m,
          LinearMap.rTensor (PolynomialForm k m) K.subtype w = formsCoefficients S m z :=
      fun z hz =>
    (Module.Flat.rTensor_exact (PolynomialForm k m)
      (LinearMap.exact_subtype_ker_map p.hom.toAlgHom.toLinearMap) _).1
        ((formsCoefficients_tensorFormsHom p z).symm.trans
          ((congrArg (formsCoefficients T m) hz).trans (map_zero _)))
  -- a pure tensor with coefficient in the kernel against another one
  have hpure : ∀ (a b : K) (v w : ((polynomialForms k).obj (op ⦋m⦌)).obj.carrier),
      (CommDGAlgCat.tm (a : S.obj.carrier) v : CommDGAlgCat.TensorCarrier S
        ((polynomialForms k).obj (op ⦋m⦌))) * CommDGAlgCat.tm (b : S.obj.carrier) w = 0 := by
    intro a b v w
    induction v using DirectSum.Decomposition.inductionOn
        ((polynomialForms k).obj (op ⦋m⦌)).obj.deg with
    | zero => rw [CommDGAlgCat.tm_zero, zero_mul]
    | add v v' hv hv' => rw [CommDGAlgCat.tm_add, add_mul, hv, hv', add_zero]
    | @homogeneous i v =>
      have key : (CommDGAlgCat.tm (b : S.obj.carrier) w : CommDGAlgCat.TensorCarrier S
          ((polynomialForms k).obj (op ⦋m⦌))) =
            ∑ l ∈ (decompose S.obj.deg (b : S.obj.carrier)).support,
              CommDGAlgCat.tm (decompose S.obj.deg (b : S.obj.carrier) l : S.obj.carrier) w :=
        by
          conv_lhs => rw [← DirectSum.sum_support_decompose S.obj.deg (b : S.obj.carrier)]
          exact map_sum (AddMonoidHom.mk'
            (fun a => (CommDGAlgCat.tm a w : CommDGAlgCat.TensorCarrier S
              ((polynomialForms k).obj (op ⦋m⦌))))
            fun a a' => CommDGAlgCat.add_tm a a' w) _ _
      rw [key, Finset.mul_sum]
      refine Finset.sum_eq_zero fun l _ => ?_
      rw [CommDGAlgCat.tm_mul _ _ v.2 (decompose S.obj.deg (b : S.obj.carrier) l).2,
        hp _ _ (LinearMap.mem_ker.1 a.2) (by
          rw [CommDGAlgCat.map_decompose, show p.hom.toAlgHom (b : S.obj.carrier) = 0 from
            LinearMap.mem_ker.1 b.2, decompose_zero]
          rfl), CommDGAlgCat.zero_tm, smul_zero]
  obtain ⟨u, hu⟩ := hrange x hx
  obtain ⟨v, hv⟩ := hrange y hy
  rw [show x = (formsCoefficients S m).symm (LinearMap.rTensor _ K.subtype u) by
      rw [hu, LinearEquiv.symm_apply_apply],
    show y = (formsCoefficients S m).symm (LinearMap.rTensor _ K.subtype v) by
      rw [hv, LinearEquiv.symm_apply_apply]]
  clear hu hv
  induction u using TensorProduct.induction_on with
  | zero => rw [map_zero, map_zero, zero_mul]
  | add u u' h h' => rw [map_add, map_add, add_mul, h, h', add_zero]
  | tmul a s =>
    induction v using TensorProduct.induction_on with
    | zero => rw [map_zero, map_zero, mul_zero]
    | add v v' h h' => rw [map_add, map_add, mul_add, h, h', add_zero]
    | tmul b t => exact hpure a b s t

end SquareZero

section Smooth

variable {k : Type u} [Field k] [Algebra ℚ k] {H : Type u} [CommRing H] [Algebra k H]

/-- A point of `H`, as a map out of the resolution to any algebra. -/
def resolutionPointMap (εH : H →ₐ[k] k) (T : CommDGAlgCat.{u} k) :
    semifreeResolution (CommDGAlgCat.ofAlgebra k H) ⟶ T :=
  homOfPointMap (resolutionPointHom_of_ne εH) (resolutionPointHom_d εH) 0 (fun _ _ => rfl)
    (fun _ _ => mul_zero _) (fun _ _ _ => zero_mem _) (fun _ => (map_zero T.obj.d).symm)

theorem resolutionPointMap_apply (εH : H →ₐ[k] k) (T : CommDGAlgCat.{u} k)
    (x : (semifreeResolution (CommDGAlgCat.ofAlgebra k H)).obj.carrier) :
    (resolutionPointMap εH T).hom.toAlgHom x =
      algebraMap k _ (εH ((resolutionProj (CommDGAlgCat.ofAlgebra k H)).hom.toAlgHom x)) :=
  add_zero _

/-- Coordinates lift to a map from the polynomial algebra to the resolution. -/
theorem exists_coordinateMap {n : ℕ} (f : Fin n → H) :
    ∃ q : (polynomialDGAlgebra k n).1 ⟶ semifreeResolution (CommDGAlgCat.ofAlgebra k H),
      ∀ i, (resolutionProj (CommDGAlgCat.ofAlgebra k H)).hom.toAlgHom
        (q.hom.toAlgHom (MvPolynomial.X i : MvPolynomial (Fin n) k)) = f i := by
  choose g hg hgf using fun i => exists_degreeZero_resolutionProj_eq (k := k) H (f i)
  let z : Fin n → CommDGAlgCat.zeroCycles (semifreeResolution (CommDGAlgCat.ofAlgebra k H)) :=
    fun i => ⟨g i, hg i, eq_zero_of_neg_resolution H (by omega)
      ((semifreeResolution (CommDGAlgCat.ofAlgebra k H)).obj.d_mem (hg i))⟩
  refine ⟨CommDGAlgCat.ofZeroCyclesHom (MvPolynomial.aeval z), fun i => ?_⟩
  refine (congrArg (resolutionProj (CommDGAlgCat.ofAlgebra k H)).hom.toAlgHom ?_).trans (hgf i)
  exact congrArg Subtype.val (MvPolynomial.aeval_X z i)

/-- **Coordinates at a point of a smooth algebra give an equivalence of the fibres of the mapping
spaces along a square-zero map.** -/
theorem isWeakEquivalence_fibrePrecomp_resolution [Algebra.Smooth k H] (εH : H →ₐ[k] k) {n : ℕ}
    (f : Fin n → RingHom.ker εH) (b : Module.Basis (Fin n) k (RingHom.ker εH).Cotangent)
    (hb : ∀ i, b i = (RingHom.ker εH).toCotangent (f i)) {S T : CommDGAlgCat.{u} k} (p : S ⟶ T)
    (hp : ∀ a b, p.hom.toAlgHom a = 0 → p.hom.toAlgHom b = 0 → a * b = 0)
    (q : (polynomialDGAlgebra k n).1 ⟶ semifreeResolution (CommDGAlgCat.ofAlgebra k H))
    (hq : ∀ i, (resolutionProj (CommDGAlgCat.ofAlgebra k H)).hom.toAlgHom
      (q.hom.toAlgHom (MvPolynomial.X i : MvPolynomial (Fin n) k)) = (f i : H)) :
    HigherCat.IsWeakEquivalence (fibrePrecomp p (resolutionPointMap εH T) q) := by
  have hq₀ : ∀ i, q.hom.toAlgHom (MvPolynomial.X i : MvPolynomial (Fin n) k) ∈
      CommDGAlgCat.zeroCycles (semifreeResolution (CommDGAlgCat.ofAlgebra k H)) := fun i =>
    CommDGAlgCat.mem_zeroCycles_of_hom q _
  obtain ⟨c⟩ := exists_pointContraction_resolution εH f b hb
    (fun i => q.hom.toAlgHom (MvPolynomial.X i : MvPolynomial (Fin n) k)) (fun i => (hq₀ i).1) hq
  exact isWeakEquivalence_fibrePrecomp (resolutionPointHom_of_ne εH) (resolutionPointHom_d εH) c
    p (mul_eq_zero_of_tensorFormsHom p hp) _ (resolutionPointMap_apply εH T) (fun i => (hq₀ i).1)
    (fun i => (hq₀ i).2) q (fun _ => rfl)
    fun i => (congrArg εH (hq i)).trans (RingHom.mem_ker.1 (f i).2)

variable (k) (C N : Type u) [CommRing C] [Algebra k C] [AddCommGroup N] [Module k N] [Module C N]
  [Module Cᵐᵒᵖ N] [IsCentralScalar C N] [IsScalarTower k C N] (j : ℤ)

omit [Algebra ℚ k] in
/-- The projection `C ⊕ N[j] → C`. -/
def squareZeroShiftFst : squareZeroShift k C N j ⟶ CommDGAlgCat.ofAlgebra k C :=
  ObjectProperty.homMk
    { toAlgHom := TrivSqZeroExt.fstHom k C N
      map_mem := fun {m x} hx => by
        rcases eq_or_ne m 0 with rfl | hm
        · exact CommDGAlgCat.mem_degreeZeroDeg_zero _
        · show TrivSqZeroExt.fst x ∈ CommDGAlgCat.degreeZeroDeg k C m
          rw [hx.1 hm]
          exact zero_mem _
      map_d := fun x => map_zero (TrivSqZeroExt.fstHom k C N) }

omit [Algebra ℚ k] in
/-- The kernel of the projection squares to zero. -/
theorem mul_eq_zero_of_squareZeroShiftFst (x y : TrivSqZeroExt C N)
    (hx : (squareZeroShiftFst k C N j).hom.toAlgHom x = 0)
    (hy : (squareZeroShiftFst k C N j).hom.toAlgHom y = 0) : x * y = 0 := by
  have hx' : x.fst = 0 := hx
  have hy' : y.fst = 0 := hy
  ext <;> simp [hx', hy']

variable {k}

/-- **Coordinates at a point of a smooth algebra**: for `C ⊕ N[j] → C` the maps at the point out
of the resolution are those out of the polynomial algebra on the coordinates. -/
theorem isWeakEquivalence_fibrePrecomp_squareZeroShift [Algebra.Smooth k H] (εH : H →ₐ[k] k)
    {n : ℕ} (f : Fin n → RingHom.ker εH) (b : Module.Basis (Fin n) k (RingHom.ker εH).Cotangent)
    (hb : ∀ i, b i = (RingHom.ker εH).toCotangent (f i))
    (q : (polynomialDGAlgebra k n).1 ⟶ semifreeResolution (CommDGAlgCat.ofAlgebra k H))
    (hq : ∀ i, (resolutionProj (CommDGAlgCat.ofAlgebra k H)).hom.toAlgHom
      (q.hom.toAlgHom (MvPolynomial.X i : MvPolynomial (Fin n) k)) = (f i : H)) :
    HigherCat.IsWeakEquivalence
      (fibrePrecomp (squareZeroShiftFst k C N j) (resolutionPointMap εH _) q) :=
  isWeakEquivalence_fibrePrecomp_resolution εH f b hb _
    (mul_eq_zero_of_squareZeroShiftFst k C N j) q hq

end Smooth

end DerivedGeometry

end
