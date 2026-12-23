/-
A quadratic invariant on the Lie algebra of a nontrivial reductive group.
-/
import Canon.LanglandsStatement.AdjointQuotient
import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Structure.MaximalTorus
import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Structure.RootDatum.TraceForm
import Canon.Lemmas.Comodule.RForm
import Canon.Lemmas.LanglandsStatement.LocalSystemsP1.NonClassical.AffineLine
import Canon.Lemmas.LanglandsStatement.LocalSystemsP1.TangentZero

/-!
# A quadratic invariant on the Lie algebra

In a faithful representation the trace form of a connected reductive group is nondegenerate on
the Lie algebra. If the group is not trivial some element has a nonzero trace square, so the trace
square is an invariant function on the adjoint quotient whose restriction to the line through
that element is a nonzero multiple of the square.

## Main results

* `NonClassicalClause.exists_pointDerivation_trace_ne_zero`
* `NonClassicalClause.exists_line_and_invariant`
-/

universe u

open CategoryTheory DerivedGeometry TrivSqZeroExt Polynomial Coalgebra WithConv

noncomputable section

namespace LanglandsStatement.LocalSystemsP1.NonClassicalClause

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {d : ℕ} {c : Fin d → Fin d → H}

section matrices

variable {R : Type u} [CommRing R] [Algebra k R]

/-- The matrix of a point in a matrix of coefficients. -/
def pointMatrix (c : Fin d → Fin d → H) (g : HopfAlgebra.Points k H R) :
    Matrix (Fin d) (Fin d) R :=
  Matrix.of fun i j => g.val.ofConv (c i j)

/-- The matrix of a product is the product of the matrices. -/
theorem pointMatrix_mul (hc : FDComod.IsComatrix (k := k) c) (g h : HopfAlgebra.Points k H R) :
    pointMatrix c (g * h) = pointMatrix c g * pointMatrix c h := by
  ext i j
  rw [Matrix.mul_apply]
  change (g.val * h.val).ofConv (c i j) = _
  rw [AlgHom.convMul_apply, hc.1, map_sum]
  exact Finset.sum_congr rfl fun l _ => Algebra.TensorProduct.lift_tmul _ _ _ _ _

/-- The matrix of the unit is the identity. -/
theorem pointMatrix_one (hc : FDComod.IsComatrix (k := k) c) :
    pointMatrix c (1 : HopfAlgebra.Points k H R) = 1 := by
  ext i j
  change (1 : WithConv (H →ₐ[k] R)).ofConv (c i j) = _
  rw [AlgHom.convOne_apply, hc.2, Matrix.one_apply]
  split_ifs <;> simp

end matrices

/-- The trace of the square of the linear part of a point over the dual numbers. -/
def traceSquare (c : Fin d → Fin d → H) (R : CommAlgCat.{u} k)
    (x : (pointReduction k H R).ker) : R :=
  ((pointMatrix c x.1).map snd * (pointMatrix c x.1).map snd).trace

/-- The trace of the square commutes with change of algebra. -/
theorem traceSquare_map (c : Fin d → Fin d → H) {R S : CommAlgCat.{u} k} (f : R ⟶ S)
    (x : (pointReduction k H R).ker) :
    traceSquare c S ((lieAlgebraFunctor k H).map f x) = f.hom (traceSquare c R x) := by
  simp only [traceSquare, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, map_sum, map_mul]
  rfl

/-- The trace of the square is invariant under the adjoint action. -/
theorem traceSquare_conjugateByConstant (hc : FDComod.IsComatrix (k := k) c) (R : CommAlgCat.{u} k)
    (g : HopfAlgebra.Points k H R) (x : (pointReduction k H R).ker) :
    traceSquare c R (conjugateByConstant k H R g x) = traceSquare c R x := by
  have hinl : ∀ h : HopfAlgebra.Points k H R, pointMatrix c (constantPoint k H R h) =
      (pointMatrix c h).map inl := fun h => Matrix.ext fun i j => rfl
  have hX : (pointMatrix c (conjugateByConstant k H R g x).1).map snd =
      pointMatrix c g * (pointMatrix c x.1).map snd * pointMatrix c g⁻¹ := by
    change (pointMatrix c (constantPoint k H R g * x.1 * (constantPoint k H R g)⁻¹)).map snd = _
    rw [← map_inv, pointMatrix_mul hc, pointMatrix_mul hc, hinl, hinl]
    ext i j
    simp only [Matrix.map_apply, Matrix.mul_apply, snd_sum, Finset.sum_mul, snd_mul, fst_mul,
      fst_inl, snd_inl, smul_zero, add_zero, zero_add, op_smul_eq_smul, smul_eq_mul, mul_zero]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have h1 : pointMatrix c g⁻¹ * pointMatrix c g = 1 := by
    rw [← pointMatrix_mul hc, inv_mul_cancel, pointMatrix_one hc]
  rw [traceSquare, hX, traceSquare]
  generalize pointMatrix c g = A at h1 ⊢
  generalize pointMatrix c g⁻¹ = B at h1 ⊢
  generalize (pointMatrix c x.1).map snd = Y
  calc (A * Y * B * (A * Y * B)).trace = (A * (Y * (B * A) * Y) * B).trace := by
        simp only [Matrix.mul_assoc]
    _ = (B * (A * (Y * Y))).trace := by rw [h1, Matrix.mul_one, Matrix.trace_mul_comm]
    _ = (Y * Y).trace := by rw [← Matrix.mul_assoc, h1, Matrix.one_mul]

/-- The invariant function on the adjoint quotient. -/
def invariantFunction (hc : FDComod.IsComatrix (k := k) c) :
    (adjointQuotient k H).toBasedCategory ⥤ᵇ
      (ClassicalPrestack.affineLine k).toBasedCategory where
  obj a := ClassicalPrestack.affineLine.point k a.base (traceSquare c a.base a.point)
  map {a b} φ := ⟨φ.base, (traceSquare_map c φ.base a.point).symm.trans
    ((traceSquare_conjugateByConstant hc b.base φ.elem _).symm.trans
      (congrArg (traceSquare c b.base) φ.act_map))⟩
  map_id _ := rfl
  map_comp _ _ := rfl
  w := rfl

/-- A multiple of a point derivation, as a point over the dual numbers. -/
def tangentHom (D : HopfAlgebra.PointDerivation k H) {R : CommAlgCat.{u} k} (r : R) :
    H →ₐ[k] DualNumber R where
  toFun h := ⟨algebraMap k R (counit h),
    r * algebraMap k R (HopfAlgebra.PointDerivation.toForm k H D h)⟩
  map_one' := TrivSqZeroExt.ext (by simp) (by simp [HopfAlgebra.PointDerivation.toForm_one])
  map_mul' a b := by
    let δ := HopfAlgebra.PointDerivation.toForm k H D
    refine TrivSqZeroExt.ext ?_ ?_
    · change algebraMap k R (counit (a * b)) =
        algebraMap k R (counit a) * algebraMap k R (counit b)
      simp
    · change r * algebraMap k R (δ (a * b)) = algebraMap k R (counit a) *
        (r * algebraMap k R (δ b)) + r * algebraMap k R (δ a) * algebraMap k R (counit b)
      simp only [δ, HopfAlgebra.PointDerivation.toForm_mul, map_add, map_mul]
      ring
  map_zero' := TrivSqZeroExt.ext (by simp) (by simp)
  map_add' a b := TrivSqZeroExt.ext
    (by change algebraMap k R (counit (a + b)) = algebraMap k R (counit a) +
          algebraMap k R (counit b)
        simp)
    (by change r * algebraMap k R (HopfAlgebra.PointDerivation.toForm k H D (a + b)) =
          r * algebraMap k R (HopfAlgebra.PointDerivation.toForm k H D a) +
            r * algebraMap k R (HopfAlgebra.PointDerivation.toForm k H D b)
        simp [mul_add])
  commutes' a := TrivSqZeroExt.ext
    (by change algebraMap k R (counit (algebraMap k H a)) = algebraMap k R a
        simp)
    (by change r * algebraMap k R (HopfAlgebra.PointDerivation.toForm k H D _) = 0
        simp [Algebra.algebraMap_eq_smul_one a, HopfAlgebra.PointDerivation.toForm_one])

/-- The value of the universal point under a map. -/
theorem ofConv_ofAlgHom {R : Type u} [CommRing R] [Algebra k R] (f : H →ₐ[k] R) :
    (HopfAlgebra.Points.ofAlgHom k H f).val.ofConv = f :=
  AlgHom.ext fun _ => rfl

/-- The point of the Lie algebra on a multiple of a point derivation. -/
def tangentPoint (D : HopfAlgebra.PointDerivation k H) (R : CommAlgCat.{u} k) (r : R) :
    (pointReduction k H R).ker :=
  ⟨HopfAlgebra.Points.ofAlgHom k H (tangentHom D r), by
    refine MonoidHom.mem_ker.2 (Units.ext (ofConv_injective (AlgHom.ext fun h => ?_)))
    exact (AlgHom.convOne_apply h).symm⟩

/-- The line through a point derivation. -/
def tangentLine (D : HopfAlgebra.PointDerivation k H) :
    (ClassicalPrestack.affineLine k).toBasedCategory ⥤ᵇ
      (adjointQuotient k H).toBasedCategory where
  obj a := ⟨a.1, tangentPoint D a.1 a.2⟩
  map {a b} φ := ⟨φ.val, 1, by
    refine (congrArg (fun f : Function.End _ => f _) (map_one _)).trans ?_
    refine Subtype.ext (Units.ext (ofConv_injective (AlgHom.ext fun h => ?_)))
    refine TrivSqZeroExt.ext ((φ.val.hom.commutes _)) ?_
    change φ.val.hom (a.2 * algebraMap k a.1 _) = b.2 * algebraMap k b.1 _
    rw [map_mul, φ.val.hom.commutes]
    exact congrArg (· * _) φ.2⟩
  map_id _ := ActedFunctor.QuotientPoint.Hom.ext rfl rfl
  map_comp {a b c} φ ψ := ActedFunctor.QuotientPoint.Hom.ext rfl <| by
    change (1 : HopfAlgebra.Points k H c.1) = 1 * HopfAlgebra.pointsMap k H ψ.val.hom 1
    rw [map_one, mul_one]
  w := rfl

/-- Functors to the affine line with the same underlying functors and the same values agree. -/
theorem affineLine_functor_ext {D : Type*} [Category D]
    {F G : D ⥤ (ClassicalPrestack.affineLine k).obj} (hobj : ∀ a, F.obj a = G.obj a)
    (hπ : F ⋙ (ClassicalPrestack.affineLine k).p = G ⋙ (ClassicalPrestack.affineLine k).p) :
    F = G := by
  refine CategoryTheory.Functor.ext hobj fun a b f => ?_
  have : (ClassicalPrestack.affineLine k).p.Faithful :=
    inferInstanceAs (CategoryOfElements.π (forget (CommAlgCat.{u} k))).Faithful
  apply (ClassicalPrestack.affineLine k).p.map_injective
  rw [Functor.map_comp, Functor.map_comp, eqToHom_map, eqToHom_map]
  exact Functor.congr_hom hπ f

variable [IsAlgClosed k] [CharZero k] [ConnectedSpace (PrimeSpectrum H)]

attribute [local instance] FDComod.lieActionLieRingModule FDComod.lieActionLieModule

/-- Some element of the Lie algebra of a nontrivial connected reductive group has a nonzero trace
square in a faithful representation. -/
theorem exists_pointDerivation_trace_ne_zero (hH : HopfAlgebra.IsReductive k H)
    (hnt : ¬ Function.Bijective (algebraMap k H)) :
    ∃ (d : ℕ) (c : Fin d → Fin d → H) (D : HopfAlgebra.PointDerivation k H),
      FDComod.IsComatrix (k := k) c ∧
      ((Matrix.of fun i j => HopfAlgebra.PointDerivation.toForm k H D (c i j)) *
        (Matrix.of fun i j => HopfAlgebra.PointDerivation.toForm k H D (c i j))).trace ≠ 0 := by
  have := hH.1
  obtain ⟨X, _, _, _, φ, hφ, hmax⟩ := HopfAlgebra.exists_minimal_isTorus_ker (k := k) (H := H)
  obtain ⟨M, hM⟩ := HopfAlgebra.exists_comodule_adjoin_coeffSpan_eq_top (k := k) (H := H)
  obtain ⟨ξ, hξ⟩ : ∃ ξ : HopfAlgebra.PointDerivation k H, ξ ≠ 0 := by
    by_contra h
    push Not at h
    have : Subsingleton (HopfAlgebra.PointDerivation k H) := ⟨fun a b => (h a).trans (h b).symm⟩
    exact hnt HopfAlgebra.bijective_algebraMap_of_subsingleton_pointDerivation
  let B := LieModule.traceForm k (HopfAlgebra.PointDerivation k H) M
  obtain ⟨η, hη⟩ : ∃ η, B ξ η ≠ 0 := by
    by_contra h
    push Not at h
    exact hξ (hH.eq_zero_of_forall_traceForm hφ hM
      (fun ζ hζ => hH.mem_range_torusLieHom_of_forall_lie_eq_zero hφ hmax hζ) h)
  obtain ⟨D, hD⟩ : ∃ D, B D D ≠ 0 := by
    by_contra h
    push Not at h
    apply hη
    have hs : B η ξ = B ξ η := LieModule.traceForm_comm k _ M η ξ
    have h2 := h (ξ + η)
    simp only [map_add, LinearMap.add_apply, h ξ, h η, hs, zero_add, add_zero] at h2
    exact (mul_eq_zero.1 ((two_mul _).trans h2)).resolve_left two_ne_zero
  let b := Module.finBasis k M
  refine ⟨_, FDComod.coeff M b, D, FDComod.isComatrix_coeff M b, fun h => hD ?_⟩
  have hmat : LinearMap.toMatrix b b (FDComod.lieAction M D) =
      Matrix.of fun i j => HopfAlgebra.PointDerivation.toForm k H D (FDComod.coeff M b i j) := by
    ext i j
    rw [LinearMap.toMatrix_apply, FDComod.lieAction_apply, FDComod.act_basis]
    simp [Finsupp.single_apply]
  rw [show B D D = LinearMap.trace k M (FDComod.lieAction M D ∘ₗ FDComod.lieAction M D) from rfl,
    LinearMap.trace_eq_matrix_trace k b, LinearMap.toMatrix_comp b b b, hmat]
  exact h

/-- A line in the Lie algebra of a nontrivial reductive group and two invariant functions on the
adjoint quotient that agree on the origin and restrict to a nonzero multiple of the square and to
zero. -/
theorem exists_line_and_invariant (hH : HopfAlgebra.IsReductive k H)
    (hnt : ¬ Function.Bijective (algebraMap k H)) :
    ∃ (l : (ClassicalPrestack.affineLine k).toBasedCategory ⥤ᵇ
        (adjointQuotient k H).toBasedCategory)
      (f f₀ : (adjointQuotient k H).toBasedCategory ⥤ᵇ
        (ClassicalPrestack.affineLine k).toBasedCategory) (e : k),
      -2 * e ≠ 0 ∧
      l.toFunctor ⋙ f.toFunctor = (polynomialMap (Polynomial.C e * Polynomial.X ^ 2)).toFunctor ∧
      l.toFunctor ⋙ f₀.toFunctor =
        (polynomialMap (Polynomial.C (0 : k) * Polynomial.X ^ 2)).toFunctor ∧
      (adjointQuotientZero k H).toFunctor ⋙ f.toFunctor =
        (adjointQuotientZero k H).toFunctor ⋙ f₀.toFunctor ∧
      l.obj (ClassicalPrestack.affineLine.point k (CommAlgCat.of k k) 0) =
        (adjointQuotientZero k H).obj ⟨CommAlgCat.of k k, PUnit.unit⟩ := by
  obtain ⟨d, c, D, hc, hD⟩ := exists_pointDerivation_trace_ne_zero hH hnt
  let T : Matrix (Fin d) (Fin d) k :=
    Matrix.of fun i j => HopfAlgebra.PointDerivation.toForm k H D (c i j)
  let f := invariantFunction hc
  let p₀ : k[X] := C (0 : k) * Polynomial.X ^ 2
  refine ⟨tangentLine D, f, BasedFunctor.comp f (polynomialMap p₀), (T * T).trace,
    mul_ne_zero (neg_ne_zero.2 two_ne_zero) hD, affineLine_functor_ext (fun a => ?_) rfl,
    affineLine_functor_ext (fun a => ?_) rfl, affineLine_functor_ext (fun a => ?_) rfl, ?_⟩
  · refine congrArg (ClassicalPrestack.affineLine.point k a.1) ?_
    have hsnd : (pointMatrix c (tangentPoint D a.1 a.2).1).map snd =
        Matrix.of (fun i j => a.2 * algebraMap k a.1 (T i j)) := rfl
    change ((pointMatrix c (tangentPoint D a.1 a.2).1).map snd *
      (pointMatrix c (tangentPoint D a.1 a.2).1).map snd).trace =
        aeval (R := k) (A := a.1) a.2 _
    rw [hsnd, map_mul, aeval_C, map_pow, aeval_X]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.of_apply, map_sum,
      map_mul, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  · refine congrArg (ClassicalPrestack.affineLine.point k a.1) ?_
    simp [p₀]
    rfl
  · refine congrArg (ClassicalPrestack.affineLine.point k a.base) ?_
    change traceSquare c a.base 1 = aeval (R := k) (traceSquare c a.base 1) p₀
    have hz : (pointMatrix c (1 : HopfAlgebra.Points k H (DualNumber a.base))).map snd = 0 := by
      rw [pointMatrix_one hc]
      ext i j
      simp [Matrix.one_apply, apply_ite snd]
    simp [p₀, traceSquare, hz]
  · refine congrArg (fun x => (⟨CommAlgCat.of k k, x⟩ :
      ActedFunctor.QuotientPoint (adjointActedFunctor k H))) ?_
    refine Subtype.ext (Units.ext (ofConv_injective (AlgHom.ext fun h => ?_)))
    refine Eq.trans ?_ (AlgHom.convOne_apply h).symm
    exact TrivSqZeroExt.ext rfl (zero_mul _)

end LanglandsStatement.LocalSystemsP1.NonClassicalClause

end
