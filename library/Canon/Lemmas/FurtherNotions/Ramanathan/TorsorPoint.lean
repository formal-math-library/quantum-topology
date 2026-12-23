/-
Parabolic subalgebras of the adjoint bundle of a torsor over a function field.
-/
import Canon.Lemmas.FurtherNotions.Ramanathan.FunctionField
import Canon.Lemmas.FurtherNotions.Ramanathan.RowAction
import Canon.Lemmas.FurtherNotions.Semistable.RowValues
import Canon.Lemmas.FurtherProofs.CurveTorsor.Torsor
import Canon.Lemmas.SatakeTheory.Parabolic.Levi

/-!
# Torsors with a point

A point `p` of a torsor `Q` under `G` over a field `F` identifies the adjoint bundle of `Q` with the
Lie algebra of `G` over `F` and the bundle of a representation with the representation.  The point
`p g` changes the first identification by the adjoint action of `g`.  So a subbundle of the adjoint
bundle that is closed under brackets and contains its orthogonal by nilpotent elements is the Lie
algebra of a parabolic subgroup at some point of `Q`.

## Main definitions

* `HopfAlgebra.AffineTorsor.rowsAt`: the values of the sections of an associated bundle.
* `HopfAlgebra.AffineTorsor.lieAt`: the values of the sections of the adjoint bundle.
* `HopfAlgebra.AffineTorsor.translate`: the point `p g`.

## Main result

* `HopfAlgebra.AffineTorsor.exists_lieValue_mem_iff`: parabolic subalgebras.
-/

noncomputable section

open CurveTorsor Module SatakeTheory.Parabolic WithConv
open scoped Matrix TensorProduct

universe u

namespace HopfAlgebra

attribute [local instance 100] LieRing.ofAssociativeRing

/-- The Lie algebra of a closed subgroup over a larger field. -/
theorem mem_range_baseChange_map_iff {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
    [Algebra.FiniteType k H] {F : Type u} [Field F] [Algebra k F] (J : Ideal H) [J.IsHopfIdeal k]
    {x : F ⊗[k] PointDerivation k H} :
    x ∈ LinearMap.range ((PointDerivation.map
        (Bialgebra.Quotient.mkBialgHom (R := k) J)).toLinearMap.baseChange F) ↔
      extendEquiv F x ∈
        Submodule.span F (extend F '' (idealLie k J : Set (PointDerivation k H))) := by
  have hE (y : PointDerivation k H) : extendEquiv F (1 ⊗ₜ y) = extend F y :=
    extendLinearEquiv_tmul F y
  constructor
  · rintro ⟨y, rfl⟩
    induction y using TensorProduct.induction_on with
    | zero => rw [map_zero, map_zero]; exact zero_mem _
    | add y z hy hz => rw [map_add, map_add]; exact add_mem hy hz
    | tmul r y =>
      have h : r ⊗ₜ[k] PointDerivation.map (Bialgebra.Quotient.mkBialgHom (R := k) J) y =
          r • ((1 : F) ⊗ₜ PointDerivation.map (Bialgebra.Quotient.mkBialgHom (R := k) J) y) := by
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      refine (congrArg (extendEquiv F) h).symm ▸ ?_
      rw [map_smul, hE]
      exact Submodule.smul_mem _ r (Submodule.subset_span ⟨_, map_mkBialgHom_mem J y, rfl⟩)
  · intro h
    have hle : Submodule.span F (extend F '' (idealLie k J : Set (PointDerivation k H))) ≤
        (LinearMap.range ((PointDerivation.map
          (Bialgebra.Quotient.mkBialgHom (R := k) J)).toLinearMap.baseChange F)).map
            (extendLinearEquiv F).toLinearMap := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨y, hy, rfl⟩
      obtain ⟨η, rfl⟩ := exists_map_mkBialgHom_eq J hy
      exact ⟨_, ⟨1 ⊗ₜ η, rfl⟩, hE _⟩
    obtain ⟨z, hz, hzx⟩ := hle h
    rwa [← (extendLinearEquiv F).injective hzx]

namespace AffineTorsor

variable {k H F : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Field F] [Algebra k F]
  (Q : AffineTorsor k H F) (p : Q.A →ₐ[F] F) {d n : ℕ} {c : Fin n → Fin n → H}
  (hc : FDComod.IsComatrix (k := k) c)

/-- The values of the sections of an associated bundle at a point of the torsor. -/
def rowsAt : Q.rows c ≃ₗ[F] (Fin n → F) :=
  .ofBijective _ (Q.bijective_comp p hc)

/-- The coordinates of the values. -/
theorem rowsAt_apply (v : Q.rows c) (j : Fin n) : Q.rowsAt p hc v j = p ((v : Fin n → Q) j) :=
  rfl

/-- The translate of a point of the torsor by a point of the group. -/
def translate (g : WithConv (F ⊗[k] H →ₐ[F] F)) : Q.A →ₐ[F] F where
  __ := Q.isAlgebraCoaction.act (p.restrictScalars k) (extendPoint.symm g)
  commutes' r := (Q.isAlgebraCoaction.act_algebraMap Q.isTorsor.isInvariantOver _ _ r).trans
    (p.commutes r)

/-- The values at the translate. -/
theorem rowsAt_translate (g : WithConv (F ⊗[k] H →ₐ[F] F)) (v : Q.rows c) :
    Q.rowsAt (Q.translate p g) hc v = Q.rowsAt p hc v ᵥ*
      formMatrix (fun i j ↦ (1 : F) ⊗ₜ[k] c i j) (toConv g.ofConv.toLinearMap) := by
  refine funext fun j ↦ (Q.isAlgebraCoaction.act_apply (p.restrictScalars k) _ _).trans ?_
  refine (congrArg _ ((RightComodule.IsAlgebraCoaction.mem_equivariantRows _ _).1 v.2 j)).trans ?_
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ Algebra.TensorProduct.lift_tmul ..

variable [Algebra.FiniteType k H] (e : Basis (Fin d) k (PointDerivation k H))

/-- The values of the sections of the adjoint bundle as elements of the Lie algebra over `F`. -/
def lieAt : Q.rows (adjointCoeff e) ≃ₗ[F] PointDerivation F (F ⊗[k] H) :=
  Q.lieValue p e ≪≫ₗ (extendEquiv F).toLinearEquiv

/-- The values in terms of a basis. -/
theorem lieAt_apply (a : Q.rows (adjointCoeff e)) :
    Q.lieAt p e a = ∑ l, p ((a : Fin d → Q) l) • extend F (e l) := by
  refine (congrArg (extendLinearEquiv F) (Q.lieValue_apply p e a)).trans ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [← extendLinearEquiv_tmul, ← map_smul, TensorProduct.smul_tmul', smul_eq_mul, mul_one]

/-- The action of the adjoint bundle in terms of values. -/
theorem rowsAt_adjointAction (a : Q.rows (adjointCoeff e)) (v : Q.rows c) :
    Q.rowsAt p hc (Q.adjointAction e hc a v) = Q.rowsAt p hc v ᵥ*
      formMatrix (fun i j ↦ (1 : F) ⊗ₜ[k] c i j)
        (toConv (PointDerivation.toForm F _ (Q.lieAt p e a))) := by
  refine funext fun j ↦ (congrArg p (Q.adjointAction_apply e hc a v j)).trans ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_sum, rowsAt_apply, lieAt_apply]
  simp only [formMatrix, Matrix.of_apply, map_sum, map_smul, LinearMap.sum_apply,
    LinearMap.smul_apply, toForm_extend, Finset.mul_sum, smul_eq_mul]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [p.map_smul_of_tower, map_mul, Algebra.smul_def, mul_comm, mul_comm (p _), mul_assoc]
  rfl

/-- **Another point of the torsor** changes the values by the adjoint action. -/
theorem lieAt_eq_adjoint (g : WithConv (F ⊗[k] H →ₐ[F] F)) (a : Q.rows (adjointCoeff e)) :
    Q.lieAt p e a =
      lieAdjointRepresentation F (F ⊗[k] H) g (Q.lieAt (Q.translate p g) e a) := by
  obtain ⟨n, c, hc, hgen⟩ := exists_comatrix_adjoin_eq_top (k := k) (H := H)
  let c' (i j : Fin n) : F ⊗[k] H := 1 ⊗ₜ c i j
  have hc' : FDComod.IsComatrix (k := F) c' := isComatrix_tmul F hc
  have h1 : formMatrix c' (toConv (PointDerivation.toForm F _ (Q.lieAt p e a))) *
      formMatrix c' (toConv g.ofConv.toLinearMap) =
        formMatrix c' (toConv g.ofConv.toLinearMap) * formMatrix c' (toConv
          (PointDerivation.toForm F _ (Q.lieAt (Q.translate p g) e a))) := by
    refine Matrix.ext_iff_vecMul.2 fun w ↦ ?_
    obtain ⟨v, rfl⟩ := (Q.rowsAt p hc).surjective w
    have h := Q.rowsAt_translate p hc g (Q.adjointAction e hc a v)
    rw [rowsAt_adjointAction, rowsAt_adjointAction, rowsAt_translate, Matrix.vecMul_vecMul,
      Matrix.vecMul_vecMul] at h
    exact h.symm
  have h2 : formMatrix c' (toConv g.ofConv.toLinearMap) *
      formMatrix c' (toConv (pointInv g.ofConv).toLinearMap) = 1 := by
    rw [← formMatrix_mul hc', ← formMatrix_one hc', ← AlgHom.toLinearMap_convOne,
      ← mul_inv_cancel g]
    exact congrArg _ (AlgHom.toLinearMap_convMul _ _).symm
  refine eq_of_formMatrix_eq hgen ?_
  change formMatrix c' _ = formMatrix c' _
  rw [lieAdjointRepresentation_apply, PointDerivation.toConv_toForm_adjoint, formMatrix_mul hc',
    formMatrix_mul hc', ← h1, mul_assoc, h2, mul_one]

variable [CharZero k] [IsAlgClosed k] [ConnectedSpace (PrimeSpectrum H)]

/-- **Parabolic subalgebras at a point of a torsor.** Let the trace form of a representation of the
Lie algebra over a function field be non-degenerate.  A subalgebra that contains its orthogonal, by
nilpotent elements, consists of the values of the sections of the adjoint bundle that have values in
the Lie algebra of a parabolic subgroup at another point. -/
theorem exists_lieValue_mem_iff (hH : IsReductive k H) {X : Type u} [AddCommGroup X]
    [Module.Free ℤ X] [Module.Finite ℤ X] (P : BorelTorus k H X) {V : Type*} [AddCommGroup V]
    [Module F V] [FiniteDimensional F V]
    {f : F ⊗[k] PointDerivation k H →ₗ⁅F⁆ Module.End F V}
    (hf : ∀ x, (∀ y, LinearMap.trace F V (f x * f y) = 0) → x = 0)
    {q : LieSubalgebra F (F ⊗[k] PointDerivation k H)}
    (hq : ∀ x, (∀ y ∈ q, LinearMap.trace F V (f x * f y) = 0) → x ∈ q ∧ IsNilpotent (f x)) :
    ∃ (p' : Q.A →ₐ[F] F) (l : X →+ ℤ), ∀ a, Q.lieValue p e a ∈ q ↔ Q.lieValue p' e a ∈
      LinearMap.range ((PointDerivation.map (Bialgebra.Quotient.mkBialgHom (R := k)
        (attractorIdeal (innerAction P.torus) l))).toLinearMap.baseChange F) := by
  let E := extendEquiv (k := k) (H := H) F
  have hE (x : PointDerivation F (F ⊗[k] H)) : E (E.symm x) = x := E.apply_symm_apply x
  have hE' (x : F ⊗[k] PointDerivation k H) : E.symm (E x) = x := E.symm_apply_apply x
  obtain ⟨g, l, h⟩ := hH.exists_eq_map_idealLie_attractor P (f := f.comp E.symm.toLieHom)
    (q := q.comap E.symm.toLieHom) (fun x hx ↦ by
      rw [← hE x, hf (E.symm x) fun y ↦ hE' y ▸ hx (E y), map_zero]) fun x hx ↦
      hq (E.symm x) fun y hy ↦ hE' y ▸ hx (E y) (show E.symm (E y) ∈ q from (hE' y).symm ▸ hy)
  refine ⟨Q.translate p g, l, fun a ↦ ?_⟩
  have h1 : Q.lieValue p e a ∈ q ↔ Q.lieAt p e a ∈ (q.comap E.symm.toLieHom).toSubmodule :=
    iff_of_eq (congrArg (· ∈ q) (hE' _).symm)
  rw [mem_range_baseChange_map_iff, h1, h, Q.lieAt_eq_adjoint p e g a]
  refine ⟨fun ⟨y, hy, hya⟩ ↦ ?_, fun ha ↦ ⟨_, ha, rfl⟩⟩
  exact Representation.apply_bijective .. |>.1 hya ▸ hy

end AffineTorsor

end HopfAlgebra
