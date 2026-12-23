/-
Extension of equivariant matrices from a maximal torus to the regular points.
-/
import Canon.Lemmas.AffineGroup.Smooth
import Canon.Lemmas.StatementNotions.GenusOne.Discriminant
import Canon.Lemmas.StatementNotions.GenusOne.FibreFunctions

/-!
# Equivariant matrices near the regular points

A matrix of functions on a maximal torus that is equivariant for the normaliser extends, up to a
power of the discriminant, to an equivariant matrix of functions on the group; the quotient by this
power is integral over the functions.

## Main results

* `FurtherNotions.TorusCentre.exists_extension`
-/

noncomputable section

open AffineGroup SatakeCategory StatementNotions.CommutingPairs StatementNotions.GenusOne
open Polynomial TensorProduct
open HopfAlgebra hiding Points

namespace FurtherNotions.TorusCentre

variable {H : Type} [CommRing H] [HopfAlgebra ℂ H] [Algebra.FiniteType ℂ H]
  [ConnectedSpace (PrimeSpectrum H)]
  {Λ Y ι : Type} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] [AddCommGroup Y] [Finite ι]
  {R : RootDatum ι Λ Y} {φ₀ : H →ₐc[ℂ] AddMonoidAlgebra ℂ Λ} {N : ℕ} {c : Fin N → Fin N → H}

omit [Algebra.FiniteType ℂ H] [ConnectedSpace (PrimeSpectrum H)] in
/-- The conjugate of a matrix by a product of points. -/
theorem conj_pointMatrix_mul (hc : FDComod.IsComatrix (k := ℂ) c) (x y : Points ℂ H ℂ)
    (M : Matrix (Fin N) (Fin N) ℂ) : pointMatrix c (x * y) * M * pointMatrix c (x * y)⁻¹ =
      pointMatrix c x * (pointMatrix c y * M * pointMatrix c y⁻¹) * pointMatrix c x⁻¹ := by
  rw [mul_inv_rev, pointMatrix_mul hc, pointMatrix_mul hc]
  simp only [Matrix.mul_assoc]

/-- **An equivariant matrix on a maximal torus** extends to the conjugates of the torus, up to a
power of the discriminant. -/
theorem exists_extension (F : RootDecomposition φ₀ R) {D : H} (hD0 : D ≠ 0)
    (hD : D ∈ classFunctions ℂ H)
    (hD1 : ∀ τ, (torusPoints φ₀ τ).hom D ≠ 0 → ∀ i, characterValue (R.root i) τ ≠ 1)
    (hD2 : ∀ x : Points ℂ H ℂ, x.hom D ≠ 0 → ∃ g τ, x = g * torusPoints φ₀ τ * g⁻¹)
    (hc : FDComod.IsComatrix (k := ℂ) c) {B : Matrix (Fin N) (Fin N) H}
    (hB : ∀ m ∈ torusNormaliser φ₀, ∀ x : Points ℂ H ℂ, B.map (m * x * m⁻¹).hom =
      pointMatrix c m * B.map x.hom * pointMatrix c m⁻¹) :
    ∃ (k : ℕ) (B' : Matrix (Fin N) (Fin N) H), ∀ (g : Points ℂ H ℂ) τ,
      B'.map (g * torusPoints φ₀ τ * g⁻¹).hom = (torusPoints φ₀ τ).hom D ^ k •
        (pointMatrix c g * B.map (torusPoints φ₀ τ).hom * pointMatrix c g⁻¹) := by
  have := isDomain_of_connectedSpace ℂ H
  have := smooth_of_finiteType_of_charZero ℂ H
  have : IsDomain (H ⊗[ℂ] AddMonoidAlgebra ℂ Λ) := by
    have : UniqueSums Λ :=
      (Module.Free.chooseBasis ℤ Λ).repr.toAddEquiv.uniqueSums_iff.mpr inferInstance
    have : IsDomain (AddMonoidAlgebra H Λ) := NoZeroDivisors.to_isDomain _
    exact (AddMonoidAlgebra.scalarTensorEquiv ℂ H (M := Λ)).toMulEquiv.isDomain _
  have : Algebra.FiniteType ℂ (H ⊗[ℂ] AddMonoidAlgebra ℂ Λ) := by
    have : Algebra.FiniteType ℂ (AddMonoidAlgebra ℂ Λ) :=
      AddMonoidAlgebra.finiteType_iff_group_fg.2 (Module.Finite.iff_addGroup_fg.1 inferInstance)
    exact .trans ‹Algebra.FiniteType ℂ H› (Algebra.FiniteType.baseChange H)
  let g₀ : Points ℂ H (H ⊗[ℂ] AddMonoidAlgebra ℂ Λ) := .of Algebra.TensorProduct.includeLeft
  let τ₀ : Points ℂ H (H ⊗[ℂ] AddMonoidAlgebra ℂ Λ) :=
    torusPoints φ₀ (.of Algebra.TensorProduct.includeRight)
  let M := pointMatrix c g₀ * B.map τ₀.hom * pointMatrix c g₀⁻¹
  let D₀ := (g₀ * τ₀ * g₀⁻¹).hom
  -- the points of the source
  let y (g : Points ℂ H ℂ) (τ : Points ℂ (AddMonoidAlgebra ℂ Λ) ℂ) :=
    Algebra.TensorProduct.productMap g.hom τ.hom
  have hy (g τ) : (y g τ).comp D₀ = (g * torusPoints φ₀ τ * g⁻¹).hom ∧
      M.map (y g τ) = pointMatrix c g * B.map (torusPoints φ₀ τ).hom * pointMatrix c g⁻¹ := by
    have hg : Points.map (y g τ) g₀ = g := Points.ext fun a => by simp [y, g₀]
    have hτ : Points.map (y g τ) τ₀ = torusPoints φ₀ τ := Points.ext fun a =>
      (Algebra.TensorProduct.productMap_apply_tmul _ _ _ _).trans (by rw [map_one, one_mul]; rfl)
    refine ⟨?_, ?_⟩
    · rw [← congrArg₂ (fun a b => a * b * a⁻¹) hg hτ, ← map_inv, ← map_mul, ← map_mul]
      rfl
    · conv_rhs => rw [← hg, ← hτ, ← map_inv, pointMatrix_map, pointMatrix_map]
      simp only [M, Matrix.map_mul]
      rfl
  have hy' (z) : ∃ g τ, y g τ = z :=
    ⟨Points.map z (.of Algebra.TensorProduct.includeLeft),
      Points.map z (.of Algebra.TensorProduct.includeRight), Algebra.TensorProduct.ext
        (Algebra.TensorProduct.productMap_left _ _) (Algebra.TensorProduct.productMap_right _ _)⟩
  have h1 (i j : Fin N) : ∃ (k : ℕ) (b : H), D₀ b = D₀ D ^ k * M i j := by
    refine exists_map_eq_pow_mul D₀ hD0 (fun x hx => ?_) fun z z' hz hD' => ?_
    · obtain ⟨g, τ, h⟩ := hD2 (.of x) hx
      exact ⟨y g τ, (hy g τ).1.trans (congrArg Points.hom h).symm⟩
    · obtain ⟨g, τ, rfl⟩ := hy' z
      obtain ⟨g', τ', rfl⟩ := hy' z'
      rw [(hy g τ).1, (hy g' τ').1] at hz
      have h2 : g * torusPoints φ₀ τ * g⁻¹ = g' * torusPoints φ₀ τ' * g'⁻¹ := Points.ext fun a =>
        DFunLike.congr_fun hz a
      have h3 : (torusPoints φ₀ τ').hom D ≠ 0 := by
        rw [← apply_conj hD g', ← h2, ← (hy g τ).1]
        exact hD'
      have h4 : g'⁻¹ * g * torusPoints φ₀ τ * (g'⁻¹ * g)⁻¹ = torusPoints φ₀ τ' := by
        rw [mul_inv_rev, inv_inv, mul_assoc g'⁻¹, mul_assoc g'⁻¹, ← mul_assoc (g * _), h2]
        group
      have h5 := hB _ (mem_torusNormaliser F (hD1 τ' h3) h4) (torusPoints φ₀ τ)
      have h6 : M.map (y g τ) = M.map (y g' τ') := by
        rw [(hy g τ).2, (hy g' τ').2, ← h4, h5, ← conj_pointMatrix_mul hc, mul_inv_cancel_left]
      exact congrFun (congrFun h6 i) j
  choose k b hb using h1
  refine ⟨∑ i, ∑ j, k i j, Matrix.of fun i j => D ^ ((∑ i, ∑ j, k i j) - k i j) * b i j,
    fun g τ => ?_⟩
  ext i j
  have h2 (a : H) : y g τ (D₀ a) = (g * torusPoints φ₀ τ * g⁻¹).hom a :=
    DFunLike.congr_fun (hy g τ).1 a
  have h3 := congrArg (y g τ) (hb i j)
  have h4 : y g τ (M i j) = _ := congrFun (congrFun (hy g τ).2 i) j
  have h5 : k i j ≤ ∑ i, ∑ j, k i j :=
    (Finset.single_le_sum (f := k i) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)).trans
      (Finset.single_le_sum (f := fun i => ∑ j, k i j) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ i))
  rw [map_mul, map_pow, h2, h2, h4, apply_conj hD] at h3
  rw [Matrix.map_apply, Matrix.of_apply, map_mul, map_pow, apply_conj hD, h3, ← mul_assoc, ← pow_add,
    Nat.sub_add_cancel h5]
  rfl

/-- Change of the ring for a polynomial of a matrix. -/
theorem map_eval₂_algebraMap {n K A S : Type*} [Fintype n] [DecidableEq n] [CommRing K] [CommRing A]
    [CommRing S] (f : A →+* S) (h : K →+* A) (B : Matrix n n A) (q : K[X]) :
    (eval₂ ((algebraMap A (Matrix n n A)).comp h) B q).map f =
      aeval (B.map f) (q.map (f.comp h)) := by
  rw [← RingHom.mapMatrix_apply, hom_eval₂, aeval_def, eval₂_map]
  congr 1
  ext a i j
  simp [Matrix.algebraMap_matrix_apply, apply_ite f]

/-- **The quotient of the extension by the power of the discriminant is integral** over the
functions. -/
theorem exists_monic_aeval_eq_zero (hφ : Function.Surjective φ₀) {D : H} (hD0 : D ≠ 0)
    (hD2 : ∀ x : Points ℂ H ℂ, x.hom D ≠ 0 → ∃ g τ, x = g * torusPoints φ₀ τ * g⁻¹)
    (hc : FDComod.IsComatrix (k := ℂ) c) {B B' : Matrix (Fin N) (Fin N) H} {E : H}
    (hB' : ∀ (g : Points ℂ H ℂ) τ, B'.map (g * torusPoints φ₀ τ * g⁻¹).hom =
      (g * torusPoints φ₀ τ * g⁻¹).hom E •
        (pointMatrix c g * B.map (torusPoints φ₀ τ).hom * pointMatrix c g⁻¹)) :
    ∃ p : H[X], p.Monic ∧ aeval B' (p.scaleRoots E) = 0 := by
  have := isDomain_of_connectedSpace ℂ H
  have : UniqueSums Λ :=
    (Module.Free.chooseBasis ℤ Λ).repr.toAddEquiv.uniqueSums_iff.mpr inferInstance
  have : IsDomain (AddMonoidAlgebra ℂ Λ) := NoZeroDivisors.to_isDomain _
  let _ : Algebra (classFunctions ℂ H) (AddMonoidAlgebra ℂ Λ) :=
    (classRestriction φ₀).toRingHom.toAlgebra
  have : IsScalarTower ℂ (classFunctions ℂ H) (AddMonoidAlgebra ℂ Λ) :=
    .of_algebraMap_eq fun z => ((classRestriction φ₀).commutes z).symm
  have : Algebra.IsIntegral (classFunctions ℂ H) (AddMonoidAlgebra ℂ Λ) :=
    ⟨isIntegral_classRestriction φ₀ hφ⟩
  have : Algebra.FiniteType ℂ (AddMonoidAlgebra ℂ Λ) :=
    AddMonoidAlgebra.finiteType_iff_group_fg.2 (Module.Finite.iff_addGroup_fg.1 inferInstance)
  have : Algebra.FiniteType (classFunctions ℂ H) (AddMonoidAlgebra ℂ Λ) :=
    .of_restrictScalars_finiteType ℂ _ _
  have : Module.Finite (classFunctions ℂ H) (AddMonoidAlgebra ℂ Λ) :=
    Algebra.IsIntegral.finite
  have : Module.Finite (classFunctions ℂ H) (Matrix (Fin N) (Fin N) (AddMonoidAlgebra ℂ Λ)) :=
    inferInstanceAs (Module.Finite _ (Fin N → Fin N → AddMonoidAlgebra ℂ Λ))
  obtain ⟨q, hq, hq0⟩ := IsIntegral.of_finite (classFunctions ℂ H)
    (B.map (φ₀ : H → AddMonoidAlgebra ℂ Λ))
  refine ⟨q.map (classFunctions ℂ H).val.toRingHom, hq.map _, ?_⟩
  have : IsReduced H := isReduced_of_charZero (k := ℂ)
  -- the value at a conjugate of a point of the torus
  have key (g : Points ℂ H ℂ) (τ : Points ℂ (AddMonoidAlgebra ℂ Λ) ℂ) :
      (g * torusPoints φ₀ τ * g⁻¹).hom.mapMatrix
        (aeval B' ((q.map (classFunctions ℂ H).val.toRingHom).scaleRoots E)) = 0 := by
    let x : H →+* ℂ := (g * torusPoints φ₀ τ * g⁻¹).hom
    let C := pointMatrix c g * B.map (torusPoints φ₀ τ).hom * pointMatrix c g⁻¹
    have h1 : (aeval B' ((q.map (classFunctions ℂ H).val.toRingHom).scaleRoots E)).map x =
        aeval (B'.map x) (((q.map (classFunctions ℂ H).val.toRingHom).scaleRoots E).map x) :=
      map_eval₂_algebraMap x (RingHom.id H) B' _
    have h2 : B'.map x = algebraMap ℂ _ (x E) * C :=
      (hB' g τ).trans (Algebra.smul_def _ _)
    refine h1.trans ?_
    rw [h2, map_scaleRoots _ _ _ (by simp [(hq.map _).leadingCoeff])]
    refine scaleRoots_aeval_eq_zero ?_
    have h3 : x.comp (classFunctions ℂ H).val.toRingHom =
        (τ.hom : AddMonoidAlgebra ℂ Λ →+* ℂ).comp (classRestriction φ₀).toRingHom :=
      RingHom.ext fun f => apply_conj f.2 g _
    rw [Polynomial.map_map, h3]
    have h4 := map_eval₂_algebraMap (τ.hom : AddMonoidAlgebra ℂ Λ →+* ℂ)
      (classRestriction φ₀).toRingHom (B.map (φ₀ : H → AddMonoidAlgebra ℂ Λ)) q
    have h5 : aeval (B.map (torusPoints φ₀ τ).hom)
        (q.map ((τ.hom : AddMonoidAlgebra ℂ Λ →+* ℂ).comp (classRestriction φ₀).toRingHom)) = 0 :=
      h4.symm.trans ((congrArg (Matrix.map · (τ.hom : AddMonoidAlgebra ℂ Λ →+* ℂ)) hq0).trans
        (Matrix.map_zero _ (map_zero _)))
    have h6 : pointMatrix c g * pointMatrix c g⁻¹ = 1 := by
      rw [← pointMatrix_mul hc, mul_inv_cancel, pointMatrix_one hc]
    have h7 : pointMatrix c g⁻¹ * pointMatrix c g = 1 := by
      rw [← pointMatrix_mul hc, inv_mul_cancel, pointMatrix_one hc]
    let u : (Matrix (Fin N) (Fin N) ℂ)ˣ := ⟨pointMatrix c g, pointMatrix c g⁻¹, h6, h7⟩
    have h8 := aeval_algHom_apply (MulSemiringAction.toAlgHom ℂ _ (ConjAct.toConjAct u))
      (B.map (torusPoints φ₀ τ).hom)
      (q.map ((τ.hom : AddMonoidAlgebra ℂ Λ →+* ℂ).comp (classRestriction φ₀).toRingHom))
    rw [h5, map_zero] at h8
    exact h8
  ext i j
  refine (mul_eq_zero.1 (Algebra.FiniteType.isNilpotent_of_forall_algHom_eq_zero (k := ℂ)
    fun x => ?_).eq_zero).resolve_left hD0
  by_cases hx : x D = 0
  · rw [map_mul, hx, zero_mul]
  obtain ⟨g, τ, h⟩ := hD2 (.of x) hx
  rw [map_mul]
  refine mul_eq_zero_of_right _ ?_
  have h1 := congrFun (congrFun (key g τ) i) j
  rw [← h] at h1
  exact h1

end FurtherNotions.TorusCentre

end
