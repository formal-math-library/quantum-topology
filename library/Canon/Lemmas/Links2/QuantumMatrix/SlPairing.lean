/-
The quantum determinant in the pairing with U_q(gl_n).
-/
import Canon.Lemmas.Hopf.FRT.DualPairing
import Canon.Lemmas.QuantumGroup.RepFd.QuasiLegs
import Canon.Published2.QuantumMatrix.GlPairing

/-!
# The quantum determinant in the pairing with `U_q(gl_n)`

The quantum determinant of the matrix coefficients of the vector representation is a character of
`U_q(gl_n)`, which is trivial on `U_q(sl_n)`.
-/

open scoped TensorProduct

open QuantumGroup Coalgebra

universe u

namespace Published2.QuantumMatrix

/-- The quantum determinant is grouplike. -/
theorem comul_det (R : Type u) [CommRing R] (q : Rˣ) (n : ℕ) :
    comul (R := R) (det R q n) = det R q n ⊗ₜ[R] det R q n := by
  refine (map_qdet (Bialgebra.comulAlgHom R (OqM R q n)) q _).trans ?_
  exact (congrArg (qdet q) (funext₂ (FRTBialgebra.comul_gen _))).trans
    ((isQuantumMatrix_iff_isQMatrix.1 (isRTT_iff_isQuantumMatrix.1
      (FRTBialgebra.isRTT_gen _))).qdet_tmul _)

variable {k : Type u} [Field k] {q : kˣ} {n : ℕ} (hq : q ^ 2 ≠ 1)

/-- The value of the pairing on a generator. -/
theorem glPairing_gen (i j : Fin n) :
    glPairing q n hq (FRTBialgebra.gen _ i j) = vectorCoefficient q hq i j :=
  FRTBialgebra.lift_gen _ (isRTT_iff_isQuantumMatrix.2 (isQuantumMatrix_vectorCoefficient hq)) i j

/-- The pairing of `U_q(gl_n)` with `O_q(M_n)` as a bilinear form. -/
noncomputable def glForm : Uq k q (glLattice n) →ₗ[k] OqM k q n →ₗ[k] k :=
  LinearMap.flip ((WithConv.linearEquiv k _).toLinearMap ∘ₗ (glPairing q n hq).toLinearMap)

/-- The values of the bilinear form. -/
theorem glForm_apply (u : Uq k q (glLattice n)) (a : OqM k q n) :
    glForm hq u a = glPairing q n hq a u := rfl

/-- The bilinear form extends the matrix coefficients of the vector representation. -/
theorem isDualPairing_glForm :
    Bialgebra.FRT.IsDualPairing (LinearMap.toMatrixAlgEquiv'.toAlgHom.comp (glVectorRep q n hq))
      (FRTBialgebra.gen (glRMatrix q⁻¹ n)) (glForm hq) where
  apply_gen u i j := by
    rw [glForm_apply, glPairing_gen]
    rfl
  apply_one u := by
    rw [glForm_apply, map_one]
    rfl
  apply_mul u a b := by
    rw [glForm_apply, map_mul]
    rfl

/-- The quantum determinant is a multiplicative functional on `U_q(gl_n)`. -/
theorem glPairing_det_mul (u v : Uq k q (glLattice n)) :
    glPairing q n hq (det k q n) (u * v) =
      glPairing q n hq (det k q n) u * glPairing q n hq (det k q n) v := by
  have h := (isDualPairing_glForm hq).map_comul ⟨FRTBialgebra.comul_gen _, FRTBialgebra.counit_gen _⟩
    FRTBialgebra.adjoin_range_gen u v (det k q n)
  rw [comul_det] at h
  exact h

/-- Evaluation at a grouplike element, as a character of the convolution algebra. -/
noncomputable def evalGroupLike {C : Type*} [AddCommGroup C] [Module k C] [Coalgebra k C] {g : C}
    (hg : IsGroupLikeElem k g) : WithConv (C →ₗ[k] k) →ₐ[k] k where
  toFun f := f g
  map_one' := by simp [hg.counit_eq_one]
  map_mul' f f' := by simp [hg.comul_eq_tmul_self]
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' r := by simp [Algebra.algebraMap_eq_smul_one, hg.counit_eq_one]

/-- The matrix coefficients of the vector representation at an element of the torus. -/
theorem vectorCoefficient_K (μ : Fin n → ℤ) (i j : Fin n) :
    vectorCoefficient q hq i j (Uq.K k q (glLattice n) μ) =
      if i = j then ((q ^ μ i : kˣ) : k) else 0 := by
  change glVectorRep q n hq (Uq.K k q (glLattice n) μ) (Pi.single j 1) i = _
  rcases eq_or_ne i j with rfl | h
  · simp [glVectorRep]
  · simp [glVectorRep, h]

/-- The quantum determinant at an element of the torus. -/
theorem glPairing_det_K (μ : Fin n → ℤ) :
    glPairing q n hq (det k q n) (Uq.K k q (glLattice n) μ) = ∏ a, ((q ^ μ a : kˣ) : k) := by
  have hg := Uq.isGroupLikeElem_K (k := k) (q := q) (R := glLattice n) μ
  have h := map_qdet ((evalGroupLike hg).comp (glPairing q n hq)) q
    (FRTBialgebra.gen (glRMatrix q⁻¹ n))
  rw [← List.prod_ofFn, ← qdet_diagonal q fun a => ((q ^ μ a : kˣ) : k)]
  refine h.trans (congrArg (qdet q) (funext₂ fun i j => ?_))
  rw [← vectorCoefficient_K hq, ← glPairing_gen]
  rfl

/-- The quantum determinant as a character of `U_q(gl_n)`. -/
noncomputable def detCharacter : Uq k q (glLattice n) →ₐ[k] k :=
  AlgHom.ofLinearMap (glPairing q n hq (det k q n)).ofConv
    (by
      have h := glPairing_det_K (k := k) hq (0 : Fin n → ℤ)
      simpa using h)
    (glPairing_det_mul hq)

/-- A character of a quantum group vanishes at the generators `E i` and `F i` that do not commute
with the torus. -/
theorem map_E_F_eq_zero {I Λ : Type*} [AddCommGroup Λ] {C : CartanDatum I} {R : LatticeDatum C Λ}
    (χ : Uq k q R →ₐ[k] k) {i : I} {μ : Λ} (h : q ^ R.pairing i μ ≠ 1) :
    χ (Uq.E k q R i) = 0 ∧ χ (Uq.F k q R i) = 0 := by
  have key : ∀ {c : kˣ} {a x y : k}, c ≠ 1 → x * y = 1 → x * a = (c : k) * (a * x) → a = 0 := by
    intro c a x y hc hxy e
    have : ((c : k) - 1) * a = 0 := by linear_combination -(((c : k) - 1) * a) * hxy - y * e
    exact (mul_eq_zero.1 this).resolve_left fun e => hc (Units.ext (sub_eq_zero.1 e))
  have hK : χ (Uq.K k q R μ) * χ (Uq.K k q R (-μ)) = 1 := by
    rw [← map_mul, Uq.K_mul_K_neg, map_one]
  refine ⟨key h hK ?_, key (c := q ^ (-R.pairing i μ)) (fun e => h ?_) hK ?_⟩
  · simpa using congrArg χ (Uq.K_mul_E (k := k) (q := q) (R := R) μ i)
  · rwa [zpow_neg, inv_eq_one] at e
  · simpa using congrArg χ (Uq.K_mul_F (k := k) (q := q) (R := R) μ i)

/-- The simple roots of `sl_n` in the lattice of `gl_n`. -/
theorem rootSum_single (i : Fin (n - 1)) :
    Uq.rootSum (glLattice n) (Finsupp.single i 1) = (glLattice n).root i :=
  Uq.rootSum_root (glLattice n) i

/-- The quantum determinant is the counit on `U_q(sl_n)`. -/
theorem glPairing_det_ofRootLattice (u : Uq k q (RootDatum.rootLattice (glCartan n))) :
    glPairing q n hq (det k q n) (Uq.ofRootLattice q (glLattice n) u) = counit (R := k) u := by
  suffices h : (detCharacter hq).comp (Uq.ofRootLattice q (glLattice n)) =
      Bialgebra.counitAlgHom k _ from DFunLike.congr_fun h u
  have hp : ∀ i, q ^ (glLattice n).pairing i ((glLattice n).root i) ≠ 1 := fun i => by
    rw [LatticeDatum.pairing_root]
    simpa [glCartan, CartanDatum.typeA, CartanDatum.ofSymm, CartanMatrix.A] using hq
  refine Uq.hom_ext_rootLattice (fun i => ?_) (fun i => ?_) fun i => ?_
  · rw [AlgHom.comp_apply, Uq.ofRootLattice_E, (map_E_F_eq_zero (detCharacter hq) (hp i)).1]
    exact (Uq.counit_E i).symm
  · rw [AlgHom.comp_apply, Uq.ofRootLattice_F, (map_E_F_eq_zero (detCharacter hq) (hp i)).2]
    exact (Uq.counit_F i).symm
  · rw [AlgHom.comp_apply, Uq.ofRootLattice_K]
    refine (glPairing_det_K hq _).trans (Eq.trans ?_ (Uq.counit_K _).symm)
    have h : ∀ s : Fin n, ∏ a, q ^ (Pi.single s 1 : Fin n → ℤ) a = q := fun s => by
      simp [Pi.single_apply, apply_ite]
    rw [← Units.coe_prod, rootSum_single, glLattice, LatticeDatum.root_mk]
    simp only [Pi.sub_apply, zpow_sub, Finset.prod_mul_distrib, Finset.prod_inv_distrib, h,
      mul_inv_cancel, Units.val_one]

/-- The map from `U_q(sl_n)` to `U_q(gl_n)` as a homomorphism of bialgebras. -/
noncomputable def slToGl (k : Type u) [Field k] (q : kˣ) (n : ℕ) :
    Uq k q (RootDatum.rootLattice (glCartan n)) →ₐc[k] Uq k q (glLattice n) :=
  BialgHom.ofAlgHom (Uq.ofRootLattice q (glLattice n))
    (Uq.hom_ext (fun i => by simp [Uq.counit_apply]) (fun i => by simp [Uq.counit_apply])
      fun μ => by simp [Uq.counit_apply])
    (Uq.hom_ext (fun i => by simp [Uq.comul_apply, rootSum_single])
      (fun i => by simp [Uq.comul_apply, rootSum_single]) fun μ => by simp [Uq.comul_apply])

/-- Restriction of functionals from `U_q(gl_n)` to `U_q(sl_n)`. -/
noncomputable def restrictSl (k : Type u) [Field k] (q : kˣ) (n : ℕ) :
    WithConv (Uq k q (glLattice n) →ₗ[k] k) →ₐ[k]
      WithConv (Uq k q (RootDatum.rootLattice (glCartan n)) →ₗ[k] k) where
  toFun f := WithConv.toConv (f.ofConv ∘ₗ (Uq.ofRootLattice q (glLattice n)).toLinearMap)
  map_one' := WithConv.ofConv_injective
    (LinearMap.ext fun u => CoalgHomClass.counit_comp_apply (slToGl k q n) u)
  map_mul' f g := WithConv.ofConv_injective
    (LinearMap.convMul_comp_coalgHom_distrib f g (slToGl k q n).toCoalgHom)
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' r := WithConv.ofConv_injective
    (LinearMap.ext fun u => congrArg (r * ·) (CoalgHomClass.counit_comp_apply (slToGl k q n) u))

/-- The matrix coefficients of the vector representation of `U_q(sl_n)` satisfy the defining
relations of `O_q(SL_n)`. -/
theorem rel_vectorCoefficient_ofRootLattice
    ⦃f g : WithConv (Uq k q (RootDatum.rootLattice (glCartan n)) →ₗ[k] k)⦄
    (h : Rel q (fun i j => WithConv.toConv ((vectorCoefficient q hq i j).ofConv ∘ₗ
      (Uq.ofRootLattice q (glLattice n)).toLinearMap)) f g) : f = g := by
  refine rel_iff.2 ⟨(isQuantumMatrix_iff_isQMatrix.1
    (isQuantumMatrix_vectorCoefficient hq)).map (restrictSl k q n), ?_⟩ h
  have h := map_qdet ((restrictSl k q n).comp (glPairing q n hq)) q
    (FRTBialgebra.gen (glRMatrix q⁻¹ n))
  refine Eq.trans ?_ (h.symm.trans (WithConv.ofConv_injective
    (LinearMap.ext (glPairing_det_ofRootLattice hq))))
  exact congrArg (qdet q) (funext₂ fun i j => congrArg (restrictSl k q n) (glPairing_gen hq i j).symm)

end Published2.QuantumMatrix
