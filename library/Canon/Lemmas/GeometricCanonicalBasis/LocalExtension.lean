import Canon.Lemmas.GeometricCanonicalBasis.FreeSheaf
import Canon.Lemmas.GeometricCanonicalBasis.LocalBasis

/-!
# Extension of linearly independent sections to local bases

Sections of a locally free sheaf of `ℚ̄_ℓ`-modules whose values at a point are linearly independent
are a part of a local basis in a neighbourhood of the point.
-/

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry

namespace ComparisonTheorems.GeometricCanonicalBasis

variable {ℓ : ℕ} [Fact ℓ.Prime]

/-- Ring homomorphisms preserve the entries of the standard basis vectors. -/
theorem map_single_one {A B I : Type*} [NonAssocSemiring A] [NonAssocSemiring B] [DecidableEq I]
    (f : A →+* B) (i j : I) : f ((Pi.single i 1 : I → A) j) = (Pi.single i 1 : I → B) j := by
  rw [Pi.single_apply, Pi.single_apply, apply_ite f, map_one, map_zero]

/-- A function in `adicFunctions` without zeros is invertible. -/
theorem isUnit_adicFunctions {U : Type*} [TopologicalSpace U] {f : adicFunctions ℓ U}
    (hf : ∀ x, f.1 x ≠ 0) : IsUnit f := by
  refine isUnit_iff_exists_inv.2 ⟨⟨⟨fun x ↦ (f.1 x)⁻¹, f.1.continuous.inv₀ hf⟩, fun x ↦ ?_⟩,
    Subtype.ext (ContinuousMap.ext fun x ↦ mul_inv_cancel₀ (hf x))⟩
  obtain ⟨E, hE, h⟩ := f.2 x
  exact ⟨E, hE, h.mono fun y hy ↦ inv_mem hy⟩

variable {X : Scheme.{u}}

/-- Let `t` be a local basis of a sheaf over `V`. Sections over `V` whose coordinates are linearly
independent at a point can be extended to a local basis near the point by members of `t`. -/
theorem IsLocalBasis.exists_extend {G : AdicSheaf ℓ X} {V : X.ProEt} {K J : Type*} [Fintype K]
    [Fintype J] {t : J → G.val.obj (op V)} (ht : IsLocalBasis t)
    (B : Matrix K J ((coefficientSheaf ℓ X).obj.obj (op V))) (v : V.left)
    (hB : LinearIndependent (PadicAlgCl ℓ) (B.map (coefficientEval V v))) :
    ∃ (W : V.left.Opens) (q : ℕ) (c : Fin q → J), v ∈ W ∧
      IsLocalBasis fun k ↦ G.val.restrictₛₗ (proEtOpenι V W).op
        (Sum.elim (fun k ↦ Fintype.linearCombination _ t (B k)) (fun k ↦ t (c k)) k) := by
  classical
  obtain ⟨q, c, σ, hσ⟩ := exists_det_sumElim_ne_zero hB
  let A (V : X.ProEt) := ULift.{u + 1} (adicFunctions ℓ V.left)
  let D : Matrix (K ⊕ Fin q) J (A V) := Matrix.of (Sum.elim B fun k ↦ Pi.single (c k) 1)
  let d : A V := (D.submatrix σ id).det
  let W : V.left.Opens := ⟨{x | d.down.1 x ≠ 0}, isOpen_ne_fun d.down.1.continuous continuous_const⟩
  let r : A V →+* A (proEtOpen V W) := adicFunctionsComp ℓ (proEtOpenι V W).left.base.hom
  refine ⟨W, q, c, ?_, ?_⟩
  · let ev : A V →+* PadicAlgCl ℓ := coefficientEval V v
    refine fun h ↦ hσ (Eq.trans ?_ (h : ev d = 0))
    refine ((ev.map_det _).trans (congrArg Matrix.det (Matrix.ext fun j j' ↦ ?_))).symm
    change ev (Sum.elim B (fun k ↦ Pi.single (c k) 1) (σ j) j') =
      (Sum.elim _ _ (σ j) : J → PadicAlgCl ℓ) j'
    rcases σ j with k | k
    · rfl
    · exact map_single_one ev _ _
  · obtain ⟨N, h₁, h₂⟩ := exists_mul_eq_one_of_isUnit_det (D := D.map r) σ (by
      have h₁ : IsUnit (r d).down := isUnit_adicFunctions fun x ↦ x.2
      have h₂ : r d = ((D.submatrix σ id).map r).det := r.map_det _
      exact h₂ ▸ h₁.map ULift.ringEquiv.symm)
    have h₃ := IsLocalBasis.of_matrix (I := J) (I' := K ⊕ Fin q) (ht.restrict (proEtOpenι V W))
      (A := D.map r) (B := N) h₁ h₂
    convert h₃ using 2 with k
    rcases k with k | k
    · exact restrict_linearCombination (proEtOpenι V W) t (B k)
    · refine Eq.trans (congrArg _ ?_)
        (restrict_linearCombination (proEtOpenι V W) t (Pi.single (c k) 1))
      simp [Fintype.linearCombination_apply_single]

end ComparisonTheorems.GeometricCanonicalBasis
