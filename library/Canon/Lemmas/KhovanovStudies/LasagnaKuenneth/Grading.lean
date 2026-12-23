/-
The grading of the chains of a drawn diagram at zero.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.ChainPartInternal
import Canon.Lemmas.FurtherProofs.SplitProduct.SpecialProduct

/-!
# The grading of the chains at zero

The multiples of symmetric polynomials without constant term form a graded submodule of the chains
of a drawn diagram.  So at `x₁ = … = x_N = 0` every degree has a projection, which commutes with
the differential.

## Main definitions

* `KhovanovStudies.LasagnaKuenneth.specialProjection`: the projection to one degree.

## Main results

* `KhovanovStudies.LasagnaKuenneth.specialProjection_of_mem`: it is the identity on that degree and
  kills the others.
* `KhovanovStudies.LasagnaKuenneth.iSup_specialPart`: the degrees together give all chains at zero.
* `KhovanovStudies.LasagnaKuenneth.specialDifferential_specialProjection`: it commutes with the
  differential.
-/

open GlFoam FurtherProofs.SplitProduct
open scoped TensorProduct DirectSum

namespace KhovanovStudies.LasagnaKuenneth

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

variable (D : DrawnDiagram) (N : ℕ) (k : Type) [CommRing k]

/-- The projection of the chains to the degree `j`. -/
noncomputable def chainProjection (i j : ℤ) : D.Chain N ℤ i →ₗ[ℤ] D.Chain N ℤ i :=
  (D.chainPart N ℤ i j).subtype ∘ₗ DirectSum.component ℤ ℤ _ j ∘ₗ
    (LinearEquiv.ofBijective (DirectSum.coeLinearMap (D.chainPart N ℤ i))
      (D.isInternal_chainPart N ℤ i)).symm.toLinearMap

/-- The projection has values of its degree. -/
theorem chainProjection_mem (i j : ℤ) (x : D.Chain N ℤ i) :
    chainProjection D N i j x ∈ D.chainPart N ℤ i j :=
  Subtype.property _

/-- The projection of a chain of one degree. -/
theorem chainProjection_of_mem {i j e : ℤ} {x : D.Chain N ℤ i} (hx : x ∈ D.chainPart N ℤ i e) :
    chainProjection D N i j x = if e = j then x else 0 := by
  have h : (LinearEquiv.ofBijective (DirectSum.coeLinearMap (D.chainPart N ℤ i))
      (D.isInternal_chainPart N ℤ i)).symm x =
        DirectSum.lof ℤ ℤ (fun e => D.chainPart N ℤ i e) e ⟨x, hx⟩ := by
    rw [LinearEquiv.symm_apply_eq]
    exact (DirectSum.coeLinearMap_of (D.chainPart N ℤ i) e ⟨x, hx⟩).symm
  simp only [chainProjection, LinearMap.comp_apply, LinearEquiv.coe_coe, h,
    DirectSum.component.of]
  split_ifs with he
  · subst he; rfl
  · rfl

set_option maxHeartbeats 1000000 in
/-- The projection keeps the multiples of symmetric polynomials without constant term. -/
theorem chainProjection_mem_augmentation {i j : ℤ} {x : D.Chain N ℤ i}
    (hx : x ∈ DrawnDiagram.augmentationIdeal N ℤ • (⊤ : Submodule (SymPoly N ℤ) (D.Chain N ℤ i))) :
    chainProjection D N i j x ∈
      DrawnDiagram.augmentationIdeal N ℤ • (⊤ : Submodule (SymPoly N ℤ) (D.Chain N ℤ i)) := by
  refine Submodule.smul_induction_on
    (p := fun y => chainProjection D N i j y ∈
      DrawnDiagram.augmentationIdeal N ℤ • (⊤ : Submodule (SymPoly N ℤ) (D.Chain N ℤ i))) hx
    (fun a ha y _ => ?_) fun y z hy hz => by rw [map_add]; exact add_mem hy hz
  refine Submodule.iSup_induction (D.chainPart N ℤ i)
    (motive := fun y => chainProjection D N i j (a • y) ∈
      DrawnDiagram.augmentationIdeal N ℤ • (⊤ : Submodule (SymPoly N ℤ) (D.Chain N ℤ i)))
    ((D.iSup_chainPart N ℤ i).ge (Submodule.mem_top (x := y))) (fun e y hy => ?_)
    (by rw [smul_zero, map_zero]; exact zero_mem _)
    fun y z hy hz => by rw [smul_add, map_add]; exact add_mem hy hz
  have ea : a = ∑ n ∈ Finset.range (a.1.totalDegree + 1), symmetricComponent n a :=
    Subtype.ext (by
      rw [AddSubmonoidClass.coe_finsetSum]
      exact (MvPolynomial.sum_homogeneousComponent a.1).symm)
  rw [ea, Finset.sum_smul, map_sum]
  refine Submodule.sum_mem _ fun n _ => ?_
  have hn : symmetricComponent n a ∈ DrawnDiagram.augmentationIdeal N ℤ := by
    rw [DrawnDiagram.augmentationIdeal, RingHom.mem_ker]
    show MvPolynomial.constantCoeff (MvPolynomial.homogeneousComponent n a.1) = 0
    rw [MvPolynomial.constantCoeff_eq, MvPolynomial.coeff_homogeneousComponent]
    split_ifs with h
    · exact ha
    · rfl
  have hd : symmetricComponent n a • y ∈ D.chainPart N ℤ i (e + 2 * (n : ℤ)) := fun r hr => by
    have h := StateSpace.smul_mem_part N ℤ (p := symmetricComponent n a) (d := n)
      (MvPolynomial.homogeneousComponent_isHomogeneous _ _) (hy r hr)
    rwa [show e - D.stateShift N r.1 + 2 * (n : ℤ) = e + 2 * (n : ℤ) - D.stateShift N r.1 by
      ring] at h
  rw [chainProjection_of_mem D N hd]
  split_ifs
  · exact Submodule.smul_mem_smul hn trivial
  · exact zero_mem _

/-- The projection of the chains at zero with coefficients to the degree `j`. -/
noncomputable def specialProjection (i j : ℤ) :
    D.SpecialChain N ℤ k i →ₗ[k] D.SpecialChain N ℤ k i :=
  LinearMap.baseChange k
    (QuotientAddGroup.map _ _ (chainProjection D N i j).toAddMonoidHom
      fun _ hx => chainProjection_mem_augmentation D N hx).toIntLinearMap

/-- The projection of a class of a chain. -/
theorem specialProjection_tmul (i j : ℤ) (a : k) (x : D.Chain N ℤ i) :
    specialProjection D N k i j (a ⊗ₜ[ℤ] Submodule.Quotient.mk x) =
      a ⊗ₜ[ℤ] Submodule.Quotient.mk (chainProjection D N i j x) :=
  rfl

/-- The projection has values of its degree. -/
theorem specialProjection_mem (i j : ℤ) (x : D.SpecialChain N ℤ k i) :
    specialProjection D N k i j x ∈ D.specialPart N ℤ k i j := by
  induction x using specialChain_induction with
  | zero => rw [map_zero]; exact zero_mem _
  | add x y hx hy => rw [map_add]; exact add_mem hx hy
  | tmul a x =>
    rw [specialProjection_tmul]
    exact Submodule.tmul_mem_baseChange_of_mem _ ⟨_, chainProjection_mem D N i j x, rfl⟩

/-- The projection of a chain at zero of one degree. -/
theorem specialProjection_of_mem {i j e : ℤ} {x : D.SpecialChain N ℤ k i}
    (hx : x ∈ D.specialPart N ℤ k i e) :
    specialProjection D N k i j x = if e = j then x else 0 := by
  rw [DrawnDiagram.specialPart, Submodule.baseChange_eq_span] at hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨_, ⟨x, hx, rfl⟩, rfl⟩ := hx
    show specialProjection D N k i j ((1 : k) ⊗ₜ[ℤ] Submodule.Quotient.mk x) = _
    rw [specialProjection_tmul, chainProjection_of_mem D N hx]
    split_ifs <;> simp
  | zero => simp
  | add x y _ _ hx hy => rw [map_add, hx, hy]; split_ifs <;> simp
  | smul c x _ hx => rw [map_smul, hx]; split_ifs <;> simp

/-- The degrees together give all chains at zero. -/
theorem iSup_specialPart (i : ℤ) : ⨆ j, D.specialPart N ℤ k i j = ⊤ := by
  refine eq_top_iff.2 fun x hx => ?_
  clear hx
  induction x using specialChain_induction with
  | zero => exact zero_mem _
  | add x y hx hy => exact add_mem hx hy
  | tmul a x =>
    refine Submodule.iSup_induction (D.chainPart N ℤ i)
      (motive := fun y => a ⊗ₜ[ℤ] (Submodule.Quotient.mk y : D.ReducedChain N ℤ i) ∈
        ⨆ j, D.specialPart N ℤ k i j)
      ((D.iSup_chainPart N ℤ i).ge (Submodule.mem_top (x := x))) (fun e y hy => ?_)
      (by rw [Submodule.Quotient.mk_zero, TensorProduct.tmul_zero]; exact zero_mem _)
      fun y z hy hz => by
        rw [Submodule.Quotient.mk_add, TensorProduct.tmul_add]; exact add_mem hy hz
    exact Submodule.mem_iSup_of_mem e (Submodule.tmul_mem_baseChange_of_mem _ ⟨y, hy, rfl⟩)

/-- **The projection commutes with the differential.** -/
theorem specialDifferential_specialProjection (i j : ℤ) (x : D.SpecialChain N ℤ k i) :
    D.specialDifferential N ℤ k i (i + 1) (specialProjection D N k i j x) =
      specialProjection D N k (i + 1) j (D.specialDifferential N ℤ k i (i + 1) x) := by
  refine Submodule.iSup_induction (D.specialPart N ℤ k i)
    (motive := fun y => D.specialDifferential N ℤ k i (i + 1) (specialProjection D N k i j y) =
      specialProjection D N k (i + 1) j (D.specialDifferential N ℤ k i (i + 1) y))
    ((iSup_specialPart D N k i).ge (Submodule.mem_top (x := x))) (fun e y hy => ?_) (by simp)
    fun y z hy hz => by simp [hy, hz]
  rw [specialProjection_of_mem D N k hy, specialProjection_of_mem D N k
    (D.map_specialDifferential_le N ℤ k i e (Submodule.mem_map_of_mem hy))]
  split_ifs <;> simp

end KhovanovStudies.LasagnaKuenneth
