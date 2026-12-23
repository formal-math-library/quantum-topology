/-
The intersection form of an open oriented manifold.
-/
import Canon.Lemmas.RelativeCohomology.CupComm
import Canon.Lemmas.FurtherProofs.RationalSurgery.Duality.Oriented.SelfPairing

/-!
# The intersection form of an open oriented manifold

Let `M` be a Hausdorff manifold of dimension `n = k + k`, not assumed to be compact, with an
orientation `O` on chains.  The intersection form lives on the image `classesIn univ k` of the
cohomology with compact supports in `H^k(M; ℚ)`: there it is nondegenerate, by Poincaré duality,
and for a compact `M` it is the form of the whole cohomology.

For open `U`, the classes with compact support in `U` form a subspace; a class orthogonal to it
vanishes on `U`.  If `M` is cut into disjoint open `U`, `U'` and an open `N` with compact closure,
and classes vanishing on `U` and `U'` vanish on `N`, then the orthogonal of the classes of the
two parts lies in their sum.  This is Novikov additivity for open manifolds.

## Main definitions

* `AlgebraicTopology.Oriented.middlePairing`: the form on `classesIn univ k`.
-/

open Set Submodule

noncomputable section

namespace FurtherProofs.RationalSurgery.AlgebraicTopology

open _root_.AlgebraicTopology

variable {M : Type} [TopologicalSpace M]

/-- The class map from the cocycles with compact support. -/
def supportedClass (k : ℕ) :
    compactSupportCocycles (univ : Set M) k →ₗ[ℚ] classesIn (univ : Set M) k :=
  ((((singularCoboundariesB ℚ M ℚ k).submoduleOf (singularCocyclesB ℚ M ℚ k)).mkQ).comp
    (Submodule.inclusion (show compactSupportCocycles (univ : Set M) k ≤ singularCocyclesB ℚ M ℚ k
      from fun _ h => h.2))).codRestrict _ fun φ => mk_mem_classesIn φ.2

/-- The class of a cocycle with compact support is its cohomology class. -/
theorem coe_supportedClass {k : ℕ} (φ : compactSupportCocycles (univ : Set M) k) :
    (supportedClass k φ : singularCohomologyB ℚ M ℚ k) =
      cocycleClass (show φ.1 ∈ singularCocyclesB ℚ M ℚ k from φ.2.2) :=
  rfl

/-- Every class of `classesIn univ k` is the class of a cocycle with compact support. -/
theorem supportedClass_surjective (k : ℕ) :
    Function.Surjective (supportedClass (M := M) k) := fun x => by
  obtain ⟨φ, hφ, h⟩ := exists_mk_eq_of_mem_classesIn x.2
  exact ⟨⟨φ, hφ⟩, Subtype.ext h.symm⟩

/-- A class with compact support is zero exactly when the cocycle is a coboundary. -/
theorem supportedClass_eq_zero_iff {k : ℕ} (φ : compactSupportCocycles (univ : Set M) k) :
    supportedClass k φ = 0 ↔ φ.1 ∈ singularCoboundariesB ℚ M ℚ k := by
  rw [← cocycleClass_eq_zero_iff (show φ.1 ∈ singularCocyclesB ℚ M ℚ k from φ.2.2),
    ← coe_supportedClass, Submodule.coe_eq_zero]

namespace Oriented

open _root_.AlgebraicTopology.Oriented

variable [T2Space M] {n : ℕ} {O : singularChain M n → M → Prop} {k : ℕ}

/-- In an even degree the cup pairing of cocycles with compact support is symmetric. -/
theorem cupPairing_comm (hO : IsOrientation O) (hk : k + k = n) (he : Even k)
    {φ ψ : singularCochain M ℚ k} (hφ : φ ∈ compactSupportCocycles (univ : Set M) k)
    (hψ : ψ ∈ compactSupportCocycles (univ : Set M) k) :
    cupPairing O univ φ ψ = cupPairing O univ ψ φ := by
  obtain ⟨K, z, hK, -, hφK, hψK, hz, hzK⟩ :=
    exists_isOrientedFundamentalChain_of_mem_compactSupportCochains₂ hO isOpen_univ hφ.1 hψ.1
  rw [cupPairing_eq hO isOpen_univ hk (by rw [cocyclesOn_univ]; exact hφ.2) hψ.2 hK
      (subset_univ K) hψK hz hzK,
    cupPairing_eq hO isOpen_univ hk (by rw [cocyclesOn_univ]; exact hψ.2) hφ.2 hK
      (subset_univ K) hφK hz hzK]
  subst hk
  have hflip : (LinearMap.mul ℚ ℚ).flip = LinearMap.mul ℚ ℚ :=
    LinearMap.ext fun a => LinearMap.ext fun b => mul_comm b a
  have hc := cochainCupAux_sub_mem_relativeCoboundaries (R := ℚ) (S := Kᶜ) (LinearMap.mul ℚ ℚ)
    (p := k) (q := k) (φ := φ) (ψ := ψ)
    ⟨mem_relativeCochains_iff_isVanishingOn.2 hφK, hφ.2⟩
    ⟨mem_relativeCochains_iff_isVanishingOn.2 hψK, hψ.2⟩
  rw [hflip, (he.mul_right k).neg_one_pow, one_smul] at hc
  obtain ⟨θ, hθ, h⟩ := mem_relativeCoboundaries_iff.1 hc
  refine sub_eq_zero.1 ((linearCombination_sub_cochain _ _ _).symm.trans ?_)
  rw [← h, linearCombination_singularCoboundaryTo]
  exact linearCombination_eq_zero_of_mem_relativeCochains hθ hzK.1

/-- The cup pairing of two cocycles with compact support as a bilinear map. -/
def supportedCupPairing (hO : IsOrientation O) (hk : k + k = n) :
    compactSupportCocycles (univ : Set M) k →ₗ[ℚ] compactSupportCocycles (univ : Set M) k →ₗ[ℚ] ℚ :=
  LinearMap.mk₂ ℚ (fun φ ψ => cupPairing O univ φ.1 ψ.1)
    (fun φ φ' ψ => cupPairing_add_left hO isOpen_univ hk (by rw [cocyclesOn_univ]; exact φ.2.2)
      (by rw [cocyclesOn_univ]; exact φ'.2.2) ψ.2)
    (fun r φ ψ => cupPairing_smul_left hO isOpen_univ hk r
      (by rw [cocyclesOn_univ]; exact φ.2.2) ψ.2)
    (fun φ ψ ψ' => cupPairing_add_right hO isOpen_univ hk (by rw [cocyclesOn_univ]; exact φ.2.2)
      ψ.2 ψ'.2)
    (fun r φ ψ => cupPairing_smul_right hO isOpen_univ hk r
      (by rw [cocyclesOn_univ]; exact φ.2.2) ψ.2)

/-- The intersection form on the image of the compactly supported cohomology of middle degree. -/
def middlePairing (hO : IsOrientation O) (hk : k + k = n) (he : Even k) :
    LinearMap.BilinForm ℚ (classesIn (univ : Set M) k) :=
  LinearMap.compl₁₂ ((supportedCupPairing hO hk).liftQ₂ (LinearMap.ker (supportedClass k))
      (LinearMap.ker (supportedClass k))
      (fun φ hφ => LinearMap.ext fun ψ =>
        cupPairing_eq_zero_of_mem_coboundariesOn hO isOpen_univ hk
          (by rw [coboundariesOn_univ]; exact (supportedClass_eq_zero_iff φ).1 hφ) ψ.2)
      (fun ψ hψ => LinearMap.ext fun φ => (cupPairing_comm hO hk he φ.2 ψ.2).trans
        (cupPairing_eq_zero_of_mem_coboundariesOn hO isOpen_univ hk
          (by rw [coboundariesOn_univ]; exact (supportedClass_eq_zero_iff ψ).1 hψ) φ.2)))
    ((supportedClass k).quotKerEquivOfSurjective (supportedClass_surjective k)).symm.toLinearMap
    ((supportedClass k).quotKerEquivOfSurjective (supportedClass_surjective k)).symm.toLinearMap

/-- The form on the classes of two cocycles with compact support is their cup pairing. -/
theorem middlePairing_apply (hO : IsOrientation O) (hk : k + k = n) (he : Even k)
    (φ ψ : compactSupportCocycles (univ : Set M) k) :
    middlePairing hO hk he (supportedClass k φ) (supportedClass k ψ) =
      cupPairing O univ φ.1 ψ.1 := by
  have h : ∀ χ : compactSupportCocycles (univ : Set M) k,
      ((supportedClass k).quotKerEquivOfSurjective (supportedClass_surjective k)).symm
        (supportedClass k χ) = Submodule.Quotient.mk χ := fun χ => by
    rw [LinearEquiv.symm_apply_eq]
    rfl
  simp only [middlePairing, LinearMap.compl₁₂_apply, LinearEquiv.coe_coe, h]
  rfl

end Oriented

end FurtherProofs.RationalSurgery.AlgebraicTopology
