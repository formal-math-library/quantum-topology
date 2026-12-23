/-
The twisted signature over the trivial group and the signature of the real intersection form.
-/
import Canon.Lemmas.Duality.RelativeRationalClasses
import Canon.Lemmas.FurtherTheory.RhoInvariant.CompactSignature
import Canon.Lemmas.TopManifold.Double
import Canon.Lemmas.TopManifold.FinProd
import Mathlib.LinearAlgebra.QuadraticForm.Signature

/-!
# The ordinary signature

Over the trivial group a relative cocycle of degree two is a combination of two real ones, its real
and its imaginary part, and the intersection number of real cocycles is the value of their cup
product.  So the twisted signature over the trivial group is the signature of the quadratic form
`a ↦ ⟨a ∪ a, [V, ∂V]⟩` on the real classes relative to the boundary.

## Main results

* `FurtherTheory.Rho.isL2Signature_diagonal`: the signature of a real diagonal matrix.
* `FurtherTheory.Rho.finiteDimensional_relativeCohomology_boundary`: finite dimension.
* `FurtherTheory.Rho.isEquivariantL2Signature_unit`: the signature over the trivial group.
-/

open CategoryTheory Simplicial AlgebraicTopology MeasureTheory
open GroupRing TopManifold TopManifold.IsEquivariantL2Signature
open TopologicalFour.InfiniteRank FarTopology.Rho

noncomputable section

namespace FurtherTheory.Rho

/-- A real diagonal matrix has the number of its positive entries minus that of its negative ones
as `L²`-signature. -/
theorem isL2Signature_diagonal {Γ : Type} [Group Γ] {n : ℕ} (w : Fin n → ℝ) :
    IsL2Signature (Matrix.diagonal fun i => MonoidAlgebra.single (1 : Γ) (w i : ℂ))
      ({i | 0 < w i}.ncard - {i | w i < 0}.ncard : ℝ) := by
  classical
  obtain ⟨R, hR⟩ := Finite.exists_le fun i => |w i|
  refine ⟨fun i j => ?_, ∑ i, Measure.dirac (w i), inferInstance, ⟨R, ?_⟩, fun k => ?_, ?_⟩
  · rcases eq_or_ne i j with rfl | h
    · simp [adjointElement]
    · simp [adjointElement, h, h.symm]
  · simp [Measure.dirac_apply' _ measurableSet_Icc.compl, fun i => abs_le.1 (hR i)]
  · rw [integral_finsetSum_measure fun i _ => integrable_dirac (by simp), powerTrace,
      Matrix.diagonal_pow]
    simp [MonoidAlgebra.single_pow, MonoidAlgebra.coeff_sum]
  · simp only [Measure.finsetSum_apply, Measure.dirac_apply' _ measurableSet_Ioi,
      Measure.dirac_apply' _ measurableSet_Iio]
    simp [Set.indicator_apply, Set.ncard_eq_toFinset_card']

variable {V : Type} [TopologicalSpace V] {n : ℕ} {S : Set V}

/-- Real numbers as elements of the group algebra of the trivial group. -/
def scalarHom : ℝ →+ MonoidAlgebra ℂ Unit where
  toFun r := MonoidAlgebra.single 1 (r : ℂ)
  map_zero' := by simp
  map_add' r s := by simp

/-- The inclusion respects products. -/
theorem scalarHom_mul (r s : ℝ) : scalarHom (r * s) = scalarHom r * scalarHom s := by
  simp [scalarHom, MonoidAlgebra.single_mul_single]

/-- A real cochain as one with values in the group algebra of the trivial group. -/
def scalarCochain (φ : singularCochain V ℝ n) : singularCochain V (MonoidAlgebra ℂ Unit) n :=
  fun σ => scalarHom (φ σ)

/-- The coboundary of a real cochain. -/
theorem equivariantCoboundary_scalarCochain (φ : singularCochain V ℝ n) :
    equivariantCoboundary (fun _ => (1 : Unit)) (scalarCochain φ) =
      scalarCochain (singularCoboundary ℝ V ℝ n φ) := by
  funext σ
  rw [scalarCochain, singularCoboundary_apply_eq_sum, map_sum, Fin.sum_univ_succ]
  simp only [map_zsmul, Fin.val_zero, pow_zero, one_smul, equivariantCoboundary, edgeValue,
    ← MonoidAlgebra.one_def, one_mul]
  rfl

/-- Real relative cocycles are relative cocycles over the trivial group. -/
theorem scalarCochain_mem {φ : singularCochain V ℝ 2} (hφ : φ ∈ relativeCocycles ℝ V ℝ S 2) :
    scalarCochain φ ∈ equivariantCocycles (fun _ => (1 : Unit)) S := by
  refine ⟨mem_relativeCochains_iff_forall.2 fun σ hσ => ?_, ?_⟩
  · rw [scalarCochain, mem_relativeCochains_iff_forall.1 hφ.1 σ hσ, map_zero]
  · rw [equivariantCoboundary_scalarCochain, mem_singularCocycles_iff.1 hφ.2]
    exact funext fun σ => map_zero scalarHom

/-- The intersection number of real cochains is the value of their cup product. -/
theorem equivariantPairing_scalarCochain (z : singularChain V 4) (φ ψ : singularCochain V ℝ 2) :
    equivariantPairing (fun _ => (1 : Unit)) z (scalarCochain φ) (scalarCochain ψ) =
      scalarHom (Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℝ ℝ) 2 2 φ ψ) z) := by
  rw [equivariantPairing, Finsupp.linearCombination_apply, Finsupp.linearCombination_apply,
    map_finsuppSum]
  refine Finsupp.sum_congr fun σ _ => ?_
  rw [map_zsmul]
  refine congrArg (z σ • ·) ?_
  simp only [scalarCochain, scalarHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk, adjointElement_single,
    edgeValue, MonoidAlgebra.single_mul_single, Complex.conj_ofReal, inv_one, one_mul,
    ← Complex.ofReal_mul]
  rfl

/-- A relative cocycle over the trivial group is a combination of its real and its imaginary
part. -/
theorem exists_eq_scalarCochain {ψ : singularCochain V (MonoidAlgebra ℂ Unit) 2}
    (hψ : ψ ∈ equivariantCocycles (fun _ => (1 : Unit)) S) :
    ∃ φ ∈ relativeCocycles ℝ V ℝ S 2, ∃ φ' ∈ relativeCocycles ℝ V ℝ S 2,
      ψ = scalarCochain φ + fun σ => scalarCochain φ' σ * MonoidAlgebra.single 1 Complex.I := by
  have hpart : ∀ p : ℂ →+ ℝ, (fun σ => p ((ψ σ).coeff 1)) ∈ relativeCocycles ℝ V ℝ S 2 := by
    intro p
    let P : MonoidAlgebra ℂ Unit →+ ℝ :=
      { toFun := fun r => p (r.coeff 1)
        map_zero' := by simp
        map_add' := fun r s => by simp }
    refine ⟨mem_relativeCochains_iff_forall.2 fun σ hσ => ?_, mem_singularCocycles_iff.2 ?_⟩
    · rw [mem_relativeCochains_iff_forall.1 hψ.1 σ hσ]
      simp
    · funext σ
      have h := congrArg P (congrFun hψ.2 σ)
      simp only [equivariantCoboundary, edgeValue, ← MonoidAlgebra.one_def, one_mul,
        map_add, map_sum, map_zsmul, Pi.zero_apply, map_zero] at h
      rw [singularCoboundary_apply_eq_sum, Fin.sum_univ_succ, Fin.val_zero, pow_zero, one_smul]
      exact h
  refine ⟨_, hpart Complex.reAddGroupHom, _, hpart Complex.imAddGroupHom, funext fun σ => ?_⟩
  conv_lhs => rw [eq_single_unit (ψ σ), ← Complex.re_add_im ((ψ σ).coeff 1)]
  rw [MonoidAlgebra.single_add]
  refine congrArg (_ + ·) (Eq.trans ?_ (MonoidAlgebra.single_mul_single ..).symm)
  rw [one_mul]
  rfl

variable [CompactSpace V]

/-- The real cohomology of a compact four-manifold relative to its boundary has finite dimension
in positive degrees. -/
theorem finiteDimensional_relativeCohomology_boundary (hV : IsTopologicalManifold 4 V) (m : ℕ) :
    FiniteDimensional ℝ (relativeCohomology ℝ V ℝ (boundary 4 V) (m + 1)) := by
  have : CompactSpace (boundary 4 V) := by
    have := hV.t2Space
    exact isCompact_iff_compactSpace.1
      (isClosed_boundary_of_forall_exists_chart hV.exists_halfSpace_chart).isCompact
  obtain ⟨N, hN⟩ := hV.exists_isHomologyFinite
  obtain ⟨N', hN'⟩ := (hV.boundary (n := 3)).1.exists_isHomologyFinite
  exact (exists_fg_relativeCycles (m := m) hN hN').elim fun _ h =>
    finiteDimensional_relativeCohomology_real h.1 h.2.1 h.2.2

/-- **The signature over the trivial group** of a compact four-manifold with boundary `S` is the
signature of the form `a ↦ ⟨a ∪ a, z⟩` on its real cohomology relative to `S`. -/
theorem isEquivariantL2Signature_unit (hV : IsTopologicalManifold 4 V) (hS : boundary 4 V = S)
    {z : singularChain V 4} (hz : singularChainBoundary V 4 z ∈ singularChainsIn V S 3)
    {Q : QuadraticForm ℝ (relativeCohomology ℝ V ℝ S 2)}
    (hQ : ∀ φ : relativeCocycles ℝ V ℝ S 2, Q (Submodule.Quotient.mk φ) =
      Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℝ ℝ) 2 2 φ.1 φ.1) z) :
    IsEquivariantL2Signature (fun _ => (1 : Unit)) z (sigPos Q - sigNeg Q : ℝ) := by
  classical
  subst hS
  have := finiteDimensional_relativeCohomology_boundary hV 1
  have hU : Group.IsPolyTorsionFreeAbelian Unit :=
    ⟨0, fun _ => ⊤, rfl, Subsingleton.elim _ _, by simp⟩
  have h1 : IsGroupCocycle fun _ : (TopCat.toSSet.obj (TopCat.of V)) _⦋1⦌ => (1 : Unit) :=
    fun _ => rfl
  obtain ⟨w, he⟩ := Q.equivalent_weightedSumSquares
  rw [QuadraticForm.sigPos_of_equiv_weightedSumSquares he,
    QuadraticForm.sigNeg_of_equiv_weightedSumSquares he]
  obtain ⟨e⟩ := he
  choose φ hφ using fun i => Submodule.Quotient.mk_surjective _ (e.symm (Pi.single i 1))
  let B : relativeCocycles ℝ V ℝ (boundary 4 V) 2 → relativeCocycles ℝ V ℝ (boundary 4 V) 2 → ℝ :=
    fun φ ψ => Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℝ ℝ) 2 2 φ.1 ψ.1) z
  have hinj : Function.Injective scalarHom := fun r s h => by
    simpa [scalarHom] using congrArg (fun x : MonoidAlgebra ℂ Unit => (x.coeff 1).re) h
  have hadj : ∀ r, adjointElement (scalarHom r) = scalarHom r := fun r => by
    simp [scalarHom, adjointElement_single]
  have hsymm : ∀ φ ψ, B φ ψ = B ψ φ := fun φ ψ => hinj <| by
    have h := cocyclePairing_symm h1 hz ⟨_, scalarCochain_mem φ.2⟩ ⟨_, scalarCochain_mem ψ.2⟩
    rw [cocyclePairing, cocyclePairing, equivariantPairing_scalarCochain,
      equivariantPairing_scalarCochain, hadj] at h
    exact h
  have hpolar : ∀ φ ψ : relativeCocycles ℝ V ℝ (boundary 4 V) 2,
      Q (Submodule.Quotient.mk φ + Submodule.Quotient.mk ψ) =
        Q (Submodule.Quotient.mk φ) + Q (Submodule.Quotient.mk ψ) + 2 * B φ ψ := fun φ ψ => by
    rw [← Submodule.Quotient.mk_add, hQ, hQ, hQ]
    have h : ∀ f g f' g' : singularCochain V ℝ 2,
        Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℝ ℝ) 2 2 (f + g) (f' + g')) z =
          Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℝ ℝ) 2 2 f f') z +
          Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℝ ℝ) 2 2 g g') z +
          (Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℝ ℝ) 2 2 f g') z +
            Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℝ ℝ) 2 2 g f') z) := by
      intro f g f' g'
      simp only [map_add, LinearMap.add_apply, Finsupp.linearCombination_apply, Pi.add_apply,
        smul_add, Finsupp.sum_add]
      ring
    have e : B ψ φ = B φ ψ := hsymm ψ φ
    simp only [B] at e ⊢
    rw [Submodule.coe_add, h, e]
    ring
  have hdiag : ∀ i j, B (φ i) (φ j) = if i = j then w i else 0 := by
    have hval : ∀ v, Q (e.symm v) = ∑ i, w i * (v i * v i) := fun v => by
      rw [QuadraticMap.IsometryEquiv.map_app, QuadraticMap.weightedSumSquares_apply]
      rfl
    have hself : ∀ i, Q (Submodule.Quotient.mk (φ i)) = w i := fun i => by
      rw [hφ, hval]
      simp [Pi.single_apply]
    intro i j
    rcases eq_or_ne i j with rfl | hij
    · rw [if_pos rfl, ← hself i, hQ]
    · have h := hpolar (φ i) (φ j)
      rw [hself, hself, hφ, hφ, ← map_add, hval] at h
      rw [if_neg hij]
      have h2 : ∀ k, (Pi.single i (1 : ℝ) + Pi.single j 1 : Fin _ → ℝ) k *
          (Pi.single i (1 : ℝ) + Pi.single j 1 : Fin _ → ℝ) k =
          (if k = i then 1 else 0) + if k = j then 1 else 0 := fun k => by
        rcases eq_or_ne k i with rfl | hk
        · simp [hij]
        · simp [Pi.single_apply, hk]
      simp only [h2, mul_add, mul_ite, mul_one, mul_zero, Finset.sum_add_distrib,
        Finset.sum_ite_eq', Finset.mem_univ, if_true] at h
      linarith
  refine isEquivariantL2Signature_of_generating hV hU h1 hz (fun i => scalarCochain_mem (φ i).2)
    (fun ψ hψ => ?_) ((congrArg (IsL2Signature · _) (Matrix.ext fun i j => ?_)).mpr
      (isL2Signature_diagonal (Γ := Unit) w))
  · have hreal : ∀ χ ∈ relativeCocycles ℝ V ℝ (boundary 4 V) 2,
        ∃ (c : Fin _ → ℝ) (η : singularCochain V ℝ 1), scalarCochain χ =
          (fun σ => ∑ i, scalarCochain (φ i).1 σ * scalarHom (c i)) +
            equivariantCoboundary (fun _ => (1 : Unit)) (scalarCochain η) := fun χ hχ => by
      set c := e (Submodule.Quotient.mk ⟨χ, hχ⟩)
      have h : (Submodule.Quotient.mk ⟨χ, hχ⟩ : relativeCohomology ℝ V ℝ (boundary 4 V) 2) =
          Submodule.Quotient.mk (∑ i, c i • φ i) := by
        rw [← Submodule.mkQ_apply, ← Submodule.mkQ_apply, map_sum]
        simp only [map_smul, Submodule.mkQ_apply, hφ]
        refine ((e.toLinearEquiv.symm_apply_apply _).symm.trans
          (LinearMap.pi_apply_eq_sum_univ e.toLinearEquiv.symm.toLinearMap c)).trans ?_
        refine Finset.sum_congr rfl fun i _ => congrArg (c i • ·) ?_
        refine congrArg e.symm (funext fun j => ?_)
        rw [Pi.single_apply]
        simp only [eq_comm]
      obtain ⟨η, -, hη⟩ := (Submodule.Quotient.eq _).1 h
      refine ⟨c, η, funext fun σ => ?_⟩
      rw [equivariantCoboundary_scalarCochain, hη]
      show scalarHom (χ σ) = ∑ i, scalarHom ((φ i).1 σ) * scalarHom (c i) + scalarHom _
      simp only [← scalarHom_mul, ← map_sum, ← map_add]
      refine congrArg scalarHom ?_
      simp [mul_comm, Finset.sum_apply]
    obtain ⟨χ, hχ, χ', hχ', rfl⟩ := exists_eq_scalarCochain hψ
    obtain ⟨c, η, h⟩ := hreal χ hχ
    obtain ⟨c', η', h'⟩ := hreal χ' hχ'
    refine ⟨1, one_ne_zero, fun i => scalarHom (c i) + scalarHom (c' i) *
      MonoidAlgebra.single 1 Complex.I, scalarCochain η +
        MulOpposite.op (MonoidAlgebra.single (1 : Unit) Complex.I) • scalarCochain η', ?_⟩
    rw [← twistedCoboundary_apply, map_add, map_smul, h, h']
    funext σ
    simp only [mul_one, Pi.add_apply, add_mul, mul_add, Finset.sum_add_distrib, Finset.sum_mul,
      mul_assoc]
    exact add_add_add_comm _ _ _ _
  · show equivariantPairing _ z _ _ = _
    rw [equivariantPairing_scalarCochain, show Finsupp.linearCombination ℤ _ z = _ from hdiag i j,
      Matrix.diagonal_apply]
    split_ifs
    · rfl
    · exact map_zero _

end FurtherTheory.Rho

end
