import Canon.Lemmas.ClassicalLanglands.BunG.Frames.Sections
import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Borel.Adjoint
import Canon.Lemmas.ClassicalLanglands.Representation.HighestWeight.LieAction
import Canon.Lemmas.Comodule.TrivialInvariant

/-!
# Constant sections of the adjoint bundle

A connected group fixes the centre of its Lie algebra, so central elements are global sections of
the adjoint bundle of every torsor on a curve.

## Main results

* `HopfAlgebra.adjointCoact_of_mem_center`: the centre is fixed.
* `ClassicalLanglands.BunG.TwoChartTorsor.finrank_center_le_finrank_sections`: the adjoint bundle
  has at least as many sections as the centre.
-/

noncomputable section

open TensorProduct Module

universe u

section

variable {k A : Type*} [Field k] [CommRing A] [Bialgebra k A] {n : ℕ} {M : FDComod k A}
  {b : Basis (Fin n) k M} {d : Fin n → Fin n → A} (h : ∀ j, M.coact (b j) = ∑ i, b i ⊗ₜ d i j)
include h

/-- The matrix of a coaction in a basis is that of the coefficients. -/
theorem FDComod.coeff_eq_of_coact : coeff M b = d :=
  funext₂ fun i j ↦ by simp [coeff, h, coordTensor_basis_tmul]

/-- The matrix of a coaction in a basis is a comatrix. -/
theorem FDComod.isComatrix_of_coact : IsComatrix (k := k) d :=
  coeff_eq_of_coact h ▸ isComatrix_coeff M b

end

/-- The Lie algebra acts by zero on a trivial representation. -/
theorem FDComod.lieAction_trivialRep {k H W : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
    [AddCommGroup W] [Module k W] [Module.Finite k W] (ξ : HopfAlgebra.PointDerivation k H)
    (w : W) : (trivialRep (k := k) H W).lieAction ξ w = 0 := by
  have h : w ⊗ₜ[k] HopfAlgebra.PointDerivation.toForm k H ξ 1 = 0 := by
    rw [HopfAlgebra.PointDerivation.toForm_one, TensorProduct.tmul_zero]
  exact (congrArg (TensorProduct.rid k W) ((LinearMap.lTensor_tmul W _ w 1).trans h)).trans
    (map_zero _)

namespace HopfAlgebra

variable {k H : Type u} [Field k] [CharZero k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]

/-- A connected group fixes the centre of its Lie algebra. -/
theorem adjointCoact_of_mem_center {z : PointDerivation k H}
    (hz : z ∈ LieAlgebra.center k (PointDerivation k H)) : adjointCoact k H z = z ⊗ₜ 1 := by
  let Z := (LieAlgebra.center k (PointDerivation k H)).toSubmodule
  let f : FDComod.trivialRep (k := k) H Z →ₗ[k] adjointComodule k H := Z.subtype
  have h : f ∈ FDComod.homSubmodule _ _ :=
    FDComod.mem_homSubmodule_of_forall_lieAction fun ξ (v : Z) ↦ by
      rw [FDComod.lieAction_trivialRep, map_zero]
      exact (((LieModule.mem_maxTrivSubmodule k _ _ _).1 v.2 ξ).symm.trans
        (lieAction_adjointComodule ξ v.1).symm)
  exact LinearMap.congr_fun ((FDComod.mem_homSubmodule f).1 h) ⟨z, hz⟩

/-- The coordinates of a central element are fixed by the adjoint matrix. -/
theorem sum_repr_smul_of_mem_center {n : ℕ} {d : Fin n → Fin n → H}
    {b : Basis (Fin n) k (PointDerivation k H)}
    (hb : ∀ j, adjointCoact k H (b j) = ∑ i, b i ⊗ₜ d i j) {z : PointDerivation k H}
    (hz : z ∈ LieAlgebra.center k (PointDerivation k H)) (i : Fin n) :
    ∑ j, b.repr z j • d i j = algebraMap k H (b.repr z i) := by
  have h : ∑ j, b.repr z j • ∑ i, b i ⊗ₜ[k] d i j = z ⊗ₜ 1 := by
    rw [← adjointCoact_of_mem_center hz]
    conv_rhs => rw [← b.sum_repr z]
    simp only [map_sum, map_smul, hb]
  simpa [Finsupp.single_apply, Algebra.algebraMap_eq_smul_one] using
    congrArg (fun t ↦ TensorProduct.equivFinsuppOfBasisLeft b t i) h

end HopfAlgebra

namespace HopfAlgebra.AffineTorsor

variable {k H B : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing B] [Algebra k B]
  {n : ℕ} {c : Fin n → Fin n → H}

/-- Vectors fixed by the group are constant sections of every bundle. -/
theorem algebraMap_mem_rows (P : AffineTorsor k H B) {w : Fin n → k}
    (hw : ∀ j, ∑ i, w i • c i j = algebraMap k H (w j)) :
    (fun j ↦ algebraMap k P.A (w j)) ∈ P.rows c := by
  refine (RightComodule.IsAlgebraCoaction.mem_equivariantRows _ _).2 fun j ↦ ?_
  have h : P.coaction.coact (1 : P.A) = 1 ⊗ₜ 1 := P.isAlgebraCoaction.coact_one
  simp only [Algebra.algebraMap_eq_smul_one, map_smul, h, TensorProduct.smul_tmul,
    ← TensorProduct.tmul_sum, ← TensorProduct.tmul_smul] at hw ⊢
  rw [hw]

attribute [local instance] rowsModule

/-- Independent fixed vectors are independent over the parameters. -/
theorem linearIndependent_algebraMap {F A : Type u} [Field F] [Algebra k F] [CommRing A]
    [Algebra k A] [Nontrivial A] (P : AffineTorsor k H (F ⊗[k] A)) {m : ℕ} {w : Fin m → Fin n → k}
    (hw : ∀ l j, ∑ i, w l i • c i j = algebraMap k H (w l j)) (h : LinearIndependent k w) :
    LinearIndependent F fun l ↦ (⟨_, P.algebraMap_mem_rows (hw l)⟩ : P.rows c) := by
  have := P.isTorsor.faithfullyFlat
  have : Nontrivial P := (FaithfulSMul.algebraMap_injective (F ⊗[k] A) P).nontrivial
  let f : F →ₐ[k] P.A := (IsScalarTower.toAlgHom k (F ⊗[k] A) P.A).comp
    Algebra.TensorProduct.includeLeft
  refine Fintype.linearIndependent_iff.2 fun g hg l ↦ ?_
  have h1 (j) : ∑ l, w l j • g l = 0 := f.toRingHom.injective (by
    have h2 := congrFun (congrArg Subtype.val hg) j
    rw [AddSubmonoidClass.coe_finsetSum, Finset.sum_apply] at h2
    change f _ = f 0
    rw [map_sum, map_zero]
    refine (Finset.sum_congr rfl fun l _ ↦ ?_).trans h2
    rw [map_smul, Algebra.smul_def, mul_comm]
    exact (Algebra.smul_def _ _).symm)
  refine (Module.forall_dual_apply_eq_zero_iff k (g l)).1 fun φ ↦ ?_
  refine Fintype.linearIndependent_iff.1 h (fun l ↦ φ (g l)) (funext fun j ↦ ?_) l
  simpa [mul_comm] using congrArg φ (h1 j)

end HopfAlgebra.AffineTorsor

namespace ClassicalLanglands.BunG.TwoChartTorsor

open HopfAlgebra ClassicalLanglands.Picard

attribute [local instance] AffineTorsor.rowsModule

variable {k H F : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Field F] [Algebra k F]
  {C : TwoChartCurve k} {n : ℕ} {d : Fin n → Fin n → H} {b : Basis (Fin n) k (PointDerivation k H)}

/-- The sections over a field are finite-dimensional. -/
theorem finite_ker_cechBase (Q : TwoChartTorsor H C F) {c : Fin n → Fin n → H}
    (hc : FDComod.IsComatrix (k := k) c) (m : ℤ) :
    Module.Finite F (LinearMap.ker (Q.cechBase c m)) := by
  obtain ⟨a, ψ, hψ⟩ := Q.exists_surjective_coprod hc m
  have := Q.projective_overlap hc
  obtain ⟨i, hi, hfin, hproj, h₀⟩ := Q.chart₀ hc
  obtain ⟨i', hi', hfin', hproj', h₁⟩ := Q.chartTwist hc m
  have hf : Module.Finite F (LinearMap.ker ((Q.cechBase c m).coprod ψ)) :=
    (DetCohomology.Lattice.finite_projective_ker h₀ h₁ ψ hψ).1
  have := isNoetherian_of_isNoetherianRing_of_finite F
    (LinearMap.ker ((Q.cechBase c m).coprod ψ))
  exact Module.Finite.of_injective
    ((LinearMap.inl F _ _).restrict (p := LinearMap.ker (Q.cechBase c m))
      (q := LinearMap.ker ((Q.cechBase c m).coprod ψ)) fun x hx ↦ by simpa using hx)
    fun x y h ↦ Subtype.ext (congrArg (·.1.1) h)

/-- Vectors fixed by the group are global sections. -/
theorem algebraMap_mem_ker_cechBase (Q : TwoChartTorsor H C F) {c : Fin n → Fin n → H}
    {w : Fin n → k} (hw : ∀ j, ∑ i, w i • c i j = algebraMap k H (w j)) :
    ((⟨_, Q.P₀.algebraMap_mem_rows hw⟩, ⟨_, Q.P₁.algebraMap_mem_rows hw⟩) :
      Q.P₀.rows c × Q.P₁.rows c) ∈ LinearMap.ker (Q.cechBase c 0) := by
  rw [LinearMap.mem_ker, cechBase_apply]
  refine Subtype.ext (funext fun j ↦ ?_)
  simp [cech, AffineTorsor.Hom.mapRows]

/-- Vectors fixed by the group are constant sections. -/
theorem finrank_center_le_finrank_sections [CharZero k] [IsAlgClosed k] [Algebra.FiniteType k H]
    [ConnectedSpace (PrimeSpectrum H)] (Q : TwoChartTorsor H C F)
    (hb : ∀ j, adjointCoact k H (b j) = ∑ i, b i ⊗ₜ d i j) :
    finrank k (LieAlgebra.center k (PointDerivation k H)) ≤
      finrank F (LinearMap.ker (Q.cechBase (fun i l ↦ antipode k (d l i)) 0)) := by
  let c : Fin n → Fin n → H := fun i l ↦ antipode k (d l i)
  let ζ := finBasis k (LieAlgebra.center k (PointDerivation k H))
  have hc : FDComod.IsComatrix (k := k) c :=
    (FDComod.isComatrix_of_coact (M := adjointComodule k H) hb).transpose_antipode
  have := Q.finite_ker_cechBase hc 0
  have hw (l) (j) : ∑ i, b.repr (ζ l) i • c i j = algebraMap k H (b.repr (ζ l) j) := by
    have h := congrArg (antipode k) (sum_repr_smul_of_mem_center hb (ζ l).2 j)
    rw [map_sum, Algebra.algebraMap_eq_smul_one, map_smul, antipode_one] at h
    simpa only [map_smul, Algebra.algebraMap_eq_smul_one] using h
  let s (l) : LinearMap.ker (Q.cechBase c 0) := ⟨_, Q.algebraMap_mem_ker_cechBase (hw l)⟩
  have hs : LinearIndependent F s :=
    LinearIndependent.of_comp (LinearMap.fst F (Q.P₀.rows c) (Q.P₁.rows c) ∘ₗ
      (LinearMap.ker (Q.cechBase c 0)).subtype) (Q.P₀.linearIndependent_algebraMap hw
        ((ζ.linearIndependent.map' (Submodule.subtype _) (Submodule.ker_subtype _)).map'
          b.equivFun.toLinearMap b.equivFun.ker))
  exact (Fintype.card_fin _).symm.trans_le hs.fintype_card_le_finrank

end ClassicalLanglands.BunG.TwoChartTorsor
