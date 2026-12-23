import Canon.Lemmas.FurtherNotions.Proofs.WebsterTrace.BoxForm
import Mathlib.LinearAlgebra.BilinearForm.Properties

/-!
# Dual bases for the form on the box of a cup

The contravariant form on the module `L_λ` of the box of a cup is perfect and pairs opposite
degrees, so it has homogeneous dual bases. Here it is a form on the diagrams of the box that
vanishes on what is killed in `L_λ`.

## Main results

* `FurtherNotions.WebsterTrace.exists_dualBases`: dual bases for forms on graded spaces.
* `FurtherNotions.WebsterTrace.exists_blockForm`: the form on the diagrams of the box.
-/

noncomputable section

universe u v

namespace FurtherNotions.WebsterTrace

open KLR KLR.CupCap QuantumGroup FoamCat.Webster FloerLinks.Webster

/-- A perfect form that pairs opposite degrees has homogeneous dual bases. -/
theorem exists_dualBases {k : Type*} [Field k] {V : Type*} [AddCommGroup V] [Module k V]
    [Module.Finite k V] {𝒱 : ℤ → Submodule k V} (h : DirectSum.IsInternal 𝒱)
    (δ : V →ₗ[k] V →ₗ[k] k) (hδ : Function.Bijective δ)
    (hdeg : ∀ i j, i + j ≠ 0 → ∀ y ∈ 𝒱 i, ∀ x ∈ 𝒱 j, δ y x = 0) :
    ∃ (ι : Type) (_ : Fintype ι) (d : ι → ℤ) (e e' : ι → V),
      (∀ i, e i ∈ 𝒱 (d i)) ∧ (∀ i, e' i ∈ 𝒱 (-d i)) ∧
      (∀ x, ∑ i, δ x (e' i) • e i = x) ∧ ∀ y, ∑ i, δ (e i) y • e' i = y := by
  classical
  let b := h.collectedBasis fun i => Module.finBasis k (𝒱 i)
  have hfin : Finite (Σ i, Fin (Module.finrank k (𝒱 i))) := Module.Finite.finite_basis b
  let _ := Fintype.ofFinite (Σ i, Fin (Module.finrank k (𝒱 i)))
  have hB : LinearMap.BilinForm.Nondegenerate δ :=
    ⟨fun x hx => hδ.1 ((LinearMap.ext hx).trans (map_zero δ).symm), fun y hy =>
      (Module.forall_dual_apply_eq_zero_iff k y).1 fun f => by
        obtain ⟨x, rfl⟩ := hδ.2 f
        exact hy x⟩
  let e := LinearMap.BilinForm.dualBasis δ hB b
  have he : ∀ i j, δ (e i) (b j) = if j = i then 1 else 0 :=
    LinearMap.BilinForm.apply_dualBasis_left hB b
  let _ := h.chooseDecomposition
  have hcomp : ∀ (x : V) n j, δ (DirectSum.decompose 𝒱 x n) (b j) =
      if n + j.1 = 0 then δ x (b j) else 0 := fun x n j => by
    split_ifs with hn
    · conv_rhs => rw [← DirectSum.sum_support_decompose 𝒱 x]
      rw [map_sum, LinearMap.sum_apply, Finset.sum_eq_single n]
      · exact fun m _ hm => hdeg _ _ (by omega) _ (SetLike.coe_mem _) _ (h.collectedBasis_mem _ j)
      · exact fun hn => by rw [DFinsupp.notMem_support_iff.1 hn]; simp
    · exact hdeg _ _ hn _ (SetLike.coe_mem _) _ (h.collectedBasis_mem _ j)
  refine ⟨_, inferInstance, fun i => -i.1, e, b, fun i => ?_, fun i => ?_, fun x => ?_,
    fun y => ?_⟩
  · rw [show e i = DirectSum.decompose 𝒱 (e i) (-i.1) from hδ.1 (b.ext fun j => ?_)]
    · exact SetLike.coe_mem _
    · rw [hcomp, he]
      split_ifs with h1 h2 h2
      · rfl
      · exact absurd (by rw [h1, neg_add_cancel]) h2
      · rfl
      · rfl
  · rw [neg_neg]
    exact h.collectedBasis_mem _ i
  · conv_rhs => rw [← e.sum_repr x]
    exact Finset.sum_congr rfl fun i _ => by
      rw [LinearMap.BilinForm.dualBasis_repr_apply hB b x i]
  · conv_rhs => rw [← b.sum_repr y]
    refine Finset.sum_congr rfl fun i _ => congrArg (· • b i) ?_
    conv_lhs => rw [← b.sum_repr y, map_sum]
    simp [he]

variable {I : Type u} [Fintype I] [DecidableEq I] (C : CartanDatum I) {k : Type v} [Field k]
  (Q : I → I → MvPolynomial (Fin 2) k) [Fact (IsParameterPolynomials C Q)] (D : ℕ) (w : List I)
  (lam mu : I → ℕ)

/-- **The contravariant form on the diagrams of the box**, with dual bases of the module of the
box, on which it is perfect. -/
theorem exists_blockForm (hC : C.IsFiniteType) (hw : C.IsLongestWord w)
    (hmu : mu = dualWeight C w lam) :
    ∃ (δ : Block C Q w lam mu →ₗ[k] Block C Q w lam mu →ₗ[k] k) (ι : Type) (_ : Fintype ι)
      (d : ι → ℤ) (e e' : ι → Block C Q w lam mu),
      (∀ b y x, δ (b * y) x = δ y (TensorProductAlgebra.flip Q ![lam, mu] b * x)) ∧
      (∀ y ∈ Submodule.span (Block C Q w lam mu)
        (killed C Q D w lam mu : Set (Block C Q w lam mu)), ∀ x, δ y x = 0 ∧ δ x y = 0) ∧
      (∀ i, (Submodule.Quotient.mk (e i) : pairModule C Q D w lam mu) ∈
        (pairModule C Q D w lam mu).deg (d i)) ∧
      (∀ i, (Submodule.Quotient.mk (e' i) : pairModule C Q D w lam mu) ∈
        (pairModule C Q D w lam mu).deg (-d i)) ∧
      (∀ x, ∑ i, δ x (e' i) • e i - x ∈ Submodule.span (Block C Q w lam mu)
        (killed C Q D w lam mu : Set (Block C Q w lam mu))) ∧
      ∀ y, ∑ i, δ (e i) y • e' i - y ∈ Submodule.span (Block C Q w lam mu)
        (killed C Q D w lam mu : Set (Block C Q w lam mu)) := by
  subst hmu
  obtain ⟨δ, hδ, hbij, hdeg⟩ := exists_boxForm C Q D w lam hC hw
  let M := pairModule C Q D w lam (dualWeight C w lam)
  let _ : Module k M := Module.compHom M (algebraMap k (Block C Q w lam (dualWeight C w lam)))
  have : Module.Finite k M := finite_pairModule C Q D w lam (dualWeight C w lam)
  let 𝒱 : ℤ → Submodule k M := fun n =>
    { carrier := {x | x ∈ M.deg n}
      add_mem' := fun hx hy => (M.deg n).add_mem hx hy
      zero_mem' := (M.deg n).zero_mem
      smul_mem' := fun c x hx => by
        have := M.smul_mem (SetLike.algebraMap_mem_graded _ c) hx
        rwa [zero_add] at this }
  have hint : DirectSum.IsInternal 𝒱 := M.isInternal
  have hδk : ∀ (c : k) (y : M), δ (algebraMap k _ c • y) = c • δ y := fun c y =>
    LinearMap.ext fun x => by
      refine (hδ _ y x).trans ?_
      rw [TensorProductAlgebra.flip_apply, AlgHom.commutes]
      exact (δ y).map_smul c x
  let δ' : M →ₗ[k] M →ₗ[k] k :=
    { toFun := fun y => { toFun := δ y, map_add' := (δ y).map_add, map_smul' := (δ y).map_smul }
      map_add' := fun y y' => LinearMap.ext fun x => LinearMap.congr_fun (δ.map_add y y') x
      map_smul' := fun c y => LinearMap.ext fun x => LinearMap.congr_fun (hδk c y) x }
  have hbij' : Function.Bijective δ' :=
    ⟨fun y y' h => hbij.1 (LinearMap.ext fun x => LinearMap.congr_fun h x), fun f => by
      obtain ⟨y, hy⟩ := hbij.2 { toFun := f, map_add' := f.map_add, map_smul' := f.map_smul }
      exact ⟨y, LinearMap.ext fun x => LinearMap.congr_fun hy x⟩⟩
  obtain ⟨ι, hι, d, e, e', he, he', hs, hs'⟩ := exists_dualBases hint δ' hbij' hdeg
  let π : Block C Q w lam (dualWeight C w lam) →ₗ[k] M :=
    { toFun := boxClassMap C Q D w lam, map_add' := map_add _, map_smul' := map_smul _ }
  have hπ : Function.Surjective π := boxClassMap_surjective C Q D w lam
  choose p hp using fun i => hπ (e i)
  choose p' hp' using fun i => hπ (e' i)
  refine ⟨δ'.compl₁₂ π π, ι, hι, d, p, p', fun b y x => ?_, fun y hy x => ?_, fun i => ?_,
    fun i => ?_, fun x => ?_, fun y => ?_⟩
  · exact hδ b (π y) (π x)
  · have h : π y = 0 := (boxClassMap_eq_zero_iff C Q D w lam y).2 hy
    exact ⟨(congrArg (fun z => δ' z (π x)) h).trans (by rw [map_zero]; rfl),
      (congrArg (δ' (π x)) h).trans (map_zero _)⟩
  · exact (congrArg (· ∈ M.deg (d i)) (hp i)).mpr (he i)
  · exact (congrArg (· ∈ M.deg (-d i)) (hp' i)).mpr (he' i)
  · refine (boxClassMap_eq_zero_iff C Q D w lam _).1 (?_ : π _ = 0)
    rw [map_sub, map_sum, sub_eq_zero]
    conv_rhs => rw [← hs (π x)]
    exact Finset.sum_congr rfl fun i _ => by rw [map_smul, LinearMap.compl₁₂_apply, hp, hp']
  · refine (boxClassMap_eq_zero_iff C Q D w lam _).1 (?_ : π _ = 0)
    rw [map_sub, map_sum, sub_eq_zero]
    conv_rhs => rw [← hs' (π y)]
    exact Finset.sum_congr rfl fun i _ => by rw [map_smul, LinearMap.compl₁₂_apply, hp, hp']

end FurtherNotions.WebsterTrace

end
