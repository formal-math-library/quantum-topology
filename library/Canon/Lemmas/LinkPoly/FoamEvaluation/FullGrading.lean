/-
The grading of the state spaces over all polynomials.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.FullChainRank

/-!
# The grading of the state spaces over all polynomials

The state space of a web over all polynomials is the extension of scalars of that over the symmetric
polynomials.  Both are graded by twice the degree of the scalars plus the degree of the foams.  The
degrees can be read from the pairings with foams with homogeneous decorations, so an element has
degree `j` over the symmetric polynomials exactly when it has degree `j` over all polynomials.

* `GlFoam.StateSpace.mem_part_iff_mem_fullPart`: the comparison of the two gradings.
-/

open scoped TensorProduct
open Checks.FoamScalars (FullStateSpace functional)

noncomputable section

namespace GlFoam

open MvPolynomial

variable {N : ℕ} {k : Type} [CommRing k] {Γ : PlaneWeb}

/-- Submodules that fill a module can be read from polynomial functionals, when these determine the
elements and take the elements of the `j`-th one to polynomials of degree `(j + δ) / 2`. -/
theorem mem_iff_coeff_of_iSup_eq_top {ι V : Type*} [AddCommGroup V] [Module k V]
    {P : ℤ → Submodule k V} (hP : ⨆ j, P j = ⊤) (φ : ι → V →ₗ[k] MvPolynomial (Fin N) k)
    (δ : ι → ℤ) (hφ : ∀ i j, ∀ x ∈ P j, ∀ d, coeff d (φ i x) ≠ 0 → 2 * (d.degree : ℤ) = j + δ i)
    (h0 : ∀ x, (∀ i, φ i x = 0) → x = 0) (j : ℤ) (x : V) :
    x ∈ P j ↔ ∀ i d, coeff d (φ i x) ≠ 0 → 2 * (d.degree : ℤ) = j + δ i := by
  classical
  refine ⟨fun hx i => hφ i j x hx, fun hx => ?_⟩
  obtain ⟨f, hf, rfl⟩ := (Submodule.mem_iSup_iff_exists_finsupp P x).1 (hP ▸ Submodule.mem_top)
  have key : (f.sum fun _ y => y) = f j := by
    refine sub_eq_zero.1 (h0 _ fun i => MvPolynomial.ext _ _ fun d => ?_)
    rw [coeff_zero]
    by_cases hd : 2 * (d.degree : ℤ) = j + δ i
    · have hs : ∀ l, coeff d (φ i (f l)) = if l = j then coeff d (φ i (f j)) else 0 := fun l => by
        split_ifs with h
        · rw [h]
        · exact not_not.1 fun hne => h (by linarith [hφ i l _ (hf l) d hne])
      rw [map_sub, coeff_sub, Finsupp.sum, map_sum, coeff_sum, Finset.sum_congr rfl fun l _ => hs l,
        Finset.sum_ite_eq', sub_eq_zero]
      split_ifs with h
      · rfl
      · rw [Finsupp.notMem_support_iff.1 h, map_zero, coeff_zero]
    · rw [map_sub, coeff_sub, not_not.1 fun h => hd (hx i d h),
        not_not.1 fun h => hd (hφ i j _ (hf j) d h), sub_zero]
  exact key ▸ hf j

namespace StateSpace

/-- The evaluation against a foam out of the web, over all polynomials. -/
def fullPairingWith (G : FoamBetween Γ PlaneWeb.empty) :
    FullStateSpace N k Γ →ₗ[MvPolynomial (Fin N) k] MvPolynomial (Fin N) k :=
  Submodule.liftQ _ (functional N k G) (iInf_le _ G)

/-- The pairing with the class of a foam is the pairing over the symmetric polynomials. -/
theorem fullPairingWith_single (G : FoamBetween Γ PlaneWeb.empty)
    (F : FoamBetween PlaneWeb.empty Γ) :
    fullPairingWith G (Submodule.Quotient.mk (Finsupp.single F 1) : FullStateSpace N k Γ) =
      (pairingWith N k G (foamClass N k F)).1 := by
  rw [pairingWith_foamClass]
  refine (Finsupp.linearCombination_single _ _ _).trans ?_
  rw [one_smul]

/-- The pairing with an element of the state space over the symmetric polynomials. -/
theorem fullPairingWith_symm (e : FullStateSpace N k Γ ≃ₗ[MvPolynomial (Fin N) k]
      MvPolynomial (Fin N) k ⊗[SymPoly N k] StateSpace N k Γ)
    (he : ∀ F : FoamBetween PlaneWeb.empty Γ,
      e (Submodule.Quotient.mk (Finsupp.single F 1)) = 1 ⊗ₜ foamClass N k F)
    (G : FoamBetween Γ PlaneWeb.empty) (x : StateSpace N k Γ) :
    fullPairingWith G (e.symm (1 ⊗ₜ x)) = (pairingWith N k G x).1 := by
  induction x using Submodule.Quotient.induction_on with
  | H u =>
    induction u using Finsupp.induction_linear with
    | zero =>
      rw [Submodule.Quotient.mk_zero, TensorProduct.tmul_zero, LinearEquiv.map_zero,
        LinearMap.map_zero, LinearMap.map_zero]
      rfl
    | add u v hu hv =>
      rw [Submodule.Quotient.mk_add, TensorProduct.tmul_add, LinearEquiv.map_add, LinearMap.map_add,
        hu, hv, LinearMap.map_add]
      rfl
    | single F a =>
      have ea : (Submodule.Quotient.mk (Finsupp.single F a) : StateSpace N k Γ) =
          a • foamClass N k F := by
        rw [foamClass, ← Submodule.Quotient.mk_smul, Finsupp.smul_single, smul_eq_mul, mul_one]
      rw [ea, symm_one_tmul_smul, map_smul, (LinearEquiv.symm_apply_eq e).2 (he F).symm,
        fullPairingWith_single, map_smul]
      rfl

/-- An element of degree `j` pairs with a foam with homogeneous decorations of degree `e` to a
polynomial of degree `j + e`, the variables having degree two. -/
theorem two_mul_degree_eq_of_mem_fullPart {j : ℤ} {x : FullStateSpace N k Γ}
    (hx : x ∈ fullPart N k Γ j) (G : FoamBetween Γ PlaneWeb.empty)
    (hG : G.toDecoratedFoam.IsHomogeneous) {d : Fin N →₀ ℕ}
    (hd : coeff d (fullPairingWith G x) ≠ 0) :
    2 * (d.degree : ℤ) = j + G.toDecoratedFoam.degree N := by
  classical
  induction hx using Submodule.span_induction generalizing d with
  | mem x hx =>
    obtain ⟨p, n, F, hp, hF, rfl, rfl⟩ := hx
    rw [map_smul, fullPairingWith_single, smul_eq_mul] at hd
    obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.1 (support_mul _ _ (mem_support_iff.2 hd))
    have ha' : a.degree = n := by
      rw [Finsupp.degree_eq_weight_one]
      exact hp (mem_support_iff.1 ha)
    rw [map_add, Nat.cast_add, ha', mul_add,
      two_mul_degree_eq_of_mem_support_pairing N k F G hF hG hb, add_assoc]
  | zero => simp at hd
  | add x y _ _ hx hy =>
    rw [map_add, coeff_add] at hd
    by_cases h : coeff d (fullPairingWith G x) = 0
    · exact hy (by simpa [h] using hd)
    · exact hx h
  | smul a x _ hx =>
    rw [LinearMap.map_smul_of_tower] at hd
    exact hx fun h => hd (by simp [h])

/-- **The two gradings.**  The state space over all polynomials is the extension of scalars of that
over the symmetric polynomials, the class of a foam being the class of the foam, and an element has
degree `j` over the symmetric polynomials exactly when it has degree `j` over all polynomials. -/
theorem mem_part_iff_mem_fullPart [IsDomain k] :
    ∃ e : ∀ Γ : PlaneWeb, FullStateSpace N k Γ ≃ₗ[MvPolynomial (Fin N) k]
        MvPolynomial (Fin N) k ⊗[SymPoly N k] StateSpace N k Γ,
      (∀ Γ (F : FoamBetween PlaneWeb.empty Γ),
        e Γ (Submodule.Quotient.mk (Finsupp.single F 1)) = 1 ⊗ₜ foamClass N k F) ∧
      ∀ Γ j (x : StateSpace N k Γ),
        x ∈ part N k Γ j ↔ (e Γ).symm (1 ⊗ₜ x) ∈ fullPart N k Γ j := by
  obtain ⟨e, he, -⟩ := Checks.FoamScalars.exists_equiv_tensor N k
  refine ⟨e, he, fun Γ j x => ⟨mem_fullPart_of_mem_part (e Γ) (he Γ), fun hx => ?_⟩⟩
  refine (mem_iff_coeff_of_iSup_eq_top (iSup_part N k Γ)
    (fun G : {G : FoamBetween Γ PlaneWeb.empty // G.toDecoratedFoam.IsHomogeneous} =>
      (MvPolynomial.symmetricSubalgebra (Fin N) k).val.toLinearMap ∘ₗ
        (pairingWith N k G.1).restrictScalars k) (fun G => G.1.toDecoratedFoam.degree N)
    (fun G i y hy d hd => two_mul_degree_eq_of_mem_part N k hy G.1 G.2 hd)
    (fun y hy => eq_zero_of_pairingWith_homogeneous N k fun G hG => Subtype.ext (hy ⟨G, hG⟩))
    j x).2 fun G d hd => ?_
  change coeff d (pairingWith N k G.1 x).1 ≠ 0 at hd
  rw [← fullPairingWith_symm (e Γ) (he Γ)] at hd
  exact two_mul_degree_eq_of_mem_fullPart hx G.1 G.2 hd

end StateSpace

end GlFoam
