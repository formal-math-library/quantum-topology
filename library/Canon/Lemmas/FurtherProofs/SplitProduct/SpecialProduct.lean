/-
The product of chains at zero of two diagrams side by side.
-/
import Canon.Lemmas.FurtherProofs.SplitProduct.ChainProduct
import Canon.Lemmas.FoamCategories.Lasagna.FoamChains
import Mathlib.LinearAlgebra.Quotient.Bilinear
import Mathlib.RingTheory.TensorProduct.Basic

/-!
# The product of chains at zero

The product of chains passes to the chains at `x₁ = … = x_N = 0` with coefficients, where it puts
the chains of foams side by side; chains of confined foams generate.

* `FurtherProofs.SplitProduct.Beside.specialMul`: the product.
* `FurtherProofs.SplitProduct.Beside.specialMul_foamChain`: **unions of foams are products.**
* `FurtherProofs.SplitProduct.span_confinedChains`: confined foams generate.
-/

namespace FurtherProofs.SplitProduct

open GlFoam FoamCat
open scoped TensorProduct

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

variable {D D' D'' : DrawnDiagram} (B : Beside D D' D'') {N : ℕ} (k : Type) [CommRing k]

section

variable {R M M' P : Type} [CommRing R] [AddCommGroup M] [AddCommGroup M'] [AddCommGroup P]
  [Module R M] [Module R M'] [Module R P]

/-- A linear map carries what is zero at zero to such. -/
theorem map_smul_top_le (I : Ideal R) (f : M →ₗ[R] P) :
    I • (⊤ : Submodule R M) ≤ LinearMap.ker ((I • (⊤ : Submodule R P)).mkQ.comp f) := by
  rw [LinearMap.ker_comp, Submodule.ker_mkQ, ← Submodule.map_le_iff_le_comap,
    Submodule.map_smul'']
  exact Submodule.smul_mono le_rfl le_top

/-- A bilinear map modulo an ideal. -/
noncomputable def quotientMul (I : Ideal R) (f : M →ₗ[R] M' →ₗ[R] P) :
    (M ⧸ I • (⊤ : Submodule R M)) →ₗ[R] (M' ⧸ I • (⊤ : Submodule R M')) →ₗ[R]
      (P ⧸ I • (⊤ : Submodule R P)) :=
  LinearMap.liftQ₂ _ _ (f.compr₂ (I • (⊤ : Submodule R P)).mkQ)
    (fun _ hx => LinearMap.mem_ker.2 (LinearMap.ext fun y =>
      LinearMap.mem_ker.1 (map_smul_top_le I (f.flip y) hx)))
    (fun _ hy => LinearMap.mem_ker.2 (LinearMap.ext fun x =>
      LinearMap.mem_ker.1 (map_smul_top_le I (f x) hy)))

/-- A bilinear map with coefficients extended from the integers. -/
noncomputable def coefficientMul (k : Type) [CommRing k] (f : M →ₗ[R] M' →ₗ[R] P) :
    k ⊗[ℤ] M →ₗ[k] k ⊗[ℤ] M' →ₗ[k] k ⊗[ℤ] P :=
  LinearMap.liftBaseChange k ((LinearMap.baseChangeHom ℤ k M' P).comp
    (LinearMap.mk₂ ℤ (fun x y => f x y) (fun x x' y => LinearMap.map_add₂ f x x' y)
      (fun c x y => zsmul_left f c x y) (fun _ y y' => map_add _ y y')
      (fun c x y => zsmul_right f c x y)))

theorem coefficientMul_tmul (k : Type) [CommRing k] (f : M →ₗ[R] M' →ₗ[R] P) (a b : k) (x : M)
    (y : M') : coefficientMul k f (a ⊗ₜ[ℤ] x) (b ⊗ₜ[ℤ] y) = (a * b) ⊗ₜ[ℤ] f x y := by
  show a • (b ⊗ₜ[ℤ] f x y) = _
  rw [TensorProduct.smul_tmul', smul_eq_mul]

end

/-- **The product of chains at zero, with coefficients.** -/
noncomputable def Beside.specialMul (N : ℕ) (k : Type) [CommRing k] {i i' n : ℤ} (h : i + i' = n) :
    D.SpecialChain N ℤ k i →ₗ[k] D'.SpecialChain N ℤ k i' →ₗ[k] D''.SpecialChain N ℤ k n :=
  coefficientMul k (quotientMul (DrawnDiagram.augmentationIdeal N ℤ) (B.chainMul N h))

theorem Beside.specialMul_tmul {i i' n : ℤ} (h : i + i' = n) (a b : k) (x : D.Chain N ℤ i)
    (y : D'.Chain N ℤ i') :
    B.specialMul N k h (a ⊗ₜ[ℤ] Submodule.Quotient.mk x) (b ⊗ₜ[ℤ] Submodule.Quotient.mk y) =
      (a * b) ⊗ₜ[ℤ] Submodule.Quotient.mk (B.chainMul N h x y) := by
  exact coefficientMul_tmul k _ a b _ _

/-- Chains at zero are sums of multiples of classes of chains. -/
theorem specialChain_induction {i : ℤ} {P : D.SpecialChain N ℤ k i → Prop} (zero : P 0)
    (add : ∀ x y, P x → P y → P (x + y))
    (tmul : ∀ (a : k) (x : D.Chain N ℤ i), P (a ⊗ₜ[ℤ] Submodule.Quotient.mk x))
    (x : D.SpecialChain N ℤ k i) : P x := by
  induction x using TensorProduct.induction_on with
  | zero => exact zero
  | add x y hx hy => exact add x y hx hy
  | tmul a y =>
    induction y using Submodule.Quotient.induction_on with
    | _ y => exact tmul a y

set_option maxHeartbeats 400000 in
-- the last step unfolds the product of chains
/-- **The Leibniz rule at zero.** -/
theorem Beside.specialDifferential_specialMul {i i' n : ℤ} (h : i + i' = n)
    (x : D.SpecialChain N ℤ k i) (y : D'.SpecialChain N ℤ k i') :
    D''.specialDifferential N ℤ k n (n + 1) (B.specialMul N k h x y) =
      B.specialMul N k (show i + 1 + i' = n + 1 by omega)
          (D.specialDifferential N ℤ k i (i + 1) x) y +
        (i.negOnePow : ℤ) • B.specialMul N k (show i + (i' + 1) = n + 1 by omega) x
          (D'.specialDifferential N ℤ k i' (i' + 1) y) := by
  induction x using specialChain_induction with
  | zero => simp only [map_zero, LinearMap.zero_apply, smul_zero, add_zero]
  | add x x' hx hx' =>
    simp only [map_add, LinearMap.add_apply, smul_add, hx, hx']
    abel
  | tmul a x =>
    induction y using specialChain_induction with
    | zero => simp only [map_zero, smul_zero, add_zero]
    | add y y' hy hy' =>
      simp only [map_add, smul_add, hy, hy']
      abel
    | tmul b y =>
      rw [B.specialMul_tmul k h]
      show (a * b) ⊗ₜ[ℤ] Submodule.Quotient.mk
          (D''.differential N ℤ n (n + 1) (B.chainMul N h x y)) =
        B.specialMul N k _ (a ⊗ₜ[ℤ] Submodule.Quotient.mk (D.differential N ℤ i (i + 1) x)) _ +
          (i.negOnePow : ℤ) • B.specialMul N k _ _
            (b ⊗ₜ[ℤ] Submodule.Quotient.mk (D'.differential N ℤ i' (i' + 1) y))
      rw [B.specialMul_tmul, B.specialMul_tmul, ← TensorProduct.tmul_smul,
        ← TensorProduct.tmul_add, B.differential_chainMul h]
      rfl

/-- **Degrees add at zero.** -/
theorem Beside.specialMul_mem {i i' n : ℤ} (h : i + i' = n) {j j' : ℤ}
    {x : D.SpecialChain N ℤ k i} (hx : x ∈ D.specialPart N ℤ k i j)
    {y : D'.SpecialChain N ℤ k i'} (hy : y ∈ D'.specialPart N ℤ k i' j') :
    B.specialMul N k h x y ∈ D''.specialPart N ℤ k n (j + j') := by
  rw [DrawnDiagram.specialPart, Submodule.baseChange_eq_span] at hx hy
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨_, ⟨x, hx, rfl⟩, rfl⟩ := hx
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨_, ⟨y, hy, rfl⟩, rfl⟩ := hy
      show B.specialMul N k h ((1 : k) ⊗ₜ[ℤ] Submodule.Quotient.mk x)
        ((1 : k) ⊗ₜ[ℤ] Submodule.Quotient.mk y) ∈ _
      rw [B.specialMul_tmul k h]
      exact Submodule.tmul_mem_baseChange_of_mem _ ⟨_, B.chainMul_mem_chainPart h hx hy, rfl⟩
    | zero => rw [map_zero]; exact zero_mem _
    | add y y' _ _ e e' => rw [map_add]; exact add_mem e e'
    | smul c y _ e => rw [map_smul]; exact Submodule.smul_mem _ c e
  | zero => rw [map_zero, LinearMap.zero_apply]; exact zero_mem _
  | add x x' _ _ e e' => rw [map_add, LinearMap.add_apply]; exact add_mem e e'
  | smul c x _ e => rw [map_smul, LinearMap.smul_apply]; exact Submodule.smul_mem _ c e

/-- **Chains of foams side by side are the products.** -/
theorem Beside.specialMul_foamChain {i i' n : ℤ} (h : i + i' = n)
    (r : {r : D.State // D.stateDegree r = i}) (r' : {r : D'.State // D'.stateDegree r = i'})
    (t : {r : D''.State // D''.stateDegree r = n})
    {F : FoamBetween PlaneWeb.empty (D.resolution r.1)}
    {G : FoamBetween PlaneWeb.empty (D'.resolution r'.1)}
    {W : FoamBetween PlaneWeb.empty (D''.resolution t.1)}
    (ht : IsJointState r.1 r'.1 t.1) (hW : IsFoamUnion F G W) :
    B.specialMul N k h (foamChain N k r F) (foamChain N k r' G) = foamChain N k t W := by
  classical
  obtain ⟨t, hn⟩ := t
  obtain rfl := (B.isJointState_iff r.1 r'.1 t).1 ht
  unfold foamChain
  rw [B.specialMul_tmul k h, one_mul, LinearMap.single_apply, LinearMap.single_apply,
    B.chainMul_single h r r', joinSingle, LinearMap.single_apply, LinearMap.single_apply,
    foamClass_isFoamUnion (B.webUnion r.1 r'.1) (D.hasIntegralSplitting_resolution N r.1)
      (D'.hasIntegralSplitting_resolution N r'.1) hW]

/-! ### Confined foams generate -/

/-- The constant term acts as the polynomial at zero. -/
theorem mk_smul {i : ℤ} (p : SymPoly N ℤ) (x : D.Chain N ℤ i) :
    (Submodule.Quotient.mk (p • x) : D.ReducedChain N ℤ i) =
      MvPolynomial.constantCoeff p.1 • Submodule.Quotient.mk x := by
  rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.eq,
    show p • x - MvPolynomial.constantCoeff p.1 • x =
      (p - ((MvPolynomial.constantCoeff p.1 : ℤ) : SymPoly N ℤ)) • x by
        rw [sub_smul, ← Int.cast_smul_eq_zsmul (SymPoly N ℤ) (MvPolynomial.constantCoeff p.1) x]]
  refine Submodule.smul_mem_smul ?_ Submodule.mem_top
  rw [DrawnDiagram.augmentationIdeal, RingHom.mem_ker, map_sub, map_intCast]
  simp

theorem tmul_mk_single {i : ℤ} (r : {r : D.State // D.stateDegree r = i})
    (F : FoamBetween PlaneWeb.empty (D.resolution r.1)) (a : k) :
    a ⊗ₜ[ℤ] (Submodule.Quotient.mk (Pi.single r (StateSpace.foamClass N ℤ F)) :
      D.ReducedChain N ℤ i) = a • foamChain N k r F := by
  classical
  rw [foamChain, TensorProduct.smul_tmul', smul_eq_mul, mul_one, LinearMap.single_apply]

/-- The chains of foams over the half plane with collars of height `1 / 12`. -/
def confinedChains (σ : ℝ) (D : DrawnDiagram) (N : ℕ) (i : ℤ) : Set (D.SpecialChain N ℤ k i) :=
  {x | ∃ (r : {r : D.State // D.stateDegree r = i})
    (F : FoamBetween PlaneWeb.empty (D.resolution r.1)),
      InHalf σ F ∧ F.toFoam.HasUpperCollar (D.resolution r.1) (1 / 12) ∧ foamChain N k r F = x}

/-- **Confined foams generate the chains at zero.** -/
theorem span_confinedChains {σ : ℝ} (hσ : σ ≠ 0)
    (hD : ∀ r : D.State, ∀ e, 0 < σ * ((D.resolution r).tail e).1 ∧
      0 < σ * ((D.resolution r).head e).1) (i : ℤ) :
    Submodule.span k (confinedChains k σ D N i) = ⊤ := by
  classical
  rw [eq_top_iff]
  rintro x -
  induction x using specialChain_induction with
  | zero => exact zero_mem _
  | add x y hx hy => exact add_mem hx hy
  | tmul a x =>
    rw [← Finset.univ_sum_single x, ← Submodule.mkQ_apply, map_sum, TensorProduct.tmul_sum]
    refine Submodule.sum_mem _ fun r _ => ?_
    generalize x r = z
    obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ z
    induction z using Finsupp.induction_linear with
    | zero =>
      rw [Submodule.Quotient.mk_zero, Pi.single_zero, map_zero, TensorProduct.tmul_zero]
      exact zero_mem _
    | add z z' e e' =>
      rw [Submodule.Quotient.mk_add, Pi.single_add, map_add, TensorProduct.tmul_add]
      exact add_mem e e'
    | single F p =>
      obtain ⟨F', hF, hc, he⟩ := exists_confined_into hσ (hD r.1) N ℤ F
      have e : (Submodule.Quotient.mk (Finsupp.single F p) : StateSpace N ℤ (D.resolution r.1)) =
          p • StateSpace.foamClass N ℤ F' := by
        rw [he, StateSpace.foamClass, ← Submodule.Quotient.mk_smul, Finsupp.smul_single,
          smul_eq_mul, mul_one]
      have e1 : (Pi.single r (p • StateSpace.foamClass N ℤ F') : D.Chain N ℤ i) =
          p • Pi.single r (StateSpace.foamClass N ℤ F') :=
        map_smul (LinearMap.single (SymPoly N ℤ) (fun s : {r : D.State // D.stateDegree r = i} =>
          StateSpace N ℤ (D.resolution s.1)) r) p _
      rw [e, e1, Submodule.mkQ_apply, mk_smul, TensorProduct.tmul_smul, TensorProduct.smul_tmul',
        tmul_mk_single]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨r, F', hF, hc, rfl⟩)

/-- A chain at zero as a combination of confined foams. -/
theorem exists_confined_sum {σ : ℝ} (hσ : σ ≠ 0)
    (hD : ∀ r : D.State, ∀ e, 0 < σ * ((D.resolution r).tail e).1 ∧
      0 < σ * ((D.resolution r).head e).1) {i : ℤ} (x : D.SpecialChain N ℤ k i) :
    ∃ (m : ℕ) (a : Fin m → k) (r : Fin m → {r : D.State // D.stateDegree r = i})
      (F : ∀ u, FoamBetween PlaneWeb.empty (D.resolution (r u).1)),
      (∀ u, InHalf σ (F u) ∧ (F u).toFoam.HasUpperCollar (D.resolution (r u).1) (1 / 12)) ∧
        x = ∑ u, a u • foamChain N k (r u) (F u) := by
  obtain ⟨m, a, g, hg⟩ := Submodule.mem_span_set'.1
    ((span_confinedChains (N := N) k hσ hD i).symm ▸ Submodule.mem_top (x := x))
  choose r F hF hc he using fun u => (g u).2
  refine ⟨m, a, r, F, fun u => ⟨hF u, hc u⟩, ?_⟩
  rw [← hg]
  simp only [he]

end FurtherProofs.SplitProduct
