/-
Values of the entries of a holonomy in a torus.
-/
import Canon.Lemmas.FurtherTheory.FockRosly.UniversalBraiding

/-!
# Values of the entries of a holonomy in a torus

A family `c` of elements of an algebra, one for each weight, gives the entries of a holonomy in
each representation the values `φ v • c l`, for `v` of weight `l`. These values are natural in the
representation; if `c` turns sums into products, they are multiplicative.

The quantum group of the line has no roots. Its weights are the complex numbers, and the R-matrix
only sees the weights.
-/

open PowerSeries CategoryTheory MonoidalCategory TensorProduct QuantumGroup
  QuantumGroup.HadicWeightRep DefectTQFT.FockRosly

noncomputable section

namespace FurtherTheory.FockRosly

section Values

variable {𝔥 : Type*} [AddCommGroup 𝔥] [Module ℂ 𝔥] {ι : Type*} [DecidableEq ι]
  {Λ : AddSubgroup (Module.Dual ℂ 𝔥)} {B : LinearMap.BilinForm ℂ (Module.Dual ℂ 𝔥)}
  {α : ι → Module.Dual ℂ 𝔥} [IsCartanForm B α] [Fact (∀ i, α i ∈ Λ)]
  {R : Type*} [Ring R] [Algebra ℂ⟦X⟧ R] (c : Module.Dual ℂ 𝔥 → R)

/-- The values `φ v • c l` of the entries at `φ` and at vectors `v` of weight `l`. -/
def weightEntry (W : HadicWeightRep Λ B α) : (dual W).M ⊗[ℂ⟦X⟧] W.M →ₗ[ℂ⟦X⟧] R :=
  TensorProduct.lift (weightExtend W fun l =>
    LinearMap.compRight ℂ⟦X⟧ (LinearMap.toSpanSingleton ℂ⟦X⟧ R (c l)) ∘ₗ
      Module.Dual.eval ℂ⟦X⟧ W.M ∘ₗ (weightSpace W.H l).subtype).flip

variable {c} {W W' : HadicWeightRep Λ B α} {l m : Module.Dual ℂ 𝔥} {v : W.M} {w : W'.M}

theorem weightEntry_tmul (hv : v ∈ weightSpace W.H l) (φ : Module.Dual ℂ⟦X⟧ W.M) :
    weightEntry c W (φ ⊗ₜ v) = φ v • c l := by
  exact (TensorProduct.lift.tmul φ v).trans
    (LinearMap.congr_fun (weightExtend_apply W (fun l =>
      LinearMap.compRight ℂ⟦X⟧ (LinearMap.toSpanSingleton ℂ⟦X⟧ R (c l)) ∘ₗ
        Module.Dual.eval ℂ⟦X⟧ W.M ∘ₗ (weightSpace W.H l).subtype) hv) φ)

theorem weightEntry_natural (g : W ⟶ W') (φ : Module.Dual ℂ⟦X⟧ W'.M) (v : W.M) :
    weightEntry c W (LinearMap.dualMap g.hom φ ⊗ₜ v) = weightEntry c W' (φ ⊗ₜ g.hom v) :=
  LinearMap.congr_fun
    (f := weightEntry c W ∘ₗ TensorProduct.mk ℂ⟦X⟧ (dual W).M W.M (LinearMap.dualMap g.hom φ))
    (g := (weightEntry c W' ∘ₗ TensorProduct.mk ℂ⟦X⟧ (dual W').M W'.M φ) ∘ₗ g.hom)
    (ext_of_iSup_weightSpace W.iSup_weightSpace fun _ _ hu => (weightEntry_tmul hu _).trans
      (weightEntry_tmul (g.map_mem_weightSpace hu) φ).symm) v

theorem weightEntry_trivial (hc : c 0 = 1) (φ : Module.Dual ℂ⟦X⟧ (trivial Λ B α).M)
    (v : (trivial Λ B α).M) :
    weightEntry c (trivial Λ B α) (φ ⊗ₜ v) = algebraMap ℂ⟦X⟧ R (φ v) := by
  have h : v ∈ weightSpace (trivial Λ B α).H 0 := mem_weightSpace.2 fun x => by
    rw [LinearMap.zero_apply, map_zero, zero_smul]
    rfl
  rw [weightEntry_tmul h, hc, Algebra.algebraMap_eq_smul_one]

theorem weightEntry_tensor (hv : v ∈ weightSpace W.H l) (hw : w ∈ weightSpace W'.H m)
    (φ : Module.Dual ℂ⟦X⟧ W.M) (ψ : Module.Dual ℂ⟦X⟧ W'.M) :
    weightEntry c (W ⊗ W') (TensorProduct.dualDistrib ℂ⟦X⟧ W.M W'.M (φ ⊗ₜ ψ) ⊗ₜ (v ⊗ₜ w)) =
      (φ v * ψ w) • c (l + m) :=
  (weightEntry_tmul (W := W ⊗ W') (tmul_mem_weightSpace W W' hv hw) _).trans
    (congrArg (· • c (l + m)) (TensorProduct.dualDistrib_apply φ ψ v w))

/-- A linear form of weight `l'` and a vector of weight `l` pair to zero unless `l' = -l`. -/
theorem eq_neg_of_apply_ne_zero {l' : Module.Dual ℂ 𝔥} {φ : (dual W).M}
    (hφ : φ ∈ weightSpace (dual W).H l') (hv : v ∈ weightSpace W.H l)
    (h : (show Module.Dual ℂ⟦X⟧ W.M from φ) v ≠ 0) : l' = -l := by
  refine LinearMap.ext fun x => ?_
  have h1 := congrArg (fun ψ : Module.Dual ℂ⟦X⟧ W.M => ψ v) (mem_weightSpace.1 hφ x)
  have h2 := mem_weightSpace.1 hv x
  change -((show Module.Dual ℂ⟦X⟧ W.M from φ) (W.H x v)) =
    C (l' x) • (show Module.Dual ℂ⟦X⟧ W.M from φ) v at h1
  rw [h2, map_smul, smul_eq_mul, smul_eq_mul, ← neg_mul, ← map_neg] at h1
  have h3 := C_injective (mul_right_cancel₀ h h1)
  rw [LinearMap.neg_apply, ← h3]

/-- A map out of the pairs of entries is fixed by its values on weight vectors. -/
theorem entryPair_ext {P : Type*} [AddCommGroup P] [Module ℂ⟦X⟧ P]
    {f g : ((dual W).M ⊗[ℂ⟦X⟧] W.M) ⊗[ℂ⟦X⟧] ((dual W').M ⊗[ℂ⟦X⟧] W'.M) →ₗ[ℂ⟦X⟧] P}
    (h : ∀ (l' l m' m : Module.Dual ℂ 𝔥) (φ : (dual W).M) (v : W.M) (ψ : (dual W').M) (w : W'.M),
      φ ∈ weightSpace (dual W).H l' → v ∈ weightSpace W.H l → ψ ∈ weightSpace (dual W').H m' →
        w ∈ weightSpace W'.H m →
          f ((φ ⊗ₜ v) ⊗ₜ (ψ ⊗ₜ w)) = g ((φ ⊗ₜ v) ⊗ₜ (ψ ⊗ₜ w))) : f = g := by
  refine TensorProduct.ext ?_
  refine ext_tmul_weight (dual W) W fun l' l φ v hφ hv => ?_
  exact ext_tmul_weight (dual W') W' fun m' m ψ w hψ hw => h l' l m' m φ v ψ w hφ hv hψ hw

end Values

section Line

/-- The form `(l, m) ↦ k l m` on the weights of the line. -/
def lineForm (k : ℂ) : LinearMap.BilinForm ℂ (Module.Dual ℂ ℂ) :=
  k • (LinearMap.mul ℂ ℂ).compl₁₂ (LinearMap.applyₗ 1) (LinearMap.applyₗ 1)

theorem lineForm_apply (k : ℂ) (l m : Module.Dual ℂ ℂ) : lineForm k l m = k * (l 1 * m 1) :=
  rfl

instance isCartanForm_line (k : ℂ) : IsCartanForm (lineForm k) (fun i : Empty => i.elim) where
  isSymm := ⟨fun l m => by rw [lineForm_apply, lineForm_apply, mul_comm (l 1)]⟩
  linearIndependent := linearIndependent_empty_type
  root_self_ne_zero := fun i => i.elim
  exists_coroot := fun i => i.elim
  cartan_nonpos := fun i => i.elim

instance fact_line : Fact (∀ i : Empty, (i.elim : Module.Dual ℂ ℂ) ∈
    (⊤ : AddSubgroup (Module.Dual ℂ ℂ))) :=
  ⟨fun i => i.elim⟩

/-- The representations of the quantum group of the line with the form `(l, m) ↦ k l m`. -/
abbrev LineRep (k : ℂ) : Type 1 :=
  HadicWeightRep (⊤ : AddSubgroup (Module.Dual ℂ ℂ)) (lineForm k) (fun i : Empty => i.elim)

theorem pairing_line (k : ℂ) (l m : Module.Dual ℂ ℂ) :
    pairing (lineForm k) l m = k * (l 1 * m 1) := by
  simp only [pairing, lineForm_apply]
  ring

/-- The representation of the line of weight `1` on `ℂ⟦X⟧`. -/
def charRep (k : ℂ) : LineRep k where
  M := ℂ⟦X⟧
  H :=
    { toFun := fun x => C x • LinearMap.id
      map_add' := fun x y => by rw [map_add, add_smul]
      map_smul' := fun c x => by rw [smul_eq_mul, map_mul, mul_smul] }
  E := fun i => i.elim
  F := fun i => i.elim
  K := fun μ => (hadicPow (pairing (lineForm k) LinearMap.id μ) : ℂ⟦X⟧) • LinearMap.id
  iSup_weightSpace := top_le_iff.1 fun v _ =>
    Submodule.mem_iSup_of_mem LinearMap.id (mem_weightSpace.2 fun x => rfl)
  mem_of_weightSpace_ne_bot := fun _ _ => AddSubgroup.mem_top _
  K_apply := fun μ l v hv => by
    rcases eq_or_ne v 0 with rfl | hv0
    · simp
    obtain rfl : l = LinearMap.id := LinearMap.ext fun x =>
      (C_injective (mul_right_cancel₀ hv0 (by simpa using mem_weightSpace.1 hv x))).symm
    rfl
  lie_H_E := fun _ i => i.elim
  lie_H_F := fun _ i => i.elim
  lie_E_F := fun i => i.elim
  serre_E := fun i => i.elim
  serre_F := fun i => i.elim

end Line

end FurtherTheory.FockRosly
