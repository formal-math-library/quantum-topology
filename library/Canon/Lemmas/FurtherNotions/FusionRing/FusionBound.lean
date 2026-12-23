/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherNotions.FusionRing.TensorWeights
import Canon.Lemmas.FurtherProofs.AffineModules.Mark
import Canon.Lemmas.FurtherProofs.AffineModules.ThreePoint
import Canon.Lemmas.FurtherProofs.LevelVacua.SmallFusionConnected
import Canon.Lemmas.FurtherProofs.LevelVacua.SmallFusionForms
import Canon.Lemmas.Verlinde.AlcoveComplex.Characters

/-!
# Fusion forms and the forms of a tensor product

Let `V` be the irreducible representation of highest weight `a` and `x`, `y` weights of level `K`.
The fusion forms of `x` and `y` on `V` are the forms of the tensor product which vanish on the
image of `E ^ (x 0 + 1)`, with `E` a vector of the highest root `θ` and `x 0` the value of `x` at
the affine coroot.  If the level of `a` is at most `x 0 + 2`, this condition says that the form
vanishes on the image of a vector of the root `-θ`.  So there are at least as many fusion forms as
forms of the tensor product for `y` minus those for `y + θ`.
-/

noncomputable section

attribute [local instance 100] LieRing.ofAssociativeRing

open LieAlgebra LieAlgebra.AffineDatum Module QuantumGroup

namespace FurtherNotions.FusionRing

variable {ι : Type*} [Fintype ι] {g : Type*} [LieRing g] [LieAlgebra ℂ g] {D : AffineDatum ι g}
  {V : Type*} [AddCommGroup V] [Module ℂ V] {R : g →ₗ⁅ℂ⁆ Module.End ℂ V} {K : ℕ} {x y : D.Label K}

/-- The fusion forms are the forms of the tensor product with one more condition. -/
theorem mem_fusionForms_iff {ζ : Dual ℂ V} : ζ ∈ fusionForms R x y ↔
    ζ ∈ tensorForms D.gen R x.1 y.1 ∧ ∀ z, ζ ((R D.E ^ (x.coord none + 1)) z) = 0 :=
  and_assoc.symm

/-- A form of a tensor product is zero on all weight spaces but one. -/
theorem apply_eq_zero_of_mem_weightVectors {ζ : Dual ℂ V} (hζ : ζ ∈ tensorForms D.gen R x.1 y.1)
    {μ : ι → ℤ} (hμ : μ ≠ fun j => (y.1 j : ℤ) - x.1 j) {z : V}
    (hz : z ∈ D.gen.weightVectors R μ) : ζ z = 0 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hμ
  have h1 := hζ.1 i z
  rw [Basis.mem_weightVectors.1 hz i, map_smul, smul_eq_mul, ← sub_eq_zero, ← sub_mul] at h1
  refine (mul_eq_zero.1 h1).resolve_left fun h2 => hi ?_
  exact_mod_cast sub_eq_zero.1 h2

/-- An element that is killed by a power of `ad x` can be moved to the right of powers of `x`. -/
theorem exists_mul_pow_eq {x : g} (p : ℕ) {u : g} (hu : (ad ℂ g x ^ (p + 1)) u = 0) (n : ℕ) :
    ∃ Z : Module.End ℂ V, R u * R x ^ (n + p) = R x ^ n * Z := by
  have hcomm (u : g) : R u * R x = R x * R u - R ⁅x, u⁆ := by
    rw [LieHom.map_lie, LieRing.of_associative_ring_bracket, sub_sub_cancel]
  induction p generalizing u n with
  | zero =>
    have h : Commute (R u) (R x) := (hcomm u).trans (by
      rw [zero_add, pow_one, ad_apply] at hu
      rw [hu, map_zero, sub_zero])
    exact ⟨R u, (h.pow_right n).eq⟩
  | succ p ih =>
    induction n with
    | zero => exact ⟨R u * R x ^ (0 + (p + 1)), by rw [pow_zero, one_mul]⟩
    | succ n ihn =>
      obtain ⟨Z, hZ⟩ := ihn
      obtain ⟨Z', hZ'⟩ := ih (u := ⁅x, u⁆)
        (by rwa [← ad_apply (R := ℂ), ← Module.End.mul_apply, ← pow_succ]) (n + 1)
      refine ⟨Z - Z', ?_⟩
      rw [show n + 1 + (p + 1) = n + (p + 1) + 1 by ring, pow_succ' (R x), ← mul_assoc, hcomm,
        sub_mul, mul_assoc, hZ, mul_sub, pow_succ' (R x) n, mul_assoc,
        show n + (p + 1) = n + 1 + p by ring, hZ', pow_succ' (R x) n]

/-- The values of the highest root at the simple coroots are natural numbers. -/
theorem exists_nat_mark [FiniteDimensional ℂ g] (D : AffineDatum ι g) : ∃ m : ι → ℕ,
    (∀ i, D.mark i = m i) ∧ ∀ i, (ad ℂ g (D.gen.e i) ^ (m i + 1)) D.F = 0 := by
  have hF : D.F ≠ 0 := fun h => by simpa [h] using D.form_E_F
  choose m hm hm' using fun i => D.gen.symm.exists_nat_of_highest (ad ℂ g) hF (a := D.mark i)
    (D.f_lie_F i) (i := i) (by
      change ⁅-D.gen.h i, D.F⁆ = _
      rw [neg_lie, D.h_lie_F, neg_neg, Int.cast_smul_eq_zsmul])
  exact ⟨m, fun i => by exact_mod_cast hm i, hm'⟩

/-- The lowest root vector maps the forms of the tensor product for `y` to those for `y + θ`. -/
theorem comp_mem_tensorForms_add {m : ι → ℕ} (hm : ∀ i, D.mark i = m i)
    (hm' : ∀ i, (ad ℂ g (D.gen.e i) ^ (m i + 1)) D.F = 0) {x y : ι → ℕ} {ζ : Dual ℂ V}
    (hζ : ζ ∈ tensorForms D.gen R x y) : ζ ∘ₗ R D.F ∈ tensorForms D.gen R x (y + m) := by
  refine ⟨fun i z => ?_, fun i z => ?_⟩
  · have h := Basis.apply_apply (R := R) (D.gen.h i) D.F z
    rw [D.h_lie_F, hm, map_neg, map_zsmul] at h
    have h1 := congrArg ζ h
    rw [hζ.1, map_add, LinearMap.neg_apply, map_neg, LinearMap.smul_apply, map_zsmul] at h1
    rw [LinearMap.comp_apply, LinearMap.comp_apply, Pi.add_apply]
    push_cast
    simp only [zsmul_eq_mul, Int.cast_natCast] at h1
    linear_combination -h1
  · obtain ⟨Z, hZ⟩ := exists_mul_pow_eq (R := R) (m i) (hm' i) (y i + 1)
    rw [LinearMap.comp_apply, ← Module.End.mul_apply, Pi.add_apply,
      show y i + m i + 1 = y i + 1 + m i by ring, hZ, Module.End.mul_apply, hζ.2]

section Irreducible

variable [DecidableEq ι] [IsSimple ℂ g] [FiniteDimensional ℂ g] [FiniteDimensional ℂ V]
  {C : CartanDatum ι} (hC : C.IsSimple) (hA : ∀ i j, D.gen.A i j = C.cartan j i)
  (hcm : D.comark = C.comark)
  (hR : ∀ S : Submodule ℂ V, (∀ x, ∀ u ∈ S, R x u ∈ S) → S = ⊥ ∨ S = ⊤) {v : V} (hv : v ≠ 0)
  (he : ∀ i, R (D.gen.e i) v = 0) {a : ι → ℕ} (hw : v ∈ D.gen.weightVectors R fun i => a i)

include hC hA hcm hR hv he hw

/-- The weights of an irreducible representation have at least the opposite level of the highest
weight. -/
theorem neg_le_of_weightVectors_ne_bot {μ : ι → ℤ} (hμ : D.gen.weightVectors R μ ≠ ⊥) :
    -∑ i, (D.comark i : ℤ) * a i ≤ ∑ i, (D.comark i : ℤ) * μ i := by
  have hθ := (hC.1.isGreatest_highestRoot hC.2.1).1
  have hlev (ν : ι → ℤ) : ∑ i, (D.comark i : ℤ) * ν i = C.corootPairing C.highestRoot ν := by
    rw [C.corootPairing_highestRoot_eq_sum_comark, hcm]
  have hdom : C.IsDominant fun i => (a i : ℤ) := fun i => Int.natCast_nonneg _
  have h1 := D.gen.finrank_weightVectors hA hR hv hdom he hw μ
  obtain ⟨w, hw', -, hwx⟩ := Verlinde.AlcoveComplex.exists_reflection_det hθ
  have h2 : (C.weylCharacter fun i => (a i : ℤ)).coeff (w μ) ≠ 0 := by
    rw [C.coeff_weylCharacter_apply ⟨w, hw'⟩, ← h1]
    exact Int.natCast_ne_zero.2 fun h => hμ (Submodule.finrank_eq_zero.1 h)
  obtain ⟨β, hβ, h3⟩ := hC.1.exists_of_coeff_weylCharacter_ne_zero hdom h2
  have h4 := FurtherProofs.LevelVacua.corootPairing_highestRoot_toWeight_nonneg hC hβ
  have h5 := C.corootPairing_toWeight_self hθ
  have h6 := congrArg (fun ν : ι → ℤ => ∑ i, (D.comark i : ℤ) * ν i) ((hwx μ).symm.trans h3)
  simp only [Pi.sub_apply, Pi.smul_apply, mul_sub, smul_eq_mul,
    mul_left_comm _ (C.corootPairing _ _), Finset.sum_sub_distrib, ← Finset.mul_sum] at h6
  rw [← hlev] at h4 h5
  rw [h5, ← hlev] at h6
  linarith

/-- **The condition at the affine coroot.**  When the level of `a` is at most `x 0 + 2`, a form of
the tensor product is a fusion form if it vanishes on the image of the lowest root vector, and also
if the level of `a` is less than `x 0 + y 0 + 2`. -/
theorem mem_fusionForms_of_le {ζ : Dual ℂ V} (hζ : ζ ∈ tensorForms D.gen R x.1 y.1)
    (h : ∑ i, D.comark i * a i ≤ x.coord none + 2)
    (h' : (∀ z, ζ (R D.F z) = 0) ∨ ∑ i, D.comark i * a i < x.coord none + y.coord none + 2) :
    ζ ∈ fusionForms R x y := by
  have htop := Basis.iSup_weightVectors_eq_top hR hv hw
  refine mem_fusionForms_iff.2 ⟨hζ, (forall_apply_pow_eq_zero_iff htop
    (fun μ hμ z hz => apply_eq_zero_of_mem_weightVectors hζ hμ hz) D.h_lie_E).2 ?_⟩
  rintro _ ⟨z, hz, rfl⟩
  by_cases hz0 : z = 0
  · rw [hz0, map_zero, map_zero]
  have hlev := neg_le_of_weightVectors_ne_bot hC hA hcm hR hv he hw
    ((Submodule.ne_bot_iff _).2 ⟨z, hz, hz0⟩)
  rw [sum_comark_mul_sub_mark] at hlev
  have h1 : ((∑ i, D.comark i * a i : ℕ) : ℤ) = ∑ i, (D.comark i : ℤ) * a i := by push_cast; rfl
  rw [← h1] at hlev
  have hF := h'.resolve_right (by omega)
  have hFz : R D.F z = 0 := by
    by_contra h2
    have h3 := neg_le_of_weightVectors_ne_bot hC hA hcm hR hv he hw ((Submodule.ne_bot_iff _).2
      ⟨_, Basis.apply_mem_weightVectors (m := fun i => -D.mark i)
        (fun i => (D.h_lie_F i).trans (neg_smul _ _).symm) hz, h2⟩)
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, mul_neg, Finset.sum_neg_distrib,
      D.sum_comark_mul_mark] at h3
    rw [sum_comark_mul_sub_mark, ← h1] at h3
    omega
  have hθ : R (-⁅D.E, D.F⁆) z = ((x.coord none + 2 : ℕ) : ℂ) • z := by
    have h3 (i : ι) : R (D.comark i • D.gen.h i) z = ((D.comark i : ℤ) * ((fun j => (y.1 j : ℤ) -
        x.1 j) - (x.coord none + 1) • D.mark) i : ℤ) • z := by
      rw [map_nsmul, LinearMap.smul_apply, Basis.mem_weightVectors.1 hz i, mul_smul,
        Int.cast_smul_eq_zsmul, Nat.cast_smul_eq_nsmul]
    rw [D.E_lie_F, map_neg, map_sum, LinearMap.neg_apply, LinearMap.sum_apply,
      Finset.sum_congr rfl fun i _ => h3 i, ← Finset.sum_smul, sum_comark_mul_sub_mark,
      ← Int.cast_smul_eq_zsmul ℂ, ← neg_smul]
    refine congrArg (· • z) ?_
    rw [show y.coord none = 0 by omega]
    push_cast
    ring
  have h2 := (isSl2Triple_E_F D).symm.rep_e_pow_f R hθ (x.coord none + 1)
  rw [hFz, map_zero, zero_add] at h2
  have h3 := congrArg ζ h2
  rw [hF, map_smul, smul_eq_mul, eq_comm, mul_eq_zero] at h3
  refine h3.resolve_left ?_
  push_cast
  ring_nf
  exact_mod_cast (by omega : 2 + x.coord none ≠ 0)

/-- **The fusion forms are the forms of the tensor product** when the levels are small. -/
theorem finrank_tensorForms_le_of_lt
    (h : ∑ i, D.comark i * a i ≤ x.coord none + 2)
    (h' : ∑ i, D.comark i * a i < x.coord none + y.coord none + 2) :
    finrank ℂ (tensorForms D.gen R x.1 y.1) ≤ finrank ℂ (fusionForms R x y) :=
  Submodule.finrank_mono fun _ hζ =>
    mem_fusionForms_of_le hC hA hcm hR hv he hw hζ h (Or.inr h')

/-- **The number of fusion forms** is at least the difference of two numbers of forms of the tensor
product. -/
theorem finrank_tensorForms_le {m : ι → ℕ} (hm : ∀ i, D.mark i = m i)
    (hm' : ∀ i, (ad ℂ g (D.gen.e i) ^ (m i + 1)) D.F = 0)
    (h : ∑ i, D.comark i * a i ≤ x.coord none + 2) :
    finrank ℂ (tensorForms D.gen R x.1 y.1) ≤
      finrank ℂ (fusionForms R x y) + finrank ℂ (tensorForms D.gen R x.1 (y.1 + m)) := by
  let Φ : tensorForms D.gen R x.1 y.1 →ₗ[ℂ] tensorForms D.gen R x.1 (y.1 + m) :=
    { toFun := fun ζ => ⟨_, comp_mem_tensorForms_add hm hm' ζ.2⟩
      map_add' := fun ζ ξ => rfl
      map_smul' := fun c ζ => rfl }
  let j : LinearMap.ker Φ →ₗ[ℂ] fusionForms R x y :=
    { toFun := fun ζ => ⟨ζ.1.1, mem_fusionForms_of_le hC hA hcm hR hv he hw ζ.1.2 h
        (Or.inl fun z => LinearMap.congr_fun (congrArg Subtype.val (LinearMap.mem_ker.1 ζ.2)) z)⟩
      map_add' := fun ζ ξ => rfl
      map_smul' := fun c ζ => rfl }
  have h1 := LinearMap.finrank_le_finrank_of_injective (f := j) fun ζ ξ h =>
    Subtype.ext (Subtype.ext (show (j ζ).1 = (j ξ).1 by rw [h]))
  have h2 := Submodule.finrank_le (LinearMap.range Φ)
  have h3 := LinearMap.finrank_range_add_finrank_ker Φ
  omega

end Irreducible

end FurtherNotions.FusionRing
