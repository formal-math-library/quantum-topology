import Canon.Bridge.Proofs.Export.FiniteType.StandardForm
import Canon.Lemmas.Links2.Proofs.QuantumGroup.Datum
import Canon.Lemmas.FurtherProofs.CompactFactors.NormalizedForm
import Canon.Lie.NormalisedInvariantForm

/-!
# The Casimir tensor of a simple Lie algebra

The proofs state the Casimir tensor of the Knizhnik–Zamolodchikov equations for the Lie algebra with
the generators and relations of a Cartan datum, the official notion for a simple Lie algebra with
Chevalley generators. If the datum has the Cartan matrix of the simple Lie algebra, the two Lie
algebras are isomorphic, generator to generator, and the isomorphism carries the standard Casimir
tensors of the proofs to the official one. This holds for relatively prime symmetrizers `d i`, as
the official notion has them. If the symmetrizers of the datum are `c` times relatively prime
integers, its standard Casimir tensor is `c` times the official one.

## Main results

* `Published2.Links.StandardCasimir.isStandardCasimir_iff`: relatively prime symmetrizers.
* `Published2.Links.StandardCasimir.isStandardCasimir_smul_iff`: any symmetrizers.
-/

open scoped TensorProduct
open LieAlgebra Bridge.SimpleLie
open Canon.FiniteType (IsCasimirTensor IsStandardCasimir)

noncomputable section

namespace Published2.Links.StandardCasimir

variable {ι : Type} [Fintype ι] [DecidableEq ι] {g : Type*} [LieRing g] [LieAlgebra ℂ g]
  [FiniteDimensional ℂ g] {H : LieSubalgebra ℂ g} {b : LieAlgebra.Basis ι H}
  {D : Canon.CartanDatum ι}

/-- The Lie algebra of the proofs for the Cartan matrix of a simple Lie algebra is this simple Lie
algebra. -/
def lieEquiv [IsSimple ℂ g] (hD : ∀ i j, D.a i j = b.A j i) : D.lieAlgebra ℂ ≃ₗ⁅ℂ⁆ g :=
  LieEquiv.ofBijective (serreHom (C := QuantumGroup.cartanDatum D) (Equiv.refl ι) hD)
    (Export.StandardForm.serreHom_bijective hD (isFiniteType b hD) _)

/-- The isomorphism keeps the Chevalley generators. -/
theorem lieEquiv_gen [IsSimple ℂ g] (hD : ∀ i j, D.a i j = b.A j i) (i : ι) :
    lieEquiv hD (D.lieH ℂ i) = b.h i ∧ lieEquiv hD (D.lieE ℂ i) = b.e i ∧
      lieEquiv hD (D.lieF ℂ i) = b.f i :=
  serreHom_gen (C := QuantumGroup.cartanDatum D) (Equiv.refl ι) hD i

/-- A form with a Casimir tensor is nondegenerate, and this tensor is the official one. -/
theorem isCasimirTensor_iff {B : LinearMap.BilinForm ℂ g} (hs : B.IsSymm) (u : g ⊗[ℂ] g) :
    IsCasimirTensor B u ↔ B.Nondegenerate ∧ u = casimirTensor B := by
  have key : ∀ (v : g ⊗[ℂ] g) (z : g), TensorProduct.lid ℂ g
      (LinearMap.rTensor g (B.flip z) (TensorProduct.comm ℂ g g v)) =
        TensorProduct.rid ℂ g (LinearMap.lTensor g (LinearMap.flip B z) v) := fun v z => by
    induction v using TensorProduct.induction_on with
    | zero => simp
    | tmul x y => simp
    | add x y hx hy => simp only [map_add, hx, hy]
  constructor
  · intro h
    have h0 : ∀ y, (∀ x, B x y = 0) → y = 0 := fun y hy => by
      have hf : LinearMap.flip B y = 0 := LinearMap.ext hy
      rw [← h y, hf, LinearMap.lTensor_zero, LinearMap.zero_apply, map_zero]
    have hnd : B.Nondegenerate := ⟨fun x hx => h0 x fun y => (hs.eq y x).trans (hx y), h0⟩
    refine ⟨hnd, ?_⟩
    have hb := bijective_of_nondegenerate hnd
    have hc : TensorProduct.comm ℂ g g u = casimirTensor B :=
      tensor_ext_of_lid_rTensor_flip B hb fun z => by
        rw [lid_rTensor_flip_casimirTensor B hb, key]
        exact h z
    rw [← comm_casimirTensor_of_isSymm B hs, ← hc]
    exact (TensorProduct.comm_comm ℂ g g u).symm
  · rintro ⟨hnd, rfl⟩ z
    rw [← key, comm_casimirTensor_of_isSymm B hs]
    exact lid_rTensor_flip_casimirTensor B (bijective_of_nondegenerate hnd) z

omit [FiniteDimensional ℂ g] in
/-- An isomorphism carries the Casimir tensor of a form that is pulled back to that of the form. -/
theorem isCasimirTensor_compl₁₂_iff {g' : Type*} [AddCommGroup g'] [Module ℂ g'] (φ : g' ≃ₗ[ℂ] g)
    (B : g →ₗ[ℂ] g →ₗ[ℂ] ℂ) (s : g' ⊗[ℂ] g') :
    IsCasimirTensor (B.compl₁₂ φ.toLinearMap φ.toLinearMap) s ↔
      IsCasimirTensor B (TensorProduct.map φ.toLinearMap φ.toLinearMap s) := by
  have key : ∀ (u : g' ⊗[ℂ] g') (z : g'), TensorProduct.rid ℂ g (LinearMap.lTensor g (B.flip (φ z))
      (TensorProduct.map φ.toLinearMap φ.toLinearMap u)) = φ (TensorProduct.rid ℂ g'
        (LinearMap.lTensor g' ((B.compl₁₂ φ.toLinearMap φ.toLinearMap).flip z) u)) := fun u z => by
    induction u using TensorProduct.induction_on with
    | zero => simp
    | tmul x y => simp
    | add x y hx hy => simp only [map_add, hx, hy]
  constructor
  · intro h y
    obtain ⟨z, rfl⟩ := φ.surjective y
    rw [key, h z]
  · intro h z
    refine φ.injective ?_
    rw [← key, h]

variable [IsSimple ℂ g]

/-- A standard Casimir tensor of the proofs is the Casimir tensor of an invariant form on the simple
Lie algebra. -/
theorem isStandardCasimir_iff_exists (hD : ∀ i j, D.a i j = b.A j i)
    (s : D.lieAlgebra ℂ ⊗[ℂ] D.lieAlgebra ℂ) : IsStandardCasimir D s ↔
      ∃ B : LinearMap.BilinForm ℂ g, B.IsSymm ∧ B.Nondegenerate ∧
        (∀ x y z, B ⁅x, y⁆ z = B x ⁅y, z⁆) ∧ (∀ i, (D.d i : ℂ) * B (b.e i) (b.f i) = 1) ∧
          TensorProduct.map (lieEquiv hD).toLinearEquiv.toLinearMap
            (lieEquiv hD).toLinearEquiv.toLinearMap s = casimirTensor B := by
  let φ := (lieEquiv hD).toLinearEquiv
  have hφ : ∀ x y, φ ⁅x, y⁆ = ⁅φ x, φ y⁆ := (lieEquiv hD).map_lie
  constructor
  · rintro ⟨B', hs, hi, hd, hc⟩
    let B : LinearMap.BilinForm ℂ g := B'.compl₁₂ φ.symm.toLinearMap φ.symm.toLinearMap
    have hB : ∀ x y, B (φ x) (φ y) = B' x y := fun x y => by
      simp [B]
    have hB' : B.compl₁₂ φ.toLinearMap φ.toLinearMap = B' := LinearMap.ext₂ hB
    have hsymm : B.IsSymm := ⟨fun x y => hs _ _⟩
    rw [← hB', isCasimirTensor_compl₁₂_iff, isCasimirTensor_iff hsymm] at hc
    refine ⟨B, hsymm, hc.1, fun x y z => ?_, fun i => ?_, hc.2⟩
    · obtain ⟨x, rfl⟩ := φ.surjective x
      obtain ⟨y, rfl⟩ := φ.surjective y
      obtain ⟨z, rfl⟩ := φ.surjective z
      rw [← hφ, ← hφ, hB, hB, hi]
    · rw [← (lieEquiv_gen hD i).2.1, ← (lieEquiv_gen hD i).2.2]
      exact (congrArg _ (hB _ _)).trans (hd i)
  · rintro ⟨B, hs, hnd, hi, hd, hc⟩
    refine ⟨B.compl₁₂ φ.toLinearMap φ.toLinearMap, fun x y => hs.eq _ _, fun x y z => ?_,
      fun i => ?_, ?_⟩
    · exact (congrArg (B · (φ z)) (hφ x y)).trans
        ((hi _ _ _).trans (congrArg (B (φ x)) (hφ y z).symm))
    · have h := hd i
      rw [← (lieEquiv_gen hD i).2.1, ← (lieEquiv_gen hD i).2.2] at h
      exact h
    · rw [isCasimirTensor_compl₁₂_iff, isCasimirTensor_iff hs]
      exact ⟨hnd, hc⟩

omit [IsSimple ℂ g] in
/-- A multiple of a nondegenerate invariant symmetric form is one. -/
theorem smul_form {B : LinearMap.BilinForm ℂ g} (hs : B.IsSymm) (hnd : B.Nondegenerate)
    (hi : ∀ x y z, B ⁅x, y⁆ z = B x ⁅y, z⁆) {c : ℂ} (hc : c ≠ 0) :
    (c • B).IsSymm ∧ (c • B).Nondegenerate ∧ (∀ x y z, (c • B) ⁅x, y⁆ z = (c • B) x ⁅y, z⁆) ∧
      casimirTensor (c • B) = c⁻¹ • casimirTensor B :=
  ⟨⟨fun x y => congrArg (c * ·) (hs.eq x y)⟩,
    ⟨fun x hx => hnd.1 x fun y => (mul_eq_zero.1 (hx y)).resolve_left hc,
      fun y hy => hnd.2 y fun x => (mul_eq_zero.1 (hy x)).resolve_left hc⟩,
    fun x y z => congrArg (c * ·) (hi x y z),
    casimirTensor_smul_of_ne_zero (bijective_of_nondegenerate hnd) hc⟩

omit [DecidableEq ι] in
/-- Relatively prime positive integers that symmetrize the Cartan matrix of a simple Lie algebra are
determined by it. -/
theorem symmetrizer_eq {c : ℕ} {d d' : ι → ℕ+} (hD : ∀ i j, D.a i j = b.A j i)
    (hc : ∀ i, D.d i = c * d i) (hd : ∀ m : ℕ, (∀ i, m ∣ d i) → m = 1)
    (hd' : ∀ m : ℕ, (∀ i, m ∣ d' i) → m = 1) {B : LinearMap.BilinForm ℂ g}
    (hB : ∀ x y z, B ⁅x, y⁆ z = B x ⁅y, z⁆)
    (hBd : ∀ i, (d' i : ℂ) * B (b.e i) (b.f i) = 1) : d' = d := by
  obtain ⟨B₀, -, hB₀, -, hB₀d⟩ := Export.StandardForm.exists_form
    (C := QuantumGroup.cartanDatum D) hD (isFiniteType b hD)
  obtain ⟨β, rfl⟩ := FurtherProofs.CompactFactors.exists_eq_smul_killingForm
    ((B.lieInvariant_iff_forall_apply_lie).2 hB)
  obtain ⟨β₀, rfl⟩ := FurtherProofs.CompactFactors.exists_eq_smul_killingForm hB₀
  refine PNat.eq_of_forall_mul_eq_mul d' d hd' hd fun i j => ?_
  have h : ∀ i, (c : ℂ) * (d i : ℕ) * (β₀ * killingForm ℂ g (b.e i) (b.f i)) = 1 := fun i => by
    have := hB₀d i
    rw [QuantumGroup.d_cartanDatum, hc] at this
    push_cast at this
    simpa using this
  have h' : ∀ i, ((d' i : ℕ) : ℂ) * (β * killingForm ℂ g (b.e i) (b.f i)) = 1 := fun i => by
    simpa using hBd i
  set κ := fun i => killingForm ℂ g (b.e i) (b.f i)
  have e : (((d' i : ℕ) : ℂ) * (d j : ℕ) - (d' j : ℕ) * (d i : ℕ)) *
      (c * (β * κ i) * (β₀ * κ j)) = 0 := by
    linear_combination (c * (d j : ℕ) * (β₀ * κ j)) * h' i + h j -
      (c * (d i : ℕ) * (β₀ * κ i)) * h' j - h i
  have h0 : (c : ℂ) * (β * κ i) * (β₀ * κ j) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (left_ne_zero_of_mul (left_ne_zero_of_mul_eq_one (h i)))
      (right_ne_zero_of_mul_eq_one (h' i))) (right_ne_zero_of_mul_eq_one (h j))
  exact_mod_cast sub_eq_zero.1 ((mul_eq_zero.1 e).resolve_right h0)

/-- Let the Cartan datum have the Cartan matrix of the simple Lie algebra, and let its symmetrizers
be `c` times the relatively prime integers `d i`. Then `c t` is a standard Casimir tensor of the
proofs exactly if `t` is the official Casimir tensor of the simple Lie algebra. -/
theorem isStandardCasimir_smul_iff {c : ℕ} {d : ι → ℕ+} (hD : ∀ i j, D.a i j = b.A j i)
    (hc : ∀ i, D.d i = c * d i) (hd : ∀ m : ℕ, (∀ i, m ∣ d i) → m = 1)
    (t : D.lieAlgebra ℂ ⊗[ℂ] D.lieAlgebra ℂ) :
    IsStandardCasimir D ((c : ℂ) • t) ↔ ∃ B : LinearMap.BilinForm ℂ g,
      b.IsNormalisedFormAndCasimir B (TensorProduct.map (lieEquiv hD).toLinearEquiv.toLinearMap
        (lieEquiv hD).toLinearEquiv.toLinearMap t) := by
  have := IsSimple.nontrivial ℂ g
  have hc0 : (c : ℂ) ≠ 0 := fun h => by
    obtain ⟨i⟩ : Nonempty ι := by
      by_contra hι
      rw [not_nonempty_iff] at hι
      exact zero_ne_one (hd 0 fun i => isEmptyElim i)
    have := D.d_pos i
    rw [hc, Nat.cast_eq_zero.1 h, zero_mul] at this
    exact lt_irrefl _ this
  have hd0 : ∀ i, (D.d i : ℂ) = c * d i := fun i => by rw [hc]; push_cast; rfl
  rw [isStandardCasimir_iff_exists hD]
  constructor
  · rintro ⟨B, hs, hnd, hi, hBd, ht⟩
    obtain ⟨hs', hnd', hi', hcas⟩ := smul_form hs hnd hi hc0
    refine ⟨_, hs', hnd', hi', ⟨d, hd, fun i j => ?_, fun i => ?_⟩, ?_⟩
    · have h := D.symmetrizable i j
      rw [hc, hc, hD, hD] at h
      push_cast at h
      have hc' : (c : ℤ) ≠ 0 := by exact_mod_cast hc0
      exact mul_left_cancel₀ hc' (by linear_combination h)
    · have h := hBd i
      rw [hd0] at h
      rw [LinearMap.smul_apply, LinearMap.smul_apply, smul_eq_mul]
      linear_combination h
    · rw [hcas, ← ht, map_smul, smul_smul, inv_mul_cancel₀ hc0, one_smul]
  · rintro ⟨B, hs, hnd, hi, ⟨d', hd', hsym, hBd⟩, ht⟩
    obtain rfl := symmetrizer_eq hD hc hd hd' hi hBd
    obtain ⟨hs', hnd', hi', hcas⟩ := smul_form hs hnd hi (inv_ne_zero hc0)
    refine ⟨_, hs', hnd', hi', fun i => ?_, ?_⟩
    · rw [hd0, LinearMap.smul_apply, LinearMap.smul_apply, smul_eq_mul, mul_mul_mul_comm,
        mul_comm (c : ℂ), inv_mul_cancel₀ hc0]
      linear_combination hBd i
    · rw [hcas, ← ht, map_smul, inv_inv]

/-- **The standard Casimir tensor of the proofs is the official Casimir tensor.** Let the Cartan
datum have the Cartan matrix of the simple Lie algebra and relatively prime symmetrizers. Then `t`
is a standard Casimir tensor exactly if its image is the Casimir tensor of the normalised invariant
form of the simple Lie algebra. -/
theorem isStandardCasimir_iff (hD : ∀ i j, D.a i j = b.A j i)
    (hd : ∀ m : ℕ, (∀ i, m ∣ D.d i) → m = 1) (t : D.lieAlgebra ℂ ⊗[ℂ] D.lieAlgebra ℂ) :
    IsStandardCasimir D t ↔ ∃ B : LinearMap.BilinForm ℂ g,
      b.IsNormalisedFormAndCasimir B (TensorProduct.map (lieEquiv hD).toLinearEquiv.toLinearMap
        (lieEquiv hD).toLinearEquiv.toLinearMap t) := by
  simpa using isStandardCasimir_smul_iff (c := 1) (d := fun i => ⟨D.d i, D.d_pos i⟩) hD
    (fun i => (one_mul _).symm) hd t

end Published2.Links.StandardCasimir
