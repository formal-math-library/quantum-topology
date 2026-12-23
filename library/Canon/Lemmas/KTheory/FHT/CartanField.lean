/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.KTheory.ConjugationTwisting
import Canon.Lemmas.KTheory.FHT.AlcoveMap
import Canon.Lemmas.KTheory.FHT.FixedClass
import Canon.Lemmas.Lie.CompactStrata.RotationSquare

/-!
# The field of splittings over the Cartan algebra

A twisting of a simply connected compact group acting on itself by conjugation has a field of
splitting classes over the coordinates of the maximal torus whose class at the origin is fixed by
all elements that normalise the torus.  If the loops of the simple coroots have monodromies `ℓ`,
an element acting on the coordinates by `z ↦ A z + m` then acts on the weights of the field by the
transformation of `A` followed by the translation by `∑ m x • ℓ x`.

## Main results

* `LieStrata.IsCompactFrame.exists_cartanField`: the field with its origin.
* `KTheory.CompactOperatorBundle.IsSplittingField.apply_add_intCast`: translations by the lattice.
* `LieStrata.IsCompactFrame.map_shift_cartanField`: the affine action.
-/

open LieStrata Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace KTheory.CompactOperatorBundle

variable {ι G X P K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  [Fintype ι] [DecidableEq ι] [Group G] [TopologicalSpace G] [TopologicalSpace X]
  [MulAction G X] [ContinuousSMul G X] [Nontrivial K] [TopologicalSpace P] [MulAction G P]
  {τ : CompactOperatorBundle G X K P} {a : (ι → ℝ) → G} {c : (ι → ℝ) → X}
  {Λ : (ι → ℝ) → τ.SplittingClass a}

/-- **A field along a periodic map moves by the monodromies under translation by the lattice.** -/
theorem IsSplittingField.apply_add_intCast (h : IsSplittingField c univ Λ)
    (hper : ∀ z (m : ι → ℤ), c (z + fun i => (m i : ℝ)) = c z) {ℓ : ι → ι → ℤ}
    (hm : ∀ i, HasLoopMonodromy τ a (fun s => c (Pi.single i s)) fun j => (ℓ i j : ℝ))
    (z : ι → ℝ) (m : ι → ℤ) :
    Λ (z + fun i => (m i : ℝ)) = (Λ z).shift (-∑ i, m i • ℓ i) := by
  have hex : ∀ m : ι → ℤ, ∃ δ : ι → ℤ, ∀ z,
      Λ (z + fun i => (m i : ℝ)) = (Λ z).shift δ := fun m => by
    obtain ⟨δ, hδ⟩ := h.exists_apply_eq_shift isPreconnected_univ
      (w := fun z => z + fun i => (m i : ℝ))
      (continuous_id.add continuous_const).continuousOn (mapsTo_univ _ _) fun z _ => hper z m
    exact ⟨δ, fun z => hδ z trivial⟩
  choose δ hδ using hex
  have hadd : ∀ m m', δ (m + m') = δ m + δ m' := fun m m' => (Λ 0).shift_injective <| by
    show (Λ 0).shift (δ (m + m')) = (Λ 0).shift (δ m + δ m')
    rw [← hδ, ← SplittingClass.shift_shift, ← hδ m', ← hδ m]
    exact congrArg Λ (funext fun i => by simp [add_comm (m i : ℝ)])
  have hone : ∀ i, δ (Pi.single i 1) = -ℓ i := fun i => (Λ 0).shift_injective <| by
    show (Λ 0).shift (δ (Pi.single i 1)) = (Λ 0).shift (-ℓ i)
    rw [← hδ]
    have hs : (fun j => ((Pi.single i (1 : ℤ) : ι → ℤ) j : ℝ)) = Pi.single i (1 : ℝ) :=
      funext fun j => by rcases eq_or_ne j i with rfl | hj <;> simp [*]
    have h1 := h.apply_eq_shift_of_hasLoopMonodromy (σ := fun s => Pi.single i s)
      (continuous_single (A := fun _ : ι => ℝ) i).continuousOn (mapsTo_univ _ _) (fun t _ => rfl)
      (by
        rw [Pi.single_zero, ← hs, ← zero_add (fun j => ((Pi.single i (1 : ℤ) : ι → ℤ) j : ℝ)),
          hper]) (hm i)
    rw [zero_add, hs, h1, Pi.single_zero]
  let f : (ι → ℤ) →+ (ι → ℤ) := AddMonoidHom.mk' δ hadd
  rw [hδ]
  refine congrArg (SplittingClass.shift · (Λ z)) ?_
  conv_lhs => rw [show δ m = f m from rfl, pi_eq_sum_univ' m, map_sum]
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_zsmul, show f (Pi.single i 1) = -ℓ i from hone i, smul_neg]

end KTheory.CompactOperatorBundle

namespace LieStrata.IsCompactFrame

open KTheory CompactOperatorBundle NormedSpace

variable {ι L : Type*} [Fintype ι] [DecidableEq ι] [LieRing L] [LieAlgebra ℂ L]
  [LieAlgebra.IsKilling ℂ L] [FiniteDimensional ℂ L] {H : LieSubalgebra ℂ L}
  {n : Type*} [Fintype n] [DecidableEq n] {G : Subgroup (Matrix.unitaryGroup n ℂ)}
  {φ : L →ₗ[ℂ] Matrix n n ℂ} {b : LieAlgebra.Basis ι H} {θ : L →ₛₗ[starRingEnd ℂ] L}
  (hF : IsCompactFrame (matrixSubmonoid G) φ b θ)

include hF

omit [DecidableEq ι] [LieAlgebra.IsKilling ℂ L] [FiniteDimensional ℂ L] in
/-- The torus elements form a representation. -/
theorem torusElement_add (x y : ι → ℝ) :
    hF.torusElement (x + y) = hF.torusElement x * hF.torusElement y :=
  toMatrix_injective <| by
    show _ = toMatrix G (hF.torusElement x) * toMatrix G (hF.torusElement y)
    rw [hF.toMatrix_torusElement, hF.toMatrix_torusElement, hF.toMatrix_torusElement,
      hF.torusPoint_add]

omit [DecidableEq ι] in
/-- The lattice gives the identity. -/
theorem torusElement_intCast (m : ι → ℤ) : hF.torusElement (fun i => (m i : ℝ)) = 1 :=
  toMatrix_injective <| by
    rw [hF.toMatrix_torusElement, (hF.torusPoint_eq_one_iff _).2 fun i => ⟨m i, rfl⟩]
    rfl

omit [DecidableEq ι] [LieAlgebra.IsKilling ℂ L] [FiniteDimensional ℂ L] in
/-- An element moves the torus elements by its automorphism of the coordinates. -/
theorem torusElement_apply_eq {g : G} {A : (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ)}
    (hgA : ∀ x, toMatrix G g * torusDir b φ x * (toMatrix G g).adjugate = torusDir b φ (A x))
    (y : ι → ℝ) : hF.torusElement (A y) = g * hF.torusElement y * g⁻¹ :=
  toMatrix_injective <| by
    show _ = toMatrix G g * toMatrix G (hF.torusElement y) * toMatrix G g⁻¹
    rw [hF.toMatrix_torusElement, hF.toMatrix_torusElement, ← hF.adjugate_toMatrix,
      hF.conj_torusPoint (toMatrix_mem_matrixSubmonoid g) hgA]

/-- An automorphism of the normaliser group maps the lattice to itself. -/
theorem exists_symm_intCast {A : (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ)} (hA : A ∈ hF.torusNormalizer)
    (m : ι → ℤ) : ∃ m' : ι → ℤ, A.symm (fun i => (m i : ℝ)) = fun i => (m' i : ℝ) := by
  have h := hF.alcoveSystem.apply_integral A⁻¹ (inv_mem hA) (fun i => (m i : ℝ))
    fun i => ⟨m i, rfl⟩
  choose m' hm' using h
  exact ⟨m', funext hm'⟩

/-- Two elements with one automorphism of the coordinates differ by the torus. -/
theorem exists_eq_mul_torusElement {g g' : G} {A : (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ)}
    (h : ∀ x, toMatrix G g * torusDir b φ x * (toMatrix G g).adjugate = torusDir b φ (A x))
    (h' : ∀ x, toMatrix G g' * torusDir b φ x * (toMatrix G g').adjugate = torusDir b φ (A x)) :
    ∃ v, g = g' * hF.torusElement v := by
  obtain ⟨u, hu⟩ := hF.alcoveSystem.exists_simple_eq fun _ => 1
  have hreg : ∀ β ∈ rootForms b, β u ≠ 0 := fun β hβ =>
    hF.alcoveSystem.apply_ne_zero_of_pos (fun i => by rw [hu]; norm_num) hβ
  have hu' : Commute (toMatrix G (g'⁻¹ * g)) (torusDir b φ u) := by
    refine (hF.conj_eq_iff (toMatrix_mem_matrixSubmonoid _)).1 ?_
    show toMatrix G g'⁻¹ * toMatrix G g * torusDir b φ u *
      (toMatrix G g'⁻¹ * toMatrix G g).adjugate = _
    rw [Matrix.adjugate_mul_distrib, show toMatrix G g'⁻¹ * toMatrix G g * torusDir b φ u *
        ((toMatrix G g).adjugate * (toMatrix G g'⁻¹).adjugate) = toMatrix G g'⁻¹ *
        (toMatrix G g * torusDir b φ u * (toMatrix G g).adjugate) *
          (toMatrix G g'⁻¹).adjugate by simp only [mul_assoc],
      h, ← h', ← hF.adjugate_toMatrix g']
    have hm := hF.adjugate_mul (toMatrix_mem_matrixSubmonoid g')
    rw [← mul_assoc, ← mul_assoc, hm, one_mul, mul_assoc, ← Matrix.adjugate_mul_distrib, hm,
      Matrix.adjugate_one, mul_one]
  obtain ⟨v, hv⟩ := hF.exists_torusPoint_of_commute (toMatrix_mem_matrixSubmonoid _) hreg hu'
  refine ⟨v, ?_⟩
  rw [toMatrix_injective ((hF.toMatrix_torusElement v).trans hv.symm), mul_inv_cancel_left]

variable {K P : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  [Nontrivial K] [TopologicalSpace P] [MulAction G P]
  (τ : CompactOperatorBundle G (Conjugation G) K P)

/-- **The field over the Cartan algebra**, whose class at the origin every normalising element
fixes. -/
theorem exists_cartanField :
    ∃ Λ : (ι → ℝ) → τ.SplittingClass hF.torusElement,
      IsSplittingField (fun z => Conjugation.mk (hF.torusElement z)) univ Λ ∧
      ∀ (g : G) (A : (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ))
        (hg : ∀ y, hF.torusElement (A y) = g * hF.torusElement y * g⁻¹)
        (hA : ∀ m : ι → ℤ, ∃ m' : ι → ℤ, A.symm (fun i => (m i : ℝ)) = fun i => (m' i : ℝ)),
        (∀ x, toMatrix G g * torusDir b φ x * (toMatrix G g).adjugate = torusDir b φ (A x)) →
          (Λ 0).map g A hg hA = Λ 0 := by
  classical
  let +nondep : NormedAlgebra ℚ (Matrix n n ℂ) := .restrictScalars ℚ ℝ _
  let S := hF.alcoveSystem
  have : Fintype hF.torusNormalizer := S.finite_weyl.fintype
  have hc : Continuous fun z => Conjugation.mk (hF.torusElement z) := hF.continuous_torusElement
  have hfix : ∀ z y, hF.torusElement y • Conjugation.mk (hF.torusElement z) =
      Conjugation.mk (hF.torusElement z) := fun z y => by
    show Conjugation.mk (hF.torusElement y * hF.torusElement z * (hF.torusElement y)⁻¹) = _
    rw [← hF.torusElement_add, add_comm, hF.torusElement_add, mul_inv_cancel_right]
  have hone : hF.torusElement 0 = 1 := by
    simpa [show (fun _ : ι => (0 : ℝ)) = 0 from rfl] using hF.torusElement_intCast 0
  -- elements for the automorphisms, rotations for the simple reflections
  let R : ι → ((ι → ℝ) ≃ₗ[ℝ] (ι → ℝ)) := fun i =>
    Module.reflection (S.apply_coroot _ (S.simple_mem i))
  have hR : ∀ i y, R i y = y - rootForm b (Pi.single i 1) y • Pi.single i 1 := fun i y => by
    rw [Module.reflection_apply, S.coroot_simple i]
    rfl
  let r : ι → hF.torusNormalizer := fun i => ⟨R i, S.reflection_mem _ (S.simple_mem i)⟩
  let α : ι → ι → ℤ := fun i j => ∑ k, (Pi.single i (1 : ℤ) : ι → ℤ) k * b.A k j
  have hα : ∀ i, α i i = 2 := fun i => by
    simp [α, Pi.single_apply, b.A_diag_eq_two_of_field]
  have hrα : ∀ i y, R i y = y - weightForm (α i) y • Pi.single i 1 := hR
  have hrinj : Function.Injective r := fun i i' hii => by
    by_contra hne
    have h1 := congrFun (LinearEquiv.congr_fun (congrArg Subtype.val hii) (Pi.single i 1)) i
    rw [show ((r i : hF.torusNormalizer) : (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ)) = R i from rfl,
      show ((r i' : hF.torusNormalizer) : (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ)) = R i' from rfl, hrα, hrα] at h1
    simp [weightForm_apply, Pi.single_apply, hα, hne] at h1
  have hrot : ∀ i, ∃ g : G, toMatrix G g =
      exp (Real.pi • φ ((Complex.I / 2) • (b.e i + -θ (b.e i)))) := fun i =>
    exists_toMatrix_eq (hF.exp_rotation_mem (b.e i))
  choose ρ hρ using hrot
  have hρA : ∀ i x, toMatrix G (ρ i) * torusDir b φ x * (toMatrix G (ρ i)).adjugate =
      torusDir b φ (R i x) := fun i x => by
    rw [hR, hρ, ← hF.rotation_torusDir (b.e_mem_weightSpace i) (hF.isSl2Triple_simple i) x,
      neg_smul]
    congr 1
    exact left_inv_eq_right_inv (hF.adjugate_mul (hF.exp_rotation_mem _)) (exp_mul_exp_neg _)
  have hany : ∀ ω : hF.torusNormalizer, ∃ g : G, ∀ x,
      toMatrix G g * torusDir b φ x * (toMatrix G g).adjugate = torusDir b φ (ω.1 x) := fun ω => by
    obtain ⟨M, hM, hMA⟩ := ω.2
    obtain ⟨g, rfl⟩ := exists_toMatrix_eq hM
    exact ⟨g, hMA⟩
  choose γ₀ hγ₀ using hany
  let γ : hF.torusNormalizer → G := Function.extend r ρ γ₀
  have hγr : ∀ i, γ (r i) = ρ i := hrinj.extend_apply _ _
  have hγA : ∀ ω x, toMatrix G (γ ω) * torusDir b φ x * (toMatrix G (γ ω)).adjugate =
      torusDir b φ (ω.1 x) := fun ω => by
    by_cases h : ∃ i, r i = ω
    · obtain ⟨i, rfl⟩ := h
      rw [hγr]
      exact hρA i
    · rw [show γ ω = γ₀ ω from Function.extend_apply' _ _ _ h]
      exact hγ₀ ω
  have hmul : ∀ ω ω', ∃ v, γ (ω * ω') = γ ω * γ ω' * hF.torusElement v := fun ω ω' =>
    hF.exists_eq_mul_torusElement (hγA _) fun x => by
      show toMatrix G (γ ω) * toMatrix G (γ ω') * torusDir b φ x *
        (toMatrix G (γ ω) * toMatrix G (γ ω')).adjugate = _
      rw [Matrix.adjugate_mul_distrib, show toMatrix G (γ ω) * toMatrix G (γ ω') *
          torusDir b φ x * ((toMatrix G (γ ω')).adjugate * (toMatrix G (γ ω)).adjugate) =
          toMatrix G (γ ω) * (toMatrix G (γ ω') * torusDir b φ x * (toMatrix G (γ ω')).adjugate) *
            (toMatrix G (γ ω)).adjugate by simp only [mul_assoc], hγA ω', hγA ω]
      rfl
  have hsq : ∀ i, γ (r i) * γ (r i) = hF.torusElement (Pi.single i (1 / 2)) := fun i =>
    toMatrix_injective <| by
      rw [hγr, hF.toMatrix_torusElement]
      show toMatrix G (ρ i) * toMatrix G (ρ i) = _
      rw [hρ, hF.rotation_mul_self (b.e_mem_weightSpace i) (hF.isSl2Triple_simple i)]
      congr 1
      rw [← Pi.single_smul, smul_eq_mul, mul_one, one_div]
  obtain ⟨C, hC⟩ := τ.exists_splittingClass hF.continuous_torusElement hF.torusElement_add
    hF.torusElement_intCast (hfix 0)
  obtain ⟨C', hC', hCfix⟩ := SplittingClass.exists_forall_map_eq hF.torusElement_add
    hF.torusNormalizer.subtype (fun ω => hF.torusElement_apply_eq (hγA ω))
    (fun ω => hF.exists_symm_intCast ω.2) hmul hα (r := r) hrα hsq
    (fun ω => by rw [hone]; exact Conjugation.smul_one_mk _) hC
  obtain ⟨Λ, hΛ, hΛ₀⟩ := exists_isSplittingField hF.continuous_torusElement hF.torusElement_add
    hF.torusElement_intCast hc hfix hC'
  refine ⟨Λ, hΛ, fun g A hg hA hgA => ?_⟩
  have hmem : A ∈ hF.torusNormalizer := ⟨_, toMatrix_mem_matrixSubmonoid g, hgA⟩
  obtain ⟨v, rfl⟩ := hF.exists_eq_mul_torusElement hgA (hγA ⟨A, hmem⟩)
  rw [hΛ₀, SplittingClass.map_mul_torus (hg := hF.torusElement_apply_eq (hγA ⟨A, hmem⟩)) v
    hF.torusElement_add]
  exact hCfix ⟨A, hmem⟩

/-- **The affine action on the weights of the field over the Cartan algebra.** -/
theorem map_shift_cartanField {Λ : (ι → ℝ) → τ.SplittingClass hF.torusElement}
    (hΛ : IsSplittingField (fun z => Conjugation.mk (hF.torusElement z)) univ Λ) {ℓ : ι → ι → ℤ}
    (hℓ : ∀ i, HasLoopMonodromy τ hF.torusElement
      (fun s => Conjugation.mk (hF.torusElement (Pi.single i s))) fun j => (ℓ i j : ℝ))
    {g : G} {A : (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ)}
    {hg : ∀ y, hF.torusElement (A y) = g * hF.torusElement y * g⁻¹}
    {hA : ∀ m : ι → ℤ, ∃ m' : ι → ℤ, A.symm (fun i => (m i : ℝ)) = fun i => (m' i : ℝ)}
    (h0 : (Λ 0).map g A hg hA = Λ 0) (m : ι → ℤ) (z : ι → ℝ) {μ μ' : ι → ℤ}
    (hμ : ∀ y, weightForm μ' (A y) = weightForm μ y) :
    ((Λ z).shift μ).map g A hg hA =
      (Λ (A z + fun i => (m i : ℝ))).shift (μ' + ∑ i, m i • ℓ i) := by
  have hper : ∀ z (m : ι → ℤ), Conjugation.mk (hF.torusElement (z + fun i => (m i : ℝ))) =
      Conjugation.mk (hF.torusElement z) := fun z m => by
    rw [hF.torusElement_add, hF.torusElement_intCast, mul_one]
  obtain ⟨f₀, hf⟩ := hΛ.exists_map_eq_shift (hg := hg) (hA := hA) isPreconnected_univ
    (w := fun z => A z + fun i => (m i : ℝ))
    ((A.toLinearMap.continuous_of_finiteDimensional.add continuous_const).continuousOn)
    (mapsTo_univ _ _) fun z _ => by
      rw [hper, hg]
      rfl
  have h1 := hf 0 trivial 0 0 (fun y => by simp [weightForm_apply])
  rw [SplittingClass.shift_zero, h0, zero_add, map_zero, hΛ.apply_add_intCast hper hℓ 0 m,
    SplittingClass.shift_shift] at h1
  have h2 : f₀ + -∑ i, m i • ℓ i = 0 :=
    (Λ 0).shift_injective (h1.symm.trans (SplittingClass.shift_zero _).symm)
  rw [hf z trivial μ μ' hμ, ← sub_eq_zero.1 ((sub_eq_add_neg f₀ _).trans h2)]

end LieStrata.IsCompactFrame
