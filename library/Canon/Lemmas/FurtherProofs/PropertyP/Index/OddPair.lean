/-
Functions on closed three-manifolds which are odd under one element of a Klein four-group and even
under another one.
-/
import Canon.Lemmas.Manifold.DenseComplImage
import Canon.Lemmas.FurtherProofs.PropertyP.Index.TwistedFlow
import Mathlib.GroupTheory.SpecificGroups.KleinFour

/-!
# Odd functions

If a Klein four-group acts freely on a closed three-manifold, there are functions with values in the
unit quaternions which are odd under one of its elements and even under another one.

## Main results

* `Manifold.exists_linearMap_ne_zero`: maps without zeros have linear images without zeros in every
  vector space of a dimension above that of the manifold.
* `FurtherProofs.PropertyP.IsTwist.exists_isOddPair`: odd functions.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold Module

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [SecondCountableTopology M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {W : Type*} [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W] {F : M → V}

private theorem exists_submodule_notMem [Nonempty M] (hF : ContMDiff I 𝓘(ℝ, V) 1 F)
    (h0 : ∀ x, F x ≠ 0) : ∀ k, k + finrank ℝ E < finrank ℝ V →
      ∃ K : Submodule ℝ V, finrank ℝ K = k ∧ ∀ x, F x ∉ K
  | 0, _ => ⟨⊥, finrank_bot ℝ V, fun x hx => h0 x ((Submodule.mem_bot ℝ).1 hx)⟩
  | k + 1, hk => by
    obtain ⟨K, hK, hFK⟩ := exists_submodule_notMem hF h0 k (by omega)
    have h1 : ContMDiff (𝓘(ℝ, K × ℝ).prod I) 𝓘(ℝ, V) 1
        fun p : (K × ℝ) × M => (p.1.1 : V) + p.1.2 • F p.2 :=
      ((K.subtypeL.contDiff.comp contDiff_fst).contMDiff.comp contMDiff_fst).add
        ((contDiff_snd.contMDiff.comp contMDiff_fst).smul (hF.comp contMDiff_snd))
    obtain ⟨v, hv⟩ := (dense_compl_image_of_contMDiffOn isOpen_univ h1.contMDiffOn (by
      simp only [finrank_prod, finrank_self, hK]
      omega)).nonempty
    have hvK : v ∉ K := fun h =>
      hv ⟨((⟨v, h⟩, 0), Classical.arbitrary M), mem_univ _, by simp⟩
    refine ⟨K ⊔ Submodule.span ℝ {v}, (Submodule.finrank_sup_span_singleton hvK).trans (by rw [hK]),
      fun x hx => ?_⟩
    obtain ⟨u, hu, w, hw, huw⟩ := Submodule.mem_sup.1 hx
    obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 hw
    have ht : t ≠ 0 := by
      rintro rfl
      rw [zero_smul, add_zero] at huw
      exact hFK x (huw ▸ hu)
    refine hv ⟨((-t⁻¹ • ⟨u, hu⟩, t⁻¹), x), mem_univ _, ?_⟩
    simp only [Submodule.coe_smul, ← huw, smul_add, smul_smul, inv_mul_cancel₀ ht]
    module

/-- **Linear images without zeros.** -/
theorem exists_linearMap_ne_zero (hF : ContMDiff I 𝓘(ℝ, V) 1 F) (h0 : ∀ x, F x ≠ 0)
    (hE : finrank ℝ E < finrank ℝ W) (hW : finrank ℝ W ≤ finrank ℝ V) :
    ∃ T : V →ₗ[ℝ] W, ∀ x, T (F x) ≠ 0 := by
  rcases isEmpty_or_nonempty M with hM | hM
  · exact ⟨0, fun x => isEmptyElim x⟩
  obtain ⟨K, hK, hFK⟩ := exists_submodule_notMem hF h0 (finrank ℝ V - finrank ℝ W) (by omega)
  have h1 := K.finrank_quotient_add_finrank
  refine ⟨(LinearEquiv.ofFinrankEq (V ⧸ K) W (by omega)).toLinearMap ∘ₗ K.mkQ, fun x hx => ?_⟩
  exact hFK x ((Submodule.Quotient.mk_eq_zero K).1 ((LinearEquiv.map_eq_zero_iff _).1 hx))

end Manifold

namespace FurtherProofs.PropertyP

instance : IsKleinFour (Fin 2 → ℤˣ) where
  card_four := by simp
  exponent_two := (Nat.prime_two.eq_one_or_self_of_dvd _ (Monoid.exponent_dvd_of_forall_pow_eq_one
    fun g => funext fun i => Int.units_sq (g i))).resolve_left fun h => absurd
      (congrFun ((Monoid.exp_eq_one_iff.1 h).elim (-1 : Fin 2 → ℤˣ) 1) 0) (by decide)

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [CompactSpace N] [T2Space N] {G : Type*} [Group G] [MulAction G N]
  {q : G → ℍ[ℝ]} {f : Fin 3 → (y : N) → TangentSpace (𝓡 3) y}

/-- A function which is odd under one element and even under another one. -/
theorem IsTwist.exists_odd_function (ht : IsTwist f q) {a b : G} (ha : a * a = 1) (hb : b * b = 1)
    (hab : a * b = b * a) (ha1 : a ≠ 1) (hab1 : a ≠ b) :
    ∃ p ∈ InstantonFloer.Closed.gaugeGroup N, (∀ y, p (a • y) = -p y) ∧ ∀ y, p (b • y) = p y := by
  have h1 : ∀ y : N, ∃ φ : N → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ) ∞ φ ∧ (∀ z, φ (a • z) = -φ z) ∧
      (∀ z, φ (b • z) = φ z) ∧ φ y ≠ 0 := fun y => by
    obtain ⟨φ, hφs, hφ, hφ0⟩ := IsOpen.exists_contMDiff_support_eq (𝓡 3) (n := ⊤)
      (toFinite {a • y, (a * b) • y}).isClosed.isOpen_compl
    have hz : ∀ z, z ∉ ({a • y, (a * b) • y} : Set N)ᶜ → φ z = 0 := fun z hz => by
      rwa [← hφs, Function.notMem_support] at hz
    have hy : y ∈ ({a • y, (a * b) • y} : Set N)ᶜ := by
      rintro (h | h)
      · exact ha1 (ht.eq_one_of_smul_eq a y h.symm)
      · exact hab1 (mul_eq_one_iff_eq_inv.1 (ht.eq_one_of_smul_eq _ y h.symm) |>.trans
          (inv_eq_of_mul_eq_one_left hb))
    refine ⟨fun z => φ z + φ (b • z) - φ (a • z) - φ ((a * b) • z),
      ((hφ.add (hφ.comp (ht.contMDiff_smul b))).sub (hφ.comp (ht.contMDiff_smul a))).sub
        (hφ.comp (ht.contMDiff_smul (a * b))), fun z => ?_, fun z => ?_, ?_⟩
    · simp only [smul_smul, ha, one_smul, hab, mul_assoc, mul_one]
      ring
    · simp only [smul_smul, hb, one_smul, mul_assoc, mul_one]
      ring
    · have h2 := (hφ0 y).lt_of_ne' (by rwa [← hφs] at hy)
      simp only [hz (a • y) (by simp), hz ((a * b) • y) (by simp)]
      linarith [hφ0 (b • y)]
  choose φ hφ hφa hφb hφ0 using h1
  obtain ⟨t, -, ht'⟩ := isCompact_univ.elim_nhds_subcover (fun y => {z | φ y z ≠ 0}) fun y _ =>
    ((hφ y).continuous.isOpen_preimage _ isOpen_ne).mem_nhds (hφ0 y)
  set F : N → (t → ℝ) × ℍ[ℝ] := fun z => (fun y => φ y z, 0)
  have hF : ContMDiff (𝓡 3) 𝓘(ℝ, (t → ℝ) × ℍ[ℝ]) ∞ F :=
    (contMDiff_pi_space.2 fun y : t => hφ y).prodMk_space contMDiff_const
  have hF0 : ∀ z, F z ≠ 0 := fun z hz => by
    obtain ⟨y, hy, hyz⟩ := mem_iUnion₂.1 (ht' (mem_univ z))
    exact hyz (congrFun (congrArg Prod.fst hz) ⟨y, hy⟩)
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) N
  obtain ⟨T, hT⟩ := exists_linearMap_ne_zero (W := ℍ[ℝ]) (hF.of_le (by simp)) hF0
    (by rw [finrank_euclideanSpace_fin, Quaternion.finrank_eq_four]; norm_num)
    (by simp [finrank_prod])
  have hTF : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ fun z => T (F z) :=
    T.toContinuousLinearMap.contMDiff.comp hF
  have hFa : ∀ z, F (a • z) = -F z := fun z => by simp [F, hφa, Pi.neg_def]
  have hFb : ∀ z, F (b • z) = F z := fun z => by simp [F, hφb]
  refine ⟨fun z => ‖T (F z)‖⁻¹ • T (F z), ⟨fun z => ?_, fun z => ?_⟩, fun z => ?_, fun z => ?_⟩
  · exact ContDiffAt.comp_contMDiffAt (g := fun w : ℍ[ℝ] => ‖w‖⁻¹ • w)
      (((contDiffAt_norm ℝ (hT z)).inv (norm_ne_zero_iff.2 (hT z))).smul contDiffAt_id) (hTF z)
  · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 (hT z))]
  · simp only [hFa, map_neg, norm_neg, smul_neg]
  · simp only [hFb]

/-- **Odd functions** for a Klein four-group. -/
theorem IsTwist.exists_isOddPair [IsKleinFour G] (ht : IsTwist f q) :
    ∃ (a b : G) (p p' : N → ℍ[ℝ]), IsOddPair a b p p' := by
  classical
  have : Finite G := Nat.finite_of_card_ne_zero (by simp)
  have := Fintype.ofFinite G
  obtain ⟨x, y, z, hxy, hxz, hyz⟩ := Fintype.two_lt_card_iff.1
    (show 2 < Fintype.card G by rw [IsKleinFour.card_four']; norm_num)
  have ha : x⁻¹ * y ≠ 1 := fun h => hxy (inv_mul_eq_one.1 h)
  have hb : x⁻¹ * z ≠ 1 := fun h => hxz (inv_mul_eq_one.1 h)
  have hab : x⁻¹ * y ≠ x⁻¹ * z := fun h => hyz (mul_left_cancel h)
  set a := x⁻¹ * y
  set b := x⁻¹ * z
  have ha2 := IsKleinFour.mul_self a
  have hb2 := IsKleinFour.mul_self b
  have hab2 := mul_comm_of_exponent_two (by simp) a b
  obtain ⟨p, hp, hpa, hpb⟩ := ht.exists_odd_function ha2 hb2 hab2 ha hab
  obtain ⟨p', hp', hpb', hpa'⟩ := ht.exists_odd_function hb2 ha2 hab2.symm hb hab.symm
  refine ⟨a, b, p, p', ha2, hb2, hab2, fun g => ?_, hp, hp', hpa, hpb, hpb', hpa'⟩
  have h := Finset.mem_univ g
  rw [← IsKleinFour.eq_finset_univ ha hb hab] at h
  simp only [Finset.mem_insert, Finset.mem_singleton] at h
  tauto

end FurtherProofs.PropertyP
