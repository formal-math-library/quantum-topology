/-
Numbers of solutions modulo automorphisms which act freely.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.CoarserCounts
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.SymmetricFields
import Mathlib.GroupTheory.Index

/-!
# Numbers of solutions modulo free automorphisms

A group of automorphisms of a bundle may act freely on the classes of solutions of an equation,
apart from the gauge transformations.  Then each class modulo the group consists of as many classes
of solutions as the group has elements modulo gauge transformations.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.relIndex_mul_orbitNumber`,
  `FurtherProofs.Orbifold.QuaternionBundle.orbitNumber_eq_div`: **the numbers of solutions**.
-/

open scoped Manifold Quaternion
open Set Function MeasureTheory
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold.QuaternionBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [MeasurableSpace M]
  [BorelSpace M] [T2Space M] {T : MetricFrame I M 4} {F : QuaternionBundle T} {Λ Φ : Type*}
  [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [NormedAddCommGroup Φ] [NormedSpace ℝ Φ]
  {𝒰 : Subgroup (M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ])} {P : Problem F.theory Λ Φ}
  {K : Set (Λ × (M → FormSpace))} {σ : Λ × (M → FormSpace) → ℤ}
  (h𝒰 : F.innerAutomorphisms ≤ 𝒰)
  (hσ : ∀ z ∈ P.solutions K, ∀ w ∈ P.solutions K, z.1 = w.1 → F.AreSymmetric 𝒰 z.2 w.2 →
    P.IsRegular z → P.IsRegular w ∧ σ z = σ w)
include h𝒰 hσ

omit [T2Space M] in
/-- **The solutions modulo automorphisms** can be counted if the solutions can be counted. -/
theorem isCounted_coarsen (hf : P.IsCounted K σ) :
    (P.coarsen (F.AreSymmetric 𝒰)).IsCounted K σ :=
  hf.coarsen fun z hz w hw h1 h2 => hσ z hz w hw h1
    ((isGaugeEquivalent_coarsen_iff h𝒰 hz.1.isField hw.1.isField).1 h2)

variable (hK : ∀ U ∈ 𝒰, ∀ z ∈ P.solutions K, P.IsRegular z → ∃ V ∈ 𝒰,
    V * U⁻¹ ∈ F.innerAutomorphisms ∧ ∃ b, ∃ h : F.IsTurn F V b, (z.1, h.carry z.2) ∈ P.solutions K)
  (hfree : ∀ z ∈ P.solutions K, ∀ U ∈ 𝒰, ∀ b, ∀ h : F.IsTurn F U b,
    F.IsGaugeEquivalent (h.carry z.2) z.2 → U ∈ F.innerAutomorphisms)
include hK hfree

open Classical in
/-- The classes of solutions which correspond to one solution. -/
private theorem relIndex_eq_card {R : Finset (Λ × (M → FormSpace))}
    (hR : ∀ z ∈ R, z ∈ P.solutions K ∧ P.IsRegular z) (hR' : ∀ z ∈ P.solutions K, P.IsRegular z →
      ∃! r, r ∈ R ∧ r.1 = z.1 ∧ F.IsGaugeEquivalent r.2 z.2)
    {s : Λ × (M → FormSpace)} (hs : s ∈ P.solutions K) (hr : P.IsRegular s) :
    F.innerAutomorphisms.relIndex 𝒰 = {r ∈ R | s.1 = r.1 ∧
      (F.theory.coarsen (F.AreSymmetric 𝒰)).IsGaugeEquivalent s.2 r.2}.card := by
  set S := {r ∈ R | s.1 = r.1 ∧ (F.theory.coarsen (F.AreSymmetric 𝒰)).IsGaugeEquivalent s.2 r.2}
  have hS (r : S) : r.1 ∈ R ∧ s.1 = r.1.1 ∧ _ := Finset.mem_filter.1 r.2
  choose U hU b h hUr using fun r : S => (isGaugeEquivalent_coarsen_iff h𝒰 hs.1.isField
    (hR _ (hS r).1).1.1.isField).1 (hS r).2.2
  let q (r : S) : Quotient (QuotientGroup.rightRel (F.innerAutomorphisms.subgroupOf 𝒰)) :=
    ⟦⟨U r, hU r⟩⟧
  have hq : Bijective q := by
    refine ⟨fun r r' h1 => ?_, fun c => ?_⟩
    · have h2 := QuotientGroup.rightRel_apply.1 (Quotient.exact
        (s := QuotientGroup.rightRel (F.innerAutomorphisms.subgroupOf 𝒰)) h1)
      have h3 := (h r').isGaugeEquivalent_of_mul_inv_mem (h r) h2 hs.1.isField.1
      rw [hUr, hUr] at h3
      exact Subtype.ext ((hR' _ (hR _ (hS r).1).1 (hR _ (hS r).1).2).unique
        ⟨(hS r).1, rfl, .refl _⟩ ⟨(hS r').1, (hS r').2.1.symm.trans (hS r).2.1, h3⟩)
    · obtain ⟨⟨V, hV⟩, rfl⟩ := c.exists_rep
      obtain ⟨V', hV', hVV, b', h', hs'⟩ := hK V hV s hs hr
      obtain ⟨r, ⟨hrR, h1, h2⟩, -⟩ := hR' _ hs' (hσ s hs _ hs' rfl ⟨V', hV', b', h', rfl⟩ hr).1
      let r' : S := ⟨r, Finset.mem_filter.2 ⟨hrR, h1.symm,
        .trans _ _ _ (.rel _ _ (.inr ⟨V', hV', b', h', rfl⟩)) (.rel _ _ (.inl h2.symm))⟩⟩
      refine ⟨r', Quotient.sound (QuotientGroup.rightRel_apply.2 ?_)⟩
      obtain ⟨d, h3, h4⟩ := h'.exists_mul (h r').symm
      have h5 := hfree s hs _ (mul_mem hV' (inv_mem (hU r'))) d h3 (by
        rw [h4, ← (h r').isGaugeEquivalent_carry, (h r').carry_symm_carry, hUr]
        exact h2.symm)
      have h6 := mul_mem (inv_mem hVV) h5
      rwa [mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel_left] at h6
  rw [Subgroup.relIndex, Subgroup.index,
    ← Nat.card_congr (QuotientGroup.quotientRightRelEquivQuotientLeftRel _),
    ← Nat.card_eq_of_bijective q hq, Nat.card_eq_fintype_card, Fintype.card_coe]

variable (hf : P.IsCounted K σ)
include hf

/-- **The number of solutions is a multiple of the number modulo automorphisms**, if these act
freely on the solutions. -/
theorem relIndex_mul_orbitNumber :
    (F.innerAutomorphisms.relIndex 𝒰 : ℤ) * F.orbitNumber 𝒰 P K σ = P.count K σ := by
  classical
  obtain ⟨R, hR, hR'⟩ := hf.exists_finset
  obtain ⟨hσ', S, hS, hS'⟩ := isCounted_coarsen h𝒰 hσ hf
  rw [orbitNumber, (P.coarsen _).count_eq_sum hσ' hS hS', P.count_eq_sum hf.1 hR hR',
    Finset.mul_sum]
  rw [P.solutions_coarsen] at hS hS' hσ'
  have h1 (s) (hs : s ∈ S) : (F.innerAutomorphisms.relIndex 𝒰 : ℤ) * σ s = ∑ r ∈ R,
      if s.1 = r.1 ∧ (F.theory.coarsen (F.AreSymmetric 𝒰)).IsGaugeEquivalent s.2 r.2 then σ r
        else 0 := by
    rw [← Finset.sum_filter, relIndex_eq_card h𝒰 hσ hK hfree hR hR' (hS s hs).1 (hS s hs).2,
      ← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_congr rfl fun r hr => ?_
    obtain ⟨hr, h1, h2⟩ := Finset.mem_filter.1 hr
    exact (hσ' s (hS s hs).1 r (hR r hr).1 h1 h2 (hS s hs).2).2
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun r hr => ?_
  obtain ⟨s, hs, h2⟩ := hS' r (hR r hr).1 (hR r hr).2
  rw [Finset.sum_eq_single_of_mem s hs.1 fun t ht hts => if_neg fun h3 => hts (h2 t ⟨ht, h3⟩),
    if_pos hs.2]

/-- **The number of solutions modulo automorphisms** as a quotient, if these act freely on the
solutions. -/
theorem orbitNumber_eq_div :
    F.orbitNumber 𝒰 P K σ = P.count K σ / F.innerAutomorphisms.relIndex 𝒰 := by
  classical
  obtain h1 | h1 := eq_or_ne (F.innerAutomorphisms.relIndex 𝒰) 0
  · have h2 (z) (hz : z ∈ P.solutions K) : ¬P.IsRegular z := fun hr => by
      obtain ⟨R, hR, hR'⟩ := hf.exists_finset
      obtain ⟨r, ⟨hrR, h2, h3⟩, -⟩ := hR' z hz hr
      rw [relIndex_eq_card h𝒰 hσ hK hfree hR hR' hz hr, Finset.card_eq_zero] at h1
      exact Finset.notMem_empty r (h1 ▸ Finset.mem_filter.2 ⟨hrR, h2.symm,
        .rel _ _ (.inl h3.symm)⟩)
    rw [h1, Nat.cast_zero, Int.ediv_zero]
    exact finsum_eq_zero_of_forall_eq_zero fun c =>
      if_neg (h2 _ (P.solutions_coarsen K ▸ c.out.2))
  · exact (Int.ediv_eq_of_eq_mul_right (Nat.cast_ne_zero.2 h1)
      (relIndex_mul_orbitNumber h𝒰 hσ hK hfree hf).symm).symm

end FurtherProofs.Orbifold.QuaternionBundle
