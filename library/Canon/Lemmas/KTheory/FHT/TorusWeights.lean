/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.FHT.TorusExtend
import Canon.Lemmas.KTheory.FHT.TorusMonodromy
import Canon.Lemmas.Verlinde.AlcoveComplex.Translations
import Mathlib.LinearAlgebra.LinearIndependent.Basic

/-!
# The classes of the coordinate space as functions on the weights

Let the groups of the points of the coordinates be the functions on the weights, by their weights
along a field of splittings that a unit translation moves by the monodromies.  Shifted to the
coordinate space they make its groups the functions on the weights, so that characters and unit
translations act by translations of the weights.  For independent monodromies the classes that
die on the torus are then the relations of the translations.

## Main results

* `KTheory.CompactOperatorBundle.exists_wholeWeights`: the isomorphism.
* `KTheory.CompactOperatorBundle.unitShift_relations_injective`: injectivity of `1 - tᵢ`.
* `KTheory.CompactOperatorBundle.toTorus_wholeWeights_eq_zero_iff`: the kernel.
-/

open Function Set Topology LieStrata
open Verlinde.AlcoveComplex (translationRelations)
open scoped ZeroAtInfty

noncomputable section

namespace KTheory

/-- The relations of the translations by the values of `v` are the span of the differences. -/
theorem mem_shiftRelations_univ_iff {ι Λ : Type*} [Fintype ι] [AddCommGroup Λ] (v : ι → Λ)
    {f : Λ →₀ ℤ} :
    f ∈ shiftRelations (fun c => Finsupp.mapDomain.addMonoidHom (M := ℤ) (· + v c)) Finset.univ ↔
      f ∈ translationRelations (Set.range v) := by
  refine ⟨fun hf => shiftRelations_le (N := (translationRelations (Set.range v)).toAddSubgroup)
    (fun c _ g => ?_) hf, fun hf => ?_⟩
  · induction g using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb =>
      rw [map_add, add_sub_add_comm]
      exact add_mem ha hb
    | single x r =>
      rw [Submodule.mem_toAddSubgroup, Finsupp.mapDomain.addMonoidHom_apply,
        Finsupp.mapDomain_single, ← neg_sub, ← Finsupp.smul_single_one (x + v c),
        ← Finsupp.smul_single_one x r, ← smul_sub, ← neg_smul]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨x, v c, ⟨c, rfl⟩, rfl⟩)
  · induction hf using Submodule.span_induction with
    | mem g hg =>
      obtain ⟨x, _, ⟨c, rfl⟩, rfl⟩ := hg
      have h := sub_mem_shiftRelations (t := fun c => Finsupp.mapDomain.addMonoidHom (M := ℤ)
        (· + v c)) (Finset.mem_univ c) (Finsupp.single x (1 : ℤ))
      simp only [Finsupp.mapDomain.addMonoidHom_apply, Finsupp.mapDomain_single] at h
      simpa using neg_mem h
    | zero => exact zero_mem _
    | add a b _ _ ha hb => exact add_mem ha hb
    | smul r a _ ha => exact zsmul_mem ha r

/-- Independent vectors have no multiple in the span of the others. -/
theorem eq_zero_of_nsmul_mem_closure {ι Λ : Type*} [AddCommGroup Λ] {v : ι → Λ}
    (hv : LinearIndependent ℤ v) {C : Finset ι} {i : ι} (hi : i ∉ C) (n : ℕ)
    (h : n • v i ∈ AddSubgroup.closure (v '' C)) : n = 0 := by
  rw [← natCast_zsmul, ← Submodule.span_int_eq_addSubgroupClosure,
    Submodule.mem_toAddSubgroup] at h
  have hsub : (C : Set ι) ⊆ Set.univ \ {i} := fun c hc => ⟨Set.mem_univ c, fun hci =>
    hi ((Set.mem_singleton_iff.1 hci) ▸ hc)⟩
  exact_mod_cast hv.eq_zero_of_smul_mem_span i (n : ℤ)
    (Submodule.span_mono (Set.image_mono hsub) h)

namespace CompactOperatorBundle

variable {ι G X K P Δ Q : Type*} [Fintype ι] [DecidableEq ι] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [T2Space G] [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K] [Nontrivial K]
  [TopologicalSpace P] [MulAction G P] {τ : CompactOperatorBundle G X K P} {a : (ι → ℝ) → G}
  [Group Δ] [TopologicalSpace Δ] [IsTopologicalGroup Δ] [CompactSpace Δ] [T2Space Δ]
  [TopologicalSpace Q] [MulAction Δ Q]
  {σ : CompactOperatorBundle Δ (WithTrivialAction Δ (ι → ℝ)) K Q} {inc : Δ →* G}
  {γ : (ι → ℝ) → X} {Fσ : Q → P}
  (hb : IsBundleMapAlong inc σ τ (fun x => γ x.out) Fσ)
  (hacont : Continuous a) (ha_add : ∀ y y', a (y + y') = a y * a y')
  (ha_int : ∀ m : ι → ℤ, a (fun i => (m i : ℝ)) = 1)
  (hker : ∀ z z', a z = a z' → ∃ m : ι → ℤ, z' = z + fun i => (m i : ℝ))
  (hinc : Continuous inc) (hinj : Injective inc) (hrange : range inc = range a)
  {Λ : (ι → ℝ) → τ.SplittingClass a} (hΛ : IsSplittingField γ univ Λ)
  (hσ : σ.HalfBoxesVanish) (q₀ : σ.frames (coordBox (pointBox (0 : ι → ℝ) Finset.univ)))

include hb hacont ha_add ha_int hinc hinj hrange hΛ hσ

omit [IsTopologicalGroup G] in
/-- **The classes of the coordinate space are the functions on the weights**, and the character of
a weight translates them. -/
theorem exists_wholeWeights {j m m' : ℕ} (hm : j + Fintype.card ι = m) (hj : m = 2 * m')
    (t : ((ι → ℤ) →₀ ℤ) →+ σ.PartK (coordBox (pointBox (0 : ι → ℝ) Finset.univ)) m)
    (ht : Bijective t)
    (htw : ∀ f, HasPointWeights a (Λ 0) inc (fun e => Fσ e.1) q₀
      ((σ.restrict _).pointEquiv q₀ hj (t f)).1 f) :
    ∃ E : ((ι → ℤ) →₀ ℤ) →+ σ.PartK (coordBox (axisBox (∅ : Finset ι) univ)) j, Bijective E ∧
      ∀ (μ : ι → ℤ) (ν : Δ →* ℂ) (hν : Continuous ν),
        (∀ k z, inc k = a z → ν k = weightExp μ z) →
        ∀ g, twistPart hν σ _ j (E g) = E (g.mapDomain (· + μ)) := by
  obtain ⟨Φ, hΦb, hΦν, -, -⟩ := σ.exists_pointShift hσ (∅ : Finset ι) (j := j) (m := m)
    (by rw [Finset.sdiff_empty, Finset.card_univ, hm])
  refine ⟨((σ.boxCast (pointBox_empty (0 : ι → ℝ)) j).comp (Φ 0)).comp t, ?_,
    fun μ ν hν hνμ g => ?_⟩
  · rw [AddMonoidHom.coe_comp, AddMonoidHom.coe_comp]
    exact ((σ.bijective_boxCast (pointBox_empty (0 : ι → ℝ)) j).comp (hΦb 0)).comp ht
  · have hpm : IsPointMap (σ.restrict (coordBox (pointBox (0 : ι → ℝ) Finset.univ))) τ inc
        (fun q => Fσ q.1) (γ 0) :=
      hb.isPointMap_restrict hinc hinj fun u hu => by
        rw [(coe_coordBox_pointBox (Δ := Δ) 0).le hu]
        rfl
    have h := eq_twistPart_of_hasPointWeights hpm hacont ha_add ha_int hrange
      (hΛ.point_eq 0 trivial) hν hνμ hj q₀ (t (g.mapDomain (· + μ))) (t g) (htw g) (htw _)
    simp only [AddMonoidHom.comp_apply]
    rw [h, hΦν ν hν]
    exact (boxPush_twistPart σ hν _ _ j _).symm

variable {T : ι → WithTrivialAction Δ (ι → ℝ) → WithTrivialAction Δ (ι → ℝ)} {Ft : ι → Q → Q}
  (hT : ∀ c, IsBundleMap σ σ (T c) (Ft c))
  (hTc : ∀ c x i, (T c x).out i = x.out i + (Pi.single c (1 : ℝ) : ι → ℝ) i)
  (hTF : ∀ c, Fσ ∘ Ft c = Fσ) {ℓ : ι → ι → ℤ}
  (hℓ : ∀ c, Λ (0 + Pi.single c 1) = (Λ 0).shift (-ℓ c))
  (hwt : ∀ (p : ι → ℝ) (m m' : ℕ) (hm : m = 2 * m')
    (x : σ.PartK (coordBox (pointBox p Finset.univ)) m) q,
    ∃ g, HasPointWeights a (Λ p) inc (fun e => Fσ e.1) q
      ((σ.restrict _).pointEquiv q hm x).1 g)

include q₀ hker hT hTc hTF hℓ hwt

/-- **The unit translations are the translations by the monodromies.** -/
theorem unitShift_wholeWeights {j m m' : ℕ} (hm : j + Fintype.card ι = m) (hj : m = 2 * m')
    {E : ((ι → ℤ) →₀ ℤ) →+ σ.PartK (coordBox (axisBox (∅ : Finset ι) univ)) j}
    (hE : ∀ (μ : ι → ℤ) (ν : Δ →* ℂ) (hν : Continuous ν),
      (∀ k z, inc k = a z → ν k = weightExp μ z) →
      ∀ g, twistPart hν σ _ j (E g) = E (g.mapDomain (· + μ))) (c : ι) (g : (ι → ℤ) →₀ ℤ) :
    unitShift hT hTc ∅ j c (E g) = E (g.mapDomain (· + ℓ c)) := by
  obtain ⟨ν, hν, hνℓ⟩ := exists_weightHom hacont ha_add ha_int hker hinc hinj hrange (ℓ c)
  rw [unitShift_of_notMem hT hTc (Finset.notMem_empty c), ← hE (ℓ c) ν hν hνℓ g]
  exact translateK_whole_eq_twistPart hb hacont ha_add ha_int hinc hinj hrange hΛ (hT c) (hTc c)
    (hTF c) (hℓ c) hν hνℓ hσ hm hj q₀ (fun x q => hwt _ m m' hj x q)
    (fun x => hwt 0 m m' hj x q₀) (E g)

variable (hind : LinearIndependent ℤ ℓ)
  (hpts : ∀ (m m' : ℕ) (hj : m = 2 * m'),
    ∃ t : ((ι → ℤ) →₀ ℤ) →+ σ.PartK (coordBox (pointBox (0 : ι → ℝ) Finset.univ)) m, Bijective t ∧
      ∀ f, HasPointWeights a (Λ 0) inc (fun e => Fσ e.1) q₀
        ((σ.restrict _).pointEquiv q₀ hj (t f)).1 f)

include hind hpts

/-- **One minus a unit translation is injective modulo the others.** -/
theorem unitShift_relations_injective (C : Finset ι) (i : ι) (j : ℕ) (hi : i ∉ C)
    (x : σ.PartK (coordBox (axisBox (∅ : Finset ι) univ)) j)
    (hx : x - unitShift hT hTc ∅ j i x ∈ shiftRelations (unitShift hT hTc ∅ j) C) :
    x ∈ shiftRelations (unitShift hT hTc ∅ j) C := by
  rcases Nat.even_or_odd' (j + Fintype.card ι) with ⟨m', hm' | hm'⟩
  · obtain ⟨t, ht, htw⟩ := hpts _ m' hm'
    obtain ⟨E, hEb, hE⟩ := exists_wholeWeights hb hacont ha_add ha_int hinc hinj hrange hΛ
      hσ q₀ rfl hm' t ht htw
    have hcomm := unitShift_wholeWeights hb hacont ha_add ha_int hker hinc hinj hrange hΛ hσ q₀
      hT hTc hTF hℓ hwt rfl hm' hE
    refine sub_mem_shiftRelations_of_bijective
      (t' := fun c => Finsupp.mapDomain.addMonoidHom (M := ℤ) (· + ℓ c))
      (AddEquiv.ofBijective E hEb).symm.toAddMonoidHom (AddEquiv.ofBijective E hEb).symm.bijective
      (fun c y _ => ?_) (fun y hy => mem_shiftRelations_of_sub_mem ℓ
        (eq_zero_of_nsmul_mem_closure hind hi) hy) hx
    obtain ⟨g, rfl⟩ := hEb.2 y
    refine (AddEquiv.ofBijective E hEb).injective ?_
    show E ((AddEquiv.ofBijective E hEb).symm _) =
      E (((AddEquiv.ofBijective E hEb).symm (E g)).mapDomain (· + ℓ c))
    rw [← hcomm]
    exact ((AddEquiv.ofBijective E hEb).apply_symm_apply _).trans
      (congrArg _ ((AddEquiv.ofBijective E hEb).apply_symm_apply _).symm)
  · -- in odd degree there are no classes
    obtain ⟨Φ, hΦb, -, -, -⟩ := σ.exists_pointShift hσ (∅ : Finset ι) (j := j)
      (m := j + Fintype.card ι) (by rw [Finset.sdiff_empty, Finset.card_univ])
    obtain ⟨x, rfl⟩ := (σ.bijective_boxCast (pointBox_empty (0 : ι → ℝ)) j).2 x
    obtain ⟨x, rfl⟩ := (hΦb 0).2 x
    have h0 : x = 0 := (σ.restrict (coordBox (pointBox (0 : ι → ℝ) Finset.univ))
      ).point_k0_eq_zero_of_odd q₀ ⟨m', hm'⟩ x
    rw [h0, map_zero, map_zero]
    exact zero_mem _

variable {X' P' : Type*} [TopologicalSpace X'] [T2Space X'] [LocallyCompactSpace X']
  [MulAction Δ X'] [ContinuousSMul Δ X'] [TopologicalSpace P'] [MulAction Δ P']
  {τ' : CompactOperatorBundle Δ X' K P'} {p : WithTrivialAction Δ (ι → ℝ) → X'}
  {L : ι → SubMulAction Δ X'} {Fπ : Q → P'} (hπ : IsBundleMap σ τ' p Fπ)
  (hp : IsLatticeQuotient p L) (hTπ : ∀ c, Fπ ∘ Ft c = Fπ)

include hTπ in
/-- **The classes that die on the torus are the relations of the translations.** -/
theorem toTorus_wholeWeights_eq_zero_iff {j m m' : ℕ} (hjι : Fintype.card ι ≤ j)
    (hm : j + Fintype.card ι = m) (hj : m = 2 * m')
    {E : ((ι → ℤ) →₀ ℤ) →+ σ.PartK (coordBox (axisBox (∅ : Finset ι) univ)) j}
    (hEb : Bijective E)
    (hE : ∀ (μ : ι → ℤ) (ν : Δ →* ℂ) (hν : Continuous ν),
      (∀ k z, inc k = a z → ν k = weightExp μ z) →
      ∀ g, twistPart hν σ _ j (E g) = E (g.mapDomain (· + μ))) (g : (ι → ℤ) →₀ ℤ) :
    toTorus hπ hp hσ j (E g) = 0 ↔ g ∈ translationRelations (Set.range ℓ) := by
  rw [toTorus_eq_zero_iff hπ hp hT hTc hTπ hσ (unitShift_relations_injective hb hacont ha_add
      ha_int hker hinc hinj hrange hΛ hσ q₀ hT hTc hTF hℓ hwt hind hpts) hjι,
    map_mem_shiftRelations_iff (t := fun c => Finsupp.mapDomain.addMonoidHom (M := ℤ) (· + ℓ c))
      E hEb fun c _ y => (unitShift_wholeWeights hb hacont ha_add ha_int hker hinc hinj hrange hΛ
        hσ q₀ hT hTc hTF hℓ hwt hm hj hE c y).symm]
  exact mem_shiftRelations_univ_iff ℓ

end CompactOperatorBundle

end KTheory

end
