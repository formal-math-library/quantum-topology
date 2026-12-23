/-
Charts of an obstruction theory without obstructions.
-/
import Canon.Lemmas.GromovWitten.Orbibundle.ThomTotal
import Canon.Lemmas.GromovWitten.VirtualClass.ObstructionChart.Agreement

/-!
# Charts without obstructions

Without obstructions, the objects near the points of a chart are all deformations.  The value of a
linear form with the class of the chart, at a class of top degree with support at these points, is
an integral over the base: the class is the product of the integrand with the class of the zero
vectors.

## Main results

* `GromovWitten.ObstructionChart.HasClass.exists_cocycle`: the value in top degree.
* `GromovWitten.ObstructionChart.HasClass.apply_eq_zero_of_odd`: the value in odd degrees.
-/

open AlgebraicTopology Set Topology StableMappingClass.Recon StableMappingClass.Moduli OpenCochains
  Polynomial
open scoped LaurentPolynomial

noncomputable section

namespace GromovWitten

attribute [local instance] nonzeroSeqAction

/-- The powers of the basic sequence. -/
theorem seqPow_basic {k : ℕ} (hk : 0 < k) : seqPow k NonzeroSeq.basic = NonzeroSeq.basic := by
  refine Subtype.ext (BoundedContinuousFunction.ext fun n => ?_)
  change (if n = 0 then (1 : ℂ) else 0) ^ k = if n = 0 then 1 else 0
  split_ifs
  · exact one_pow k
  · exact zero_pow hk.ne'

namespace Orbibundle.LinearAction

variable {B : Type} [TopologicalSpace B] {D v : ℕ} {chart : B → OrbifoldChart D B} {w : Fin v → ℕ}
  {E : Orbibundle chart w} (ρ : E.LinearAction)

/-- In rank zero the product with the Thom class is the class itself. -/
theorem isCup_of_rank_eq_zero [CompactSpace B] [Nonempty B] (hv : v = 0) {X : Type}
    [TopologicalSpace X] (f : C(X, HomotopyQuotient Unit ρ.Space)) {S T : Set X} (hT : T ⊆ S)
    {k l m : ℕ} {φ : singularCochain X ℂ k} {α : singularCochain X ℂ l} {β : singularCochain X ℂ m}
    (h : φ - cochainCupAux (LinearMap.mul ℂ ℂ) l m k α β ∈ relativeCoboundaries ℂ X ℂ S k) :
    IsCup S T φ (singularCochainMap ℂ ℂ (2 * v) f ρ.thomCochain)
      (cochainCupAux (LinearMap.mul ℂ ℂ) l m (k + 2 * v) α β) := by
  subst hv
  have h1 : IsCup S T φ (fun _ => (1 : ℂ) : singularCochain X ℂ 0) φ :=
    mem_of_eq_of_mem (sub_eq_zero.2 (funext fun s =>
      ((cochainCup_const_right (LinearMap.mul ℂ ℂ) k φ 1 s).trans (mul_one _)).symm))
        (Submodule.zero_mem _)
  exact h1.congr_right h subset_rfl hT

end Orbibundle.LinearAction

namespace ObstructionChart

variable {M B : Type} [TopologicalSpace M] [T2Space M] [MulAction (Unit → ℂˣ) M]
  [TopologicalSpace B] [T2Space B] [CompactSpace B] [Nonempty B] {D r k : ℕ} {aut : M → ℕ}
  {chart : B → OrbifoldChart D B} {i : C(B, M)} {K : ObstructionChart aut chart i} {weight : B → ℕ}
  {hB : IsOrbifoldAtlas weight chart}
  {c : ComplexCohomology (HomotopyQuotient Unit M) →ₗ[ℂ] ℂ[T;T⁻¹]}

/-- **Without obstructions** every class with support at the points of the chart extends to the
deformations, and there it is the product of a class of the base with the class of the zero vectors.
The integral of the class of the base is the value of a linear form with the class of the chart. -/
theorem HasClass.exists_eq_cup [ContinuousConstSMul (Unit → ℂˣ) M] (hc : K.HasClass hB c)
    (h0 : K.obstructionRank = 0) {l : ℕ} (hl : l + 2 * K.rank = k)
    {x : singularCocyclesB ℂ (HomotopyQuotient Unit M) ℂ k}
    (hx : x.1 ∈ relativeCochains ℂ _ ℂ (toHomotopyQuotient '' {p | p.1 ∉ range i}) k) :
    ∃ (w : singularCochain (HomotopyQuotient Unit K.action.Space) ℂ k)
      (b : singularCocyclesB ℂ (HomotopyQuotient Unit (Still B)) ℂ l),
      singularCochainMap ℂ ℂ k K.borelInclusion w - singularCochainMap ℂ ℂ k K.borelToSpace x.1 ∈
        relativeCoboundaries ℂ _ ℂ (K.borelInclusion ⁻¹' (range K.action.borelZero)ᶜ) k ∧
      w - cochainCupAux (LinearMap.mul ℂ ℂ) l (2 * K.rank) k
          (singularCochainMap ℂ ℂ l K.action.borelProj b.1) K.action.thomCochain ∈
        relativeCoboundaries ℂ _ ℂ (range K.action.borelZero)ᶜ k ∧
      ∃ p : ℂ[X], c (ComplexCohomology.of k (Submodule.Quotient.mk x)) = p.toLaurent ∧
        p.comp (C (K.power : ℂ) * X) = (K.degree : ℂ)⁻¹ • coeffForm hB.integral
          (toPolynomial B (ComplexCohomology.of l (Submodule.Quotient.mk b))) := by
  have hE : ∀ {v : ℕ} {w : Fin v → ℕ} (F : Orbibundle chart w), v = 0 → ∀ y, y ∈ range F.zero := by
    rintro _ _ F rfl y
    exact F.mem_range_zero y
  have hdom : IsOpen (K.domain : Set K.action.Space) := by
    obtain ⟨U, hU, h⟩ := K.exists_isOpen
    exact (Set.ext fun y => (h y).trans (and_iff_left (hE K.obstructions h0 _))) ▸ hU
  have hnz : K.nonzeros ⊆ (range K.action.borelZero)ᶜ := fun z hz => by
    obtain ⟨p, rfl⟩ := Quotient.mk_surjective z
    exact absurd ((K.obstructionAction.toHomotopyQuotient_mem_range (K.toFun p.1, p.2)).2
      (hE K.obstructions h0 _)) hz
  have hS : IsOpen (range K.action.borelZero)ᶜ := K.action.isOpen_compl_borelZero
  have hincl : IsOpenEmbedding K.borelInclusion := isOpenEmbedding_subInclusion K.domain hdom
  have hz : range K.action.borelZero ⊆ range K.borelInclusion := by
    rw [← K.borelInclusion_comp_borelZero]
    exact fun _ ⟨b, hb⟩ => ⟨K.borelZero b, hb⟩
  have hx' : singularCochainMap ℂ ℂ k K.borelToSpace x.1 ∈ relativeCocycles ℂ _ ℂ
      (K.borelInclusion ⁻¹' (range K.action.borelZero)ᶜ) k :=
    map_mem_relativeCocycles (K.preimage_borelToSpace ▸ mapsTo_preimage _ _) ⟨hx, x.2⟩
  -- the class extends to the deformations, by excision
  obtain ⟨W, hW⟩ := (relativeCohomology.bijective_map_excision ℂ ℂ K.borelInclusion
    hincl.isEmbedding (range K.action.borelZero)ᶜ (by
      rw [hincl.isOpen_range.interior_eq, hS.interior_eq]
      exact univ_subset_iff.1 ((union_compl_self _).superset.trans
        (union_subset_union_left _ hz))) k (mapsTo_preimage _ _)).2
          (Submodule.Quotient.mk ⟨_, hx'⟩)
  obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ W
  have hwx : singularCochainMap ℂ ℂ k K.borelInclusion w.1 -
      singularCochainMap ℂ ℂ k K.borelToSpace x.1 ∈
        relativeCoboundaries ℂ _ ℂ (K.borelInclusion ⁻¹' (range K.action.borelZero)ᶜ) k :=
    (relativeCohomology.mk_eq_mk_iff _ _).1 ((relativeCohomology.map_mk ..).symm.trans hW)
  -- it is a product with the class of the zero vectors
  obtain ⟨b, hb⟩ := K.action.exists_cup hl w.2
  exact ⟨w.1, b, hwx, hb, hc.exists_polynomial (by omega) hx hS (union_eq_left.2 hnz) w.2 hwx
    (K.obstructionAction.isCup_of_rank_eq_zero h0 K.borelMap hnz hb)⟩

omit [T2Space M] [T2Space B] [CompactSpace B] [Nonempty B] in
/-- A polynomial is constant when it is so after the parameter is multiplied by the power. -/
theorem eq_C_of_comp_eq {p : ℂ[X]} {v : ℂ} (h : p.comp (C (K.power : ℂ) * X) = C v) : p = C v :=
  ext fun n => mul_right_cancel₀ (pow_ne_zero n (Nat.cast_ne_zero.2 K.power_pos.ne' :
    (K.power : ℂ) ≠ 0)) (by
      rw [← comp_C_mul_X_coeff, h, coeff_C]
      split_ifs with hn
      · rw [hn, pow_zero, mul_one]
      · rw [zero_mul])

/-- **The value of a linear form with the class of a chart without obstructions**, at a class of top
degree with support at the points of the chart, is an integral over the base. -/
theorem HasClass.exists_cocycle [ContinuousConstSMul (Unit → ℂˣ) M] (hc : K.HasClass hB c)
    (h0 : K.obstructionRank = 0) (hr : K.rank + D = r)
    {τ : singularCochain K.deformations.Total ℂ (2 * K.rank)}
    (hτ : singularCochainMap ℂ ℂ (2 * K.rank) K.action.ofTotal K.action.thomCochain - τ ∈
      relativeCoboundaries ℂ K.deformations.Total ℂ (range K.deformations.zero)ᶜ (2 * K.rank))
    {x : singularCocyclesB ℂ (HomotopyQuotient Unit M) ℂ (2 * r)}
    (hx : x.1 ∈ relativeCochains ℂ _ ℂ (toHomotopyQuotient '' {p | p.1 ∉ range i}) (2 * r)) :
    ∃ b : singularCocyclesB ℂ B ℂ (2 * D),
      c (ComplexCohomology.of _ (Submodule.Quotient.mk x)) = LaurentPolynomial.C
        ((K.degree : ℂ)⁻¹ * hB.integral (ComplexCohomology.of _ (Submodule.Quotient.mk b))) ∧
      singularCochainMap ℂ ℂ (2 * r)
          (⟨Subtype.val, continuous_subtype_val⟩ : C(K.domain, K.deformations.Total))
          (cochainCupAux (LinearMap.mul ℂ ℂ) (2 * K.rank) (2 * D) (2 * r) τ
            (singularCochainMap ℂ ℂ (2 * D) K.deformations.proj b.1)) -
        singularCochainMap ℂ ℂ (2 * r) K.toSpace
          (singularCochainMap ℂ ℂ (2 * r) (atBasic M) x.1) ∈
        relativeCoboundaries ℂ K.domain ℂ
          (Subtype.val ⁻¹' (range K.deformations.zero)ᶜ) (2 * r) := by
  obtain ⟨w, b, hwx, hb, p, hp, hp'⟩ := hc.exists_eq_cup h0 (l := 2 * D) (by omega) hx
  refine ⟨singularCocycleMap ℂ ℂ (2 * D) (atBasic (Still B)) b, ?_, ?_⟩
  · -- in top degree only the constant coefficient has an integral
    have hval : (K.degree : ℂ)⁻¹ • coeffForm hB.integral (toPolynomial B
        (ComplexCohomology.of (2 * D) (Submodule.Quotient.mk b))) =
          C ((K.degree : ℂ)⁻¹ * hB.integral (ComplexCohomology.of (2 * D) (Submodule.Quotient.mk
            (singularCocycleMap ℂ ℂ (2 * D) (atBasic (Still B)) b)))) := by
      ext n
      rw [coeff_smul, coeff_coeffForm, smul_eq_mul, coeff_C]
      split_ifs with hn
      · subst hn
        refine congrArg (fun y => (K.degree : ℂ)⁻¹ * hB.integral y) ?_
        rw [← pullback_atBasic_ofPolynomial, ofPolynomial_toPolynomial]
        exact singularCohomologyRingMap_of _ _ _ _
      · have h1 : (toPolynomial B (ComplexCohomology.of (2 * D) (Submodule.Quotient.mk b))).coeff n
            (2 * D) = 0 := by
          by_contra h
          have := add_eq_of_coeff_ne_zero _ h
          omega
        rw [Orbibundle.integral_eq_apply hB, h1, map_zero, map_zero, mul_zero]
    rw [hp, K.eq_C_of_comp_eq (hp'.trans hval), toLaurent_C]
  · -- the relation of the classes, on the deformations themselves
    let ι : C(K.domain, K.deformations.Total) := ⟨Subtype.val, continuous_subtype_val⟩
    have e₁ : K.borelInclusion.comp (atBasic K.domain) = K.action.ofTotal.comp ι := rfl
    have e₂ : K.borelToSpace.comp (atBasic K.domain) = (atBasic M).comp K.toSpace :=
      ContinuousMap.ext fun z => congrArg (fun e => toHomotopyQuotient (K.toSpace z, fun _ => e))
        (seqPow_basic K.power_pos)
    have e₃ : K.action.borelProj.comp K.action.ofTotal =
        (atBasic (Still B)).comp K.deformations.proj := rfl
    have h1 := singularCochainMap_mem_relativeCoboundaries (f := atBasic K.domain)
      (S := ι ⁻¹' (range K.deformations.zero)ᶜ) (fun z hz => K.action.mapsTo_ofTotal hz) hwx
    have h2 := singularCochainMap_mem_relativeCoboundaries K.action.mapsTo_ofTotal hb
    have hβ : singularCochainMap ℂ ℂ (2 * D) K.deformations.proj (singularCochainMap ℂ ℂ (2 * D)
        (atBasic (Still B)) b.1) ∈ singularCocyclesB ℂ K.deformations.Total ℂ (2 * D) :=
      (singularCocycleMap ℂ ℂ (2 * D) K.deformations.proj
        (singularCocycleMap ℂ ℂ (2 * D) (atBasic (Still B)) b)).2
    have hτ' : τ ∈ relativeCocycles ℂ K.deformations.Total ℂ (range K.deformations.zero)ᶜ
        (2 * K.rank) := by
      have h := Submodule.sub_mem _ (map_mem_relativeCocycles K.action.mapsTo_ofTotal
        K.action.thomCochain_mem) (relativeCoboundaries_le_relativeCocycles_of _ _ hτ)
      rwa [sub_sub_cancel] at h
    have h3 := cup_mem_relativeCoboundaries hβ hτ (N := 2 * r) (by omega)
    have h4 := StableMappingClass.cochainCupAux_sub_mem_relativeCoboundaries_of_left
      (LinearMap.mul ℂ ℂ) hτ' hβ
    rw [((even_two_mul _).mul_right _).neg_one_pow, one_smul, show (LinearMap.mul ℂ ℂ).flip =
      LinearMap.mul ℂ ℂ from LinearMap.ext₂ fun a b => mul_comm b a,
      show 2 * K.rank + 2 * D = 2 * r by omega] at h4
    rw [map_sub, singularCochainMap_comm e₁, singularCochainMap_comm e₂] at h1
    rw [map_sub, singularCochainMap_cochainCupAux, singularCochainMap_comm e₃] at h2
    rw [map_sub] at h3
    have hV : ∀ {V : Submodule ℂ (singularCochain K.deformations.Total ℂ (2 * r))} {a b c d},
        a - b ∈ V → c - b ∈ V → d - c ∈ V → a - d ∈ V := fun {V _ _ _ _} h h' h'' => by
      have := V.sub_mem (V.sub_mem h h') h''
      rwa [sub_sub_sub_cancel_right, sub_sub_sub_cancel_right] at this
    have h5 := singularCochainMap_mem_relativeCoboundaries (mapsTo_preimage ι _) (hV h4 h3 h2)
    rw [map_sub] at h5
    have h6 := Submodule.add_mem _ h5 h1
    rwa [sub_add_sub_cancel] at h6

/-- **The value is zero in odd degrees**, for a linear form that respects the parameter. -/
theorem HasClass.apply_eq_zero_of_odd [ContinuousSMul (Unit → ℂˣ) M] (hc : K.HasClass hB c)
    (h0 : K.obstructionRank = 0)
    (hT : ∀ y, c (y * borelParameter M) = LaurentPolynomial.T 1 * c y) (hk : Odd k)
    {x : singularCocyclesB ℂ (HomotopyQuotient Unit M) ℂ k}
    (hx : x.1 ∈ relativeCochains ℂ _ ℂ (toHomotopyQuotient '' {p | p.1 ∉ range i}) k) :
    c (ComplexCohomology.of k (Submodule.Quotient.mk x)) = 0 := by
  obtain ⟨n, hn⟩ : ∃ n, 2 * K.rank ≤ k + 2 * n := ⟨K.rank, by omega⟩
  induction n generalizing k with
  | zero =>
    obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le' hn
    obtain ⟨w, b, -, -, p, hp, hp'⟩ := hc.exists_eq_cup h0 rfl hx
    have h1 : coeffForm hB.integral (toPolynomial B
        (ComplexCohomology.of l (Submodule.Quotient.mk b))) = 0 := by
      ext n
      have h2 : (toPolynomial B (ComplexCohomology.of l (Submodule.Quotient.mk b))).coeff n
          (2 * D) = 0 := by
        by_contra h
        have h3 := add_eq_of_coeff_ne_zero _ h
        obtain ⟨m, hm⟩ := hk
        omega
      rw [coeff_coeffForm, Orbibundle.integral_eq_apply hB, h2, map_zero, map_zero, coeff_zero]
    rw [h1, smul_zero, ← C_0] at hp'
    rw [hp, K.eq_C_of_comp_eq hp', C_0, map_zero]
  | succ n ih =>
    obtain ⟨t, ht⟩ := Submodule.Quotient.mk_surjective _ (coordinateClass Unit M ℂ ())
    obtain ⟨y, hy, h1⟩ := exists_of_mul_of_mk rfl x t
    have h2 := ih (hk.add_even even_two) (x := y) (hy ▸ cochainCup_mem_relativeCochains_left
      (LinearMap.mul ℂ ℂ) 2 hx t.1) (by omega)
    rw [← h1, ht] at h2
    exact (LaurentPolynomial.isUnit_T 1).mul_right_eq_zero.1 ((hT _).symm.trans h2)

end ObstructionChart

end GromovWitten
