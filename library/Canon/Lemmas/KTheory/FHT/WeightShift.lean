/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.Banach.CharacterTwistModel
import Canon.Lemmas.KTheory.FHT.CellTwist
import Canon.Lemmas.KTheory.FHT.ConvexTransport
import Canon.Lemmas.KTheory.FHT.VertexExtension

/-!
# Characters, shifts of splittings and weights

Over a point, multiplication of a class by a character of a group mapped onto a torus adds the
weight of the character to the weights of the class, and so does passing to the class of
splittings shifted by the negative weight.  A class of a group mapped onto the torus is
determined by its weights.

## Main results

* `KTheory.CompactOperatorBundle.character_pointEquiv_twistK0`: characters and classes of a point.
* `KTheory.CompactOperatorBundle.HasPointWeights.twist`, `HasPointWeights.shift`: the weights.
* `KTheory.CompactOperatorBundle.exists_weightHom`: the character of a weight.
* `KTheory.CompactOperatorBundle.IsPointMap.eq_of_hasPointWeights`: the weights determine a class.
-/

open LieStrata
open scoped ZeroAtInfty

noncomputable section

namespace KTheory.CompactOperatorBundle

section Point

variable {G X H P : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G] [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X] [Subsingleton X]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
  [TopologicalSpace P] [MulAction G P] (τ : CompactOperatorBundle G X H P) (p : P)

/-- **Over a point multiplication by a character multiplies the characters of the classes.** -/
theorem character_pointEquiv_twistK0 {ν : G →* ℂ} (hν : Continuous ν) {j m : ℕ} (hj : j = 2 * m)
    (x : (τ.sectionsAction.zeroAtInfty (EuclideanSpace ℝ (Fin j))).k0)
    (e : τ.FrameExtension p) :
    equivariantK0.character e (τ.pointEquiv p hj (AlgAction.twistK0 hν x)).1 =
      ν (τ.frameHom p e) * equivariantK0.character e (τ.pointEquiv p hj x).1 := by
  subst hj
  obtain ⟨y, rfl⟩ := (τ.sectionsAction.k0EquivEuclideanEven m).surjective x
  rw [← AlgAction.k0EquivEuclideanEven_twistK0 hν m y, τ.pointEquiv_k0EquivEuclideanEven p m,
    τ.pointEquiv_k0EquivEuclideanEven p m,
    (τ.isCompactOperatorModel p).k0Equiv_twistK0 hν (τ.continuous_frameHom p) y]
  exact character_twistClass _ e _

end Point

variable {ι G X H P Γ X₀ P₀ : Type*} [Fintype ι] [Group G] [TopologicalSpace G]
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X] [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H] [TopologicalSpace P] [MulAction G P]
  {τ : CompactOperatorBundle G X H P} {a : (ι → ℝ) → G}
  [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [CompactSpace Γ] [T2Space Γ]
  [TopologicalSpace X₀] [Subsingleton X₀] [MulAction Γ X₀] [ContinuousSMul Γ X₀]
  [TopologicalSpace P₀] [MulAction Γ P₀] {τ₀ : CompactOperatorBundle Γ X₀ H P₀}
  {inc : Γ →* G} {F : P₀ → P} {c : X} {p₀ : P₀} {g : (ι → ℤ) →₀ ℤ} {μ : ι → ℤ}

omit [Subsingleton X₀] in
/-- **Multiplication by the character of a weight adds the weight.** -/
theorem HasPointWeights.twist [Subsingleton X₀] {C : τ.SplittingClass a} {j m : ℕ}
    {hj : j = 2 * m} {x : (τ₀.sectionsAction.zeroAtInfty (EuclideanSpace ℝ (Fin j))).k0}
    (h : HasPointWeights a C inc F p₀ (τ₀.pointEquiv p₀ hj x).1 g) {ν : Γ →* ℂ}
    (hν : Continuous ν) (hνμ : ∀ k z, inc k = a z → ν k = weightExp μ z) :
    HasPointWeights a C inc F p₀ (τ₀.pointEquiv p₀ hj (AlgAction.twistK0 hν x)).1
      (g.mapDomain (· + μ)) := fun S hS hf e z he hr => by
  rw [τ₀.character_pointEquiv_twistK0 p₀ hν hj x e, h S hS hf e z he hr, hνμ _ z he,
    Finsupp.sum_mapDomain_index (fun _ => by simp) fun _ _ _ => by push_cast; ring,
    Finsupp.mul_sum]
  exact Finsupp.sum_congr fun κ _ => by rw [weightExp_add_weight, Circle.coe_mul]; ring

namespace IsPointMap

variable [T2Space G] (hF : IsPointMap τ₀ τ inc F c) (ha : Continuous a)
  (ha_add : ∀ z z', a (z + z') = a z * a z') (ha_int : ∀ m : ι → ℤ, a (fun i => (m i : ℝ)) = 1)
  (hrange : Set.range inc = Set.range a)
include hF ha ha_add ha_int hrange

omit [IsTopologicalGroup Γ] [T2Space Γ] in
/-- **For a shifted class of splittings the weights move by the negative of the shift.** -/
theorem hasPointWeights_shift {C : τ.SplittingClass a} (hC : C.point = c)
    {y : equivariantK0 (1 : τ₀.FrameExtension p₀ →* (ℂ →ₐ[ℂ] ℂ))}
    (hy : y ∈ twistedClasses (τ₀.frameHom p₀) (τ₀.frameScalar p₀))
    (h : HasPointWeights a C inc F p₀ y g) (μ : ι → ℤ) :
    HasPointWeights a (C.shift μ) inc F p₀ y (g.mapDomain (· - μ)) := by
  obtain ⟨S, rfl, hS⟩ := exists_toClass_eq_and_frame_eq (hC.trans (hF.proj_map p₀).symm)
  obtain ⟨s, -, -, -, hs⟩ := hF.exists_section ha ha_add ha_int
    (fun z => hrange.ge ⟨z, rfl⟩) S hS
  intro S' hS' hf e z he hr
  rw [SplittingClass.shift_toClass] at hS'
  rw [rep_eq_of_toClass_eq hS'.symm (hf.trans hS.symm), TorusSplitting.shift_rep,
    Submonoid.coe_mul, coe_weightUnitary, smul_mul_assoc, one_mul, ← (hs z).2] at hr
  have hk : τ₀.frameHom p₀ ((s z)⁻¹ * e) = 1 := hF.injective_inc <| by
    rw [map_mul, map_mul, map_inv, map_inv, (hs z).1, he, inv_mul_cancel, map_one]
  have hsc : τ₀.frameScalar p₀ ((s z)⁻¹ * e) = weightExp (-μ) z := by
    refine eq_of_smul_unitary_eq (u := τ₀.frameUnitary p₀ (s z)) ?_
    rw [← frameRep_apply, ← hr, ← mul_inv_cancel_left (s z) e, map_mul,
      τ₀.frameRep_eq_frameScalar_smul_one p₀ hk, mul_smul_comm, mul_one, mul_inv_cancel_left]
  rw [← mul_inv_cancel_left (s z) e, character_mul_of_map_eq_one hk _ hy, hsc,
    h S rfl hS (s z) z (hs z).1 (hs z).2,
    Finsupp.sum_mapDomain_index (fun _ => by simp) fun _ _ _ => by push_cast; ring,
    Finsupp.mul_sum]
  exact Finsupp.sum_congr fun κ _ => by
    rw [sub_eq_add_neg κ μ, weightExp_add_weight, Circle.coe_mul]; ring

omit [T2Space Γ] in
/-- **A class of a group mapped onto the torus is determined by its weights.** -/
theorem eq_of_hasPointWeights {C : τ.SplittingClass a} (hC : C.point = c)
    {y y' : equivariantK0 (1 : τ₀.FrameExtension p₀ →* (ℂ →ₐ[ℂ] ℂ))}
    (hy : y ∈ twistedClasses (τ₀.frameHom p₀) (τ₀.frameScalar p₀))
    (hy' : y' ∈ twistedClasses (τ₀.frameHom p₀) (τ₀.frameScalar p₀))
    (h : HasPointWeights a C inc F p₀ y g) (h' : HasPointWeights a C inc F p₀ y' g) : y = y' := by
  obtain ⟨S, rfl, hS⟩ := exists_toClass_eq_and_frame_eq (hC.trans (hF.proj_map p₀).symm)
  obtain ⟨s, -, -, -, hs⟩ := hF.exists_section ha ha_add ha_int
    (fun z => hrange.ge ⟨z, rfl⟩) S hS
  refine equivariantK0.eq_of_character_eq fun e => ?_
  obtain ⟨z, hz⟩ := hrange.le ⟨τ₀.frameHom p₀ e, rfl⟩
  have hk : τ₀.frameHom p₀ ((s z)⁻¹ * e) = 1 := hF.injective_inc <| by
    rw [map_mul, map_mul, map_inv, map_inv, (hs z).1, ← hz, inv_mul_cancel, map_one]
  rw [← mul_inv_cancel_left (s z) e, character_mul_of_map_eq_one hk _ hy,
    character_mul_of_map_eq_one hk _ hy', h S rfl hS (s z) z (hs z).1 (hs z).2,
    h' S rfl hS (s z) z (hs z).1 (hs z).2]

end IsPointMap

omit [IsTopologicalGroup Γ] in
/-- **The character of a weight** of a group mapped injectively onto the torus. -/
theorem exists_weightHom [T2Space G] (ha : Continuous a)
    (ha_add : ∀ z z', a (z + z') = a z * a z') (ha_int : ∀ m : ι → ℤ, a (fun i => (m i : ℝ)) = 1)
    (hker : ∀ z z', a z = a z' → ∃ m : ι → ℤ, z' = z + fun i => (m i : ℝ))
    (hinc : Continuous inc) (hinj : Function.Injective inc) (hrange : Set.range inc = Set.range a)
    (μ : ι → ℤ) :
    ∃ ν : Γ →* ℂ, Continuous ν ∧ ∀ k z, inc k = a z → ν k = weightExp μ z := by
  obtain ⟨a', ha', hac, hadd, -, hsurj⟩ :=
    exists_bodyCoordinates ha ha_add ha_int hinc hinj hrange
  choose z hz using hsurj
  have key : ∀ k v, inc k = a v → (weightExp μ (z k) : ℂ) = weightExp μ v := fun k v h => by
    obtain ⟨m, rfl⟩ := hker (z k) v ((ha' _).symm.trans ((congrArg inc (hz k)).trans h))
    rw [weightExp_add, weightExp_intCast, mul_one]
  have h0 : a 0 = 1 := by
    have h := ha_add 0 0
    rwa [add_zero, left_eq_mul] at h
  have hone : (weightExp μ (z 1) : ℂ) = 1 := by
    rw [key 1 0 (by rw [map_one, h0])]
    simp [weightExp]
  have hmul : ∀ k k', (weightExp μ (z (k * k')) : ℂ) = weightExp μ (z k) * weightExp μ (z k') :=
    fun k k' => by
    rw [key (k * k') (z k + z k') (by rw [map_mul, ha_add, ← ha', ← ha', hz, hz]),
      weightExp_add, Circle.coe_mul]
  refine ⟨MonoidHom.mk ⟨fun k => weightExp μ (z k), hone⟩ hmul, ?_, key⟩
  let B : Set (ι → ℝ) := Set.univ.pi fun _ => Set.Icc (0 : ℝ) 1
  have : CompactSpace B :=
    isCompact_iff_compactSpace.1 (isCompact_univ_pi fun _ => isCompact_Icc)
  have hsurjB : Function.Surjective fun v : B => a' v := fun k =>
    ⟨⟨fun i => Int.fract (z k i), fun i _ =>
      ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩⟩, hinj <| by
      refine (ha' _).trans (Eq.trans ?_ ((ha' (z k)).symm.trans (congrArg inc (hz k))))
      conv_rhs => rw [show z k = (fun i => Int.fract (z k i)) + fun i => (⌊z k i⌋ : ℝ) from
        funext fun i => (Int.fract_add_floor _).symm, ha_add, ha_int, mul_one]⟩
  have hcB : Continuous fun v : B => a' v := hac.comp continuous_subtype_val
  refine (hcB.isClosedMap.isQuotientMap hcB hsurjB).continuous_iff.2 ?_
  have hw : Continuous fun v : B => weightExp μ (v : ι → ℝ) :=
    (continuous_weightExp μ).comp continuous_subtype_val
  exact (continuous_subtype_val.comp hw : Continuous fun v : B => (weightExp μ v.1 : ℂ)).congr
    fun v => (key (a' v) v (ha' v)).symm

end KTheory.CompactOperatorBundle

end
