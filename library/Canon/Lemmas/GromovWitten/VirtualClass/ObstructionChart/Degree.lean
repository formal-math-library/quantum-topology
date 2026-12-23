/-
The number of sheets of a chart of an obstruction theory.
-/
import Canon.Lemmas.GromovWitten.VirtualClass.ObstructionChart.Euler

/-!
# The number of sheets

The zeros of the section of a chart of an obstruction theory are an étale cover of an open part of
the space.  Over a point of the base only zero vectors lie, so the number of sheets is determined by
the orders of the groups of automorphisms.  All charts at the same points have equally many sheets.

## Main results

* `GromovWitten.ObstructionChart.degree_eq_finsum`: the number of sheets.
* `GromovWitten.ObstructionChart.degree_eq`: charts at the same points.
-/

open Set StableMappingClass.Moduli StableMappingClass.Recon

noncomputable section

namespace GromovWitten

attribute [local instance] nonzeroSeqAction

variable {M B : Type} [TopologicalSpace M] [MulAction (Unit → ℂˣ) M] [TopologicalSpace B] {D : ℕ}
  {chart : B → OrbifoldChart D B}

/-- The part of the homotopy quotient off a set of fixed points. -/
theorem toHomotopyQuotient_mem_image_notMem {F : Set M} (hF : ∀ t : Unit → ℂˣ, ∀ x ∈ F, t • x = x)
    {p : M × (Unit → NonzeroSeq)} :
    toHomotopyQuotient p ∈ toHomotopyQuotient '' {p | p.1 ∉ F} ↔ p.1 ∉ F := by
  refine ⟨fun ⟨q, hq, h⟩ hp => hq ?_, fun h => mem_image_of_mem _ h⟩
  obtain ⟨t, rfl⟩ := toOrbitSpace_eq_iff.1 h
  change t.1 • p.1 ∈ F
  rwa [hF t.1 _ hp]

/-- Every sequence has roots. -/
theorem surjective_seqPow {k : ℕ} (hk : 0 < k) : Function.Surjective (seqPow k) := fun v => by
  choose r hr using fun i => IsAlgClosed.exists_pow_nat_eq (v.1 i) hk
  have h (i) : ‖r i‖ ≤ 1 + ‖v.1‖ := by
    rcases le_total ‖r i‖ 1 with h | h
    · exact h.trans (le_add_of_nonneg_right (norm_nonneg _))
    · refine (le_self_pow₀ h hk.ne').trans ?_
      rw [← norm_pow, hr]
      exact (v.1.norm_coe_le_norm i).trans (le_add_of_nonneg_left zero_le_one)
  let u : BoundedContinuousFunction ℕ ℂ := .ofNormedAddCommGroupDiscrete r _ h
  have hu : u ^ k = v.1 := BoundedContinuousFunction.ext hr
  exact ⟨⟨u, fun h0 => v.2 (by rw [← hu, h0, zero_pow hk.ne'])⟩, Subtype.ext hu⟩

/-- The automorphisms of a zero vector are those of the point. -/
theorem Orbibundle.stabilizerCard_zero {v : ℕ} {w : Fin v → ℕ} (E : Orbibundle chart w) (b : B) :
    E.stabilizerCard (E.zero b) = Nat.card (chart b).G := by
  have h : (E.exists_eq (E.zero b)).choose = 0 :=
    (E.toFun_mem_range_zero (E.chartAt _).zero_mem).1
      ⟨b, (E.exists_eq (E.zero b)).choose_spec.symm⟩
  refine (Nat.card_congr (Equiv.subtypeUnivEquiv fun γ => ?_)).trans
    (congrArg (fun b => Nat.card (chart b).G) (E.proj_zero b))
  rw [h, map_zero]

namespace ObstructionChart

variable {aut : M → ℕ} {i : C(B, M)} (K K' : ObstructionChart aut chart i)

/-- Every object has finitely many preimages. -/
theorem finite_preimage (x : K.domain) : (K.toSpace ⁻¹' {K.toSpace x}).Finite := by
  by_contra h
  have h0 : (K.degree : ℚ) ≠ 0 := Nat.cast_ne_zero.2 K.degree_pos.ne'
  have ha : (aut (K.toSpace x) : ℚ) ≠ 0 := fun ha => h0 <| by
    simp [← K.finsum_div_stabilizerCard x, ha]
  refine h0 ((K.finsum_div_stabilizerCard x).symm.trans (finsum_mem_eq_zero_of_infinite ?_))
  refine Set.Infinite.mono (fun y hy => ⟨hy, div_ne_zero ha (Nat.cast_ne_zero.2 ?_)⟩) h
  have : Nonempty {γ : (chart (K.deformations.proj y.1)).G //
    (K.deformations.chartAt (K.deformations.proj y.1)).rep γ
      (K.deformations.exists_eq y.1).choose = (K.deformations.exists_eq y.1).choose} :=
    ⟨1, by rw [map_one]; rfl⟩
  exact Nat.card_pos.ne'

variable [T2Space B]

/-- Only the zero vectors lie over fixed points of the space. -/
theorem mem_range_zero_of_toSpace {y : K.domain}
    (h : ∀ t : Unit → ℂˣ, t • K.toSpace y = K.toSpace y) : y.1 ∈ range K.deformations.zero := by
  have : T2Space K.action.Space := K.deformations.t2Space
  have : Finite ↥(K.toSpace ⁻¹' {K.toSpace y}) := K.finite_preimage y
  let f (θ : ℝ) : ↥(K.toSpace ⁻¹' {K.toSpace y}) :=
    ⟨(fun _ => Circle.toUnits (Circle.exp θ) : Unit → ℂˣ) • y, (K.toSpace_smul _ y).trans (h _)⟩
  have hu : Continuous fun θ : ℝ => Circle.toUnits (Circle.exp θ) :=
    Units.isEmbedding_val₀.continuous_iff.2 (continuous_subtype_val.comp Circle.exp.continuous)
  have hf : Continuous f := ((K.action.continuous_act.comp (hu.prodMk continuous_const)).subtype_mk
    _).subtype_mk _
  refine K.eq_zero_of_act y.1 fun t ht => ?_
  obtain ⟨θ, hθ⟩ := Circle.exp_surjective ⟨t, mem_sphere_zero_iff_norm.2 ht⟩
  obtain rfl : Circle.toUnits (Circle.exp θ) = t := Units.ext (congrArg Subtype.val hθ)
  refine (congrArg (fun z : ↥(K.toSpace ⁻¹' {K.toSpace y}) => z.1.1)
    (PreconnectedSpace.constant inferInstance hf (x := θ) (y := 0))).trans ?_
  exact (congrArg (K.action.act · y.1) (by rw [Circle.exp_zero, map_one])).trans
    (K.action.one_act y.1)

/-- **The number of sheets** is determined by the orders of the groups of automorphisms. -/
theorem degree_eq_finsum (b : B) :
    (K.degree : ℚ) = ∑ᶠ b' ∈ i ⁻¹' {i b}, (aut (i b) : ℚ) / Nat.card (chart b').G := by
  have h := K.finsum_div_stabilizerCard ⟨K.deformations.zero b, K.zero_mem b⟩
  rw [K.toSpace_zero] at h
  rw [← h]
  refine (finsum_mem_eq_of_bijOn (fun b' => (⟨K.deformations.zero b', K.zero_mem b'⟩ : K.domain))
    ⟨fun b' hb' => (K.toSpace_zero b').trans hb', fun b₁ _ b₂ _ h => ?_, fun y hy => ?_⟩
      fun b' _ => ?_).symm
  · rw [← K.deformations.proj_zero b₁, ← K.deformations.proj_zero b₂]
    exact congrArg (fun y : K.domain => K.deformations.proj y.1) h
  · obtain ⟨b', hb'⟩ := K.mem_range_zero_of_toSpace (y := y) fun t => by rw [hy, K.smul_apply]
    obtain rfl : (⟨K.deformations.zero b', K.zero_mem b'⟩ : K.domain) = y := Subtype.ext hb'
    exact ⟨b', (K.toSpace_zero b').symm.trans hy, rfl⟩
  · rw [K.deformations.stabilizerCard_zero]

/-- **Charts at the same points** have equally many sheets. -/
theorem degree_eq [Nonempty B] : K.degree = K'.degree :=
  Nat.cast_injective ((K.degree_eq_finsum (Classical.arbitrary B)).trans
    (K'.degree_eq_finsum _).symm)

end ObstructionChart

end GromovWitten
