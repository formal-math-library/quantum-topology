/-
Insertions on twisted spaces are brought into general position by small changes.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Count.Analysis
import Canon.Lemmas.FurtherProofs.PropertyP.Count.LoopAdjustable
import Canon.Lemmas.FurtherProofs.PropertyP.Count.LoopAdjustment
import Canon.Lemmas.FurtherProofs.PropertyP.Count.StrataRegular
import Canon.Lemmas.FurtherProofs.PropertyP.Count.TubeFamily
import Canon.Lemmas.FurtherProofs.PropertyP.Index.SpaceIndex
import Canon.Lemmas.FurtherProofs.PropertyP.Mu.FiniteInsertions

/-!
# General position on twisted spaces

Small terms on an end and small changes of the insertions bring an equation with insertions into
general position, if the regions of the insertions contain enough loops.

## Main result

* `FurtherProofs.PropertyP.exists_isInGeneralPosition_near`
-/

open scoped Manifold ContDiff Quaternion Topology ENNReal NNReal
open Set Manifold Function MeasureTheory Filter

noncomputable section

namespace FurtherProofs.PropertyP

variable {X : TwistedSpace}

namespace Perturbation

variable {P P' R : Perturbation (I := 𝓡 4) X.frame pairTwist} {B ε : ℝ}

/-- Small multiples of finitely many terms. -/
theorem isNearTo_addTerms {ν : Type*} [Fintype ν]
    {R : ν → Perturbation (I := 𝓡 4) X.frame pairTwist} {β : ν → ℝ}
    (hR : ∀ m, (R m).IsNearTo 0 (β m)) (hβ : ∀ m, 0 ≤ β m) (w : ν → ℝ) :
    (P.addTerms R w).IsNearTo P (∑ m, |w m| * β m) := by
  have h : ∀ l : List ν, (l.foldr (fun m P' => w m • R m + P') P).IsNearTo P
      (l.map fun m => |w m| * β m).sum := fun l => by
    induction l with
    | nil => exact fun A _ i => by simp
    | cons m l ih =>
      exact ((hR m).smul (w m)).add.trans ih (mul_nonneg (abs_nonneg _) (hβ m))
        (List.sum_nonneg (by simp; exact fun a _ => mul_nonneg (abs_nonneg _) (hβ a)))
  rw [← Finset.sum_map_toList]
  exact h _

/-- Multiples of finitely many terms on an end. -/
theorem IsExtended.addTerms {k : Fin X.card} {T : ℝ} (h : P.IsExtended k T P') {ν : Type*}
    [Fintype ν] {R : ν → FiniteTerm (𝓡 4) X.frame pairTwist}
    (hR : ∀ m, R m ∈ (X.ends k).terms pairTwist T) (w : ν → ℝ) :
    P.IsExtended k T (P'.addTerms (fun m => (R m).1) w) :=
  addTerms_induction h fun m c _ h => h.add c (hR m)

end Perturbation

variable (X) in
/-- **General position** is reached by small terms on an end and small changes of the insertions. -/
theorem exists_isInGeneralPosition_near (hX : X.IsConnected) (B : ℝ) (m : ℕ) :
    ∃ E₀, ∀ {P : Perturbation (I := 𝓡 4) X.frame pairTwist} {r T T' : ℝ}
      {S : Slicing (Fin 2 → ℤˣ) X.isLocalFrameOn X.time r} {ι κ : Type} [Fintype ι] [Fintype κ]
      {C : Insertions X.frame (Fin 2 → ℤˣ) ι κ ℂ} {O L : ι → Set X},
      P.HasCompactDomain → P.IsNearTo 0 B → P.IsSlicedBy S →
      (∀ x ∈ P.support, X.time x ∉ Icc T T') → Fintype.card ι = m → C.IsAdmissible P →
      C.HasTubes O L E₀ T T' → (∀ i, ∀ x ∈ C.domain i, C.place i x = 0 → x ∈ L i) →
      ∀ T₁, ∀ ε > 0, ∀ k, ∃ (ν : Type) (_ : Fintype ν)
        (P' : Perturbation (I := 𝓡 4) X.frame pairTwist)
        (γ : ∀ i, ν → PathSystem X.frame (Fin 2 → ℤˣ) (C.base i)) (v : ι → ν → X → ℝ)
        (p : ι → X → ℂ), P.IsExtended k T₁ P' ∧ P'.IsNearTo P ε ∧
        ((C.addPaths γ).vary (fun i => Sum.elim (C.weight i) (v i)) p).IsAdmissible P' ∧
        IsInGeneralPosition X.isLocalFrameOn P'
          ((C.addPaths γ).vary (fun i => Sum.elim (C.weight i) (v i)) p) ∧
        ∀ i, (∀ k, (γ i k).RunsIn (C.region i)) ∧ (∀ x, ∑ k, |v i k x| ≤ ε) ∧
          (∀ x, ‖p i x - C.place i x‖ ≤ ε) ∧
          ∀ (g : Fin 2 → ℤˣ) x, C.place i (g • x) = C.place i x → p i (g • x) = p i x := by
  obtain ⟨c₀, hc₀⟩ := X.exists_index_solution_eq hX.1
  refine ⟨2 * Real.pi ^ 2 * (2 * m - c₀) + (3 * B.toNNReal + 1 : ℝ≥0) ^ 2,
    fun {P r T T' S ι κ _ _ C O L} hdom hB hS hsupp hm hC hO hL T₁ ε hε k => ?_⟩
  subst hm
  have := hX.preconnectedSpace
  have : Fact (IsTwist X.frame pairTwist) := ⟨X.isTwist⟩
  obtain ⟨C₁, hC₁⟩ := X.exists_isEmbedded
  obtain ⟨V, hV⟩ := X.isEndSystem.exists_frameVolume_le X.isLocalFrameOn
  obtain ⟨χ, hχ⟩ := X.isExhaustion.exists_isSlowCutoff X.isEndSystem.smul hV
  have hfam := hO.isLoopFamily (Λ := Fin 0 → ℝ) (K := univ) (isPerturbationPath_const P)
    (fun m => m.elim0) (fun m => m.elim0) (fun _ => hS) (fun _ => hdom)
    ⟨_, lt_add_one _, fun _ _ => hB.isBoundedBy⟩ (fun _ => hsupp) (hC.isFamily 2) hC.isOpen_domain
    hC.domain_subset (fun i _ => hC.disjoint_support i) fun _ _ => hL
  obtain ⟨n, Λ, hΛ, hΛG, hΛ1, hΛs⟩ := hO.exists_adjustment hC.isOpen_domain
  set T₀ := max (max T₁ T') (max r 0) + 1 with hT₀
  have hT₁ : max T₁ T' < T₀ := (le_max_left _ _).trans_lt (lt_add_one _)
  have hrT : max r 0 < T₀ := (le_max_right _ _).trans_lt (lt_add_one _)
  have h1 := hfam.isAdjustable (T₀ := T₀) (ρ := fun _ => 1) (L := Λ)
    (hN := X.exists_structureFunction_le) (hC₁ := hC₁) (hd := X.denseRange_smoothJet)
    X.isEndSystem k hasNoInvariants_pairTwist X.isComplexField (fun _ _ _ _ => hc₀) le_rfl
    (fun _ => hS.later (le_max_left r 0)) (le_max_right r 0) hrT ((le_max_right _ _).trans_lt hT₁)
    contDiff_const isCompact_univ (fun _ _ h => absurd h one_ne_zero)
    (fun _ _ i x hx h0 => (hΛ1 i).filter_mono (nhds_le_nhdsSet (hL i x hx h0)))
    fun A hA hE hE' hA' => hΛs A ⟨hA, hE, hE', hA'⟩
  set 𝒜 : Set ((Fin 0 → ℝ) → Perturbation (I := 𝓡 4) X.frame pairTwist) :=
    {P' | IsTermChange ((X.ends k).terms pairTwist T₀) (fun _ => P) (fun _ => 1) univ
      (3 * B.toNNReal + 1) P' ∧ ∃ ε' < ε, 0 ≤ ε' ∧ ∀ t, P.IsExtended k T₀ (P' t) ∧
        (P' t).IsNearTo P ε'}
  have h2 := h1.subset (𝒜' := 𝒜) (fun P' hP' => hP'.1) fun {P' R} hP' hR => by
    obtain ⟨h2, ε', hε', h0, h3⟩ := hP'
    have h4 : ∀ m : R, ∃ β ≥ 0, m.1.1.IsNearTo 0 β := fun m => by
      obtain ⟨b, hb⟩ := X.isEndSystem.toIsTorusTime.exists_support_subset
        ((le_max_right r 0).trans_lt hrT) (hR m.2)
      obtain ⟨β, hβ⟩ := Perturbation.exists_isNearTo_zero fun x hx => (hb hx).2
      exact ⟨max β 0, le_max_right _ _, hβ.mono (le_max_left _ _)⟩
    choose β hβ0 hβ using h4
    have h5 : ∀ᶠ w : R → ℝ in 𝓝 0, ∑ m, |w m| * β m + ε' < ε :=
      (Continuous.continuousAt (by fun_prop)).eventually_lt continuousAt_const (by simpa)
    filter_upwards [h1.termFamily_mem h2 hR, h5] with w hw hw'
    have h6 : 0 ≤ ∑ m, |w m| * β m :=
      Finset.sum_nonneg fun m _ => mul_nonneg (abs_nonneg _) (hβ0 m)
    refine ⟨hw, _, hw', add_nonneg h6 h0, fun t => ⟨(h3 t).1.addTerms (fun m => hR m.2) _, ?_⟩⟩
    simp only [termFamily, one_smul]
    exact (Perturbation.isNearTo_addTerms hβ hβ0 w).trans (h3 t).2 h6 h0
  have hadm : ∀ P' ∈ 𝒜, ∀ t ∈ univ, (C.vary C.weight C.place).IsAdmissible (P' t) :=
    fun P' hP' t _ => { hC with disjoint_support := fun i => h2.disjoint_support i t hP' }
  choose β hβ using fun i k => (hΛ i k).exists_bound_of_continuous
    ((Λ.isTransportWeight i).contMDiff k).continuous
  choose γ hγ using fun i => (Λ.hasCompactSupport_cutoff i).exists_bound_of_continuous
    (Λ.contMDiff_cutoff i).continuous
  have hU : ∀ᶠ p : (ι → Fin n → ℝ) × (ι → ℂ) in 𝓝 0, ∀ i,
      ∑ k, |p.1 i k| * β i k < ε ∧ γ i * ‖p.2 i‖ < ε := eventually_all.2 fun i =>
    ((Continuous.continuousAt (by fun_prop)).eventually_lt continuousAt_const (by simpa)).and
      ((Continuous.continuousAt (by fun_prop)).eventually_lt continuousAt_const (by simpa))
  obtain ⟨P', hP', p, hp, hgen⟩ := h2.exists_isInGeneralPosition (P := fun _ => P)
    ⟨.refl (fun _ => hdom) ⟨_, lt_add_one _, fun _ _ => hB.isBoundedBy⟩, 0, hε, le_rfl,
      fun _ => ⟨.refl, fun A _ i => by simp⟩⟩ hχ X.isExhaustion (by simp) hadm hU
  have h3 := Λ.isAdmissible (W := fun _ => C.weight) (φ := fun _ => C.place) (ρ := fun _ => 1)
    (t := (0 : Fin 0 → ℝ)) (hadm P' hP' 0 (mem_univ _)) p
  have h4 := hgen 0 (mem_univ _)
  rw [Λ.insertions_of_const] at h3 h4
  obtain ⟨-, ε', hε', -, hP'⟩ := hP'
  refine ⟨Fin n, inferInstance, P' 0, Λ.path, fun i k x => p.1 i k * Λ.weight i k x, _,
    (hP' 0).1.mono ((le_max_left T₁ T').trans hT₁.le), (hP' 0).2.mono hε'.le, h3, h4,
    fun i => ⟨Λ.runsIn i, fun x => ?_, fun x => ?_, fun g x hx => ?_⟩⟩
  · refine (Finset.sum_le_sum fun k _ => ?_).trans (hp i).1.le
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hβ i k x) (abs_nonneg _)
  · rw [add_sub_cancel_left, norm_smul]
    exact (mul_le_mul_of_nonneg_right (hγ i x) (norm_nonneg _)).trans (hp i).2.le
  · simp only [hx, hΛG]

end FurtherProofs.PropertyP
