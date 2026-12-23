/-
Signs of operators that are triangular for a decomposition of the fibre.
-/
import Canon.Lemmas.FloerApplications.Signs.Stabilisation.BlockField
import Canon.Lemmas.FloerApplications.Signs.Transport.NearbySigns
import Canon.Lemmas.FloerApplications.Taubes.FramingAlgebra
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.Assembly.ZeroMapTransport
import Canon.Lemmas.FurtherProofs.SeidelSmith.Signs.Transports

/-!
# Signs and triangular operators

Let an operator on the strip be triangular for a decomposition of the fibre.  If its normal part
stays injective on the way to the normal form of a crossing, then the terms of order zero on the
normal vectors may be deformed, and the sign of a border does not change.

## Main results

* `SeidelSmith.eq_zero_of_extend_liftBorder`: the operator with a border is injective.
* `SeidelSmith.IsStraightPair.sign_liftBorder_eq_of_injective`
-/

open Set HeegaardFloer FloerAnalysis FloerAnalysis.Orientation FarFloer.Signs SingularInstanton
open scoped Manifold ContDiff

noncomputable section

namespace SeidelSmith

variable {d n m : ℕ} {e : FibreSplitting d n m} {A B : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
  {A' B' : ℝ × ℝ → (Fin m → ℂ) →L[ℝ] (Fin m → ℂ)}

/-- The normal part of an operator that is triangular for a decomposition of the fibre. -/
theorem snd_fieldOperator_of_triangular
    (hA : ∀ p ∈ HeegaardFloer.strip, A' p = blockMap e (A p) (Gauge.mulI n))
    (hB₁ : ∀ p ∈ HeegaardFloer.strip, ∀ v, B' p (e.inl v) = e.inl (B p v))
    {ξ : ℝ × ℝ → Fin m → ℂ} (hξ : ContDiffOn ℝ ∞ ξ HeegaardFloer.strip) :
    fieldOperator (fun _ => Gauge.mulI n) (fun p => e.snd.comp ((B' p).comp e.inr))
        (fun p => e.snd (ξ p)) = fun p => e.snd (fieldOperator A' B' ξ p) := by
  refine fieldOperator_comp e.snd (fun p hp v => by rw [hA p hp, snd_blockMap])
    (fun p hp v => ?_) hξ
  nth_rw 1 [← e.inl_add_inr v]
  rw [map_add, hB₁ p hp, map_add, e.snd_inl, zero_add]
  rfl

/-- An operator that is triangular for a decomposition of the fibre, with an injective normal part,
is injective where the first block is. -/
theorem eq_zero_of_extend_liftBorder
    (hA : ∀ p ∈ HeegaardFloer.strip, A' p = blockMap e (A p) (Gauge.mulI n))
    (hB₁ : ∀ p ∈ HeegaardFloer.strip, ∀ v, B' p (e.inl v) = e.inl (B p v))
    (hinj : ∀ ξ ∈ stripSections n, fieldOperator (fun _ => Gauge.mulI n)
      (fun p => e.snd.comp ((B' p).comp e.inr)) ξ = 0 → ξ = 0) {b : StripBorder d}
    (hb : b.IsFraming (fieldOperator A B) (stripSections d) (stripTargets d) (stripForms d))
    {x : (ℝ × ℝ → Fin m → ℂ) × (Fin (liftBorder e b).m → ℝ)} (hx : x.1 ∈ stripSections m)
    (h0 : Border.extend (fieldOperator A' B') (liftBorder e b).ψ (liftBorder e b).Q
      (liftBorder e b).M x = 0) : x = 0 := by
  obtain ⟨ξ, q⟩ := x
  have h1 : fieldOperator A' B' ξ = -∑ j, q j • inclSection e (b.ψ j) :=
    eq_neg_of_add_eq_zero_left (congrArg Prod.fst h0)
  have h2 : b.Q (projSection e ξ) + b.M.mulVec q = 0 := congrArg Prod.snd h0
  -- the second component
  have h3 : (fun p => e.snd (ξ p)) = 0 := by
    refine hinj _ (comp_mem_stripSections e.snd
      (fun _ hv => (e.fst_snd_mem_realVectors hv).2) hx) ?_
    rw [snd_fieldOperator_of_triangular hA hB₁ hx.1.2.1, h1]
    funext p
    simp [inclSection]
  have h4 : inclSection e (projSection e ξ) = ξ := funext fun p => by
    conv_rhs => rw [← e.inl_add_inr (ξ p), show e.snd (ξ p) = 0 from congrFun h3 p, map_zero,
      add_zero]
    rfl
  have h5 : projSection e ξ ∈ stripSections d :=
    comp_mem_stripSections e.fst (fun _ hv => (e.fst_snd_mem_realVectors hv).1) hx
  have h6 : fieldOperator A B (projSection e ξ) + ∑ j, q j • b.ψ j = 0 := by
    have h6 := fieldOperator_comp e.inl (A := A) (B := B) (A' := A') (B' := B')
      (ξ := projSection e ξ) (fun p hp v => by rw [hA p hp, blockMap_inl])
      (fun p hp v => (hB₁ p hp v).symm) h5.1.2.1
    have h7 := h6.symm.trans ((congrArg (fieldOperator A' B') h4).trans h1)
    refine eq_neg_iff_add_eq_zero.1 (funext fun p => ?_)
    have h8 := congrArg e.fst (congrFun h7 p)
    simpa [inclSection] using h8
  have h7 : b.Q 0 = 0 := by
    have h7 := hb.2.2.2.1 0 0 (sectionSubmodule d).zero_mem
    rwa [zero_smul, zero_smul] at h7
  have h8 := (isLinearMap_fieldOperator A B).map_zero
  have h9 := (hb.2.2.2.2 0 (targetSubmodule d).zero_mem 0).unique (y₁ := (projSection e ξ, q))
    (y₂ := 0) ⟨h5, Prod.ext h6 h2⟩ ⟨(sectionSubmodule d).zero_mem, ?_⟩
  · obtain ⟨h10, h11⟩ := Prod.mk_eq_zero.1 h9
    rw [← h4, h10, map_zero]
    exact Prod.ext rfl h11
  · refine Prod.ext ?_ ?_
    · simpa [Border.extend] using h8
    · simp [Border.extend, h7]

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin m → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin m → ℂ) ∞ X] {Tα Tβ : Set X} {J : EndomorphismPath 𝓘(ℝ, Fin m → ℂ) X}
  {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin m → ℂ) X)}

/-- **The sign of a border does not change with the terms of order zero on the normal vectors**, if
the normal part stays injective on the way to the normal form of a crossing. -/
theorem IsStraightPair.sign_liftBorder_eq_of_injective (h : IsStraightPair (d := m) Tα Tβ)
    (hI : IsAlmostComplexPath 𝓘(ℝ, Fin m → ℂ) (complexStructurePath (d := m) X))
    (hJ : IsTamedPath Tα Tβ J) (hJ𝒥 : J ∈ 𝒥) (o : CoherentOrientation 𝒥 Tα Tβ) {x y : ↥(Tα ∩ Tβ)}
    {φ : WhitneyClass Tα Tβ x.1 y} {r r' : StripRep m X} (hr : r.IsOver φ) (hr' : r'.IsOver φ)
    (hm : r'.map = r.map) (hf : r'.frame = r.frame) (hg : r'.coframe = r.coframe)
    (hA : ∀ p ∈ HeegaardFloer.strip, lead r J p = blockMap e (A p) (Gauge.mulI n))
    {c : Fin n → ℝ} (hc : IsGeneric c)
    (hB : ∀ p ∈ HeegaardFloer.strip, r.potential p = blockMap e (B p) (diagI c))
    (hB₁ : ∀ p ∈ HeegaardFloer.strip, ∀ v, r'.potential p (e.inl v) = e.inl (B p v))
    (hinj : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ ξ ∈ stripSections n, fieldOperator (fun _ => Gauge.mulI n)
      (fun p => (1 - τ) • diagI c + τ • e.snd.comp ((r'.potential p).comp e.inr)) ξ = 0 → ξ = 0)
    {b : StripBorder d}
    (hb : b.IsFraming (fieldOperator A B) (stripSections d) (stripTargets d) (stripForms d)) :
    (liftBorder e b).IsFraming (r'.operator J) (stripSections m) (stripTargets m) (stripForms m) ∧
      o.sign φ J r' (liftBorder e b) = o.sign φ J r (liftBorder e b) := by
  have hover := isOver_potentialSegment hr hr' hm hf
  have hreal := fun τ => (h.realises_operator hI hJ (hover τ)).1
  have hfred := fun τ => (h.realises_operator hI hJ (hover τ)).2
  have hcont : ContinuousOn (fun τ : ℝ => repLinOperator (potentialSegment r r' τ) J) (Icc 0 1) :=
    (((continuous_const.sub continuous_id).smul continuous_const).add
      (continuous_id.smul continuous_const)).continuousOn.congr fun τ _ =>
        repLinOperator_potentialSegment hJ.1 hr hr' hm hf hg τ
  have h0 : (liftBorder e b).IsFraming (r.operator J) (stripSections m) (stripTargets m)
      (stripForms m) := by
    rw [operator_eq_fieldOperator]
    exact isFraming_liftBorder e hc hA hB hb
  have hidx : ∀ τ ∈ Icc (0 : ℝ) 1,
      (repLinOperator (potentialSegment r r' τ) J).toLinearMap.index =
        ((liftBorder e b).n : ℤ) - (liftBorder e b).m := fun τ hτ => by
    rw [(realisation m).index_eq_of_continuousOn (fun τ _ => hreal τ) (fun τ _ => hfred τ) hcont hτ
      (left_mem_Icc.2 zero_le_one)]
    refine (realisation m).index_eq_of_isFraming (hreal 0) (hfred 0) ?_
    rwa [potentialSegment_zero]
  have hpot : ∀ τ p v, (potentialSegment r r' τ).potential p v =
      (1 - τ) • r.potential p v + τ • r'.potential p v := fun τ p v => rfl
  have hseg : ∀ τ ∈ Icc (0 : ℝ) 1, (liftBorder e b).IsFraming
      ((potentialSegment r r' τ).operator J) (stripSections m) (stripTargets m) (stripForms m) :=
    fun τ hτ => by
      obtain ⟨g, hg'⟩ := (realisation m).exists_framing (hreal τ) (hfred τ)
      have h1 := (realisation m).index_eq_of_isFraming (hreal τ) (hfred τ) hg'
      rw [hidx τ hτ] at h1
      refine FarFloer.Taubes.isFraming_of_injective (U0 := sectionSubmodule m)
        (T0 := targetSubmodule m) (isLinearMap_operator _ J) hg' (by omega) h0.1 h0.2.1 h0.2.2.1
        h0.2.2.2.1 fun x hx hx0 => ?_
      rw [operator_eq_fieldOperator] at hx0
      refine eq_zero_of_extend_liftBorder hA (fun p hp v => ?_) (fun ξ hξ h2 => ?_) hb hx hx0
      · rw [hpot, hB p hp, hB₁ p hp, blockMap_inl]
        module
      · refine hinj τ hτ ξ hξ (Eq.trans (funext fun p => ?_) h2)
        by_cases hp : p ∈ HeegaardFloer.strip
        · rw [fieldOperator_apply _ _ _ hp, fieldOperator_apply _ _ _ hp]
          refine congrArg₂ (· + ·) rfl ?_
          change (1 - τ) • diagI c (ξ p) + τ • e.snd (r'.potential p (e.inr (ξ p))) =
            e.snd ((potentialSegment r r' τ).potential p (e.inr (ξ p)))
          rw [hpot, hB p hp, blockMap_inr, map_add, map_smul, map_smul, e.snd_inr]
        · rw [fieldOperator_of_notMem _ _ _ hp, fieldOperator_of_notMem _ _ _ hp]
  have h₀ := hseg 0 (left_mem_Icc.2 zero_le_one)
  have h₁ := hseg 1 (right_mem_Icc.2 zero_le_one)
  have hσ := transportSign_of_framing (realisation m) (fun τ _ => hreal τ) (fun τ _ => hfred τ)
    hcont hseg
  have key := o.sign_transport φ (fun _ => J) (potentialSegment r r') (liftBorder e b)
    (liftBorder e b) 1 (fun τ _ => ⟨hJ𝒥, hover τ⟩) continuousOn_const
    (isContinuousFamily_potentialSegment hr hr' hm hf) h₀ h₁ hσ
  rw [potentialSegment_zero] at key h₀
  rw [potentialSegment_one hm hf hg] at key h₁
  exact ⟨h₁, by rw [key, one_mul]⟩

end SeidelSmith
