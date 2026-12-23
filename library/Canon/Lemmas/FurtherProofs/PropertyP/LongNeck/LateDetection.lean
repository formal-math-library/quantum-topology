/-
Late terms on the end of a half detect the cokernel of the linearised equation.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.HalfAnalysis
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.StartData
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.StartInsertions

/-!
# Detection by late terms

To a perturbation on the end of a half one adds terms in strips of tori after a given time.  The sum
does not depend on the connection on the strips after a late time.  So these terms detect the
cokernel of the linearised equation, if every component of the half meets the end.

## Main definition

* `FurtherProofs.PropertyP.TwistedHalf.lateTerms L hf Ψ T`: the terms after the time `T` in the
  strips of the columns `Ψ`.

## Main results

* `FurtherProofs.PropertyP.TwistedHalf.IsLateChange.addTerms`: still further terms.
* `FurtherProofs.PropertyP.TwistedHalf.IsLateChange.eq_zero_of_terms`: **detection**.
-/

open scoped Manifold ContDiff Quaternion Topology NNReal ENNReal RealInnerProductSpace
open Set Manifold MeasureTheory

noncomputable section

namespace FurtherProofs.PropertyP

section Slice

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N] [MeasurableSpace N]
  [BorelSpace N] [BoundarylessManifold I N] [T2Space N] [CompactSpace N]
  {G : Type*} [Group G] [MulAction G N] {q : G → ℍ[ℝ]} {f : Fin 3 → (y : N) → TangentSpace I y}
  {hf : IsLocalFrameOn I E ∞ f univ} {S : SliceTerm hf q}

/-- **The derivative of a slice term** is zero in directions which vanish off a set on which all
derivatives vanish. -/
theorem SliceTerm.deriv_eq_zero_of_forall {V : Set N} {B b : Fin 3 → N → ℍ[ℝ]}
    (hV : ∀ a i, ∀ y ∈ V, S.deriv B a i y = 0) (hB : IsConnection I q B) (hb : IsConnection I q b)
    (h0 : ∀ i, ∀ y ∉ V, b i y = 0) : S.deriv B b = 0 := by
  have := isOpenPosMeasure_frameVolume hf
  have := isLocallyFiniteMeasure_frameVolume hf
  have hd := S.isConnection_deriv hB hb
  have h1 := S.integral_inner_deriv hB hb hd
  have h2 : ∀ y, ∑ i, ⟪b i y, S.deriv B (S.deriv B b) i y⟫ = 0 := fun y =>
    Finset.sum_eq_zero fun i _ => by
      by_cases hy : y ∈ V
      · rw [hV _ i y hy, inner_zero_right]
      · rw [h0 i y hy, inner_zero_left]
  simp only [h2, integral_zero] at h1
  have hc : Continuous fun y => ∑ i, ⟪S.deriv B b i y, S.deriv B b i y⟫ :=
    continuous_finsetSum _ fun i _ => (hd i).1.continuous.inner (hd i).1.continuous
  have h3 := (hc.ae_eq_iff_eq _ continuous_const).1 ((integral_eq_zero_iff_of_nonneg
    (fun y => Finset.sum_nonneg fun i _ => real_inner_self_nonneg)
      (integrableOn_univ.1 (hc.continuousOn.integrableOn_compact isCompact_univ))).1 h1)
  exact funext₂ fun i y => inner_self_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg fun i _ =>
    real_inner_self_nonneg).1 (congrFun h3 y) i (Finset.mem_univ i))

end Slice

namespace TwistedHalf

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N] [BoundarylessManifold J N]
  [MulAction (Fin 2 → ℤˣ) N]
  {f : Fin 3 → (y : N) → TangentSpace J y} {A : N → Matrix (Fin 4) (Fin 4) ℝ} {c : N → ℍ[ℝ]}
  {L : TwistedHalf f A c} [MeasurableSpace L.toPiece] [BorelSpace L.toPiece]
  {P P' : Perturbation (I := 𝓡 4) L.toPiece.frame pairTwist}
  (hf : IsLocalFrameOn J E' ∞ f univ) {κ : Type*} {Ψ : κ → TorusColumn J N (Fin 2 → ℤˣ)} {T : ℝ}

variable (L Ψ T) in
/-- The terms after the time `T` in the strips on the end which belong to the columns `Ψ`. -/
def lateTerms : Set (FiniteTerm (𝓡 4) L.toPiece.frame pairTwist) :=
  ⋃ k, ((Ψ k).strip hf L.isProductEnd).terms pairTwist T

variable {hf}

namespace IsLateChange

/-- **Still further terms** may be added. -/
theorem addTerms (h : L.IsLateChange hf Ψ T P P') {ν : Type*} [Fintype ν]
    {R : ν → FiniteTerm (𝓡 4) L.toPiece.frame pairTwist} (hR : ∀ m, R m ∈ L.lateTerms hf Ψ T)
    (w : ν → ℝ) : L.IsLateChange hf Ψ T P (P'.addTerms (fun m => (R m).1) w) :=
  Perturbation.addTerms_induction h fun m r _ ih => by
    obtain ⟨k, a, b, ha, hR⟩ := mem_iUnion.1 (hR m)
    exact .add r hR ha ih

variable [MeasurableSpace E'] [BorelSpace E'] [MeasurableSpace N] [BorelSpace N]
  [T2Space N] [CompactSpace N] {S : SliceTerm hf pairTwist} {ht : IsTwist f pairTwist} {V : Set N}

/-- The perturbation does not depend on the connection on the strips after a late time. -/
theorem exists_isQuietOn (h : L.IsLateChange hf Ψ T P P') (hS : S.IsLoopSum ht V)
    (hP : L.IsStartTerm S V P) (hΨ : IsColumnSystem V Ψ) :
    ∃ b, ∀ k, P'.IsQuietOn (((Ψ k).strip hf L.isProductEnd).region b) := by
  have hΨ' : ∀ k k' x x', (Ψ k).coord x = (Ψ k').coord x' → k = k' := fun k k' x x' hx =>
    (hΨ.existsUnique ((Ψ k).coord x)).unique ((Ψ k).coord_mem_connectedComponent _ _)
      (hx ▸ (Ψ k').coord_mem_connectedComponent _ _)
  induction h with
  | refl =>
    refine ⟨0, fun m B a hB ha h0 => funext₂ fun i x => ?_⟩
    rcases le_or_gt (L.neckTime x) 0 with hx | hx
    · exact Perturbation.deriv_eq_zero_of_majorant hB ha (hP.majorant_eq_zero _ x hx) i
    obtain ⟨y, hy⟩ := L.isProductEnd.isNeckEnd.exists_eq x hx
    have h1 : ∀ {B}, IsConnection (𝓡 4) pairTwist B →
        IsConnection J pairTwist (sliceForm A L.neck B (L.neckTime x)) := fun hB =>
      (L.isProductEnd.isConnectionPath L.toPiece.isLocalFrameOn L.toPiece.isTwist ht hB
        (φ := fun _ => L.neckTime x) contDiff_const fun _ => hx).isConnection 0
    have h2 := S.deriv_eq_zero_of_forall (fun a i y hy => hS.deriv_eq_zero _ a i hy) (h1 hB) (h1 ha)
      fun i y hy => Finset.sum_eq_zero (s := Finset.univ)
        (f := fun k => A y i.succ k • a k (L.neck (L.neckTime x, y))) fun k _ => by
        rw [h0 k, smul_zero]
        rintro ⟨p, hp, h3⟩
        have h4 := L.neck.injOn (L.isProductEnd.mem_source (p := (Ψ m).productCoord p) hp.1)
          (L.isProductEnd.mem_source (p := (L.neckTime x, y)) hx) h3
        exact hy ((congrArg Prod.snd h4).subst (motive := (· ∈ V)) (hΨ.coord_mem m _))
    refine congrFun (eq_zero_of_sum_selfDualTurn (L.isProductEnd.turn_mem y)
      (w := fun k => P.deriv B a k x) fun i => ?_) i
    have h3 := hP.isEndTerm.deriv_eq i y hB ha hx
    rw [hy, h2] at h3
    exact h3.trans (smul_zero _)
  | @add r a b k Q R hR _ _ ih =>
    obtain ⟨b₀, hb₀⟩ := ih
    refine ⟨max b₀ b, fun m B u hB hu h0 => ?_⟩
    have h1 : R.deriv B u = 0 := by
      rcases eq_or_ne k m with rfl | hm
      · exact hR.isQuietOn (fun t ht => ht.2.trans (le_max_right _ _)) hB hu h0
      refine funext₂ fun i x => Perturbation.deriv_eq_zero_of_majorant hB hu ?_ i
      by_cases hx : x ∈ ((Ψ k).strip hf L.isProductEnd).column (Icc a b)
      · obtain ⟨p, hp, -, -, rfl⟩ := TorusStrip.exists_coord_eq_of_mem_column hx
        rw [hR.majorant_eq _ 0 p hp fun y z => ?_, R.majorant.toFun_zero, Pi.zero_apply]
        refine Finset.sum_eq_zero fun i _ => ?_
        rw [h0 i, enorm_zero]
        rintro ⟨p', hp', h3⟩
        have h4 := L.neck.injOn (L.isProductEnd.mem_source (p := (Ψ m).productCoord p') hp'.1)
          (L.isProductEnd.mem_source (p := (Ψ k).productCoord ![p 0, p 1, y, z]) hp) h3
        exact hm (hΨ' _ _ _ _ (congrArg Prod.snd h4)).symm
      · exact hR.majorant_eq_zero _ x hx
    rw [Perturbation.add_deriv, Perturbation.smul_deriv, h1, smul_zero, zero_add]
    refine hb₀ m hB hu fun i x hx => h0 i x ?_
    rintro ⟨p, hp, rfl⟩
    exact hx ⟨p, ⟨hp.1, hp.2.imp_left (le_max_left b₀ b).trans_lt⟩, rfl⟩

/-- **The late terms detect the cokernel** of the linearised equation at solutions, if every
component of the half meets the end. -/
theorem eq_zero_of_terms [Countable κ] (h : L.IsLateChange hf Ψ T P P') (hS : S.IsLoopSum ht V)
    (hP : L.IsStartTerm S V P) (hΨ : IsColumnSystem V Ψ) (hT : 1 / 2 ≤ T)
    (hL : ∀ x, ∃ y, L.neck (1, y) ∈ connectedComponent x) {C C₁ : ℝ≥0}
    (hC : IsEmbedded L.toPiece.isLocalFrameOn pairTwist C)
    (hd : DenseRange (smoothJet (twistForm pairTwist) imaginaryForms L.toPiece.isLocalFrameOn))
    {B : Fin 4 → L.toPiece → ℍ[ℝ]} (hB : IsSolution L.toPiece.isLocalFrameOn P' B)
    (hb : ∃ K, ∀ i x, ‖B i x‖ ≤ K) (hgap : HasGap (I := 𝓡 4) L.toPiece.frame pairTwist B C₁)
    {D : TwistedJets (twistForm pairTwist) imaginaryForms L.toPiece.isLocalFrameOn →L[ℝ]
      TwistedLp (twistForm pairTwist) imaginaryForms 2 (frameVolume L.toPiece.frame)}
    {v : TwistedLp (twistForm pairTwist) imaginaryForms 2 (frameVolume L.toPiece.frame)}
    (hD : IsLinearization L.toPiece.isLocalFrameOn P' B D) (hv : ∀ J, ⟪v, D J⟫ = 0)
    (hR : ∀ R ∈ L.lateTerms hf Ψ T, ⟪v, perturbationForm hB.isConnection R.2⟫ = 0) : v = 0 := by
  obtain ⟨b, hb'⟩ := h.exists_isQuietOn hS hP hΨ
  obtain ⟨N₀, hN₀⟩ := L.exists_structureFunction_le
  have hN := hΨ.smul_mem_connectedComponent fun g => (ht.contMDiff_smul g).continuous
  have h1 := h.isSlicedBy hN (hP.isSlicedBy hS hN 0) hT
  have hm : MemLp (deformationPotential L.toPiece.isLocalFrameOn B) ∞
      (frameVolume L.toPiece.frame) := memLp_top_deformationPotential
    (fun i => (hB.isConnection i).1.continuous) hN₀ hb.choose_spec
  rw [hD.eq hd (isLinearization_sliceDeriv L.toPiece.isTwist hB.isConnection hm hC hd)] at hv
  refine TorusStrip.eq_zero_of_terms (Φ := fun k => (Ψ k).strip hf L.isProductEnd)
    (b := fun _ => b) (fun k => (Ψ k).pairTwist_mul) L.isExhaustion hN₀ hb.choose_spec hgap hB h1.1
    (L.endSlicing hf hN 0).isNeckSystem (fun k g x hx => (L.endSlicing hf hN 0).time_smul k g x hx)
    hb' (fun x => ?_) hv fun k R hk => hR R (mem_iUnion_of_mem k hk)
  obtain ⟨y, hy⟩ := hL x
  obtain ⟨k, hk, -⟩ := hΨ.existsUnique y
  have h2 : (0 : ℝ) < 1 / 4 := by norm_num
  have h3 := connectedComponent_eq hk ▸ (Ψ k).coord_mem_connectedComponent 0 ![2, 0, 0]
  refine ⟨k, L.neck (1 / 4, (Ψ k).coord ![2, 0, 0]), ⟨?_, ![1 / 4, 2, 0, 0], ⟨h2, .inr ?_⟩, ?_⟩, ?_⟩
  · exact (L.isProductEnd.height (1 / 4, _) h2).trans_lt (by norm_num)
  · exact one_lt_two (α := ℝ)
  · rfl
  · exact continuous_quotient_mk'.mapsTo_connectedComponent x
      (connectedComponent_eq hy ▸ L.neck_mem_connectedComponent one_pos h2 h3)

end IsLateChange

end TwistedHalf

end FurtherProofs.PropertyP
