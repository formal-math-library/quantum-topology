/-
Data for insertions on a half which starts late.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Count.StrataRegular
import Canon.Lemmas.FurtherProofs.PropertyP.Count.TermChange
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.HalfData
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.LateFree
import Canon.Lemmas.FurtherProofs.PropertyP.Strip.Detection

/-!
# Data on a half which starts late

A perturbation on the end of a half, further terms in strips of tori after the insertions, and
insertions with further paths are data from which the solutions on unions with this half are
counted, if the end starts late.

## Main results

* `FurtherProofs.PropertyP.TwistedHalf.isLateChange_addSum`: the further terms.
* `FurtherProofs.PropertyP.TwistedHalf.IsLateChange.exists_isCountData`: the data.
-/

open scoped Manifold ContDiff Quaternion NNReal
open Set Manifold

noncomputable section

namespace FurtherProofs.PropertyP

section Places

variable {G : Type} [Group G] {q : G → ℍ[ℝ]} {Y : Piece G q} {l : List (Place Y)} {κ ν : Type}
  {T : Type*} {C : Insertions Y.frame G (Fin l.length) κ ℂ} {W : T → Fin l.length → κ → Y → ℝ}
  {φ : T → Fin l.length → Y → ℂ} {ρ : T → ℝ} {t : T}

/-- **The changed insertions** are at the same places. -/
theorem Adjustment.isAt (L : Adjustment C ν) (hC : (C.vary (W t) (φ t)).IsAt l)
    (hφ : ∀ i, Continuous (φ t i)) (hL : ∀ i (g : G) x, L.cutoff i (g • x) = L.cutoff i x)
    (p : (Fin l.length → ν → ℝ) × (Fin l.length → ℂ)) :
    (L.insertions W φ ρ (p, t)).IsAt l where
  smul_mem_region := hC.smul_mem_region
  smul_mem_domain := hC.smul_mem_domain
  domain_subset := hC.domain_subset
  zeros_subset := hC.zeros_subset
  apply_smul i g x hx := by
    show φ t i (g • x) + (ρ t * L.cutoff i (g • x)) • p.2 i =
      φ t i x + (ρ t * L.cutoff i x) • p.2 i
    rw [hL]
    exact congrArg (· + _) (hC.apply_smul i g hx)
  isCompact i := by
    set Z := {z : ℝ × Y | z.1 ∈ Icc 0 1 ∧ z.2 ∈ C.domain i ∧
      (1 - z.1) • (l.get i).toFun z.2 + z.1 • φ t i z.2 = 0}
    set ψ : Y → ℂ := fun x => φ t i x + (ρ t * L.cutoff i x) • p.2 i
    have h1 : IsCompact (Z ∪ Icc 0 1 ×ˢ tsupport (L.cutoff i)) :=
      (hC.isCompact i).union (isCompact_Icc.prod (L.hasCompactSupport_cutoff i))
    have h2 : Z ∪ Icc 0 1 ×ˢ tsupport (L.cutoff i) ⊆ Icc 0 1 ×ˢ C.domain i :=
      union_subset (fun z hz => ⟨hz.1, hz.2.1⟩) (prod_mono_right (L.tsupport_cutoff_subset i))
    have h3 : ContinuousOn (fun z : ℝ × Y => (1 - z.1) • (l.get i).toFun z.2 + z.1 • ψ z.2)
        (Z ∪ Icc 0 1 ×ˢ tsupport (L.cutoff i)) := by
      have h4 : ContinuousOn (fun z : ℝ × Y => (l.get i).toFun z.2)
          (Z ∪ Icc 0 1 ×ˢ tsupport (L.cutoff i)) :=
        (l.get i).contMDiffOn.continuousOn.comp continuousOn_snd fun z hz =>
          hC.domain_subset i (h2 hz).2
      have h5 : Continuous ψ := (hφ i).add
        ((continuous_const.mul (L.contMDiff_cutoff i).continuous).smul continuous_const)
      exact ((continuous_const.sub continuous_fst).continuousOn.smul h4).add
        (continuous_fst.smul (h5.comp continuous_snd)).continuousOn
    convert h1.of_isClosed_subset (h3.preimage_isClosed_of_isClosed h1.isClosed
      isClosed_singleton) inter_subset_left using 1
    ext z
    refine ⟨fun hz => ⟨?_, hz.2.2⟩, fun hz => ⟨(h2 hz.1).1, (h2 hz.1).2, hz.2⟩⟩
    by_cases h4 : z.2 ∈ tsupport (L.cutoff i)
    · exact .inr ⟨hz.1, h4⟩
    · have h5 : ψ z.2 = φ t i z.2 := by simp [ψ, image_eq_zero_of_notMem_tsupport h4]
      exact .inl ⟨hz.1, hz.2.1, h5 ▸ hz.2.2⟩
  disjoint_domain := hC.disjoint_domain
  disjoint_region := hC.disjoint_region

end Places

namespace TwistedHalf

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N] [BoundarylessManifold J N]
  [MulAction (Fin 2 → ℤˣ) N]
  {f : Fin 3 → (y : N) → TangentSpace J y} {A : N → Matrix (Fin 4) (Fin 4) ℝ} {c : N → ℍ[ℝ]}
  {hf : IsLocalFrameOn J E' ∞ f univ} {L : TwistedHalf f A c} {V : Set N}
  [MeasurableSpace L.toPiece] [BorelSpace L.toPiece]
  {P Q : Perturbation (I := 𝓡 4) L.toPiece.frame pairTwist} {κ : Type*}
  {Ψ : κ → TorusColumn J N (Fin 2 → ℤˣ)} {T : ℝ}

/-- **Multiples of terms in the strips** may be added. -/
theorem isLateChange_addSum {w : FiniteTerm (𝓡 4) L.toPiece.frame pairTwist →₀ ℝ}
    (hw : ↑w.support ⊆ ⋃ k, ((Ψ k).strip hf L.isProductEnd).terms pairTwist T) :
    L.IsLateChange hf Ψ T P (P.addSum w) :=
  Perturbation.addTerms_induction (p := fun Q => L.IsLateChange hf Ψ T P Q) .refl
    fun m r Q hQ => by
      obtain ⟨k, a, b, ha, hR⟩ := mem_iUnion.1 (hw m.2)
      exact .add r hR ha hQ

variable [MeasurableSpace E'] [BorelSpace E'] [MeasurableSpace N] [BorelSpace N]
  {S : SliceTerm hf pairTwist}

namespace IsStartTerm

variable (hP : L.IsStartTerm S V P)
include hP

omit [BoundarylessManifold J N] in
theorem support_subset : P.support ⊆ {x | 0 < L.neckTime x} := fun x hx => by
  rw [hP.support_eq] at hx
  exact not_le.1 fun h => hx fun h' => absurd (h'.trans h) (by norm_num)

omit [BoundarylessManifold J N] in
/-- The perturbation on the end only depends on the connection on the end. -/
theorem hasDomain : P.HasDomain {x | L.time x ≤ 0} := fun u v huv => funext fun x => by
  rcases le_or_gt (L.neckTime x) 0 with hx | hx
  · rw [hP.majorant_eq_zero u x hx, hP.majorant_eq_zero v x hx]
  · refine hP.isEndTerm.isLocalOver u v x fun y hy => huv ?_
    have h1 : 0 < L.neckTime y := by
      by_contra! h1
      have h2 : max 0 (L.neckTime y) = max 0 (L.neckTime x) := hy
      rw [max_eq_left h1, max_eq_right hx.le] at h2
      exact hx.ne h2
    exact (L.time_eq_of_neckTime y h1).trans_le (by norm_num)

end IsStartTerm

variable [CompactSpace N] [T2Space N] {ht : IsTwist f pairTwist}

/-- The perturbation on the end depends on the connection along the slices. -/
theorem IsStartTerm.isSlicedBy (hP : L.IsStartTerm S V P) (hS : S.IsLoopSum ht V)
    (hN : ∀ (g : Fin 2 → ℤˣ) (y : N), g • y ∈ connectedComponent y) (s : ℝ) :
    P.IsSlicedBy (L.endSlicing hf hN s) :=
  isSlicedBy_endSlicing hN hS hP.isEndTerm (fun _ ht => startCut_eq_zero ht.le)
    hP.majorant_eq_zero hP.support_subset

/-- **Data on a half which starts late**: the perturbation with further terms after the time `T` and
adjusted insertions before this time. -/
theorem IsLateChange.exists_isCountData [Finite κ] [Nonempty N] (hQ : L.IsLateChange hf Ψ T P Q)
    (hP : L.IsStartTerm S V P) (hS : S.IsLoopSum ht V) (hΨ : IsColumnSystem V Ψ) (hV : IsOpen V)
    (hVG : ∀ (g : Fin 2 → ℤˣ), ∀ y ∈ V, g • y ∈ V) (hT : 1 / 2 ≤ T) {l : List (Place L.toPiece)}
    {μ ν : Type} {C : Insertions L.toPiece.frame (Fin 2 → ℤˣ) (Fin l.length) μ ℂ}
    (hC : C.IsAdmissible P) (hCl : C.IsAt l) (hCr : ∀ i k, (C.path i k).RunsIn (C.region i))
    (hCT : ∀ i, ∀ x ∈ C.region i, L.neckTime x < T) (D : Adjustment C ν)
    (hD : ∀ i (g : Fin 2 → ℤˣ) x, D.cutoff i (g • x) = D.cutoff i x)
    (p : (Fin l.length → ν → ℝ) × (Fin l.length → ℂ)) {Λ : Type*} (t : Λ) :
    ∃ b₀ : ℝ≥0, ∀ b ≥ b₀, (L.later b).IsCountData S V l Q
      (D.insertions (fun _ => C.weight) (fun _ => C.place) (fun _ => 1) (p, t)) := by
  have hN := hΨ.smul_mem_connectedComponent fun g => (ht.contMDiff_smul g).continuous
  obtain ⟨b₁, h1⟩ := hQ.exists_isEndTerm hP.isEndTerm fun t ht => startCut_eq_one ht
  obtain ⟨W, hW, b₂, h2⟩ := hQ.exists_isFreeHalf hP hΨ hV hVG (one_half_pos.trans_le hT)
  have h3 : ∀ i, ∀ x ∈ C.region i, x ∈ L.startPart V := fun i x hx => not_not.1 fun h =>
    disjoint_left.1 (hC.disjoint_support i) hx (hP.support_eq ▸ h)
  have h4 : C.IsAdmissible Q := ⟨hC.isOpen_region, hC.isOpen_domain, hC.domain_subset, fun i =>
    disjoint_left.2 fun x hx hxQ => by
      obtain ⟨r, hr⟩ := hQ.exists_support_subset
      refine (hr hxQ).elim (disjoint_left.1 (hC.disjoint_support i) hx) fun h => ?_
      obtain ⟨k, hk⟩ := mem_iUnion.1 h
      obtain ⟨y, hy, hyT, rfl⟩ := TorusStrip.exists_coord_eq_of_mem_beam hk
      exact (hCT i _ hx).not_ge (hyT.1.trans_eq (neckTime_strip k hy).symm),
    hC.isTransportWeight, hC.point_mem, hC.contMDiff_place⟩
  exact ⟨max b₁ b₂, fun b hb =>
  { isEndTerm := h1 b ((le_max_left _ _).trans hb)
    exists_hasDomain := ⟨0, hQ.hasDomain le_rfl hP.hasDomain⟩
    exists_isSlicedBy := ⟨0, _, _, isEnd_endSlicing hf hN b,
      hQ.isSlicedBy hN (hP.isSlicedBy hS hN _) hT⟩
    isAdmissible := D.isAdmissible (W := fun _ => C.weight) (φ := fun _ => C.place) (t := t) h4 p
    isAt := D.isAt (W := fun _ => C.weight) (φ := fun _ => C.place) (t := t) hCl
      (fun i => (hC.contMDiff_place i).continuous) hD p
    runsIn := fun i => Sum.rec (hCr i) (D.runsIn i)
    exists_region_subset := ⟨lateTime (T - b), fun i x hx =>
      monotone_lateTime (sub_le_sub_right (hCT i x hx).le _)⟩
    exists_isFreePart := ⟨W, h2 b ((le_max_right _ _).trans hb), fun i x hx =>
      hW x (h3 i x (hC.domain_subset i hx)) (hCT i x (hC.domain_subset i hx))⟩ }⟩

end TwistedHalf

end FurtherProofs.PropertyP
