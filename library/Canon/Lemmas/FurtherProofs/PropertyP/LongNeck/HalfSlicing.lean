/-
The slicing of a half of a twisted space by the components of its end.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.EndTerm.LoopSum
import Canon.Lemmas.FurtherProofs.PropertyP.EndTerm.NeckSystem
import Canon.Lemmas.FurtherProofs.PropertyP.Generic.Slicing
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.LaterHalf
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.NeckUnion
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.SignPatterns
import Canon.Lemmas.FurtherProofs.PropertyP.Strip.Terms

/-!
# The slicing of a half

The components of the end of a half are necks, and the terms of the connections on the slices are
perturbations along the slices of these necks.

## Main definitions

* `FurtherProofs.PropertyP.TwistedHalf.endColumn L y`: the components of the end.
* `FurtherProofs.PropertyP.TwistedHalf.endSlicing`: the slicing.

## Main results

* `FurtherProofs.PropertyP.TwistedHalf.isEnd_endSlicing`: the end of a half with a later start.
* `FurtherProofs.PropertyP.TwistedHalf.isSlicedBy_endSlicing`: terms on the end.
* `FurtherProofs.PropertyP.TwistedHalf.isSlicedBy_endSlicing_of_isStripTerm`: terms in strips.
-/

open scoped Manifold ContDiff Quaternion Topology NNReal ENNReal
open Set Manifold

noncomputable section

namespace FurtherProofs.PropertyP

section Neck

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {ι : Type*} [Fintype ι] {e : ι → (x : M) → TangentSpace I x} {he : IsLocalFrameOn I E ∞ e univ}
  {t : M → ℝ} {N Z : Set M} {T : Set ℝ}

/-- A part of a neck which is open and closed in it. -/
theorem IsNeck.sep (h : IsNeck he t N T) (hZ : Z ⊆ N) (hZo : IsOpen Z) (hZc : IsOpen (N \ Z)) :
    IsNeck he t Z T where
  isOpen := hZo
  contMDiffOn := h.contMDiffOn.mono hZ
  sum_sq x hx := h.sum_sq x (hZ hx)
  frameDeriv_frameDeriv x i k hx := h.frameDeriv_frameDeriv x i k (hZ hx)
  isOpen_times := h.isOpen_times
  ordConnected := h.ordConnected
  mapsTo := h.mapsTo.mono_left hZ
  isCompact_inter K hK hKT := by
    convert (h.isCompact_inter K hK hKT).diff hZc using 1
    ext x
    exact ⟨fun hx => ⟨⟨hZ hx.1, hx.2⟩, fun h' => h'.2 hx.1⟩,
      fun hx => ⟨by_contra fun h' => hx.2 ⟨hx.1.1, h'⟩, hx.1.2⟩⟩

/-- A neck whose time is changed by a constant. -/
theorem IsNeck.sub_const [FiniteDimensional ℝ E] [T2Space M] [SigmaCompactSpace M]
    (h : IsNeck he t N (Ioi 0)) (s : ℝ) : IsNeck he (fun x => t x - s) N (Ioi (-s)) := by
  have h1 : IsFrameIdentification e e (OpenPartialHomeomorph.refl M) :=
    ⟨contMDiffOn_id, contMDiffOn_id, fun x _ i =>
      congrArg (fun L : TangentSpace I x →L[ℝ] TangentSpace I x => L (e i x)) mfderiv_id⟩
  have h2 := h.image (he := he) h1 (subset_univ N) (u := fun x => t x - s) (T' := Ioi (-s))
    (.inl rfl) (c := -s) (fun x _ => by simp [sub_eq_add_neg]) fun r => by
      simp [neg_lt_iff_pos_add]
  exact (image_id N) ▸ h2

end Neck

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]
  [BoundarylessManifold J N] [T2Space N] [CompactSpace N] [MulAction (Fin 2 → ℤˣ) N]
  {f : Fin 3 → (y : N) → TangentSpace J y} {A : N → Matrix (Fin 4) (Fin 4) ℝ} {c : N → ℍ[ℝ]}

namespace TwistedHalf

variable (L : TwistedHalf f A c)

/-- The component of the end over the component of a slice. -/
def endColumn (y : N) : Set L.toPiece :=
  L.neck '' (Ioi 0 ×ˢ connectedComponent y)

variable {L}

omit [FiniteDimensional ℝ E'] [IsManifold J ∞ N] [BoundarylessManifold J N] [T2Space N]
  [CompactSpace N] in
theorem neck_mem_endColumn_iff {t : ℝ} (ht : 0 < t) {y y' : N} :
    L.neck (t, y') ∈ L.endColumn y ↔ y' ∈ connectedComponent y := by
  refine ⟨?_, fun h => ⟨(t, y'), ⟨ht, h⟩, rfl⟩⟩
  rintro ⟨p, hp, h⟩
  obtain rfl : p = (t, y') := L.neck.injOn (L.isProductEnd.mem_source hp.1)
    (L.isProductEnd.mem_source ht) h
  exact hp.2

omit [FiniteDimensional ℝ E'] [IsManifold J ∞ N] [BoundarylessManifold J N] [T2Space N]
  [CompactSpace N] in
theorem neckTime_pos_of_mem_endColumn {y : N} {x : L.toPiece} (hx : x ∈ L.endColumn y) :
    0 < L.neckTime x := by
  obtain ⟨p, hp, rfl⟩ := hx
  exact (L.isProductEnd.height p hp.1).symm ▸ hp.1

theorem isNeck_endColumn (hf : IsLocalFrameOn J E' ∞ f univ) (y : N) :
    IsNeck L.toPiece.isLocalFrameOn L.neckTime (L.endColumn y) (Ioi 0) := by
  have := L.locallyConnectedSpace
  have h1 : ∀ {B : Set N}, IsOpen B → IsOpen (L.neck '' (Ioi 0 ×ˢ B)) := fun hB =>
    L.neck.isOpen_image_of_subset_source (isOpen_Ioi.prod hB) fun p hp =>
      L.isProductEnd.mem_source hp.1
  have h2 : L.neckTime ⁻¹' Ioi 0 \ L.endColumn y =
      L.neck '' (Ioi 0 ×ˢ (connectedComponent y)ᶜ) := by
    ext x
    constructor
    · rintro ⟨hx, hxy⟩
      obtain ⟨y', hy⟩ := L.isProductEnd.isNeckEnd.exists_eq x hx
      exact ⟨(L.neckTime x, y'), ⟨hx, fun h => hxy ⟨(L.neckTime x, y'), ⟨hx, h⟩, hy⟩⟩, hy⟩
    · rintro ⟨p, hp, rfl⟩
      exact ⟨(congrArg (0 < ·) (L.isProductEnd.height p hp.1)).mpr hp.1, fun h =>
        hp.2 ((neck_mem_endColumn_iff hp.1).1 h)⟩
  refine (L.isProductEnd.isProductPart.isNeck hf L.toPiece.isLocalFrameOn isOpen_Ioi
    ordConnected_Ioi).sep (fun x hx => neckTime_pos_of_mem_endColumn hx)
      (h1 isOpen_connectedComponent) (h2 ▸ h1 isClosed_connectedComponent.isOpen_compl)

variable (L) in
/-- **The slicing of a half** by the components of its end, with the time less the number `s`. -/
def endSlicing (hf : IsLocalFrameOn J E' ∞ f univ)
    (hN : ∀ (g : Fin 2 → ℤˣ) (y : N), g • y ∈ connectedComponent y) (s : ℝ) :
    Slicing (Fin 2 → ℤˣ) L.toPiece.isLocalFrameOn L.time 0 where
  index := range L.endColumn
  free := {x | L.neckTime x < 1 / 2}
  time _ x := L.neckTime x - s
  neck C := C.1
  times _ := Ioi (-s)
  isNeckSystem :=
    { isOpen := isOpen_lt L.isNeckTimeFunction.contMDiff.continuous continuous_const
      isNeck := by
        rintro ⟨_, y, rfl⟩
        exact (isNeck_endColumn hf y).sub_const s
      mem_or_exists_mem x := by
        refine (lt_or_ge (L.neckTime x) (1 / 2)).imp_right fun hx => ?_
        have h0 : 0 < L.neckTime x := one_half_pos.trans_le hx
        obtain ⟨y, hy⟩ := L.isProductEnd.isNeckEnd.exists_eq x h0
        exact ⟨⟨_, y, rfl⟩, (L.neckTime x, y), ⟨h0, mem_connectedComponent⟩, hy⟩
      eq_of_mem := by
        rintro ⟨_, y, rfl⟩ ⟨_, y', rfl⟩ _ ⟨p, hp, rfl⟩ hx
        have h1 := connectedComponent_eq ((neck_mem_endColumn_iff hp.1).1 hx)
        rw [← connectedComponent_eq hp.2] at h1
        exact Subtype.ext (congrArg (fun B => L.neck '' (Ioi 0 ×ˢ B)) h1.symm)
      smul_mem g x hx := (L.isNeckTimeFunction.smul g x).trans_lt hx
      smul_mem_neck := by
        rintro ⟨_, y, rfl⟩ g _ ⟨p, hp, rfl⟩
        refine ⟨(p.1, g • p.2), ⟨hp.1, ?_⟩, L.isProductEnd.smul g p.1 p.2 hp.1⟩
        rw [connectedComponent_eq hp.2]
        exact hN g p.2
      exists_inter_eq k := ⟨Iio (1 / 2 - s), isOpen_Iio, by
        ext x
        exact and_congr_right fun _ => sub_lt_sub_iff_right s |>.symm⟩
      isPreconnected := by
        rintro ⟨_, y, rfl⟩ O - hO' hOs
        refine IsPreconnected.image ?_ _ continuous_quotient_mk'.continuousOn
        have h1 : L.endColumn y ∩ (fun x => L.neckTime x - s) ⁻¹' O =
            L.neck '' (((· - s) ⁻¹' O ∩ Ioi 0) ×ˢ connectedComponent y) := by
          ext x
          constructor
          · rintro ⟨⟨p, hp, rfl⟩, hx⟩
            rw [mem_preimage, L.isProductEnd.height p hp.1] at hx
            exact ⟨p, ⟨⟨hx, hp.1⟩, hp.2⟩, rfl⟩
          · rintro ⟨p, ⟨⟨hp, hp0⟩, hpy⟩, rfl⟩
            refine ⟨⟨p, ⟨hp0, hpy⟩, rfl⟩, ?_⟩
            rwa [mem_preimage, L.isProductEnd.height p hp0]
        rw [h1]
        refine (IsPreconnected.prod ?_ isPreconnected_connectedComponent).image _
          (L.neck.continuousOn.mono fun p hp => L.isProductEnd.mem_source hp.1.2)
        exact ((hO'.preimage_mono fun a b h => sub_le_sub_right h s).inter
          ordConnected_Ioi).isPreconnected }
  time_smul _ g x _ := congrArg (· - s) (L.isNeckTimeFunction.smul g x)
  mem_free x hx := (L.neckTime_eq_of_time x hx).trans_lt (by norm_num)
  notMem_neck := by
    rintro ⟨_, y, rfl⟩ x hx hxy
    have h1 := neckTime_pos_of_mem_endColumn hxy
    rw [L.neckTime_eq_of_time x hx] at h1
    linarith

variable (hf : IsLocalFrameOn J E' ∞ f univ)
  (hN : ∀ (g : Fin 2 → ℤˣ) (y : N), g • y ∈ connectedComponent y)

/-- **The end of a half with a later start** in the slicing. -/
theorem isEnd_endSlicing [Nonempty N] (b : ℝ≥0) :
    (L.endSlicing hf hN (2 + b)).IsEnd (L.later b).neckTime (L.later b).neck
      fun y => ⟨_, y, rfl⟩ where
  mem_neck y ht := by
    rw [later_neck]
    exact ⟨_, ⟨by show (0 : ℝ) < _; positivity, mem_connectedComponent⟩, rfl⟩
  time_eq {t} y ht := by
    rw [later_neck]
    exact sub_eq_of_eq_add ((L.isProductEnd.height (t + 2 + b, y) (by positivity)).trans
      (add_assoc t 2 _))
  pos {x} y _ hx := lateTime_pos_iff.2 (by
    have h1 : 0 < L.neckTime x - (2 + b) := hx
    linarith)
  Ioi_subset _ := Ioi_subset_Ioi (neg_nonpos.2 (by positivity))

variable [MeasurableSpace E'] [BorelSpace E'] [MeasurableSpace N] [BorelSpace N]
  [MeasurableSpace L.toPiece] [BorelSpace L.toPiece] {hf}
  {P : Perturbation (I := 𝓡 4) L.toPiece.frame pairTwist} {S : SliceTerm hf pairTwist}
  {ht : IsTwist f pairTwist} {V : Set N} {ρ : ℝ → ℝ} {s : ℝ}

/-- **Terms on the end** are perturbations along the slices. -/
theorem isSlicedBy_endSlicing (hS : S.IsLoopSum ht V) (hP : P.IsEndTerm S L.neckTime A L.neck ρ)
    (hρ : ∀ t < 1 / 2, ρ t = 0) (hP0 : ∀ f x, L.neckTime x ≤ 0 → P.majorant.toFun f x = 0)
    (hPs : P.support ⊆ {x | 0 < L.neckTime x}) : P.IsSlicedBy (L.endSlicing hf hN s) := by
  have h1 : ∀ (t : ℝ) (φ : L.toPiece → ℝ) (b : Fin 4 → L.toPiece → ℍ[ℝ]),
      sliceForm A L.neck (fun i x => φ x • b i x) t =
        fun i y => φ (L.neck (t, y)) • sliceForm A L.neck b t i y := fun t φ b => by
    simp only [sliceForm, productForm, Finset.smul_sum, smul_comm (φ _)]
    rfl
  refine ⟨⟨fun {B b} hB hb hb0 => ?_, fun {B b φ} hB hb hφ => ?_⟩, fun x hx =>
    (L.time_eq_of_neckTime x (hPs hx)).trans_le (by norm_num)⟩ <;> funext i x
  · rcases le_or_gt (L.neckTime x) 0 with hx | hx
    · exact Perturbation.deriv_eq_zero_of_majorant hB hb (hP0 _ x hx) i
    obtain ⟨y, hy⟩ := L.isProductEnd.isNeckEnd.exists_eq x hx
    refine congrFun (eq_zero_of_sum_selfDualTurn (L.isProductEnd.turn_mem y)
      (w := fun k => P.deriv B b k x) fun i => ?_) i
    have h2 := hP.deriv_eq i y hB hb hx
    rw [hy] at h2
    rcases lt_or_ge (L.neckTime x) (1 / 2) with hx' | hx'
    · rw [h2, hρ _ hx', zero_smul]
    · have h3 : sliceForm A L.neck b (L.neckTime x) = fun i y => (0 : ℝ) • (0 : ℍ[ℝ]) :=
        funext₂ fun i y => by
          have h4 : ∀ k, b k (L.neck (L.neckTime x, y)) = 0 := fun k => hb0 k _ fun h4 =>
            (h4.trans_le hx').ne (L.isProductEnd.height (L.neckTime x, y) hx)
          simp [sliceForm, productForm, h4]
      rw [h2, h3, hS.deriv_smul (sliceForm A L.neck B (L.neckTime x)) (fun _ _ => 0)
        (φ := fun _ => 0) fun _ _ _ => rfl]
      exact (congrArg _ (zero_smul ℝ _)).trans (smul_zero _)
  · have hφb := hb.fun_smul hφ.contMDiff hφ.smul
    rcases le_or_gt (L.neckTime x) 0 with hx | hx
    · rw [Perturbation.deriv_eq_zero_of_majorant hB hφb (hP0 _ x hx) i,
        Perturbation.deriv_eq_zero_of_majorant hB hb (hP0 _ x hx) i, smul_zero]
    obtain ⟨y, hy⟩ := L.isProductEnd.isNeckEnd.exists_eq x hx
    refine sub_eq_zero.1 (congrFun (eq_zero_of_sum_selfDualTurn (L.isProductEnd.turn_mem y)
      (w := fun k => P.deriv B (fun i x => φ x • b i x) k x - φ x • P.deriv B b k x) fun i => ?_) i)
    have h2 := hP.deriv_eq i y hB hb hx
    have h3 := hP.deriv_eq i y hB hφb hx
    rw [h1, hS.deriv_smul _ _ fun y y' hy' => ?_] at h3
    · beta_reduce at h3
      rw [hy] at h2 h3
      simp only [smul_sub, Finset.sum_sub_distrib, smul_comm _ (φ x), ← Finset.smul_sum]
      rw [h3, h2, smul_comm, sub_self]
    · refine hφ.eq_of_mem ⟨_, y, rfl⟩ _ _ ((neck_mem_endColumn_iff hx).2 hy')
        ((neck_mem_endColumn_iff hx).2 mem_connectedComponent) ?_
      exact congrArg (· - s) ((L.isProductEnd.height (L.neckTime x, y') hx).trans
        (L.isProductEnd.height (L.neckTime x, y) hx).symm)

omit [MeasurableSpace E'] [BorelSpace E'] [MeasurableSpace N] [BorelSpace N] in
/-- **Terms in strips of tori** are perturbations along the slices. -/
theorem isSlicedBy_endSlicing_of_isStripTerm {Φ : TorusStrip L.toPiece.frame (Fin 2 → ℤˣ)}
    {T : Set ℝ} (hP : P.IsStripTerm Φ T) (hT : T ⊆ Ici (1 / 2)) {y : N}
    (hΦ : ∀ p : Fin 4 → ℝ, 0 < p 0 → Φ.coord p ∈ L.endColumn y ∧ L.neckTime (Φ.coord p) = p 0) :
    P.IsSlicedBy (L.endSlicing hf hN s) := by
  have h1 := hP.isSliced (L.endSlicing hf hN 0).isNeckSystem (k := ⟨_, y, rfl⟩)
    (fun p hp => ⟨(hΦ p hp).1, (sub_zero _).trans (hΦ p hp).2⟩)
    (disjoint_left.2 fun x hx hxT => by
      obtain ⟨p, hp, hpT, -, rfl⟩ := TorusStrip.exists_coord_eq_of_mem_column hxT
      exact (hT hpT).not_gt ((hΦ p hp).2.symm.trans_lt hx))
  refine ⟨⟨h1.deriv_eq_zero, fun hB hb hφ => h1.deriv_smul hB hb ⟨hφ.contMDiff, hφ.smul,
    fun k x x' hx hx' h => hφ.eq_of_mem k x x' hx hx' (congrArg (· - s) (sub_left_injective h))⟩⟩,
    fun x hx => ?_⟩
  obtain ⟨p, hp, -, -, rfl⟩ := TorusStrip.exists_coord_eq_of_mem_column (hP.support_subset hx)
  exact (L.time_eq_of_neckTime _ (hp.trans_eq (hΦ p hp).2.symm)).trans_le (by norm_num)

end TwistedHalf

end FurtherProofs.PropertyP
