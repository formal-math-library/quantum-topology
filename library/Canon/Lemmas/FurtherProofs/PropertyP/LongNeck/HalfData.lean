/-
Data for insertions on the halves of a twisted space with a neck.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Count.Number
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.AppendPlaces
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.CarriedEnd
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.FreeUnion
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.GluePerturbation
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.MappedInsertions
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.SlicingUnion

/-!
# Data on the halves

A perturbation and insertions on each half of a twisted space with a long neck, where the
perturbation is given on the neck by the connections along the slices, are parts of a perturbation
and insertions on the whole space.  The latter have the properties from which the number of
solutions is computed.

## Main definition

* `FurtherProofs.PropertyP.TwistedHalf.IsCountData L S V l P C`: data on a half.

## Main results

* `FurtherProofs.PropertyP.TwistedHalf.exists_perturbation_union`: the perturbation on a union.
* `FurtherProofs.PropertyP.TwistedHalf.IsCountData.exists_union`: the data on the union.
-/

open scoped Manifold ContDiff Quaternion NNReal
open Set Manifold

noncomputable section

namespace FurtherProofs.PropertyP

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N] [MeasurableSpace N]
  [BorelSpace N] [MulAction (Fin 2 → ℤˣ) N]
  {f : Fin 3 → (y : N) → TangentSpace J y} {A : N → Matrix (Fin 4) (Fin 4) ℝ} {c : N → ℍ[ℝ]}
  {hf : IsLocalFrameOn J E' ∞ f univ} {κ : Type}

/-- The perturbation `P` and the insertions `C` on the half `L` are at the places `l`, and they may
be joined to those on another half: on the end the perturbation is the term `S` of the connections
on the slices, which vanishes on `V`, and the insertions do not meet the end far out. -/
structure TwistedHalf.IsCountData (L : TwistedHalf f A c) [MeasurableSpace L.toPiece]
    [BorelSpace L.toPiece] (S : SliceTerm hf pairTwist) (V : Set N) (l : List (Place L.toPiece))
    (P : Perturbation (I := 𝓡 4) L.toPiece.frame pairTwist)
    (C : Insertions L.toPiece.frame (Fin 2 → ℤˣ) (Fin l.length) κ ℂ) : Prop where
  isEndTerm : P.IsEndTerm S L.neckTime A L.neck fun _ => 1
  exists_hasDomain : ∃ r, P.HasDomain {x | L.time x ≤ r}
  exists_isSlicedBy : ∃ (r : ℝ) (S : Slicing (Fin 2 → ℤˣ) L.toPiece.isLocalFrameOn L.time r)
    (n : N → S.index), S.IsEnd L.neckTime L.neck n ∧ P.IsSlicedBy S
  isAdmissible : C.IsAdmissible P
  isAt : C.IsAt l
  runsIn (i : Fin l.length) (k : κ) : (C.path i k).RunsIn (C.region i)
  exists_region_subset : ∃ r, ∀ i, C.region i ⊆ {x | L.neckTime x ≤ r}
  exists_isFreePart : ∃ W, L.IsFreeHalf V P W ∧ ∀ i, C.domain i ⊆ W

variable {L : TwistedHalf f A c} {R : TwistedHalf (fun i y => -f i y) (fun y => -A y) c}
  [MeasurableSpace L.toPiece] [BorelSpace L.toPiece] [MeasurableSpace R.toPiece]
  [BorelSpace R.toPiece] {hf' : IsLocalFrameOn J E' ∞ (fun i y => -f i y) univ}
  {S : SliceTerm hf pairTwist} {S' : SliceTerm hf' pairTwist} {V : Set N}
  {l : List (Place L.toPiece)} {m : List (Place R.toPiece)}
  {P₁ : Perturbation (I := 𝓡 4) L.toPiece.frame pairTwist}
  {P₂ : Perturbation (I := 𝓡 4) R.toPiece.frame pairTwist}
  {C₁ : Insertions L.toPiece.frame (Fin 2 → ℤˣ) (Fin l.length) κ ℂ}
  {C₂ : Insertions R.toPiece.frame (Fin 2 → ℤˣ) (Fin m.length) κ ℂ}

/-- **The perturbation on a union.** -/
theorem TwistedHalf.exists_perturbation_union (hS : ∀ B, S'.toFun (-B) = S.toFun B)
    (hS' : ∀ B b, S'.deriv (-B) (-b) = S.deriv B b)
    (hP₁ : P₁.IsEndTerm S L.neckTime A L.neck fun _ => 1)
    (hP₂ : P₂.IsEndTerm S' R.neckTime (fun y => -A y) R.neck fun _ => 1)
    (hd₁ : ∃ r, P₁.HasDomain {x | L.time x ≤ r}) (hd₂ : ∃ r, P₂.HasDomain {x | R.time x ≤ r})
    {D : ℝ≥0} (hD : ∀ t, |deriv halfCut t| ≤ D) {X : TwistedSpace}
    {i : OpenPartialHomeomorph L.toPiece X} {k : OpenPartialHomeomorph R.toPiece X} {σ : X → ℝ}
    {T : ℝ} (hT : 2 ≤ T) (h : IsLongNeck (Fin 2 → ℤˣ) L.toPiece.frame R.toPiece.frame X.frame i k
      L.neckTime R.neckTime σ T)
    (hik : ∀ t y, 0 < t → t < 2 * T → i (L.neck (t, y)) = k (R.neck (2 * T - t, y))) :
    ∃ P : Perturbation (I := 𝓡 4) X.frame pairTwist,
      P₁.IsCarriedBy P (fun x => max 0 (L.neckTime x)) i ∧
      P₂.IsCarriedBy P (fun x => max 0 (R.neckTime x)) k ∧
      P.IsLocalOver (fun y => max (-T) (min T (σ y))) ∧
      (P.majorant.bound = P₁.majorant.bound + P₂.majorant.bound ∧
        P.bound = (1 + 4 * D) * (P₁.bound + P₂.bound)) ∧
      P.support = {y | σ y ≤ 0 ∧ i.symm y ∈ P₁.support ∨ 0 < σ y ∧ k.symm y ∈ P₂.support} ∧
      P.HasCompactDomain := by
  obtain ⟨P, h1, h2, h3, h4, h5, h6⟩ := h.exists_perturbation hT X.isTwist X.isLocalFrameOn
    L.toPiece.isLocalFrameOn R.toPiece.isLocalFrameOn hP₁.isLocalOver hP₂.isLocalOver
    (TwistedHalf.isCarriedBy_of_isEndTerm hS hS' hP₁ hP₂ h hik) hD
  refine ⟨P, h1, h2, h3, h4, h5, ?_⟩
  obtain ⟨r₁, h7⟩ := hd₁
  obtain ⟨r₂, h8⟩ := hd₂
  have hK₁ : IsCompact ({x | L.time x ≤ max r₁ (T + 1) ∧ L.neckTime x ≤ max r₁ (T + 1)} ∩
      {x | L.neckTime x ≤ T + 1}) := (L.isCompact_le _).inter_right
    (isClosed_le h.time_left.contMDiff.continuous continuous_const)
  have hK₂ : IsCompact ({x | R.time x ≤ max r₂ (T + 1) ∧ R.neckTime x ≤ max r₂ (T + 1)} ∩
      {x | R.neckTime x ≤ T + 1}) := (R.isCompact_le _).inter_right
    (isClosed_le h.time_right.contMDiff.continuous continuous_const)
  refine ⟨_, (hK₁.image_of_continuousOn (i.continuousOn.mono fun x hx => ?_)).union
    (hK₂.image_of_continuousOn (k.continuousOn.mono fun x hx => ?_)), fun u v huv =>
      h6 _ _ h7 h8 u v (huv.mono (union_subset_union (image_mono ?_) (image_mono ?_)))⟩
  · exact h.left.mem_source_iff.2 (lt_of_le_of_lt (α := ℝ) hx.2 (by linarith))
  · exact h.right.mem_source_iff.2 (lt_of_le_of_lt (α := ℝ) hx.2 (by linarith))
  · exact fun x hx => ⟨⟨le_trans (α := ℝ) hx.1 (le_max_left _ _),
      le_trans (α := ℝ) (le_of_lt hx.2) (le_max_right _ _)⟩, le_of_lt (α := ℝ) hx.2⟩
  · exact fun x hx => ⟨⟨le_trans (α := ℝ) hx.1 (le_max_left _ _),
      le_trans (α := ℝ) (le_of_lt hx.2) (le_max_right _ _)⟩, le_of_lt (α := ℝ) hx.2⟩

/-- **Data on a union**, if the neck is long. -/
theorem TwistedHalf.IsCountData.exists_union (hS : ∀ B, S'.toFun (-B) = S.toFun B)
    (hS' : ∀ B b, S'.deriv (-B) (-b) = S.deriv B b) (hV : ∀ y, (V ∩ connectedComponent y).Nonempty)
    (hL : L.IsCountData S V l P₁ C₁) (hR : R.IsCountData S' V m P₂ C₂) {D : ℝ≥0}
    (hD : ∀ t, |deriv halfCut t| ≤ D) :
    ∃ T₀, ∀ (X : TwistedSpace) i k σ T, T₀ ≤ T → X.IsConnected →
      IsLongNeck (Fin 2 → ℤˣ) L.toPiece.frame R.toPiece.frame X.frame i k L.neckTime R.neckTime
        σ T → (∀ t y, 0 < t → t < 2 * T → i (L.neck (t, y)) = k (R.neck (2 * T - t, y))) →
      ∃ (P : Perturbation (I := 𝓡 4) X.frame pairTwist)
        (C : Insertions X.frame (Fin 2 → ℤˣ) (Fin l.length ⊕ Fin m.length) κ ℂ),
        (P₁.IsCarriedBy P (fun x => max 0 (L.neckTime x)) i ∧
          P₂.IsCarriedBy P (fun x => max 0 (R.neckTime x)) k ∧
          P.IsLocalOver (fun y => max (-T) (min T (σ y))) ∧
          P.majorant.bound = P₁.majorant.bound + P₂.majorant.bound ∧
          P.bound = (1 + 4 * D) * (P₁.bound + P₂.bound)) ∧
        (C₁.IsImage i .inl C ∧ C₂.IsImage k .inr C) ∧ C.IsAdmissible P ∧ P.HasCompactDomain ∧
        (∃ (r : ℝ) (S : Slicing (Fin 2 → ℤˣ) X.isLocalFrameOn X.time r), P.IsSlicedBy S) ∧
        (∃ W, IsFreePart X P W ∧ ∀ i, C.domain i ⊆ W) ∧
        ∀ l' m' : List (Place X.toPiece), List.Forall₂ (Place.IsImage i) l l' →
          List.Forall₂ (Place.IsImage k) m m' →
          ∀ h : (l' ++ m').length = l.length + m.length,
            (C.reindex (appendIndex h)).IsAt (l' ++ m') := by
  obtain ⟨c₁, hc₁⟩ := hL.exists_region_subset
  obtain ⟨c₂, hc₂⟩ := hR.exists_region_subset
  set b := max (max c₁ c₂) 1
  refine ⟨b + 2, fun X i k σ T hT hX h hik => ?_⟩
  have hb1 : 1 ≤ b := le_max_right _ _
  have hr₁ : ∀ a, C₁.region a ⊆ {x | L.neckTime x ≤ b} := fun a x hx =>
    le_trans (α := ℝ) (hc₁ a hx) ((le_max_left _ _).trans (le_max_left _ _))
  have hr₂ : ∀ a, C₂.region a ⊆ {x | R.neckTime x ≤ b} := fun a x hx =>
    le_trans (α := ℝ) (hc₂ a hx) ((le_max_right _ _).trans (le_max_left _ _))
  have hr₁' : ∀ a, C₁.region a ⊆ {x | L.neckTime x ≤ b + 1} := fun a x hx =>
    le_trans (α := ℝ) (hr₁ a hx) (by linarith)
  have hr₂' : ∀ a, C₂.region a ⊆ {x | R.neckTime x ≤ b + 1} := fun a x hx =>
    le_trans (α := ℝ) (hr₂ a hx) (by linarith)
  have hσ := h.time.contMDiff.continuous
  obtain ⟨P, h1, h2, h3, h4, h5, h6⟩ := TwistedHalf.exists_perturbation_union hS hS' hL.isEndTerm
    hR.isEndTerm hL.exists_hasDomain hR.exists_hasDomain hD (by linarith) h hik
  -- the insertions
  have hbT : b + 3 / 2 < 2 * T := by linarith
  have hγ₁ : ∀ a m, (C₁.path a m).RunsIn {x | L.neckTime x ≤ b + 1} := fun a m x hx t =>
    hr₁' a (hL.runsIn a m x hx t)
  have hγ₂ : ∀ a m, (C₂.path a m).RunsIn {x | R.neckTime x ≤ b + 1} := fun a m x hx t =>
    hr₂' a (hR.runsIn a m x hx t)
  set B₁ := C₁.map h.left h.time_left hbT hγ₁
  set B₂ := C₂.map h.right h.time_right hbT hγ₂
  have hi₁ : ∀ a, C₁.region a ⊆ i.source := fun a => (hr₁' a).trans (h.left.setOf_le_subset hbT)
  have hi₂ : ∀ a, C₂.region a ⊆ k.source := fun a => (hr₂' a).trans (h.right.setOf_le_subset hbT)
  have hI₁ := C₁.isImage_map h.left h.time_left hbT hγ₁ hr₁'
  have hI₂ := C₂.isImage_map h.right h.time_right hbT hγ₂ hr₂'
  have hσ₁ : ∀ a, ∀ x ∈ C₁.region a, σ (i x) < 0 := fun a x hx => by
    have h7 : L.neckTime x ≤ b := hr₁ a hx
    linarith [h.left.apply_eq x (by linarith)]
  have hσ₂ : ∀ a, ∀ x ∈ C₂.region a, 0 < σ (k x) := fun a x hx => by
    have h7 : R.neckTime x ≤ b := hr₂ a hx
    linarith [h.right.apply_eq x (by linarith)]
  have hA₁ : B₁.IsAdmissible P := hL.isAdmissible.map h.left h.time_left hσ hbT hγ₁ hr₁'
    fun a x hx hxP => by
      rw [h5] at hxP
      rcases hxP with h7 | h7
      · rw [i.left_inv (hi₁ a hx)] at h7
        exact disjoint_left.1 (hL.isAdmissible.disjoint_support a) hx h7.2
      · exact (h7.1.trans (hσ₁ a x hx)).false
  have hA₂ : B₂.IsAdmissible P := hR.isAdmissible.map h.right h.time_right hσ.neg hbT hγ₂ hr₂'
    fun a x hx hxP => by
      rw [h5] at hxP
      rcases hxP with h7 | h7
      · exact (h7.1.trans_lt (hσ₂ a x hx)).false
      · rw [k.left_inv (hi₂ a hx)] at h7
        exact disjoint_left.1 (hR.isAdmissible.disjoint_support a) hx h7.2
  refine ⟨P, B₁.sum B₂, ⟨h1, h2, h3, h4⟩, ⟨hI₁.sum_left B₂, hI₂.sum_right B₁⟩, hA₁.sum hA₂, h6, ?_,
    ?_, fun l' m' hl hm hlm => ?_⟩
  · -- the slices
    obtain ⟨r₁, S₁, n₁, h7, h8⟩ := hL.exists_isSlicedBy
    obtain ⟨r₂, S₂, n₂, h9, h10⟩ := hR.exists_isSlicedBy
    exact h.exists_isSlicedBy (by linarith) X.isLocalFrameOn L.isProductEnd.isNeckEnd
      R.isProductEnd.isNeckEnd hik h7 h9 X.isEndSystem.contMDiff.continuous L.isCompact_le
      R.isCompact_le h8 h10 h1 h2 h5.subset
  · -- the free part
    obtain ⟨W₁, hW₁, hC₁⟩ := hL.exists_isFreePart
    obtain ⟨W₂, hW₂, hC₂⟩ := hR.exists_isFreePart
    obtain ⟨W, hW, h7, h8⟩ := hW₁.exists_isFreePart hV hW₂ hX (by linarith) h hik h5
    refine ⟨W, hW, Sum.rec (fun a => ?_) fun a => ?_⟩
    · rintro _ ⟨x, hx, rfl⟩
      exact h7 x (hC₁ a hx) (h.left.mem_source_iff.1 (hi₁ a (hL.isAdmissible.domain_subset a hx)))
    · rintro _ ⟨x, hx, rfl⟩
      exact h8 x (hC₂ a hx) (h.right.mem_source_iff.1 (hi₂ a (hR.isAdmissible.domain_subset a hx)))
  · -- the places
    refine Insertions.IsAt.append (fun g x hx => h.left.map_smul g x (h.left.mem_source_iff.1 hx))
      (fun g x hx => h.right.map_smul g x (h.right.mem_source_iff.1 hx)) hl hm hL.isAt hR.isAt
      (hI₁.sum_left B₂) (hI₂.sum_right B₁) hL.isAdmissible.domain_subset
      hR.isAdmissible.domain_subset hi₁ hi₂ (fun a b => disjoint_left.2 ?_) hlm
    rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hyx⟩
    exact (((congrArg (0 < σ ·) hyx).mp (hσ₂ b y hy)).trans (hσ₁ a x hx)).false

end FurtherProofs.PropertyP
