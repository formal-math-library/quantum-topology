/-
Compactness has what it needs on halves of twisted spaces.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.Connected
import Canon.Lemmas.FurtherProofs.PropertyP.Compactness.QuietProductEnd
import Canon.Lemmas.FurtherProofs.PropertyP.Compactness.QuietTorusEnds
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.Half

/-!
# Halves have quiet ends

A half of a twisted space has torus ends and one end which is a half cylinder over a closed
three-manifold.  If the latter is quiet, then all ends together are.

## Main results

* `Manifold.IsFrameIdentification.disjointUnion`: identifications of disjoint sets.
* `FurtherProofs.PropertyP.IsTimeUnion.hasTranslations`: translations of two parts of the ends.
* `FurtherProofs.PropertyP.TwistedHalf.exists_hasQuietEnds`,
  `FurtherProofs.PropertyP.TwistedHalf.exists_hasQuietEnds_of_isQuietSystem`: halves have quiet
  ends.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Filter

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  {ι : Type*} {e : ι → (x : M) → TangentSpace I x} {e' : ι → (x : N) → TangentSpace I' x}
  {j k : OpenPartialHomeomorph N M}

/-- **Identifications of disjoint open sets** are one identification. -/
theorem IsFrameIdentification.disjointUnion [∀ x, Decidable (x ∈ j.source)]
    [∀ y, Decidable (y ∈ j.target)] (hj : IsFrameIdentification e' e j)
    (hk : IsFrameIdentification e' e k) (hs : Disjoint j.source k.source)
    (ht : Disjoint j.target k.target) : IsFrameIdentification e' e (j.disjointUnion k hs ht) := by
  have h1 : ∀ x ∈ j.source, j.disjointUnion k hs ht =ᶠ[𝓝 x] j := fun x hx => by
    filter_upwards [j.open_source.mem_nhds hx] with y hy using piecewise_eq_of_mem _ _ _ hy
  have h2 : ∀ x ∈ k.source, j.disjointUnion k hs ht =ᶠ[𝓝 x] k := fun x hx => by
    filter_upwards [k.open_source.mem_nhds hx] with y hy
      using piecewise_eq_of_notMem _ _ _ (disjoint_right.1 hs hy)
  have h3 : ∀ y ∈ j.target, (j.disjointUnion k hs ht).symm =ᶠ[𝓝 y] j.symm := fun y hy => by
    filter_upwards [j.open_target.mem_nhds hy] with z hz using piecewise_eq_of_mem _ _ _ hz
  have h4 : ∀ y ∈ k.target, (j.disjointUnion k hs ht).symm =ᶠ[𝓝 y] k.symm := fun y hy => by
    filter_upwards [k.open_target.mem_nhds hy] with z hz
      using piecewise_eq_of_notMem _ _ _ (disjoint_right.1 ht hz)
  refine ⟨?_, ?_, ?_⟩
  · rintro x (hx | hx)
    · exact ((hj.contMDiffOn.contMDiffAt (j.open_source.mem_nhds hx)).congr_of_eventuallyEq
        (h1 x hx)).contMDiffWithinAt
    · exact ((hk.contMDiffOn.contMDiffAt (k.open_source.mem_nhds hx)).congr_of_eventuallyEq
        (h2 x hx)).contMDiffWithinAt
  · rintro y (hy | hy)
    · exact ((hj.contMDiffOn_symm.contMDiffAt (j.open_target.mem_nhds hy)).congr_of_eventuallyEq
        (h3 y hy)).contMDiffWithinAt
    · exact ((hk.contMDiffOn_symm.contMDiffAt (k.open_target.mem_nhds hy)).congr_of_eventuallyEq
        (h4 y hy)).contMDiffWithinAt
  · rintro x (hx | hx) i
    · have h5 : (mfderiv I' I (j.disjointUnion k hs ht) x : E →L[ℝ] E) = mfderiv I' I j x :=
        (h1 x hx).mfderiv_eq
      exact (congrArg (fun L : E →L[ℝ] E => L (e' i x)) h5).trans ((hj.mfderiv_eq x hx i).trans
        (congrArg (fun z => (e i z : E)) (h1 x hx).eq_of_nhds.symm))
    · have h5 : (mfderiv I' I (j.disjointUnion k hs ht) x : E →L[ℝ] E) = mfderiv I' I k x :=
        (h2 x hx).mfderiv_eq
      exact (congrArg (fun L : E →L[ℝ] E => L (e' i x)) h5).trans ((hk.mfderiv_eq x hx i).trans
        (congrArg (fun z => (e i z : E)) (h2 x hx).eq_of_nhds.symm))

end Manifold

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {ι : Type*}
  {e : ι → (x : M) → TangentSpace I x} {τ₁ τ₂ τ : M → ℝ}

/-- **Translations of two parts of the ends** are translations of both. -/
theorem IsTimeUnion.hasTranslations (h : IsTimeUnion τ₁ τ₂ τ) (hc₁ : Continuous τ₁)
    (hc₂ : Continuous τ₂) (h₁ : HasTranslations e τ₁) (h₂ : HasTranslations e τ₂) :
    HasTranslations e fun x => τ x - 1 := fun s hs => by
  classical
  obtain ⟨σ₁, hσ₁, h1, h1'⟩ := h₁ s hs
  obtain ⟨σ₂, hσ₂, h2, h2'⟩ := h₂ s hs
  have hO₁ : IsOpen {x | 0 < τ₁ x} := isOpen_lt continuous_const hc₁
  have hO₂ : IsOpen {x | 0 < τ₂ x} := isOpen_lt continuous_const hc₂
  set ρ₁ := (OpenPartialHomeomorph.ofSet _ hO₁).trans σ₁
  set ρ₂ := (OpenPartialHomeomorph.ofSet _ hO₂).trans σ₂
  have hρ₁ : IsFrameIdentification e e ρ₁ := (IsFrameIdentification.ofSet hO₁).trans hσ₁
  have hρ₂ : IsFrameIdentification e e ρ₂ := (IsFrameIdentification.ofSet hO₂).trans hσ₂
  have hd : ∀ x, 0 < τ₁ x → ¬ 0 < τ₂ x := fun x hx => (h.disjoint x hx).not_gt
  have ht : ∀ {ρ σ : OpenPartialHomeomorph M M} {t : M → ℝ}, (∀ x ∈ ρ.source, 0 < t x) →
      (∀ x, ρ x = σ x) → (∀ x, 0 < t x → x ∈ σ.source ∧ t (σ x) = t x + s) →
        ∀ y ∈ ρ.target, 0 < t y := fun {ρ σ t} hρ hρσ hσ y hy => by
    have h3 := hρ _ (ρ.map_target hy)
    have h4 := (hσ _ h3).2
    rw [← hρσ, ρ.right_inv hy] at h4
    linarith
  have hs₁ : Disjoint ρ₁.source ρ₂.source := disjoint_left.2 fun x hx hx' => hd x hx.1 hx'.1
  have ht₁ : Disjoint ρ₁.target ρ₂.target := disjoint_left.2 fun y hy hy' =>
    hd y (ht (ρ := ρ₁) (σ := σ₁) (fun x hx => hx.1) (fun _ => rfl) h1 y hy)
      (ht (ρ := ρ₂) (σ := σ₂) (fun x hx => hx.1) (fun _ => rfl) h2 y hy')
  have hσ1 : ∀ x, 0 < τ₁ x → ρ₁.disjointUnion ρ₂ hs₁ ht₁ x = σ₁ x := fun x hx =>
    piecewise_eq_of_mem _ _ _ (show x ∈ ρ₁.source from ⟨hx, (h1 x hx).1⟩)
  have hσ2 : ∀ x, 0 < τ₂ x → ρ₁.disjointUnion ρ₂ hs₁ ht₁ x = σ₂ x := fun x hx =>
    piecewise_eq_of_notMem _ _ _ fun hx' : x ∈ ρ₁.source => hd x hx'.1 hx
  refine ⟨ρ₁.disjointUnion ρ₂ hs₁ ht₁, hρ₁.disjointUnion hρ₂ hs₁ ht₁, fun x hx => ?_,
    fun x hx => ?_⟩ <;> beta_reduce at hx ⊢ <;>
      rcases h.pos_or_pos x (by linarith) with hx' | hx'
  · obtain ⟨h3, h4⟩ := h1 x hx'
    rw [hσ1 x hx', h.left (σ₁ x) (by linarith), h4, h.left x hx']
    exact ⟨Or.inl ⟨hx', h3⟩, by ring⟩
  · obtain ⟨h3, h4⟩ := h2 x hx'
    rw [hσ2 x hx', h.right (σ₂ x) (by linarith), h4, h.right x hx']
    exact ⟨Or.inr ⟨hx', h3⟩, by ring⟩
  · rw [h.left x hx'] at hx
    obtain ⟨z, hz, hzx⟩ := h1' x (by linarith)
    have h3 := (h1 z hz).2
    rw [hzx] at h3
    exact ⟨z, by rw [h.left z hz]; linarith, (hσ1 z hz).trans hzx⟩
  · rw [h.right x hx'] at hx
    obtain ⟨z, hz, hzx⟩ := h2' x (by linarith)
    have h3 := (h2 z hz).2
    rw [hzx] at h3
    exact ⟨z, by rw [h.right z hz]; linarith, (hσ2 z hz).trans hzx⟩

namespace TwistedHalf

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [MulAction (Fin 2 → ℤˣ) N]
  {f : Fin 3 → (y : N) → TangentSpace J y} {A : N → Matrix (Fin 4) (Fin 4) ℝ} {c : N → ℍ[ℝ]}
  (L : TwistedHalf f A c)

/-- The time on all ends of a half. -/
def endTime (x : L.toPiece) : ℝ := L.time x + L.neckTime x + 1

theorem isTorusTime : IsTorusTime L.time L.ends where
  contMDiff := L.contMDiff_time
  smul := L.time_smul
  height := L.time_toFun
  exists_eq := L.exists_toFun_eq
  disjoint := L.eq_of_toFun_eq

/-- The torus ends and the neck are all ends of a half. -/
theorem isTimeUnion : IsTimeUnion L.time L.neckTime L.endTime where
  left x hx := by
    rw [endTime, L.neckTime_eq_of_time x hx]
    ring
  right x hx := by
    rw [endTime, L.time_eq_of_neckTime x hx]
    ring
  disjoint x hx := by
    rw [L.neckTime_eq_of_time x hx]
    norm_num
  pos_or_pos x hx := by
    by_contra! h
    have h1 : 1 < L.time x + L.neckTime x + 1 := hx
    linarith [h.1, h.2]

theorem continuous_neckTime : Continuous L.neckTime := L.isNeckTimeFunction.contMDiff.continuous

theorem hasTranslations : HasTranslations L.toPiece.frame fun x => L.endTime x - 1 :=
  L.isTimeUnion.hasTranslations L.contMDiff_time.continuous L.continuous_neckTime
    (L.isTorusTime.hasTranslations L.toPiece.isLocalFrameOn) L.isProductEnd.hasTranslations

/-- The time on all ends is an exhaustion. -/
theorem isExhaustion : IsExhaustion L.toPiece.frame L.endTime := by
  have hs : ContMDiff (𝓡 4) 𝓘(ℝ) ∞ L.endTime :=
    (L.contMDiff_time.add L.isNeckTimeFunction.contMDiff).add contMDiff_const
  refine isExhaustion_of_abs_frameDeriv_le L.toPiece.isLocalFrameOn hs (fun r => ?_) (r := 1)
    (D := 1) fun x i hx => ?_
  · refine (L.isCompact_le (max r 0)).of_isClosed_subset
      (isClosed_le hs.continuous continuous_const) fun x (hx : L.endTime x ≤ r) => ?_
    constructor
    · rcases le_or_gt (L.time x) 0 with h | h
      · exact h.trans (le_max_right _ _)
      · exact ((L.isTimeUnion.left x h).symm.trans_le hx).trans (le_max_left _ _)
    · rcases le_or_gt (L.neckTime x) 0 with h | h
      · exact h.trans (le_max_right _ _)
      · exact ((L.isTimeUnion.right x h).symm.trans_le hx).trans (le_max_left _ _)
  · have key : ∀ {t : L.toPiece → ℝ}, Continuous t → (∀ x, 0 < t x → L.endTime x = t x) → 0 < t x →
        |frameDeriv L.toPiece.frame i t x| ≤ 1 → |frameDeriv L.toPiece.frame i L.endTime x| ≤ 1 :=
      fun {t} ht hts h0 h1 => by
        have h2 : L.endTime =ᶠ[𝓝 x] t := by
          filter_upwards [(isOpen_lt continuous_const ht).mem_nhds h0] with y hy using hts y hy
        unfold frameDeriv at h1 ⊢
        rwa [h2.mfderiv_eq]
    rcases L.isTimeUnion.pos_or_pos x hx with h | h
    · exact key L.contMDiff_time.continuous L.isTimeUnion.left h
        (L.isTorusTime.abs_frameDeriv_le h i)
    · exact key L.continuous_neckTime L.isTimeUnion.right h
        (L.isNeckTimeFunction.abs_frameDeriv_le i x)

/-- A component which meets an end has points far out. -/
theorem exists_lt_endTime {U : Set L.toPiece} (hU : IsClopen U) {x : L.toPiece} (hx : x ∈ U)
    (h1 : 1 < L.endTime x) (t : ℝ) : ∃ y ∈ U, t < L.endTime y := by
  have key : ∀ {γ : ℝ → L.toPiece} {s : ℝ}, ContinuousOn γ (Ioi 0) →
      (∀ s, 0 < s → L.endTime (γ s) = s) → 0 < s → γ s = x → ∃ y ∈ U, t < L.endTime y :=
    fun {γ s} hγ hγs hs hsx => by
      have h2 : γ '' Ioi 0 ⊆ U := (isPreconnected_Ioi.image _ hγ).subset_isClopen hU
        ⟨x, ⟨s, hs, hsx⟩, hx⟩
      have h3 : 0 < max t 0 + 1 := by positivity
      refine ⟨γ (max t 0 + 1), h2 (mem_image_of_mem _ h3), ?_⟩
      rw [hγs _ h3]
      linarith [le_max_left t 0]
  rcases L.isTimeUnion.pos_or_pos x h1 with h | h
  · obtain ⟨m, y, hy⟩ := L.exists_toFun_eq x h
    refine key (γ := fun s => (L.ends m).toFun (s, y)) ?_ (fun s hs => ?_) h hy
    · exact (L.ends m).contMDiffOn_toFun.continuousOn.comp (by fun_prop) fun s hs => hs
    · have h2 := L.time_toFun m s y hs
      rw [L.isTimeUnion.left _ (by rwa [h2]), h2]
  · obtain ⟨y, hy⟩ := L.isProductEnd.exists_eq h
    refine key (γ := fun s => L.neck (s, y)) ?_ (fun s hs => ?_) h hy
    · exact L.neck.continuousOn.comp (by fun_prop) fun s hs => L.isProductEnd.mem_source hs
    · have h2 : L.neckTime (L.neck (s, y)) = s := L.isProductEnd.height (s, y) hs
      rw [L.isTimeUnion.right _ (by rwa [h2]), h2]

variable [MeasurableSpace L.toPiece] [BorelSpace L.toPiece]
  {P : Perturbation L.toPiece.frame pairTwist} {r : ℝ}

/-- **Halves have quiet ends** if the neck is quiet and all components meet an end. -/
theorem exists_hasQuietEnds (hP : P.HasDomain {x | L.time x ≤ r})
    (hr : P.support ⊆ {x | L.time x ≤ r}) {𝓑 : Set (Fin 4 → L.toPiece → ℍ[ℝ])}
    (h𝓑 : IsQuietPart L.toPiece.isLocalFrameOn P L.neckTime 𝓑)
    (hL : ∀ U : Set L.toPiece, IsClopen U → U.Nonempty → ∃ x ∈ U, 1 < L.endTime x) :
    ∃ 𝓑₁, IsQuietPart L.toPiece.isLocalFrameOn P L.time 𝓑₁ ∧ HasQuietEnds L.toPiece.isLocalFrameOn P
      L.endTime (image2 (joinForm L.time L.neckTime) 𝓑₁ 𝓑) := by
  have ht := L.toPiece.isTwist
  obtain ⟨𝓑₁, h𝓑₁⟩ := L.isTorusTime.exists_isModelSystem L.toPiece.isLocalFrameOn ht
    hasNoInvariants_pairTwist
  have h := h𝓑₁.isQuietPart L.isTorusTime ht hasNoInvariants_pairTwist hP hr
  refine ⟨_, h, (h.union h𝓑 L.isTimeUnion L.contMDiff_time.continuous L.continuous_neckTime
    L.time_smul ht.ne_zero).hasQuietEnds ht L.isExhaustion (fun t U hU hne => ?_) L.hasTranslations⟩
  obtain ⟨x, hx, h1⟩ := hL U hU hne
  exact L.exists_lt_endTime hU hx h1 t

/-- **Halves have quiet ends** if the perturbation is, on the neck, a term of the slices with a
quiet system of flat connections, and all components meet an end. -/
theorem exists_hasQuietEnds_of_isQuietSystem [FiniteDimensional ℝ E'] [MeasurableSpace E']
    [BorelSpace E'] [IsManifold J ∞ N] [MeasurableSpace N] [BorelSpace N] [BoundarylessManifold J N]
    [T2Space N] [CompactSpace N] {hf : IsLocalFrameOn J E' ∞ f univ} (ht : IsTwist f pairTwist)
    {S : SliceTerm hf pairTwist} {ρ : ℝ → ℝ} {κ : Type*} [Finite κ] {x : κ → Fin 3 → N → ℍ[ℝ]}
    (hx : S.IsQuietSystem x) (hP : P.HasDomain {x | L.time x ≤ r})
    (hr : P.support ⊆ {x | L.time x ≤ r}) (hS : P.IsEndTerm S L.neckTime A L.neck ρ)
    (hρ : ∀ t, 1 ≤ t → ρ t = 1)
    (hL : ∀ U : Set L.toPiece, IsClopen U → U.Nonempty → ∃ x ∈ U, 1 < L.endTime x) :
    ∃ (𝓑 : Set (Fin 4 → L.toPiece → ℍ[ℝ])) (X : κ → Fin 4 → L.toPiece → ℍ[ℝ]),
      IsQuietPart L.toPiece.isLocalFrameOn P L.time 𝓑 ∧
      (∀ k, IsConnection (𝓡 4) pairTwist (X k)) ∧
      (∀ k t, 1 ≤ t → IsConstantAt A L.neck (X k) (x k) t) ∧
      IsQuietPart L.toPiece.isLocalFrameOn P L.neckTime (range X) ∧
      HasQuietEnds L.toPiece.isLocalFrameOn P L.endTime
        (image2 (joinForm L.time L.neckTime) 𝓑 (range X)) := by
  obtain ⟨X, hX, hXx, h⟩ := L.isProductEnd.exists_isQuietPart L.toPiece.isLocalFrameOn hS
    L.toPiece.isTwist ht hρ L.isNeckTimeFunction.contMDiff L.isNeckTimeFunction.smul hx
  obtain ⟨𝓑, h𝓑, h𝓑'⟩ := L.exists_hasQuietEnds hP hr h hL
  exact ⟨𝓑, X, h𝓑, hX, hXx, h, h𝓑'⟩

end TwistedHalf

end FurtherProofs.PropertyP
