/-
The bands of two handlebodies side by side.
-/
import Canon.Lemmas.FurtherNotions.KirbyIsotopy.FrontStraight
import Canon.Lemmas.FurtherNotions.KirbyPair.Picture
import Canon.Lemmas.FurtherNotions.KirbySum.Sum
import Canon.Lemmas.FurtherNotions.KirbyValue.LinkPositions
import Canon.Lemmas.Skein.Transparency.ThinClause

/-!
# Bands of boundary connected sums

Families of bands in two relative 2-handlebodies are put side by side.  At the feet of the handles
of the boundary connected sum they run as in the two parts.

## Main definitions

* `FurtherNotions.RelativeHandlebody.OneHandlebody.besideBands`: the bands of both sides.

## Main results

* `FurtherNotions.RelativeHandlebody.OneHandlebody.legCount_beside_left`,
  `FurtherNotions.RelativeHandlebody.OneHandlebody.legCount_beside_right`: the coupons have as many legs
  as in the two parts.
* `FurtherNotions.RelativeHandlebody.OneHandlebody.IsStraightUp.beside`: straight bands side by side are
  straight.
* `FurtherNotions.RelativeHandlebody.OneHandlebody.exists_numbering_beside`: the handles of both sides
  are numbered one after the other.
* `FurtherNotions.RelativeHandlebody.Handlebody.IsSweptBy.beside`: the framed link of a boundary
  connected sum.
-/

open Set Function Metric Topology TopologicalSpace Skein
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.KirbySum

open RelativeHandlebody

variable {g : Space → Space}

/-- The differential of a positive embedding of space is bijective at every point. -/
theorem IsPositiveEmbedding.bijective_fderiv (hg : IsPositiveEmbedding g) (p : Space) :
    Bijective (fderiv ℝ g p) :=
  ((fderiv ℝ g p).toContinuousLinearEquivOfDetNeZero (hg.det_pos p).ne').bijective

/-- Near the points of its range an embedding of space has a smooth inverse. -/
theorem IsPositiveEmbedding.exists_inverse (hg : IsPositiveEmbedding g) : ∃ g' : Space → Space,
    LeftInverse g' g ∧ IsOpen (range g) ∧ ContDiffOn ℝ ∞ g' (range g) := by
  obtain ⟨h1, h2⟩ := Manifold.contDiffOn_invFunOn_of_bijective_fderiv isOpen_univ
    hg.contDiff.contDiffOn hg.injective.injOn fun p _ => hg.bijective_fderiv p
  rw [image_univ] at h1 h2
  exact ⟨_, fun p => hg.injective (invFunOn_eq ⟨p, mem_univ p, rfl⟩), h1, h2⟩

/-- **The frames of the image** of a family of bands under an embedding of space are the images of
its frames. -/
theorem IsPositiveEmbedding.isFrame_map_iff {R R' : Region} (hg : IsPositiveEmbedding g)
    (he : R.IsEmbedding R' g) {n : ℕ} {b : Fin n → ℝ × ℝ → R.Front} {p τ ν : Space} :
    R'.IsFrame id (fun i q => he.map (b i q)) p τ ν ↔ ∃ p' τ' ν', R.IsFrame id b p' τ' ν' ∧
      g p' = p ∧ fderiv ℝ g p' τ' = τ ∧ fderiv ℝ g p' ν' = ν := by
  constructor
  · rintro ⟨i, s, k, hk, hkb, rfl, rfl, rfl⟩
    obtain ⟨g', hl, ho, hg'⟩ := hg.exists_inverse
    have hr : ∀ᶠ q in 𝓝 (s, (0 : ℝ)), k q ∈ range g := by
      filter_upwards [hkb] with q hq
      rw [← image_singleton, he.trace_image] at hq
      obtain ⟨p, -, e⟩ := hq
      exact ⟨p, e⟩
    have hk' : ContDiffAt ℝ ∞ (fun q => g' (k q)) (s, 0) :=
      (hg'.contDiffAt (ho.mem_nhds hr.self_of_nhds)).comp _ hk
    have e : (fun q => g (g' (k q))) =ᶠ[𝓝 (s, 0)] k := by
      filter_upwards [hr] with q ⟨p, hp⟩
      rw [← hp, hl]
    have hd : fderiv ℝ k (s, 0) = (fderiv ℝ g (g' (k (s, 0)))).comp
        (fderiv ℝ (fun q => g' (k q)) (s, 0)) := by
      rw [← e.fderiv_eq]
      exact fderiv_comp _ (hg.contDiff.differentiable (by simp) _) (hk'.differentiableAt (by simp))
    refine ⟨_, _, _, ⟨i, s, fun q => g' (k q), hk', ?_, rfl, rfl, rfl⟩, e.self_of_nhds, ?_, ?_⟩
    · filter_upwards [hkb, hr] with q hq ⟨p, hp⟩
      rw [← image_singleton, he.trace_image] at hq
      obtain ⟨p', hp', e⟩ := hq
      change g' (k q) ∈ _
      rw [← show g p' = k q from e, hl]
      exact hp'
    · rw [hd]
      rfl
    · rw [hd]
      rfl
  · rintro ⟨p, τ, ν, h, rfl, rfl, rfl⟩
    exact Region.IsFrame.apply (a := id) ((he.isFrame_comp_iff hg.injective (a := id)).2 h)
      hg.contDiff

/-- The frames at a foot that is carried by an embedding of space. -/
theorem IsPositiveEmbedding.isFrame_foot_iff {R R' : Region} (hg : IsPositiveEmbedding g)
    (he : R.IsEmbedding R' g) {n : ℕ} {b : Fin n → ℝ × ℝ → R.Front} {φ φ' : AttachingMap}
    (hφ : CarriesFeet g φ φ') {e : Bool} {v τ ν : Space} (hv : ‖v‖ < 2) :
    R'.IsFrame (φ' e) (fun i q => he.map (b i q)) v τ ν ↔ R.IsFrame (φ e) b v τ ν := by
  have h : φ' e =ᶠ[𝓝 v] g ∘ φ e := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hv)] with w hw
    exact hφ e (ball_subset_closedBall hw)
  rw [← he.isFrame_comp_iff hg.injective]
  exact ⟨fun h' => h'.congr h, fun h' => h'.congr h.symm⟩

/-- The bands in the image of an embedding of space have no frames outside its range. -/
theorem not_isFrame_of_notMem_range {R R' : Region} (he : R.IsEmbedding R' g) {n : ℕ}
    {b : Fin n → ℝ × ℝ → R.Front} {f : Space → Space} {v τ ν : Space} (hv : f v ∉ range g) :
    ¬ R'.IsFrame f (fun i q => he.map (b i q)) v τ ν := by
  rintro ⟨i, s, k, -, hkb, rfl, -⟩
  have h := hkb.self_of_nhds
  rw [← image_singleton, he.trace_image] at h
  obtain ⟨p, -, e⟩ := h
  exact hv ⟨p, e⟩

end FurtherNotions.KirbySum

namespace FurtherNotions.RelativeHandlebody

open KirbySum

namespace OneHandlebody

variable {s t s' t' n n' : ℕ} {V : OneHandlebody s t} {V' : OneHandlebody s' t'}

/-- The bands of two handlebodies side by side. -/
def besideBands (b : Fin n → ℝ × ℝ → V.region.Front) (b' : Fin n' → ℝ × ℝ → V'.region.Front) :
    Fin (n + n') → ℝ × ℝ → (V.beside V').region.Front :=
  Fin.append (fun i q => (V.isEmbedding_putLeft V').map (b i q))
    fun i q => (V.isEmbedding_putRight V').map (b' i q)

variable {b : Fin n → ℝ × ℝ → V.region.Front} {b' : Fin n' → ℝ × ℝ → V'.region.Front}
  {φ φ' : AttachingMap} {e : Bool} {v τ ν : Space}

/-- The frames at a foot of the first handlebody are the same for the bands of both sides as for
the bands of the first handlebody alone. -/
theorem isFrame_besideBands_iff_left (hφ : CarriesFeet (putLeft s t V.height) φ φ') (hv : ‖v‖ < 2) :
    (V.beside V').region.IsFrame (φ' e) (besideBands b b') v τ ν ↔
      V.region.IsFrame (φ e) b v τ ν := by
  rw [besideBands, Region.isFrame_append_iff, or_iff_left (not_isFrame_of_notMem_range _ ?_),
    (isPositiveEmbedding_putLeft s t V.one_le_height).isFrame_foot_iff _ hφ hv]
  rintro ⟨p, hp⟩
  rw [hφ e (mem_closedBall_zero_iff.2 hv.le)] at hp
  exact putLeft_ne_putRight _ _ hp.symm

/-- The frames at a foot of the second handlebody are the same for the bands of both sides as for
the bands of the second handlebody alone. -/
theorem isFrame_besideBands_iff_right (hφ : CarriesFeet (putRight s t V'.height) φ φ')
    (hv : ‖v‖ < 2) : (V.beside V').region.IsFrame (φ' e) (besideBands b b') v τ ν ↔
      V'.region.IsFrame (φ e) b' v τ ν := by
  rw [besideBands, Region.isFrame_append_iff, or_iff_right (not_isFrame_of_notMem_range _ ?_),
    (isPositiveEmbedding_putRight s t V'.one_le_height).isFrame_foot_iff _ hφ hv]
  rintro ⟨p, hp⟩
  rw [hφ e (mem_closedBall_zero_iff.2 hv.le)] at hp
  exact putLeft_ne_putRight _ _ hp

/-- No foot is carried to one foot from both sides. -/
theorem not_carriesFeet_putRight_of_putLeft {h h' : ℝ} {ψ : AttachingMap}
    (hφ : CarriesFeet (putLeft s t h) φ φ') : ¬ CarriesFeet (putRight s t h') ψ φ' := fun hψ =>
  have h0 := mem_closedBall_self (x := (0 : Space)) (zero_le_two (α := ℝ))
  putLeft_ne_putRight _ _ ((hφ true h0).symm.trans (hψ true h0))

/-- A handle on the left side stands on the floor, or hangs from the ceiling, exactly when it does
so in the first handlebody. -/
theorem mem_standardFeet_iff_left (hφ : φ ∈ V.region.feet) (hφ' : φ' ∈ (V.beside V').region.feet)
    (h : CarriesFeet (putLeft s t V.height) φ φ') :
    (φ' ∈ standardFeet (s + s') 0 ↔ φ ∈ standardFeet s 0) ∧
      (φ' ∈ standardFeet (t + t') 1 ↔ φ ∈ standardFeet t V.height) := by
  have hg := (isPositiveEmbedding_putLeft s t V.one_le_height).injective
  have key : ∀ {ψ ψ'}, ψ ∈ V.region.feet → ψ' ∈ (V.beside V').region.feet →
      CarriesFeet (putLeft s t V.height) ψ ψ' → (φ' = ψ' ↔ φ = ψ) := fun hψ hψ' h' =>
    CarriesFeet.eq_iff_eq hg V.isFeet (V.beside V').isFeet hφ hφ' h hψ hψ' h'
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · rintro ⟨i, hi, e⟩
    rcases lt_or_ge i s with his | his
    · exact ⟨i, his, (key (Or.inl (Or.inl ⟨i, his, rfl⟩)) (Or.inl (Or.inl ⟨i, hi, rfl⟩))
        (carriesFeet_putLeft_floor V.one_le_height his)).1 e⟩
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le his
      rw [e] at h
      exact absurd (carriesFeet_putRight_floor V'.one_le_height j)
        (not_carriesFeet_putRight_of_putLeft h)
  · rintro ⟨i, hi, e⟩
    exact ⟨i, by omega, (key (Or.inl (Or.inl ⟨i, hi, rfl⟩)) (Or.inl (Or.inl ⟨i, by omega, rfl⟩))
      (carriesFeet_putLeft_floor V.one_le_height hi)).2 e⟩
  · rintro ⟨i, hi, e⟩
    rcases lt_or_ge i t with hit | hit
    · exact ⟨i, hit, (key (Or.inr ⟨i, hit, rfl⟩) (Or.inr ⟨i, hi, rfl⟩)
        (carriesFeet_putLeft_ceiling V.one_le_height hit)).1 e⟩
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hit
      rw [e] at h
      exact absurd (carriesFeet_putRight_ceiling V'.one_le_height j)
        (not_carriesFeet_putRight_of_putLeft h)
  · rintro ⟨i, hi, e⟩
    exact ⟨i, by omega, (key (Or.inr ⟨i, hi, rfl⟩) (Or.inr ⟨i, by omega, rfl⟩)
      (carriesFeet_putLeft_ceiling V.one_le_height hi)).2 e⟩

/-- A handle on the right side stands on the floor, or hangs from the ceiling, exactly when it
does so in the second handlebody. -/
theorem mem_standardFeet_iff_right (hφ : φ ∈ V'.region.feet)
    (hφ' : φ' ∈ (V.beside V').region.feet) (h : CarriesFeet (putRight s t V'.height) φ φ') :
    (φ' ∈ standardFeet (s + s') 0 ↔ φ ∈ standardFeet s' 0) ∧
      (φ' ∈ standardFeet (t + t') 1 ↔ φ ∈ standardFeet t' V'.height) := by
  have hg := (isPositiveEmbedding_putRight s t V'.one_le_height).injective
  have key : ∀ {ψ ψ'}, ψ ∈ V'.region.feet → ψ' ∈ (V.beside V').region.feet →
      CarriesFeet (putRight s t V'.height) ψ ψ' → (φ' = ψ' ↔ φ = ψ) := fun hψ hψ' h' =>
    CarriesFeet.eq_iff_eq hg V'.isFeet (V.beside V').isFeet hφ hφ' h hψ hψ' h'
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · rintro ⟨i, hi, e⟩
    rcases lt_or_ge i s with his | his
    · rw [e] at h
      exact absurd h (not_carriesFeet_putRight_of_putLeft
        (carriesFeet_putLeft_floor V.one_le_height his))
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le his
      exact ⟨j, by omega, (key (Or.inl (Or.inl ⟨j, by omega, rfl⟩)) (Or.inl (Or.inl ⟨_, hi, rfl⟩))
        (carriesFeet_putRight_floor V'.one_le_height j)).1 e⟩
  · rintro ⟨i, hi, e⟩
    exact ⟨s + i, by omega, (key (Or.inl (Or.inl ⟨i, hi, rfl⟩))
      (Or.inl (Or.inl ⟨s + i, by omega, rfl⟩)) (carriesFeet_putRight_floor V'.one_le_height i)).2 e⟩
  · rintro ⟨i, hi, e⟩
    rcases lt_or_ge i t with hit | hit
    · rw [e] at h
      exact absurd h (not_carriesFeet_putRight_of_putLeft
        (carriesFeet_putLeft_ceiling V.one_le_height hit))
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hit
      exact ⟨j, by omega, (key (Or.inr ⟨j, by omega, rfl⟩) (Or.inr ⟨_, hi, rfl⟩)
        (carriesFeet_putRight_ceiling V'.one_le_height j)).1 e⟩
  · rintro ⟨i, hi, e⟩
    exact ⟨t + i, by omega, (key (Or.inr ⟨i, hi, rfl⟩) (Or.inr ⟨t + i, by omega, rfl⟩)
      (carriesFeet_putRight_ceiling V'.one_le_height i)).2 e⟩

variable {c : ℝ}

/-- If one radius between `1 / 2` and `2` is chosen for all handles, both feet are cut at a radius
between `1 / 2` and `2`. -/
theorem cutRadius_const_mem (hc : c ∈ Ioo (1 / 2 : ℝ) 2) (φ : AttachingMap) (e : Bool) :
    cutRadius (fun _ => c) φ e ∈ Ioo (1 / 2 : ℝ) 2 :=
  cutRadius_mem (c := fun _ => c) hc e

/-- If one radius is chosen for all handles, the radius of the cut depends on the foot of the pair
alone, not on the handle. -/
theorem cutRadius_const_eq (c : ℝ) (φ φ' : AttachingMap) (e : Bool) :
    cutRadius (fun _ => c) φ e = cutRadius (fun _ => c) φ' e := by
  cases e <;> rfl

/-- The coupons on the left side have the legs of the first handlebody. -/
theorem legs_beside_left (hc : c ∈ Ioo (1 / 2 : ℝ) 2) (h : CarriesFeet (putLeft s t V.height) φ φ')
    (e top : Bool) : (V.beside V').legs (cutRadius fun _ => c) (besideBands b b') φ' e top =
      V.legs (cutRadius fun _ => c) b φ e top := by
  ext v
  rw [legs, legs, cutRadius_const_eq c φ' φ]
  exact and_congr_right fun hv => and_congr_right fun _ => exists₂_congr fun τ ν =>
    isFrame_besideBands_iff_left h (hv.trans_lt (cutRadius_const_mem hc φ e).2)

/-- The coupons on the right side have the legs of the second handlebody. -/
theorem legs_beside_right (hc : c ∈ Ioo (1 / 2 : ℝ) 2)
    (h : CarriesFeet (putRight s t V'.height) φ φ') (e top : Bool) :
    (V.beside V').legs (cutRadius fun _ => c) (besideBands b b') φ' e top =
      V'.legs (cutRadius fun _ => c) b' φ e top := by
  ext v
  rw [legs, legs, cutRadius_const_eq c φ' φ]
  exact and_congr_right fun hv => and_congr_right fun _ => exists₂_congr fun τ ν =>
    isFrame_besideBands_iff_right h (hv.trans_lt (cutRadius_const_mem hc φ e).2)

/-- A coupon on the left side has as many legs as in the first handlebody. -/
theorem legCount_beside_left (hc : c ∈ Ioo (1 / 2 : ℝ) 2) (hφ : φ ∈ V.region.feet)
    (hφ' : φ' ∈ (V.beside V').region.feet) (h : CarriesFeet (putLeft s t V.height) φ φ')
    (e top : Bool) : (V.beside V').legCount (cutRadius fun _ => c) (besideBands b b') φ' e top =
      V.legCount (cutRadius fun _ => c) b φ e top := by
  classical
  have h2 := mem_standardFeet_iff_left hφ hφ' h
  refine congrArg₂ _ (congrArg _ (legs_beside_left hc h e top)) (if_congr ?_ rfl rfl)
  cases top
  exacts [h2.1, h2.2]

/-- A coupon on the right side has as many legs as in the second handlebody. -/
theorem legCount_beside_right (hc : c ∈ Ioo (1 / 2 : ℝ) 2) (hφ : φ ∈ V'.region.feet)
    (hφ' : φ' ∈ (V.beside V').region.feet) (h : CarriesFeet (putRight s t V'.height) φ φ')
    (e top : Bool) : (V.beside V').legCount (cutRadius fun _ => c) (besideBands b b') φ' e top =
      V'.legCount (cutRadius fun _ => c) b' φ e top := by
  classical
  have h2 := mem_standardFeet_iff_right hφ hφ' h
  refine congrArg₂ _ (congrArg _ (legs_beside_right hc h e top)) (if_congr ?_ rfl rfl)
  cases top
  exacts [h2.1, h2.2]

/-- Families of germs of bands in the two handlebodies form one in the boundary connected sum. -/
theorem isBandGerm_besideBands (hb : IsBandGerm (𝓡 3) b) (hb' : IsBandGerm (𝓡 3) b') :
    IsBandGerm (𝓡 3) (besideBands b b') := by
  have hE := V.isEmbedding_putLeft V'
  have hE' := V.isEmbedding_putRight V'
  exact (KirbyIsotopy.isBandGerm_image hb hE.contMDiff_map hE.injective_map
    hE.injective_mfderiv_map).append (KirbyIsotopy.isBandGerm_image hb'
      hE'.contMDiff_map hE'.injective_map hE'.injective_mfderiv_map) fun i j s s' e =>
        disjoint_left.1 (V.disjoint_range_map_beside V') (mem_range_self _) ⟨_, e.symm⟩

/-- **Straight bands side by side are straight**, at one radius in all handles. -/
theorem IsStraight.beside (h : V.IsStraight (cutRadius fun _ => c) b)
    (h' : V'.IsStraight (cutRadius fun _ => c) b') :
    (V.beside V').IsStraight (cutRadius fun _ => c) (besideBands b b') := by
  have hg := isBandGerm_besideBands h.isBandGerm h'.isBandGerm
  by_cases hc : c ∈ Ioo (1 / 2 : ℝ) 2
  · obtain ⟨δ, hδ, hr⟩ := h.exists_radial
    obtain ⟨δ', hδ', hr'⟩ := h'.exists_radial
    have hη : 0 < min (2 - c) (2 - c⁻¹) := lt_min (sub_pos.2 hc.2)
      (sub_pos.2 (cutRadius_const_mem hc (fun _ => id) true).2)
    refine ⟨hg, isCut_cutRadius fun _ _ => hc, min (min δ δ') (min (2 - c) (2 - c⁻¹)),
      lt_min (lt_min hδ hδ') hη, fun φ' hφ' e v τ ν hv hf => ?_⟩
    have hη' : min (2 - c) (2 - c⁻¹) ≤ 2 - cutRadius (fun _ => c) φ' e := by
      cases e
      exacts [min_le_left _ _, min_le_right _ _]
    have hv2 : ‖v‖ < 2 := by
      linarith [(abs_lt.1 (hv.trans_le (min_le_right _ _))).2]
    have hv' := hv.trans_le (min_le_left _ _)
    obtain ⟨φ, hφ, h1⟩ | ⟨φ, hφ, h1⟩ := V.exists_carriesFeet_of_mem_beside V' hφ'
    · rw [cutRadius_const_eq c φ' φ] at hv'
      exact hr φ hφ e v τ ν (hv'.trans_le (min_le_left _ _))
        ((isFrame_besideBands_iff_left h1 hv2).1 hf)
    · rw [cutRadius_const_eq c φ' φ] at hv'
      exact hr' φ hφ e v τ ν (hv'.trans_le (min_le_right _ _))
        ((isFrame_besideBands_iff_right h1 hv2).1 hf)
  · have h0 : ∀ φ', φ' ∉ (V.beside V').region.feet := fun φ' hφ' => by
      obtain ⟨φ, hφ, -⟩ | ⟨φ, hφ, -⟩ := V.exists_carriesFeet_of_mem_beside V' hφ'
      exacts [hc (h.isCut.mem φ hφ false), hc (h'.isCut.mem φ hφ false)]
    exact ⟨hg, isCut_cutRadius fun φ hφ => (h0 φ hφ).elim, 1, one_pos, fun φ hφ => (h0 φ hφ).elim⟩

/-- The same for bands whose legs leave the balls upwards at all feet but those on the ceiling. -/
theorem IsStraightUp.beside (h : V.IsStraightUp b c) (h' : V'.IsStraightUp b' c) :
    (V.beside V').IsStraightUp (besideBands b b') c := by
  refine ⟨h.1.beside h'.1, fun φ' hφ' e => ?_⟩
  have hl : ∀ {φ}, φ ∈ standardFeet s 0 ∪ V.handles → CarriesFeet (putLeft s t V.height) φ φ' →
      (V.beside V').legs (cutRadius fun _ => c) (besideBands b b') φ' e false = ∅ := fun hφ h1 =>
    (legs_beside_left (h.1.isCut.mem _ (Or.inl hφ) false) h1 e false).trans (h.2 _ hφ e)
  have hr : ∀ {φ}, φ ∈ standardFeet s' 0 ∪ V'.handles → CarriesFeet (putRight s t V'.height) φ φ' →
      (V.beside V').legs (cutRadius fun _ => c) (besideBands b b') φ' e false = ∅ := fun hφ h1 =>
    (legs_beside_right (h'.1.isCut.mem _ (Or.inl hφ) false) h1 e false).trans (h'.2 _ hφ e)
  obtain hφ' | ⟨φ, hφ, rfl⟩ | ⟨φ, hφ, rfl⟩ := hφ'
  · have hφ'' : φ' ∈ (V.beside V').region.feet := Or.inl (Or.inl hφ')
    obtain ⟨φ, hφ, h1⟩ | ⟨φ, hφ, h1⟩ := V.exists_carriesFeet_of_mem_beside V' hφ''
    · exact hl (Or.inl ((mem_standardFeet_iff_left hφ hφ'' h1).1.1 hφ')) h1
    · exact hr (Or.inl ((mem_standardFeet_iff_right hφ hφ'' h1).1.1 hφ')) h1
  · exact hl (Or.inr hφ) fun _ _ _ => rfl
  · exact hr (Or.inr hφ) fun _ _ _ => rfl

/-- The handles of both sides, numbered one after the other. -/
theorem exists_numbering_beside {N N' : ℕ} {ι : Fin N → AttachingMap} {ι' : Fin N' → AttachingMap}
    (hι : Injective ι) (hr : range ι = V.region.feet) (hι' : Injective ι')
    (hr' : range ι' = V'.region.feet) : ∃ κ : Fin (N + N') → AttachingMap, Injective κ ∧
      range κ = (V.beside V').region.feet ∧
      (∀ j, CarriesFeet (putLeft s t V.height) (ι j) (κ (Fin.castAdd N' j))) ∧
      ∀ j, CarriesFeet (putRight s t V'.height) (ι' j) (κ (Fin.natAdd N j)) := by
  have hL := (isPositiveEmbedding_putLeft s t V.one_le_height).injective
  have hR := (isPositiveEmbedding_putRight s t V'.one_le_height).injective
  have hV := V.isFeet
  have hV' := V'.isFeet
  have hB := (V.beside V').isFeet
  have hm : ∀ j, ι j ∈ V.region.feet := fun j => hr ▸ mem_range_self j
  have hm' : ∀ j, ι' j ∈ V'.region.feet := fun j => hr' ▸ mem_range_self j
  choose κ hκ h using fun j => V.exists_carriesFeet_putLeft V' (hm j)
  choose κ' hκ' h' using fun j => V.exists_carriesFeet_putRight V' (hm' j)
  refine ⟨Fin.append κ κ', Fin.append_injective_iff.2 ⟨fun i j e => ?_, fun i j e => ?_,
    fun i j e => ?_⟩, ?_, fun j => ?_, fun j => ?_⟩
  · exact hι ((CarriesFeet.eq_iff_eq hL hV hB (hm i) (hκ i) (h i) (hm j) (hκ j) (h j)).1 e)
  · exact hι' ((CarriesFeet.eq_iff_eq hR hV' hB (hm' i) (hκ' i) (h' i) (hm' j) (hκ' j) (h' j)).1 e)
  · exact not_carriesFeet_putRight_of_putLeft (h i) (e ▸ h' j)
  · refine Subset.antisymm (range_subset_iff.2 fun j => ?_) fun φ' hφ' => ?_
    · induction j using Fin.addCases with
      | left j => exact (Fin.append_left κ κ' j).symm ▸ hκ j
      | right j => exact (Fin.append_right κ κ' j).symm ▸ hκ' j
    · obtain ⟨φ, hφ, h1⟩ | ⟨φ, hφ, h1⟩ := V.exists_carriesFeet_of_mem_beside V' hφ'
      · obtain ⟨j, rfl⟩ := hr.symm ▸ hφ
        exact ⟨Fin.castAdd N' j, (Fin.append_left κ κ' j).trans
          ((CarriesFeet.eq_iff_eq hL hV hB (hm j) (hκ j) (h j) hφ hφ' h1).2 rfl)⟩
      · obtain ⟨j, rfl⟩ := hr'.symm ▸ hφ
        exact ⟨Fin.natAdd N j, (Fin.append_right κ κ' j).trans
          ((CarriesFeet.eq_iff_eq hR hV' hB (hm' j) (hκ' j) (h' j) hφ hφ' h1).2 rfl)⟩
  · rw [Fin.append_left]
    exact h j
  · rw [Fin.append_right]
    exact h' j

end OneHandlebody

variable {s t s' t' n n' : ℕ}

/-- An embedding of one region in another one carries a family of bands to a family of bands. -/
theorem Region.IsEmbedding.isBandFamily_map {R R' : Region} {g : Space → Space}
    (he : R.IsEmbedding R' g) {b : Fin n → ℝ × ℝ → R.Front} (hb : IsBandFamily (𝓡 3) b) :
    IsBandFamily (𝓡 3) fun i q => he.map (b i q) :=
  hb.comp_of_injOn he.contMDiff_map he.injective_map.injOn
    (fun x _ => he.injective_mfderiv_map x) fun _ _ => BoundarylessManifold.isInteriorPoint

/-- The framed link of two handlebodies side by side is swept by the bands of the two links. -/
theorem Handlebody.IsSweptBy.beside {W : Handlebody s t} {W' : Handlebody s' t'}
    {b : Fin n → ℝ × ℝ → W.region.Front} {b' : Fin n' → ℝ × ℝ → W'.region.Front}
    (h : W.IsSweptBy b) (h' : W'.IsSweptBy b') :
    (W.beside W').IsSweptBy (OneHandlebody.besideBands b b') := by
  have e₁ := (bandSet_comp (W.isEmbedding_putLeft W'.toOneHandlebody).map b).trans
    (congrArg _ h.link_eq.symm)
  have e₂ := (bandSet_comp (W.isEmbedding_putRight W'.toOneHandlebody).map b').trans
    (congrArg _ h'.link_eq.symm)
  exact ⟨.append (Region.IsEmbedding.isBandFamily_map _ h.isBandFamily)
    (Region.IsEmbedding.isBandFamily_map _ h'.isBandFamily)
    ((W.disjoint_range_map_beside W'.toOneHandlebody).mono
      (e₁.le.trans (image_subset_range _ _)) (e₂.le.trans (image_subset_range _ _))),
    (congrArg₂ (· ∪ ·) e₁ e₂).symm.trans (bandSet_append _ _).symm⟩

end FurtherNotions.RelativeHandlebody

end
