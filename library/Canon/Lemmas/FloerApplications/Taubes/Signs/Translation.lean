/-
The sign of a current is that of its translates.
-/
import Canon.Lemmas.FloerApplications.Taubes.GivenSign
import Canon.Lemmas.FloerApplications.Taubes.Regularity.Carried
import Canon.Lemmas.FloerTheory.RectangleSigns.PushAppend
import Canon.Lemmas.FurtherProofs.InstantonKnot.Official.BorderPush

/-!
# Signs of translated currents

Translated curves have the same normal sections, forms of type `(0,1)` and normal operators, so a
current and its translates have the same sign.

## Main definitions

* `FarFloer.Taubes.shiftEquiv`: sections and forms along translated curves in another numbering.

## Main results

* `FarFloer.Taubes.normalOperator_shift`: the normal operator of translated curves.
* `FarFloer.Taubes.hasCurrentSign_translate_iff`: the sign of a translated current.
-/

open Complex EmbeddedContact Set
open FarTopology.InstantonClosed (BorderEquiv)
open SingularInstanton (Border)
open scoped ContDiff Manifold

noncomputable section

namespace FarFloer.Taubes

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x}

theorem normalPart_shift (v : Parametrisation M) (c : ℝ) (z : v.Domain) :
    normalPart α J (v.shift c) z = normalPart α J v z :=
  congrArg (fun L : ℂ →L[ℝ] ℝ × Space => ContinuousLinearMap.id ℝ (ℝ × Space) -
    ∑ h ∈ ({1, I} : Finset ℂ), ((metricForm α J (v.map z).2 (L h) (L h))⁻¹ •
      metricForm α J (v.map z).2 (L h)).smulRight (L h)) (curveDeriv_shift v c z)

theorem linearisedEquation_shift (v : Parametrisation M) (c : ℝ) (η : v.Domain → ℝ × Space)
    (z : v.Domain) : linearisedEquation α J (v.shift c) η z = linearisedEquation α J v η z :=
  congrArg (fun L : ℂ →L[ℝ] ℝ × Space => alongDeriv v η z +
    (complexStructure α J (v.map z).2).comp ((alongDeriv v η z).comp mulI) +
      (fderiv ℝ (structureInChart α J (v.map z).2) (extChartAt (𝓡 3) (v.map z).2 (v.map z).2)
        (η z).2).comp (L.comp mulI)) (curveDeriv_shift v c z)

/-- The function `l` decays exponentially where `h` is positive and grows less than every
exponential where `h` is negative, relative to `m`. -/
private def Decays {S R : Type*} (s : Set S) (h : S → ℝ) (l m : S → R → ℝ) : Prop :=
  (∃ δ > 0, ∃ C : ℝ, ∀ z ∈ s, ∀ a, 0 ≤ h z → l z a ≤ C * Real.exp (-δ * h z) * m z a) ∧
    ∀ ε > 0, ∃ C : ℝ, ∀ z ∈ s, ∀ a, h z ≤ 0 → l z a ≤ C * Real.exp (-ε * h z) * m z a

private theorem Decays.add {S R : Type*} {s : Set S} {h : S → ℝ} {l m : S → R → ℝ}
    (hm : ∀ z a, 0 ≤ m z a) (H : Decays s h l m) (c : ℝ) : Decays s (fun z => h z + c) l m := by
  obtain ⟨⟨δ, hδ, C, h1⟩, h2⟩ := H
  have key {z : S} {a : R} {b b' K w : ℝ} (hz : l z a ≤ K * Real.exp b * m z a) (hb : b ≤ b' + w) :
      l z a ≤ |K| * Real.exp w * Real.exp b' * m z a := by
    refine hz.trans (mul_le_mul_of_nonneg_right ?_ (hm z a))
    rw [mul_assoc, ← Real.exp_add, add_comm w]
    exact mul_le_mul (le_abs_self K) (Real.exp_le_exp.2 hb) (Real.exp_pos _).le (abs_nonneg K)
  have hle {z : S} {a : R} {K K' b : ℝ} (hz : l z a ≤ K * Real.exp b * m z a) (hK : K ≤ K') :
      l z a ≤ K' * Real.exp b * m z a :=
    hz.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hK (Real.exp_pos b).le)
      (hm z a))
  constructor
  · obtain ⟨C₁, h3⟩ := h2 1 one_pos
    refine ⟨δ, hδ, max (|C| * Real.exp (δ * c)) (|C₁| * Real.exp (|c| + δ * |c|)),
      fun z hz a h0 => ?_⟩
    rcases le_total 0 (h z) with h4 | h4
    · exact hle (key (h1 z hz a h4) (by linarith)) (le_max_left _ _)
    · refine hle (key (h3 z hz a h4) ?_) (le_max_right _ _)
      nlinarith [le_abs_self c]
  · intro ε hε
    obtain ⟨C₁, h3⟩ := h2 ε hε
    refine ⟨max (|C| * Real.exp 0) (|C₁| * Real.exp (ε * c)), fun z hz a h0 => ?_⟩
    rcases le_total 0 (h z) with h4 | h4
    · refine hle (key (h1 z hz a h4) ?_) (le_max_left _ _)
      nlinarith
    · exact hle (key (h3 z hz a h4) (by linarith)) (le_max_right _ _)

private theorem decays_add_iff {S R : Type*} {s : Set S} {h : S → ℝ} {l m : S → R → ℝ}
    (hm : ∀ z a, 0 ≤ m z a) (c : ℝ) : Decays s (fun z => h z + c) l m ↔ Decays s h l m := by
  refine ⟨fun H => ?_, fun H => H.add hm c⟩
  have h3 := H.add hm (-c)
  simp only [add_neg_cancel_right] at h3
  exact h3

variable {ι κ : Type*} (u : ι → Parametrisation M) (e : κ ≃ ι) (c : ℝ)

/-- Sections along translated curves, in another numbering. -/
def sectionShift : SectionAlong u ≃ₗ[ℝ] SectionAlong fun k => (u (e k)).shift c :=
  (LinearEquiv.piCongrLeft ℝ (fun k => (u k).Domain → ℝ × Space) e).symm

/-- Forms along translated curves, in another numbering. -/
def formShift : FormAlong u ≃ₗ[ℝ] FormAlong fun k => (u (e k)).shift c :=
  (LinearEquiv.piCongrLeft ℝ (fun k => (u k).Domain → ℂ →L[ℝ] ℝ × Space) e).symm

theorem normalEquation_shift (η : SectionAlong u) :
    normalEquation α J (fun k => (u (e k)).shift c) (sectionShift u e c η) =
      formShift u e c (normalEquation α J u η) := by
  funext k z
  by_cases hz : z ∈ (u (e k)).punctures
  · exact (if_pos hz).trans (if_pos hz).symm
  · exact (if_neg hz).trans ((congrArg₂ ContinuousLinearMap.comp (normalPart_shift (u (e k)) c z)
      (linearisedEquation_shift (u (e k)) c (η (e k)) z)).trans (if_neg hz).symm)

/-- The normal operator of translated curves. -/
theorem normalOperator_shift (b : (k : ι) → (u k).Domain → ℝ) (η : SectionAlong u) :
    normalOperator α J (fun k => (u (e k)).shift c) (fun k => b (e k)) (sectionShift u e c η) =
      formShift u e c (normalOperator α J u b η) := by
  funext k z
  have h1 := congrFun₂ (normalEquation_shift (α := α) (J := J) u e c η) k z
  have h2 := congrFun₂ (normalEquation_shift (α := α) (J := J) u e c (rotateSection α J u η)) k z
  exact congrArg₂ (fun x y => x - (b (e k) z / 2) •
    (x + (complexStructure α J ((u (e k)).map z).2).comp y)) h1 h2

theorem translationField_shift :
    translationField α J (fun k => (u (e k)).shift c) =
      sectionShift u e c (translationField α J u) := by
  funext k z
  by_cases hz : z ∈ (u (e k)).punctures
  · exact (if_pos hz).trans (if_pos hz).symm
  · exact (if_neg hz).trans ((congrArg (· (1, 0)) (normalPart_shift (u (e k)) c z)).trans
      (if_neg hz).symm)

theorem sectionShift_mem_normalSections {η : SectionAlong u} :
    sectionShift u e c η ∈ normalSections α J (fun k => (u (e k)).shift c) ↔
      η ∈ normalSections α J u := by
  refine Iff.trans (forall_congr' fun k => ?_) e.forall_congr_right
  have h5 := decays_add_iff (s := (u (e k)).interior) (h := fun z => ((u (e k)).map z).1)
    (l := fun z (_ : Unit) => metricLength α J ((u (e k)).map z).2 (η (e k) z)) (m := fun _ _ => 1)
    (fun _ _ => zero_le_one) c
  simp only [Decays, mul_one, forall_const] at h5
  exact and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl (and_congr
    (forall₂_congr fun z _ => Eq.congr_left (congrArg (· (η (e k) z))
      (normalPart_shift (u (e k)) c z))) h5)))

theorem formShift_mem_normalTargets {f : FormAlong u} :
    formShift u e c f ∈ normalTargets α J (fun k => (u (e k)).shift c) ↔
      f ∈ normalTargets α J u := by
  refine Iff.trans (forall_congr' fun k => ?_) e.forall_congr_right
  have h5 := decays_add_iff (s := (u (e k)).interior) (h := fun z => ((u (e k)).map z).1)
    (l := fun z a => metricLength α J ((u (e k)).map z).2 (f (e k) z a))
    (m := fun z a => metricLength α J ((u (e k)).map z).2 (curveDeriv (u (e k)) z a))
    (fun _ _ => Real.sqrt_nonneg _) c
  have h6 (z : (u (e k)).Domain) : curveDeriv ((u (e k)).shift c) z = curveDeriv (u (e k)) z :=
    curveDeriv_shift (u (e k)) c z
  refine and_congr Iff.rfl (and_congr Iff.rfl (and_congr (forall₂_congr fun z _ => forall_congr'
    fun a => and_congr (Eq.congr_left (congrArg (· (f (e k) z a))
      (normalPart_shift (u (e k)) c z))) Iff.rfl) (Iff.trans ?_ h5)))
  refine iff_of_eq (congrArg (Decays (u (e k)).interior _ _) (funext₂ fun z a => congrArg
    (fun L : ℂ →L[ℝ] ℝ × Space => metricLength α J ((u (e k)).map z).2 (L a)) (h6 z)))

/-- Translated curves, in another numbering. -/
def shiftEquiv : BorderEquiv (normalSections α J u) (normalTargets α J u) (normalForms u)
    (normalSections α J fun k => (u (e k)).shift c) (normalTargets α J fun k => (u (e k)).shift c)
    (normalForms fun k => (u (e k)).shift c) where
  unknown := sectionShift u e c
  rhs := formShift u e c
  mem_unknown _ := sectionShift_mem_normalSections u e c
  mem_rhs _ := formShift_mem_normalTargets u e c
  mem_form q := by
    constructor
    · rintro ⟨k, z, hz, w, h⟩
      refine ⟨e k, z, hz, w, funext fun η => ?_⟩
      exact (congrArg q ((sectionShift u e c).symm_apply_apply η)).symm.trans
        (congrFun h (sectionShift u e c η))
    · rintro ⟨i, z, hz, w, rfl⟩
      obtain ⟨k, rfl⟩ := e.surjective i
      refine ⟨k, z, hz, w, funext fun η => ?_⟩
      exact congrArg (fun η => w (η k z)) ((sectionShift u e c).apply_symm_apply η)

variable {u} {d : OrientationData α J} (lab : EndLabels u)

/-- The labels of translated curves. -/
def shiftLabels : EndLabels fun k => (u (e k)).shift c := fun k => lab (e k)

/-- The ends of translated curves. -/
def shiftEnds : (Σ k, (u k).Domain) ≃ Σ k, ((u (e k)).shift c).Domain :=
  (Equiv.sigmaCongrLeft (β := fun k => (u k).Domain) e).symm

variable {lab}

theorem isLabelling_shift (h : lab.IsLabelling d) : (shiftLabels e c lab).IsLabelling d :=
  fun k q hq => ⟨(h (e k) q hq).1.shift c, (h (e k) q hq).2⟩

theorem carryTarget_shift (x : Σ k, ((u (e k)).shift c).Domain) (T : ℝ) (f : CylinderField) :
    (shiftLabels e c lab).carryTarget d x T f =
      formShift u e c (lab.carryTarget d ⟨e x.1, x.2⟩ T f) := by
  classical
  funext k
  obtain ⟨i, q⟩ := x
  rcases eq_or_ne k i with rfl | hk
  · refine (Function.update_self ..).trans (Eq.trans (funext fun z => ?_)
      (Function.update_self (β := fun k => (u k).Domain → ℂ →L[ℝ] ℝ × Space) ..).symm)
    refine if_congr Iff.rfl (congrArg (ContinuousLinearMap.comp · _) ?_) rfl
    exact normalPart_shift (u (e k)) c z
  · have h : lab.carryTarget d ⟨e i, q⟩ T f (e k) = 0 :=
      Function.update_of_ne (e.injective.ne hk) ..
    exact (Function.update_of_ne hk ..).trans h.symm

theorem readSection_shift (x : Σ k, ((u (e k)).shift c).Domain) (T : ℝ) (η : SectionAlong u) :
    (shiftLabels e c lab).readSection d x T (sectionShift u e c η) =
      lab.readSection d ⟨e x.1, x.2⟩ T η := rfl

theorem endBorder_shift (x : Σ k, ((u (e k)).shift c).Domain) (T : ℝ) :
    (shiftLabels e c lab).endBorder d x T =
      (shiftEquiv (α := α) (J := J) u e c).push (lab.endBorder d ⟨e x.1, x.2⟩ T) := by
  let b := d.framing (lab.orbit (e x.1) x.2) (lab.cover (e x.1) x.2)
  have h1 : (fun j => (shiftLabels e c lab).carryTarget d x T (b.ψ j)) =
      fun j => formShift u e c (lab.carryTarget d ⟨e x.1, x.2⟩ T (b.ψ j)) :=
    funext fun j => carryTarget_shift e c x T (b.ψ j)
  have h2 : (fun η => b.Q ((shiftLabels e c lab).readSection d x T η)) =
      fun η => b.Q (lab.readSection d ⟨e x.1, x.2⟩ T ((sectionShift u e c).symm η)) :=
    funext fun η => congrArg b.Q ((congrArg _ ((sectionShift u e c).apply_symm_apply η)).symm.trans
      (readSection_shift e c x T _))
  exact congrArg₂ (fun ψ Q => (⟨b.m, b.n, ψ, Q, b.M⟩ : Border _ _)) h1 h2

theorem withEnds_shift (b : Border (SectionAlong u) (FormAlong u)) (L : List (Σ k, (u k).Domain))
    (T : ℝ) : (shiftLabels e c lab).withEnds d ((shiftEquiv (α := α) (J := J) u e c).push b)
        (L.map (shiftEnds e c)) T =
      (shiftEquiv (α := α) (J := J) u e c).push (lab.withEnds d b L T) := by
  rw [EndLabels.withEnds, List.foldl_map, EndLabels.withEnds]
  refine List.foldl_hom _ fun b x => ?_
  rw [FloerTheory.RectangleSigns.borderEquiv_push_append, endBorder_shift]
  exact congrArg (fun x => (BorderEquiv.push _ b).append (BorderEquiv.push _ (lab.endBorder d x T)))
    ((shiftEnds e c).symm_apply_apply x)

/-- The ends of translated curves in the same order. -/
theorem isListing_shift {σ : ℤˣ} {L : List (Σ k, (u k).Domain)} (h : lab.IsListing d σ L) :
    (shiftLabels e c lab).IsListing d σ (L.map (shiftEnds e c)) := by
  refine ⟨h.1.map (shiftEnds e c).injective, fun x => ?_, ?_⟩
  · refine Iff.trans ?_ (h.2.1 ⟨e x.1, x.2⟩)
    rw [List.mem_map]
    refine ⟨fun ⟨y, hy, h⟩ => ?_, fun h => ⟨_, h, (shiftEnds e c).apply_symm_apply x⟩⟩
    have h1 : y = ⟨e x.1, x.2⟩ := (shiftEnds e c).eq_symm_apply.2 h
    exact h1 ▸ hy
  · rw [List.pairwise_map]
    refine h.2.2.imp fun {x y} hxy => ?_
    have h1 (x : Σ k, (u k).Domain) : (shiftLabels e c lab).orbit (shiftEnds e c x).1
        (shiftEnds e c x).2 = lab.orbit x.1 x.2 :=
      congrArg (fun x : Σ k, (u k).Domain => lab.orbit x.1 x.2)
        ((shiftEnds e c).symm_apply_apply x)
    rwa [h1, h1]

theorem carriesWithSign_shift {neg pos : List (Σ k, (u k).Domain)}
    {b b' : Border (SectionAlong u) (FormAlong u)} {σ : ℤ}
    (h : lab.CarriesWithSign d neg pos b b' σ) :
    (shiftLabels e c lab).CarriesWithSign d (neg.map (shiftEnds e c)) (pos.map (shiftEnds e c))
      ((shiftEquiv (α := α) (J := J) u e c).push b)
      ((shiftEquiv (α := α) (J := J) u e c).push b') σ := by
  obtain ⟨T₀, h⟩ := h
  refine ⟨T₀, fun T hT => ?_⟩
  rw [withEnds_shift, withEnds_shift]
  obtain ⟨-, F, hF⟩ := (h T hT).1 0 ⟨le_rfl, zero_le_one⟩
  exact (shiftEquiv u e c).transportSign_push (fun w hw w' hw' => by
    rw [← hF] at hw hw' ⊢; exact F.sub_mem hw hw') (hF ▸ F.zero_mem)
      (fun r η => normalOperator_shift u e c (lab.switchFunction T r) η) (h T hT)

theorem isTranslationBorder_shift {b : Border (SectionAlong u) (FormAlong u)}
    (h : IsTranslationBorder α J u b) : IsTranslationBorder α J (fun k => (u (e k)).shift c)
      ((shiftEquiv (α := α) (J := J) u e c).push b) :=
  ⟨h.1, h.2.1, ((shiftEquiv u e c).isFraming_push_iff (normalOperator_shift u e c 0) b).2 h.2.2.1,
    fun i => (h.2.2.2 i).trans_eq (congrArg (fun η => b.Q η i)
      (((sectionShift u e c).symm_apply_apply _).symm.trans
        (congrArg (sectionShift u e c).symm (translationField_shift u e c).symm)))⟩

variable {p m : Set M →₀ ℕ} {𝒞 : Set (ℝ × M) →₀ ℕ}

theorem IsGivenSign.translate {σ : ℤ} (h : IsGivenSign d p m 𝒞 σ) (c : ℝ) :
    IsGivenSign d p m (EmbeddedContact.translate c 𝒞) σ := by
  obtain ⟨hσ, u, hu, hi, lab, neg, pos, b, b', ⟨h1, h2, h3⟩, h4, h5, h6⟩ := isGivenSign_iff.1 h
  obtain ⟨e, -, he⟩ := hu.translate c
  refine isGivenSign_iff.2 ⟨hσ, _, he, fun k z hz => ?_, shiftLabels e c lab,
    neg.map (shiftEnds e c), pos.map (shiftEnds e c), _, _,
    ⟨isLabelling_shift e c h1, isListing_shift e c h2, isListing_shift e c h3⟩,
    isTranslationBorder_shift e c h4, ?_, carriesWithSign_shift e c h6⟩
  · have h7 : curveDeriv ((u (e k)).shift c) z = curveDeriv (u (e k)) z :=
      curveDeriv_shift (u (e k)) c z
    exact h7 ▸ hi (e k) z hz
  · exact FurtherProofs.InstantonKnot.Official.isComplexFraming_push (shiftEquiv u e c)
      (fun η _ => normalOperator_shift u e c 1 η) (fun _ => rfl) (fun _ => rfl) h5

theorem isGivenSign_translate_iff {σ : ℤ} (c : ℝ) :
    IsGivenSign d p m (EmbeddedContact.translate c 𝒞) σ ↔ IsGivenSign d p m 𝒞 σ := by
  refine ⟨fun h => ?_, fun h => h.translate c⟩
  have h1 := h.translate (-c)
  have h2 := translate_translate_neg (-c) 𝒞
  rw [neg_neg] at h2
  rwa [h2] at h1

/-- **The sign of a current is that of its translates.** -/
theorem hasCurrentSign_translate_iff {σ : ℤ} (c : ℝ) :
    HasCurrentSign d p m (EmbeddedContact.translate c 𝒞) σ ↔ HasCurrentSign d p m 𝒞 σ := by
  simp only [HasCurrentSign, isGivenSign_translate_iff]

end FarFloer.Taubes
