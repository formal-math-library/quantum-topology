/-
The discs of a generic cobordism and those of its ends in one setting of compactness.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.CobordismDiscs
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.CobordismSetting
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.CobordismWeight
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.PulledBackDiscs
import Canon.Lemmas.FurtherProofs.KnotContact.Counts.LinkSetting
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.CobordismConfined
import Canon.Lemmas.FurtherProofs.KnotContact.Limits.Names
import Canon.Lemmas.FurtherProofs.KnotContact.Limits.TwoEndedScalings
import Canon.Lemmas.FurtherProofs.KnotContact.Limits.Words
import Canon.Lemmas.FurtherProofs.KnotContact.Weights.Classes
import Canon.Lemmas.FurtherProofs.KnotContact.Weights.PureEnds

/-!
# The setting of a generic cobordism

The discs of a cobordism, those of its lower end, and those of its upper end carried over by the
diffeomorphism are discs of one setting of compactness.

## Main definitions

* `KnotContact.Cobordism.cylinderFraming`: the framed chords of the cylinders at the two ends.
* `KnotContact.Cobordism.IsCountSetting`: the setting.

## Main result

* `KnotContact.Cobordism.IsGeneric.exists_isCountSetting`.
-/

open Set Filter Topology
open scoped Manifold

noncomputable section

namespace KnotContact.Cobordism

open Compactness

variable {K₀ K₁ : SpaceKnot} {p₀ p₁ : Space} {J₀ J₁ : Phase → Phase →L[ℝ] Phase}
  (C : Cobordism K₀ p₀ J₀ K₁ p₁ J₁) {X Y : Type} (M₁ : CountData K₁ p₁ X) (M₀ : CountData K₀ p₀ Y)
  (τ : M₁.coordinates.FramedChord → M₀.coordinates.FramedChord)

/-- The framed chords of the cylinders at the two ends of a cobordism. -/
def cylinderFraming : Chord (conormalCone K₀ ∪ fibreCone p₀) × Bool ⊕
    Chord (conormalCone K₁ ∪ fibreCone p₁) × Bool → M₀.coordinates.FramedChord :=
  Sum.elim M₀.cylinderFraming fun i => τ (M₁.cylinderFraming i)

/-- The weight `f` and the factor `κ` of the upper actions make the cobordism a target with two
ends, whose setting in the ball of radius `R` contains the discs of the cobordism and those of its
ends. -/
structure IsCountSetting (f : Phase → ℝ) (κ R : ℝ) : Prop where
  /-- Upper actions count more. -/
  ratio_lt : C.ratio < κ
  /-- The target has two ends. -/
  exists_isTwoEnded : ∃ A₀ A₁, Target.IsTwoEnded ⟨C.acs, f⟩ ⟨J₀, fun x => ‖x.2‖⁻¹⟩
    (Target.pullBack ⟨J₁, fun x => ‖x.2‖⁻¹⟩ C.map κ) A₀ A₁
  /-- The diffeomorphism keeps the ball. -/
  norm_map_le_iff : ∀ q, ‖C.map q‖ ≤ R ↔ ‖q‖ ≤ R
  /-- The setting of the lower end. -/
  isSetting_lower : IsSetting (cylindricalTargets J₀) (conormalCone K₀ ∪ fibreCone p₀) R
    (chordCylinders (conormalCone K₀ ∪ fibreCone p₀))
  /-- The setting of the upper end. -/
  isSetting_upper : IsSetting (cylindricalTargets J₁) (conormalCone K₁ ∪ fibreCone p₁) R
    (chordCylinders (conormalCone K₁ ∪ fibreCone p₁))
  /-- The setting of the cobordism. -/
  isFramedSetting : IsFramedSetting (cobordismTargets C f κ) (conormalCone K₀ ∪ fibreCone p₀) R
    (cobordismCylinders C κ) (cylinderFraming M₁ M₀ τ)
  /-- Its discs stay in the ball. -/
  isConfined : IsConfined (cobordismTargets C f κ) (conormalCone K₀ ∪ fibreCone p₀) R
    (cobordismCylinders C κ)
  /-- The discs of the cobordism. -/
  isRealised : (C.countKind M₁ M₀ τ).IsRealised id ⟨C.acs, f⟩ (conormalCone K₀ ∪ fibreCone p₀) R
    (cobordismCylinders C κ) (cylinderFraming M₁ M₀ τ) M₀.exponent (fun a => .inr (M₁.cylinder a))
      fun b => .inl (M₀.cylinder b)
  /-- The discs of the lower end. -/
  isRealised_lower : (M₀.kind J₀).IsRealised id ⟨J₀, fun x => ‖x.2‖⁻¹⟩
    (conormalCone K₀ ∪ fibreCone p₀) R (cobordismCylinders C κ) (cylinderFraming M₁ M₀ τ)
      M₀.exponent (fun b => .inl (M₀.cylinder b)) fun b => .inl (M₀.cylinder b)
  /-- The discs of the upper end, carried over. -/
  isRealised_upper : (M₁.kind J₁).IsRealised C.back
    (Target.pullBack ⟨J₁, fun x => ‖x.2‖⁻¹⟩ C.map κ) (conormalCone K₀ ∪ fibreCone p₀) R
      (cobordismCylinders C κ) (cylinderFraming M₁ M₀ τ) M₀.exponent
        (fun a => .inr (M₁.cylinder a)) fun a => .inr (M₁.cylinder a)

variable {C M₁ M₀ τ} {f : Phase → ℝ} {κ R : ℝ}

/-- The framed chords of the cylinders at the two ends are exact ones of these. -/
theorem IsGeneric.isFramedSetting (h : C.IsGeneric M₁ M₀ τ)
    (hS : IsSetting (cobordismTargets C f κ) (conormalCone K₀ ∪ fibreCone p₀) R
      (cobordismCylinders C κ)) :
    IsFramedSetting (cobordismTargets C f κ) (conormalCone K₀ ∪ fibreCone p₀) R
      (cobordismCylinders C κ) (cylinderFraming M₁ M₀ τ) where
  __ := hS
  subset := subset_rfl
  curve_eq
    | .inl i, _, hz, h0 =>
      (CountData.isOver_cylinderFraming (fun c => (h.lower.framing c).2) i).curve_eq hz h0
    | .inr i, _, hz, h0 =>
      (h.isPullBack.isOver _
        (CountData.isExact_cylinderFraming (fun c => (h.upper.framing c).1) i) _
        (CountData.isOver_cylinderFraming (fun c => (h.upper.framing c).2) i)).curve_eq hz h0

/-- The framed chords of a generic cobordism begin and end where the chords do. -/
theorem IsGeneric.fst_curve (h : C.IsGeneric M₁ M₀ τ) :
    (∀ c, ((cylinderFraming M₁ M₀ τ (.inl (.ofLinkChord c, false))).curve 0).1 = c.start.1 ∧
      ((cylinderFraming M₁ M₀ τ (.inl (.ofLinkChord c, false))).curve Real.pi).1 = c.finish.1) ∧
    ∀ c, ((cylinderFraming M₁ M₀ τ (.inr (.ofLinkChord c, false))).curve 0).1 =
        C.map.symm c.start.1 ∧
      ((cylinderFraming M₁ M₀ τ (.inr (.ofLinkChord c, false))).curve Real.pi).1 =
        C.map.symm c.finish.1 := by
  refine ⟨fun c => ?_, fun c => ?_⟩
  · have h1 := (h.lower.framing c).2.endAt_fst
    exact ⟨congrArg Prod.fst (h1 false), congrArg Prod.fst (h1 true)⟩
  · have h1 := h.upper.framing c
    have h2 := h.isPullBack.isOver _ h1.1 _ h1.2
    have h3 := (h2 0 (by simp [endStrip, Real.pi_pos.le])).2
    have h4 := (h2 (Real.pi * Complex.I) (by simp [endStrip, Real.pi_pos.le])).2
    rw [Complex.mul_I_im, Complex.ofReal_re] at h4
    refine ⟨(congrArg Prod.fst h3.symm).trans ?_, (congrArg Prod.fst h4.symm).trans ?_⟩
    · simp [unitCovector, cotangentLift, LinkChord.cylinder, flowCylinder]
    · simp [unitCovector, cotangentLift, LinkChord.cylinder, flowCylinder, LinkChord.finish,
        reebFlow, Real.pi_ne_zero]

/-- A chord of the link is nowhere over the point if it is pure. -/
theorem _root_.KnotContact.LinkChord.IsPure.fst_ne {K : SpaceKnot} {p : Space} {c : LinkChord K p}
    (hc : c.IsPure) (hp : ∀ s, K 0 s ≠ p) : c.start.1 ≠ p ∧ c.finish.1 ≠ p := by
  obtain ⟨⟨s, hs, -⟩, t, ht, -⟩ := hc
  exact ⟨hs ▸ hp s, ht ▸ hp t⟩

/-- Scalings keep cylindrical structures. -/
theorem _root_.KnotContact.IsCylindrical.isSame_scale {J : Phase → Phase →L[ℝ] Phase}
    (hJ : IsCylindrical J) {c : ℝ} (hc : 0 < c) :
    (Target.scale ⟨J, fun x => ‖x.2‖⁻¹⟩ c).IsSame ⟨J, fun x => ‖x.2‖⁻¹⟩ :=
  (isFamily_cylindricalTargets hJ).scale_mem _ ⟨eqOn_refl _ _, eqOn_refl _ _⟩ c hc

/-- Scalings keep the upper end of a cobordism, and its weight is not that of the lower end. -/
theorem isSame_scale_upper (C : Cobordism K₀ p₀ J₀ K₁ p₁ J₁) (hJ₁ : IsCylindrical J₁)
    (hκ : C.ratio < κ) :
    (∀ c : ℝ, 0 < c → ((Target.pullBack ⟨J₁, fun x => ‖x.2‖⁻¹⟩ C.map κ).scale c).IsSame
      (Target.pullBack ⟨J₁, fun x => ‖x.2‖⁻¹⟩ C.map κ)) ∧
    ∃ x ∈ punctured, ‖x.2‖⁻¹ ≠ (Target.pullBack ⟨J₁, fun x => ‖x.2‖⁻¹⟩ C.map κ).weight x := by
  obtain ⟨e, he⟩ := exists_norm_eq Space zero_le_one
  have hx : ((0, e) : Phase) ∈ punctured := norm_ne_zero_iff.1 (he ▸ one_ne_zero)
  refine ⟨fun c hc => ?_, _, hx, fun h => ?_⟩
  · rw [Target.scale_pullBack _ _ hc.ne']
    exact (hJ₁.isSame_scale hc).pullBack C.map
  · have h1 := C.lift_lt (0, e) he.le
    have h2 : 0 < ‖(cotangentLift C.map (0, e)).2‖ :=
      norm_pos_iff.2 (cotangentLift_snd_ne_zero C.map hx)
    have h3 : ‖e‖⁻¹ = κ * ‖(cotangentLift C.map (0, e)).2‖⁻¹ := h
    rw [he, inv_one, ← div_eq_mul_inv, eq_div_iff h2.ne'] at h3
    linarith

/-- The discs of a generic cobordism are discs of its setting. -/
theorem IsGeneric.isRealised (h : C.IsGeneric M₁ M₀ τ) (hκ : C.ratio < κ) {A₀ A₁ : Set Phase}
    (hf : Target.IsTwoEnded ⟨C.acs, f⟩ ⟨J₀, fun x => ‖x.2‖⁻¹⟩
      (Target.pullBack ⟨J₁, fun x => ‖x.2‖⁻¹⟩ C.map κ) A₀ A₁)
    (hS : IsFramedSetting (cobordismTargets C f κ) (conormalCone K₀ ∪ fibreCone p₀) R
      (cobordismCylinders C κ) (cylinderFraming M₁ M₀ τ))
    (hD : ∀ {k : ℕ} (x : Fin k → ℝ) (u : ℂ → Phase) (c : LinkChord K₁ p₁)
      (e : Fin k → LinkChord K₀ p₀ ⊕ LinkChord K₁ p₁), StrictMono x →
      (IsDisc (conormalCone K₀ ∪ fibreCone p₀) C.acs x u (C.upperCylinder c false)
        (fun j => C.endCylinder (e j)) ↔
      IsEndDisc ⟨C.acs, f⟩ (conormalCone K₀ ∪ fibreCone p₀) R (cobordismCylinders C κ) x
        (.inr (.ofLinkChord c, false))
        (fun j => (e j).elim (fun b => .inl (.ofLinkChord b, false))
          fun a => .inr (.ofLinkChord a, true)) u)) :
    (C.countKind M₁ M₀ τ).IsRealised id ⟨C.acs, f⟩ (conormalCone K₀ ∪ fibreCone p₀) R
      (cobordismCylinders C κ) (cylinderFraming M₁ M₀ τ) M₀.exponent (fun a => .inr (M₁.cylinder a))
        fun b => .inl (M₀.cylinder b) where
  injective := ⟨fun a a' e => h.upper.injective (Chord.linkEquiv.injective
      (congrArg Prod.fst (Sum.inr.inj e))),
    fun b b' e => h.lower.injective (Chord.linkEquiv.injective (congrArg Prod.fst (Sum.inl.inj e)))⟩
  action_pos := ⟨fun a => mul_pos ((one_pos.trans C.one_lt_ratio).trans hκ) (M₁.chord a).length_pos,
    fun b => (M₀.chord b).length_pos⟩
  hasScalings := by
    obtain ⟨h₁, x, hx, hne⟩ := isSame_scale_upper C h.upper.isAdmissible.1 hκ
    exact hf.hasScalings (fun c hc => h.lower.isAdmissible.1.isSame_scale hc) h₁ hx hne
  back_move _ _ _ := rfl
  exists_isEndDisc := by
    rintro ⟨⟨k, x, u, top, chord, hu⟩, ⟨a, b⟩, ha, hb⟩
    dsimp only at ha b hb
    subst ha
    obtain rfl : chord = fun i => .inl (M₀.chord (b i)) := funext hb
    exact ⟨hu.strictMono, u, fun z => rfl, (hD x u _ _ hu.strictMono).1 hu, fun β m => Iff.rfl⟩
  exists_disc {k b a c u} hb hu := by
    have h1 := (hD b u (M₁.chord a) (fun i => .inl (M₀.chord (c i))) hb).2 hu
    exact ⟨⟨⟨k, b, u, M₁.chord a, fun i => .inl (M₀.chord (c i)), h1⟩, (a, c), rfl, fun i => rfl⟩,
      rfl, rfl, fun z => rfl⟩
  eq_zero_or := by
    refine or_iff_not_imp_left.2 fun h0 k b a c u hu t ht => ?_
    have h1 : range M₀.chord = {c | c.IsPure} := h.lower.range_eq.resolve_right fun h1 => h0 h1.2
    have h2 : range M₁.chord = {c | c.IsPure} :=
      h.upper.range_eq.resolve_right fun h1 => h0 (h.exponent_eq ▸ h1.2)
    refine (hS.isFramedDisc hu).fst_ne (fun i => (h1.subset (mem_range_self (c i))).fst_curve_ne
      (h.lower.framing _).2) (fun h3 => ?_) ht
    have h4 := congrArg C.map ((h.fst_curve.2 (M₁.chord a)).1.symm.trans h3)
    rw [C.map.apply_symm_apply, C.map_point] at h4
    exact (((h2.subset (mem_range_self a)).fst_ne M₁.coordinates.ne).1 h4).elim

/-- The discs of the upper end of a cobordism, carried over by the diffeomorphism. -/
theorem isEndDisc_upper_iff (C : Cobordism K₀ p₀ J₀ K₁ p₁ J₁) (hκ : 0 < κ)
    (hR : ∀ q, ‖C.map q‖ ≤ R ↔ ‖q‖ ≤ R) {α : Type*} {b : α → ℝ} {c} {e : α → _} {w : ℂ → Phase} :
    IsEndDisc (Target.pullBack ⟨J₁, fun x => ‖x.2‖⁻¹⟩ C.map κ) (conormalCone K₀ ∪ fibreCone p₀) R
      (cobordismCylinders C κ) b (.inr c) (fun i => .inr (e i)) w ↔
    IsEndDisc ⟨J₁, fun x => ‖x.2‖⁻¹⟩ (conormalCone K₁ ∪ fibreCone p₁) R (chordCylinders _) b c e
      (cotangentLift C.map ∘ w) := by
  have h := isEndDisc_pullBack_iff (T := ⟨J₁, fun x => ‖x.2‖⁻¹⟩) (V := chordCylinders _)
    (L := conormalCone K₁ ∪ fibreCone p₁) (b := b) (c := c) (e := e) (w := w) C.map hκ.ne' hR
  rw [C.preimage_union] at h
  exact (isEndDisc_relabel_iff (V' := cobordismCylinders C κ) (j := Sum.inr)
    fun i => ⟨rfl, rfl⟩).trans h

/-- The discs of the upper end of a generic cobordism, carried over by the diffeomorphism, are discs
of its setting. -/
theorem IsGeneric.isRealised_upper (h : C.IsGeneric M₁ M₀ τ) (hκ : 0 < κ)
    (hR : ∀ q, ‖C.map q‖ ≤ R ↔ ‖q‖ ≤ R)
    (hS : IsFramedSetting (cobordismTargets C f κ) (conormalCone K₀ ∪ fibreCone p₀) R
      (cobordismCylinders C κ) (cylinderFraming M₁ M₀ τ))
    (hS₁ : IsFramedSetting (cylindricalTargets J₁) (conormalCone K₁ ∪ fibreCone p₁) R
      (chordCylinders _) M₁.cylinderFraming)
    (h₁ : (M₁.kind J₁).IsRealised id ⟨J₁, fun x => ‖x.2‖⁻¹⟩ (conormalCone K₁ ∪ fibreCone p₁) R
      (chordCylinders _) M₁.cylinderFraming M₁.exponent M₁.cylinder M₁.cylinder) :
    (M₁.kind J₁).IsRealised C.back (Target.pullBack ⟨J₁, fun x => ‖x.2‖⁻¹⟩ C.map κ)
      (conormalCone K₀ ∪ fibreCone p₀) R (cobordismCylinders C κ) (cylinderFraming M₁ M₀ τ)
        M₀.exponent (fun a => .inr (M₁.cylinder a)) fun a => .inr (M₁.cylinder a) := by
  have hdisc {k : ℕ} {b : Fin k → ℝ} {a : X} {c : Fin k → X} {w : ℂ → Phase} :=
    isEndDisc_upper_iff C hκ hR (b := b) (c := M₁.cylinder a) (e := fun i => M₁.cylinder (c i))
      (w := w)
  have hsymm (u : ℂ → Phase) :
      cotangentLift C.map ∘ (fun z => cotangentLift C.map.symm (u z)) = u :=
    funext fun z => cotangentLift_apply_symm C.map (u z)
  have hzero : M₀.exponent = 0 ∨ ∀ {k : ℕ} {b : Fin k → ℝ} {a : X} {c : Fin k → X} {w : ℂ → Phase},
      IsEndDisc (Target.pullBack ⟨J₁, fun x => ‖x.2‖⁻¹⟩ C.map κ) (conormalCone K₀ ∪ fibreCone p₀) R
        (cobordismCylinders C κ) b (.inr (M₁.cylinder a)) (fun i => .inr (M₁.cylinder (c i))) w →
          ∀ t : ℝ, (∀ i, t ≠ b i) → (w t).1 ≠ p₀ := by
    rw [← h.exponent_eq]
    exact h₁.eq_zero_or.imp_right fun h2 k b a c w hw t ht h3 =>
      h2 (hdisc.1 hw) t ht ((congrArg C.map h3).trans C.map_point)
  have hex := CountData.isExact_cylinderFraming fun c => (h.upper.framing c).1
  refine ⟨⟨Sum.inr_injective.comp h₁.injective.1, Sum.inr_injective.comp h₁.injective.2⟩,
    ⟨fun a => mul_pos hκ (h₁.action_pos.1 a), fun a => mul_pos hκ (h₁.action_pos.1 a)⟩,
    .inl ⟨rfl, fun c hc => ?_⟩, fun g c u => ?_, fun D => ?_, fun {k b a c w} hb hw => ?_, hzero⟩
  · rw [Target.scale_pullBack _ _ hc.ne']
    exact (h.upper.isAdmissible.1.isSame_scale hc).pullBack C.map
  · ext z : 1
    exact cotangentLift_scaleFibre C.map.symm c (u (g • z))
  · obtain ⟨h2, u, hu, h3, h4⟩ := h₁.exists_isEndDisc D
    have h5 := hdisc.2 (hsymm u ▸ h3)
    refine ⟨h2, fun z => cotangentLift C.map.symm (u z),
      fun z => congrArg (cotangentLift C.map.symm) (hu z), h5, fun β m => (h4 β m).trans ?_⟩
    refine ⟨fun ⟨A, hA, hβ, hm⟩ => ⟨A, h.isPullBack.hasClasses (fun i => hex _) (hex _)
      (hS₁.isFramedDisc h3) hA, hβ, h.exponent_eq ▸ hm⟩, fun ⟨A, hA, hβ, hm⟩ => ?_⟩
    obtain ⟨B, hB⟩ := (hS₁.isFramedDisc h3).exists_hasClasses h2
    obtain ⟨h6, h7⟩ := hS.eq_of_hasClasses h5 h2 (hzero.imp_right fun h => h h5) hA
      (h.isPullBack.hasClasses (fun i => hex _) (hex _) (hS₁.isFramedDisc h3) hB)
    refine ⟨B, hB, ?_, ?_⟩
    · simpa only [h6] using hβ
    · rw [h.exponent_eq, ← h7, hm]
  · obtain ⟨D, h2, h3, h4⟩ := h₁.exists_disc hb (hdisc.1 hw)
    exact ⟨D, h2, h3, fun z => (congrArg (cotangentLift C.map.symm) (h4 z)).trans
      (cotangentLift_symm_apply C.map (w z))⟩

/-- The diffeomorphism of a cobordism keeps large balls. -/
theorem exists_norm_map_le_iff (C : Cobordism K₀ p₀ J₀ K₁ p₁ J₁) :
    ∃ R₀ : ℝ, ∀ R ≥ R₀, ∀ q, ‖C.map q‖ ≤ R ↔ ‖q‖ ≤ R := by
  obtain ⟨R₀, h⟩ := C.far
  obtain ⟨e, he⟩ := exists_norm_eq Space zero_le_one
  have h1 (q : Space) (hq : R₀ ≤ ‖q‖) : C.map q = q :=
    (h (q, e) (norm_ne_zero_iff.1 (he.trans_ne one_ne_zero)) hq).1
  refine ⟨R₀, fun R hR q => ⟨fun hq => ?_, fun hq => ?_⟩⟩
  · by_contra! h2
    exact h2.not_ge (h1 q (hR.le.trans h2.le) ▸ hq)
  · by_contra! h2
    exact h2.not_ge ((C.map.injective (h1 _ (hR.le.trans h2.le))).symm ▸ hq)

/-- **The setting of a generic cobordism.** -/
theorem IsGeneric.exists_isCountSetting (h : C.IsGeneric M₁ M₀ τ) :
    ∃ (f : Phase → ℝ) (κ R₀ : ℝ), ∀ R ≥ R₀, C.IsCountSetting M₁ M₀ τ f κ R := by
  have hκ := lt_add_one C.ratio
  have hJ₀ := h.lower.isAdmissible.1
  have hJ₁ := h.upper.isAdmissible.1
  obtain ⟨f, A₀, A₁, hf⟩ := exists_isTwoEnded C hJ₀ hJ₁ hκ
  obtain ⟨R₁, h1⟩ := exists_isSetting_cobordismTargets C hJ₀ hJ₁ h.lower.hasMorseLinkChords
    h.upper.hasMorseLinkChords hκ hf
  obtain ⟨R₂, h2⟩ := exists_isDisc_iff_isEndDisc C hJ₀ hJ₁ h.lower.hasMorseLinkChords
    h.upper.hasMorseLinkChords hf
  obtain ⟨R₃, h3⟩ := h.lower.exists_isRealised
  obtain ⟨R₄, h4⟩ := h.upper.exists_isRealised
  obtain ⟨R₅, h5⟩ := C.exists_norm_map_le_iff
  obtain ⟨R₆, h6⟩ := C.exists_isConfined h.lower.isAdmissible h.upper.isAdmissible
  refine ⟨f, C.ratio + 1, max (max R₁ R₂) (max (max R₃ R₆) (max R₄ R₅)), fun R hR => ?_⟩
  simp only [ge_iff_le, max_le_iff] at hR
  have hS := h.isFramedSetting (h1 R hR.1.1)
  exact {
    ratio_lt := hκ
    exists_isTwoEnded := ⟨A₀, A₁, hf⟩
    norm_map_le_iff := h5 R hR.2.2.2
    isSetting_lower := (h3 R hR.2.1.1).1.toIsSetting
    isSetting_upper := (h4 R hR.2.2.1).1.toIsSetting
    isFramedSetting := hS
    isConfined := h6 R hR.2.1.2 f _ hS.toIsSetting
    isRealised := h.isRealised hκ hf hS (h2 R hR.1.2)
    isRealised_lower := (h3 R hR.2.1.1).2.relabel (j := Sum.inl) Sum.inl_injective
      (fun i => ⟨rfl, rfl⟩) fun i => rfl
    isRealised_upper := h.isRealised_upper ((one_pos.trans C.one_lt_ratio).trans hκ)
      (h5 R hR.2.2.2) hS (h4 R hR.2.2.1).1 (h4 R hR.2.2.1).2 }

/-- Only small scalings carry the target of a cobordism near its lower end. -/
theorem IsCountSetting.tendsto_zero (hs : C.IsCountSetting M₁ M₀ τ f κ R)
    (h : C.IsGeneric M₁ M₀ τ) {c : ℕ → ℝ} (hc : ∀ n, 0 < c n) {T : Target}
    (hT : TendstoTarget (fun n => Target.scale ⟨C.acs, f⟩ (c n)) T)
    (hsame : T.IsSame ⟨J₀, fun x => ‖x.2‖⁻¹⟩) : Tendsto c atTop (𝓝 0) := by
  obtain ⟨A₀, A₁, hf⟩ := hs.exists_isTwoEnded
  obtain ⟨h₁, x, hx, hne⟩ := isSame_scale_upper C h.upper.isAdmissible.1 hs.ratio_lt
  exact hf.tendsto_zero (fun c hc => h.lower.isAdmissible.1.isSame_scale hc) h₁ hx hne hc hT hsame

/-- Only large scalings carry the target of a cobordism near its upper end. -/
theorem IsCountSetting.tendsto_atTop (hs : C.IsCountSetting M₁ M₀ τ f κ R)
    (h : C.IsGeneric M₁ M₀ τ) {c : ℕ → ℝ} (hc : ∀ n, 0 < c n) {T : Target}
    (hT : TendstoTarget (fun n => Target.scale ⟨C.acs, f⟩ (c n)) T)
    (hsame : T.IsSame (Target.pullBack ⟨J₁, fun x => ‖x.2‖⁻¹⟩ C.map κ)) :
    Tendsto c atTop atTop := by
  obtain ⟨A₀, A₁, hf⟩ := hs.exists_isTwoEnded
  obtain ⟨h₁, x, hx, hne⟩ := isSame_scale_upper C h.upper.isAdmissible.1 hs.ratio_lt
  exact hf.tendsto_atTop (fun c hc => h.lower.isAdmissible.1.isSame_scale hc) h₁ hx hne hc hT hsame

end KnotContact.Cobordism

end
