/-
The discs of a link with two positive punctures in its setting of compactness.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Counts.ConormalDifferential
import Canon.Lemmas.FurtherProofs.KnotContact.Counts.LinkSetting
import Canon.Lemmas.FurtherProofs.KnotContact.Limits.DoubleMaps

/-!
# Discs with two positive punctures in the setting of a link

The ends of the cylinders over the chords of a link are exchanged by turning the half plane about.
With this the discs with a second positive puncture are discs of the setting of compactness.

## Main definition

* `KnotContact.Compactness.flipCylinder`: the cylinder with its ends exchanged.

## Main results

* `KnotContact.CountData.isFlip`
* `KnotContact.CountData.IsGenericProduct.exists_isRealisedDouble`
-/

open Set Filter Topology
open Multiplicative (ofAdd)

noncomputable section

namespace KnotContact

open Compactness

variable {K : SpaceKnot} {p : Space}

/-- The transformation `z ↦ -1 / z` of the half plane in the strip. -/
theorem halfLog_neg_inv {z : ℂ} (hz : z ∈ upperHalf) (h0 : z ≠ 0) :
    halfLog (-z⁻¹) = Real.pi * Complex.I - halfLog z := by
  have h1 : Complex.exp (Real.pi * Complex.I - halfLog z) = -z⁻¹ := by
    rw [halfLog_eq_log hz h0, Complex.exp_sub, Complex.exp_pi_mul_I, Complex.exp_log h0,
      neg_div, one_div]
  have h2 : (halfLog z).im = z.arg := by rw [halfLog_eq_log hz h0, Complex.log_im]
  have h3 : (Real.pi * Complex.I - halfLog z).im = Real.pi - z.arg := by simp [h2]
  rw [← h1, halfLog_exp (h3 ▸ sub_nonneg.2 (Complex.arg_le_pi z))
    (h3 ▸ sub_le_self _ (Complex.arg_nonneg_iff.2 hz))]

/-- A chord from over the point to elsewhere goes to the knot. -/
theorem LinkChord.isToKnot_of_fst_eq {c : LinkChord K p} (hp : ∀ s, K 0 s ≠ p)
    (h : c.start.1 = p ∧ c.finish.1 ≠ p) : c.IsToKnot :=
  ⟨c.start_mem.resolve_left fun ⟨s, hs, _⟩ => hp s (hs.trans h.1),
    c.finish_mem.resolve_right fun h1 => h.2 h1.1⟩

/-- A chord to a point over the point from elsewhere comes from the knot. -/
theorem LinkChord.isFromKnot_of_fst_eq {c : LinkChord K p} (hp : ∀ s, K 0 s ≠ p)
    (h : c.finish.1 = p ∧ c.start.1 ≠ p) : c.IsFromKnot :=
  ⟨c.start_mem.resolve_right fun h1 => h.2 h1.1,
    c.finish_mem.resolve_left fun ⟨s, hs, _⟩ => hp s (hs.trans h.1)⟩

/-- The cylinder with its ends exchanged. -/
def Compactness.flipCylinder {L : Set Phase} (c : Chord L × Bool) : Chord L × Bool :=
  (c.1, !c.2)

/-- The ends of the cylinders over the chords of a link are exchanged. -/
theorem CountData.isFlip {X : Type} (M : CountData K p X) :
    IsFlip (chordCylinders (conormalCone K ∪ fibreCone p)) M.cylinderFraming flipCylinder where
  involutive c := Prod.ext rfl (Bool.not_not c.2)
  map_flip := by
    rintro ⟨c, _ | _⟩ z hz h0 <;> simp [chordCylinders, flipCylinder, halfLog_neg_inv hz h0]
  action_flip := by
    rintro ⟨c, _ | _⟩ <;> simp [chordCylinders, flipCylinder]
  framing_flip := by
    rintro ⟨c, _ | _⟩ h
    · rfl
    · exact absurd h (neg_neg_of_pos c.length_pos).not_gt

/-- Both edges of the cylinder over a pure chord are on the conormal. -/
theorem LinkChord.IsPure.isPure_cylinder {c : LinkChord K p} (hc : c.IsPure) :
    Compactness.IsPure K (chordCylinders (conormalCone K ∪ fibreCone p))
      (.ofLinkChord c, false) := by
  intro t ht
  have h1 {y : Phase} (hy : y ∈ unitConormal K) :=
    (isLagrangianCone_conormalCone K).scale_mem _ (unitConormal_subset hy) _
      (Real.exp_pos (c.length / Real.pi * Real.log |t|))
  have h2 := halfLog_eq_log (z := t) (by simp [upperHalf]) (by exact_mod_cast ht)
  rcases ht.lt_or_gt with ht | ht
  · simpa [chordCylinders, flowCylinder, scaleFibre, h2, Complex.log_im, Complex.log_re,
      Chord.ofLinkChord, Complex.arg_ofReal_of_neg ht, Real.pi_ne_zero, LinkChord.finish,
      reebFlow] using h1 hc.2
  · simpa [chordCylinders, flowCylinder, scaleFibre, h2, Complex.log_im, Complex.log_re,
      Chord.ofLinkChord, Complex.arg_ofReal_of_nonneg ht.le] using h1 hc.1

namespace CountData

/-- The framed chords of a letter, in both directions, begin and end where the chord does. -/
theorem fst_curve {X : Type} {M : CountData K p X}
    (h : ∀ c, (M.framing c).IsOver (c.cylinder false)) (a : X) :
    (((M.cylinderFraming (M.cylinder a)).curve 0).1 = (M.chord a).start.1 ∧
      ((M.cylinderFraming (M.cylinder a)).curve Real.pi).1 = (M.chord a).finish.1) ∧
    ((M.cylinderFraming (flipCylinder (M.cylinder a))).curve 0).1 = (M.chord a).finish.1 ∧
      ((M.cylinderFraming (flipCylinder (M.cylinder a))).curve Real.pi).1 =
        (M.chord a).start.1 := by
  have h1 := (h (M.chord a)).endAt_fst
  refine ⟨⟨congrArg Prod.fst (h1 false), congrArg Prod.fst (h1 true)⟩, ?_, ?_⟩
  · exact (congrArg (fun t => ((M.framing (M.chord a)).curve t).1) (sub_zero _)).trans
      (congrArg Prod.fst (h1 true))
  · exact (congrArg (fun t => ((M.framing (M.chord a)).curve t).1) (sub_self _)).trans
      (congrArg Prod.fst (h1 false))

variable {J : Phase → Phase →L[ℝ] Phase} {M : CountData K p (LinkChord K p)}
  {cocap : LinkChord K p → EndOperator} {R : ℝ}

/-- Where discs have two positive punctures the exponent of `U` is zero. -/
theorem IsGenericProduct.exponent_eq (h : M.IsGenericProduct cocap J) : M.exponent = 0 := by
  obtain ⟨c, hc⟩ := LinkChord.exists_not_isPure h.hasMorseLinkChords.notMem
  refine (h.range_eq.resolve_left fun h1 => hc (h1.subset ⟨c, h.chord_eq c⟩)).2

/-- The discs of the setting of a link with a second positive puncture. -/
theorem IsGenericProduct.exists_disc (h : M.IsGenericProduct cocap J) {T : Target}
    (hS : IsSetting (cylindricalTargets J) (conormalCone K ∪ fibreCone p) R
      (chordCylinders (conormalCone K ∪ fibreCone p)))
    (hT : T ∈ cylindricalTargets J) {k : ℕ} {b : Fin k → ℝ} {b' : ℝ}
    {a : LinkChord K p × LinkChord K p} {c : Fin k → LinkChord K p} {u : ℂ → Phase}
    (hu : IsDoubleDisc K p T (conormalCone K ∪ fibreCone p) R (chordCylinders _) b b'
      (M.cylinder a.1) (fun i => M.cylinder (c i)) (flipCylinder (M.cylinder a.2)) u) :
    ∃ D, (M.productKind cocap J).top D = a ∧
      (⟨(M.productKind cocap J).arity D, (M.productKind cocap J).puncture D,
        (M.productKind cocap J).chord D⟩ : Σ k, (Fin k → ℝ) × (Fin k → LinkChord K p)) =
          ⟨k, b, c⟩ ∧ secondPuncture D = b' ∧
        ∀ z : UpperHalfPlane, (M.productKind cocap J).map D z = u z := by
  have hv : (Fin.snoc (fun i => M.cylinder (c i)) (flipCylinder (M.cylinder a.2)) :
      Fin (k + 1) → Chord (conormalCone K ∪ fibreCone p) × Bool) =
      fun i => (.ofLinkChord ((Fin.snoc c a.2 : Fin (k + 1) → LinkChord K p) i),
        (Fin.snoc (fun _ => false) true : Fin (k + 1) → Bool) i) := by
    refine funext (Fin.lastCases ?_ fun i => ?_) <;>
      simp [CountData.cylinder, flipCylinder, h.chord_eq]
  have ha : M.cylinder a.1 = (.ofLinkChord a.1, false) := by rw [CountData.cylinder, h.chord_eq]
  have hw := hu.2.1
  rw [hv, ha] at hw
  replace hw := hw.isDisc h.isAdmissible.1 h.hasMorseLinkChords hT hu.1
  have h1 := hu.fst_curve_top (h.isFramedSetting hS)
  have h2 := hu.fst_curve (h.isFramedSetting hS)
  rw [(fst_curve (fun c => (h.framing c).2) _).1.1, (fst_curve (fun c => (h.framing c).2) _).1.2,
    h.chord_eq] at h1
  rw [(fst_curve (fun c => (h.framing c).2) _).2.1, (fst_curve (fun c => (h.framing c).2) _).2.2,
    h.chord_eq] at h2
  have h3 (i) := (h.isFramedSetting hS).fst_curve_ne (hu.isPure hS i)
  simp only [(fst_curve (fun c => (h.framing c).2) _).1.1,
    (fst_curve (fun c => (h.framing c).2) _).1.2, h.chord_eq] at h3
  have hp := h.hasMorseLinkChords.notMem
  have h1 := LinkChord.isToKnot_of_fst_eq hp h1
  have h2 := LinkChord.isFromKnot_of_fst_eq hp h2
  have h3 i := LinkChord.isPure_of_fst_ne (h3 i)
  refine ⟨⟨.ofIsDisc h.isAdmissible.1 hw (h1.shape_snoc h2 h3), k, ⟨(a.2, c), rfl, ⟨h1, h2, h3⟩,
    ⟨?_, ?_⟩, fun i => ⟨?_, ?_⟩⟩⟩, rfl, ?_, ?_, fun z => rfl⟩
  · simp [LinkDisc.ofIsDisc]
  · simp [LinkDisc.ofIsDisc]
  · simp [LinkDisc.ofIsDisc]
  · simp [LinkDisc.ofIsDisc]
  · exact congrArg (fun b => (⟨k, b, c⟩ : Σ k, (Fin k → ℝ) × (Fin k → LinkChord K p)))
      (Fin.init_snoc (α := fun _ => ℝ) b' b)
  · exact Fin.snoc_last (α := fun _ => ℝ) _ _

/-- The discs of a link with two positive punctures are discs of its setting. -/
theorem IsGenericProduct.isRealisedDouble (h : M.IsGenericProduct cocap J)
    (hS : IsFramedSetting (cylindricalTargets J) (conormalCone K ∪ fibreCone p) R
      (chordCylinders _) M.cylinderFraming)
    (hD : ∀ {k : ℕ} (b : Fin k → ℝ) (u : ℂ → Phase) (a : LinkChord K p) (c : Fin k → LinkChord K p)
      (s : Fin k → Bool), StrictMono b →
      (IsDisc (conormalCone K ∪ fibreCone p) J b u (a.cylinder false)
        (fun i => (c i).cylinder (s i)) ↔
      IsEndDisc ⟨J, fun x => ‖x.2‖⁻¹⟩ (conormalCone K ∪ fibreCone p) R (chordCylinders _) b
        (.ofLinkChord a, false) (fun i => (.ofLinkChord (c i), s i)) u)) :
    (M.productKind cocap J).IsRealisedDouble secondPuncture id ⟨J, fun x => ‖x.2‖⁻¹⟩
      (conormalCone K ∪ fibreCone p) R (chordCylinders _) M.cylinderFraming flipCylinder
      M.cylinder M.cylinder where
  injective := by
    have h1 : Function.Injective M.cylinder := fun a b e => h.injective
      (Chord.linkEquiv.injective (congrArg Prod.fst e))
    exact ⟨h1, h1⟩
  action_pos := ⟨fun a => (M.chord a).length_pos, fun a => (M.chord a).length_pos⟩
  hasScalings := .inl ⟨rfl, fun c hc =>
    (isFamily_cylindricalTargets h.isAdmissible.1).scale_mem _ ⟨eqOn_refl _ _, eqOn_refl _ _⟩ c hc⟩
  back_move _ _ _ := rfl
  top_ne := by
    rintro D E h1
    have h2 : E.2.2.1.1.IsFromKnot := E.2.2.2.choose_spec.1.2.1
    have h3 : D.1.top.IsToKnot := D.2.2.2.choose_spec.1.1
    have h4 : D.1.top = E.2.2.1.1 := h1
    obtain ⟨s, hs, -⟩ := (h4 ▸ h2).1
    exact h.hasMorseLinkChords.notMem s (hs.trans h3.1.1)
  exists_isDoubleDisc := by
    rintro ⟨D, n, ⟨c, e⟩, hn, hc, ⟨h1, h2⟩, he⟩
    have hu := D.isDisc
    obtain ⟨k, x, hx, q, u, a, d, h0, h3, h4, h5, h6, h7, h8, h9⟩ := D
    have hk : n + 1 = k := hn
    subst hk
    dsimp only [Fin.cast_eq_self] at h1 h2 he hu
    -- the punctures with their cylinders
    have hp : (Fin.snoc (fun i => x i.castSucc) (x (Fin.last n)) : Fin (n + 1) → ℝ) = x :=
      Fin.snoc_init_self x
    have hv : (Fin.snoc (fun i => M.cylinder (e i)) (flipCylinder (M.cylinder c)) :
        Fin (n + 1) → Chord (conormalCone K ∪ fibreCone p) × Bool) =
        fun i => (.ofLinkChord (d i), q i) := by
      refine funext (Fin.lastCases ?_ fun i => ?_)
      · simp [CountData.cylinder, flipCylinder, h.chord_eq, h1, h2]
      · simp [CountData.cylinder, h.chord_eq, he]
    have ha : M.cylinder a = (.ofLinkChord a, false) := by rw [CountData.cylinder, h.chord_eq]
    have hw := (hD x u a d q hx).1 hu
    rw [← hp, ← hv, ← ha] at hw
    have hx' := hp ▸ hx
    have hc' : ((M.cylinderFraming (flipCylinder (M.cylinder c))).curve 0).1 = p ∧
        ((M.cylinderFraming (flipCylinder (M.cylinder c))).curve Real.pi).1 ≠ p := by
      obtain ⟨⟨s, hs, -⟩, hf⟩ := hc.2.1
      rw [(fst_curve (fun c => (h.framing c).2) c).2.1,
        (fst_curve (fun c => (h.framing c).2) c).2.2, h.chord_eq]
      exact ⟨hf.1, hs ▸ h.hasMorseLinkChords.notMem s⟩
    have hcl (A : Fin (n + 1 + 1) → Fin 3 → ℤ) : M.coordinates.HasClasses u x
        (fun i => bif q i then (M.framing (d i)).reverse else M.framing (d i)) (M.framing a) A ↔
        M.coordinates.HasClasses u (Fin.snoc (fun i => x i.castSucc) (x (Fin.last n)) :
          Fin (n + 1) → ℝ) (fun i => M.cylinderFraming ((Fin.snoc (fun i => M.cylinder (e i))
            (flipCylinder (M.cylinder c)) : Fin (n + 1) → _) i))
              (M.cylinderFraming (M.cylinder a)) A := by
      rw [hp, hv, ha]
      rfl
    refine ⟨u, fun z => rfl, hw.isDoubleDisc hS hx'
      (fun i => ⟨(M.chord (e i)).length_pos, ?_⟩) (neg_neg_of_pos (M.chord c).length_pos) hc',
      fun β m => ⟨?_, ?_⟩⟩
    · rw [CountData.cylinder, h.chord_eq]
      exact (hc.2.2 i).isPure_cylinder
    · rintro ⟨γ, ⟨A, hA, rfl, rfl⟩, rfl⟩
      exact ⟨A, (hcl A).1 hA, rfl, by simp [h.exponent_eq]⟩
    · rintro ⟨A, hA, rfl, rfl⟩
      exact ⟨_, ⟨A, (hcl A).2 hA, rfl, by simp [h.exponent_eq]⟩, rfl⟩
  exists_disc := h.exists_disc hS.toIsSetting ⟨fun _ _ => rfl, fun _ _ => rfl⟩

/-- **The discs of a link with two positive punctures are discs of a setting of compactness.** -/
theorem IsGenericProduct.exists_isRealisedDouble (h : M.IsGenericProduct cocap J) :
    ∃ R₀ : ℝ, ∀ R ≥ R₀,
      IsFramedSetting (cylindricalTargets J) (conormalCone K ∪ fibreCone p) R (chordCylinders _)
        M.cylinderFraming ∧
      (M.productKind cocap J).IsRealisedDouble secondPuncture id ⟨J, fun x => ‖x.2‖⁻¹⟩
        (conormalCone K ∪ fibreCone p) R (chordCylinders _) M.cylinderFraming flipCylinder
          M.cylinder M.cylinder := by
  obtain ⟨R₁, h₁⟩ := h.exists_isRealised
  obtain ⟨R₂, h₂⟩ := h.hasMorseLinkChords.exists_isDisc_iff h.isAdmissible
  exact ⟨max R₁ R₂, fun R hR => ⟨(h₁ R ((le_max_left _ _).trans hR)).1,
    h.isRealisedDouble (h₁ R ((le_max_left _ _).trans hR)).1
      (h₂ R ((le_max_right _ _).trans hR)).2⟩⟩

end CountData

end KnotContact

end
