/-
The discs of a link in the setting of compactness.
-/
import Canon.Lemmas.Supplements.KnotContact.DiscShape
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.CobordismSetting
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.DiscOfEnds
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.EndDiscs
import Canon.Lemmas.FurtherProofs.KnotContact.Counts.ChordFrames
import Canon.Lemmas.FurtherProofs.KnotContact.Limits.Realised
import Canon.Lemmas.FurtherProofs.KnotContact.Weights.PureEnds

/-!
# The discs of a link in the setting of compactness

The discs on a link are the discs of a setting of compactness with the letters of a count at their
ends, framed by the chords.

## Main results

* `KnotContact.HasMorseLinkChords.exists_isDisc_iff`: the discs on a link are the discs of a
  setting.
* `KnotContact.CountData.IsGeneric.exists_isRealised`: the counted discs of a link are realised in
  a framed setting.
-/

open Set Filter Topology
open Multiplicative (ofAdd)

noncomputable section

namespace KnotContact

open Compactness

variable {K : SpaceKnot} {p : Space} {J : Phase → Phase →L[ℝ] Phase} {R : ℝ} {T : Target} {k : ℕ}
  {b : Fin k → ℝ} {a : LinkChord K p} {c : Fin k → LinkChord K p} {s : Fin k → Bool}
  {u : ℂ → Phase}

/-- A disc of the setting is a disc on the link. -/
theorem Compactness.IsEndDisc.isDisc (hJ : IsCylindrical J) (h : HasMorseLinkChords K p)
    (hT : T ∈ cylindricalTargets J) (hb : StrictMono b)
    (hu : IsEndDisc T (conormalCone K ∪ fibreCone p) R (chordCylinders _) b (.ofLinkChord a, false)
      (fun i => (.ofLinkChord (c i), s i)) u) :
    IsDisc (conormalCone K ∪ fibreCone p) J b u (a.cylinder false)
      fun i => (c i).cylinder (s i) := by
  obtain ⟨-, Z, e', hZ, he', hu⟩ := hu
  obtain rfl : Finset.univ.image b = Z := Finset.coe_injective (by simpa using hZ)
  have hd := hu.isDisc hJ (isLagrangianCone_union h.notMem) (Chord.isNondegenerate_union h) hT hb
  rw [funext fun i => congrArg stripCylinder (he' i)] at hd
  exact hd

/-- **The discs on a link are the discs of its setting**, whatever the signs of the punctures. -/
theorem HasMorseLinkChords.exists_isDisc_iff (h : HasMorseLinkChords K p)
    (hJ : IsAdmissible J) : ∃ R₀ : ℝ, ∀ R ≥ R₀,
      IsSetting (cylindricalTargets J) (conormalCone K ∪ fibreCone p) R
        (chordCylinders (conormalCone K ∪ fibreCone p)) ∧
      ∀ {k : ℕ} (b : Fin k → ℝ) (u : ℂ → Phase) (a : LinkChord K p) (c : Fin k → LinkChord K p)
        (s : Fin k → Bool), StrictMono b →
        (IsDisc (conormalCone K ∪ fibreCone p) J b u (a.cylinder false)
          (fun i => (c i).cylinder (s i)) ↔
        IsEndDisc ⟨J, fun x => ‖x.2‖⁻¹⟩ (conormalCone K ∪ fibreCone p) R (chordCylinders _) b
          (.ofLinkChord a, false) (fun i => (.ofLinkChord (c i), s i)) u) := by
  obtain ⟨hJ, R₁, hR₁⟩ := hJ
  obtain ⟨R₂, hR₂⟩ := exists_norm_fst_le K p
  refine ⟨max 0 (max R₁ R₂), fun R hR => ?_⟩
  obtain ⟨h₀, hR₁', hR₂'⟩ : 0 ≤ R ∧ R₁ ≤ R ∧ R₂ ≤ R := by simpa using hR
  have hR' : ∀ x ∈ conormalCone K ∪ fibreCone p, ‖x.1‖ ≤ R := fun x hx => (hR₂ x hx).trans hR₂'
  have hT : ⟨J, fun x => ‖x.2‖⁻¹⟩ ∈ cylindricalTargets J := ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  refine ⟨isSetting_cylindricalTargets hJ (isLagrangianCone_union h.notMem) hR'
    (finite_chord_union h) (Chord.isNondegenerate_union h),
    fun {k} b u a c s hb => ⟨fun hu => ?_, fun hu => hu.isDisc hJ h hT hb⟩⟩
  refine ⟨hb.injective, _, Function.extend b (fun i => (.ofLinkChord (c i), s i))
    fun _ => (.ofLinkChord a, false), ?_, hb.injective.extend_apply _ _,
    hasCylinderEnds_of_isDisc hT hR' h₀ (fun x hx hx' => hR₁ x hx (hR₁'.trans hx'.le))
      (e := fun i => (.ofLinkChord (c i), s i)) hu (hb.injective.extend_apply _ _)⟩
  rw [Finset.coe_image, Finset.coe_univ, image_univ]

/-- The chords and the signs of the punctures of a disc with two positive punctures, if the chords
at the negative ones are pure. -/
theorem LinkChord.IsToKnot.shape_snoc {b : LinkChord K p} (ha : a.IsToKnot) (hb : b.IsFromKnot)
    (hc : ∀ i, (c i).IsPure) (i : Fin (k + 1))
    (hi : (Fin.snoc (fun _ => false) true : Fin (k + 1) → Bool) i = true) :
    (i : ℕ) + 1 = k + 1 ∧ a.IsToKnot ∧
      ((Fin.snoc c b : Fin (k + 1) → LinkChord K p) i).IsFromKnot ∧
      ∀ j, j ≠ i → ((Fin.snoc c b : Fin (k + 1) → LinkChord K p) j).IsPure := by
  induction i using Fin.lastCases with
  | last =>
    refine ⟨rfl, ha, by simpa using hb, Fin.lastCases (fun h => absurd rfl h) fun j _ => ?_⟩
    simpa using hc j
  | cast i => simp at hi

/-- A disc with cylinders over chords of the link at its ends as a disc on the link. -/
def LinkDisc.ofIsDisc (hJ : IsCylindrical J)
    (h : IsDisc (conormalCone K ∪ fibreCone p) J b u (a.cylinder false)
      fun i => (c i).cylinder (s i))
    (hs : ∀ i, s i = true → (i : ℕ) + 1 = k ∧ a.IsToKnot ∧ (c i).IsFromKnot ∧
      ∀ j, j ≠ i → (c j).IsPure := by exact nofun) : LinkDisc K p J where
  arity := k
  puncture := b
  puncture_strictMono := h.strictMono
  isPositive := s
  toFun := u
  top := a
  chord := c
  shape := Supplements.linkDiscShape_iff.2 hs
  contDiffOn := h.contDiffOn
  fibre_ne_zero := h.fibre_ne_zero
  holomorphic := h.holomorphic
  boundary := h.boundary
  asymptotic_top := h.asymptotic_top
  asymptotic := h.asymptotic
  cylindrical := hJ

/-- A chord of the link is pure if neither end is over the point. -/
theorem LinkChord.isPure_of_fst_ne (h : a.start.1 ≠ p ∧ a.finish.1 ≠ p) : a.IsPure :=
  ⟨a.start_mem.resolve_right fun h1 => h.1 h1.1, a.finish_mem.resolve_right fun h1 => h.2 h1.1⟩

/-- The ends of a framed chord of a pure chord are not over the point. -/
theorem LinkChord.IsPure.fst_curve_ne {S : LinkCoordinates K p} {e : S.FramedChord}
    (ha : a.IsPure) (h : e.IsOver (a.cylinder false)) :
    (e.curve 0).1 ≠ p ∧ (e.curve Real.pi).1 ≠ p := by
  have h1 (b : Bool) : (e.endAt b).1.1 ≠ p := by
    rw [h.endAt_fst]
    cases b
    exacts [ha.1.elim fun s hs => hs.1 ▸ S.ne s, ha.2.elim fun s hs => hs.1 ▸ S.ne s]
  exact ⟨h1 false, h1 true⟩

/-- Not both ends of a chord are over the point. -/
theorem LinkCoordinates.FramedChord.IsOver.fst_curve_ne {S : LinkCoordinates K p}
    {e : S.FramedChord} (h : e.IsOver (a.cylinder false)) (h0 : (e.curve 0).1 = p) :
    (e.curve Real.pi).1 ≠ p := fun h1 => by
  have h2 : a.start.1 = p := (congrArg Prod.fst (h.endAt_fst false)).symm.trans h0
  have h3 : a.start.1 + a.length • a.start.2 = p :=
    (congrArg Prod.fst (h.endAt_fst true)).symm.trans h1
  have h4 := a.norm_start
  rw [h2, add_eq_left, smul_eq_zero_iff_right a.length_pos.ne'] at h3
  simp [h3] at h4

namespace CountData

variable {X : Type} (M : CountData K p X)

/-- The cylinder at a puncture with a given letter. -/
def cylinder (a : X) : Chord (conormalCone K ∪ fibreCone p) × Bool :=
  (.ofLinkChord (M.chord a), false)

variable {M}

/-- The frames of the chords are those of the setting of a link. -/
theorem IsGeneric.isFramedSetting (h : M.IsGeneric J)
    (hS : IsSetting (cylindricalTargets J) (conormalCone K ∪ fibreCone p) R
      (chordCylinders (conormalCone K ∪ fibreCone p))) :
    IsFramedSetting (cylindricalTargets J) (conormalCone K ∪ fibreCone p) R (chordCylinders _)
      M.cylinderFraming :=
  ⟨hS, Subset.rfl, fun c _ hz h0 =>
    (isOver_cylinderFraming (fun c => (h.framing c).2) c).curve_eq hz h0⟩

/-- **The discs of a link are discs of a setting of compactness.** -/
theorem IsGeneric.exists_isRealised (h : M.IsGeneric J) : ∃ R₀ : ℝ, ∀ R ≥ R₀,
    IsFramedSetting (cylindricalTargets J) (conormalCone K ∪ fibreCone p) R (chordCylinders _)
      M.cylinderFraming ∧
    (M.kind J).IsRealised id ⟨J, fun x => ‖x.2‖⁻¹⟩ (conormalCone K ∪ fibreCone p) R
      (chordCylinders _) M.cylinderFraming M.exponent M.cylinder M.cylinder := by
  have hn := h.hasMorseLinkChords
  have hJ := h.isAdmissible.1
  obtain ⟨R₀, hR₀⟩ := hn.exists_isDisc_iff h.isAdmissible
  refine ⟨R₀, fun R hR => ?_⟩
  obtain ⟨hS, hdisc⟩ := hR₀ R hR
  have hF : ∀ c, (M.framing c).IsOver (c.cylinder false) := fun c => (h.framing c).2
  have hT : ⟨J, fun x => ‖x.2‖⁻¹⟩ ∈ cylindricalTargets J := ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  have hinj : Function.Injective M.cylinder := fun a b hab =>
    h.injective (Chord.linkEquiv.injective (Prod.ext_iff.1 hab).1)
  refine ⟨h.isFramedSetting hS, {
    injective := ⟨hinj, hinj⟩
    action_pos := ⟨fun a => (M.chord a).length_pos, fun a => (M.chord a).length_pos⟩
    hasScalings := .inl ⟨rfl, fun c => (isFamily_cylindricalTargets hJ).scale_mem _ hT c⟩
    back_move := fun _ _ _ => rfl
    exists_isEndDisc := fun ⟨D, c, hc, hD⟩ => ?_
    exists_disc := fun {_ _ a c _} hb hu =>
      ⟨⟨.ofIsDisc hJ (hu.isDisc hJ hn hT hb), (a, c), rfl, fun _ => ⟨rfl, rfl⟩⟩, rfl, rfl,
        fun _ => rfl⟩
    eq_zero_or := ?_ }⟩
  · refine ⟨D.puncture_strictMono, D.toFun, fun _ => rfl, ?_, fun β m => ?_⟩
    · have h1 : (fun i => (D.chord i).cylinder (D.isPositive i)) =
          fun i => (M.chord (c.2 i)).cylinder false := funext fun i => by rw [(hD i).1, (hD i).2]
      have h2 := D.isDisc
      rw [hc, h1] at h2
      exact (hdisc _ _ _ _ _ D.puncture_strictMono).1 h2
    · have h1 : (fun i => M.cylinderFraming (M.cylinder (c.2 i))) = D.framedEnd M.framing :=
        funext fun i => by
          rw [LinkDisc.framedEnd, (hD i).1, (hD i).2]
          rfl
      have h2 : M.cylinderFraming (M.cylinder c.1) = M.framing D.top := by
        rw [hc]
        rfl
      exact h1 ▸ h2 ▸ Iff.rfl
  · refine h.range_eq.symm.imp And.right fun hr {k b a c u} hu t ht => ?_
    have hp (x : X) : (M.chord x).IsPure := hr.subset (mem_range_self x)
    have hb : StrictMono (b ∘ Tuple.sort b) :=
      (Tuple.monotone_sort b).strictMono_of_injective (hu.1.comp (Tuple.sort b).injective)
    have hd := (hu.comp_equiv (Tuple.sort b)).isDisc hJ hn hT hb
    exact (hd.isFramedDisc (hF _) fun i => hF _).fst_ne (fun i => (hp _).fst_curve_ne (hF _))
      (hF _).fst_curve_ne fun i => ht _

end CountData

end KnotContact

end
