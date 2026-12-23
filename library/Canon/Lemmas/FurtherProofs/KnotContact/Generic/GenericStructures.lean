/-
Generic cylindrical structures are regular for a link.
-/
import Canon.Lemmas.KnotContact.StandardRegular
import Canon.Lemmas.FurtherProofs.KnotContact.Chart.Retraction
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.CylindricalSetting
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.DiscEnds
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.FamilySetting
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.KnotChords
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.TwoEnds
import Canon.Lemmas.FurtherProofs.KnotContact.Counts.OfficialKinds
import Canon.Lemmas.FurtherProofs.KnotContact.Generic.ConvergentStructures
import Canon.Lemmas.FurtherProofs.KnotContact.Generic.DecayingVariations
import Canon.Lemmas.FurtherProofs.KnotContact.Generic.OntoWithVariations
import Canon.Lemmas.FurtherProofs.KnotContact.Generic.PlaneDiscs
import Canon.Lemmas.FurtherProofs.KnotContact.Generic.SeparatedPoints
import Canon.Lemmas.FurtherProofs.KnotContact.Generic.SingularDiscs
import Canon.Lemmas.FurtherProofs.KnotContact.Generic.VariedFamily
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.SettingRates
import Canon.Lemmas.FurtherProofs.KnotContact.Linear.ClosedPieces
import Canon.Lemmas.FurtherProofs.KnotContact.Linear.RegularCylinders

/-!
# Generic structures are regular

A disc of a link is a cylinder or it has points near its positive chord that no other point comes
near, off finitely many lines of the Reeb flow.  So it is regular for generic structures of a family
of variations that is rich off these lines.

## Main results

* `KnotContact.LinkDisc.exists_isSingularDisc`: discs that are not regular are singular.
* `KnotContact.IsVariationFamily.exists_isGδ_isRegular`: for generic coefficients all discs of a
  link are regular.
-/

open Set Filter Topology

noncomputable section

namespace KnotContact

open Compactness (Chord Chord.isNondegenerate_union IsEndDisc Target chordCylinders
  cylindricalTargets finite_chord_union hasCylinderEnds_of_isDisc isLagrangianCone_union
  isSetting_cylindricalTargets union_subset_union)
open Gluing (MarkedDisc)

variable {K : SpaceKnot} {p : Space} {J : Phase → Phase →L[ℝ] Phase} {R R' : ℝ} {A Y : Set Phase}
  {μ : ℕ → Phase → Phase →L[ℝ] Phase} {N : Phase → Phase} {t : Parameters}

theorem norm_lt_of_mem_union (hR : ∀ s, ‖K 0 s‖ < R) (hpR : ‖p‖ < R) {x : Phase}
    (hx : x ∈ conormalCone K ∪ fibreCone p) : ‖x.1‖ < R := by
  rcases hx with ⟨-, s, hs, -⟩ | hx
  exacts [hs ▸ hR s, hx.1 ▸ hpR]

/-- The points of a chord are no further away than its ends. -/
theorem LinkChord.norm_lt (hR : ∀ s, ‖K 0 s‖ < R) (hpR : ‖p‖ < R) (c : LinkChord K p) {x : Phase}
    (hx : x ∈ c.segment) : ‖x.1‖ < R := by
  have h1 {y : Phase} (hy : y ∈ unitConormal K ∪ unitFibre p) : y.1 ∈ Metric.ball (0 : Space) R :=
    mem_ball_zero_iff.2 (norm_lt_of_mem_union hR hpR (union_subset_union hy))
  obtain ⟨t, ht, rfl⟩ := hx
  have h2 := (convex_ball (0 : Space) R).add_smul_sub_mem (h1 c.start_mem) (h1 c.finish_mem)
    (t := t / c.length) ⟨div_nonneg ht.1 c.length_pos.le, (div_le_one c.length_pos).2 ht.2⟩
  rw [mem_ball_zero_iff] at h2
  simpa [reebFlow, smul_smul, div_mul_cancel₀ _ c.length_pos.ne'] using h2

/-- **Discs that are not regular** are singular for a small weight. -/
theorem LinkDisc.exists_isSingularDisc (h : HasMorseLinkChords K p)
    (hl : HasSimpleLines (unitConormal K ∪ unitFibre p)) (hR : ∀ s, ‖K 0 s‖ < R) (hpR : ‖p‖ < R)
    (hY : Y.Finite) (hAY : ∀ x ∈ A, ∃ y ∈ Y, ‖y.2‖ = 1 ∧ ∃ t, x = reebFlow t y)
    (hJ : IsCylindrical J) (hRR' : R ≤ R')
    (hstd : ∀ x : Phase, x.2 ≠ 0 → R' < ‖x.1‖ → ∀ v : Phase,
      vary J (combine μ t) x v = (‖x.2‖⁻¹ • v.2, -(‖x.2‖ • v.1)))
    (hμ : IsVariationFamily J {x | x.2 ≠ 0 ∧ ‖x.1‖ < R ∧ unitCovector x ∉ A} μ)
    (hN : IsRetraction (conormalCone K ∪ fibreCone p) N) (ht : ‖t‖ < 1)
    (D : LinkDisc K p (vary J (combine μ t))) (hD : D.IsDifferentialShape ∨ D.IsProductShape)
    (hreg : ¬ D.IsRegular) :
    ∃ (m : ℕ) (c : Chord (conormalCone K ∪ fibreCone p) × Bool)
      (e : Fin D.arity → Chord (conormalCone K ∪ fibreCone p) × Bool) (E : MarkedDisc D.arity 0),
      IsSingularDisc J 0 μ (fun x => ‖x.2‖⁻¹) (conormalCone K ∪ fibreCone p) N R' (1 / (m + 1))
        (chordCylinders _) (cylindricalTargets (vary J (combine μ t))) c e t E := by
  have hJt : IsCylindrical (vary J (combine μ t)) := D.cylindrical
  have hL := isLagrangianCone_union h.notMem
  have hLR : ∀ x ∈ conormalCone K ∪ fibreCone p, ‖x.1‖ ≤ R' := fun x hx =>
    (norm_lt_of_mem_union hR hpR hx).le.trans hRR'
  have hnd := Chord.isNondegenerate_union h
  have hfin := finite_chord_union h
  let T : Target := ⟨vary J (combine μ t), fun x => ‖x.2‖⁻¹⟩
  have hT : T ∈ cylindricalTargets (vary J (combine μ t)) := ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  have hTt : T = ⟨vary J (0 + combine μ t), fun x => ‖x.2‖⁻¹⟩ := by rw [zero_add]
  -- the disc is not in a plane
  have hne : ∃ z ∈ puncturedHalf D.puncture,
      fderivWithin ℝ D.toFun upperHalf z Complex.I ∉ reebPlane (D.toFun z) := by
    by_contra! h0
    obtain ⟨i, h1, hneg, hi, a, ha, hu⟩ := D.eq_cylinder_of_mem_reebPlane hl hD h0
    exact hreg (D.isRegular_of_eq_cylinder h i h1 hneg hi ha hu)
  obtain ⟨S, hS, hS0, hSu⟩ := D.exists_isOpen_separated_near hD hne (V := {x | ‖x.1‖ < R})
    ((isOpen_lt continuous_fst.norm continuous_const).mem_nhdsSet.2 fun x hx =>
      D.top.norm_lt hR hpR hx) hY hAY
  -- the weight
  obtain ⟨ρ, hspread, δ₁, hδ₁, honto⟩ := D.exists_isRegular_of_isOnto h hN (T := T) fun _ _ => rfl
  obtain ⟨δ₂, hδ₂, hdecay⟩ := hμ.exists_memLp hJ D
  obtain ⟨δ₃, hδ₃, hrate⟩ := Gluing.exists_hasRate hJt hL hnd R'
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt (lt_min hδ₁ (lt_min hδ₂ (half_pos hδ₃)))
  have hm0 : (0 : ℝ) < 1 / (m + 1) := Nat.one_div_pos_of_nat
  simp only [lt_min_iff] at hm
  let c (e : LinkChord K p) (b : Bool) : Chord (conormalCone K ∪ fibreCone p) × Bool :=
    (.ofLinkChord e, b)
  let e' := Function.extend D.puncture (fun i => c (D.chord i) (D.isPositive i)) fun _ =>
    c D.top false
  have he' (i : Fin D.arity) : e' (D.puncture i) = c (D.chord i) (D.isPositive i) :=
    D.puncture_strictMono.injective.extend_apply _ _ i
  let E : MarkedDisc D.arity 0 := ⟨T, D.puncture, D.toFun, ρ, nofun⟩
  have hE : IsEndDisc E.target (conormalCone K ∪ fibreCone p) R' (chordCylinders _) E.point
      (c D.top false) (fun i => c (D.chord i) (D.isPositive i)) E.map :=
    ⟨D.puncture_strictMono.injective, Finset.univ.image D.puncture, e', by simp [E], he',
      hasCylinderEnds_of_isDisc hT hLR ((norm_nonneg p).trans (hpR.le.trans hRR')) hstd D.isDisc
        he'⟩
  have hfred := (honto _ ⟨hm0, hm.1⟩).1
  obtain ⟨C, hw, hu⟩ := exists_isWeight_isBoundedMap
    (isSetting_cylindricalTargets hJt hL hLR hfin hnd) hT hE (1 / (m + 1))
  exact ⟨m, _, _, E, {
    target_eq := hTt
    mem := hT
    isSpread := hspread
    strictMono := D.puncture_strictMono
    isEndDisc := hE
    hasRate := hrate.of_le (by linarith)
    exists_memLp := hdecay _ ⟨hm0, hm.2.1⟩
    exists_eq := hμ.exists_eq_operator_add hJ ht
      ⟨fun x _ => congrFun (congrArg Target.acs hTt) x, hT.2⟩ hN MarkedDisc.isMarking hw hu
      (fun z hz => holomorphic_of_isEndDisc hE (fun _ _ => rfl) hz) hfred hS hS0 fun z hz => by
        obtain ⟨h1, h2, h3, h4⟩ := hSu z hz
        refine ⟨h1, ⟨D.fibre_ne_zero z ⟨h1.le, fun i hi => ?_⟩, h2⟩, h3, fun B hB => ?_⟩
        · rw [hi, Complex.ofReal_im] at h1
          exact h1.false
        · obtain ⟨V, hV, hVB⟩ := h4 B hB
          exact ⟨V, hV, fun z' hz' => hVB z' ⟨hz'.1, fun i hi =>
            hz'.2 (hi ▸ MarkedDisc.ofReal_mem_marks.2 ⟨i, rfl⟩)⟩⟩
    isFredholm := hfred
    not_isOnto := fun hO => hreg ((honto _ ⟨hm0, hm.1⟩).2 hO) }⟩

/-- **Generic structures are regular** for a link, in a family of variations that is rich off
finitely many lines of the Reeb flow. -/
theorem IsVariationFamily.exists_isGδ_isRegular (hJ : IsAdmissible J)
    (h : HasMorseLinkChords K p) (hl : HasSimpleLines (unitConormal K ∪ unitFibre p))
    (hR : ∀ s, ‖K 0 s‖ < R) (hpR : ‖p‖ < R) (hY : Y.Finite)
    (hAY : ∀ x ∈ A, ∃ y ∈ Y, ‖y.2‖ = 1 ∧ ∃ t, x = reebFlow t y)
    (hμ : IsVariationFamily J {x | x.2 ≠ 0 ∧ ‖x.1‖ < R ∧ unitCovector x ∉ A} μ) :
    ∃ G : Set Parameters, IsGδ G ∧ Dense G ∧ ∀ t ∈ G, ‖t‖ < 1 →
      ∀ D : LinkDisc K p (vary J (combine μ t)), D.IsDifferentialShape ∨ D.IsProductShape →
        D.IsRegular := by
  obtain ⟨hJ, R₁, hR₁⟩ := hJ
  obtain ⟨N, hN⟩ := exists_isRetraction K h.notMem
  have hfin := finite_chord_union h
  have hcyl {t : Parameters} (ht : ‖t‖ < 1) : IsCylindrical (vary J (combine μ t)) :=
    (hμ.isContactVariation_combine hJ ht.le).isCylindrical_vary hJ
  obtain ⟨G, hG, hGd, hGD⟩ := (hμ.isVariedFamily hJ).exists_isGδ_not_isSingularDisc
    (f := fun x => ‖x.2‖⁻¹) (R := max R R₁) (V := chordCylinders (conormalCone K ∪ fibreCone p)) hN
    (P := {t | ‖t‖ < 1}) (𝒯 := fun t => cylindricalTargets (vary J (combine μ t))) (fun t ht => ht)
    fun t₀ ht₀ t ht hlim => by
      rw [show cylindricalTargets (vary J (combine μ t₀)) ∪ ⋃ n, cylindricalTargets _ =
        {T | T ∈ cylindricalTargets (vary J (combine μ t₀)) ∨
          ∃ n, T ∈ cylindricalTargets (vary J (combine μ (t n)))} from
        Set.ext fun T => or_congr_right mem_iUnion]
      refine ((hμ.structureTendsto hJ (fun y hy => hy.2.1.trans_le (le_max_left R R₁))
        (fun n => (ht n).le) hlim).isFamily (fun n => hcyl (ht n)) (hcyl ht₀)).isSetting ?_
          ⟨⟨vary J (combine μ t₀), fun x => ‖x.2‖⁻¹⟩, .inl ⟨fun _ _ => rfl, fun _ _ => rfl⟩⟩
          (isLagrangianCone_union h.notMem)
          (fun x hx => (norm_lt_of_mem_union hR hpR hx).le.trans (le_max_left R R₁)) hfin
          (Chord.isNondegenerate_union h)
      rintro T (hT | ⟨n, hT⟩)
      exacts [⟨(hcyl ht₀).congr hT.1, hT.2⟩, ⟨(hcyl (ht n)).congr hT.1, hT.2⟩]
  refine ⟨G, hG, hGd, fun t htG ht D hD => ?_⟩
  by_contra hreg
  obtain ⟨m, c, e, E, hE⟩ := D.exists_isSingularDisc h hl hR hpR hY hAY hJ (le_max_left R R₁)
    (fun x hx hxR v => by
      rw [max_lt_iff] at hxR
      rw [vary_eq (hμ.combine_eq_zero t hx fun hxO => hxR.1.not_gt hxO.2.1), hR₁ x hx hxR.2.le])
    hμ hN ht hD hreg
  exact hGD t ht htG m _ c e E hE

end KnotContact

end
