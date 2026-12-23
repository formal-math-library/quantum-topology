/-
Velocities of arcs of discs of links and of cobordisms solve the linearised equation.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.CobordismDiscs
import Canon.Lemmas.FurtherProofs.KnotContact.Counts.EndMaps
import Canon.Lemmas.FurtherProofs.KnotContact.Counts.LinkSetting
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.ArcSolution
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.SettingRates
import Canon.Lemmas.FurtherProofs.KnotContact.Linear.FramedDiscs

/-!
# Velocities of arcs of discs

A regular disc on a link, or of a cobordism, that lies on a smooth arc of such discs moves along it
with a velocity that solves its linearised equation.

## Main results

* `KnotContact.IsDisc.exists_isSolution_link`, `KnotContact.Cobordism.exists_isSolution`
-/

open Set Filter Topology UpperHalfPlane

noncomputable section

namespace KnotContact

open Compactness Gluing

/-- A disc with cylinders over chords at its ends is a disc of the setting of compactness. -/
theorem IsDisc.isEndDisc {L : Set Phase} {J : Phase → Phase →L[ℝ] Phase} {R : ℝ} {T : Target}
    (hT : T ∈ cylindricalTargets J) (hR : ∀ x ∈ L, ‖x.1‖ ≤ R) (h₀ : 0 ≤ R)
    (hJ : ∀ x : Phase, x.2 ≠ 0 → R < ‖x.1‖ → ∀ v : Phase,
      J x v = (‖x.2‖⁻¹ • v.2, -(‖x.2‖ • v.1)))
    {k : ℕ} {x : Fin k → ℝ} {c : Chord L × Bool} {e : Fin k → Chord L × Bool} {u : ℂ → Phase}
    (hu : IsDisc L J x u (stripCylinder c) fun j => stripCylinder (e j)) :
    IsEndDisc T L R (chordCylinders L) x c e u := by
  have hx := hu.strictMono.injective
  have h1 := hx.extend_apply e fun _ => c
  exact ⟨hx, _, _, by simp, h1, hasCylinderEnds_of_isDisc hT hR h₀ hJ hu h1⟩

/-- **Velocities of discs of a link** solve the linearised equation. -/
theorem IsDisc.exists_isSolution_link {K : SpaceKnot} {p : Space} {J : Phase → Phase →L[ℝ] Phase}
    (hJ : IsAdmissible J) (h : HasMorseLinkChords K p) {a : LinkChord K p} {k : ℕ}
    {b : Fin k → LinkChord K p} {s : Fin k → Bool} {x : Fin k → ℝ} {u : ℂ → Phase}
    (hu : IsDisc (conormalCone K ∪ fibreCone p) J x u (a.cylinder false)
      fun i => (b i).cylinder (s i))
    (hs : ∀ i, s i = true → (i : ℕ) + 1 = k ∧ a.IsToKnot ∧ (b i).IsFromKnot ∧
      ∀ j, j ≠ i → (b j).IsPure)
    (hreg : ((linkTarget K p J).problem x u (a.radial J)).IsRegular) {γ : ℝ → HalfMap} {t : ℝ}
    (hγ : IsSmoothArcAt γ t) (ht : γ t = hu.halfMap)
    (hmem : ∀ᶠ t' in 𝓝 t, γ t' ∈ endMaps (conormalCone K ∪ fibreCone p) J (a.cylinder false)
      fun i => (b i).cylinder (s i)) :
    ∃ V : ℂ → Phase, (∀ z : ℍ, V z = arcVelocity γ t z) ∧
      (linkTarget K p J).IsSolution x u (a.radial J) ((linkTarget K p J).field x u V) := by
  obtain ⟨hJ, R₁, hR₁⟩ := hJ
  obtain ⟨R₂, hR₂⟩ := exists_norm_fst_le K p
  obtain ⟨N, hN⟩ := exists_isRetraction K h.notMem
  set R := max 0 (max R₁ R₂)
  have hR : ∀ x ∈ conormalCone K ∪ fibreCone p, ‖x.1‖ ≤ R := fun x hx =>
    (hR₂ x hx).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hL := isLagrangianCone_union h.notMem
  have hfin := finite_chord_union h
  obtain ⟨δ, hδ, hV⟩ := exists_hasRate hJ hL (Chord.isNondegenerate_union h) R
  set T : Target := ⟨J, fun x => ‖x.2‖⁻¹⟩
  have hT : T ∈ cylindricalTargets J := ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  obtain ⟨n, ρ, f, -, -, -, hE⟩ := (LinkDisc.ofIsDisc hJ hu hs).exists_markedDisc h hreg hN hT
    (eqOn_refl _ _)
  have hend {x : Fin k → ℝ} {u : ℂ → Phase} (hu : IsDisc (conormalCone K ∪ fibreCone p) J x u
      (a.cylinder false) fun i => (b i).cylinder (s i)) :
      IsEndDisc T (conormalCone K ∪ fibreCone p) R (chordCylinders _) x (.ofLinkChord a, false)
        (fun i => (.ofLinkChord (b i), s i)) u :=
    IsDisc.isEndDisc hT hR (le_max_left _ _) (fun x hx hx' => hR₁ x hx
      ((le_max_left _ _).trans ((le_max_right _ _).trans hx'.le))) hu
  exact MarkedDisc.exists_isSolution (isSetting_cylindricalTargets hJ hL hR hfin
    (Chord.isNondegenerate_union h)) hN hδ hV ⟨T, x, u, ρ, f⟩ hE (hend hu)
    (isTame_linkTarget hJ h.notMem) (eqOn_refl _ _) (fun y hy => hN.ker_fderiv_eq h.notMem hy) hu
    (IsDisc.hasInvariantEnds (T := linkTarget K p J) hu rfl hJ subset_rfl (fun _ _ => rfl) h.notMem)
    (IsDisc.hasIndex (T := linkTarget K p J) rfl hJ subset_rfl (fun _ _ => rfl) h hu) hγ
    (fun z => by rw [ht]; rfl)
    (hmem.mono fun t' ⟨y, w, hw, hγ⟩ => ⟨y, w, hw.strictMono, hend hw, hγ⟩)

/-- **Velocities of discs of a cobordism** solve the linearised equation. -/
theorem Cobordism.exists_isSolution {K₀ K₁ : SpaceKnot} {p₀ p₁ : Space}
    {J₀ J₁ : Phase → Phase →L[ℝ] Phase} (C : Cobordism K₀ p₀ J₀ K₁ p₁ J₁) (hC : C.IsShort)
    (hJ₀ : IsAdmissible J₀) (hJ₁ : IsAdmissible J₁) (h₀ : HasMorseLinkChords K₀ p₀)
    (h₁ : HasMorseLinkChords K₁ p₁) {a : LinkChord K₁ p₁} {k : ℕ}
    {b : Fin k → LinkChord K₀ p₀ ⊕ LinkChord K₁ p₁} {x : Fin k → ℝ} {u : ℂ → Phase}
    (hu : IsDisc (conormalCone K₀ ∪ fibreCone p₀) C.acs x u (C.upperCylinder a false)
      fun i => C.endCylinder (b i))
    (hreg : (C.target.problem x u (a.radial J₁)).IsRegular) {γ : ℝ → HalfMap} {t : ℝ}
    (hγ : IsSmoothArcAt γ t) (ht : γ t = hu.halfMap)
    (hmem : ∀ᶠ t' in 𝓝 t, γ t' ∈ endMaps (conormalCone K₀ ∪ fibreCone p₀) C.acs
      (C.upperCylinder a false) fun i => C.endCylinder (b i)) :
    ∃ V : ℂ → Phase, (∀ z : ℍ, V z = arcVelocity γ t z) ∧
      C.target.IsSolution x u (a.radial J₁) (C.target.field x u V) := by
  replace hJ₀ := hJ₀.1
  replace hJ₁ := hJ₁.1
  obtain ⟨κ, hκ⟩ := exists_gt C.ratio
  obtain ⟨f, A₀, A₁, hf⟩ := exists_isTwoEnded C hJ₀ hJ₁ hκ
  obtain ⟨R₀, hR₀⟩ := exists_isSetting_cobordismTargets C hJ₀ hJ₁ h₀ h₁ hκ hf
  obtain ⟨R₁, hR₁⟩ := exists_isDisc_iff_isEndDisc C hJ₀ hJ₁ h₀ h₁ hf
  obtain ⟨N, hN⟩ := exists_isRetraction K₀ h₀.notMem
  have hset := hR₀ (max R₀ R₁) (le_max_left _ _)
  have hend := @hR₁ (max R₀ R₁) (le_max_right _ _)
  have := finite_chord_union h₀
  have := finite_chord_union h₁
  obtain ⟨δ, hδ, hV⟩ := exists_hasRate_cobordism C hJ₀ hJ₁ (isLagrangianCone_union h₀.notMem)
    (isLagrangianCone_union h₁.notMem) (Chord.isNondegenerate_union h₀)
    (Chord.isNondegenerate_union h₁) f κ (max R₀ R₁)
  set T : Target := ⟨C.acs, f⟩
  have hT : T ∈ cobordismTargets C f κ :=
    .inr (.inr ⟨1, one_pos, T.scale_one.symm ▸ .refl _⟩)
  let D : C.Disc := ⟨k, x, u, a, b, hu⟩
  obtain ⟨V₀⟩ := nonempty_linkField h₀.notMem
  obtain ⟨n, ρ, g, -, -, hE⟩ := D.exists_markedDisc hC hJ₀ hJ₁ h₀ h₁ hreg hN hT (eqOn_refl _ _)
  exact MarkedDisc.exists_isSolution hset hN hδ hV ⟨T, x, u, ρ, g⟩ hE
    ((hend x u a b hu.strictMono).1 hu) (C.isTame_target hC hJ₀ hJ₁ h₀.notMem) (eqOn_refl _ _)
    (fun y hy => (hN.ker_fderiv_eq h₀.notMem hy).trans (SetLike.coe_injective
      ((V₀.range_linkFrame hy).trans (C.range_boundary V₀ hC hy).symm))) hu
    (D.hasInvariantEnds hC hJ₀ hJ₁ h₀.notMem) (D.hasIndex hC hJ₀ hJ₁ h₀ h₁) hγ
    (fun z => by rw [ht]; rfl)
    (hmem.mono fun t' ⟨y, w, hw, hγ⟩ =>
      ⟨y, w, hw.strictMono, (hend y w a b hw.strictMono).1 hw, hγ⟩)

end KnotContact

end
