/-
The annular code of a closed braid diagram about the puncture.
-/
import Canon.Diagram.AnnularPresents
import Canon.Lemmas.Diagram.AnnularRay
import Canon.Lemmas.Diagram.ClosedBraid.Code
import Canon.Lemmas.Diagram.ClosedBraid.TurningCurve
import Canon.Lemmas.Diagram.PresentsReorient
import Canon.Lemmas.Khovanov.AnnularBraidRankOne

/-!
# Annular codes of closed braid diagrams

A code read off a plane diagram that becomes a closed `n`-braid diagram about the puncture when
some components are reversed has `n` meetings with its ray, and with the reversed directions it
runs like a braid: the angle of a crossing, taken in the turn that begins at the ray, increases
along every arc that the ray does not meet.

## Main results

* `Diagram.AnnularPD.notMem_crossings_of_meetings`: the ray of a code misses the crossings.
* `Diagram.AnnularPD.length_gamma_eq_of_isClosedBraidDiagram`: there are `n` meetings.
* `Diagram.AnnularPD.exists_runsLikeBraid_of_isClosedBraidDiagram`: the code runs like a braid.
* `KhovanovB.nonempty_skhWeightPiece_linearEquiv_of_isClosedBraidDiagram`: its homology in
  annular degree `n` is free of rank one.
-/

open Set

namespace Diagram

namespace AnnularPD

variable {k n : ℕ} {A : AnnularPD} {o : A.toPD.Orientation} {D : PlaneDiagram k} {ε : Fin k → Bool}

/-- A crossing on the ray would be met twice at one distance, so there is none. -/
theorem notMem_crossings_of_meetings {α : ℝ} {hitComp : Fin A.gamma.length → Fin k}
    {hitPar : Fin A.gamma.length → ℝ}
    (hmono : StrictMono fun m => ‖D (hitComp m) (hitPar m)‖)
    (hall : ∀ i t, (∃ r > 0, D i t = rayPoint α r) →
      ∃ m, SameParam i (hitComp m) t (hitPar m)) {r : ℝ} (hr : 0 < r) :
    rayPoint α r ∉ D.crossings := by
  rintro ⟨i, j, s, t, hs, ht, hne⟩
  obtain ⟨m, hm⟩ := hall i s ⟨r, hr, hs⟩
  obtain ⟨m', hm'⟩ := hall j t ⟨r, hr, ht⟩
  have e1 : D (hitComp m) (hitPar m) = rayPoint α r := by
    rw [← D.apply_eq_of_sameParam hm, hs]
  have e2 : D (hitComp m') (hitPar m') = rayPoint α r := by
    rw [← D.apply_eq_of_sameParam hm', ht]
  obtain rfl : m = m' := hmono.injective (by simp only [e1, e2])
  exact hne (hm.trans hm'.symm)

/-- **A code of a diagram that is, with some components reversed, a closed `n`-braid diagram about
the puncture has `n` meetings with its ray.** -/
theorem length_gamma_eq_of_isClosedBraidDiagram (h : A.Presents o D)
    (hD : (D.reorient ε).IsClosedBraidDiagram 0 n) : A.gamma.length = n := by
  obtain ⟨-, comp, par, loop, -, -, α, hitComp, hitPar, hmono, hray, hall, -, -⟩ := h
  have hset := hD.2 α fun r hr => by
    rw [polarPoint_zero_eq_rayPoint, PlaneDiagram.crossings_reorient]
    exact notMem_crossings_of_meetings hmono hall hr
  have hrange : {q | (∃ r, 0 < r ∧ q = polarPoint 0 r α) ∧ ∃ i t, D.reorient ε i t = q} =
      Set.range fun m => D (hitComp m) (hitPar m) := by
    ext q
    constructor
    · rintro ⟨⟨r, hr, rfl⟩, i, t, ht⟩
      rw [PlaneDiagram.reorient_apply] at ht
      obtain ⟨m, hm⟩ := hall i _ ⟨r, hr, by rw [ht, polarPoint_zero_eq_rayPoint]⟩
      exact ⟨m, by rw [← ht, D.apply_eq_of_sameParam hm]⟩
    · rintro ⟨m, rfl⟩
      obtain ⟨r, hr, hq⟩ := hray m
      refine ⟨⟨r, hr, hq.trans (polarPoint_zero_eq_rayPoint r α).symm⟩, hitComp m,
        PlaneDiagram.flipParam (ε (hitComp m)) (hitPar m), ?_⟩
      rw [PlaneDiagram.reorient_apply, PlaneDiagram.flipParam_flipParam]
  have hinj : Function.Injective fun m => D (hitComp m) (hitPar m) := fun a b hab =>
    hmono.injective (congrArg norm hab)
  rw [hrange, ← Set.image_univ, hinj.injOn.encard_image, Set.encard_univ, ENat.card_eq_coe_fintype_card,
    Fintype.card_fin] at hset
  exact_mod_cast hset

/-- **A code of a diagram that is, with some components reversed, a closed braid diagram about the
puncture runs like a braid** with the directions reversed on these components. -/
theorem exists_runsLikeBraid_of_isClosedBraidDiagram (h : A.Presents o D)
    (hD : (D.reorient ε).IsClosedBraidDiagram 0 n) :
    ∃ (o' : A.toPD.Orientation) (φ : A.toPD.Crossing → ℝ), A.RunsLikeBraid o' φ := by
  have hlen := length_gamma_eq_of_isClosedBraidDiagram h hD
  obtain ⟨-, comp, par, loop, hmark, ⟨hloop, hfree⟩, α, hitComp, hitPar, hmono, hray, hall, -,
    hmeet⟩ := h
  obtain ⟨o', ho'⟩ := hmark.exists_orientation_reorient ε
  have hmark' := hmark.reorient ε ho'
  set par' : A.toPD.Dart → ℝ := fun d => PlaneDiagram.flipParam (ε (comp d)) (par d) with hpar'
  have hnc : ∀ r, 0 < r → rayPoint α r ∉ D.crossings := fun r hr =>
    notMem_crossings_of_meetings hmono hall hr
  have hcr : (D.reorient ε).crossings = D.crossings := D.crossings_reorient ε
  choose θ ψ w hw hθ hstep hψc hψ hγ using fun i =>
    (hD.1 i).exists_radius ((D.reorient ε).contDiff i).continuous ((D.reorient ε).periodic i)
  have hπ : (0 : ℝ) < 2 * Real.pi := Real.two_pi_pos
  -- the angle of a point in the turn that begins at the ray
  set ang : Fin k → ℝ → ℝ := fun i t => toIcoMod hπ α (θ i t) with hang
  have hcongr : ∀ i j s t, D.reorient ε i s = D.reorient ε j t → ang i s = ang j t := by
    intro i j s t hst
    rw [hγ, hγ] at hst
    obtain ⟨-, m, hm⟩ := (polarPoint_eq_iff (hψ _ _) (hψ _ _)).1 hst
    simp only [hang]
    rw [hm, ← zsmul_eq_mul, toIcoMod_add_zsmul]
  refine ⟨o', fun c => ang (comp (c, 0)) (par' (c, 0)), ?_, ?_, ?_⟩
  swap
  · -- a component without crossings meets the ray
    intro l
    have hfree' : ∀ t, D.reorient ε (loop l) t ∉ (D.reorient ε).crossings := fun t => by
      rw [hcr, PlaneDiagram.reorient_apply]
      exact hfree l _
    obtain ⟨q, ⟨⟨r, hr, hq⟩, t, ht⟩, -⟩ :=
      (D.reorient ε).existsUnique_polarPoint_component (hD.1 (loop l)) hfree' α
    rw [PlaneDiagram.reorient_apply] at ht
    obtain ⟨m, hm⟩ := hall (loop l) _ ⟨r, hr, by rw [ht, hq, polarPoint_zero_eq_rayPoint]⟩
    refine ⟨m, ?_⟩
    have hmt := hmeet m
    revert hmt
    rcases A.gamma.get m with d | ⟨l', b⟩ <;> intro hmt
    · obtain ⟨-, hd, -⟩ := hmt
      refine absurd (hmark.mem_crossings
        (if 0 < planeDet (deriv (D (hitComp m)) (hitPar m)) (D (hitComp m) (hitPar m)) then d
          else A.toPD.edge d)) ?_
      rw [hd, ← hm.1]
      exact hfree l _
    · exact congrArg Sum.inr (hloop (hmt.1.trans hm.1.symm))
  swap
  · rw [hlen]
    exact hD.numSeifertCircles_eq ⟨comp, par', hmark'⟩
  intro d hd hzero
  obtain ⟨δ, hδ, hsδ, hfr⟩ := hmark'.2.2.2.2.2.1 d hd
  have hφ : ∀ e : A.toPD.Dart, ang (comp (e.1, 0)) (par' (e.1, 0)) = ang (comp e) (par' e) :=
    fun e => hcongr _ _ _ _ (hmark'.apply_dart_eq e).symm
  show ang _ _ < ang _ _
  rw [hφ d, hφ (A.toPD.edge d), hcongr _ _ _ _ ((D.reorient ε).apply_eq_of_sameParam hsδ)]
  set a := θ (comp d) (par' d) with ha
  set b := θ (comp d) (par' d + δ) with hb
  have hab : a < b := hθ _ (by linarith)
  set a' := toIcoMod hπ α a with ha'
  have haI : a' ∈ Ico α (α + 2 * Real.pi) := toIcoMod_mem_Ico _ _ _
  -- the arc does not come to the ray
  have hlt : a' + (b - a) < α + 2 * Real.pi := by
    by_contra hle
    rw [not_lt] at hle
    obtain ⟨t, ⟨ht1, ht2⟩, ht⟩ := intermediate_value_Icc (by linarith : par' d ≤ par' d + δ)
      (θ (comp d)).continuous.continuousOn
      (show a + (α + 2 * Real.pi - a') ∈ Icc a b from
        ⟨by linarith [haI.2], by linarith⟩)
    obtain ⟨z, hz⟩ : ∃ z : ℤ, θ (comp d) t = α + z * (2 * Real.pi) := by
      refine ⟨toIcoDiv hπ α a + 1, ?_⟩
      rw [ht, ha', ← self_sub_toIcoDiv_zsmul, zsmul_eq_mul]
      push_cast
      ring
    have hpt : D.reorient ε (comp d) t = rayPoint α (ψ (comp d) (θ (comp d) t)) := by
      rw [hγ, ← polarPoint_zero_eq_rayPoint, hz, polarPoint_add_int_mul_two_pi]
    have hout : D.reorient ε (comp d) t ∉ (D.reorient ε).crossings := by
      rw [hpt, hcr]
      exact hnc _ (hψ _ _)
    have ht1' : par' d < t := lt_of_le_of_ne ht1 fun he => hout (he ▸ hmark'.mem_crossings d)
    have ht2' : t < par' d + δ := lt_of_le_of_ne ht2 fun he => hout (by
      rw [he, ← (D.reorient ε).apply_eq_of_sameParam hsδ]
      exact hmark'.mem_crossings _)
    -- the same arc in the directions of `o`
    obtain ⟨e, heo, hee, u, δe, hu, hfre, hpe⟩ : ∃ e, o.out e = true ∧
        A.toPD.edgeOf e = A.toPD.edgeOf d ∧ ∃ u δe, u ∈ Ioo 0 δe ∧
          (∀ v ∈ Ioo 0 δe, D (comp e) (par e + v) ∉ D.crossings) ∧
            D (comp e) (par e + u) = D.reorient ε (comp d) t := by
      have hfr' : ∀ v ∈ Ioo 0 δ,
          D (comp d) (PlaneDiagram.flipParam (ε (comp d)) (par' d + v)) ∉ D.crossings := fun v hv => by
        rw [← hcr]
        exact hfr v hv
      have hod := ho' d
      rw [hd] at hod
      cases hε : ε (comp d)
      · rw [hε] at hod
        refine ⟨d, by cases h0 : o.out d <;> simp [h0] at hod ⊢, rfl, t - par' d, δ,
          ⟨by linarith, by linarith⟩, fun v hv => ?_, ?_⟩
        · simpa [hpar', hε, PlaneDiagram.flipParam] using hfr' v hv
        · simp [hpar', hε, PlaneDiagram.flipParam, PlaneDiagram.reorient_apply]
      · rw [hε] at hod
        refine ⟨A.toPD.edge d, by rw [o.out_edge]; cases h0 : o.out d <;> simp [h0] at hod ⊢,
          congrArg Sum.inl (Quotient.sound (Or.inr (A.toPD.edge_edge d).symm)),
          δ - (t - par' d), δ, ⟨by linarith, by linarith⟩, ?_, ?_⟩
        all_goals
          obtain ⟨hc, z, hz'⟩ := hsδ
          simp only [hpar', hc, hε, PlaneDiagram.flipParam, cond_true] at hz'
        · intro v hv
          have hs : SameParam (comp (A.toPD.edge d)) (comp d) (par (A.toPD.edge d) + v)
              (-(-par d + (δ - v))) := ⟨hc, -z, by push_cast; linarith⟩
          rw [D.apply_eq_of_sameParam hs]
          simpa [hpar', hε, PlaneDiagram.flipParam] using
            hfr' (δ - v) ⟨by linarith [hv.2], by linarith [hv.1]⟩
        · rw [PlaneDiagram.reorient_apply, hε]
          refine D.apply_eq_of_sameParam ⟨hc, -z, ?_⟩
          simp only [hpar', hε, PlaneDiagram.flipParam, cond_true]
          push_cast
          linarith
    obtain ⟨m, hm⟩ := hall (comp d) (PlaneDiagram.flipParam (ε (comp d)) t) ⟨_, hψ _ _, hpt⟩
    refine (Finset.card_pos.2 ⟨m, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩⟩).ne' hzero
    have hmt := hmeet m
    revert hmt
    rcases A.gamma.get m with d₀ | ⟨l', c⟩ <;> intro hmt
    swap
    · refine absurd (hmark.mem_crossings d) ?_
      rw [hm.1, ← hmt.1]
      exact hfree l' _
    change let d' := (if 0 < planeDet (deriv (D (hitComp m)) (hitPar m)) (D (hitComp m) (hitPar m))
          then d₀ else A.toPD.edge d₀)
      o.out d' = true ∧ comp d' = hitComp m ∧ ∃ θ' > 0,
        SameParam (hitComp m) (comp d') (hitPar m) (par d' + θ') ∧
          ∀ τ ∈ Set.Ioc 0 θ', D (comp d') (par d' + τ) ∉ D.crossings at hmt
    set d' := if 0 < planeDet (deriv (D (hitComp m)) (hitPar m)) (D (hitComp m) (hitPar m))
      then d₀ else A.toPD.edge d₀ with hd'
    obtain ⟨hd'o, -, θ', hθ', hsame, hfree'⟩ := hmt
    obtain ⟨δ', hδ', hsδ', hfr'⟩ := hmark.2.2.2.2.2.1 d' hd'o
    have hθδ : θ' < δ' := lt_of_not_ge fun hge => hfree' δ' ⟨hδ', hge⟩ (by
      rw [← D.apply_eq_of_sameParam hsδ']
      exact hmark.mem_crossings _)
    obtain ⟨rfl, -⟩ := hmark.eq_of_mem_arcs heo hd'o hfre hfr' hu
      (u' := θ') ⟨hθ', hθδ⟩ (by
        rw [hpe, PlaneDiagram.reorient_apply, D.apply_eq_of_sameParam hm,
          D.apply_eq_of_sameParam hsame])
    show Sum.inl (Quotient.mk _ d₀) = A.toPD.edgeOf d
    rw [← hee]
    show Sum.inl (Quotient.mk _ d₀) = Sum.inl (Quotient.mk _ d')
    refine congrArg Sum.inl (Quotient.sound ?_)
    rw [hd']
    split_ifs
    · exact Or.inl rfl
    · exact Or.inr rfl
  have hb' : toIcoMod hπ α b = a' + (b - a) := by
    refine (toIcoMod_eq_iff hπ).2 ⟨⟨by linarith [haI.1], hlt⟩, toIcoDiv hπ α a, ?_⟩
    rw [ha', ← self_sub_toIcoDiv_zsmul, zsmul_eq_mul]
    ring
  show a' < toIcoMod hπ α b
  rw [hb']
  linarith

end AnnularPD

end Diagram

namespace KhovanovB

open Diagram

/-- **The sutured annular homology of a diagram that is, with some components reversed, a closed
`n`-braid diagram about the puncture is free of rank one in annular degree `n`.** -/
theorem nonempty_skhWeightPiece_linearEquiv_of_isClosedBraidDiagram {k n : ℕ} {A : AnnularPD}
    {o : A.toPD.Orientation} {D : PlaneDiagram k} {ε : Fin k → Bool} (h : A.Presents o D)
    (hD : (D.reorient ε).IsClosedBraidDiagram 0 n) (R : Type*) [CommRing R] :
    Nonempty (R ≃ₗ[R] skhWeightPiece R A n) := by
  obtain ⟨o', φ, hφ⟩ := AnnularPD.exists_runsLikeBraid_of_isClosedBraidDiagram h hD
  rw [← AnnularPD.length_gamma_eq_of_isClosedBraidDiagram h hD]
  exact nonempty_skhWeightPiece_linearEquiv hφ R

end KhovanovB
