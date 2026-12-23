import Canon.Lemmas.Links2.Proofs.MarkedDiagram.ArcSigns

/-!
# The official moves in discs which the arcs enter and leave once

An official move takes place on arcs in the disc of a chart.  The larger disc of
`Published2.Links.MarkedDiagram.IsDiscChange.exists_neat`, which the arcs enter and leave once,
contains the same vertices on these arcs, and the same branches pass over.

## Main results

* `Published2.Links.MarkedDiagram.IsDiscChange.exists_neat_arcs`
-/

open Set Function Filter
open scoped Real Manifold ContDiff Topology

namespace Published2.Links.MarkedDiagram

open Diagram.MarkedDiagram (IsDiscChart disc)
open Diagram.PlaneDiagram (OnArc InArc onArc_of_mem eq_of_sameParam_of_mem_Icc)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F] {n m : ℕ}
  {e e' : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))} {D D' : Diagram.MarkedDiagram J F n}
  {comp : Fin m → Fin n} {lo hi lo' hi' : Fin m → ℝ}

/-- The diagram `G` has no vertices on the longer arcs `lo'`, `hi'` besides those on the arcs `lo`,
`hi`. -/
def NoNewVertices (G : Diagram.MarkedDiagram J F n) (comp : Fin m → Fin n)
    (lo hi lo' hi' : Fin m → ℝ) : Prop :=
  ∀ κ, ∀ u ∈ Icc (lo' κ) (hi' κ), u ∉ Icc (lo κ) (hi κ) → ∀ j t, G (comp κ) u = G j t →
    Diagram.SameParam (comp κ) j u t

/-- Different arcs of a change in a disc have no common point of the circles. -/
theorem IsDiscChange.not_sameParam (h : IsDiscChange D D' e comp lo hi) {κ μ : Fin m} (hκμ : κ ≠ μ)
    {u v : ℝ} (hu : u ∈ Icc (lo κ) (hi κ)) (hv : v ∈ Icc (lo μ) (hi μ)) :
    ¬ Diagram.SameParam (comp κ) (comp μ) u v := fun ⟨hc, k, hk⟩ =>
  h.not_onArc κ μ hκμ (comp κ) u (onArc_of_mem hu)
    ⟨hc, -k, by push_cast; rwa [show u + -k * (2 * π) = v by linarith]⟩

/-- If the first of two diagrams that differ on arcs in a disc has no new vertices on longer arcs,
then neither has the second. -/
theorem NoNewVertices.of_isDiscChange (h : IsDiscChange D D' e comp lo hi)
    (h' : IsDiscChange D D' e' comp lo' hi') (hle : ∀ κ, lo' κ < lo κ ∧ hi κ < hi' κ)
    (hD : NoNewVertices D comp lo hi lo' hi') : NoNewVertices D' comp lo hi lo' hi' := by
  intro κ u hu hu' j t hjt
  -- the parameter lies on none of the shorter arcs
  have h1 : ∀ μ, ¬ OnArc (comp μ) (lo μ) (hi μ) (comp κ) u := by
    rintro μ ⟨hc, k, hk⟩
    have hk' : u + k * (2 * π) ∈ Icc (lo' μ) (hi' μ) :=
      ⟨(hle μ).1.le.trans hk.1, hk.2.trans (hle μ).2.le⟩
    by_cases hκμ : κ = μ
    · subst hκμ
      have := eq_of_sameParam_of_mem_Icc (h'.hi_lt κ) hu hk'
        (⟨rfl, -k, by push_cast; ring⟩ : Diagram.SameParam (comp κ) (comp κ) _ _)
      exact hu' (this ▸ hk)
    · exact h'.not_onArc κ μ hκμ (comp κ) u (onArc_of_mem hu) ⟨hc, k, hk'⟩
  have h2 : ∀ μ, ¬ OnArc (comp μ) (lo μ) (hi μ) j t := fun μ hμ => by
    have h3 := (h.mem_disc_iff' j t).2 ⟨μ, hμ⟩
    rw [← hjt] at h3
    obtain ⟨ν, hν⟩ := (h.mem_disc_iff' _ _).1 h3
    exact h1 ν hν
  refine hD κ u hu hu' j t ?_
  rw [← (h.eq_off _ _ fun μ hμ => h1 μ hμ.onArc).1, ← (h.eq_off _ _ fun μ hμ => h2 μ hμ.onArc).1,
    hjt]

/-- Without new vertices a longer arc has the same double points. -/
theorem NoNewVertices.arcSelfMeet_eq {G : Diagram.MarkedDiagram J F n}
    (hG : NoNewVertices G comp lo hi lo' hi') (hle : ∀ κ, lo' κ < lo κ ∧ hi κ < hi' κ) {κ : Fin m}
    (hlt : hi' κ < lo' κ + 2 * π) :
    G.arcSelfMeet (comp κ) (lo' κ) (hi' κ) = G.arcSelfMeet (comp κ) (lo κ) (hi κ) := by
  have hsub : Icc (lo κ) (hi κ) ⊆ Icc (lo' κ) (hi' κ) := Icc_subset_Icc (hle κ).1.le (hle κ).2.le
  have key : ∀ {u v}, u ∈ Icc (lo' κ) (hi' κ) → v ∈ Icc (lo' κ) (hi' κ) → u ≠ v →
      G (comp κ) u = G (comp κ) v → u ∈ Icc (lo κ) (hi κ) := fun {u v} hu hv huv h => by
    by_contra hu'
    exact huv (eq_of_sameParam_of_mem_Icc hlt hu hv (hG κ u hu hu' _ _ h))
  refine Set.ext fun p => ⟨fun ⟨hu, hv, huv, h⟩ => ⟨key hu hv huv h, key hv hu huv.symm h.symm, huv,
    h⟩, fun ⟨hu, hv, huv, h⟩ => ⟨hsub hu, hsub hv, huv, h⟩⟩

/-- Without new vertices two longer arcs have the same common points. -/
theorem NoNewVertices.arcMeet_eq {G : Diagram.MarkedDiagram J F n}
    (hG : NoNewVertices G comp lo hi lo' hi') (hle : ∀ κ, lo' κ < lo κ ∧ hi κ < hi' κ) {κ μ : Fin m}
    (hne : ∀ {u v}, u ∈ Icc (lo' κ) (hi' κ) → v ∈ Icc (lo' μ) (hi' μ) →
      ¬ Diagram.SameParam (comp κ) (comp μ) u v) :
    G.arcMeet (comp κ) (lo' κ) (hi' κ) (comp μ) (lo' μ) (hi' μ) =
      G.arcMeet (comp κ) (lo κ) (hi κ) (comp μ) (lo μ) (hi μ) := by
  have hsub : ∀ κ, Icc (lo κ) (hi κ) ⊆ Icc (lo' κ) (hi' κ) := fun κ =>
    Icc_subset_Icc (hle κ).1.le (hle κ).2.le
  refine Set.ext fun p => ⟨fun ⟨hu, hv, h⟩ => ⟨?_, ?_, h⟩, fun ⟨hu, hv, h⟩ =>
    ⟨hsub κ hu, hsub μ hv, h⟩⟩
  · by_contra hu'
    exact hne hu hv (hG κ _ hu hu' _ _ h)
  · by_contra hv'
    exact hne hu hv (hG μ _ hv hv' _ _ h.symm).symm

/-- **The arcs of an official move in a disc which they enter and leave once.** If two marked
diagrams differ on arcs in the disc of a chart and the ends of the arcs are different points of the
surface, then they differ on longer arcs, with the same vertices on them and the same branches
passing over, in the disc of a chart onto the plane which the longer arcs enter and leave once. -/
theorem IsDiscChange.exists_neat_arcs [T2Space F] (h : IsDiscChange D D' e comp lo hi)
    (hends : Injective fun x => D (comp x.1) (arcEnd lo hi x)) :
    ∃ e' lo' hi', IsDiscChange D D' e' comp lo' hi' ∧ IsNeat D e' comp lo' hi' ∧
      IsNeat D' e' comp lo' hi' ∧ e'.target = univ ∧ ∀ G, G = D ∨ G = D' →
        (∀ κ, G.arcSelfMeet (comp κ) (lo' κ) (hi' κ) = G.arcSelfMeet (comp κ) (lo κ) (hi κ)) ∧
        ∀ κ μ, κ ≠ μ → G.arcMeet (comp κ) (lo' κ) (hi' κ) (comp μ) (lo' μ) (hi' μ) =
            G.arcMeet (comp κ) (lo κ) (hi κ) (comp μ) (lo μ) (hi μ) ∧
          ∀ p ∈ G.arcMeet (comp κ) (lo κ) (hi κ) (comp μ) (lo μ) (hi μ),
            (G.OverIn e' (comp κ) p.1 (comp μ) p.2 ↔ G.OverIn e (comp κ) p.1 (comp μ) p.2) := by
  obtain ⟨e', lo', hi', h', hN, hN', htar, hle, hcol, hsign⟩ := h.exists_neat hends
  have hnew : ∀ G, G = D ∨ G = D' → NoNewVertices G comp lo hi lo' hi' := by
    rintro G (rfl | rfl)
    exacts [hcol, NoNewVertices.of_isDiscChange h h' hle hcol]
  have hmem : ∀ G, G = D ∨ G = D' → ∀ κ, ∀ u ∈ Icc (lo κ) (hi κ), G (comp κ) u ∈ disc e := by
    rintro G (rfl | rfl) κ u hu
    exacts [(h.mem_disc_iff _ _).2 ⟨κ, onArc_of_mem hu⟩,
      (h.mem_disc_iff' _ _).2 ⟨κ, onArc_of_mem hu⟩]
  have hmem' : ∀ G, G = D ∨ G = D' → ∀ κ, ∀ u ∈ Icc (lo' κ) (hi' κ), G (comp κ) u ∈ disc e' := by
    rintro G (rfl | rfl) κ u hu
    exacts [(h'.mem_disc_iff _ _).2 ⟨κ, onArc_of_mem hu⟩,
      (h'.mem_disc_iff' _ _).2 ⟨κ, onArc_of_mem hu⟩]
  refine ⟨e', lo', hi', h', hN, hN', htar, fun G hG => ⟨fun κ =>
    (hnew G hG).arcSelfMeet_eq hle (h'.hi_lt κ), fun κ μ hκμ =>
    ⟨(hnew G hG).arcMeet_eq hle (h'.not_sameParam hκμ), fun p ⟨hu, hv, hp⟩ => ?_⟩⟩⟩
  have hne := h.not_sameParam hκμ hu hv
  have hu' : p.1 ∈ Icc (lo' κ) (hi' κ) := Icc_subset_Icc (hle κ).1.le (hle κ).2.le hu
  rw [overIn_iff h'.isDiscChart hp hne
      ((mem_disc_iff_norm_le h'.isDiscChart).1 (hmem' G hG κ _ hu')).1,
    overIn_iff h.isDiscChart hp hne ((mem_disc_iff_norm_le h.isDiscChart).1 (hmem G hG κ _ hu)).1,
    hsign G _ _ _ _ (hmem G hG κ _ hu) hp]

/-- A change of layered arcs is a change in a disc. -/
theorem isDiscChange_of_isLayeredMove {down : Fin m → Prop}
    (h : D.IsLayeredMove D' e comp lo hi down) : IsDiscChange D D' e comp lo hi :=
  ⟨h.isDiscChart, h.lo_lt_hi, h.hi_lt, h.not_onArc, h.eq_off, h.mem_disc_iff, h.mem_disc_iff'⟩

/-- The ends of arcs without double points are different points of the surface if those of different
arcs are. -/
theorem IsDiscChange.injective_ends (h : IsDiscChange D D' e comp lo hi)
    (hself : ∀ κ, D.arcSelfMeet (comp κ) (lo κ) (hi κ) = ∅)
    (hmeet : ∀ κ μ, κ ≠ μ → ∀ u ∈ ({lo κ, hi κ} : Set ℝ), ∀ v ∈ ({lo μ, hi μ} : Set ℝ),
      D (comp κ) u ≠ D (comp μ) v) : Injective fun x => D (comp x.1) (arcEnd lo hi x) := by
  have hend : ∀ κ b, arcEnd lo hi (κ, b) ∈ ({lo κ, hi κ} : Set ℝ) := fun κ b => by
    cases b <;> simp [arcEnd]
  have hIcc : ∀ κ b, arcEnd lo hi (κ, b) ∈ Icc (lo κ) (hi κ) := fun κ b => by
    cases b
    exacts [left_mem_Icc.2 (h.lo_lt_hi κ).le, right_mem_Icc.2 (h.lo_lt_hi κ).le]
  rintro ⟨κ, b⟩ ⟨μ, c⟩ hbc
  by_cases hκμ : κ = μ
  · subst hκμ
    have := Diagram.MarkedDiagram.eq_of_arcSelfMeet_eq_empty (hself κ) (hIcc κ b) (hIcc κ c) hbc
    have hlt := h.lo_lt_hi κ
    cases b <;> cases c
    exacts [rfl, absurd this hlt.ne, absurd this hlt.ne', rfl]
  · exact absurd hbc (hmeet κ μ hκμ _ (hend κ b) _ (hend μ c))

section PeriodOne

open Published2.Links.PlaneDiagram hiding toPeriodOne arcMeet_eq_image arcSelfMeet_eq_image

variable [IsManifold J ∞ F] [T2Space F] (h : IsDiscChange D D' e comp lo hi)
  {Y : Diagram.MarkedDiagram J F n}

omit [IsManifold J ∞ F] [T2Space F] in
include h in
/-- The ends of the arcs of a change in a disc, read with period one, are no vertices. -/
private theorem sameParam_arcs (hN : IsNeat Y e comp lo hi) (κ : Fin m) :
    ∀ u ∈ ({arcStart (h.arcs κ), arcFinish (h.arcs κ)} : Set ℝ), ∀ j t,
      Y (h.arcs κ).component u = Y j t → Diagram.SameParam (h.arcs κ).component j u t := by
  have hs : arcStart (h.arcs κ) = lo κ := arcStart_arcOf ..
  have hf : arcFinish (h.arcs κ) = hi κ := arcFinish_arcOf ..
  rw [hs, hf]
  exact hN.sameParam κ

/-- The double points of the arcs of a change in a disc, read with period one. -/
theorem IsDiscChange.arcSelfMeet_eq (hN : IsNeat Y e comp lo hi) (κ : Fin m) :
    Y.arcSelfMeet (comp κ) (lo κ) (hi κ) =
      scalePair '' ((toPeriodOne Y).selfCrossings (h.arcs κ) ∪
        Prod.swap '' (toPeriodOne Y).selfCrossings (h.arcs κ)) := by
  have hs : arcStart (h.arcs κ) = lo κ := arcStart_arcOf ..
  have hf : arcFinish (h.arcs κ) = hi κ := arcFinish_arcOf ..
  rw [← arcSelfMeet_eq_image (sameParam_arcs h hN κ), hs, hf]
  rfl

/-- An arc of a change in a disc without double points has none when read with period one. -/
theorem IsDiscChange.selfCrossings_eq_empty (hN : IsNeat Y e comp lo hi) {κ : Fin m}
    (h0 : Y.arcSelfMeet (comp κ) (lo κ) (hi κ) = ∅) :
    (toPeriodOne Y).selfCrossings (h.arcs κ) = ∅ := by
  rw [h.arcSelfMeet_eq hN, image_eq_empty, union_empty_iff] at h0
  exact h0.1

/-- The common points of two arcs of a change in a disc, read with period one. -/
theorem IsDiscChange.arcMeet_eq (hN : IsNeat Y e comp lo hi) {κ μ : Fin m} (hκμ : κ ≠ μ) :
    Y.arcMeet (comp κ) (lo κ) (hi κ) (comp μ) (lo μ) (hi μ) =
      scalePair '' (toPeriodOne Y).mutualCrossings (h.arcs κ) (h.arcs μ) := by
  have hs : ∀ κ, arcStart (h.arcs κ) = lo κ := fun κ => arcStart_arcOf ..
  have hf : ∀ κ, arcFinish (h.arcs κ) = hi κ := fun κ => arcFinish_arcOf ..
  rw [← arcMeet_eq_image (sameParam_arcs h hN κ) (sameParam_arcs h hN μ) fun p hp hp' => ?_, hs, hs,
    hf, hf]
  · rfl
  · rw [contains_iff, hs, hf] at hp hp'
    exact h.not_onArc κ μ hκμ _ _ hp hp'

end PeriodOne

end Published2.Links.MarkedDiagram
