/-
The levels of a building with two positive ends, counted by the degrees of its ends.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.Degrees
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.SplitEdges

/-!
# Degrees of buildings with two positive ends

A cluster with two positive ends has one small end of negative action, and split edges.  The limit
disc of such a cluster has positive ends alone, or a second positive end at the puncture from which
this small end comes; and what is left there is such a cluster again.

## Main definitions

* `KnotContact.Compactness.IsTwoHeaded`: clusters with two positive ends.

## Main results

* `KnotContact.Compactness.IsTwoHeaded.pos_or_hasSides`: the limit disc of such a cluster.
* `KnotContact.Compactness.IsTwoHeaded.exists_hasTwoLevels`: at most two levels.
-/

open Filter Set Topology

noncomputable section

namespace KnotContact.Compactness

variable {ι : Type*} {𝒯 : Set Target} {L L₀ L₁ : Set Phase} {R : ℝ} {V : Cylinders ι} {κ : Type}
  {T : ℕ → Target} {u : ℕ → ℂ → Phase} {x ρ : ℕ → ℝ} {c : ι} {p r : ℕ → κ → ℝ} {e : κ → ι} {i₀ : κ}

/-- Only the small end `i₀` has negative action, and the edges on its two sides are split. -/
structure IsTwoHeaded (V : Cylinders ι) (L₀ L₁ : Set Phase) (u : ℕ → ℂ → Phase) (x ρ : ℕ → ℝ)
    (p r : ℕ → κ → ℝ) (e : κ → ι) (i₀ : κ) : Prop where
  action_neg : V.action (e i₀) < 0
  action_pos : ∀ i ≠ i₀, 0 < V.action (e i)
  hasSplitEdges : HasSplitEdges L₀ L₁ u x ρ p r i₀

namespace IsTwoHeaded

variable (hi : IsTwoHeaded V L₀ L₁ u x ρ p r e i₀) (D : LimitDisc 𝒯 L R V T u x ρ c p)

include hi

/-- The cluster that is left at the puncture of the second positive end. -/
theorem part [Finite κ] (hD : ∀ a ∈ D.points, D.IsPart r e a) (hL₀ : IsLagrangianCone L₀)
    (hL₁ : IsLagrangianCone L₁) :
    IsTwoHeaded (κ := {i // D.point i = D.point i₀}) V L₀ L₁
      (fun n z => scaleFibre (D.factor n) (u n (D.shift n + D.unit n * z)))
      (fun _ => D.point i₀) D.radius (fun n i => (p n i - D.shift n) / D.unit n)
      (fun n i => r n i / D.unit n) (fun i => e i) ⟨i₀, rfl⟩ where
  action_neg := hi.action_neg
  action_pos i h := hi.action_pos i fun h' => h (Subtype.ext h')
  hasSplitEdges := hi.hasSplitEdges.part D hD hL₀ hL₁

/-- At the other punctures all small ends are positive. -/
theorem action_pos_part {a : ℝ} (ha : a ≠ D.point i₀) (i : {i // D.point i = a}) :
    0 < V.action (e i) :=
  hi.action_pos i fun h => ha (i.2.symm.trans (congrArg D.point h))

/-- The other punctures of the limit disc are positive. -/
theorem action_chord_pos
    (hpos : ∀ a ∈ D.points, 0 < V.action (D.chord a) ∨ ∃ i, D.point i = a ∧ V.action (e i) < 0)
    {a : ℝ} (ha : a ∈ D.points) (ha' : a ≠ D.point i₀) : 0 < V.action (D.chord a) :=
  (hpos a ha).resolve_right fun ⟨i, hi', hi''⟩ => (hi.action_pos_part D ha' ⟨i, hi'⟩).not_gt hi''

/-- If the puncture of the second positive end has positive action, so have all ends of the limit
disc. -/
theorem action_pos_of_pos (h : IsSetting 𝒯 L R V)
    (hpos : ∀ a ∈ D.points, 0 < V.action (D.chord a) ∨ ∃ i, D.point i = a ∧ V.action (e i) < 0)
    (h₀ : 0 < V.action (D.chord (D.point i₀))) :
    0 < V.action c ∧ ∀ a ∈ D.points, 0 < V.action (D.chord a) := by
  have h1 : ∀ a ∈ D.points, 0 < V.action (D.chord a) := fun a ha => by
    by_cases ha' : a = D.point i₀
    · rwa [ha']
    · exact hi.action_chord_pos D hpos ha ha'
  exact ⟨(Finset.sum_pos h1 ⟨_, D.mem_points i₀⟩).trans_le
    (D.isDiscLimit.hasCylinderEnds.sum_action_le h D.mem_target), h1⟩

/-- If the puncture of the second positive end has negative action, it is a second positive end of
the limit disc. -/
theorem hasSides [Finite κ] (hD : ∀ a ∈ D.points, D.IsPart r e a)
    (hpos : ∀ a ∈ D.points, 0 < V.action (D.chord a) ∨ ∃ i, D.point i = a ∧ V.action (e i) < 0)
    (hL₀ : IsLagrangianCone L₀) (hL₁ : IsLagrangianCone L₁)
    (h₀ : V.action (D.chord (D.point i₀)) < 0) {i : Fin D.points.card}
    (hi' : D.points.orderEmbOfFin rfl i = D.point i₀) :
    HasSides V L₀ L₁ (D.points.orderEmbOfFin rfl)
      (fun i => D.chord (D.points.orderEmbOfFin rfl i)) i D.map := by
  have hs {s : ℝ} (hs : ∀ i, s ≠ D.points.orderEmbOfFin rfl i) : ∀ a ∈ D.points, s ≠ a := by
    intro a ha
    obtain ⟨j, rfl⟩ := (D.points.range_orderEmbOfFin rfl).ge ha
    exact hs j
  refine ⟨by rwa [hi'], fun j hj => hi.action_chord_pos D hpos (Finset.orderEmbOfFin_mem _ _ _)
    fun h => hj ((D.points.orderEmbOfFin rfl).injective (h.trans hi'.symm)), fun s h h' => ?_,
    fun s h h' => ?_⟩
  · exact (D.map_mem hD hi.hasSplitEdges hL₀ hL₁ (hs h')).1 (hi' ▸ h)
  · exact (D.map_mem hD hi.hasSplitEdges hL₀ hL₁ (hs h')).2 (hi' ▸ h)

/-- **The limit disc of a cluster with two positive ends**, with its punctures listed along the
boundary, has positive ends alone or a second positive end. -/
theorem pos_or_hasSides [Finite κ] (h : IsSetting 𝒯 L R V)
    (hD : ∀ a ∈ D.points, D.IsPart r e a)
    (hpos : ∀ a ∈ D.points, 0 < V.action (D.chord a) ∨ ∃ i, D.point i = a ∧ V.action (e i) < 0)
    (hL₀ : IsLagrangianCone L₀) (hL₁ : IsLagrangianCone L₁) :
    0 < V.action c ∧ (∀ i, 0 < V.action (D.chord (D.points.orderEmbOfFin rfl i))) ∨
      ∃ i, HasSides V L₀ L₁ (D.points.orderEmbOfFin rfl)
        (fun i => D.chord (D.points.orderEmbOfFin rfl i)) i D.map := by
  obtain h₀ | h₀ := (h.action_ne_zero (D.chord (D.point i₀))).lt_or_gt
  · obtain ⟨i, hi'⟩ := (D.points.range_orderEmbOfFin rfl).ge (D.mem_points i₀)
    exact .inr ⟨i, hi.hasSides D hD hpos hL₀ hL₁ h₀ hi'⟩
  · obtain ⟨h1, h2⟩ := hi.action_pos_of_pos D h hpos h₀
    exact .inl ⟨h1, fun i => h2 _ (Finset.orderEmbOfFin_mem _ _ _)⟩

end IsTwoHeaded

/-- Each disc that is no cylinder, with positive ends alone or with a second positive end, has a top
of larger degree than its other ends together. -/
def IsSidedDegree (𝒯 : Set Target) (L : Set Phase) (R : ℝ) (V : Cylinders ι) (L₀ L₁ : Set Phase)
    (deg : ι → ℤ) : Prop :=
  ∀ T ∈ 𝒯, ∀ (m : ℕ) (b : Fin m → ℝ) (c : ι) (e : Fin m → ι) (w : ℂ → Phase),
    IsEndDisc T L R V b c e w →
    (0 < V.action c ∧ (∀ i, 0 < V.action (e i)) ∨ ∃ i, HasSides V L₀ L₁ b e i w) →
      (m = 1 → ∑ i, V.action (e i) < V.action c) → ∑ i, deg (e i) < deg c

namespace IsSidedDegree

variable {deg : ι → ℤ} (hdeg : IsSidedDegree 𝒯 L R V L₀ L₁ deg)

include hdeg

/-- Discs with positive ends alone. -/
theorem isDegree : IsDegree 𝒯 L R V deg univ := fun T hT Z c e w hw hc he hne _ => by
  refine ⟨fun _ _ => mem_univ _, ?_⟩
  have h1 := hdeg T hT _ _ _ _ _ hw.isEndDisc
    (.inl ⟨hc, fun i => he _ (Finset.orderEmbOfFin_mem _ _ _)⟩)
    fun h => by rw [sum_orderEmbOfFin Z e V.action]; exact hne h
  rwa [sum_orderEmbOfFin Z e deg] at h1

variable (h : IsSetting 𝒯 L R V) (hL₀ : IsLagrangianCone L₀) (hL₁ : IsLagrangianCone L₁)

include h hL₀ hL₁

/-- The limit disc of a cluster with two positive ends. -/
theorem sum_deg_lt [Finite κ] (D : LimitDisc 𝒯 L R V T u x ρ c p)
    (hi : IsTwoHeaded V L₀ L₁ u x ρ p r e i₀) (hD : ∀ a ∈ D.points, D.IsPart r e a)
    (hpos : ∀ a ∈ D.points, 0 < V.action (D.chord a) ∨ ∃ i, D.point i = a ∧ V.action (e i) < 0) :
    ∑ a ∈ D.points, deg (D.chord a) < deg c := by
  have h1 := hdeg _ D.mem_target _ _ _ _ _ D.isDiscLimit.hasCylinderEnds.isEndDisc
    (hi.pos_or_hasSides D h hD hpos hL₀ hL₁) fun hm => by
      rw [sum_orderEmbOfFin D.points D.chord V.action]
      exact D.isDiscLimit.sum_action_lt h D.mem_target hm
  rwa [sum_orderEmbOfFin D.points D.chord deg] at h1

open Classical in
/-- A cluster with two positive ends that converges to a building has one small end, with the
cylinder of the large one, or a top of larger degree than its small ends together. -/
theorem hasOneEnd_or_lt [hκ : Fintype κ] (hB : IsBuilding 𝒯 L R V T u x ρ c p r e)
    (hi : IsTwoHeaded V L₀ L₁ u x ρ p r e i₀) :
    (∃ i, (∀ j, j = i) ∧ e i = c) ∨ ∑ i, deg (e i) < deg c := by
  revert hκ i₀
  induction hB with
  | cylinder _ i eq end_eq near => exact fun _ => .inl ⟨i, eq, end_eq⟩
  | @disc κ T u x ρ c p r e hc y σ s t T' mem Z e' w hlim f hf hpos hends ih =>
    intro i₀ _ hi
    let D : LimitDisc 𝒯 L R V T u x ρ c p := ⟨y, σ, s, t, T', mem, Z, e', w, hlim, f, hf, fun i =>
      (hends _ (hf i)).isCluster.tendsto_point hlim.tendsto_radius ⟨i, rfl⟩⟩
    refine .inr (lt_of_le_of_lt ?_ (hdeg.sum_deg_lt h hL₀ hL₁ D hi hends hpos))
    rw [sum_eq_sum_parts hf]
    refine Finset.sum_le_sum fun a ha => ?_
    by_cases ha' : a = f i₀
    · subst ha'
      obtain ⟨i, hi', hi''⟩ | h1 := ih _ ha (hi.part D hends hL₀ hL₁)
      · exact (sum_eq_of_forall_eq hi' (congrArg deg hi'')).le
      · exact h1.le
    · exact (hends a ha).sum_deg_le h hdeg.isDegree (mem_univ _) (hi.action_chord_pos D hpos ha ha')
        (hi.action_pos_part D ha')

theorem sum_deg_le [Fintype κ] (hB : IsBuilding 𝒯 L R V T u x ρ c p r e)
    (hi : IsTwoHeaded V L₀ L₁ u x ρ p r e i₀) : ∑ i, deg (e i) ≤ deg c :=
  (hdeg.hasOneEnd_or_lt h hL₀ hL₁ hB hi).elim
    (fun ⟨_, hi, hi'⟩ => (sum_eq_of_forall_eq hi (congrArg deg hi')).le) le_of_lt

open Classical in
/-- The degrees at the punctures of a limit disc. -/
theorem sum_deg_part_le [Fintype κ] (D : LimitDisc 𝒯 L R V T u x ρ c p)
    (hi : IsTwoHeaded V L₀ L₁ u x ρ p r e i₀) (hD : ∀ a ∈ D.points, D.IsPart r e a)
    (hpos : ∀ a ∈ D.points, 0 < V.action (D.chord a) ∨ ∃ i, D.point i = a ∧ V.action (e i) < 0)
    (a : ℝ) (ha : a ∈ D.points) : ∑ i : {i // D.point i = a}, deg (e i) ≤ deg (D.chord a) := by
  by_cases ha' : a = D.point i₀
  · subst ha'
    exact hdeg.sum_deg_le h hL₀ hL₁ (hD _ ha) (hi.part D hD hL₀ hL₁)
  · exact (hD a ha).sum_deg_le h hdeg.isDegree (mem_univ _) (hi.action_chord_pos D hpos ha ha')
      (hi.action_pos_part D ha')

open Classical in
/-- If the degrees differ by at most one, there is one small end, with the cylinder of the large
one, or a limit disc with free punctures. -/
theorem hasOneEnd_or_isFree [Fintype κ] (hB : IsBuilding 𝒯 L R V T u x ρ c p r e)
    (hi : IsTwoHeaded V L₀ L₁ u x ρ p r e i₀) (hN : deg c ≤ ∑ i, deg (e i) + 1) :
    (∃ i, (∀ j, j = i) ∧ e i = c) ∨
      ∃ D : LimitDisc 𝒯 L R V T u x ρ c p, ∀ a ∈ D.points, D.IsFree e a := by
  refine hB.hasOneEnd_or.imp_right fun ⟨D, hD, hpos⟩ => ⟨D, fun a ha => ?_⟩
  have h1 := hdeg.sum_deg_lt h hL₀ hL₁ D hi hD hpos
  have h2 := LimitDisc.deg_chord_le (N := 0) (hdeg.sum_deg_part_le h hL₀ hL₁ D hi hD hpos)
    (by linarith) ha
  by_cases ha' : a = D.point i₀
  · subst ha'
    exact (hdeg.hasOneEnd_or_lt h hL₀ hL₁ (hD _ ha) (hi.part D hD hL₀ hL₁)).resolve_right
      fun h3 => by linarith
  · exact ((hD a ha).hasOneEnd_or_lt h hdeg.isDegree (mem_univ _)
      (hi.action_chord_pos D hpos ha ha') (hi.action_pos_part D ha')).resolve_right
        fun h3 => by linarith

open Classical in
/-- **Two levels.**  If the degrees differ by at most two, a building with two positive ends has at
most two levels. -/
theorem exists_hasTwoLevels [Fintype κ] (hB : IsBuilding 𝒯 L R V T u x ρ c p r e)
    (hi : IsTwoHeaded V L₀ L₁ u x ρ p r e i₀) (hne : ∀ i, (∀ j, j = i) → e i ≠ c)
    (hN : deg c ≤ ∑ i, deg (e i) + 2) :
    ∃ D : LimitDisc 𝒯 L R V T u x ρ c p, D.HasTwoLevels e := by
  obtain ⟨i, hi, hi'⟩ | ⟨D, hD, hpos⟩ := hB.hasOneEnd_or
  · exact absurd hi' (hne i hi)
  have h1 := hdeg.sum_deg_lt h hL₀ hL₁ D hi hD hpos
  refine ⟨D, fun a ha => ?_⟩
  have h2 := LimitDisc.deg_chord_le (N := 1) (hdeg.sum_deg_part_le h hL₀ hL₁ D hi hD hpos)
    (by linarith) ha
  by_cases ha' : a = D.point i₀
  · subst ha'
    exact hdeg.hasOneEnd_or_isFree h hL₀ hL₁ (hD _ ha) (hi.part D hD hL₀ hL₁) h2
  · exact (hD a ha).hasOneEnd_or_isFree h hdeg.isDegree (mem_univ _)
      (hi.action_chord_pos D hpos ha ha') (hi.action_pos_part D ha') h2

end IsSidedDegree

end KnotContact.Compactness
