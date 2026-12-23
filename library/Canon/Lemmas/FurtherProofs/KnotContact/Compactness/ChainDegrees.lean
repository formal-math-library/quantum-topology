/-
The levels of a building with two positive ends in a cobordism.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.TwoHeadedDegrees

/-!
# Degrees of buildings with two positive ends in a cobordism

In a cobordism the discs at the two ends have a top of larger degree than their other ends
together; those between them have a top of at least the degree, their positive ends above and the
others below.  A building with two positive ends above of lowest degree, whose degrees differ by at
most one, has at most two levels, or it is a chain of three discs.

## Main definitions

* `KnotContact.Compactness.IsSidedLevelDegree`: degrees of cobordisms.
* `KnotContact.Compactness.LimitDisc.IsChain`: chains of three discs.

## Main results

* `KnotContact.Compactness.IsSidedLevelDegree.hasTwoLevels_or`: two levels or a chain.
-/

open Filter Set Topology

noncomputable section

namespace KnotContact.Compactness

variable {ι : Type*} {𝒯 : Set Target} {L L₀ L₁ : Set Phase} {R : ℝ} {V : Cylinders ι} {κ : Type}
  {T : ℕ → Target} {u : ℕ → ℂ → Phase} {x ρ : ℕ → ℝ} {c : ι} {p r : ℕ → κ → ℝ} {e : κ → ι} {i₀ : κ}
  {deg : ι → ℤ} {A : Set ι}

/-- Each disc that is no cylinder, with positive ends alone or with a second positive end, has all
ends in `A` or all off `A`, and then a top of larger degree than its other ends together; or its
positive ends are in `A` and the others not, and then its top has at least the degree. -/
def IsSidedLevelDegree (𝒯 : Set Target) (L : Set Phase) (R : ℝ) (V : Cylinders ι)
    (L₀ L₁ : Set Phase) (deg : ι → ℤ) (A : Set ι) : Prop :=
  ∀ T ∈ 𝒯, ∀ (m : ℕ) (b : Fin m → ℝ) (c : ι) (e : Fin m → ι) (w : ℂ → Phase),
    IsEndDisc T L R V b c e w →
    (0 < V.action c ∧ (∀ i, 0 < V.action (e i)) ∨ ∃ i, HasSides V L₀ L₁ b e i w) →
      (m = 1 → ∑ i, V.action (e i) < V.action c) →
      (∀ i, e i ∈ A ↔ c ∈ A) ∧ ∑ i, deg (e i) < deg c ∨
        (c ∈ A ↔ 0 < V.action c) ∧ (∀ i, e i ∈ A ↔ V.action (e i) < 0) ∧ ∑ i, deg (e i) ≤ deg c

/-- The limit disc `D` is the first one of a chain of three discs: its punctures are free but that
of the second positive end, where a disc below hangs; at the puncture of this end of the second disc
the third one hangs, turned about. -/
def LimitDisc.IsChain (D : LimitDisc 𝒯 L R V T u x ρ c p) (A : Set ι) (i₀ : κ) (e : κ → ι) : Prop :=
  (∀ a ∈ D.points, a ≠ D.point i₀ → D.IsFree e a) ∧ 0 < V.action (D.chord (D.point i₀)) ∧
    D.chord (D.point i₀) ∉ A ∧ ∃ D₁ : D.Lower (D.point i₀),
      (∀ a ∈ D₁.points, a ≠ D₁.point ⟨i₀, rfl⟩ →
        D₁.IsFree (fun i : {i // D.point i = D.point i₀} => e i) a) ∧
      V.action (D₁.chord (D₁.point ⟨i₀, rfl⟩)) < 0 ∧ D₁.chord (D₁.point ⟨i₀, rfl⟩) ∉ A ∧
        ∃ D₂ : D₁.Lower (D₁.point ⟨i₀, rfl⟩), ∀ a ∈ D₂.points, D₂.IsFree
          (fun i : {i : {i // D.point i = D.point i₀} // D₁.point i = D₁.point ⟨i₀, rfl⟩} => e i) a

/-- The second positive end is above, the others below, also at its puncture. -/
theorem forall_mem_part_iff (D : LimitDisc 𝒯 L R V T u x ρ c p) (hA : ∀ i, e i ∈ A ↔ i = i₀)
    (i : {i // D.point i = D.point i₀}) : e i ∈ A ↔ i = ⟨i₀, rfl⟩ :=
  (hA i).trans ⟨fun h => Subtype.ext h, congrArg Subtype.val⟩

namespace IsSidedLevelDegree

variable (hdeg : IsSidedLevelDegree 𝒯 L R V L₀ L₁ deg A)

include hdeg

/-- Discs with positive ends alone. -/
theorem isLevelDegree : IsLevelDegree 𝒯 L R V deg A := fun T hT Z c e w hw hc he hne => by
  have h0 (i : Fin Z.card) : 0 < V.action (e (Z.orderEmbOfFin rfl i)) :=
    he _ (Finset.orderEmbOfFin_mem _ _ _)
  have h1 := hdeg T hT _ _ _ _ _ hw.isEndDisc (.inl ⟨hc, h0⟩)
    fun h => by rw [sum_orderEmbOfFin Z e V.action]; exact hne h
  rw [sum_orderEmbOfFin Z e deg] at h1
  have hZ {q : ℝ → Prop} (h : ∀ i, q (Z.orderEmbOfFin rfl i)) : ∀ a ∈ Z, q a := by
    intro a ha
    obtain ⟨i, rfl⟩ := (Z.range_orderEmbOfFin rfl).ge ha
    exact h i
  refine h1.imp (fun h => ⟨hZ h.1, h.2⟩) fun h => ⟨h.1.2 hc, hZ fun i => ?_, h.2.2⟩
  exact fun h' => (h0 i).not_gt ((h.2.1 i).1 h')

variable (h : IsSetting 𝒯 L R V) (hL₀ : IsLagrangianCone L₀) (hL₁ : IsLagrangianCone L₁)

include h hL₀ hL₁

/-- The limit disc of a cluster with two positive ends. -/
theorem end_or_middle [Finite κ] (D : LimitDisc 𝒯 L R V T u x ρ c p)
    (hi : IsTwoHeaded V L₀ L₁ u x ρ p r e i₀) (hD : ∀ a ∈ D.points, D.IsPart r e a)
    (hpos : ∀ a ∈ D.points, 0 < V.action (D.chord a) ∨ ∃ i, D.point i = a ∧ V.action (e i) < 0) :
    (∀ a ∈ D.points, D.chord a ∈ A ↔ c ∈ A) ∧ ∑ a ∈ D.points, deg (D.chord a) < deg c ∨
      (c ∈ A ↔ 0 < V.action c) ∧ (∀ a ∈ D.points, D.chord a ∈ A ↔ V.action (D.chord a) < 0) ∧
        ∑ a ∈ D.points, deg (D.chord a) ≤ deg c := by
  have h1 := hdeg _ D.mem_target _ _ _ _ _ D.isDiscLimit.hasCylinderEnds.isEndDisc
    (hi.pos_or_hasSides D h hD hpos hL₀ hL₁) fun hm => by
      rw [sum_orderEmbOfFin D.points D.chord V.action]
      exact D.isDiscLimit.sum_action_lt h D.mem_target hm
  rw [sum_orderEmbOfFin D.points D.chord deg] at h1
  have hZ {q : ℝ → Prop} (h : ∀ i, q (D.points.orderEmbOfFin rfl i)) : ∀ a ∈ D.points, q a := by
    intro a ha
    obtain ⟨i, rfl⟩ := (D.points.range_orderEmbOfFin rfl).ge ha
    exact h i
  exact h1.imp (fun h => ⟨hZ h.1, h.2⟩) fun h => ⟨h.1, hZ h.2.1, h.2.2⟩

omit hL₀ hL₁ in
open Classical in
/-- The degrees at the punctures without second positive end. -/
theorem sum_deg_part_le_of_ne [Fintype κ] (D : LimitDisc 𝒯 L R V T u x ρ c p)
    (hi : IsTwoHeaded V L₀ L₁ u x ρ p r e i₀) (hA : ∀ i, e i ∈ A ↔ i = i₀)
    (hD : ∀ a ∈ D.points, D.IsPart r e a)
    (hpos : ∀ a ∈ D.points, 0 < V.action (D.chord a) ∨ ∃ i, D.point i = a ∧ V.action (e i) < 0)
    {a : ℝ} (ha : a ∈ D.points) (ha' : a ≠ D.point i₀) :
    ∑ i : {i // D.point i = a}, deg (e i) ≤ deg (D.chord a) := by
  have hA' (i : {i // D.point i = a}) : e i ∉ A := fun h' =>
    ha' (i.2.symm.trans (congrArg D.point ((hA i).1 h')))
  by_cases hc : D.chord a ∈ A
  · exact (hD a ha).sum_deg_le_of_isLevelDegree h hdeg.isLevelDegree hc hA'
      (hi.action_chord_pos D hpos ha ha') (hi.action_pos_part D ha')
  · exact (hD a ha).sum_deg_le h hdeg.isLevelDegree.isDegree hc
      (hi.action_chord_pos D hpos ha ha') (hi.action_pos_part D ha')

open Classical in
/-- The degrees of a cluster with a second positive end. -/
theorem sum_deg_le [hκ : Fintype κ] (hB : IsBuilding 𝒯 L R V T u x ρ c p r e)
    (hi : IsTwoHeaded V L₀ L₁ u x ρ p r e i₀) (hA : ∀ i, e i ∈ A ↔ i = i₀) :
    ∑ i, deg (e i) ≤ deg c ∧ (c ∉ A → 0 < V.action c → ∑ i, deg (e i) < deg c) := by
  revert hκ i₀
  induction hB with
  | cylinder _ i eq end_eq near =>
    intro i₀ _ hi hA
    refine ⟨(sum_eq_of_forall_eq eq (congrArg deg end_eq)).le, fun h1 => absurd ?_ h1⟩
    rw [← end_eq]
    exact (hA i).2 (eq i₀).symm
  | @disc κ T u x ρ c p r e hc y σ s t T' mem Z e' w hlim f hf hpos hends ih =>
    intro i₀ _ hi hA
    let D : LimitDisc 𝒯 L R V T u x ρ c p := ⟨y, σ, s, t, T', mem, Z, e', w, hlim, f, hf, fun i =>
      (hends _ (hf i)).isCluster.tendsto_point hlim.tendsto_radius ⟨i, rfl⟩⟩
    have h1 : ∑ i, deg (e i) ≤ ∑ a ∈ Z, deg (e' a) := by
      rw [sum_eq_sum_parts hf]
      refine Finset.sum_le_sum fun a ha => ?_
      by_cases ha' : a = f i₀
      · subst ha'
        exact (ih _ ha (hi.part D hends hL₀ hL₁) (forall_mem_part_iff D hA)).1
      · exact hdeg.sum_deg_part_le_of_ne h D hi hA hends hpos ha ha'
    obtain ⟨-, h2⟩ | ⟨h2, -, h3⟩ := hdeg.end_or_middle h hL₀ hL₁ D hi hends hpos
    · exact ⟨h1.trans h2.le, fun _ _ => h1.trans_lt h2⟩
    · exact ⟨h1.trans h3, fun h4 h5 => absurd (h2.2 h5) h4⟩

open Classical in
/-- The degrees at all punctures of a limit disc. -/
theorem sum_deg_part_le [Fintype κ] (D : LimitDisc 𝒯 L R V T u x ρ c p)
    (hi : IsTwoHeaded V L₀ L₁ u x ρ p r e i₀) (hA : ∀ i, e i ∈ A ↔ i = i₀)
    (hD : ∀ a ∈ D.points, D.IsPart r e a)
    (hpos : ∀ a ∈ D.points, 0 < V.action (D.chord a) ∨ ∃ i, D.point i = a ∧ V.action (e i) < 0)
    (a : ℝ) (ha : a ∈ D.points) : ∑ i : {i // D.point i = a}, deg (e i) ≤ deg (D.chord a) := by
  by_cases ha' : a = D.point i₀
  · subst ha'
    exact (hdeg.sum_deg_le h hL₀ hL₁ (hD _ ha) (hi.part D hD hL₀ hL₁) (forall_mem_part_iff D hA)).1
  · exact hdeg.sum_deg_part_le_of_ne h D hi hA hD hpos ha ha'

/-- A cluster with its two positive ends above and the degrees equal, turned about, has one small
end. -/
theorem hasOneEnd_of_le [Fintype κ] (hB : IsBuilding 𝒯 L R V T u x ρ c p r e)
    (hi : IsTwoHeaded V L₀ L₁ u x ρ p r e i₀) (hA : ∀ i, e i ∈ A ↔ i = i₀) (hcA : c ∈ A)
    (hc : V.action c < 0) (hN : deg c ≤ ∑ i, deg (e i)) : ∃ i, (∀ j, j = i) ∧ e i = c := by
  classical
  refine hB.hasOneEnd_or.resolve_right fun ⟨D, hD, hpos⟩ => ?_
  obtain ⟨-, h1⟩ | ⟨h1, -⟩ := hdeg.end_or_middle h hL₀ hL₁ D hi hD hpos
  · rw [sum_eq_sum_parts D.mem_points] at hN
    exact absurd (hN.trans (Finset.sum_le_sum
      (hdeg.sum_deg_part_le h hL₀ hL₁ D hi hA hD hpos))) h1.not_ge
  · exact hc.not_gt (h1.1 hcA)

/-- The same with degrees that differ by one, if discs in the upper end that are turned about and
have this second positive end are cylinders. -/
theorem hasOneEnd_of_le_add_one [Fintype κ] (hB : IsBuilding 𝒯 L R V T u x ρ c p r e)
    (hi : IsTwoHeaded V L₀ L₁ u x ρ p r e i₀) (hA : ∀ i, e i ∈ A ↔ i = i₀)
    (hsecond : ∀ T ∈ 𝒯, ∀ (m : ℕ) (b : Fin m → ℝ) (c' : ι) (e' : Fin m → ι) (w : ℂ → Phase)
      (i : Fin m), IsEndDisc T L R V b c' e' w → HasSides V L₀ L₁ b e' i w → V.action c' < 0 →
        c' ∈ A → (∀ i, e' i ∈ A) → e' i = e i₀ → m = 1 ∧ ∑ i, V.action (e' i) = V.action c')
    (hcA : c ∈ A) (hc : V.action c < 0) (hN : deg c ≤ ∑ i, deg (e i) + 1) :
    ∃ i, (∀ j, j = i) ∧ e i = c := by
  classical
  refine hB.hasOneEnd_or.resolve_right fun ⟨D, hD, hpos⟩ => ?_
  obtain ⟨h1, h2⟩ | ⟨h1, -⟩ := hdeg.end_or_middle h hL₀ hL₁ D hi hD hpos
  · have hc₀ : V.action (D.chord (D.point i₀)) < 0 :=
      (h.action_ne_zero _).lt_or_gt.resolve_right fun h3 =>
        hc.not_gt (hi.action_pos_of_pos D h hpos h3).1
    have hmem := D.mem_points i₀
    obtain ⟨j, hj, hj'⟩ := hdeg.hasOneEnd_of_le h hL₀ hL₁ (hD _ hmem) (hi.part D hD hL₀ hL₁)
      (forall_mem_part_iff D hA) ((h1 _ hmem).2 hcA) hc₀ <| by
        simpa using LimitDisc.deg_chord_le (N := 0) (hdeg.sum_deg_part_le h hL₀ hL₁ D hi hA hD hpos)
          (by linarith) hmem
    obtain ⟨k, hk⟩ := (D.points.range_orderEmbOfFin rfl).ge hmem
    obtain ⟨h3, h4⟩ := hsecond _ D.mem_target _ _ _ _ _ k
      D.isDiscLimit.hasCylinderEnds.isEndDisc (hi.hasSides D hD hpos hL₀ hL₁ hc₀ hk) hc hcA
      (fun i => (h1 _ (Finset.orderEmbOfFin_mem _ _ _)).2 hcA) (by rw [hk, ← hj', ← hj ⟨i₀, rfl⟩])
    rw [sum_orderEmbOfFin D.points D.chord V.action] at h4
    exact (D.isDiscLimit.sum_action_lt h D.mem_target h3).ne h4
  · exact hc.not_gt (h1.1 hcA)

/-- A cluster with its second positive end above and the large end below, turned about, and the
degrees equal, has a limit disc with free punctures. -/
theorem exists_isFree [Fintype κ] (hB : IsBuilding 𝒯 L R V T u x ρ c p r e)
    (hi : IsTwoHeaded V L₀ L₁ u x ρ p r e i₀) (hA : ∀ i, e i ∈ A ↔ i = i₀) (hcA : c ∉ A)
    (hc : V.action c < 0) (hN : deg c ≤ ∑ i, deg (e i)) :
    ∃ D : LimitDisc 𝒯 L R V T u x ρ c p, ∀ a ∈ D.points, D.IsFree e a := by
  classical
  obtain ⟨i, hi', hi''⟩ | ⟨D, hD, hpos⟩ := hB.hasOneEnd_or
  · exact absurd (hi'' ▸ (hA i).2 (hi' i₀).symm) hcA
  have hpart := hdeg.sum_deg_part_le h hL₀ hL₁ D hi hA hD hpos
  obtain ⟨-, h1⟩ | ⟨-, h1, h2⟩ := hdeg.end_or_middle h hL₀ hL₁ D hi hD hpos
  · rw [sum_eq_sum_parts D.mem_points] at hN
    exact absurd (hN.trans (Finset.sum_le_sum hpart)) h1.not_ge
  refine ⟨D, fun a ha => ?_⟩
  have h3 := LimitDisc.deg_chord_le (N := 0) hpart (by linarith) ha
  rw [add_zero] at h3
  by_cases ha' : a = D.point i₀
  · subst ha'
    have hc₀ : V.action (D.chord (D.point i₀)) < 0 :=
      (h.action_ne_zero _).lt_or_gt.resolve_right fun h3 =>
        hc.not_gt (hi.action_pos_of_pos D h hpos h3).1
    exact hdeg.hasOneEnd_of_le h hL₀ hL₁ (hD _ ha) (hi.part D hD hL₀ hL₁) (forall_mem_part_iff D hA)
      ((h1 _ ha).2 hc₀) hc₀ h3
  · have h4 := hi.action_chord_pos D hpos ha ha'
    exact ((hD a ha).hasOneEnd_or_lt h hdeg.isLevelDegree.isDegree
      (fun h5 => ((h1 _ ha).1 h5).not_gt h4) h4 (hi.action_pos_part D ha')).resolve_right h3.not_gt

/-- A cluster with its second positive end above and the large end below, and degrees that differ by
one, is a disc below with a disc turned about at the puncture of the second positive end. -/
theorem exists_lower [Fintype κ] (hB : IsBuilding 𝒯 L R V T u x ρ c p r e)
    (hi : IsTwoHeaded V L₀ L₁ u x ρ p r e i₀) (hA : ∀ i, e i ∈ A ↔ i = i₀) (hcA : c ∉ A)
    (hc : 0 < V.action c) (hN : deg c ≤ ∑ i, deg (e i) + 1) :
    ∃ D : LimitDisc 𝒯 L R V T u x ρ c p, (∀ a ∈ D.points, a ≠ D.point i₀ → D.IsFree e a) ∧
      V.action (D.chord (D.point i₀)) < 0 ∧ D.chord (D.point i₀) ∉ A ∧
        ∃ D' : D.Lower (D.point i₀), ∀ a ∈ D'.points,
          D'.IsFree (fun i : {i // D.point i = D.point i₀} => e i) a := by
  classical
  obtain ⟨i, hi', hi''⟩ | ⟨D, hD, hpos⟩ := hB.hasOneEnd_or
  · exact absurd (hi'' ▸ (hi' i₀ ▸ hi.action_neg)) hc.not_gt
  have hpart := hdeg.sum_deg_part_le h hL₀ hL₁ D hi hA hD hpos
  obtain ⟨h1, h2⟩ | ⟨h1, -⟩ := hdeg.end_or_middle h hL₀ hL₁ D hi hD hpos
  · have h3 : ∀ a ∈ D.points, deg (D.chord a) ≤ ∑ i : {i // D.point i = a}, deg (e i) :=
      fun a ha => by simpa using LimitDisc.deg_chord_le (N := 0) hpart (by linarith) ha
    have hmem := D.mem_points i₀
    have hcA' := mt (h1 _ hmem).1 hcA
    have hc₀ : V.action (D.chord (D.point i₀)) < 0 :=
      (h.action_ne_zero _).lt_or_gt.resolve_right fun h4 => (h3 _ hmem).not_gt <|
        (hdeg.sum_deg_le h hL₀ hL₁ (hD _ hmem) (hi.part D hD hL₀ hL₁)
          (forall_mem_part_iff D hA)).2 hcA' h4
    refine ⟨D, fun a ha ha' => ?_, hc₀, hcA', hdeg.exists_isFree h hL₀ hL₁ (hD _ hmem)
      (hi.part D hD hL₀ hL₁) (forall_mem_part_iff D hA) hcA' hc₀ (h3 _ hmem)⟩
    exact ((hD a ha).hasOneEnd_or_lt h hdeg.isLevelDegree.isDegree (mt (h1 _ ha).1 hcA)
      (hi.action_chord_pos D hpos ha ha') (hi.action_pos_part D ha')).resolve_right (h3 a ha).not_gt
  · exact absurd (h1.2 hc) hcA

/-- **Two levels or a chain.**  A cluster with its two positive ends above, of lowest degree, and
degrees that differ by at most one, converges to a building of at most two levels or to a chain of
three discs. -/
theorem hasTwoLevels_or [Fintype κ] (hB : IsBuilding 𝒯 L R V T u x ρ c p r e)
    (hi : IsTwoHeaded V L₀ L₁ u x ρ p r e i₀) (hA : ∀ i, e i ∈ A ↔ i = i₀)
    (hfirst : ∀ T ∈ 𝒯, ∀ (m : ℕ) (b : Fin m → ℝ) (e' : Fin m → ι) (w : ℂ → Phase),
      IsEndDisc T L R V b c e' w → (∀ i, e' i ∈ A ∧ 0 < V.action (e' i)) →
        m = 1 ∧ ∑ i, V.action (e' i) = V.action c)
    (hsecond : ∀ T ∈ 𝒯, ∀ (m : ℕ) (b : Fin m → ℝ) (c' : ι) (e' : Fin m → ι) (w : ℂ → Phase)
      (i : Fin m), IsEndDisc T L R V b c' e' w → HasSides V L₀ L₁ b e' i w → V.action c' < 0 →
        c' ∈ A → (∀ i, e' i ∈ A) → e' i = e i₀ → m = 1 ∧ ∑ i, V.action (e' i) = V.action c')
    (hcA : c ∈ A) (hc : 0 < V.action c) (hN : deg c ≤ ∑ i, deg (e i) + 1) :
    (∃ D : LimitDisc 𝒯 L R V T u x ρ c p, D.HasTwoLevels e) ∨
      ∃ D : LimitDisc 𝒯 L R V T u x ρ c p, D.IsChain A i₀ e := by
  classical
  obtain ⟨i, hi', hi''⟩ | ⟨D, hD, hpos⟩ := hB.hasOneEnd_or
  · exact absurd (hi'' ▸ (hi' i₀ ▸ hi.action_neg)) hc.not_gt
  have hpart := hdeg.sum_deg_part_le h hL₀ hL₁ D hi hA hD hpos
  have hmem := D.mem_points i₀
  obtain ⟨h1, h2⟩ | ⟨-, h1, h2⟩ := hdeg.end_or_middle h hL₀ hL₁ D hi hD hpos
  · -- the first disc is above
    have h3 : ∀ a ∈ D.points, deg (D.chord a) ≤ ∑ i : {i // D.point i = a}, deg (e i) :=
      fun a ha => by simpa using LimitDisc.deg_chord_le (N := 0) hpart (by linarith) ha
    have hc₀ : V.action (D.chord (D.point i₀)) < 0 :=
      (h.action_ne_zero _).lt_or_gt.resolve_right fun h4 => by
        obtain ⟨h5, h6⟩ := hfirst _ D.mem_target _ _ _ _ D.isDiscLimit.hasCylinderEnds.isEndDisc
          fun i => ⟨(h1 _ (Finset.orderEmbOfFin_mem _ _ _)).2 hcA,
            (hi.action_pos_of_pos D h hpos h4).2 _ (Finset.orderEmbOfFin_mem _ _ _)⟩
        rw [sum_orderEmbOfFin D.points D.chord V.action] at h6
        exact (D.isDiscLimit.sum_action_lt h D.mem_target h5).ne h6
    refine .inl ⟨D, fun a ha => ?_⟩
    by_cases ha' : a = D.point i₀
    · subst ha'
      exact .inl (hdeg.hasOneEnd_of_le h hL₀ hL₁ (hD _ ha) (hi.part D hD hL₀ hL₁)
        (forall_mem_part_iff D hA) ((h1 _ ha).2 hcA) hc₀ (h3 _ ha))
    · exact .inr ((hD a ha).exists_isFree_of_isLevelDegree h hdeg.isLevelDegree ((h1 a ha).2 hcA)
        (fun i h' => ha' (i.2.symm.trans (congrArg D.point ((hA i).1 h'))))
          (hi.action_chord_pos D hpos ha ha') (hi.action_pos_part D ha') (h3 a ha))
  · -- the first disc is in the middle
    have hA' {a : ℝ} (ha : a ∈ D.points) (ha' : a ≠ D.point i₀) : D.chord a ∉ A := fun h' =>
      ((h1 a ha).1 h').not_gt (hi.action_chord_pos D hpos ha ha')
    obtain hc₀ | hc₀ := (h.action_ne_zero (D.chord (D.point i₀))).lt_or_gt
    · refine .inl ⟨D, fun a ha => ?_⟩
      have h3 := LimitDisc.deg_chord_le (N := 1) hpart (by linarith) ha
      by_cases ha' : a = D.point i₀
      · subst ha'
        exact .inl (hdeg.hasOneEnd_of_le_add_one h hL₀ hL₁ (hD _ ha) (hi.part D hD hL₀ hL₁)
          (forall_mem_part_iff D hA) hsecond ((h1 _ ha).2 hc₀) hc₀ h3)
      · exact (hD a ha).hasOneEnd_or_isFree h hdeg.isLevelDegree.isDegree (hA' ha ha')
          (hi.action_chord_pos D hpos ha ha') (hi.action_pos_part D ha') h3
    · have hcA' : D.chord (D.point i₀) ∉ A := fun h' => ((h1 _ hmem).1 h').not_gt hc₀
      have h3 := (hdeg.sum_deg_le h hL₀ hL₁ (hD _ hmem) (hi.part D hD hL₀ hL₁)
        (forall_mem_part_iff D hA)).2 hcA' hc₀
      obtain ⟨D₁, h4, h5, h6, D₂, h7⟩ := hdeg.exists_lower h hL₀ hL₁ (hD _ hmem)
        (hi.part D hD hL₀ hL₁) (forall_mem_part_iff D hA) hcA' hc₀
        (LimitDisc.deg_chord_le (N := 1) hpart (by linarith) hmem)
      refine .inr ⟨D, fun a ha ha' => ?_, hc₀, hcA', D₁, h4, h5, h6, D₂, h7⟩
      refine ((hD a ha).hasOneEnd_or_lt h hdeg.isLevelDegree.isDegree (hA' ha ha')
        (hi.action_chord_pos D hpos ha ha') (hi.action_pos_part D ha')).resolve_right fun h8 => ?_
      have h9 := Finset.add_sum_erase D.points
        (fun a => deg (D.chord a) - ∑ i : {i // D.point i = a}, deg (e i)) hmem
      have h10 := Finset.single_le_sum (s := D.points.erase (D.point i₀))
        (f := fun a => deg (D.chord a) - ∑ i : {i // D.point i = a}, deg (e i))
        (fun a ha => sub_nonneg.2 (hpart a (Finset.mem_of_mem_erase ha)))
        (Finset.mem_erase.2 ⟨ha', ha⟩)
      have h11 : ∑ a ∈ D.points, (deg (D.chord a) - ∑ i : {i // D.point i = a}, deg (e i)) =
          ∑ a ∈ D.points, deg (D.chord a) - ∑ i, deg (e i) := by
        rw [Finset.sum_sub_distrib, ← sum_eq_sum_parts D.mem_points fun i => deg (e i)]
      linarith

end IsSidedLevelDegree

end KnotContact.Compactness
