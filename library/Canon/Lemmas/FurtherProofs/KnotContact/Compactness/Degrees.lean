/-
The levels of a building, counted by the degrees of its ends.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.LimitDisc

/-!
# Degrees and levels of buildings

The cylinders have degrees, and each disc that is no cylinder has a top of larger degree than its
small ends together.  The difference of the degrees of a building is the sum of those of its discs,
so a building for which it is at most two has at most two levels.  In a cobordism the discs with the
top above and all small ends below may have the difference zero; there a building with these ends
has at most two levels if the difference is at most one.

## Main definitions

* `KnotContact.Compactness.IsDegree`: degrees that discs raise.
* `KnotContact.Compactness.IsLevelDegree`: the same for cobordisms.

## Main results

* `KnotContact.Compactness.IsBuilding.exists_hasTwoLevels`,
  `KnotContact.Compactness.IsBuilding.exists_hasTwoLevels_of_isLevelDegree`: at most two levels.
-/

noncomputable section

namespace KnotContact.Compactness

variable {ι : Type*} {𝒯 : Set Target} {L : Set Phase} {R : ℝ} {V : Cylinders ι} {deg : ι → ℤ}
  {P A : Set ι}

/-- Each disc with positive ends that is no cylinder and has its top in `P` has its small ends in
`P`, too, with degrees that add up to less than the degree of the top. -/
def IsDegree (𝒯 : Set Target) (L : Set Phase) (R : ℝ) (V : Cylinders ι) (deg : ι → ℤ) (P : Set ι) :
    Prop :=
  ∀ T ∈ 𝒯, ∀ (Z : Finset ℝ) (c : ι) (e : ℝ → ι) (w : ℂ → Phase),
    HasCylinderEnds T L R V Z c e w → 0 < V.action c → (∀ a ∈ Z, 0 < V.action (e a)) →
      (Z.card = 1 → ∑ a ∈ Z, V.action (e a) < V.action c) → c ∈ P →
        (∀ a ∈ Z, e a ∈ P) ∧ ∑ a ∈ Z, deg (e a) < deg c

/-- Each disc with positive ends that is no cylinder has all ends in `A` or all off `A`, and then
the degrees of the small ends add up to less than the degree of the top; or only its top is in `A`,
and the degrees of the small ends add up to at most the degree of the top. -/
def IsLevelDegree (𝒯 : Set Target) (L : Set Phase) (R : ℝ) (V : Cylinders ι) (deg : ι → ℤ)
    (A : Set ι) : Prop :=
  ∀ T ∈ 𝒯, ∀ (Z : Finset ℝ) (c : ι) (e : ℝ → ι) (w : ℂ → Phase),
    HasCylinderEnds T L R V Z c e w → 0 < V.action c → (∀ a ∈ Z, 0 < V.action (e a)) →
      (Z.card = 1 → ∑ a ∈ Z, V.action (e a) < V.action c) →
        (∀ a ∈ Z, e a ∈ A ↔ c ∈ A) ∧ ∑ a ∈ Z, deg (e a) < deg c ∨
          c ∈ A ∧ (∀ a ∈ Z, e a ∉ A) ∧ ∑ a ∈ Z, deg (e a) ≤ deg c

/-- Off `A` all discs are of one kind. -/
theorem IsLevelDegree.isDegree (h : IsLevelDegree 𝒯 L R V deg A) :
    IsDegree 𝒯 L R V deg Aᶜ := fun T hT Z c e w hw hc he hne hcA =>
  (h T hT Z c e w hw hc he hne).elim (fun h1 => ⟨fun a ha => (h1.1 a ha).not.2 hcA, h1.2⟩)
    fun h1 => absurd h1.1 hcA

/-- A sum with one term. -/
theorem sum_eq_of_forall_eq {κ M : Type*} [Fintype κ] [AddCommMonoid M] {g : κ → M} {i : κ} {m : M}
    (hi : ∀ j, j = i) (hm : g i = m) : ∑ j, g j = m := by
  have := Subsingleton.intro fun j k : κ => (hi j).trans (hi k).symm
  rw [Fintype.sum_subsingleton g i, hm]

open Classical in
/-- The small ends, sorted by the punctures of the limit disc. -/
theorem sum_eq_sum_parts {κ M : Type*} [Fintype κ] [AddCommMonoid M] {f : κ → ℝ} {Z : Finset ℝ}
    (hf : ∀ i, f i ∈ Z) (g : κ → M) : ∑ i, g i = ∑ a ∈ Z, ∑ i : {i // f i = a}, g i := by
  rw [← Finset.sum_fiberwise_of_maps_to fun i _ => hf i]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_subtype _ (by simp) g

variable {κ : Type} {T : ℕ → Target} {u : ℕ → ℂ → Phase} {x ρ : ℕ → ℝ} {c : ι} {p r : ℕ → κ → ℝ}
  {e : κ → ι} [hκ : Fintype κ]

open Classical in
/-- If the degrees of the limit disc differ little from those of the small ends, this is so at each
puncture. -/
theorem LimitDisc.deg_chord_le {D : LimitDisc 𝒯 L R V T u x ρ c p} {N : ℤ}
    (hD : ∀ a ∈ D.points, ∑ i : {i // D.point i = a}, deg (e i) ≤ deg (D.chord a))
    (hN : ∑ a ∈ D.points, deg (D.chord a) ≤ ∑ i, deg (e i) + N) {a : ℝ} (ha : a ∈ D.points) :
    deg (D.chord a) ≤ ∑ i : {i // D.point i = a}, deg (e i) + N := by
  have := Finset.single_le_sum
    (f := fun a => deg (D.chord a) - ∑ i : {i // D.point i = a}, deg (e i))
    (fun a ha => sub_nonneg.2 (hD a ha)) ha
  rw [Finset.sum_sub_distrib, ← sum_eq_sum_parts D.mem_points fun i => deg (e i)] at this
  linarith

namespace IsBuilding

variable (h : IsSetting 𝒯 L R V)

include h

open Classical in
/-- A cluster that converges to a building has one small end, with the cylinder of the large one, or
a top of larger degree than its small ends together. -/
theorem hasOneEnd_or_lt (hdeg : IsDegree 𝒯 L R V deg P) (hB : IsBuilding 𝒯 L R V T u x ρ c p r e)
    (hP : c ∈ P) (hc : 0 < V.action c) (he : ∀ i, 0 < V.action (e i)) :
    (∃ i, (∀ j, j = i) ∧ e i = c) ∨ ∑ i, deg (e i) < deg c := by
  revert hκ hP hc he
  induction hB with
  | cylinder _ i eq end_eq near => exact fun _ _ _ => .inl ⟨i, eq, end_eq⟩
  | @disc κ _ _ _ _ c p r e _ y σ s t T' mem Z e' w hlim f hf hpos hends ih =>
    intro _ hP hc he
    replace hpos := fun a ha => (hpos a ha).resolve_right fun ⟨i, _, hi⟩ => (he i).not_gt hi
    obtain ⟨h1, h2⟩ := hdeg T' mem Z _ e' w hlim.hasCylinderEnds hc hpos
      (hlim.sum_action_lt h mem) hP
    refine .inr (lt_of_le_of_lt ?_ h2)
    rw [sum_eq_sum_parts hf]
    refine Finset.sum_le_sum fun a ha => ?_
    obtain ⟨i, hi, hi'⟩ | h3 := ih a ha (h1 a ha) (hpos a ha) fun i => he i
    · exact (sum_eq_of_forall_eq hi (congrArg deg hi')).le
    · exact h3.le

theorem sum_deg_le (hdeg : IsDegree 𝒯 L R V deg P) (hB : IsBuilding 𝒯 L R V T u x ρ c p r e)
    (hP : c ∈ P) (hc : 0 < V.action c) (he : ∀ i, 0 < V.action (e i)) :
    ∑ i, deg (e i) ≤ deg c :=
  (hB.hasOneEnd_or_lt h hdeg hP hc he).elim
    (fun ⟨_, hi, hi'⟩ => (sum_eq_of_forall_eq hi (congrArg deg hi')).le) le_of_lt

open Classical in
/-- If the degrees differ by at most one, there is one small end, with the cylinder of the large
one, or a limit disc with free punctures. -/
theorem hasOneEnd_or_isFree (hdeg : IsDegree 𝒯 L R V deg P)
    (hB : IsBuilding 𝒯 L R V T u x ρ c p r e) (hP : c ∈ P) (hc : 0 < V.action c)
    (he : ∀ i, 0 < V.action (e i)) (hN : deg c ≤ ∑ i, deg (e i) + 1) :
    (∃ i, (∀ j, j = i) ∧ e i = c) ∨
      ∃ D : LimitDisc 𝒯 L R V T u x ρ c p, ∀ a ∈ D.points, D.IsFree e a := by
  refine hB.hasOneEnd_or.imp_right fun ⟨D, hD, hpos⟩ => ⟨D, fun a ha => ?_⟩
  replace hpos := fun a ha => (hpos a ha).resolve_right fun ⟨i, _, hi⟩ => (he i).not_gt hi
  obtain ⟨h1, h2⟩ := hdeg _ D.mem_target _ _ _ _ D.isDiscLimit.hasCylinderEnds hc hpos
    (D.isDiscLimit.sum_action_lt h D.mem_target) hP
  refine ((hD a ha).hasOneEnd_or_lt h hdeg (h1 a ha) (hpos a ha) fun i => he i).resolve_right
    fun h3 => ?_
  have := LimitDisc.deg_chord_le (N := 0) (fun a ha =>
    (hD a ha).sum_deg_le h hdeg (h1 a ha) (hpos a ha) fun i => he i) (by linarith) ha
  linarith

open Classical in
/-- **Two levels.**  If the degrees differ by at most two, the building has at most two levels. -/
theorem exists_hasTwoLevels (hdeg : IsDegree 𝒯 L R V deg P)
    (hB : IsBuilding 𝒯 L R V T u x ρ c p r e) (hP : c ∈ P) (hc : 0 < V.action c)
    (he : ∀ i, 0 < V.action (e i)) (hne : ∀ i, (∀ j, j = i) → e i ≠ c)
    (hN : deg c ≤ ∑ i, deg (e i) + 2) :
    ∃ D : LimitDisc 𝒯 L R V T u x ρ c p, D.HasTwoLevels e := by
  obtain ⟨i, hi, hi'⟩ | ⟨D, hD, hpos⟩ := hB.hasOneEnd_or
  · exact absurd hi' (hne i hi)
  replace hpos := fun a ha => (hpos a ha).resolve_right fun ⟨i, _, hi⟩ => (he i).not_gt hi
  obtain ⟨h1, h2⟩ := hdeg _ D.mem_target _ _ _ _ D.isDiscLimit.hasCylinderEnds hc hpos
    (D.isDiscLimit.sum_action_lt h D.mem_target) hP
  refine ⟨D, fun a ha => (hD a ha).hasOneEnd_or_isFree h hdeg (h1 a ha) (hpos a ha)
    (fun i => he i) ?_⟩
  exact LimitDisc.deg_chord_le (fun a ha =>
    (hD a ha).sum_deg_le h hdeg (h1 a ha) (hpos a ha) fun i => he i) (by linarith) ha

variable (hdeg : IsLevelDegree 𝒯 L R V deg A)

include hdeg

open Classical in
/-- A cluster of a cobordism with the top above and the small ends below. -/
theorem sum_deg_le_of_isLevelDegree (hB : IsBuilding 𝒯 L R V T u x ρ c p r e) (hcA : c ∈ A)
    (heA : ∀ i, e i ∉ A) (hc : 0 < V.action c) (he : ∀ i, 0 < V.action (e i)) :
    ∑ i, deg (e i) ≤ deg c := by
  revert hκ hcA heA hc he
  induction hB with
  | cylinder _ i eq end_eq near => exact fun hcA heA => absurd (end_eq ▸ hcA) (heA i)
  | @disc κ _ _ _ _ c p r e _ y σ s t T' mem Z e' w hlim f hf hpos hends ih =>
    intro _ hcA heA hc he
    replace hpos := fun a ha => (hpos a ha).resolve_right fun ⟨i, _, hi⟩ => (he i).not_gt hi
    rw [sum_eq_sum_parts hf]
    obtain ⟨h1, h2⟩ | ⟨-, h1, h2⟩ := hdeg T' mem Z _ e' w hlim.hasCylinderEnds hc hpos
      (hlim.sum_action_lt h mem)
    · exact (Finset.sum_le_sum fun a ha => ih a ha ((h1 a ha).2 hcA) (fun i => heA i)
        (hpos a ha) fun i => he i).trans h2.le
    · exact (Finset.sum_le_sum fun a ha => (hends a ha).sum_deg_le h hdeg.isDegree (h1 a ha)
        (hpos a ha) fun i => he i).trans h2

open Classical in
/-- If the degrees of a cluster of a cobordism with the top above and the small ends below are
equal, it has a limit disc with free punctures. -/
theorem exists_isFree_of_isLevelDegree (hB : IsBuilding 𝒯 L R V T u x ρ c p r e) (hcA : c ∈ A)
    (heA : ∀ i, e i ∉ A) (hc : 0 < V.action c) (he : ∀ i, 0 < V.action (e i))
    (hN : deg c ≤ ∑ i, deg (e i)) :
    ∃ D : LimitDisc 𝒯 L R V T u x ρ c p, ∀ a ∈ D.points, D.IsFree e a := by
  obtain ⟨i, hi, hi'⟩ | ⟨D, hD, hpos⟩ := hB.hasOneEnd_or
  · exact absurd (hi' ▸ hcA) (heA i)
  replace hpos := fun a ha => (hpos a ha).resolve_right fun ⟨i, _, hi⟩ => (he i).not_gt hi
  refine ⟨D, fun a ha => ?_⟩
  obtain ⟨h1, h2⟩ | ⟨-, h1, h2⟩ := hdeg _ D.mem_target _ _ _ _ D.isDiscLimit.hasCylinderEnds hc
    hpos (D.isDiscLimit.sum_action_lt h D.mem_target)
  · rw [sum_eq_sum_parts D.mem_points] at hN
    exact absurd (hN.trans (Finset.sum_le_sum fun a ha => (hD a ha).sum_deg_le_of_isLevelDegree h
      hdeg ((h1 a ha).2 hcA) (fun i => heA i) (hpos a ha) fun i => he i)) h2.not_ge
  · refine ((hD a ha).hasOneEnd_or_lt h hdeg.isDegree (h1 a ha) (hpos a ha)
      fun i => he i).resolve_right fun h3 => ?_
    have := LimitDisc.deg_chord_le (N := 0) (fun a ha =>
      (hD a ha).sum_deg_le h hdeg.isDegree (h1 a ha) (hpos a ha) fun i => he i) (by linarith) ha
    linarith

open Classical in
/-- **Two levels in a cobordism.**  If the degrees of a cluster of a cobordism with the top above
and the small ends below differ by at most one, the building has at most two levels. -/
theorem exists_hasTwoLevels_of_isLevelDegree (hB : IsBuilding 𝒯 L R V T u x ρ c p r e)
    (hcA : c ∈ A) (heA : ∀ i, e i ∉ A) (hc : 0 < V.action c) (he : ∀ i, 0 < V.action (e i))
    (hN : deg c ≤ ∑ i, deg (e i) + 1) :
    ∃ D : LimitDisc 𝒯 L R V T u x ρ c p, D.HasTwoLevels e := by
  obtain ⟨i, hi, hi'⟩ | ⟨D, hD, hpos⟩ := hB.hasOneEnd_or
  · exact absurd (hi' ▸ hcA) (heA i)
  replace hpos := fun a ha => (hpos a ha).resolve_right fun ⟨i, _, hi⟩ => (he i).not_gt hi
  refine ⟨D, fun a ha => ?_⟩
  obtain ⟨h1, h2⟩ | ⟨-, h1, h2⟩ := hdeg _ D.mem_target _ _ _ _ D.isDiscLimit.hasCylinderEnds hc
    hpos (D.isDiscLimit.sum_action_lt h D.mem_target)
  · have := LimitDisc.deg_chord_le (N := 0) (fun a ha => (hD a ha).sum_deg_le_of_isLevelDegree h
      hdeg ((h1 a ha).2 hcA) (fun i => heA i) (hpos a ha) fun i => he i) (by linarith) ha
    exact .inr ((hD a ha).exists_isFree_of_isLevelDegree h hdeg ((h1 a ha).2 hcA) (fun i => heA i)
      (hpos a ha) (fun i => he i) (by linarith))
  · exact (hD a ha).hasOneEnd_or_isFree h hdeg.isDegree (h1 a ha) (hpos a ha) (fun i => he i) <|
      LimitDisc.deg_chord_le (fun a ha =>
        (hD a ha).sum_deg_le h hdeg.isDegree (h1 a ha) (hpos a ha) fun i => he i) (by linarith) ha

end IsBuilding

end KnotContact.Compactness
