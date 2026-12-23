/-
A level of a closed tangle given by the list of its points.
-/
import Canon.Lemmas.Kontsevich.Combinatorial.Insertion.RingBand

/-!
# A level given by a list

When a list holds exactly the points of a closed tangle at a height, with their velocities, the
word of the level, the words beside an abscissa and the places of the points are read from it.

## Main definitions

* `Kontsevich.Insertion.IsLevelList`: the list holds exactly the points at the height.

## Main results

* `Kontsevich.Insertion.IsLevelList.isLevelWord`, `IsLevelList.isStrandWord`: the words.
* `Kontsevich.Insertion.IsLevelList.ncard_left`: the place of a point.
-/

open Set TangleB

namespace Kontsevich.Insertion

variable {k : ℕ}

/-- The list `js` holds exactly the points of `T` at the height `z`, with their velocities. -/
def IsLevelList (T : TangleB 0 k) (z : ℝ) (js : List ((ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ))) : Prop :=
  ∀ j, j ∈ js ↔ j ∈ T.jets ∧ j.1.2.2 = z

variable {T : TangleB 0 k} {z : ℝ} {js : List ((ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ))}

/-- A sorted list of regular points gives the word of the level. -/
theorem IsLevelList.isLevelWord (h : IsLevelList T z js)
    (hs : js.Pairwise fun j j' => j.1.1 < j'.1.1) (hr : ∀ j ∈ js, j.2.2.2 ≠ 0) :
    T.IsLevelWord 0 T.width z (jetSigns js) :=
  ⟨T.isClearLevel_zero_width z, js, fun j => ⟨fun hj => ⟨((h j).1 hj).1, ((h j).1 hj).2,
    T.fst_mem_Ioo_of_mem_jets ((h j).1 hj).1⟩, fun hj => (h j).2 ⟨hj.1, hj.2.1⟩⟩, hs, hr, rfl⟩

/-- The points of the list inside a window give its word. -/
theorem IsLevelList.isStrandWord (h : IsLevelList T z js)
    {A : List ((ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ))} (hs : A.Pairwise fun j j' => j.1.1 < j'.1.1)
    (hr : ∀ j ∈ A, j.2.2.2 ≠ 0) {x₀ x₁ : ℝ}
    (hA : ∀ j, j ∈ A ↔ j ∈ js ∧ x₀ < j.1.1 ∧ j.1.1 < x₁) :
    T.IsStrandWord x₀ x₁ z (jetSigns A) :=
  ⟨A, fun j => ⟨fun hj => by
    obtain ⟨h1, h2⟩ := (hA j).1 hj
    exact ⟨((h j).1 h1).1, ((h j).1 h1).2, h2⟩,
    fun hj => (hA j).2 ⟨(h j).2 ⟨hj.1, hj.2.1⟩, hj.2.2⟩⟩, hs, hr, rfl⟩

/-- In a sorted list the place of a point is the number of points before it. -/
theorem IsLevelList.ncard_left (h : IsLevelList T z js)
    (hs : js.Pairwise fun j j' => j.1.1 < j'.1.1) {A B : List ((ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ))}
    {j : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)} (he : js = A ++ j :: B) :
    {q ∈ T.carrier | q.2.2 = z ∧ q.1 < j.1.1}.ncard = A.length := by
  subst he
  rw [List.pairwise_append, List.pairwise_cons] at hs
  obtain ⟨hA, ⟨hjB, -⟩, hAB⟩ := hs
  classical
  have e : T.levelJets 0 j.1.1 z = (A.toFinset : Set _) := by
    ext q
    rw [List.coe_toFinset]
    refine ⟨fun hq => ?_, fun hq => ?_⟩
    · rcases List.mem_append.1 ((h q).2 ⟨hq.1, hq.2.1⟩) with h1 | h1
      · exact h1
      rcases List.mem_cons.1 h1 with rfl | h1
      · exact absurd hq.2.2.2 (lt_irrefl _)
      · exact absurd hq.2.2.2 (lt_asymm (hjB q h1))
    · obtain ⟨h1, h2⟩ := (h q).1 (List.mem_append_left _ hq)
      exact ⟨h1, h2, (T.fst_mem_Ioo_of_mem_jets h1).1, hAB q hq j List.mem_cons_self⟩
  rw [ncard_left_eq T, e, ncard_coe_finset, List.toFinset_card_of_nodup]
  exact hA.imp fun hlt e => hlt.ne (congrArg (fun q => q.1.1) e)

/-- In a sorted list the point at a place is the one with so many points before it. -/
theorem IsLevelList.exists_split_of_ncard (h : IsLevelList T z js)
    (hs : js.Pairwise fun j j' => j.1.1 < j'.1.1) {p : ℝ × ℝ × ℝ} (hp : p ∈ T.carrier)
    (hpz : p.2.2 = z) {n : ℕ} (hn : {q ∈ T.carrier | q.2.2 = z ∧ q.1 < p.1}.ncard = n) :
    ∃ A j B, js = A ++ j :: B ∧ A.length = n ∧ j.1 = p := by
  rw [carrier_eq_image_jets] at hp
  obtain ⟨j, hj, rfl⟩ := hp
  obtain ⟨A, B, e⟩ := List.append_of_mem ((h j).2 ⟨hj, hpz⟩)
  exact ⟨A, j, B, e, (h.ncard_left hs e).symm.trans hn, rfl⟩

end Kontsevich.Insertion
