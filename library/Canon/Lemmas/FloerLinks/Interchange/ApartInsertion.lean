/-
Insertions into the exterior of one disc, numbered for a second disc apart from it.
-/
import Canon.Lemmas.FoamCategories.Lasagna.Insertion
import Canon.Lemmas.FloerLinks.MoveStep.RimDrawing

/-!
# Insertions seen from a disc apart

Let two diagrams be the same outside a disc `W` with their crossings renumbered and have one
tangle in a disc `U` apart from it.  A diagram like the first outside `U` and one like the second
outside `U` with the same tangle in `U` are then the same outside `W` with their crossings
renumbered, and have in `W` the tangles of the two.

## Main results

* `FloerLinks.Interchange.exists_renumber_sameInside`: crossings inside are put in a given
  order.
* `FloerLinks.Interchange.exists_apartInsertion`: the second diagram and the numberings.
-/

noncomputable section

open Set GlFoam FoamCat
open FloerLinks.MoveStep (crossingEnds crossingEnds_injective exists_agreeOutside_renumber)

namespace FloerLinks.Interchange

variable {A B D D' E E₂ X Y : DrawnDiagram} {U W : Set (ℝ × ℝ)} {m m' m₁ m₂ n n' : ℕ}

/-! ### Segments and crossings known by their ends -/

/-- Being in a disc depends only on the ends. -/
theorem inDisc_congr {e : Fin D.numEdges} {e' : Fin D'.numEdges} (ht : D.tail e = D'.tail e')
    (hh : D.head e = D'.head e') : InDisc D U e ↔ InDisc D' U e' := by
  rw [InDisc, InDisc, ht, hh]

/-- A crossing of a diagram that fits a disc is numbered last if and only if it is in the disc. -/
theorem le_iff_inDisc (hU : Convex ℝ U) (hint : (interior U).Nonempty) (hD : FitsDisc D U m)
    (c : Fin D.numCrossings) :
    (m ≤ (c : ℕ) ↔ InDisc D U (D.overEdge c)) ∧ (m ≤ (c : ℕ) ↔ InDisc D U (D.underEdge c)) :=
  ⟨⟨fun h => (hD.2.2.2 c h).1,
      fun h => not_lt.1 fun hc => (not_inDisc_of_outer hU hint hD hc).1 h⟩,
    ⟨fun h => (hD.2.2.2 c h).2,
      fun h => not_lt.1 fun hc => (not_inDisc_of_outer hU hint hD hc).2 h⟩⟩

/-- Crossings with the same ends have the same corners. -/
theorem corners_congr {c : Fin D.numCrossings} {c' : Fin D'.numCrossings}
    (h : crossingEnds D c = crossingEnds D' c') : corners D c = corners D' c' := by
  simp only [crossingEnds, Prod.mk.injEq] at h
  simp only [corners, h.1, h.2.1, h.2.2.1, h.2.2.2]

/-- Crossings with the same ends are in a disc alike. -/
theorem inDisc_crossing_congr {c : Fin D.numCrossings} {c' : Fin D'.numCrossings}
    (h : crossingEnds D c = crossingEnds D' c') :
    (InDisc D U (D.overEdge c) ↔ InDisc D' U (D'.overEdge c')) ∧
      (InDisc D U (D.underEdge c) ↔ InDisc D' U (D'.underEdge c')) := by
  simp only [crossingEnds, Prod.mk.injEq] at h
  exact ⟨inDisc_congr h.1 h.2.1, inDisc_congr h.2.2.1 h.2.2.2⟩

/-- A crossing outside is in each diagram that agrees outside. -/
theorem exists_outer_twin (h : AgreeOutside D D' U m) {c : Fin D.numCrossings}
    (hc : (c : ℕ) < m) :
    ∃ c' : Fin D'.numCrossings, (c' : ℕ) < m ∧ crossingEnds D' c' = crossingEnds D c := by
  obtain ⟨-, -, -, -, -, -, hf', -, hx⟩ := h
  obtain ⟨h₁, h₂, h₃, h₄⟩ := hx c ⟨c, hc.trans_le hf'.1⟩ rfl hc
  exact ⟨⟨c, hc.trans_le hf'.1⟩, hc, by simp only [crossingEnds, h₁, h₂, h₃, h₄]⟩

/-- A crossing inside is in each diagram that agrees inside. -/
theorem exists_inner_twin (h : SameInside D D' U m m') {c : Fin D.numCrossings}
    (hc : m ≤ (c : ℕ)) :
    ∃ c' : Fin D'.numCrossings, m' ≤ (c' : ℕ) ∧ crossingEnds D' c' = crossingEnds D c := by
  obtain ⟨c', hc', -, h₁, h₂, h₃, h₄⟩ := exists_crossing_of_sameInside h hc
  exact ⟨c', hc', by simp only [crossingEnds, h₁, h₂, h₃, h₄]⟩

/-- A segment in one disc is not in a disc apart. -/
theorem not_inDisc_of_disjoint (hUW : Disjoint U W) {e : Fin D.numEdges} (he : InDisc D U e) :
    ¬InDisc D W e := fun h => Set.disjoint_left.1 hUW he.1 h.1

/-! ### The order inside a disc -/

/-- Diagrams with corresponding crossings numbered last have as many of them. -/
theorem numCrossings_le_of_corresponding (hX : n ≤ X.numCrossings)
    (h : ∀ c : Fin X.numCrossings, n ≤ (c : ℕ) →
      ∃ a : Fin A.numCrossings, n' ≤ (a : ℕ) ∧ crossingEnds A a = crossingEnds X c) :
    X.numCrossings + n' ≤ A.numCrossings + n ∨ X.numCrossings = n := by
  have hc : ∀ i : Fin (X.numCrossings - n), n + (i : ℕ) < X.numCrossings := fun i => by
    have := i.2
    omega
  choose a ha hae using fun i : Fin (X.numCrossings - n) =>
    h ⟨n + i, hc i⟩ (Nat.le_add_right _ _)
  let f : Fin (X.numCrossings - n) → Fin (A.numCrossings - n') := fun i =>
    ⟨(a i : ℕ) - n', by
      have := (a i).2
      have := ha i
      omega⟩
  have hinj : Function.Injective f := fun i j hij => by
    have e : a i = a j := Fin.ext <| by
      have := congrArg Fin.val hij
      have := ha i
      have := ha j
      simp only [f] at *
      omega
    have := congrArg Fin.val (crossingEnds_injective X ((hae i).symm.trans (e ▸ hae j)))
    exact Fin.ext (Nat.add_left_cancel this)
  have := Fintype.card_le_of_injective f hinj
  simp only [Fintype.card_fin] at this
  omega

/-- **Crossings inside may be put in the order of a diagram with the same tangle there.** -/
theorem exists_renumber_sameInside (hX : n ≤ X.numCrossings) (hA : n' ≤ A.numCrossings)
    (hseg : {x | ∃ e, InDisc A W e ∧ x = (A.tail e, A.head e)} =
      {x | ∃ e, InDisc X W e ∧ x = (X.tail e, X.head e)})
    (hXA : ∀ c : Fin X.numCrossings, n ≤ (c : ℕ) →
      ∃ a : Fin A.numCrossings, n' ≤ (a : ℕ) ∧ crossingEnds A a = crossingEnds X c)
    (hAX : ∀ a : Fin A.numCrossings, n' ≤ (a : ℕ) →
      ∃ c : Fin X.numCrossings, n ≤ (c : ℕ) ∧ crossingEnds X c = crossingEnds A a) :
    ∃ π : Equiv.Perm (Fin X.numCrossings), (∀ c : Fin _, (c : ℕ) < n → π c = c) ∧
      (∀ c : Fin _, n ≤ (c : ℕ) → n ≤ (π.symm c : ℕ)) ∧ SameInside A (renumber X π) W n' n := by
  classical
  have hcount : A.numCrossings + n = X.numCrossings + n' := by
    have := numCrossings_le_of_corresponding hX hXA
    have := numCrossings_le_of_corresponding hA hAX
    omega
  have hlt : ∀ j : Fin X.numCrossings, n ≤ (j : ℕ) →
      n' + ((j : ℕ) - n) < A.numCrossings := fun j hj => by
    have := j.2
    omega
  choose g hg hge using fun (j : Fin X.numCrossings) (hj : n ≤ (j : ℕ)) =>
    hAX ⟨_, hlt j hj⟩ (Nat.le_add_right _ _)
  let f : Fin X.numCrossings → Fin X.numCrossings := fun j =>
    if hj : n ≤ (j : ℕ) then g j hj else j
  have hfn : ∀ j : Fin X.numCrossings, n ≤ (j : ℕ) → n ≤ (f j : ℕ) := fun j hj => by
    simp only [f, dif_pos hj]
    exact hg j hj
  have hinj : Function.Injective f := fun i j hij => by
    by_cases hi : n ≤ (i : ℕ) <;> by_cases hj : n ≤ (j : ℕ) <;>
      simp only [f, dif_pos, dif_neg, hi, hj, not_false_iff] at hij
    · have := congrArg Fin.val (crossingEnds_injective A
        ((hge i hi).symm.trans ((congrArg (crossingEnds X) hij).trans (hge j hj))))
      simp only at this
      exact Fin.ext (by omega)
    · exact absurd (hij ▸ hg i hi) hj
    · exact absurd (hij.symm ▸ hg j hj) hi
    · exact hij
  let π := (Equiv.ofBijective f (Finite.injective_iff_bijective.1 hinj)).symm
  have hsymm : ∀ j, π.symm j = f j := fun j => rfl
  refine ⟨π, fun c hc => ?_, fun c hc => (hsymm c).symm ▸ hfn c hc, hseg, hcount, ?_⟩
  · rw [← Equiv.eq_symm_apply, hsymm]
    simp only [f, dif_neg (not_le.2 hc)]
  · intro a c ha hac
    have hc : n ≤ (c : ℕ) := by omega
    have he : a = ⟨_, hlt c hc⟩ := Fin.ext <| by
      simp only
      omega
    have h : crossingEnds A a = crossingEnds X (π.symm c) := by
      rw [hsymm, he]
      simp only [f, dif_pos hc]
      exact (hge c hc).symm
    simp only [crossingEnds, Prod.mk.injEq] at h
    exact h

/-- Diagrams renumbered only inside a disc still agree outside it. -/
theorem agreeOutside_renumber_inner (h : AgreeOutside X Y W n)
    {π : Equiv.Perm (Fin X.numCrossings)} {π' : Equiv.Perm (Fin Y.numCrossings)}
    (hπ : ∀ c : Fin _, (c : ℕ) < n → π c = c) (hπ' : ∀ c : Fin _, (c : ℕ) < n → π' c = c)
    (hin : ∀ c : Fin _, n ≤ (c : ℕ) → n ≤ (π.symm c : ℕ))
    (hin' : ∀ c : Fin _, n ≤ (c : ℕ) → n ≤ (π'.symm c : ℕ)) :
    AgreeOutside (renumber X π) (renumber Y π') W n := by
  obtain ⟨hW, hWc, hWi, hu, hu', hf, hf', hout, hx⟩ := h
  have hfix : ∀ c : Fin X.numCrossings, (c : ℕ) < n → π.symm c = c := fun c hc =>
    π.symm_apply_eq.2 (hπ c hc).symm
  have hfix' : ∀ c : Fin Y.numCrossings, (c : ℕ) < n → π'.symm c = c := fun c hc =>
    π'.symm_apply_eq.2 (hπ' c hc).symm
  refine ⟨hW, hWc, hWi, hu, hu', ⟨hf.1, hf.2.1, fun c hc => ?_,
    fun c hc => hf.2.2.2 _ (hin c hc)⟩, ⟨hf'.1, hf'.2.1, fun c hc => ?_,
    fun c hc => hf'.2.2.2 _ (hin' c hc)⟩, hout, fun c c' he hc => ?_⟩
  · have := hf.2.2.1 c hc
    simp only [corners, hfix c hc] at this ⊢
    exact this
  · have := hf'.2.2.1 c hc
    simp only [corners, hfix' c hc] at this ⊢
    exact this
  · have := hx c c' he hc
    simp only [hfix c hc, hfix' c' (he ▸ hc)]
    exact this

/-! ### One of the two new diagrams -/

section One

variable {σ : Equiv.Perm (Fin A.numCrossings)}
  (hUW : Disjoint U W) (hEA : AgreeOutside E A U m₁) (hW : StrictConvex ℝ W)
  (hWi : (interior W).Nonempty) (hA : FitsDisc (renumber A σ) W n)
include hUW hEA

/-- In a disc apart the diagrams have the same segments. -/
theorem innerSegments_apart :
    {x | ∃ e, InDisc A W e ∧ x = (A.tail e, A.head e)} =
      {x | ∃ e, InDisc E W e ∧ x = (E.tail e, E.head e)} := by
  have key : ∀ {D D' : DrawnDiagram}, AgreeOutside D D' U m₁ →
      {x | ∃ e, InDisc D W e ∧ x = (D.tail e, D.head e)} ⊆
        {x | ∃ e, InDisc D' W e ∧ x = (D'.tail e, D'.head e)} := by
    rintro D D' h x ⟨e, he, rfl⟩
    obtain ⟨e', -, ht, hh⟩ := h.exists_not_inDisc (e := e) fun hin =>
      not_inDisc_of_disjoint hUW hin he
    exact ⟨e', (inDisc_congr ht hh).1 he, by rw [ht, hh]⟩
  exact Subset.antisymm (key hEA.symm) (key hEA)

include hA in
/-- The segments meet the disc apart as those of the renumbered diagram do. -/
theorem inDisc_or_disjoint_apart (e : Fin E.numEdges) :
    InDisc E W e ∨ segment ℝ (E.tail e) (E.head e) ∩ interior W = ∅ := by
  by_cases he : InDisc E U e
  · exact .inr (eq_empty_iff_forall_notMem.2 fun z hz => Set.disjoint_left.1 hUW
      (hEA.1.convex.segment_subset he.1 he.2 hz.1) (interior_subset hz.2))
  · obtain ⟨e', -, ht, hh⟩ := hEA.exists_not_inDisc he
    rw [inDisc_congr ht hh, ht, hh]
    exact hA.2.1 e'

omit hUW in
/-- A crossing outside both discs or in the second is in the first diagram. -/
theorem exists_twin_of_not_inDisc {c : Fin E.numCrossings} (hc : ¬InDisc E U (E.overEdge c)) :
    ∃ a : Fin A.numCrossings, (a : ℕ) < m₁ ∧ crossingEnds A a = crossingEnds E c :=
  exists_outer_twin hEA <| not_le.1
    fun h => hc (hEA.2.2.2.2.2.1.2.2.2 c h).1

include hW hWi hA in
/-- The two segments of a crossing are in the disc apart together. -/
theorem inDisc_apart_iff (c : Fin E.numCrossings) :
    InDisc E W (E.overEdge c) ↔ InDisc E W (E.underEdge c) := by
  by_cases hc : InDisc E U (E.overEdge c)
  · have hu := (le_iff_inDisc hEA.1.convex hEA.2.2.1 hEA.2.2.2.2.2.1 c)
    exact iff_of_false (not_inDisc_of_disjoint hUW hc)
      (not_inDisc_of_disjoint hUW (hu.2.1 (hu.1.2 hc)))
  · obtain ⟨a, -, ha⟩ := exists_twin_of_not_inDisc hEA hc
    obtain ⟨ho, hu⟩ := inDisc_crossing_congr (U := W) ha
    rw [← ho, ← hu]
    have h := (le_iff_inDisc hW.convex hWi hA (σ a)).1.symm.trans
      (le_iff_inDisc hW.convex hWi hA (σ a)).2
    simp only [Equiv.symm_apply_apply] at h
    exact h

include hA in
/-- A crossing outside the disc apart has its quadrilateral outside. -/
theorem convexHull_corners_apart {c : Fin E.numCrossings} (hc : ¬InDisc E W (E.overEdge c)) :
    convexHull ℝ (corners E c) ∩ interior W = ∅ := by
  by_cases hU : InDisc E U (E.overEdge c)
  · have h := (le_iff_inDisc hEA.1.convex hEA.2.2.1 hEA.2.2.2.2.2.1 c)
    have hu := h.2.1 (h.1.2 hU)
    refine eq_empty_iff_forall_notMem.2 fun z hz => Set.disjoint_left.1 hUW
      (convexHull_min ?_ hEA.1.convex hz.1) (interior_subset hz.2)
    rintro z (rfl | rfl | rfl | rfl)
    exacts [hU.1, hU.2, hu.1, hu.2]
  · obtain ⟨a, -, ha⟩ := exists_twin_of_not_inDisc hEA hU
    rw [← inDisc_crossing_congr ha |>.1] at hc
    rw [← corners_congr ha]
    have hlt : ((σ a : Fin A.numCrossings) : ℕ) < n := not_le.1 fun hle => hc <| by
      have h := (hA.2.2.2 (σ a) hle).1
      simp only [Equiv.symm_apply_apply] at h
      exact h
    simpa [corners] using hA.2.2.1 (σ a) hlt

include hW hWi hA in
/-- The crossings in the disc apart are those of the renumbered diagram. -/
theorem exists_renumber_apart {σ₀ : Equiv.Perm (Fin E.numCrossings)} {k : ℕ}
    (hk : k ≤ E.numCrossings)
    (hσ₀ : ∀ c, k ≤ (σ₀ c : ℕ) ↔ InDisc E W (E.overEdge c)) :
    ∃ π : Equiv.Perm (Fin E.numCrossings), (∀ c : Fin _, (c : ℕ) < k → π c = c) ∧
      (∀ c : Fin _, k ≤ (c : ℕ) → k ≤ (π.symm c : ℕ)) ∧
        SameInside (renumber A σ) (renumber (renumber E σ₀) π) W n k := by
  refine exists_renumber_sameInside (X := renumber E σ₀) (A := renumber A σ) hk hA.1
    (innerSegments_apart (W := W) (A := A) (E := E) hUW hEA :) (fun j hj => ?_) fun j hj => ?_
  · have hin : InDisc E W (E.overEdge (σ₀.symm j)) := by
      rw [← hσ₀, Equiv.apply_symm_apply]
      exact hj
    obtain ⟨a, -, ha⟩ := exists_twin_of_not_inDisc hEA
      fun h => not_inDisc_of_disjoint hUW h hin
    refine ⟨σ a, ((le_iff_inDisc hW.convex hWi hA (σ a)).1).2 ?_, ?_⟩
    · simp only [Equiv.symm_apply_apply]
      exact (inDisc_crossing_congr ha).1.2 hin
    · simpa [crossingEnds] using ha
  · have hin : InDisc A W (A.overEdge (σ.symm j)) := (hA.2.2.2 j hj).1
    obtain ⟨c, -, hc⟩ := exists_twin_of_not_inDisc hEA.symm
      fun h => not_inDisc_of_disjoint hUW h hin
    refine ⟨σ₀ c, (hσ₀ c).2 ((inDisc_crossing_congr hc).1.2 hin), ?_⟩
    simpa [crossingEnds] using hc

end One

/-! ### Both -/

section Both

variable {σ : Equiv.Perm (Fin A.numCrossings)} {τ : Equiv.Perm (Fin B.numCrossings)}
  (hUW : Disjoint U W) (hEA : AgreeOutside E A U m₁) (hE₂B : AgreeOutside E₂ B U m₂)
  (hEE₂ : SameInside E E₂ U m₁ m₂) (hAB : SameInside A B U m₁ m₂)
  (hWAB : AgreeOutside (renumber A σ) (renumber B τ) W n)
include hUW hEA hE₂B hEE₂ hAB hWAB

/-- The segments that are not in the disc apart are in the second diagram too. -/
theorem outerSegments_apart_subset :
    {x | ∃ e, ¬InDisc E W e ∧ x = (E.tail e, E.head e)} ⊆
      {x | ∃ e, ¬InDisc E₂ W e ∧ x = (E₂.tail e, E₂.head e)} := by
  rintro x ⟨e, he, rfl⟩
  by_cases hU : InDisc E U e
  · obtain ⟨e', he', ht, hh⟩ := exists_inDisc_of_sameInside hEE₂ hU
    exact ⟨e', not_inDisc_of_disjoint hUW he', by rw [ht, hh]⟩
  obtain ⟨a, ha, ht, hh⟩ := hEA.exists_not_inDisc hU
  obtain ⟨b, hb, ht', hh'⟩ := hWAB.exists_not_inDisc (e := a) (mt (inDisc_congr ht hh).2 he)
  have hbU : ¬InDisc B U b := fun h => by
    obtain ⟨a', ha', ht'', -⟩ := exists_inDisc_of_sameInside (sameInside_symm hAB) h
    exact ha (A.tail_injective (ht''.symm.trans ht'.symm) ▸ ha')
  obtain ⟨e', -, ht₂, hh₂⟩ := hE₂B.symm.exists_not_inDisc hbU
  have htt : E.tail e = E₂.tail e' := ht.trans (ht'.trans ht₂)
  have hhh : E.head e = E₂.head e' := hh.trans (hh'.trans hh₂)
  exact ⟨e', mt (inDisc_congr htt hhh).2 he, by rw [htt, hhh]⟩

omit hUW hAB in
/-- The crossings that are not in the disc apart are in the second diagram too. -/
theorem exists_crossing_apart {c : Fin E.numCrossings} (hc : ¬InDisc E W (E.overEdge c)) :
    ∃ c' : Fin E₂.numCrossings, ¬InDisc E₂ W (E₂.overEdge c') ∧
      crossingEnds E₂ c' = crossingEnds E c := by
  suffices h : ∃ c' : Fin E₂.numCrossings, crossingEnds E₂ c' = crossingEnds E c by
    obtain ⟨c', h⟩ := h
    exact ⟨c', mt (inDisc_crossing_congr h).1.1 hc, h⟩
  by_cases hU : InDisc E U (E.overEdge c)
  · obtain ⟨c', -, h⟩ := exists_inner_twin hEE₂
      ((le_iff_inDisc hEA.1.convex hEA.2.2.1 hEA.2.2.2.2.2.1 c).1.2 hU)
    exact ⟨c', h⟩
  obtain ⟨a, ham, ha⟩ := exists_twin_of_not_inDisc hEA hU
  obtain ⟨hW, -, hWi, -, -, hfA, -⟩ := id hWAB
  have hlt : ((σ a : Fin A.numCrossings) : ℕ) < n := not_le.1 fun hle => hc <|
    (inDisc_crossing_congr ha).1.1 <| by
      have h := (hfA.2.2.2 (σ a) hle).1
      simp only [Equiv.symm_apply_apply] at h
      exact h
  obtain ⟨j, -, hj⟩ := exists_outer_twin hWAB hlt
  have hb : crossingEnds B (τ.symm j) = crossingEnds E c := by
    rw [← ha]
    simpa [crossingEnds] using hj
  have hbm : ((τ.symm j : Fin B.numCrossings) : ℕ) < m₂ := not_le.1 fun hle =>
    hU ((inDisc_crossing_congr hb).1.1 (hE₂B.2.2.2.2.2.2.1.2.2.2 _ hle).1)
  obtain ⟨c', -, h⟩ := exists_outer_twin hE₂B.symm hbm
  exact ⟨c', h.trans hb⟩

/-- **Numbered for the disc apart, the diagrams agree outside it and have the two tangles in
it.** -/
theorem exists_renumberings_apart :
    ∃ (σE : Equiv.Perm (Fin E.numCrossings)) (τE : Equiv.Perm (Fin E₂.numCrossings)) (k : ℕ),
      AgreeOutside (renumber E σE) (renumber E₂ τE) W k ∧
      SameInside (renumber A σ) (renumber E σE) W n k ∧
      SameInside (renumber B τ) (renumber E₂ τE) W n k := by
  obtain ⟨hW, hWc, hWi, -, -, hfA, hfB, -, -⟩ := id hWAB
  obtain ⟨σ₀, k, hag, hσ₀⟩ := exists_agreeOutside_renumber (D := ![E, E₂]) hW hWc hWi
    (Fin.forall_fin_two.2 ⟨hEA.2.2.2.1, hE₂B.2.2.2.1⟩)
    (Fin.forall_fin_two.2 ⟨inDisc_or_disjoint_apart hUW hEA hfA,
      inDisc_or_disjoint_apart hUW hE₂B hfB⟩)
    (Fin.forall_fin_two.2 ⟨inDisc_apart_iff hUW hEA hW hWi hfA,
      inDisc_apart_iff hUW hE₂B hW hWi hfB⟩)
    (Fin.forall_fin_two.2 ⟨fun c => convexHull_corners_apart hUW hEA hfA,
      fun c => convexHull_corners_apart hUW hE₂B hfB⟩)
    (Subset.antisymm (outerSegments_apart_subset hUW hEA hE₂B hEE₂ hAB hWAB)
      (outerSegments_apart_subset hUW hE₂B hEA (sameInside_symm hEE₂) (sameInside_symm hAB)
        hWAB.symm))
    (Fin.forall_fin_two.2 ⟨Fin.forall_fin_two.2 ⟨fun c hc => ⟨c, hc, rfl⟩,
        fun c => exists_crossing_apart hEA hE₂B hEE₂ hWAB⟩,
      Fin.forall_fin_two.2 ⟨fun c => exists_crossing_apart hE₂B hEA (sameInside_symm hEE₂)
        hWAB.symm, fun c hc => ⟨c, hc, rfl⟩⟩⟩)
  obtain ⟨hf₀, hf₁⟩ := And.intro hag.2.2.2.2.2.1 hag.2.2.2.2.2.2.1
  obtain ⟨π, hπ, hπin, hP⟩ :=
    exists_renumber_apart hUW hEA hW hWi hfA (σ₀ := σ₀ 0) hf₀.1 (hσ₀ 0)
  obtain ⟨π', hπ', hπin', hQ⟩ :=
    exists_renumber_apart hUW hE₂B hW hWi hfB (σ₀ := σ₀ 1) hf₁.1 (hσ₀ 1)
  exact ⟨(σ₀ 0).trans π, (σ₀ 1).trans π', k,
    agreeOutside_renumber_inner (π := π) (π' := π') hag hπ hπ' hπin hπin', hP, hQ⟩

end Both

/-- **A tangle is inserted into the exterior of another, and both are numbered for a disc
apart.** -/
theorem exists_apartInsertion (σ : Equiv.Perm (Fin A.numCrossings))
    (τ : Equiv.Perm (Fin B.numCrossings)) (hUW : Disjoint U W) (hEA : AgreeOutside E A U m₁)
    (hrimE : TouchesRimAtEnds E U) (hrimB : TouchesRimAtEnds B U) (hBu : B.IsUncoloured)
    (hB : FitsDisc B U m₂) (hAB : SameInside A B U m₁ m₂)
    (hWAB : AgreeOutside (renumber A σ) (renumber B τ) W n) :
    ∃ (E₂ : DrawnDiagram) (σE : Equiv.Perm (Fin E.numCrossings))
      (τE : Equiv.Perm (Fin E₂.numCrossings)) (k : ℕ),
      SameInside E E₂ U m₁ m₂ ∧ AgreeOutside E₂ B U m₂ ∧ TouchesRimAtEnds E₂ U ∧
      AgreeOutside (renumber E σE) (renumber E₂ τE) W k ∧
      SameInside (renumber A σ) (renumber E σE) W n k ∧
      SameInside (renumber B τ) (renumber E₂ τE) W n k := by
  obtain ⟨E₂, hBE₂, hEE₂⟩ := exists_insertion hEA.symm hAB hrimE hBu hB
  refine ⟨E₂, ?_⟩
  obtain ⟨σE, τE, k, h, h', h''⟩ :=
    exists_renumberings_apart hUW hEA hBE₂.symm hEE₂ hAB hWAB
  refine ⟨σE, τE, k, hEE₂, hBE₂.symm, fun f hf => ?_, h, h', h''⟩
  obtain ⟨f₀, hf₀, ht, hh⟩ := exists_inDisc_of_sameInside (sameInside_symm hEE₂) hf
  constructor <;> refine or_iff_not_imp_left.2 fun hx => ?_
  · obtain ⟨g, hg, hgt⟩ := exists_tail_of_rim hEA.symm hAB hrimE hf₀ (ht ▸ hx)
    obtain ⟨e, he, hee⟩ := ((hrimB g hg).1).resolve_left (by rw [hgt, ← ht]; exact hx)
    obtain ⟨e', he', -, heh⟩ := hBE₂.exists_not_inDisc he
    exact ⟨e', he', by rw [← heh, hee, hgt, ← ht]⟩
  · obtain ⟨g, hg, hgh⟩ := exists_head_of_rim hEA.symm hAB hrimE hf₀ (hh ▸ hx)
    obtain ⟨e, he, hee⟩ := ((hrimB g hg).2).resolve_left (by rw [hgh, ← hh]; exact hx)
    obtain ⟨e', he', het, -⟩ := hBE₂.exists_not_inDisc he
    exact ⟨e', he', by rw [← het, hee, hgh, ← hh]⟩

end FloerLinks.Interchange
