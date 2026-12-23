import Canon.Lemmas.Khovanov.BasepointIncidence

/-!
# The maps along the edges of the cube are forced by the action of points

The chains at a vertex of the cube are generated over the variables of the points by the labelling
with `1` on every circle. So a map along an edge that commutes with the variable of every point is
determined by its value there, and if it also keeps the degree it is a multiple of the merge or
split map of Khovanov. This identifies the cube of a theory in which each flat diagram without
ends is free of rank one over its variables, as for the kernels of Cautis and Kamnitzer.

## Main results

* `KhovanovB.CubeCommutes.eq_of_mark_commute`: such maps agree when they agree on the generator.
* `KhovanovB.CubeCommutes.exists_eq_mul_edgeCoeff`: the maps that keep the degree are multiples of
  the edge map.
* `KhovanovB.exists_eq_mul_edgeIncidence`: the same along an edge of the cube of a diagram.
-/

namespace KhovanovB

namespace CubeCommutes

open Finset Function

variable {X A B : Type*} [DecidableEq A] [DecidableEq B] {R : Type*}

/-- The matrix `M` commutes with the variable of the point `e`. -/
def MarkCommutes [Zero R] (f : X → A) (g : X → B) (M : (A → Bool) → (B → Bool) → R) (e : X) :
    Prop :=
  ∀ ℓ ℓ', (if ℓ' (g e) = true then M ℓ (update ℓ' (g e) false) else 0) =
    if ℓ (f e) = false then M (update ℓ (f e) true) ℓ' else 0

/-- Two maps that commute with the variables of all points and agree on the labelling with `1`
on every circle are equal. -/
theorem eq_of_mark_commute [Zero R] [Fintype A] {f : X → A} {g : X → B} (hf : Surjective f)
    {M M' : (A → Bool) → (B → Bool) → R} (hM : ∀ e, MarkCommutes f g M e)
    (hM' : ∀ e, MarkCommutes f g M' e)
    (h : ∀ ℓ', M (fun _ => false) ℓ' = M' (fun _ => false) ℓ') : M = M' := by
  suffices key : ∀ (S : Finset A) ℓ', M (fun a => decide (a ∈ S)) ℓ' =
      M' (fun a => decide (a ∈ S)) ℓ' by
    funext ℓ ℓ'
    have hℓ : ℓ = fun a => decide (a ∈ univ.filter fun a => ℓ a = true) := by funext a; simp
    rw [hℓ]
    exact key _ _
  intro S
  induction S using Finset.induction_on with
  | empty => simpa using h
  | insert a S ha ih =>
    intro ℓ'
    obtain ⟨e, rfl⟩ := hf a
    have hup : (fun b => decide (b ∈ insert (f e) S)) =
        update (fun b => decide (b ∈ S)) (f e) true := by
      funext b
      by_cases hb : b = f e <;> simp [hb]
    have h1 := hM e (fun b => decide (b ∈ S)) ℓ'
    have h2 := hM' e (fun b => decide (b ∈ S)) ℓ'
    simp only [ha, decide_false, if_true] at h1 h2
    rw [hup, ← h1, ← h2]
    split
    · exact ih _
    · rfl

/-- A map along a merge or a split that commutes with the variables of all points and keeps the
degree on the generator is a multiple of the edge map. -/
theorem exists_eq_mul_edgeCoeff [CommRing R] [Fintype X] [Fintype A] [Fintype B] {f : X → A}
    {g : X → B} {p q : X} (h : MergeOrSplit f g p q) (hf : Surjective f) (hg : Surjective g)
    {M : (A → Bool) → (B → Bool) → R} (hM : ∀ e, MarkCommutes f g M e)
    (hdeg : ∀ ℓ', M (fun _ => false) ℓ' ≠ 0 →
      (univ.filter fun b => ℓ' b = true).card = if f p = f q then 1 else 0) :
    ∃ r : R, ∀ ℓ ℓ', M ℓ ℓ' =
      r * (edgeCoeff f g p q mulCoeff comulCoeff ℓ ℓ' : R) := by
  let E : (A → Bool) → (B → Bool) → R := fun ℓ ℓ' =>
    (edgeCoeff f g p q mulCoeff comulCoeff ℓ ℓ' : R)
  have hE : ∀ r e, MarkCommutes f g (fun ℓ ℓ' => r * E ℓ ℓ') e := fun r e ℓ ℓ' => by
    have key := congrArg (fun n : ℤ => r * (n : R)) (edgeCoeff_update_mark h e ℓ ℓ')
    simpa [E, Int.cast_ite, mul_ite] using key
  suffices hrow : ∃ r : R, ∀ ℓ', M (fun _ => false) ℓ' = r * E (fun _ => false) ℓ' by
    obtain ⟨r, hr⟩ := hrow
    exact ⟨r, fun ℓ ℓ' => congrFun (congrFun (eq_of_mark_commute hf hM (hE r) hr) ℓ) ℓ'⟩
  by_cases hpq : f p = f q
  · -- a split: the generator goes to the sum of the two new variables, with equal weights
    have hne : g p ≠ g q := (h.split hpq).1
    let δ : B → B → Bool := fun b => update (fun _ => false) b true
    have hlow : ∀ a b, a ≠ b → update (update (δ b) a true) a false = δ b := fun a b hab => by
      rw [update_idem, update_eq_self_iff]
      simp [δ, hab]
    have hhigh : ∀ a b, a ≠ b → update (update (δ b) a true) b false = δ a := fun a b hab => by
      funext z
      by_cases hz : z = b <;> by_cases hz' : z = a <;> simp_all [δ]
    have hboth : ∀ ℓ', (if ℓ' (g p) = true then M (fun _ => false) (update ℓ' (g p) false)
        else 0) = if ℓ' (g q) = true then M (fun _ => false) (update ℓ' (g q) false) else 0 :=
      fun ℓ' => by rw [hM p, hM q, hpq]
    have hon : M (fun _ => false) (δ (g q)) = M (fun _ => false) (δ (g p)) := by
      have h1 := hboth (update (δ (g q)) (g p) true)
      rw [hlow _ _ hne, hhigh _ _ hne, if_pos (update_self ..),
        if_pos (by simp [δ, hne.symm])] at h1
      exact h1
    have hoff : ∀ b, b ≠ g p → b ≠ g q → M (fun _ => false) (δ b) = 0 := fun b hp hq => by
      have h1 := hboth (update (δ b) (g p) true)
      rwa [hlow _ _ hp.symm, if_pos (update_self ..), if_neg (by simp [δ, hq.symm, hne.symm])]
        at h1
    have hsupp : ∀ ℓ', E (fun _ => false) ℓ' ≠ 0 → ℓ' = δ (g p) ∨ ℓ' = δ (g q) := fun ℓ' h' => by
      simp only [E, edgeCoeff, if_pos hpq] at h'
      split_ifs at h' with hC
      · have hC' : ∀ b, b ≠ g p → b ≠ g q → ℓ' b = false := fun b hp hq => by
          obtain ⟨z, rfl⟩ := hg b
          refine hC z (fun h'' => ?_) fun h'' => ?_
          · exact ((h.split hpq).coarse_eq_iff z).1 h'' |>.elim hp hq
          · exact ((h.split hpq).coarse_eq_iff z).1 (h''.trans hpq.symm) |>.elim hp hq
        rcases hp : ℓ' (g p) <;> rcases hq : ℓ' (g q) <;> simp [hp, hq, comulCoeff] at h'
        · refine Or.inr (funext fun b => ?_)
          by_cases hb : b = g q
          · simp [δ, hb, hq]
          · by_cases hb' : b = g p
            · simp [δ, hb', hp, hne]
            · simp [δ, hb, hC' b hb' hb]
        · refine Or.inl (funext fun b => ?_)
          by_cases hb : b = g p
          · simp [δ, hb, hp]
          · by_cases hb' : b = g q
            · simp [δ, hb', hq, hne.symm]
            · simp [δ, hb, hC' b hb hb']
      · simp at h'
    have hval : ∀ b, b = g p ∨ b = g q → E (fun _ => false) (δ b) = 1 := by
      intro b hb
      have hC : ∀ z, f z ≠ f p → f z ≠ f q → δ b (g z) = false := fun z hz hz' =>
        update_of_ne (fun h'' => hb.elim (fun hb => hz ((h.split hpq).of_fine_eq (h''.trans hb)))
          fun hb => hz' ((h.split hpq).of_fine_eq (h''.trans hb))) _ _
      simp only [E, edgeCoeff, if_pos hpq, if_pos hC]
      rcases hb with rfl | rfl <;> simp [δ, comulCoeff, hne, hne.symm]
    refine ⟨M (fun _ => false) (δ (g p)), fun ℓ' => ?_⟩
    by_cases hp : ℓ' = δ (g p)
    · rw [hp, hval _ (Or.inl rfl), mul_one]
    by_cases hq : ℓ' = δ (g q)
    · rw [hq, hval _ (Or.inr rfl), mul_one, hon]
    have hE0 : E (fun _ => false) ℓ' = 0 := by_contra fun h' => (hsupp ℓ' h').elim hp hq
    rw [hE0, mul_zero]
    by_contra h0
    obtain ⟨b, hb⟩ := Finset.card_eq_one.1 ((hdeg ℓ' h0).trans (if_pos hpq))
    have hℓ : ℓ' = δ b := funext fun z => by
      have := Finset.ext_iff.1 hb z
      by_cases hz : z = b <;> simpa [δ, hz] using this
    exact h0 (hℓ ▸ hoff b (fun hb' => hp (hb' ▸ hℓ)) fun hb' => hq (hb' ▸ hℓ))
  · refine ⟨M (fun _ => false) (fun _ => false), fun ℓ' => ?_⟩
    by_cases hℓ : ℓ' = fun _ => false
    · simp [hℓ, E, edgeCoeff, hpq, mulCoeff]
    obtain ⟨b, hb⟩ := Function.ne_iff.1 hℓ
    have hb : ℓ' b = true := by simpa using hb
    have h0 : M (fun _ => false) ℓ' = 0 := by
      by_contra h0
      have := Finset.card_eq_zero.1 ((hdeg ℓ' h0).trans (if_neg hpq))
      simpa [hb] using Finset.ext_iff.1 this b
    obtain ⟨z, rfl⟩ := hg b
    have hne : edgeCoeff f g p q mulCoeff comulCoeff (fun _ => false) ℓ' = 0 := by
      simp only [edgeCoeff, if_neg hpq]
      split_ifs with hC
      · have hp : ℓ' (g p) = true := by
          by_cases hz : f z = f p ∨ f z = f q
          · rwa [← ((h.merge hpq).coarse_eq_iff z).2 hz]
          · rw [not_or] at hz
            exact absurd (hC z hz.1 hz.2) (by simp [hb])
        simp [hp, mulCoeff]
      · rfl
    simp [E, h0, hne]

end CubeCommutes

open Diagram

/-- Along an edge of the cube of a diagram the matrix of the edge map is the abstract one. -/
theorem edgeIncidence_eq_edgeCoeff (D : PD) (s : D.State) (c : D.Crossing) (hs : s c = false)
    (ℓ : D.Circle s → Bool) (ℓ' : D.Circle (Function.update s c true) → Bool) :
    edgeIncidence mulCoeff comulCoeff D c ⟨s, ℓ⟩ ⟨Function.update s c true, ℓ'⟩ =
      CubeCommutes.edgeCoeff (D.circleOf s) (D.circleOf (Function.update s c true))
        (D.edgeOf (c, 0)) (D.edgeOf (c, 2)) CubeCommutes.mulCoeff CubeCommutes.comulCoeff ℓ ℓ' := by
  have hms := D.isPlanar.circleOf_merge_or_split s c hs
  symm
  have hiff := (forall_edge_label_iff (⟨s, ℓ⟩ : EnhancedState D)
    ⟨Function.update s c true, ℓ'⟩ (D.dartCircle s (c, 0)) (D.dartCircle s (c, 2))).trans
    (and_congr_right' (forall_congr' fun l => ⟨fun h => h (D.dartCircle_ne_loopCircle s _ l).symm
      (D.dartCircle_ne_loopCircle s _ l).symm, fun h _ _ => h⟩))
  rcases hms with ⟨h1, h2, -⟩ | ⟨h1, h2, -⟩
  all_goals
    simp only [PD.circleOf_edgeOf] at h1 h2
    unfold CubeCommutes.edgeCoeff edgeIncidence
    simp only [PD.circleOf_edgeOf]
    refine if_congr ?_ ?_ rfl
    · exact hiff.trans ⟨fun h => ⟨hs, trivial, h⟩, fun h => h.2.2⟩
    · split_ifs <;> simp_all [mulCoeff_eq_cube, comulCoeff_eq_cube]

/-- A map along an edge of the cube of a diagram that commutes with the variable of every arc and
keeps the degree is a multiple of Khovanov's map of that edge. -/
theorem exists_eq_mul_edgeIncidence {R : Type*} [CommRing R] (D : PD) (s : D.State)
    (c : D.Crossing) (hs : s c = false)
    (M : (D.Circle s → Bool) → (D.Circle (Function.update s c true) → Bool) → R)
    (hM : ∀ a, CubeCommutes.MarkCommutes (D.circleOf s) (D.circleOf _) M a)
    (hdeg : ∀ ℓ ℓ', M ℓ ℓ' ≠ 0 → EnhancedState.qDegree ⟨Function.update s c true, ℓ'⟩ =
      EnhancedState.qDegree ⟨s, ℓ⟩) :
    ∃ r : R, ∀ ℓ ℓ', M ℓ ℓ' = r * (edgeIncidence mulCoeff comulCoeff D c
      ⟨s, ℓ⟩ ⟨Function.update s c true, ℓ'⟩ : R) := by
  have hms : CubeCommutes.MergeOrSplit (D.circleOf s) (D.circleOf (Function.update s c true))
      (D.edgeOf (c, 0)) (D.edgeOf (c, 2)) :=
    CubeCommutes.mergeOrSplit_of_forall D.circleOf (fun c => D.edgeOf (c, 0))
      (fun c => D.edgeOf (c, 2)) (fun s c hs => D.isPlanar.circleOf_merge_or_split s c hs)
      _ _ c hs rfl
  have hcount : ∀ (t : D.State) (ℓ : D.Circle t → Bool), EnhancedState.qDegree ⟨t, ℓ⟩ =
      Fintype.card (D.Circle t) - 2 * (Finset.univ.filter fun C => ℓ C = true).card +
        EnhancedState.height ⟨t, ℓ⟩ := fun t ℓ => by
    have hsum := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (D.Circle t)))
      fun C => ℓ C = true
    simp only [Bool.not_eq_true, Finset.card_univ] at hsum
    simp only [EnhancedState.qDegree]
    omega
  obtain ⟨r, hr⟩ := CubeCommutes.exists_eq_mul_edgeCoeff hms (D.circleOf_surjective _)
    (D.circleOf_surjective _) hM fun ℓ' h' => by
      have h1 := hdeg _ ℓ' h'
      rw [hcount, hcount] at h1
      have hh : EnhancedState.height ⟨Function.update s c true, ℓ'⟩ =
          EnhancedState.height (⟨s, fun _ => false⟩ : EnhancedState D) + 1 :=
        CubeDegree.height_of_update (x := EnhancedState.equivSigma D ⟨s, fun _ => false⟩)
          (y := EnhancedState.equivSigma D ⟨Function.update s c true, ℓ'⟩) hs rfl
      simp only [Bool.false_eq_true, Finset.filter_false, Finset.card_empty, hh] at h1
      split_ifs with hpq
      · have hB := CubeDegree.Refines.sum_label (hms.split hpq) (D.circleOf_surjective _)
          (D.circleOf_surjective _) (fun _ => (1 : ℤ)) (fun _ => 1) fun _ _ _ => rfl
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at hB
        omega
      · have hB := CubeDegree.Refines.sum_label (hms.merge hpq) (D.circleOf_surjective _)
          (D.circleOf_surjective _) (fun _ => (1 : ℤ)) (fun _ => 1) fun _ _ _ => rfl
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at hB
        omega
  exact ⟨r, fun ℓ ℓ' => (hr ℓ ℓ').trans (by rw [edgeIncidence_eq_edgeCoeff D s c hs])⟩

end KhovanovB
