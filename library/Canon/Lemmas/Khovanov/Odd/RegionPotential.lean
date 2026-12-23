/-
Functions on the circles of a state as sums of functions on the regions of the two colours.
-/
import Canon.Lemmas.Khovanov.Odd.CheckerGraph
import Mathlib.Tactic.LinearCombination

/-!
# Potentials on the regions of a state

Let `χ` be a checkerboard colouring of a diagram code.  In every state a circle lies between a
region of one colour and a region of the other, and planarity says that this incidence graph is a
forest.  In the form used here: every integral function on the circles is the sum of a function
on the regions of one colour and a function on the regions of the other colour, and the first
summand is unique once it is asked to vanish at one dart of every piece of the code.  The proof
goes along the states: changing one crossing joins two regions of exactly one colour.

* `Diagram.PD.dartCircle_flip_iff`: the circles after a change at a crossing of two circles.
* `Diagram.PD.regionSetoid_le_flip`: the regions of both colours only grow when circles merge.
* `Diagram.PD.IsPotential`, `Diagram.PD.existsUnique_potential`: the normalised potentials.
-/

namespace Diagram

namespace PD

open StateCircles Function

variable (D : PD) (χ : D.Dart → Bool)

/-- The opposite colouring. -/
def oppColouring : D.Dart → Bool := fun d => !χ d

variable {D χ}

/-- The opposite colouring is constant around every face. -/
theorem oppColouring_face (h1 : ∀ d, χ (D.rot (D.edge d)) = χ d) (d : D.Dart) :
    D.oppColouring χ (D.rot (D.edge d)) = D.oppColouring χ d := by
  rw [oppColouring, oppColouring, h1]

/-- The opposite colouring differs at the two ends of every arc. -/
theorem oppColouring_edge (h2 : ∀ d, χ (D.edge d) = !χ d) (d : D.Dart) :
    D.oppColouring χ (D.edge d) = !D.oppColouring χ d := by
  rw [oppColouring, oppColouring, h2]

/-- The state of the opposite colouring is the complementary state. -/
theorem checkerState_oppColouring :
    D.checkerState (D.oppColouring χ) = D.compState (D.checkerState χ) := by
  funext c
  simp only [checkerState, compState, oppColouring]
  cases D.isOver (c, 0) <;> cases χ (c, 0) <;> rfl

/-- A change at a crossing in either direction merges two circles or splits one. -/
theorem mergeOrSplit_flip (t : D.State) (c : D.Crossing) :
    KhovanovB.CubeCommutes.MergeOrSplit (D.circleOf t) (D.circleOf (update t c (!t c)))
      (D.edgeOf (c, 0)) (D.edgeOf (c, 2)) := by
  have h := D.isPlanar.mergeOrSplit_dart (update t c false) c (update_self ..) 0
  rw [zero_add, update_idem] at h
  cases hc : t c
  · rw [show update t c false = t from update_eq_self_iff.2 hc.symm] at h
    exact h
  · rw [show update t c true = t from update_eq_self_iff.2 hc.symm] at h
    exact Or.symm h

/-- Where the two strands at a crossing lie on two circles, changing the crossing joins these two
circles and keeps all others. -/
theorem dartCircle_flip_iff {t : D.State} {c : D.Crossing}
    (h : D.dartCircle t (c, 0) ≠ D.dartCircle t (c, 2)) (x y : D.Dart) :
    D.dartCircle (update t c (!t c)) x = D.dartCircle (update t c (!t c)) y ↔
      D.dartCircle t x = D.dartCircle t y ∨
        ((D.dartCircle t x = D.dartCircle t (c, 0) ∨ D.dartCircle t x = D.dartCircle t (c, 2)) ∧
          (D.dartCircle t y = D.dartCircle t (c, 0) ∨ D.dartCircle t y = D.dartCircle t (c, 2))) :=
  ((mergeOrSplit_flip t c).merge h).2.2 (D.edgeOf x) (D.edgeOf y)

/-- Where the two strands at a crossing lie on two circles, changing the crossing joins them. -/
theorem dartCircle_flip_pair {t : D.State} {c : D.Crossing}
    (h : D.dartCircle t (c, 0) ≠ D.dartCircle t (c, 2)) :
    D.dartCircle (update t c (!t c)) (c, 0) = D.dartCircle (update t c (!t c)) (c, 2) :=
  (dartCircle_flip_iff h _ _).2 (Or.inr ⟨Or.inl rfl, Or.inr rfl⟩)

/-- Where the two strands at a crossing lie on one circle, changing the crossing cuts it. -/
theorem dartCircle_flip_ne {t : D.State} {c : D.Crossing}
    (h : D.dartCircle t (c, 0) = D.dartCircle t (c, 2)) :
    D.dartCircle (update t c (!t c)) (c, 0) ≠ D.dartCircle (update t c (!t c)) (c, 2) :=
  ((mergeOrSplit_flip t c).split h).1

/-- Undoing a change at a crossing. -/
theorem update_flip_flip (t : D.State) (c : D.Crossing) :
    update (update t c (!t c)) c (!update t c (!t c) c) = t := by
  rw [update_self, Bool.not_not, update_idem, update_eq_self_iff]

/-- The smoothing at a dart only depends on the state at its crossing. -/
theorem smooth_congr {s t : D.State} (d : D.Dart) (h : s d.1 = t d.1) :
    D.smooth s d = D.smooth t d := by
  simp only [smooth, h]

/-- A state joins regions only inside one piece of the code. -/
theorem regionSetoid_le_piece (s : D.State) :
    D.regionSetoid χ s ≤ connSetoid D.edge (D.smooth (D.compState (D.checkerState χ)))
      (D.smooth (D.checkerState χ)) := by
  refine Setoid.eqvGen_le ?_
  rintro x y (rfl | rfl | rfl)
  · exact Relation.EqvGen.rel _ _ (Or.inl rfl)
  · by_cases h : s x.1 = D.checkerState χ x.1
    · rw [smooth_congr x h]
      exact Relation.EqvGen.rel _ _ (Or.inr (Or.inr rfl))
    · rw [smooth_congr (t := D.compState (D.checkerState χ)) x (Bool.eq_not.2 h)]
      exact Relation.EqvGen.rel _ _ (Or.inr (Or.inl rfl))
  · exact Relation.EqvGen.rel _ _ (Or.inr (Or.inr rfl))

/-- The regions of the two colours together connect every piece of the code. -/
theorem piece_le_regionSetoid_sup (s : D.State) :
    connSetoid D.edge (D.smooth (D.compState (D.checkerState χ))) (D.smooth (D.checkerState χ)) ≤
      D.regionSetoid χ s ⊔ D.regionSetoid (D.oppColouring χ) s := by
  refine Setoid.eqvGen_le ?_
  rintro x y (rfl | rfl | rfl)
  · exact (le_sup_left : D.regionSetoid χ s ≤ _) (Relation.EqvGen.rel _ _ (Or.inl rfl))
  · refine (le_sup_right : D.regionSetoid (D.oppColouring χ) s ≤ _)
      (Relation.EqvGen.rel _ _ (Or.inr (Or.inr ?_)))
    rw [checkerState_oppColouring]
  · exact (le_sup_left : D.regionSetoid χ s ≤ _) (Relation.EqvGen.rel _ _ (Or.inr (Or.inr rfl)))

/-- In the state of the colouring the regions are the circles. -/
theorem dartCircle_of_regionSetoid {x y : D.Dart}
    (h : D.regionSetoid χ (D.checkerState χ) x y) :
    D.dartCircle (D.checkerState χ) x = D.dartCircle (D.checkerState χ) y := by
  have hle : D.regionSetoid χ (D.checkerState χ) ≤
      Setoid.ker (D.dartCircle (D.checkerState χ)) := by
    refine Setoid.eqvGen_le ?_
    rintro x y (rfl | rfl | rfl)
    · exact (D.dartCircle_edge _ x).symm
    · exact (D.dartCircle_smooth _ x).symm
    · exact (D.dartCircle_smooth _ x).symm
  exact hle h

/-- **Regions grow when circles merge**: changing a crossing at which two circles meet keeps
joined regions joined. -/
theorem regionSetoid_le_flip {t : D.State} {c : D.Crossing}
    (h : D.dartCircle t (c, 0) ≠ D.dartCircle t (c, 2)) :
    D.regionSetoid χ t ≤ D.regionSetoid χ (update t c (!t c)) := by
  by_cases hc : t c = D.checkerState χ c
  · rw [hc, regionSetoid_update hc 0]
    exact le_sup_left
  · have hc' : update t c (!t c) c = D.checkerState χ c := by
      rw [update_self, Bool.eq_not.2 hc, Bool.not_not]
    have e := regionSetoid_update hc' 0
    rw [← hc', update_flip_flip] at e
    rw [e]
    refine (Setoid.sup_ofPair_eq_self _ ?_).le
    simpa only [zero_add] using regionSetoid_of_dartCircle (dartCircle_flip_pair h)

/-- **Decomposition on the regions**: in every state a function on the circles is the sum of a
function on the regions of one colour and one on the regions of the other colour. -/
theorem exists_regionDecomposition (h1 : ∀ d, χ (D.rot (D.edge d)) = χ d)
    (h2 : ∀ d, χ (D.edge d) = !χ d) (s : D.State) (f : D.Dart → ℤ)
    (hf : ∀ x y, D.dartCircle s x = D.dartCircle s y → f x = f y) :
    ∃ u : D.Dart → ℤ, (∀ x y, D.regionSetoid χ s x y → u x = u y) ∧
      ∀ x y, D.regionSetoid (D.oppColouring χ) s x y → f x - u x = f y - u y := by
  obtain ⟨T, rfl⟩ : ∃ T, D.checkerFlip χ T = s :=
    ⟨D.checkerEquiv χ s, (D.checkerEquiv χ).left_inv s⟩
  induction T using Finset.induction_on generalizing f with
  | empty =>
    have e : D.checkerFlip χ ∅ = D.checkerState χ := by
      funext c
      simp [checkerFlip]
    rw [e] at hf ⊢
    exact ⟨f, fun x y h => hf x y (dartCircle_of_regionSetoid h),
      fun x y _ => by rw [sub_self, sub_self]⟩
  | insert c T hcT ih =>
    classical
    set t := D.checkerFlip χ T with ht
    have htc : t c = D.checkerState χ c := by
      rw [ht]
      simp [checkerFlip, hcT]
    have e : D.checkerFlip χ (insert c T) = update t c (!D.checkerState χ c) := by
      funext d
      by_cases hd : d = c
      · subst hd
        simp [checkerFlip]
      · simp [ht, checkerFlip, hd]
    set t' := update t c (!D.checkerState χ c) with ht'
    rw [e] at hf ⊢
    -- the regions of the opposite colour lose a join
    have htc' : t' c = D.checkerState (D.oppColouring χ) c := by
      rw [checkerState_oppColouring, ht', update_self, compState]
    have hW := regionSetoid_update htc' 0
    rw [show update t' c (!D.checkerState (D.oppColouring χ) c) = t from by
      rw [checkerState_oppColouring, compState, Bool.not_not, ← htc, ht', update_idem,
        update_eq_self_iff]] at hW
    have hR := regionSetoid_update htc 0
    rw [← ht'] at hR
    simp only [zero_add] at hW hR
    by_cases hne : D.dartCircle t (c, 0) = D.dartCircle t (c, 2)
    · -- a circle is cut
      have hflip : t' = update t c (!t c) := by rw [ht', htc]
      have hne' : D.dartCircle t' (c, 0) ≠ D.dartCircle t' (c, 2) := by
        rw [hflip]
        exact dartCircle_flip_ne hne
      have hnW : ¬ D.regionSetoid (D.oppColouring χ) t' (c, 0) (c, 2) := fun h => hne' (by
        simpa only [zero_add] using (regionSetoid_iff_dartCircle (oppColouring_face h1)
          (oppColouring_edge h2) htc' 0).1 (by simpa only [zero_add] using h))
      let g : D.Dart → ℤ := fun x => if D.regionSetoid (D.oppColouring χ) t' (c, 0) x then 1 else 0
      have hg : ∀ x y, D.regionSetoid (D.oppColouring χ) t' x y → g x = g y := fun x y h =>
        if_congr ⟨fun hx => Setoid.trans' _ hx h, fun hy => Setoid.trans' _ hy (Setoid.symm' _ h)⟩
          rfl rfl
      have hg0 : g (c, 0) = 1 := if_pos (Setoid.refl' _ _)
      have hg2 : g (c, 2) = 0 := if_neg hnW
      have hh' : ∀ x y, D.dartCircle t' x = D.dartCircle t' y →
          f x - (f (c, 0) - f (c, 2)) * g x = f y - (f (c, 0) - f (c, 2)) * g y := fun x y h => by
        rw [hf x y h, hg x y (regionSetoid_of_dartCircle h)]
      have hback : update t' c (!t' c) = t := by rw [hflip, update_flip_flip]
      have hends : ∀ x, D.dartCircle t' x = D.dartCircle t' (c, 0) ∨
          D.dartCircle t' x = D.dartCircle t' (c, 2) →
          f x - (f (c, 0) - f (c, 2)) * g x = f (c, 2) := fun x hx => by
        rcases hx with hx | hx
        · rw [hh' x _ hx, hg0]
          ring
        · rw [hh' x _ hx, hg2]
          ring
      obtain ⟨u, hu, hw⟩ := ih (fun x => f x - (f (c, 0) - f (c, 2)) * g x) fun x y hxy => by
        rw [← hback] at hxy
        rcases (dartCircle_flip_iff hne' x y).1 hxy with h | ⟨hx, hy⟩
        · exact hh' x y h
        · exact (hends x hx).trans (hends y hy).symm
      refine ⟨u, fun x y h => hu x y ?_, fun x y h => ?_⟩
      · rwa [hR, Setoid.sup_ofPair_eq_self _ (regionSetoid_of_dartCircle hne)] at h
      · have hle : D.regionSetoid (D.oppColouring χ) t' ≤ D.regionSetoid (D.oppColouring χ) t := by
          rw [hW]
          exact le_sup_left
        have a := hw x y (hle h)
        have b := hg x y h
        rw [b] at a
        linear_combination a
    · -- two circles merge
      have hflip : t' = update t c (!t c) := by rw [ht', htc]
      obtain ⟨u, hu, hw⟩ := ih f fun x y h => hf x y (by
        rw [hflip]
        exact (dartCircle_flip_iff hne x y).2 (Or.inl h))
      have hpair : D.dartCircle t' (c, 0) = D.dartCircle t' (c, 2) := by
        rw [hflip]
        exact dartCircle_flip_pair hne
      rw [Setoid.sup_ofPair_eq_self _ (regionSetoid_of_dartCircle hpair)] at hW
      have hle : D.regionSetoid χ t ⊔ Setoid.ofPair ((c, 0) : D.Dart) (c, 2) ≤ Setoid.ker u := by
        refine sup_le (fun x y h => hu x y h) (Setoid.eqvGen_le ?_)
        rintro x y ⟨rfl, rfl⟩
        have a := hw (c, 0) (c, 2) (by rw [hW]; exact regionSetoid_of_dartCircle hpair)
        rw [hf _ _ hpair] at a
        exact (sub_right_inj.1 a)
      refine ⟨u, fun x y h => hle (hR ▸ h), fun x y h => hw x y (by rw [hW]; exact h)⟩

variable (D χ)

/-- A dart of each piece of the code, at which the potentials vanish. -/
noncomputable def pieceBase (x : D.Dart) : D.Dart :=
  (Quotient.mk (connSetoid D.edge (D.smooth (D.compState (D.checkerState χ)))
    (D.smooth (D.checkerState χ))) x).out

/-- The normalised potential of a function on the circles of a state: its part on the regions of
the colour of `χ`, zero at the chosen dart of every piece. -/
structure IsPotential (s : D.State) (f u : D.Dart → ℤ) : Prop where
  const : ∀ x y, D.regionSetoid χ s x y → u x = u y
  rest : ∀ x y, D.regionSetoid (D.oppColouring χ) s x y → f x - u x = f y - u y
  base : ∀ x, u (D.pieceBase χ x) = 0

variable {D χ}

/-- Potentials of sums are sums of potentials. -/
theorem IsPotential.sum {ι : Type*} {s : D.State} {S : Finset ι} {f u : ι → D.Dart → ℤ}
    (a : ι → ℤ) (h : ∀ i ∈ S, D.IsPotential χ s (f i) (u i)) :
    D.IsPotential χ s (fun x => ∑ i ∈ S, a i * f i x) fun x => ∑ i ∈ S, a i * u i x where
  const x y hxy := Finset.sum_congr rfl fun i hi => by rw [(h i hi).const x y hxy]
  rest x y hxy := by
    simp only [← Finset.sum_sub_distrib, ← mul_sub]
    exact Finset.sum_congr rfl fun i hi => by rw [(h i hi).rest x y hxy]
  base x := Finset.sum_eq_zero fun i hi => by rw [(h i hi).base x, mul_zero]

/-- **The normalised potential exists and is unique.** -/
theorem existsUnique_potential (h1 : ∀ d, χ (D.rot (D.edge d)) = χ d)
    (h2 : ∀ d, χ (D.edge d) = !χ d) (s : D.State) (f : D.Dart → ℤ)
    (hf : ∀ x y, D.dartCircle s x = D.dartCircle s y → f x = f y) :
    ∃! u, D.IsPotential χ s f u := by
  obtain ⟨u, hu, hw⟩ := exists_regionDecomposition h1 h2 s f hf
  have hb : ∀ x y, connSetoid D.edge (D.smooth (D.compState (D.checkerState χ)))
      (D.smooth (D.checkerState χ)) x y → D.pieceBase χ x = D.pieceBase χ y := fun x y h => by
    rw [pieceBase, pieceBase, Quotient.sound h]
  have hbb : ∀ x, D.pieceBase χ (D.pieceBase χ x) = D.pieceBase χ x := fun x =>
    hb _ _ (Quotient.mk_out x)
  have hW : D.regionSetoid (D.oppColouring χ) s ≤
      connSetoid D.edge (D.smooth (D.compState (D.checkerState χ))) (D.smooth (D.checkerState χ)) := by
    refine (regionSetoid_le_piece (χ := D.oppColouring χ) s).trans_eq ?_
    rw [checkerState_oppColouring, compState_compState, connSetoid_comm]
  refine ⟨fun x => u x - u (D.pieceBase χ x), ⟨fun x y h => ?_, fun x y h => ?_, fun x => ?_⟩,
    fun v hv => ?_⟩
  · show u x - u (D.pieceBase χ x) = u y - u (D.pieceBase χ y)
    rw [hu x y h, hb x y (regionSetoid_le_piece s h)]
  · show f x - (u x - u (D.pieceBase χ x)) = f y - (u y - u (D.pieceBase χ y))
    rw [hb x y (hW h)]
    linear_combination hw x y h
  · show u (D.pieceBase χ x) - u (D.pieceBase χ (D.pieceBase χ x)) = 0
    rw [hbb, sub_self]
  · funext x
    -- the difference is constant on every piece
    have hle : connSetoid D.edge (D.smooth (D.compState (D.checkerState χ)))
        (D.smooth (D.checkerState χ)) ≤ Setoid.ker fun z => v z - u z := by
      refine (piece_le_regionSetoid_sup s).trans (sup_le (fun x y h => ?_) fun x y h => ?_)
      · show v x - u x = v y - u y
        rw [hv.const x y h, hu x y h]
      · show v x - u x = v y - u y
        linear_combination hw x y h - hv.rest x y h
    have e : v (D.pieceBase χ x) - u (D.pieceBase χ x) = v x - u x := hle (Quotient.mk_out x)
    rw [hv.base] at e
    linear_combination -e

end PD

end Diagram
