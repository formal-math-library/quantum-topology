/-
Two turned smoothings join two circles, and the code read backwards has the same top dimension.
-/
import Canon.Lemmas.FloerLinks.GrigsbyNi.Seam.StrandCode
import Canon.Lemmas.Khovanov.CubeRelabel
import Mathlib.Algebra.Field.ZMod

/-!
# Strand codes read backwards

In a strand code every segment has two ends, so an even number of the four ends at a crossing
lies on a circle with that crossing cut out.  Hence changing a smoothing at two different circles
joins them.  The code with all strands reversed has the same cube up to the names of the two
segments at each crossing, hence the same top dimension.

## Main results

* `FloerLinks.GrigsbyNi.Seam.StrandCode.merge`: joining.
* `FloerLinks.GrigsbyNi.Seam.StrandCode.reverse`, `topDim_reverse`, `isBounded_reverse`.
-/

open KhovanovB KhovanovB.CircleWeight Function Relation

noncomputable section

namespace FloerLinks.GrigsbyNi.Seam.StrandCode

variable {n m : ℕ} (S : StrandCode n m)

/-- The joins of a state away from one crossing. -/
inductive CutLink (s : Fin m → Bool) (c : Fin m) : Node n m → Node n m → Prop
  /-- The joins at meetings. -/
  | hit (j : Fin n) : CutLink s c (S.inSeg (Sum.inl j)) (Sum.inl j)
  /-- The straight joins at the other crossings. -/
  | straight (d : Fin m) (b : Bool) (hd : d ≠ c) (h : s d = S.oriented d) :
      CutLink s c (S.inSeg (Sum.inr (d, b))) (Sum.inr (d, !b))
  /-- The turned joins of segments that end at the other crossings. -/
  | turnedIn (d : Fin m) (hd : d ≠ c) (h : s d ≠ S.oriented d) :
      CutLink s c (S.inSeg (Sum.inr (d, true))) (S.inSeg (Sum.inr (d, false)))
  /-- The turned joins of segments that start at the other crossings. -/
  | turnedOut (d : Fin m) (hd : d ≠ c) (h : s d ≠ S.oriented d) :
      CutLink s c (Sum.inr (d, true)) (Sum.inr (d, false))

/-- Joins away from a crossing are joins in the states that agree there. -/
theorem rel_of_cutLink {s t : Fin m → Bool} {c : Fin m} (hst : ∀ d, d ≠ c → t d = s d)
    {z z' : Node n m} (h : EqvGen (S.CutLink s c) z z') : S.Rel t z z' := by
  induction h with
  | rel a b hab =>
    cases hab with
    | hit j => exact .rel _ _ (.hit j)
    | straight d b hd h => exact .rel _ _ (.straight d b ((hst d hd).trans h))
    | turnedIn d hd h => exact .rel _ _ (.turnedIn d (by rwa [hst d hd]))
    | turnedOut d hd h => exact .rel _ _ (.turnedOut d (by rwa [hst d hd]))
  | refl => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact .trans _ _ _ ih₁ ih₂

/-- **An even number of the ends at a crossing is on each class of the joins away from it.** -/
theorem even_ends (s : Fin m → Bool) (c : Fin m) (p : Node n m → ZMod 2)
    (hp : ∀ z z', S.CutLink s c z z' → p z = p z') :
    ∑ b : Bool, (p (Sum.inr (c, b)) + p (S.inSeg (Sum.inr (c, b)))) = 0 := by
  classical
  have hall : ∑ z : Node n m, (p z + p (S.inSeg z)) = 0 := by
    rw [Finset.sum_add_distrib,
      show ∑ z, p (S.inSeg z) = ∑ z, p z from Equiv.sum_comp S.succ.symm p,
      CharTwo.add_self_eq_zero]
  rw [Fintype.sum_sum_type, Finset.sum_eq_zero fun j _ => ?_, zero_add, Fintype.sum_prod_type,
    Finset.sum_eq_single c (fun d _ hd => ?_) (by simp)] at hall
  · exact hall
  · by_cases h : s d = S.oriented d
    · have h1 := hp _ _ (.straight d true hd h)
      have h2 := hp _ _ (.straight d false hd h)
      simp only [Bool.not_true, Bool.not_false] at h1 h2
      rw [Fintype.sum_bool, h1, h2]
      rw [show p (Sum.inr (d, true)) + p (Sum.inr (d, false)) +
        (p (Sum.inr (d, false)) + p (Sum.inr (d, true))) =
          (p (Sum.inr (d, true)) + p (Sum.inr (d, false))) +
            (p (Sum.inr (d, true)) + p (Sum.inr (d, false))) by ring, CharTwo.add_self_eq_zero]
    · have h1 := hp _ _ (.turnedIn d hd h)
      have h2 := hp _ _ (.turnedOut d hd h)
      rw [Fintype.sum_bool, h1, h2, CharTwo.add_self_eq_zero]
  · rw [← hp _ _ (.hit j), CharTwo.add_self_eq_zero]

/-- The segments at a crossing in one class with the segment that ends there. -/
theorem exists_cutLink (s : Fin m → Bool) (c : Fin m) :
    EqvGen (S.CutLink s c) (S.inSeg (Sum.inr (c, false))) (S.inSeg (Sum.inr (c, true))) ∨
      EqvGen (S.CutLink s c) (S.inSeg (Sum.inr (c, false))) (Sum.inr (c, true)) ∨
        EqvGen (S.CutLink s c) (S.inSeg (Sum.inr (c, false))) (Sum.inr (c, false)) := by
  classical
  by_contra hno
  simp only [not_or] at hno
  obtain ⟨h1, h2, h3⟩ := hno
  set z₀ := S.inSeg (Sum.inr (c, false))
  have := S.even_ends s c (fun z => if EqvGen (S.CutLink s c) z₀ z then 1 else 0) fun z z' h =>
    if_congr ⟨fun e => e.trans _ _ _ (.rel _ _ h), fun e => e.trans _ _ _ (.symm _ _ (.rel _ _ h))⟩
      rfl rfl
  simp [h1, h2, h3, EqvGen.refl, z₀] at this

/-- **Changing a smoothing at two circles joins them.** -/
theorem merge {s : Fin m → Bool} {c : Fin m} (hc : s c = false)
    (h : S.circ s (S.inSeg (Sum.inr (c, false))) ≠ S.circ s (Sum.inr (c, false))) :
    S.circ (update s c true) (S.inSeg (Sum.inr (c, false))) =
      S.circ (update s c true) (Sum.inr (c, false)) := by
  rw [Ne, S.circ_eq_iff] at h
  rw [S.circ_eq_iff]
  set t := update s c true
  have hst : ∀ d, d ≠ c → t d = s d := fun d hd => update_of_ne hd _ _
  have hss : ∀ d, d ≠ c → s d = s d := fun _ _ => rfl
  have hne : t c ≠ s c := by simp [t, hc]
  have hflip : t c = S.oriented c ↔ ¬ s c = S.oriented c := by
    rw [show t c = !s c by simp [t, hc]]
    cases s c <;> cases S.oriented c <;> simp
  rcases S.exists_cutLink s c with hA | hA | hA
  · by_cases ho : s c = S.oriented c
    · -- the segment that ends beside it goes straight to the one that starts here
      refine absurd (.trans _ _ _ (S.rel_of_cutLink hss hA) (.rel _ _ ?_)) h
      simpa using Link.straight (S := S) (s := s) c true ho
    · refine .trans _ _ _ (S.rel_of_cutLink hst hA) (.rel _ _ ?_)
      simpa using Link.straight (S := S) (s := t) c true (hflip.2 ho)
  · by_cases ho : s c = S.oriented c
    · refine .trans _ _ _ (S.rel_of_cutLink hst hA) (.rel _ _ ?_)
      exact Link.turnedOut c fun e => hflip.1 e ho
    · exact absurd (.trans _ _ _ (S.rel_of_cutLink hss hA) (.rel _ _ (Link.turnedOut c ho))) h
  · exact absurd (S.rel_of_cutLink hss hA) h

/-- The code with every strand reversed. -/
def reverse : StrandCode n m where
  succ := S.succ.symm
  oriented := S.oriented

/-- The segment before a node of the reversed code. -/
theorem inSeg_reverse (z : Node n m) : S.reverse.inSeg z = S.succ z := rfl

/-- A join is the join of the reversed segments. -/
theorem rel_reverse_of_link {s : Fin m → Bool} {z z' : Node n m} (h : S.Link s z z') :
    S.reverse.Rel s (S.succ z) (S.succ z') := by
  cases h with
  | hit j =>
    rw [S.succ_inSeg]
    exact .symm _ _ (.rel _ _ (Link.hit (S := S.reverse) j))
  | straight c b hc =>
    rw [S.succ_inSeg]
    have := Link.straight (S := S.reverse) (s := s) c (!b) hc
    rw [Bool.not_not] at this
    exact .symm _ _ (.rel _ _ this)
  | turnedIn c hc =>
    rw [S.succ_inSeg, S.succ_inSeg]
    exact .rel _ _ (Link.turnedOut (S := S.reverse) c hc)
  | turnedOut c hc => exact .rel _ _ (Link.turnedIn (S := S.reverse) c hc)

/-- Joined segments are joined when reversed. -/
theorem rel_reverse {s : Fin m → Bool} {z z' : Node n m} (h : S.Rel s z z') :
    S.reverse.Rel s (S.succ z) (S.succ z') := by
  induction h with
  | rel a b hab => exact S.rel_reverse_of_link hab
  | refl => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact .trans _ _ _ ih₁ ih₂

/-- The circles of the reversed code. -/
theorem circ_reverse_iff (s : Fin m → Bool) (z z' : Node n m) :
    S.circ s z = S.circ s z' ↔ S.reverse.circ s (S.succ z) = S.reverse.circ s (S.succ z') := by
  rw [S.circ_eq_iff, S.reverse.circ_eq_iff]
  refine ⟨S.rel_reverse, fun h => ?_⟩
  have := S.reverse.rel_reverse h
  rwa [show S.reverse.succ (S.succ z) = z from S.succ.symm_apply_apply z,
    show S.reverse.succ (S.succ z') = z' from S.succ.symm_apply_apply z'] at this

/-- The segments of a meeting share their circle. -/
theorem circ_inSeg_inl (s : Fin m → Bool) (j : Fin n) :
    S.circ s (S.inSeg (Sum.inl j)) = S.circ s (Sum.inl j) :=
  S.circ_eq_iff.2 (.rel _ _ (.hit j))

/-- The circles of the reversed code, in the form that relabelling takes. -/
theorem circ_reverse_relabel (s : Fin m → Bool) (z z' : Node n m) :
    S.circ s z = S.circ s z' ↔
      S.reverse.circ (CubeRelabel.relabelState (Equiv.refl (Fin m)) s) (S.succ z) =
        S.reverse.circ (CubeRelabel.relabelState (Equiv.refl (Fin m)) s) (S.succ z') :=
  S.circ_reverse_iff s z z'

/-- The generators of the two codes correspond. -/
def reverseEquiv : S.Gen ≃ S.reverse.Gen :=
  CubeRelabel.enhancedEquiv S.circ S.reverse.circ (Equiv.refl _) S.succ S.circ_surjective
    S.reverse.circ_surjective S.succ.surjective S.circ_reverse_relabel

/-- Corresponding circles have equal weights. -/
theorem circleWeight_reverse (s : Fin m → Bool) (C : S.Circle s) :
    circleWeight (S.reverse.circ (CubeRelabel.relabelState (Equiv.refl (Fin m)) s)) weight
        (CubeRelabel.circleEquiv S.circ S.reverse.circ (Equiv.refl _) S.succ S.circ_surjective
          S.reverse.circ_surjective S.succ.surjective S.circ_reverse_relabel s C) =
      circleWeight (S.circ s) weight C := by
  obtain ⟨z, rfl⟩ := S.circ_surjective s C
  rw [S.circleWeight_eq_sum]
  refine (S.reverse.circleWeight_eq_sum _ _).trans (Finset.sum_congr rfl fun j _ =>
    if_congr ?_ rfl rfl)
  have he := CubeRelabel.equivOfSurjective_apply (S.circ s)
    (fun y => S.reverse.circ (CubeRelabel.relabelState (Equiv.refl (Fin m)) s) (S.succ y))
    (S.circ_surjective s) ((S.reverse.circ_surjective _).comp S.succ.surjective)
    (S.circ_reverse_relabel s) z
  rw [show CubeRelabel.circleEquiv S.circ S.reverse.circ (Equiv.refl _) S.succ S.circ_surjective
    S.reverse.circ_surjective S.succ.surjective S.circ_reverse_relabel s (S.circ s z) =
      _ from he, S.circ_reverse_relabel, ← S.reverse.circ_inSeg_inl, S.inSeg_reverse]

/-- **Weights of circles stay bounded.** -/
theorem isBounded_reverse (h : S.IsBounded) : S.reverse.IsBounded := by
  intro s C
  suffices key : ∀ C : S.reverse.Circle (CubeRelabel.relabelState (Equiv.refl (Fin m)) s),
      |circleWeight (S.reverse.circ (CubeRelabel.relabelState (Equiv.refl (Fin m)) s)) weight C| ≤ 1
    from key C
  intro C
  obtain ⟨D, rfl⟩ := (CubeRelabel.circleEquiv S.circ S.reverse.circ (Equiv.refl _) S.succ
    S.circ_surjective S.reverse.circ_surjective S.succ.surjective S.circ_reverse_relabel
    s).surjective C
  exact (S.circleWeight_reverse s D).symm ▸ h s D

/-- Corresponding generators have one degree. -/
theorem deg_reverseEquiv (x : S.Gen) : S.reverse.deg (S.reverseEquiv x) = S.deg x := by
  symm
  refine Fintype.sum_equiv (CubeRelabel.circleEquiv S.circ S.reverse.circ (Equiv.refl _) S.succ
    S.circ_surjective S.reverse.circ_surjective S.succ.surjective S.circ_reverse_relabel x.1) _ _
    fun C => ?_
  rw [show circleWeight (S.reverse.circ (S.reverseEquiv x).1) weight _ = _ from
    S.circleWeight_reverse x.1 C]
  refine congrArg (fun b => _ * labelSign b) ?_
  exact (congrArg x.2 (Equiv.symm_apply_apply _ C)).symm

/-- **Reversing all strands keeps the top dimension.** -/
theorem topDim_reverse (K : Type*) [Field K] : S.reverse.topDim K = S.topDim K := by
  let e : S.TopGen ≃ S.reverse.TopGen :=
    S.reverseEquiv.subtypeEquiv fun x => by rw [S.deg_reverseEquiv]
  have hM : S.reverse.topMatrix.submatrix e e = S.topMatrix := Matrix.ext fun x y => by
    refine (CubeRelabel.cubeIncidence_enhancedEquiv S.circ_surjective S.reverse.circ_surjective
      S.succ.surjective S.circ_reverse_relabel (fun c => S.inSeg (Sum.inr (c, false)))
      (fun c => Sum.inr (c, false)) (fun c => S.reverse.inSeg (Sum.inr (c, false)))
      (fun c => Sum.inr (c, false)) CubeCommutes.mulCoeff CubeCommutes.comulCoeff
      CubeRelabel.mulCoeff_comm CubeRelabel.comulCoeff_comm
      (fun s c => Or.inr ⟨?_, ?_⟩) (fun s c hc hne => S.merge hc hne) x.1 y.1).trans ?_
    · simp [inSeg_reverse]
    · simp [S.succ_inSeg]
    · have h1 : ∀ s : Fin m → Bool, CubeRelabel.reorderSign (Equiv.refl (Fin m)) s = 1 :=
          fun s => by
        have h0 : CubeRelabel.inversions (Equiv.refl (Fin m)) s = 0 :=
          Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun p _ hp =>
            lt_asymm hp.1 hp.2.2.2)
        rw [CubeRelabel.reorderSign, h0, pow_zero]
      rw [h1, h1, one_mul, one_mul]
      rfl
  unfold topDim
  rw [← Fintype.card_congr e, ← hM, ← Matrix.submatrix_map, Matrix.rank_submatrix]

end FloerLinks.GrigsbyNi.Seam.StrandCode
