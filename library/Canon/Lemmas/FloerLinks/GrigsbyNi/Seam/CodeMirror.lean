/-
The strand code with the smoothings of every crossing exchanged.
-/
import Canon.Lemmas.FloerLinks.GrigsbyNi.Slice.EdgeScalars
import Canon.Lemmas.Khovanov.CubeRelabel

/-!
# The mirror of a strand code

The mirror of a strand code smooths along the strands in the opposite states, so its circles are
those of the opposite states.  Its cube is the cube read backwards; exchanging the labels of the
circles without meetings makes that the transpose of the cube in annular degree `n`, so that the
top dimension is the same.

## Main results

* `FloerLinks.GrigsbyNi.Seam.StrandCode.mirror`, `rel_mirror`, `topIdeal_mirror`.
* `FloerLinks.GrigsbyNi.Seam.StrandCode.edgeCoeff_freeFlip`: the transpose of an edge.
* `FloerLinks.GrigsbyNi.Seam.StrandCode.topDim_mirror`: the top dimension of the mirror.
-/

open KhovanovB KhovanovB.CircleWeight KhovanovB.CubeCommutes Function

noncomputable section

namespace FloerLinks.GrigsbyNi.Seam.StrandCode

variable {n m : ℕ} (S : StrandCode n m)

/-- The code with the smoothings of every crossing exchanged. -/
def mirror : StrandCode n m where
  succ := S.succ
  oriented c := !S.oriented c

/-- The mirror has the segments of the code. -/
theorem inSeg_mirror (z : Node n m) : S.mirror.inSeg z = S.inSeg z := rfl

/-- The mirror of the mirror is the code. -/
theorem mirror_mirror : S.mirror.mirror = S := by
  cases S; simp [mirror]

/-- An elementary join in the mirror is one of the opposite state. -/
theorem link_of_link_mirror {s : Fin m → Bool} {z z' : Node n m} (h : S.mirror.Link s z z') :
    S.Link (fun c => !s c) z z' := by
  cases h with
  | hit j => exact .hit j
  | straight c b hc => exact .straight c b (by simp [hc, mirror])
  | turnedIn c hc => exact .turnedIn c fun e => hc (by simp [mirror, ← e])
  | turnedOut c hc => exact .turnedOut c fun e => hc (by simp [mirror, ← e])

/-- **The circles of the mirror are those of the opposite states.** -/
theorem rel_mirror (s : Fin m → Bool) (z z' : Node n m) :
    S.mirror.Rel s z z' ↔ S.Rel (fun c => !s c) z z' := by
  refine ⟨fun h => h.mono fun _ _ => S.link_of_link_mirror, fun h => h.mono fun a b hab => ?_⟩
  have hab' : S.mirror.mirror.Link (fun c => !s c) a b := by rwa [mirror_mirror]
  simpa using S.mirror.link_of_link_mirror hab'

/-- Two segments have one circle in the mirror as in the opposite state. -/
theorem circ_mirror_iff (s : Fin m → Bool) (z z' : Node n m) :
    S.mirror.circ s z = S.mirror.circ s z' ↔
      S.circ (fun c => !s c) z = S.circ (fun c => !s c) z' := by
  rw [circ_eq_iff, circ_eq_iff, rel_mirror]

/-- **The top ideal of the mirror is that of the opposite state.** -/
theorem topIdeal_mirror (K : Type*) [CommRing K] (s : Fin m → Bool) :
    S.mirror.topIdeal K s = S.topIdeal K fun c => !s c := by
  simp [topIdeal, rel_mirror]

/-- The meetings lie on different circles as in the opposite state. -/
theorem isTopState_mirror (s : Fin m → Bool) :
    S.mirror.IsTopState s ↔ S.IsTopState fun c => !s c := by
  simp only [IsTopState, Injective, circ_mirror_iff]

/-- An edge of the mirror is a merge or a split as the edge of the code that it reads
backwards. -/
theorem isMergeOrSplit_mirror {s : Fin m → Bool} {c : Fin m} (hc : s c = false)
    (h : S.IsMergeOrSplit (fun d => !update s c true d) c) : S.mirror.IsMergeOrSplit s c := by
  have ht : update (fun d => !update s c true d) c true = fun d => !s d := funext fun d => by
    rcases eq_or_ne d c with rfl | hd
    · simp [hc]
    · simp [update_of_ne hd]
  unfold IsMergeOrSplit at h
  rw [ht] at h
  simp only [IsMergeOrSplit, MergeOrSplit, Refines, inSeg_mirror, ne_eq, circ_mirror_iff]
  exact h.symm

/-- The circle of the opposite state that is a circle of the mirror. -/
def mirrorCircle (s : Fin m → Bool) : S.mirror.Circle s ≃ S.Circle fun c => !s c :=
  Quotient.congrRight (S.rel_mirror s)

/-- The circle of a segment keeps the segment. -/
theorem mirrorCircle_circ (s : Fin m → Bool) (z : Node n m) :
    S.mirrorCircle s (S.mirror.circ s z) = S.circ (fun c => !s c) z := rfl

/-- Circles of the mirror have the weights of their circles. -/
theorem circleWeight_mirrorCircle (s : Fin m → Bool) (C : S.mirror.Circle s) :
    circleWeight (S.mirror.circ s) weight C =
      circleWeight (S.circ fun c => !s c) weight (S.mirrorCircle s C) := by
  obtain ⟨z, rfl⟩ := S.mirror.circ_surjective s C
  simp only [circleWeight, mirrorCircle_circ]
  exact Finset.sum_congr rfl fun x _ => if_congr (S.circ_mirror_iff s x z) rfl rfl

/-- **Weights of circles stay bounded.** -/
theorem isBounded_mirror (h : S.IsBounded) : S.mirror.IsBounded := fun s C => by
  rw [circleWeight_mirrorCircle]
  exact h _ _

open scoped Classical in
/-- Exchange the labels of the circles without meetings. -/
def freeFlip (s : Fin m → Bool) : Equiv.Perm (S.Circle s → Bool) :=
  Involutive.toPerm (fun l C => if S.IsFree s C then !l C else l C)
    fun l => funext fun C => by by_cases h : S.IsFree s C <;> simp [h]

open scoped Classical in
/-- The exchanged label of a circle. -/
theorem freeFlip_apply (s : Fin m → Bool) (l : S.Circle s → Bool) (C : S.Circle s) :
    S.freeFlip s l C = if S.IsFree s C then !l C else l C := rfl

/-- A labelling with `1` on the circles of the meetings keeps this when the others are
exchanged. -/
theorem freeFlip_meeting (s : Fin m → Bool) (l : S.Circle s → Bool) (j : Fin n) :
    S.freeFlip s l (S.circ s (Sum.inl j)) = l (S.circ s (Sum.inl j)) := by
  classical
  rw [freeFlip_apply, if_neg fun h => h j rfl]

/-- **A merge between top states, read backwards with the labels of the free circles exchanged,
is the merge.** -/
theorem edgeCoeff_freeFlip_merge {s t : Fin m → Bool} {p q : Node n m}
    (h : Refines (S.circ s) (S.circ t) p q) (ht : S.IsTopState t) {l : S.Circle s → Bool}
    {l' : S.Circle t → Bool} (hl : ∀ j, l (S.circ s (Sum.inl j)) = false)
    (hl' : ∀ j, l' (S.circ t (Sum.inl j)) = false) :
    edgeCoeff (S.circ s) (S.circ t) p q mulCoeff comulCoeff (S.freeFlip s l) (S.freeFlip t l') =
      edgeCoeff (S.circ t) (S.circ s) p q mulCoeff comulCoeff l' l := by
  classical
  -- the free circles
  have hoff : ∀ z, S.circ s z ≠ S.circ s p → S.circ s z ≠ S.circ s q →
      (S.IsFree t (S.circ t z) ↔ S.IsFree s (S.circ s z)) := fun z h1 h2 => by
    refine forall_congr' fun j => not_congr ⟨fun e => ?_, h.of_fine_eq⟩
    exact ((h.2.2 _ _).1 e).resolve_right fun e' => e'.2.elim h1 h2
  have hon : S.IsFree t (S.circ t p) ↔
      S.IsFree s (S.circ s p) ∧ S.IsFree s (S.circ s q) := by
    simp only [IsFree, h.coarse_eq_iff, ne_eq, not_or, forall_and]
  have hone : S.IsFree s (S.circ s p) ∨ S.IsFree s (S.circ s q) := by
    by_contra hne
    simp only [not_or, IsFree, not_forall, ne_eq, not_not] at hne
    obtain ⟨⟨i, hi⟩, ⟨j, hj⟩⟩ := hne
    have hij : i = j := ht
      (((h.coarse_eq_iff _).2 (Or.inl hi)).trans ((h.coarse_eq_iff _).2 (Or.inr hj)).symm)
    exact h.1 (hi.symm.trans (hij ▸ hj))
  have hfalse : ∀ {s : Fin m → Bool} {l : S.Circle s → Bool} {z : Node n m},
      (∀ j, l (S.circ s (Sum.inl j)) = false) → ¬ S.IsFree s (S.circ s z) →
      l (S.circ s z) = false := fun {s l z} hl hz => by
    simp only [IsFree, not_forall, ne_eq, not_not] at hz
    obtain ⟨j, hj⟩ := hz
    rw [← hj, hl]
  have hm : mulCoeff (S.freeFlip s l (S.circ s p)) (S.freeFlip s l (S.circ s q))
      (S.freeFlip t l' (S.circ t p)) =
        comulCoeff (l' (S.circ t p)) (l (S.circ s p)) (l (S.circ s q)) := by
    simp only [freeFlip_apply, hon]
    by_cases h1 : S.IsFree s (S.circ s p) <;> by_cases h2 : S.IsFree s (S.circ s q)
    · simp only [h1, h2, and_self, if_true]
      generalize l (S.circ s p) = a; generalize l (S.circ s q) = b
      generalize l' (S.circ t p) = c; revert a b c; decide
    · simp only [h1, h2, and_false, if_true, if_false, hfalse hl h2,
        hfalse hl' fun h' => h2 (hon.1 h').2]
      generalize l (S.circ s p) = a; revert a; decide
    · simp only [h1, h2, false_and, if_true, if_false, hfalse hl h1,
        hfalse hl' fun h' => h1 (hon.1 h').1]
      generalize l (S.circ s q) = b; revert b; decide
    · exact absurd hone (by simp [h1, h2])
  unfold edgeCoeff
  rw [if_neg h.1, if_pos h.2.1, hm]
  refine if_congr (forall_congr' fun z => ?_) rfl rfl
  rw [← h.2.1, ne_eq (S.circ t z), h.coarse_eq_iff z, not_or]
  refine ⟨fun hz h3 _ => ?_, fun hz h1 h2 => ?_⟩
  · have e := hz h3.1 h3.2
    simp only [freeFlip_apply, hoff z h3.1 h3.2] at e
    split_ifs at e <;> simpa using e.symm
  · simp only [freeFlip_apply, hoff z h1 h2, hz ⟨h1, h2⟩ ⟨h1, h2⟩]

/-- **An edge between top states read backwards is the edge, with the labels of the free circles
exchanged.** -/
theorem edgeCoeff_freeFlip {s t : Fin m → Bool} {p q : Node n m}
    (h : MergeOrSplit (S.circ s) (S.circ t) p q) (hs : S.IsTopState s) (ht : S.IsTopState t)
    {l : S.Circle s → Bool} {l' : S.Circle t → Bool}
    (hl : ∀ j, l (S.circ s (Sum.inl j)) = false) (hl' : ∀ j, l' (S.circ t (Sum.inl j)) = false) :
    edgeCoeff (S.circ s) (S.circ t) p q mulCoeff comulCoeff (S.freeFlip s l) (S.freeFlip t l') =
      edgeCoeff (S.circ t) (S.circ s) p q mulCoeff comulCoeff l' l := by
  rcases h with h | h
  · exact S.edgeCoeff_freeFlip_merge h ht hl hl'
  · have := S.edgeCoeff_freeFlip_merge h hs (l := S.freeFlip t l') (l' := S.freeFlip s l)
      (fun j => by rw [freeFlip_meeting, hl']) fun j => by rw [freeFlip_meeting, hl]
    have hh : ∀ s (l : S.Circle s → Bool), S.freeFlip s (S.freeFlip s l) = l := fun s l =>
      funext fun C => by by_cases hC : S.IsFree s C <;> simp [freeFlip_apply, hC]
    rw [hh, hh] at this
    exact this.symm

/-- Exchanging the values of a state. -/
def oppositeState : Equiv.Perm (Fin m → Bool) :=
  Involutive.toPerm (fun s c => !s c) fun _ => funext fun _ => Bool.not_not _

/-- The generators of the mirror: the opposite state with the free labels exchanged. -/
def mirrorGen : S.mirror.Gen ≃ S.Gen :=
  Equiv.sigmaCongr oppositeState fun s =>
    ((S.mirrorCircle s).arrowCongr (Equiv.refl Bool)).trans (S.freeFlip fun c => !s c)

/-- The state of a generator of the mirror. -/
theorem mirrorGen_fst (x : S.mirror.Gen) : (S.mirrorGen x).1 = fun c => !x.1 c := rfl

/-- The label of the circle of a segment. -/
theorem mirrorGen_snd (x : S.mirror.Gen) :
    (S.mirrorGen x).2 =
      S.freeFlip (fun c => !x.1 c) (x.2 ∘ (S.mirrorCircle x.1).symm) := rfl

/-- Meetings keep their labels. -/
theorem mirrorGen_meeting (s : Fin m → Bool) (l : S.mirror.Circle s → Bool) (j : Fin n) :
    (l ∘ (S.mirrorCircle s).symm) (S.circ (fun c => !s c) (Sum.inl j)) =
      l (S.mirror.circ s (Sum.inl j)) := by
  rw [← mirrorCircle_circ, comp_apply, Equiv.symm_apply_apply]

/-- Top generators go to top generators. -/
theorem deg_mirrorGen_iff (hS : S.IsBounded) (x : S.mirror.Gen) :
    S.deg (S.mirrorGen x) = n ↔ S.mirror.deg x = n := by
  rw [S.mirror.deg_eq_iff (S.isBounded_mirror hS), S.deg_eq_iff hS]
  refine and_congr ?_ (forall_congr' fun j => ?_)
  · exact (S.isTopState_mirror x.1).symm
  · show S.freeFlip (fun c => !x.1 c) (x.2 ∘ (S.mirrorCircle x.1).symm)
      (S.circ (fun c => !x.1 c) (Sum.inl j)) = false ↔ _
    rw [freeFlip_meeting, mirrorGen_meeting]

/-- The sign gauge of a state: the sum of the indices of its ones. -/
def indexSign (s : Fin m → Bool) : ℤ := ∏ c : Fin m, if s c then (-1) ^ (c : ℕ) else 1

/-- The sign gauge is a sign. -/
theorem indexSign_mul_self (s : Fin m → Bool) : indexSign s * indexSign s = 1 := by
  rw [indexSign, ← Finset.prod_mul_distrib]
  exact Finset.prod_eq_one fun c _ => by split_ifs <;> simp [← mul_pow]

/-- The signs of an edge and of the opposite one differ by the gauge. -/
theorem edgeSign_opposite {s : Fin m → Bool} {c : Fin m} (hc : s c = false) :
    edgeSign s c =
      indexSign s * indexSign (update s c true) * edgeSign (fun d => !update s c true d) c := by
  have hup : indexSign (update s c true) = indexSign s * (-1) ^ (c : ℕ) := by
    rw [indexSign, indexSign, ← Finset.mul_prod_erase _ _ (Finset.mem_univ c),
      ← Finset.mul_prod_erase _ _ (Finset.mem_univ c), update_self, if_pos rfl, hc]
    rw [Finset.prod_congr rfl fun d hd => by
      rw [update_of_ne (Finset.ne_of_mem_erase hd)]]
    simp [mul_comm]
  have hopp : edgeSign (fun d => !update s c true d) c * edgeSign s c = (-1) ^ (c : ℕ) := by
    rw [edgeSign, edgeSign, ← pow_add]
    congr 1
    rw [← Finset.card_union_of_disjoint ?_]
    · conv_rhs => rw [← Fin.card_Iio c]
      congr 1
      ext d
      rcases eq_or_ne d c with rfl | hd
      · simp
      · simp [update_of_ne hd]
        cases s d <;> simp
    · rw [Finset.disjoint_filter]
      intro d _ h1 h2
      simp [update_of_ne h1.1.ne, h2.2] at h1
  rw [hup, ← mul_assoc, indexSign_mul_self, one_mul, ← hopp, mul_comm (edgeSign _ _) (edgeSign s c),
    mul_assoc, CubeRelabel.edgeSign_mul_self, mul_one]

/-- The unsigned edges of the mirror are those of the code read backwards. -/
theorem edgeEntry_mirror (hS : S.IsBounded)
    (hms : ∀ s c, s c = false → S.IsTopState s → S.IsTopState (update s c true) →
      S.IsMergeOrSplit s c) (c : Fin m) (x y : S.mirror.TopGen) :
    edgeEntry S.mirror.circ (fun c => S.mirror.inSeg (Sum.inr (c, false)))
        (fun c => Sum.inr (c, false)) mulCoeff comulCoeff c x.1 y.1 =
      edgeEntry S.circ (fun c => S.inSeg (Sum.inr (c, false))) (fun c => Sum.inr (c, false))
        mulCoeff comulCoeff c (S.mirrorGen y.1) (S.mirrorGen x.1) := by
  obtain ⟨⟨s, l⟩, hx⟩ := x
  obtain ⟨⟨t, l'⟩, hy⟩ := y
  have hiff : (s c = false ∧ t = update s c true) ↔
      ((!t c) = false ∧ (fun d => !s d) = update (fun d => !t d) c true) := by
    constructor
    · rintro ⟨h1, rfl⟩
      refine ⟨by simp, funext fun d => ?_⟩
      rcases eq_or_ne d c with rfl | hd
      · simp [h1]
      · simp [update_of_ne hd]
    · rintro ⟨h1, h2⟩
      have h3 : s c = false := by simpa using congrFun h2 c
      refine ⟨h3, funext fun d => ?_⟩
      rcases eq_or_ne d c with rfl | hd
      · simpa using h1
      · simpa [update_of_ne hd] using (congrFun h2 d).symm
  by_cases hcond : s c = false ∧ t = update s c true
  swap
  · exact (if_neg hcond).trans (if_neg fun h => hcond (hiff.2 h)).symm
  refine (if_pos hcond).trans (Eq.trans ?_ (if_pos (hiff.1 hcond)).symm)
  show edgeCoeff _ _ _ _ _ _ l l' = edgeCoeff (S.circ fun d => !t d) (S.circ fun d => !s d)
    (S.inSeg (Sum.inr (c, false))) (Sum.inr (c, false)) mulCoeff comulCoeff
    (S.mirrorGen ⟨t, l'⟩).2 (S.mirrorGen ⟨s, l⟩).2
  obtain ⟨hmx, hlx⟩ := (S.mirror.deg_eq_iff (S.isBounded_mirror hS) _).1 hx
  obtain ⟨hmy, hly⟩ := (S.mirror.deg_eq_iff (S.isBounded_mirror hS) _).1 hy
  have hT : S.IsTopState fun d => !t d := (S.isTopState_mirror t).1 hmy
  have hT' : S.IsTopState fun d => !s d := (S.isTopState_mirror s).1 hmx
  have hmsedge := hms _ c (hiff.1 hcond).1 hT (by rw [← (hiff.1 hcond).2]; exact hT')
  unfold IsMergeOrSplit at hmsedge
  rw [← (hiff.1 hcond).2] at hmsedge
  rw [mirrorGen_snd, mirrorGen_snd, S.edgeCoeff_freeFlip hmsedge hT hT'
    (fun j => by rw [mirrorGen_meeting]; exact hly j)
    fun j => by rw [mirrorGen_meeting]; exact hlx j]
  have hlab : ∀ (s : Fin m → Bool) (l : S.mirror.Circle s → Bool) (z : Node n m),
      (l ∘ (S.mirrorCircle s).symm) (S.circ (fun d => !s d) z) = l (S.mirror.circ s z) :=
    fun s l z => by rw [← mirrorCircle_circ, comp_apply, Equiv.symm_apply_apply]
  simp only [edgeCoeff, hlab, inSeg_mirror, ne_eq, circ_mirror_iff]

/-- The matrix of the mirror is the transpose, up to signs of the states. -/
theorem topMatrix_mirror (hS : S.IsBounded)
    (hms : ∀ s c, s c = false → S.IsTopState s → S.IsTopState (update s c true) →
      S.IsMergeOrSplit s c) (x y : S.mirror.TopGen) :
    S.mirror.topMatrix x y = indexSign x.1.1 * indexSign y.1.1 *
      S.topMatrix ⟨S.mirrorGen y.1, (S.deg_mirrorGen_iff hS _).2 y.2⟩
        ⟨S.mirrorGen x.1, (S.deg_mirrorGen_iff hS _).2 x.2⟩ := by
  simp only [topMatrix, Matrix.of_apply, cubeIncidence_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [S.edgeEntry_mirror hS hms c x y]
  by_cases hcond : x.1.1 c = false ∧ y.1.1 = update x.1.1 c true
  · obtain ⟨hc, hy⟩ := hcond
    rw [edgeSign_opposite hc, ← hy, mirrorGen_fst]
    ring
  · rw [← S.edgeEntry_mirror hS hms c x y, edgeEntry, if_neg hcond]
    simp

/-- **The mirror has the same top dimension.** -/
theorem topDim_mirror (K : Type*) [Field K] (hS : S.IsBounded)
    (hms : ∀ s c, s c = false → S.IsTopState s → S.IsTopState (update s c true) →
      S.IsMergeOrSplit s c) : S.mirror.topDim K = S.topDim K := by
  classical
  let e : S.mirror.TopGen ≃ S.TopGen :=
    S.mirrorGen.subtypeEquiv fun x => (S.deg_mirrorGen_iff hS x).symm
  let sign : S.mirror.TopGen → K := fun x => (indexSign x.1.1 : K)
  have hsq : ∀ x, sign x * sign x = 1 := fun x => by
    simp only [sign, ← Int.cast_mul, indexSign_mul_self, Int.cast_one]
  have hunit : IsUnit (Matrix.diagonal sign).det := by
    rw [Matrix.det_diagonal]
    exact IsUnit.prod_iff.2 fun x _ => ⟨⟨sign x, sign x, hsq x, hsq x⟩, rfl⟩
  have hM : S.mirror.topMatrix.map (fun z => (z : K)) = Matrix.diagonal sign *
      ((S.topMatrix.map fun z => (z : K)).transpose.submatrix e e) * Matrix.diagonal sign := by
    refine Matrix.ext fun x y => ?_
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.map_apply, Matrix.submatrix_apply,
      Matrix.transpose_apply, Matrix.map_apply, S.topMatrix_mirror hS hms]
    push_cast
    show (indexSign x.1.1 : K) * _ * _ = sign x * _ * sign y
    simp only [sign]
    rw [mul_right_comm]
    rfl
  unfold topDim
  rw [Fintype.card_congr e, hM, Matrix.rank_mul_eq_left_of_isUnit_det _ _ hunit,
    Matrix.rank_mul_eq_right_of_isUnit_det _ _ hunit, Matrix.rank_submatrix,
    Matrix.rank_transpose]

end FloerLinks.GrigsbyNi.Seam.StrandCode

end
