import Canon.Lemmas.Diagram.Iso
import Canon.Lemmas.Khovanov.Torsion.ExtremeEdge
import Canon.Lemmas.Khovanov.Torsion.Pairing

/-!
# The mirror image transposes the Khovanov differential

An enhanced state of a code gives one of the mirror image, with the opposite smoothing at every
crossing and the opposite label on every circle.  This bijection turns the matrix of the
differential into its transpose, up to a sign for each state, so a pairing modulo four passes
between a code and its mirror image.

## Main statements

* `KhovanovB.isMergeSplit_mirror`: the cube of the mirror image merges or splits.
* `KhovanovB.incidence_mirrorState`: the transpose.
* `KhovanovB.hasTwoTorsionPairing_of_mirror`: a pairing of the mirror image gives one of the code.
-/

namespace KhovanovB

open Diagram CubeCommutes

variable {D : PD}

/-- Two darts lie on one circle of a state of the mirror image exactly when they lie on one
circle of the opposite state of the code. -/
theorem dartCircle_mirror_eq_iff {s t : D.State} (h : ∀ c, t c = !s c) (a b : D.Dart) :
    D.mirror.dartCircle s a = D.mirror.dartCircle s b ↔ D.dartCircle t a = D.dartCircle t b := by
  have ht : t = fun c => !s c := funext h
  subst ht
  have e : D.mirror.smoothPerm s = D.smoothPerm fun c => !s c := D.mirror_smoothPerm s
  refine (D.mirror.dartCircle_eq_iff s a b).trans (Iff.trans ?_ (D.dartCircle_eq_iff _ a b).symm)
  exact iff_of_eq (congrArg (fun f => InvolutionPair.CircleRel D.edgePerm f a b) e)

/-- Two arcs lie on one circle of a state of the mirror image exactly when they lie on one circle
of the opposite state of the code. -/
theorem circleOf_mirror_eq_iff {s t : D.State} (h : ∀ c, t c = !s c) (a b : D.Edge) :
    D.mirror.circleOf s a = D.mirror.circleOf s b ↔ D.circleOf t a = D.circleOf t b := by
  rcases a with ⟨⟨a⟩⟩ | a <;> rcases b with ⟨⟨b⟩⟩ | b
  · exact dartCircle_mirror_eq_iff h a b
  · exact ⟨fun e => absurd e (D.mirror.dartCircle_ne_loopCircle s a b),
      fun e => absurd e (D.dartCircle_ne_loopCircle t a b)⟩
  · exact ⟨fun e => absurd e.symm (D.mirror.dartCircle_ne_loopCircle s b a),
      fun e => absurd e.symm (D.dartCircle_ne_loopCircle t b a)⟩
  · exact ⟨fun e => congrArg (fun l => D.circleOf t (Sum.inr l))
        (D.mirror.loopCircle_injective s e),
      fun e => congrArg (fun l => D.mirror.circleOf s (Sum.inr l)) (D.loopCircle_injective t e)⟩

/-- The cube of the mirror image merges or splits when the cube of the code does. -/
theorem isMergeSplit_mirror (hD : IsMergeSplit D) : IsMergeSplit D.mirror := by
  have key : ∀ (s : D.State) (c : D.Crossing), s c = false →
      MergeOrSplit (D.mirror.circleOf s) (D.mirror.circleOf (Function.update s c true))
        (D.edgeOf (c, 0)) (D.edgeOf (c, 2)) := by
    intro s c hs
    have hs' : Function.update (fun k => !s k : D.State) c false c = false :=
      Function.update_self ..
    have h1 : ∀ k, Function.update (fun k => !s k : D.State) c false k =
        !(Function.update s c true k) := by
      intro k
      by_cases hk : k = c
      · subst hk; rw [Function.update_self, Function.update_self]; rfl
      · rw [Function.update_of_ne hk, Function.update_of_ne hk]
    have h2 : ∀ k, Function.update (Function.update (fun k => !s k : D.State) c false) c true k =
        !s k := by
      intro k
      rw [Function.update_idem]
      by_cases hk : k = c
      · subst hk; rw [Function.update_self, hs]; rfl
      · rw [Function.update_of_ne hk]
    have e1 := circleOf_mirror_eq_iff (D := D) h1
    have e2 := circleOf_mirror_eq_iff (D := D) h2
    rcases hD _ c hs' with ⟨a, b, h⟩ | ⟨a, b, h⟩
    · refine Or.inr ⟨fun e => a ((e1 _ _).1 e), (e2 _ _).2 b, fun u v => ?_⟩
      exact (e2 u v).trans ((h u v).trans (or_congr (e1 u v).symm
        (and_congr (or_congr (e1 u _).symm (e1 u _).symm)
          (or_congr (e1 v _).symm (e1 v _).symm))))
    · refine Or.inl ⟨fun e => a ((e2 _ _).1 e), (e1 _ _).2 b, fun u v => ?_⟩
      exact (e1 u v).trans ((h u v).trans (or_congr (e2 u v).symm
        (and_congr (or_congr (e2 u _).symm (e2 u _).symm)
          (or_congr (e2 v _).symm (e2 v _).symm))))
  exact key

/-- The enhanced state of the mirror image with the opposite smoothing at every crossing and the
opposite label on every circle. -/
def mirrorState (x : EnhancedState D) : EnhancedState D.mirror where
  state := (fun c => !x.state c : D.State)
  label := Sum.elim (fun d => !x.label (D.dartCircle x.state d.1))
    (fun l => !x.label (D.loopCircle x.state l))

/-- The label of `mirrorState x` on the circle through a dart. -/
theorem mirrorState_label_dartCircle (x : EnhancedState D) (d : D.Dart) :
    (mirrorState x).label (D.mirror.dartCircle (mirrorState x).state d) =
      !x.label (D.dartCircle x.state d) := by
  have h : D.dartCircle x.state (D.mirror.circleRoot (mirrorState x).state d) =
      D.dartCircle x.state d := by
    refine (dartCircle_mirror_eq_iff (s := fun c => !x.state c) (t := x.state)
      (fun c => (Bool.not_not _).symm) _ _).1 ?_
    exact (D.mirror.dartCircle_eq_iff_circleSetoid _ _ _).2
      (Setoid.symm' _ (D.mirror.circleSetoid_circleRoot _ d))
  exact congrArg (fun C => !x.label C) h

/-- The label of `mirrorState x` on a component without crossings. -/
theorem mirrorState_label_loopCircle (x : EnhancedState D) (l : Fin D.loops) :
    (mirrorState x).label (D.mirror.loopCircle (mirrorState x).state l) =
      !x.label (D.loopCircle x.state l) :=
  rfl

/-- The passage to the mirror image is injective. -/
theorem mirrorState_injective : Function.Injective (mirrorState (D := D)) := by
  intro x y h
  obtain ⟨h1, h2, h3⟩ := (EnhancedState.eq_iff_label _ _).1 h
  refine (EnhancedState.eq_iff_label _ _).2
    ⟨funext fun c => Bool.not_inj (congrFun h1 c), fun d => ?_, fun l => ?_⟩
  · have := h2 d
    rw [mirrorState_label_dartCircle, mirrorState_label_dartCircle] at this
    exact Bool.not_inj this
  · have := h3 l
    rw [mirrorState_label_loopCircle, mirrorState_label_loopCircle] at this
    exact Bool.not_inj this

/-- Every enhanced state of the mirror image comes from one of the code. -/
theorem mirrorState_surjective : Function.Surjective (mirrorState (D := D)) := by
  intro y
  obtain ⟨x, hx⟩ : ∃ x : EnhancedState D, x = ⟨fun c => !y.state c,
      Sum.elim (fun d => !y.label (D.mirror.dartCircle y.state d.1))
        (fun l => !y.label (D.mirror.loopCircle y.state l))⟩ := ⟨_, rfl⟩
  refine ⟨x, ?_⟩
  refine (EnhancedState.eq_iff_label _ _).2
    ⟨by subst hx; exact funext fun c => Bool.not_not _, fun d => ?_, fun l => ?_⟩
  · refine (mirrorState_label_dartCircle x d).trans ?_
    subst hx
    refine (Bool.not_not _).trans (congrArg y.label ?_)
    refine (dartCircle_mirror_eq_iff (D := D) (s := y.state) (t := fun c => !y.state c) (fun _ => rfl) _ _).2 ?_
    exact (D.dartCircle_eq_iff_circleSetoid _ _ _).2
      (Setoid.symm' _ (D.circleSetoid_circleRoot _ d))
  · refine (mirrorState_label_loopCircle x l).trans ?_
    subst hx
    exact Bool.not_not _

/-- The edge map at a merge. -/
theorem edgeIncidence_of_merge {Q : PD} {c : Q.Crossing} {x y : EnhancedState Q}
    (hc : x.state c = false) (hy : y.state = Function.update x.state c true)
    (hd : ∀ d : Q.Dart, Q.dartCircle x.state d ≠ Q.dartCircle x.state (c, 0) →
      Q.dartCircle x.state d ≠ Q.dartCircle x.state (c, 2) →
      y.label (Q.dartCircle y.state d) = x.label (Q.dartCircle x.state d))
    (hl : ∀ l, y.label (Q.loopCircle y.state l) = x.label (Q.loopCircle x.state l))
    (hne : Q.dartCircle x.state (c, 0) ≠ Q.dartCircle x.state (c, 2))
    (he : Q.dartCircle y.state (c, 0) = Q.dartCircle y.state (c, 2)) :
    edgeIncidence mulCoeff comulCoeff Q c x y =
      mulCoeff (x.label (Q.dartCircle x.state (c, 0))) (x.label (Q.dartCircle x.state (c, 2)))
        (y.label (Q.dartCircle y.state (c, 0))) := by
  rw [edgeIncidence, if_pos ⟨hc, hy, hd, hl⟩, if_pos ⟨hne, he⟩]

/-- The edge map at a split. -/
theorem edgeIncidence_of_split {Q : PD} {c : Q.Crossing} {x y : EnhancedState Q}
    (hc : x.state c = false) (hy : y.state = Function.update x.state c true)
    (hd : ∀ d : Q.Dart, Q.dartCircle x.state d ≠ Q.dartCircle x.state (c, 0) →
      Q.dartCircle x.state d ≠ Q.dartCircle x.state (c, 2) →
      y.label (Q.dartCircle y.state d) = x.label (Q.dartCircle x.state d))
    (hl : ∀ l, y.label (Q.loopCircle y.state l) = x.label (Q.loopCircle x.state l))
    (he : Q.dartCircle x.state (c, 0) = Q.dartCircle x.state (c, 2))
    (hne : Q.dartCircle y.state (c, 0) ≠ Q.dartCircle y.state (c, 2)) :
    edgeIncidence mulCoeff comulCoeff Q c x y =
      comulCoeff (x.label (Q.dartCircle x.state (c, 0))) (y.label (Q.dartCircle y.state (c, 0)))
        (y.label (Q.dartCircle y.state (c, 2))) := by
  rw [edgeIncidence, if_pos ⟨hc, hy, hd, hl⟩, if_neg fun h => h.1 he, if_pos ⟨he, hne⟩]

/-- The edge map vanishes unless the states differ at its crossing and the other labels agree. -/
theorem edgeIncidence_eq_zero {Q : PD} {c : Q.Crossing} {x y : EnhancedState Q}
    (h : ¬ (x.state c = false ∧ y.state = Function.update x.state c true ∧
      (∀ d : Q.Dart, Q.dartCircle x.state d ≠ Q.dartCircle x.state (c, 0) →
        Q.dartCircle x.state d ≠ Q.dartCircle x.state (c, 2) →
        y.label (Q.dartCircle y.state d) = x.label (Q.dartCircle x.state d)) ∧
      ∀ l, y.label (Q.loopCircle y.state l) = x.label (Q.loopCircle x.state l))) :
    edgeIncidence mulCoeff comulCoeff Q c x y = 0 :=
  if_neg h

/-- The sign of a state that turns the edge signs of the mirror image into those of the code. -/
def mirrorSign (s : D.State) : ℤ := ∏ k : D.Crossing, if s k = true then (-1) ^ k.val else 1

/-- The sign of a state squares to one. -/
theorem mirrorSign_mul_self (s : D.State) : mirrorSign s * mirrorSign s = 1 := by
  rw [mirrorSign, ← Finset.prod_mul_distrib]
  refine Finset.prod_eq_one fun k _ => ?_
  split
  · rw [← mul_pow]; norm_num
  · norm_num

/-- The edge signs of the mirror image. -/
theorem edgeSign_mirror {s : D.State} {c : D.Crossing} (hs : s c = false) :
    edgeSign (D := D.mirror) (fun k => !Function.update s c true k) c =
      mirrorSign s * mirrorSign (Function.update s c true) * edgeSign s c := by
  have hp : mirrorSign s * mirrorSign (Function.update s c true) = (-1) ^ c.val := by
    rw [mirrorSign, mirrorSign, ← Finset.prod_mul_distrib, Fintype.prod_eq_single c]
    · rw [Function.update_self, hs]; simp
    · intro k hk
      rw [Function.update_of_ne hk]
      split
      · rw [← mul_pow]; norm_num
      · norm_num
  have hcard : (Finset.univ.filter fun k : D.Crossing =>
        k < c ∧ (!Function.update s c true k) = true).card +
      (Finset.univ.filter fun k : D.Crossing => k < c ∧ s k = true).card = c.val := by
    rw [← Finset.card_union_of_disjoint]
    · rw [← Fin.card_Iio c]
      congr 1
      ext k
      by_cases hk : k < c
      · rw [Finset.mem_union]
        cases hsk : s k <;> simp [hk, hsk, Function.update_of_ne hk.ne]
      · simp [hk]
    · rw [Finset.disjoint_filter]
      rintro k - ⟨hk, h⟩ ⟨-, h'⟩
      rw [Function.update_of_ne hk.ne, h'] at h
      exact Bool.false_ne_true h
  rw [hp]
  change (-1 : ℤ) ^ (Finset.univ.filter fun k : D.Crossing =>
      k < c ∧ (!Function.update s c true k) = true).card = _ * (-1 : ℤ) ^ _
  rw [← hcard, ← pow_add, add_assoc, pow_add]
  simp [← two_mul, pow_mul]

/-- **The mirror image transposes each edge map.** -/
theorem edgeIncidence_mirrorState (hD : IsMergeSplit D) (c : D.Crossing) (x y : EnhancedState D) :
    edgeIncidence mulCoeff comulCoeff D.mirror c (mirrorState y) (mirrorState x) =
      edgeIncidence mulCoeff comulCoeff D c x y := by
  have hm : ∀ a b e, mulCoeff (!a) (!b) (!e) = comulCoeff e a b ∧
      comulCoeff (!e) (!a) (!b) = mulCoeff a b e := by decide
  by_cases hst : x.state c = false ∧ y.state = Function.update x.state c true
  · obtain ⟨hc, hy⟩ := hst
    have hyc : y.state c = true := by rw [hy, Function.update_self]
    have hxm' : ∀ k : D.Crossing,
        (!x.state k) = Function.update (fun k => !y.state k : D.State) c true k := by
      intro k
      by_cases hk : k = c
      · subst hk; rw [Function.update_self, hc]; rfl
      · rw [Function.update_of_ne hk, hy, Function.update_of_ne hk]
    have hxm : (mirrorState x).state = Function.update (mirrorState y).state c true := funext hxm'
    have hms := hD x.state c hc
    rw [← hy] at hms
    have hoff : ∀ d : D.Dart,
        (D.dartCircle y.state d ≠ D.dartCircle y.state (c, 0) ∧
          D.dartCircle y.state d ≠ D.dartCircle y.state (c, 2)) ↔
        (D.dartCircle x.state d ≠ D.dartCircle x.state (c, 0) ∧
          D.dartCircle x.state d ≠ D.dartCircle x.state (c, 2)) := by
      intro d
      rcases hms with h | h
      · have e := h.coarse_eq_iff (D.edgeOf d)
        have h2 : D.dartCircle y.state (c, 0) = D.dartCircle y.state (c, 2) := h.2.1
        change D.dartCircle y.state d = D.dartCircle y.state (c, 0) ↔ _ ∨ _ at e
        rw [← h2, and_self, ← not_or]
        exact not_congr e
      · have e := h.coarse_eq_iff (D.edgeOf d)
        have h2 : D.dartCircle x.state (c, 0) = D.dartCircle x.state (c, 2) := h.2.1
        change D.dartCircle x.state d = D.dartCircle x.state (c, 0) ↔ _ ∨ _ at e
        rw [← h2, and_self, ← not_or]
        exact (not_congr e).symm
    have ey := dartCircle_mirror_eq_iff (D := D) (s := (mirrorState y).state) (t := y.state)
      (fun c => (Bool.not_not _).symm)
    have ex := dartCircle_mirror_eq_iff (D := D) (s := fun c => !x.state c) (t := x.state)
      (fun c => (Bool.not_not _).symm)
    by_cases hl : (∀ d : D.Dart, D.dartCircle x.state d ≠ D.dartCircle x.state (c, 0) →
          D.dartCircle x.state d ≠ D.dartCircle x.state (c, 2) →
          y.label (D.dartCircle y.state d) = x.label (D.dartCircle x.state d)) ∧
        ∀ l : Fin D.loops, y.label (D.loopCircle y.state l) = x.label (D.loopCircle x.state l)
    · have hl' : ∀ d : D.Dart,
          D.mirror.dartCircle (mirrorState y).state d ≠
              D.mirror.dartCircle (mirrorState y).state (c, 0) →
          D.mirror.dartCircle (mirrorState y).state d ≠
              D.mirror.dartCircle (mirrorState y).state (c, 2) →
          (mirrorState x).label (D.mirror.dartCircle (mirrorState x).state d) =
            (mirrorState y).label (D.mirror.dartCircle (mirrorState y).state d) := by
        intro d a b
        have ab := (hoff d).1 ⟨fun e => a ((ey _ _).2 e), fun e => b ((ey _ _).2 e)⟩
        exact (mirrorState_label_dartCircle x d).trans
          ((congrArg (fun z => !z) (hl.1 d ab.1 ab.2).symm).trans
            (mirrorState_label_dartCircle y d).symm)
      have hll : ∀ l : Fin D.loops,
          (mirrorState x).label (D.mirror.loopCircle (mirrorState x).state l) =
            (mirrorState y).label (D.mirror.loopCircle (mirrorState y).state l) :=
        fun l => congrArg (fun z => !z) (hl.2 l).symm
      have hyc' : (mirrorState y).state c = false := congrArg (fun z => !z) hyc
      rcases hms with ⟨a, b, -⟩ | ⟨a, b, -⟩
      · refine (edgeIncidence_of_split hyc' hxm hl' hll ((ey _ _).2 b)
          fun e => a ((ex _ _).1 e)).trans ?_
        refine (congr (congr (congrArg comulCoeff (mirrorState_label_dartCircle y _))
          (mirrorState_label_dartCircle x _)) (mirrorState_label_dartCircle x _)).trans ?_
        exact (hm _ _ _).2.trans (edgeIncidence_of_merge hc hy hl.1 hl.2 a b).symm
      · refine (edgeIncidence_of_merge hyc' hxm hl' hll (fun e => a ((ey _ _).1 e))
          ((ex _ _).2 b)).trans ?_
        refine (congr (congr (congrArg mulCoeff (mirrorState_label_dartCircle y _))
          (mirrorState_label_dartCircle y _)) (mirrorState_label_dartCircle x _)).trans ?_
        exact (hm _ _ _).1.trans (edgeIncidence_of_split hc hy hl.1 hl.2 b a).symm
    · refine (edgeIncidence_eq_zero ?_).trans
        (edgeIncidence_eq_zero fun h => hl ⟨h.2.2.1, h.2.2.2⟩).symm
      rintro ⟨-, -, h1, h2⟩
      refine hl ⟨fun d a b => ?_, fun l => (Bool.not_inj (h2 l)).symm⟩
      have ab := (hoff d).2 ⟨a, b⟩
      have h := h1 d (fun e => ab.1 ((ey _ _).1 e)) (fun e => ab.2 ((ey _ _).1 e))
      exact (Bool.not_inj ((mirrorState_label_dartCircle x d).symm.trans
        (h.trans (mirrorState_label_dartCircle y d)))).symm
  · refine (edgeIncidence_eq_zero ?_).trans
      (edgeIncidence_eq_zero fun h => hst ⟨h.1, h.2.1⟩).symm
    rintro ⟨h1, h2, -⟩
    have hyc : y.state c = true := Bool.not_inj (h1 : (!y.state c) = !true)
    have h2' : ∀ k : D.Crossing,
        (!x.state k) = Function.update (fun k => !y.state k : D.State) c true k := congrFun h2
    have h2c := h2' c
    rw [Function.update_self] at h2c
    refine hst ⟨Bool.not_inj (h2c : (!x.state c) = !false), funext fun k => ?_⟩
    by_cases hk : k = c
    · subst hk; rw [Function.update_self, hyc]
    · have := h2' k
      rw [Function.update_of_ne hk] at this
      rw [Function.update_of_ne hk]
      exact (Bool.not_inj this).symm

/-- **The mirror image transposes the differential.** -/
theorem incidence_mirrorState (hD : IsMergeSplit D) (x y : EnhancedState D) :
    incidence D.mirror (mirrorState y) (mirrorState x) =
      mirrorSign x.state * mirrorSign y.state * incidence D x y := by
  change ∑ c : D.Crossing, edgeSign (mirrorState y).state c *
      edgeIncidence mulCoeff comulCoeff D.mirror c (mirrorState y) (mirrorState x) =
    _ * ∑ c : D.Crossing, edgeSign x.state c * edgeIncidence mulCoeff comulCoeff D c x y
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [edgeIncidence_mirrorState hD]
  by_cases h : x.state c = false ∧ y.state = Function.update x.state c true
  · change edgeSign (D := D.mirror) (fun k => !y.state k) c * _ = _
    rw [h.2, edgeSign_mirror h.1]
    ring
  · rw [edgeIncidence, if_neg fun hh => h ⟨hh.1, hh.2.1⟩]
    simp

/-- The height of the state of the mirror image. -/
theorem height_mirrorState (x : EnhancedState D) :
    (mirrorState x).height = (D.numCrossings : ℤ) - x.height := by
  have h := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset D.Crossing)) (fun c => x.state c = true)
  rw [Finset.card_univ, Fintype.card_fin] at h
  have e : (Finset.univ.filter fun c : D.Crossing => (!x.state c) = true) =
      Finset.univ.filter fun c => ¬ x.state c = true := by
    refine Finset.filter_congr fun c _ => ?_
    cases x.state c <;> decide
  change ((Finset.univ.filter fun c : D.Crossing => (!x.state c) = true).card : ℤ) =
    _ - ((Finset.univ.filter fun c : D.Crossing => x.state c = true).card : ℤ)
  rw [e]
  omega

/-- The degree of the state of the mirror image. -/
theorem qDegree_mirrorState (x : EnhancedState D) :
    (mirrorState x).qDegree = (D.numCrossings : ℤ) - x.qDegree := by
  have hbij : Function.Bijective fun C : D.mirror.Circle (mirrorState x).state =>
      Sum.elim (fun d => D.dartCircle x.state d.1) (fun l => D.loopCircle x.state l) C := by
    constructor
    · rintro (⟨a, ha⟩ | a) (⟨b, hb⟩ | b) h
      · have := (dartCircle_mirror_eq_iff (s := fun c => !x.state c) (t := x.state)
          (fun c => (Bool.not_not _).symm) a b).2 h
        refine congrArg Sum.inl (Subtype.ext ?_)
        exact ((D.mirror.circleRoot_eq_self_iff _ a).2 ha).symm.trans
          ((congrArg Subtype.val (Sum.inl.inj this)).trans
            ((D.mirror.circleRoot_eq_self_iff _ b).2 hb))
      · exact absurd h (D.dartCircle_ne_loopCircle _ a b)
      · exact absurd (Eq.symm h) (D.dartCircle_ne_loopCircle _ b a)
      · exact congrArg Sum.inr (D.loopCircle_injective _ h)
    · intro C
      rcases D.exists_eq_dartCircle_or_eq_loopCircle x.state C with ⟨d, rfl⟩ | ⟨l, rfl⟩
      · refine ⟨D.mirror.dartCircle (mirrorState x).state d, ?_⟩
        exact (dartCircle_mirror_eq_iff (s := fun c => !x.state c) (t := x.state)
          (fun c => (Bool.not_not _).symm) _ _).1
          ((D.mirror.dartCircle_eq_iff_circleSetoid _ _ _).2
            (Setoid.symm' _ (D.mirror.circleSetoid_circleRoot _ d)))
      · exact ⟨D.mirror.loopCircle (mirrorState x).state l, rfl⟩
  have hlab : ∀ C, (mirrorState x).label C =
      !x.label (Sum.elim (fun d => D.dartCircle x.state d.1) (fun l => D.loopCircle x.state l) C) :=
    fun C => by rcases C with d | l <;> rfl
  have hcount : ∀ b, (Finset.univ.filter fun C => (mirrorState x).label C = b).card =
      (Finset.univ.filter fun C => x.label C = !b).card := fun b => by
    refine Finset.card_equiv (Equiv.ofBijective _ hbij) fun C => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.ofBijective_apply, hlab]
    cases x.label (Sum.elim (fun d => D.dartCircle x.state d.1)
      (fun l => D.loopCircle x.state l) C) <;> cases b <;> decide
  have hh := height_mirrorState x
  simp only [EnhancedState.qDegree, hcount, Bool.not_false, Bool.not_true]
  omega

/-- The enhanced states of the mirror image correspond to those of the code. -/
noncomputable def mirrorStateEquiv (D : PD) : EnhancedState D ≃ EnhancedState D.mirror :=
  Equiv.ofBijective _ ⟨mirrorState_injective, mirrorState_surjective⟩

/-- The bijection is `mirrorState`. -/
theorem mirrorStateEquiv_apply (x : EnhancedState D) : mirrorStateEquiv D x = mirrorState x :=
  rfl

/-- A pairing modulo four of the mirror image gives one of the code. -/
theorem hasTwoTorsionPairing_of_mirror (hD : IsMergeSplit D) {i j : ℤ}
    (h : HasTwoTorsionPairing D.mirror i j) :
    HasTwoTorsionPairing D ((D.numCrossings : ℤ) - i + 1) ((D.numCrossings : ℤ) - j) := by
  obtain ⟨y, hy, u, hu, hev, hcoev, hodd⟩ := h
  set η : EnhancedState D → ℤ := fun x => mirrorSign x.state with hη
  have hηη : ∀ x, η x * η x = 1 := fun x => mirrorSign_mul_self _
  refine ⟨fun x => η x * u (mirrorState x), ?_, fun x => η x * y (mirrorState x), ?_, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨h1, h2⟩ := hu _ (right_ne_zero_of_mul hx)
    rw [height_mirrorState] at h1
    rw [qDegree_mirrorState] at h2
    omega
  · intro x hx
    obtain ⟨h1, h2⟩ := hy _ (right_ne_zero_of_mul hx)
    rw [height_mirrorState] at h1
    rw [qDegree_mirrorState] at h2
    omega
  · intro t
    have h1 := hcoev (mirrorState t)
    rw [← (mirrorStateEquiv D).sum_comp] at h1
    simp only [mirrorStateEquiv_apply, incidence_mirrorState hD] at h1
    rw [differential_apply]
    refine Eq.subst (motive := fun z : ℤ => (2 : ℤ) ∣ z) ?_ (Dvd.dvd.mul_left h1 (η t))
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [Int.cast_id, hη]
    linear_combination (mirrorSign x.state * u (mirrorState x) * incidence D x t) * hηη t
  · intro x
    have h1 := hev (mirrorState x)
    rw [differential_apply, ← (mirrorStateEquiv D).sum_comp] at h1
    simp only [mirrorStateEquiv_apply, incidence_mirrorState hD, Int.cast_id] at h1
    refine Eq.subst (motive := fun z : ℤ => (2 : ℤ) ∣ z) ?_ (Dvd.dvd.mul_left h1 (η x))
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    simp only [hη]
    linear_combination (mirrorSign t.state * y (mirrorState t) * incidence D x t) * hηη x
  · intro h4
    refine hodd ?_
    convert h4 using 1
    simp only [differential_apply, Int.cast_id, Finset.sum_mul]
    rw [← (mirrorStateEquiv D).sum_comp]
    simp only [← (mirrorStateEquiv D).sum_comp (fun z => y z * _ * _), mirrorStateEquiv_apply,
      incidence_mirrorState hD]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun x _ => ?_
    simp only [hη]
    ring

end KhovanovB
