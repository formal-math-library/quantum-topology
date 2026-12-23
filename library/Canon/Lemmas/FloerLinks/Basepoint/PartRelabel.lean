/-
The relabelling of the circles on one side of a diagram cut in two.
-/
import Canon.Khovanov.BasepointAction
import Canon.Lemmas.FloerLinks.Basepoint.FreeOfContractions
import Canon.Lemmas.Khovanov.MarkedPointModTwo

/-!
# Relabelling one side of a diagram cut in two

Let the arcs of a diagram be coloured by two colours so that the arcs at every crossing have one
colour.  Then every circle of every resolution has one colour.  The sum of the relabellings from
`x` to `1` of the circles of one colour commutes with the Khovanov differential modulo two: an
edge of the cube does not touch the circles of the colour that its crossing lacks, and for the
other colour this follows from the same property of all circles together.  It contracts
multiplication by `x` at the arcs of its colour and commutes with the other ones.

## Main results

* `FloerLinks.Basepoint.differential_partRelabel`: the chain map.
* `FloerLinks.Basepoint.partRelabel_basepointMap`: the contraction.
* `FloerLinks.Basepoint.free_basepointModule_of_sides`: two points of different colours act
  freely on the homology.
-/

namespace FloerLinks.Basepoint

open KhovanovB Diagram Function

/-- A colouring of the arcs by two colours with one colour at every crossing. -/
def IsSideColouring (D : PD) (side : D.Edge → Bool) : Prop :=
  ∀ (c : D.Crossing) (u : ZMod 4), side (D.edgeOf (c, u)) = side (D.edgeOf (c, 0))

variable {D : PD} {side : D.Edge → Bool}

/-- The colour of a circle of a resolution, read at one of its arcs. -/
noncomputable def circleSide (side : D.Edge → Bool) (s : D.State) (C : D.Circle s) : Bool :=
  side (surjInv (D.circleOf_surjective s) C)

/-- All arcs of a circle have the colour of the circle. -/
theorem circleSide_circleOf (hside : IsSideColouring D side) (s : D.State) (e : D.Edge) :
    circleSide side s (D.circleOf s e) = side e := by
  have hdart : ∀ d d', D.dartCircle s d = D.dartCircle s d' →
      side (D.edgeOf d) = side (D.edgeOf d') := by
    intro d d' h
    rw [D.dartCircle_eq_iff_circleSetoid] at h
    induction h with
    | rel a b hab =>
      rcases hab with rfl | rfl
      · exact congrArg side (congrArg Sum.inl (Quotient.sound
          ((D.edgeSetoid_iff _ _).2 (Or.inr rfl))))
      · have : (D.smooth s a).1 = a.1 := by unfold PD.smooth; split <;> rfl
        obtain ⟨c, u⟩ := a
        generalize D.smooth s (c, u) = b at this ⊢
        obtain ⟨c', u'⟩ := b
        obtain rfl : c' = c := this
        rw [hside, hside c' u']
    | refl a => rfl
    | symm a b _ ih => exact ih.symm
    | trans a b c _ _ ih ih' => exact ih.trans ih'
  unfold circleSide
  have h := surjInv_eq (D.circleOf_surjective s) (D.circleOf s e)
  generalize surjInv (D.circleOf_surjective s) (D.circleOf s e) = e' at h
  induction e using D.edge_cases with
  | dart d =>
    induction e' using D.edge_cases with
    | dart d' => exact hdart d' d h
    | loop l => exact absurd h.symm (D.dartCircle_ne_loopCircle s d l)
  | loop l =>
    induction e' using D.edge_cases with
    | dart d' => exact absurd h (D.dartCircle_ne_loopCircle s d' l)
    | loop l' => rw [D.loopCircle_injective s h]

section Operators

variable (R : Type*) [CommRing R]

/-- The sum of the relabellings from `x` to `1` of the circles of colour `t`, on the chains. -/
noncomputable def partRelabel (side : D.Edge → Bool) (t : Bool) :
    Module.End R (EnhancedState D → R) where
  toFun f := fun z => ∑ b : D.Circle z.state,
    if z.label b = false ∧ circleSide side z.state b = t then
      f ⟨z.state, update z.label b true⟩ else 0
  map_add' f g := by
    funext z
    simp only [Pi.add_apply, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun b _ => by split_ifs <;> simp
  map_smul' r f := by
    funext z
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ => by split_ifs <;> simp

/-- The relabelling of one colour at one enhanced state. -/
theorem partRelabel_apply (side : D.Edge → Bool) (t : Bool) (f : EnhancedState D → R)
    (z : EnhancedState D) :
    partRelabel R side t f z = ∑ b : D.Circle z.state,
      if z.label b = false ∧ circleSide side z.state b = t then
        f ⟨z.state, update z.label b true⟩ else 0 :=
  rfl

end Operators

variable {R : Type*} [CommRing R]

/-- Modulo two the relabelling of one colour squares to zero. -/
theorem partRelabel_partRelabel (h2 : (2 : R) = 0) (t : Bool) (f : EnhancedState D → R) :
    partRelabel R side t (partRelabel R side t f) = 0 := by
  classical
  funext z
  obtain ⟨s, ℓ⟩ := z
  simp only [partRelabel_apply, Pi.zero_apply, Finset.ite_sum_zero]
  refine sum_sum_eq_zero_of_symm h2 _ (fun b b' => ?_) fun b => ?_
  · by_cases h : b = b'
    · rw [h]
    · simp only [update_of_ne h, update_of_ne (Ne.symm h), ← ite_and, update_comm h true true ℓ]
      exact if_congr (by tauto) rfl rfl
  · simp

/-- The two colours together give the relabelling of all circles. -/
theorem partRelabel_add_not (t : Bool) (f : EnhancedState D → R) :
    partRelabel R side t f + partRelabel R side (!t) f = relabelSum R D f := by
  funext z
  rw [Pi.add_apply, partRelabel_apply, partRelabel_apply, relabelSum_apply,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  cases z.label b <;> cases circleSide side z.state b <;> cases t <;> simp

/-- Modulo two the relabellings of the two colours commute. -/
theorem partRelabel_comm (h2 : (2 : R) = 0) (f : EnhancedState D → R) :
    partRelabel R side false (partRelabel R side true f) =
      partRelabel R side true (partRelabel R side false f) := by
  have h : ∀ g : EnhancedState D → R,
      relabelSum R D g = partRelabel R side false g + partRelabel R side true g :=
    fun g => (partRelabel_add_not false g).symm
  have h' := relabelSum_relabelSum h2 f
  simp only [h, map_add, partRelabel_partRelabel h2, zero_add, add_zero] at h'
  refine (eq_neg_of_add_eq_zero_left h').trans (funext fun z => ?_)
  rw [Pi.neg_apply, neg_eq_iff_add_eq_zero, ← two_mul, h2, zero_mul]

/-- Modulo two the relabelling of a colour contracts multiplication by `x` at an arc of this
colour and commutes with that at an arc of the other one. -/
theorem partRelabel_basepointMap (hside : IsSideColouring D side) (h2 : (2 : R) = 0) (t : Bool)
    (a : D.Edge) (f : EnhancedState D → R) :
    partRelabel R side t (basepointMap R D a f) + basepointMap R D a (partRelabel R side t f) =
      if side a = t then f else 0 := by
  classical
  funext z
  obtain ⟨s, ℓ⟩ := z
  have hQ : circleSide side s (D.circleOf s a) = side a := circleSide_circleOf hside s a
  simp only [Pi.add_apply, partRelabel_apply, basepointMap_apply, Finset.ite_sum_zero,
    ← Finset.sum_add_distrib]
  rw [Finset.sum_eq_single (D.circleOf s a)]
  · have hu : update ℓ (D.circleOf s a) (ℓ (D.circleOf s a)) = ℓ := update_eq_self _ _
    by_cases ht : side a = t <;>
      rcases Bool.eq_false_or_eq_true (ℓ (D.circleOf s a)) with hl | hl <;>
      rw [hl] at hu <;> simp [hQ, ht, hl, hu]
  · intro b _ hb
    simp only [update_of_ne hb, update_of_ne (Ne.symm hb), ← ite_and,
      update_comm hb true false ℓ]
    by_cases h : (ℓ b = false ∧ circleSide side s b = t) ∧ ℓ (D.circleOf s a) = true
    · rw [if_pos h, if_pos ⟨h.2, h.1⟩, ← two_mul, h2, zero_mul]
    · rw [if_neg h, if_neg fun h' => h ⟨h'.2, h'.1⟩, add_zero]
  · exact fun h => absurd (Finset.mem_univ _) h

section Edge

variable {X A B : Type*} [Fintype X] [DecidableEq A] [DecidableEq B]

open CubeCommutes in
/-- One edge of the cube commutes with the relabelling of a circle that it does not touch. -/
theorem edgeCoeff_update_off {f : X → A} {g : X → B} {p q : X} (h : MergeOrSplit f g p q)
    {e : X} (hp : f e ≠ f p) (hq : f e ≠ f q) (ℓ : A → Bool) (ℓ' : B → Bool) :
    (if ℓ (f e) = true then edgeCoeff f g p q CubeCommutes.mulCoeff CubeCommutes.comulCoeff
        (update ℓ (f e) false) ℓ' else 0) =
      if ℓ' (g e) = false then edgeCoeff f g p q CubeCommutes.mulCoeff CubeCommutes.comulCoeff
        ℓ (update ℓ' (g e) true) else 0 := by
  have hon : ¬(f e = f p ∨ f e = f q) := not_or.2 ⟨hp, hq⟩
  have hiff : ∀ z, g z = g e ↔ f z = f e := by
    intro z
    rcases h with H | H
    · refine ⟨fun hg => ?_, H.of_fine_eq⟩
      rcases (H.2.2 z e).1 hg with h2 | ⟨-, h2⟩
      · exact h2
      · exact absurd h2 hon
    · refine ⟨H.of_fine_eq, fun hf => ?_⟩
      rcases (H.2.2 z e).1 hf with h2 | ⟨-, h2⟩
      · exact h2
      · exact absurd ((H.coarse_eq_iff e).2 h2) hp
  have hgp : g p ≠ g e := fun h1 => hp ((hiff p).1 h1).symm
  have hgq : g q ≠ g e := fun h1 => hq ((hiff q).1 h1).symm
  unfold edgeCoeff
  simp only [update_of_ne hgp, update_of_ne hgq, update_of_ne (Ne.symm hp),
    update_of_ne (Ne.symm hq)]
  rw [← ite_and, ← ite_and]
  refine if_congr ⟨fun ⟨hx, hC⟩ => ⟨?_, fun z hz hz' => ?_⟩,
    fun ⟨hy, hC⟩ => ⟨?_, fun z hz hz' => ?_⟩⟩ rfl rfl
  · simpa using hC e hp hq
  · by_cases he : f z = f e
    · rw [(hiff z).2 he, update_self, he, hx]
    · have := hC z hz hz'
      rw [update_of_ne he] at this
      rw [update_of_ne (mt (hiff z).1 he), this]
  · exact ((hC e hp hq).symm.trans (update_self _ _ _) :)
  · by_cases he : f z = f e
    · rw [he, update_self, (hiff z).2 he, hy]
    · have := hC z hz hz'
      rw [update_of_ne (mt (hiff z).1 he)] at this
      rw [update_of_ne he, this]

end Edge

/-- The coefficient of the edge at a crossing between two labelled states. -/
noncomputable abbrev coeffAt (c : D.Crossing) (s s' : D.State) (ℓ : D.Circle s → Bool)
    (ℓ' : D.Circle s' → Bool) : ℤ :=
  CubeCommutes.edgeCoeff (D.circleOf s) (D.circleOf s') (D.edgeOf (c, 0)) (D.edgeOf (c, 2))
    CubeCommutes.mulCoeff CubeCommutes.comulCoeff ℓ ℓ'

/-- An incidence number between adjacent states is that of the one edge between them. -/
theorem incidence_eq_coeffAt {s s' : D.State} {c : D.Crossing} (hc : s c = false)
    (he : s' = update s c true) (ℓ : D.Circle s → Bool) (ℓ' : D.Circle s' → Bool) :
    incidence D ⟨s, ℓ⟩ ⟨s', ℓ'⟩ = CubeCommutes.edgeSign s c * coeffAt c s s' ℓ ℓ' := by
  rw [incidence_eq_planarCube D.isPlanar]
  unfold PlanarCube.incidence
  rw [CubeCommutes.cubeIncidence_eq, Finset.sum_eq_single c]
  · congr 1
    exact if_pos ⟨hc, he⟩
  · intro c' _ hne
    refine mul_eq_zero_of_right _ (if_neg ?_)
    rintro ⟨h1, h2⟩
    have h3 : s' c = update s c' true c := congrFun h2 c
    rw [he, update_self, update_of_ne (Ne.symm hne), hc] at h3
    exact Bool.noConfusion h3
  · exact fun h => absurd (Finset.mem_univ _) h

/-- The circles of a colour that the crossing lacks are relabelled alike on both sides of the
edge at this crossing. -/
theorem sum_coeffAt_update_off (hside : IsSideColouring D side) {s s' : D.State} {c : D.Crossing}
    (hc : s c = false) (he : s' = update s c true) {t : Bool}
    (ht : side (D.edgeOf (c, 0)) ≠ t) (ℓ : D.Circle s → Bool) (ℓ' : D.Circle s' → Bool) :
    (∑ a, if ℓ a = true ∧ circleSide side s a = t then coeffAt c s s' (update ℓ a false) ℓ'
        else 0) =
      ∑ b, if ℓ' b = false ∧ circleSide side s' b = t then coeffAt c s s' ℓ (update ℓ' b true)
        else 0 := by
  classical
  have hms : CubeCommutes.MergeOrSplit (D.circleOf s) (D.circleOf s') (D.edgeOf (c, 0))
      (D.edgeOf (c, 2)) :=
    CubeCommutes.mergeOrSplit_of_forall D.circleOf (fun c => D.edgeOf (c, 0))
      (fun c => D.edgeOf (c, 2)) (fun s c hs => D.isPlanar.circleOf_merge_or_split s c hs)
      s s' c hc he
  have hoff : ∀ e, side e = t → D.circleOf s e ≠ D.circleOf s (D.edgeOf (c, 0)) ∧
      D.circleOf s e ≠ D.circleOf s (D.edgeOf (c, 2)) := by
    intro e het
    constructor <;> intro h <;>
      have h' := congrArg (circleSide side s) h <;>
      rw [circleSide_circleOf hside, circleSide_circleOf hside, het] at h'
    · exact ht h'.symm
    · exact ht ((hside c 2).symm.trans h'.symm)
  have hiff : ∀ e e', side e' = t → (D.circleOf s' e = D.circleOf s' e' ↔
      D.circleOf s e = D.circleOf s e') := by
    intro e e' het
    obtain ⟨hp, hq⟩ := hoff e' het
    rcases hms with H | H
    · refine ⟨fun hg => ?_, H.of_fine_eq⟩
      rcases (H.2.2 e e').1 hg with h2 | ⟨-, h2⟩
      · exact h2
      · exact (h2.elim hp hq).elim
    · refine ⟨H.of_fine_eq, fun hf => ?_⟩
      rcases (H.2.2 e e').1 hf with h2 | ⟨-, h2⟩
      · exact h2
      · exact absurd ((H.coarse_eq_iff e').2 h2) hp
  have hfilter : ∀ {ι : Type} [Fintype ι] (P Q : ι → Prop) [DecidablePred P] [DecidablePred Q]
      (X : ι → ℤ), (∑ a, if P a ∧ Q a then X a else 0) =
        ∑ a ∈ Finset.univ.filter Q, if P a then X a else 0 := fun P Q _ _ X => by
    rw [Finset.sum_filter]
    exact Finset.sum_congr rfl fun a _ => by by_cases hP : P a <;> simp [hP]
  rw [hfilter (fun a => ℓ a = true), hfilter (fun b => ℓ' b = false)]
  refine Finset.sum_bij (fun a _ => D.circleOf s' (surjInv (D.circleOf_surjective s) a))
    (fun a ha => ?_) (fun a _ a' ha' h => ?_) (fun b hb => ?_) (fun a ha => ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
    rwa [circleSide_circleOf hside]
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha'
    have h' := (hiff _ _ ha').1 h
    rwa [surjInv_eq (D.circleOf_surjective s), surjInv_eq (D.circleOf_surjective s)] at h'
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
    refine ⟨D.circleOf s (surjInv (D.circleOf_surjective s') b), ?_, ?_⟩
    · rwa [circleSide_circleOf hside]
    · exact ((hiff _ _ hb).2 (surjInv_eq (D.circleOf_surjective s) _)).trans
        (surjInv_eq (D.circleOf_surjective s') b)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
    obtain ⟨hp, hq⟩ := hoff _ ha
    have key := edgeCoeff_update_off hms hp hq ℓ ℓ'
    rwa [surjInv_eq (D.circleOf_surjective s) a] at key

/-- The relabelling of one colour passes across an incidence number, modulo two. -/
theorem sum_incidence_partUpdate (hside : IsSideColouring D side) (h2 : (2 : R) = 0) (t : Bool)
    (x z : EnhancedState D) :
    ∑ a : D.Circle x.state, (if x.label a = true ∧ circleSide side x.state a = t then
        (incidence D ⟨x.state, update x.label a false⟩ z : R) else 0) =
      ∑ b : D.Circle z.state, (if z.label b = false ∧ circleSide side z.state b = t then
        (incidence D x ⟨z.state, update z.label b true⟩ : R) else 0) := by
  classical
  obtain ⟨s, ℓ⟩ := x
  obtain ⟨s', ℓ'⟩ := z
  by_cases hadj : ∃ c, s c = false ∧ s' = update s c true
  · obtain ⟨c, hc, he⟩ := hadj
    have off : ∀ t, side (D.edgeOf (c, 0)) ≠ t →
        (∑ a, if ℓ a = true ∧ circleSide side s a = t then
            (incidence D ⟨s, update ℓ a false⟩ ⟨s', ℓ'⟩ : R) else 0) =
          ∑ b, if ℓ' b = false ∧ circleSide side s' b = t then
            (incidence D ⟨s, ℓ⟩ ⟨s', update ℓ' b true⟩ : R) else 0 := by
      intro t ht
      have key := congrArg (fun n : ℤ => ((CubeCommutes.edgeSign s c * n : ℤ) : R))
        (sum_coeffAt_update_off hside hc he ht ℓ ℓ')
      simp only [Finset.mul_sum, mul_ite, mul_zero, Int.cast_sum, Int.cast_ite,
        Int.cast_zero] at key
      simp only [incidence_eq_coeffAt hc he]
      exact key
    by_cases ht : side (D.edgeOf (c, 0)) = t
    · have total := sum_incidence_update h2 D.isPlanar (⟨s, ℓ⟩ : EnhancedState D) ⟨s', ℓ'⟩
      have h' := off (!t) (by rw [ht]; cases t <;> decide)
      have hL : ∀ a, (if ℓ a = true then (incidence D ⟨s, update ℓ a false⟩ ⟨s', ℓ'⟩ : R) else 0) =
          (if ℓ a = true ∧ circleSide side s a = t then
            (incidence D ⟨s, update ℓ a false⟩ ⟨s', ℓ'⟩ : R) else 0) +
          if ℓ a = true ∧ circleSide side s a = !t then
            (incidence D ⟨s, update ℓ a false⟩ ⟨s', ℓ'⟩ : R) else 0 := fun a => by
        cases ℓ a <;> cases circleSide side s a <;> cases t <;> simp
      have hR : ∀ b, (if ℓ' b = true then 0 else
            (incidence D ⟨s, ℓ⟩ ⟨s', update ℓ' b true⟩ : R)) =
          (if ℓ' b = false ∧ circleSide side s' b = t then
            (incidence D ⟨s, ℓ⟩ ⟨s', update ℓ' b true⟩ : R) else 0) +
          if ℓ' b = false ∧ circleSide side s' b = !t then
            (incidence D ⟨s, ℓ⟩ ⟨s', update ℓ' b true⟩ : R) else 0 := fun b => by
        cases ℓ' b <;> cases circleSide side s' b <;> cases t <;> simp
      simp only [hL, hR, Finset.sum_add_distrib] at total
      rw [h'] at total
      exact add_right_cancel total
    · exact off t ht
  · have hz : ∀ m m', incidence D (⟨s, m⟩ : EnhancedState D) ⟨s', m'⟩ = 0 := fun m m' => by
      rw [incidence_eq_planarCube D.isPlanar]
      unfold PlanarCube.incidence
      rw [CubeCommutes.cubeIncidence_eq]
      exact Finset.sum_eq_zero fun c _ =>
        mul_eq_zero_of_right _ (if_neg fun h => hadj ⟨c, h⟩)
    simp [hz]

/-- **The relabelling of one colour is a chain map modulo two.** -/
theorem differential_partRelabel (hside : IsSideColouring D side) (h2 : (2 : R) = 0) (t : Bool)
    (f : EnhancedState D → R) :
    differential R D (partRelabel R side t f) = partRelabel R side t (differential R D f) := by
  classical
  funext z
  rw [differential_apply, partRelabel_apply]
  simp only [differential_apply]
  have rhs : (∑ b : D.Circle z.state, if z.label b = false ∧ circleSide side z.state b = t then
        ∑ x, f x * (incidence D x ⟨z.state, update z.label b true⟩ : R) else 0) =
      ∑ x, f x * ∑ b : D.Circle z.state, (if z.label b = false ∧ circleSide side z.state b = t
        then (incidence D x ⟨z.state, update z.label b true⟩ : R) else 0) := by
    simp only [Finset.mul_sum, Finset.ite_sum_zero]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun x _ => by
      split_ifs <;> simp
  have lhs : (∑ y, partRelabel R side t f y * (incidence D y z : R)) =
      ∑ x, f x * ∑ a : D.Circle x.state, (if x.label a = true ∧ circleSide side x.state a = t then
        (incidence D ⟨x.state, update x.label a false⟩ z : R) else 0) := by
    rw [EnhancedState.sum_eq_sum_sigma, EnhancedState.sum_eq_sum_sigma]
    refine Finset.sum_congr rfl fun s _ => ?_
    simp only [partRelabel_apply, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm (s := (Finset.univ : Finset (D.Circle s → Bool)))
        (t := (Finset.univ : Finset (D.Circle s))),
      Finset.sum_comm (s := (Finset.univ : Finset (D.Circle s → Bool)))
        (t := (Finset.univ : Finset (D.Circle s)))]
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases ha : circleSide side s a = t
    · have h := CubeCommutes.sum_update_false_eq_sum_update_true a
        (fun ℓ₁ ℓ₂ : D.Circle s → Bool => f ⟨s, ℓ₁⟩ * (incidence D ⟨s, ℓ₂⟩ z : R))
      refine Eq.trans ?_ (h.symm.trans ?_)
      · exact Finset.sum_congr rfl fun ℓ _ => by cases ℓ a <;> simp [ha]
      · exact Finset.sum_congr rfl fun ℓ _ => by cases ℓ a <;> simp [ha]
    · simp [ha]
  rw [lhs, rhs]
  exact Finset.sum_congr rfl fun x _ => by rw [sum_incidence_partUpdate hside h2 t x z]

section Homology

variable (R)

/-- The relabelling of one colour on Khovanov homology, modulo two. -/
noncomputable def partAction (hside : IsSideColouring D side) (h2 : (2 : R) = 0) (t : Bool) :
    Module.End R (TotalHomology R D) :=
  Submodule.mapQ _ _
    ((partRelabel R side t).restrict (p := LinearMap.ker (differential R D))
      (q := LinearMap.ker (differential R D)) fun f hf => by
        rw [LinearMap.mem_ker] at hf ⊢
        rw [differential_partRelabel hside h2, hf, map_zero]) <| by
    rintro ⟨f, hf⟩ ⟨g, hg⟩
    refine ⟨partRelabel R side t g, ?_⟩
    rw [differential_partRelabel hside h2]
    exact congrArg (partRelabel R side t) hg

/-- The basepoint algebra acts on homology through the scalars and the marked points. -/
theorem algebraMap_smul_and_var_smul (K : Type) [Field K] (D : PD) (p : Fin 2 → D.Edge) :
    letI := basepointModule K D p
    (∀ (c : K) (z : TotalHomology K D),
      algebraMap K (BasepointAlgebra K (Fin 2)) c • z = c • z) ∧
    ∀ i (z : TotalHomology K D), var K i • z = basepointAction K D (p i) z := by
  refine ⟨fun c z => ?_, fun i z => ?_⟩
  · show Ideal.Quotient.liftₐ _ (basepointHom K D p) (basepointHom_eq_zero K D p)
      (algebraMap K (BasepointAlgebra K (Fin 2)) c) z = c • z
    rw [AlgHom.commutes]
    rfl
  · show basepointHom K D p (MvPolynomial.X i) z = _
    rw [basepointHom_X]

/-- **Two points of different colours act freely.**  Over a field of characteristic two the
Khovanov homology of a diagram is free over the algebra of two points on the two sides of a
colouring with one colour at every crossing. -/
theorem free_basepointModule_of_sides (K : Type) [Field K] [CharP K 2] {D : PD}
    {side : D.Edge → Bool} (hside : IsSideColouring D side) (p : Fin 2 → D.Edge)
    (h0 : side (p 0) = false) (h1 : side (p 1) = true) :
    letI := basepointModule K D p
    Module.Free (BasepointAlgebra K (Fin 2)) (TotalHomology K D) := by
  let := basepointModule K D p
  obtain ⟨hscal, hvar⟩ := algebraMap_smul_and_var_smul K D p
  have h2 : (2 : K) = 0 := CharTwo.two_eq_zero
  let b : Fin 2 → Bool := ![false, true]
  have hb : ∀ i, side (p i) = b i := fun i => by fin_cases i <;> assumption
  have hp : ∀ i j (z : TotalHomology K D),
      partAction K hside h2 (b i) (basepointAction K D (p j) z) +
        basepointAction K D (p j) (partAction K hside h2 (b i) z) = if j = i then z else 0 := by
    intro i j z
    obtain ⟨z, rfl⟩ := TotalHomology.mk_surjective K D z
    have key := partRelabel_basepointMap hside h2 (b i) (p j) z.1
    rw [hb j] at key
    by_cases hij : j = i
    · subst hij
      rw [if_pos rfl] at key
      rw [if_pos rfl]
      exact congrArg (TotalHomology.mk K D) (Subtype.ext key)
    · have hne : b j ≠ b i := by fin_cases i <;> fin_cases j <;> simp_all [b]
      rw [if_neg hne] at key
      rw [if_neg hij]
      exact (congrArg (TotalHomology.mk K D) (Subtype.ext key)).trans (map_zero _)
  refine free_of_contractions K (fun i => (partAction K hside h2 (b i)).toAddMonoidHom)
    (fun i c m => ?_) (fun i m => ?_) (fun i j hij m => ?_) (fun i m => ?_) fun m => ?_
  · show partAction K hside h2 (b i) _ = _ • partAction K hside h2 (b i) m
    rw [hscal, hscal, map_smul]
  · show partAction K hside h2 (b i) _ + _ • partAction K hside h2 (b i) m = m
    rw [hvar, hvar, hp i i m, if_pos rfl]
  · show partAction K hside h2 (b i) _ = _ • partAction K hside h2 (b i) m
    rw [hvar, hvar]
    have key := hp i j m
    rw [if_neg (Ne.symm hij)] at key
    exact (eq_neg_of_add_eq_zero_left key).trans
      (by rw [← neg_one_smul K, CharTwo.neg_eq, one_smul])
  · obtain ⟨z, rfl⟩ := TotalHomology.mk_surjective K D m
    exact (congrArg (TotalHomology.mk K D)
      (Subtype.ext (partRelabel_partRelabel h2 (b i) z.1))).trans (map_zero _)
  · obtain ⟨z, rfl⟩ := TotalHomology.mk_surjective K D m
    exact congrArg (TotalHomology.mk K D) (Subtype.ext (partRelabel_comm h2 z.1))

end Homology

end FloerLinks.Basepoint
