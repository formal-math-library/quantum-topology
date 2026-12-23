import Canon.Lemmas.Khovanov.BigonCube
import Canon.Lemmas.Khovanov.CubeFace
import Canon.Lemmas.Khovanov.PlanarCube

/-!
# The second Reidemeister move on the cube of resolutions of a diagram

The cube of circles of `Canon.Lemmas.Khovanov.BigonCube` is instantiated by the cube of
resolutions of a planar diagram code with a bigon: two crossings joined by two arcs that bound a
face, one strand passing over the other at both crossings.  The results are the hypotheses of the
homological core `Canon.Lemmas.Khovanov.ReidemeisterII` for the incidence numbers
`KhovanovB.PlanarCube.incidence`.
-/

namespace ReidemeisterII

open Function KhovanovB KhovanovB.CubeCommutes

section Abstract

variable {n : ℕ} {X : Type*} [Fintype X] {Circ : (Fin n → Bool) → Type*}
  [∀ s, DecidableEq (Circ s)]

/-- The signs of the cube behave as the type II move needs when the two crossings of the bigon
come first, `b` before `a`. -/
theorem isBigonSign_edgeSign {a b : Fin n} (hb : (b : ℕ) = 0) (ha : (a : ℕ) = 1) :
    IsBigonSign (edgeSign (n := n)) a b := by
  have hlt : ∀ c : Fin n, c ≠ a → c ≠ b → b < c := by
    intro c hca hcb
    rw [Fin.lt_def, hb]
    rcases Nat.eq_zero_or_pos (c : ℕ) with h | h
    · exact absurd (Fin.ext (h.trans hb.symm)) hcb
    · exact h
  refine ⟨?_, ?_, ?_⟩
  · intro s _ _
    unfold edgeSign
    rw [Finset.filter_false_of_mem, Finset.card_empty, pow_zero]
    intro k _ hk
    have := hk.1
    rw [Fin.lt_def, hb] at this
    exact Nat.not_lt_zero _ this
  · intro s _ hsb
    unfold edgeSign
    rw [Finset.filter_false_of_mem, Finset.card_empty, pow_zero]
    intro k _ hk
    have h1 := hk.1
    rw [Fin.lt_def, ha] at h1
    have hkb : k = b := Fin.ext (by omega)
    have hba : b ≠ a := fun h => by
      have := congrArg Fin.val h
      omega
    have h2 := hk.2
    rw [hkb, update_of_ne hba, hsb] at h2
    exact Bool.noConfusion h2
  · intro s c hca hcb hsb
    rw [edgeSign_update s b c hsb, if_pos (hlt c hca hcb)]

/-- The unit of the multiplication is labelled `false` and the counit of the comultiplication is
dual to the label `true`. -/
theorem isUnital_mulCoeff_comulCoeff : IsUnital mulCoeff comulCoeff := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide

omit [Fintype X] [∀ s, DecidableEq (Circ s)] in
/-- If a set `W` of points is a full circle of the fine partition, and one of the points `p`, `q`
lies in `W` while the other is `Z`, then merging the circles through `p` and `q` absorbs `W` into
the circle of `Z` and changes nothing else. -/
theorem absorb_of_refines {α β : Type*} {fine : X → α} {coarse : X → β} {p q Z : X} {W : Set X}
    (h : Refines fine coarse p q) (hsmall : ∀ x ∈ W, ∀ y, fine x = fine y ↔ y ∈ W)
    (hpq : (p ∈ W ∧ q = Z) ∨ (q ∈ W ∧ p = Z)) :
    (∀ x, x ∉ W → ∀ y, y ∉ W → (coarse x = coarse y ↔ fine x = fine y)) ∧
      ∀ w ∈ W, coarse w = coarse Z := by
  obtain ⟨w₀, hw₀, hw₀'⟩ : ∃ w₀ ∈ W, (w₀ = p ∧ q = Z) ∨ (w₀ = q ∧ p = Z) := by
    rcases hpq with ⟨hp, hq⟩ | ⟨hq, hp⟩
    · exact ⟨p, hp, Or.inl ⟨rfl, hq⟩⟩
    · exact ⟨q, hq, Or.inr ⟨rfl, hp⟩⟩
  have hoff : ∀ x, x ∉ W → (fine x = fine p ∨ fine x = fine q) → fine x = fine Z := by
    intro x hx hx'
    rcases hw₀' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rcases hx' with h1 | h1
      · exact absurd ((hsmall _ hw₀ x).1 h1.symm) hx
      · exact h1
    · rcases hx' with h1 | h1
      · exact h1
      · exact absurd ((hsmall _ hw₀ x).1 h1.symm) hx
  have hon : ∀ w ∈ W, fine w = fine p ∨ fine w = fine q := by
    intro w hw
    rcases hw₀' with ⟨rfl, -⟩ | ⟨rfl, -⟩
    · exact Or.inl ((hsmall w hw _).2 hw₀)
    · exact Or.inr ((hsmall w hw _).2 hw₀)
  have hZ : fine Z = fine p ∨ fine Z = fine q := by
    rcases hw₀' with ⟨-, rfl⟩ | ⟨-, rfl⟩
    · exact Or.inr rfl
    · exact Or.inl rfl
  refine ⟨fun x hx y hy => ?_, fun w hw => ?_⟩
  · rw [h.2.2 x y]
    constructor
    · rintro (h1 | ⟨h1, h2⟩)
      · exact h1
      · rw [hoff x hx h1, hoff y hy h2]
    · exact Or.inl
  · rw [h.2.2 w Z]
    exact Or.inr ⟨hon w hw, hZ⟩

omit [Fintype X] [∀ s, DecidableEq (Circ s)] in
/-- A cube in which every edge is a merge or a split has a bigon at the crossings `a`, `b` as
soon as the points of `W` form a circle of their own in the states with `a` resolved by `1` and
`b` by `0`, and each of `a`, `b` has one of its two points in `W`. -/
theorem isBigon_of_small {circ : ∀ s, X → Circ s} {p q : Fin n → X} {a b : Fin n} {W : Set X}
    {A B : X} (hsurj : ∀ s, Surjective (circ s)) (hne : a ≠ b) (hW : W.Nonempty) (hA : A ∉ W)
    (hB : B ∉ W)
    (hms : ∀ (s : Fin n → Bool) (c : Fin n), s c = false →
      MergeOrSplit (circ s) (circ (update s c true)) (p c) (q c))
    (hsmall : ∀ s, s a = true → s b = false → ∀ x ∈ W, ∀ y, circ s x = circ s y ↔ y ∈ W)
    (hother : ∀ c, c ≠ a → c ≠ b → p c ∉ W ∧ q c ∉ W)
    (hpqa : (p a ∈ W ∧ q a = A) ∨ (q a ∈ W ∧ p a = A))
    (hpqb : (p b ∈ W ∧ q b = B) ∨ (q b ∈ W ∧ p b = B)) :
    IsBigon circ p q a b W A B := by
  have hfine : ∀ (s : Fin n → Bool), s a = true → s b = false → ∀ (c : Fin n) (Z : X), Z ∉ W →
      ((p c ∈ W ∧ q c = Z) ∨ (q c ∈ W ∧ p c = Z)) → circ s (p c) ≠ circ s (q c) := by
    intro s ha hb c Z hZ hpq h
    rcases hpq with ⟨hp, rfl⟩ | ⟨hq, rfl⟩
    · exact hZ ((hsmall s ha hb _ hp _).1 h)
    · exact hZ ((hsmall s ha hb _ hq _).1 h.symm)
  have hb' : ∀ (s : Fin n → Bool), s a = true → s b = false →
      Refines (circ s) (circ (update s b true)) (p b) (q b) := fun s ha hb =>
    (hms s b hb).merge (hfine s ha hb b B hB hpqb)
  have ha' : ∀ (s : Fin n → Bool), s a = true → s b = false →
      Refines (circ s) (circ (update s a false)) (p a) (q a) := by
    intro s ha hb
    have h := hms (update s a false) a (update_self ..)
    rw [update_idem, (update_eq_self_iff (f := s) (a := a) (b := true)).2 ha.symm] at h
    exact h.resolve_left fun h' => hfine s ha hb a A hA hpqa h'.2.1
  exact
    { surj := hsurj
      ne := hne
      nonempty := hW
      A_notMem := hA
      B_notMem := hB
      small := hsmall
      same_b := fun s ha hb => (absorb_of_refines (hb' s ha hb) (hsmall s ha hb) hpqb).1
      absorb_b := fun s ha hb => (absorb_of_refines (hb' s ha hb) (hsmall s ha hb) hpqb).2
      same_a := fun s ha hb => (absorb_of_refines (ha' s ha hb) (hsmall s ha hb) hpqa).1
      absorb_a := fun s ha hb => (absorb_of_refines (ha' s ha hb) (hsmall s ha hb) hpqa).2
      pq_other := hother
      pq_a := hpqa
      pq_b := hpqb }

end Abstract

section Diagram

open Diagram

variable {D : PD} {a₀ b₀ : D.Dart}

/-- Two darts give the same arc exactly when they are equal or are the two ends of an arc. -/
theorem edgeOf_eq_edgeOf_iff (d d' : D.Dart) :
    D.edgeOf d = D.edgeOf d' ↔ d' = d ∨ d' = D.edge d := by
  constructor
  · intro h
    exact Quotient.exact (Sum.inl_injective h)
  · intro h
    exact congrArg Sum.inl (Quotient.sound h)

/-- The small circle of a bigon.  Let the arc leaving at the dart after `a₀` end at `b₀` and the
arc leaving at the dart after `b₀` end at `a₀`, with `a₀` on an over strand and `b₀` on an under
strand.  In a state with the `1`-smoothing at the crossing of `a₀` and the `0`-smoothing at the
crossing of `b₀`, the circle through `a₀` consists of the four darts `a₀`, `b₀` and their
successors. -/
theorem dartCircle_bigon_iff (hab : D.edge (D.rot a₀) = b₀) (hba : D.edge (D.rot b₀) = a₀)
    (hoa : D.isOver a₀ = true) (hob : D.isOver b₀ = false) {s : D.State} (hsa : s a₀.1 = true)
    (hsb : s b₀.1 = false) (d : D.Dart) :
    D.dartCircle s a₀ = D.dartCircle s d ↔ d = a₀ ∨ d = D.rot a₀ ∨ d = b₀ ∨ d = D.rot b₀ := by
  have e1 : D.smooth s a₀ = D.rot a₀ := if_pos (hoa.trans hsa.symm)
  have e2 : D.smooth s b₀ = D.rot b₀ := if_pos (hob.trans hsb.symm)
  have e3 : D.smooth s (D.rot a₀) = a₀ := by
    rw [← e1]
    exact D.smooth_involutive s a₀
  have e4 : D.smooth s (D.rot b₀) = b₀ := by
    rw [← e2]
    exact D.smooth_involutive s b₀
  have e5 : D.edge a₀ = D.rot b₀ := by rw [← hba, D.edge_edge]
  have e6 : D.edge b₀ = D.rot a₀ := by rw [← hab, D.edge_edge]
  have hE : ∀ d, (d = a₀ ∨ d = D.rot a₀ ∨ d = b₀ ∨ d = D.rot b₀) →
      (D.edge d = a₀ ∨ D.edge d = D.rot a₀ ∨ D.edge d = b₀ ∨ D.edge d = D.rot b₀) := by
    rintro d (rfl | rfl | rfl | rfl)
    · exact Or.inr (Or.inr (Or.inr e5))
    · exact Or.inr (Or.inr (Or.inl hab))
    · exact Or.inr (Or.inl e6)
    · exact Or.inl hba
  have hS : ∀ d, (d = a₀ ∨ d = D.rot a₀ ∨ d = b₀ ∨ d = D.rot b₀) →
      (D.smooth s d = a₀ ∨ D.smooth s d = D.rot a₀ ∨ D.smooth s d = b₀ ∨
        D.smooth s d = D.rot b₀) := by
    rintro d (rfl | rfl | rfl | rfl)
    · exact Or.inr (Or.inl e1)
    · exact Or.inl e3
    · exact Or.inr (Or.inr (Or.inr e2))
    · exact Or.inr (Or.inr (Or.inl e4))
  constructor
  · intro h
    rw [D.dartCircle_eq_iff, InvolutionPair.circleRel_iff_eqvGen (e := D.edgePerm)
      (a := D.smoothPerm s) D.edge_edge (D.smooth_involutive s)] at h
    have key : ∀ x y : D.Dart,
        Relation.EqvGen (fun x y => y = D.edgePerm x ∨ y = D.smoothPerm s x) x y →
        ((x = a₀ ∨ x = D.rot a₀ ∨ x = b₀ ∨ x = D.rot b₀) ↔
          (y = a₀ ∨ y = D.rot a₀ ∨ y = b₀ ∨ y = D.rot b₀)) := by
      intro x y hxy
      induction hxy with
      | rel x y hxy =>
        rcases hxy with rfl | rfl
        · refine ⟨hE x, fun h' => ?_⟩
          have := hE _ h'
          rwa [show D.edge (D.edgePerm x) = x from D.edge_edge x] at this
        · refine ⟨hS x, fun h' => ?_⟩
          have := hS _ h'
          rwa [show D.smooth s (D.smoothPerm s x) = x from D.smooth_involutive s x] at this
      | refl x => exact Iff.rfl
      | symm x y _ ih => exact ih.symm
      | trans x y z _ _ ih ih' => exact ih.trans ih'
    exact (key _ _ h).1 (Or.inl rfl)
  · rintro (rfl | rfl | rfl | rfl)
    · rfl
    · rw [← e1, D.dartCircle_smooth]
    · rw [← hab, D.dartCircle_edge, ← e1, D.dartCircle_smooth]
    · rw [← e5, D.dartCircle_edge]

/-- The cube of resolutions of a planar diagram with a bigon satisfies the hypotheses of the
type II move: the two arcs of the bigon are the points of the small circle. -/
theorem exists_isBigon (hD : D.IsPlanar) (hne : a₀.1 ≠ b₀.1) (hab : D.edge (D.rot a₀) = b₀)
    (hba : D.edge (D.rot b₀) = a₀) (hoa : D.isOver a₀ = true) (hob : D.isOver b₀ = false) :
    ∃ A B : D.Edge, IsBigon D.circleOf (fun c => D.edgeOf (c, 0)) (fun c => D.edgeOf (c, 2))
      a₀.1 b₀.1 {e | e = D.edgeOf a₀ ∨ e = D.edgeOf b₀} A B := by
  have e5 : D.edge a₀ = D.rot b₀ := by rw [← hba, D.edge_edge]
  have e6 : D.edge b₀ = D.rot a₀ := by rw [← hab, D.edge_edge]
  -- membership of an arc in the set of the two arcs of the bigon
  have hmem : ∀ d : D.Dart, D.edgeOf d ∈ ({e | e = D.edgeOf a₀ ∨ e = D.edgeOf b₀} : Set D.Edge) ↔
      (d = a₀ ∨ d = D.rot a₀ ∨ d = b₀ ∨ d = D.rot b₀) := by
    intro d
    change (D.edgeOf d = D.edgeOf a₀ ∨ D.edgeOf d = D.edgeOf b₀) ↔ _
    rw [eq_comm, edgeOf_eq_edgeOf_iff, eq_comm (a := D.edgeOf d), edgeOf_eq_edgeOf_iff, e5, e6]
    tauto
  have hloop : ∀ i : Fin D.loops,
      (Sum.inr i : D.Edge) ∉ ({e | e = D.edgeOf a₀ ∨ e = D.edgeOf b₀} : Set D.Edge) := by
    rintro i (h | h)
    · exact Sum.inr_ne_inl h
    · exact Sum.inr_ne_inl h
  -- the opposite dart of a corner of the bigon is not a corner
  have hopp : ∀ x : D.Dart, (x = a₀ ∨ x = D.rot a₀ ∨ x = b₀ ∨ x = D.rot b₀) →
      ¬ (D.opp x = a₀ ∨ D.opp x = D.rot a₀ ∨ D.opp x = b₀ ∨ D.opp x = D.rot b₀) := by
    have k1 : ∀ i : ZMod 4, i + 2 ≠ i := by decide
    have k2 : ∀ i : ZMod 4, i + 2 ≠ i + 1 := by decide
    have k3 : ∀ i : ZMod 4, i + 1 + 2 ≠ i := by decide
    have k4 : ∀ i : ZMod 4, i + 1 + 2 ≠ i + 1 := by decide
    have hne' : b₀.1 ≠ a₀.1 := fun h => hne h.symm
    rintro x (rfl | rfl | rfl | rfl) (h | h | h | h)
    · exact k1 _ (congrArg Prod.snd h)
    · exact k2 _ (congrArg Prod.snd h)
    · exact absurd (congrArg Prod.fst h) hne
    · exact absurd (congrArg Prod.fst h) hne
    · exact k3 _ (congrArg Prod.snd h)
    · exact k4 _ (congrArg Prod.snd h)
    · exact absurd (congrArg Prod.fst h) hne
    · exact absurd (congrArg Prod.fst h) hne
    · exact absurd (congrArg Prod.fst h) hne'
    · exact absurd (congrArg Prod.fst h) hne'
    · exact k1 _ (congrArg Prod.snd h)
    · exact k2 _ (congrArg Prod.snd h)
    · exact absurd (congrArg Prod.fst h) hne'
    · exact absurd (congrArg Prod.fst h) hne'
    · exact k3 _ (congrArg Prod.snd h)
    · exact k4 _ (congrArg Prod.snd h)
  -- at each of the two crossings one of the darts `0`, `2` is a corner, the other is opposite
  have hcorner : ∀ x : D.Dart, ∃ y : D.Dart, (y = x ∨ y = D.rot x) ∧
      ((y = (x.1, 0) ∧ D.opp y = (x.1, 2)) ∨ (y = (x.1, 2) ∧ D.opp y = (x.1, 0))) := by
    have k : ∀ i : ZMod 4, ∃ j : ZMod 4, (j = i ∨ j = i + 1) ∧
        ((j = 0 ∧ j + 2 = 2) ∨ (j = 2 ∧ j + 2 = 0)) := by decide
    rintro ⟨c, i⟩
    obtain ⟨j, hj, hj'⟩ := k i
    refine ⟨(c, j), ?_, ?_⟩
    · rcases hj with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rcases hj' with ⟨rfl, h2⟩ | ⟨rfl, h2⟩
      · exact Or.inl ⟨rfl, congrArg (Prod.mk c) h2⟩
      · exact Or.inr ⟨rfl, congrArg (Prod.mk c) h2⟩
  obtain ⟨ya, hya, hya'⟩ := hcorner a₀
  obtain ⟨yb, hyb, hyb'⟩ := hcorner b₀
  have hyaP : ya = a₀ ∨ ya = D.rot a₀ ∨ ya = b₀ ∨ ya = D.rot b₀ := by tauto
  have hybP : yb = a₀ ∨ yb = D.rot a₀ ∨ yb = b₀ ∨ yb = D.rot b₀ := by tauto
  refine ⟨D.edgeOf (D.opp ya), D.edgeOf (D.opp yb), ?_⟩
  refine isBigon_of_small D.circleOf_surjective hne ⟨D.edgeOf a₀, Or.inl rfl⟩
    (fun h => hopp ya hyaP ((hmem _).1 h)) (fun h => hopp yb hybP ((hmem _).1 h))
    (fun s c hs => mergeOrSplit_of_forall D.circleOf _ _
      (fun s c hs => hD.circleOf_merge_or_split s c hs) s _ c hs rfl)
    ?_ ?_ ?_ ?_
  · -- the two arcs of the bigon form a circle
    intro s hsa hsb x hx y
    have hx' : D.circleOf s x = D.dartCircle s a₀ := by
      rcases hx with rfl | rfl
      · rfl
      · exact ((dartCircle_bigon_iff hab hba hoa hob hsa hsb b₀).2 (Or.inr (Or.inr (Or.inl rfl)))).symm
    rw [hx']
    induction y using D.edge_cases with
    | dart d =>
      rw [hmem]
      exact dartCircle_bigon_iff hab hba hoa hob hsa hsb d
    | loop i =>
      constructor
      · intro h
        exact absurd h Sum.inl_ne_inr
      · intro h
        exact absurd h (hloop i)
  · -- the other crossings do not meet the bigon
    intro c hca hcb
    constructor
    · intro h
      rcases (hmem _).1 h with h | h | h | h
      · exact hca (congrArg Prod.fst h)
      · exact hca (congrArg Prod.fst h)
      · exact hcb (congrArg Prod.fst h)
      · exact hcb (congrArg Prod.fst h)
    · intro h
      rcases (hmem _).1 h with h | h | h | h
      · exact hca (congrArg Prod.fst h)
      · exact hca (congrArg Prod.fst h)
      · exact hcb (congrArg Prod.fst h)
      · exact hcb (congrArg Prod.fst h)
  · rcases hya' with ⟨h0, h2⟩ | ⟨h2, h0⟩
    · exact Or.inl ⟨by rw [← h0]; exact (hmem _).2 hyaP, by rw [h2]⟩
    · exact Or.inr ⟨by rw [← h2]; exact (hmem _).2 hyaP, by rw [h0]⟩
  · rcases hyb' with ⟨h0, h2⟩ | ⟨h2, h0⟩
    · exact Or.inl ⟨by rw [← h0]; exact (hmem _).2 hybP, by rw [h2]⟩
    · exact Or.inr ⟨by rw [← h2]; exact (hmem _).2 hybP, by rw [h0]⟩

end Diagram

section Assembly

open Diagram

variable {D : PD} {a₀ b₀ : D.Dart} {R : Type*} [CommRing R]
  [Fintype (Σ s : D.State, D.Circle s → Bool)]
  {d : ((Σ s : D.State, D.Circle s → Bool) → R) →ₗ[R] ((Σ s : D.State, D.Circle s → Bool) → R)}

/-- For a planar diagram, a linear map whose matrix is the incidence matrix of the cube of
resolutions squares to zero. -/
theorem comp_self_of_incidence (hD : D.IsPlanar)
    (hd : ∀ f y, d f y = ∑ x, f x * (PlanarCube.incidence D x y : R))
    (f : (Σ s : D.State, D.Circle s → Bool) → R) : d (d f) = 0 := by
  funext z
  rw [hd, Pi.zero_apply]
  simp_rw [hd, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun x _ => ?_
  simp_rw [mul_assoc]
  rw [← Finset.mul_sum]
  have h1 := PlanarCube.incidence_comp_self hD x z
  have h2 : (∑ y, (PlanarCube.incidence D x y : R) * (PlanarCube.incidence D y z : R)) =
      ((∑ y, PlanarCube.incidence D x y * PlanarCube.incidence D y z : ℤ) : R) := by
    push_cast
    rfl
  rw [h2, h1, Int.cast_zero, mul_zero]

/-- **The structure equations of the type II move for a diagram.**  Let `D` be a planar diagram
code in which the arc leaving at the dart after `a₀` ends at `b₀` and the arc leaving at the dart
after `b₀` ends at `a₀`, with `a₀` on an over strand and `b₀` on an under strand, and let the
crossing of `b₀` be the first and the crossing of `a₀` the second crossing of `D`.  For a linear
map `d` with the incidence matrix of the cube of resolutions, the projections `part` onto the four
parts of the cube, the map `unitMap` putting the unit on the circle of the two arcs of the bigon,
and the map `counitMap` satisfy the hypotheses of the homological core of the type II move. -/
theorem structure_equations (hD : D.IsPlanar) (hne : a₀.1 ≠ b₀.1)
    (hab : D.edge (D.rot a₀) = b₀) (hba : D.edge (D.rot b₀) = a₀) (hoa : D.isOver a₀ = true)
    (hob : D.isOver b₀ = false) (hb : (b₀.1 : ℕ) = 0) (ha : (a₀.1 : ℕ) = 1)
    (hd : ∀ f y, d f y = ∑ x, f x * (PlanarCube.incidence D x y : R)) :
    IsParts (part (Circ := D.Circle) R a₀.1 b₀.1) ∧
      IsCubeDifferential d (part R a₀.1 b₀.1) ∧
      IsUnitMap d (part R a₀.1 b₀.1)
        (unitMap R D.circleOf a₀.1 b₀.1 {e | e = D.edgeOf a₀ ∨ e = D.edgeOf b₀}) ∧
      IsCoefficientMap d (part R a₀.1 b₀.1)
        (unitMap R D.circleOf a₀.1 b₀.1 {e | e = D.edgeOf a₀ ∨ e = D.edgeOf b₀})
        (counitMap R D.circleOf a₀.1 b₀.1 {e | e = D.edgeOf a₀ ∨ e = D.edgeOf b₀}) := by
  obtain ⟨A, B, hB⟩ := exists_isBigon hD hne hab hba hoa hob
  have hI : IsCubeIncidence D.circleOf (fun c => D.edgeOf (c, 0)) (fun c => D.edgeOf (c, 2))
      mulCoeff comulCoeff edgeSign (PlanarCube.incidence D) :=
    CubeFace.isCubeIncidence_cubeIncidence _ _ _ _ _
  have hS := isBigonSign_edgeSign hb ha
  have hU := isUnital_mulCoeff_comulCoeff
  exact ⟨isParts_part _ _, isCubeDifferential_part hI hd (comp_self_of_incidence hD hd),
    isUnitMap_unitMap hB hI hS hU hd, isCoefficientMap_counitMap hB hI hS hU hd⟩

end Assembly

end ReidemeisterII
