import Canon.Lemmas.Links.Proofs.Heegaard.Arcs
import Canon.Lemmas.Links.Proofs.Heegaard.EulerCount
import Canon.Topology.ThreeManifold.HeegaardFloer.AdmissibleDiagram

/-!
# The combinatorial diagram of a pointed Heegaard diagram

The library has two notions of a pointed Heegaard diagram: circles and base points on a closed
oriented smooth surface, `Canon.Floer.Heegaard.PointedHeegaardDiagram`, and its combinatorics,
`PointedHeegaardDiagram`. Once the circles are directed, the first gives the second: the crossings,
the arcs, the components of the complement of the curves, and how they meet.

## Main definitions

* `Published.Links.Heegaard.code`: the combinatorial diagram of a pointed Heegaard diagram.
-/

noncomputable section

open Set Filter Function
open Canon Canon.Floer.Heegaard CurveSystem CurveFrame FingerChart Nice
open scoped Manifold ContDiff Topology

namespace Published.Links.Heegaard

section Frame

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] {m k : ℕ} {H : CurveSystem S m k}
  {o : ManifoldOrientation (𝓡 2) S} (F : H.CurveFrame o)

/-- The sign of a crossing: whether the directions of the alpha and the beta circle, in this
order, are a positive frame. -/
def isPositive (p : H.crossings) : Bool := signOf F true p == signOf F false p

/-- The region at a crossing on the side `s` of the alpha and `t` of the beta circle. -/
def corner (p : H.crossings) (s t : Bool) : H.Region :=
  dartRegion F.isTransverse (p, quad true (!(signOf F false p == t)) (signOf F true p == s))

theorem dartRegion_dartOf_true (p : H.crossings) (σ v : Bool) :
    dartRegion F.isTransverse (dartOf F true p σ v) = corner F p v (!(isPositive F p == σ)) := by
  simp only [dartOf, corner, isPositive]
  congr 3
  cases signOf F true p <;> cases signOf F false p <;> cases σ <;> rfl

theorem dartRegion_dartOf_false (p : H.crossings) (σ v : Bool) :
    dartRegion F.isTransverse (dartOf F false p σ v) = corner F p (isPositive F p == σ) v := by
  simp only [dartOf, corner, isPositive]
  congr 2
  cases signOf F true p <;> cases signOf F false p <;> cases σ <;> cases v <;> rfl

/-- The quadrant left of the end of one circle is left of the start of the other. -/
theorem dartOf_not_eq (a : Bool) (p : H.crossings) (σ : Bool) :
    dartOf F a p (!σ) σ =
      dartOf F (!a) p (isPositive F p == (a == σ)) (isPositive F p == (a == σ)) := by
  simp only [dartOf, isPositive]
  congr 1
  cases a <;> simp only [Bool.not_true, Bool.not_false] <;>
    cases signOf F true p <;> cases signOf F false p <;> cases σ <;> rfl

variable [T2Space S]

/-- The arcs of both families with a direction, `true` for their own. -/
abbrev DirectedArc : Type _ := (Arc F true ⊕ Arc F false) × Bool

/-- The region to the left of a directed arc. -/
def leftRegion (d : DirectedArc F) : H.Region :=
  d.1.elim (fun x => cond d.2 (arcSide F true true x) (arcSide F true false x))
    fun x => cond d.2 (arcSide F false true x) (arcSide F false false x)

/-- At its end the first directed arc turns left into the second. -/
def Turns (d d' : DirectedArc F) : Prop :=
  d.1.isLeft ≠ d'.1.isLeft ∧ ∃ p q q',
    (d.1.elim (arcEnds F true) (arcEnds F false)).map (fun e => cond d.2 e e.swap) = some (q, p) ∧
    (d'.1.elim (arcEnds F true) (arcEnds F false)).map (fun e => cond d'.2 e e.swap) =
      some (p, q') ∧
    d'.2 = (isPositive F p == (d.1.isLeft == d.2))

/-- The arc of a family that starts at a crossing, with a direction. -/
def directedArc (a : Bool) (p : H.crossings) (σ : Bool) : DirectedArc F :=
  (bif a then .inl (.inl p) else .inr (.inl p), σ)

/-- The quadrant to the left of the start of a directed arc. -/
def startDart (a : Bool) (p : H.crossings) (σ : Bool) : H.Dart :=
  dartOf F a (bif σ then p else next F a p) σ σ

theorem edgeStep_startDart (a : Bool) (p : H.crossings) (σ : Bool) :
    F.edgeStep a (startDart F a p σ) = dartOf F a (bif σ then next F a p else p) (!σ) σ := by
  cases σ
  · exact (congrArg _ (edgeStep_dartOf_true F a p false).symm).trans (F.involutive_edgeStep a _)
  · exact edgeStep_dartOf_true F a p true

theorem exists_turns (a : Bool) (p : H.crossings) (σ : Bool) : ∃ q τ,
    F.edgeStep a (startDart F a p σ) = startDart F (!a) q τ ∧
      Turns F (directedArc F a p σ) (directedArc F (!a) q τ) := by
  set e := bif σ then next F a p else p with he
  set τ := isPositive F e == (a == σ) with hτ
  obtain ⟨q, hq⟩ : ∃ q, (bif τ then q else next F (!a) q) = e := by
    cases τ
    exacts [(bijective_next F (!a)).2 e, ⟨e, rfl⟩]
  refine ⟨q, τ, ?_, ?_, e, bif σ then p else next F a p, bif τ then next F (!a) q else q,
    ?_, ?_, ?_⟩
  · rw [edgeStep_startDart, startDart, hq, ← he, dartOf_not_eq]
  · cases a <;> simp [directedArc]
  · rw [he]
    cases a <;> cases σ <;> rfl
  · rw [← hq]
    cases a <;> cases τ <;> rfl
  · cases a <;> exact hτ

theorem exists_of_turns {d d' : DirectedArc F} (h : Turns F d d') : ∃ a p σ q τ,
    d = directedArc F a p σ ∧ d' = directedArc F (!a) q τ ∧
      F.edgeStep a (startDart F a p σ) = startDart F (!a) q τ := by
  obtain ⟨hne, e, x, x', h1, h2, h3⟩ := h
  have key : ∀ {d : DirectedArc F} {x y}, (d.1.elim (arcEnds F true) (arcEnds F false)).map
      (fun e => cond d.2 e e.swap) = some (x, y) → ∃ p, d = directedArc F d.1.isLeft p d.2 ∧
        (bif d.2 then p else next F d.1.isLeft p) = x ∧
        (bif d.2 then next F d.1.isLeft p else p) = y := by
    rintro ⟨(p | i) | (p | i), σ⟩ x y h
    · refine ⟨p, rfl, ?_⟩
      cases σ <;> simpa [arcEnds] using h
    · simp [arcEnds] at h
    · refine ⟨p, rfl, ?_⟩
      cases σ <;> simpa [arcEnds] using h
    · simp [arcEnds] at h
  obtain ⟨p, hp, -, hpe⟩ := key h1
  obtain ⟨q, hq, hqe, -⟩ := key h2
  have hne' : d'.1.isLeft = !d.1.isLeft := by
    revert hne; cases d.1.isLeft <;> cases d'.1.isLeft <;> simp
  refine ⟨_, p, _, q, _, hp, hne' ▸ hq, ?_⟩
  rw [edgeStep_startDart, startDart, ← hne', hqe, hpe, hne', dartOf_not_eq, ← h3]

/-- The boundary cycle to the left of a directed arc. -/
def arcCycle : DirectedArc F → Cycle F
  | (.inl (.inl p), σ) => .inl (Quot.mk _ (startDart F true p σ))
  | (.inl (.inr i), σ) => .inr (⟨(true, i), F.mem_uncrossed_iff.2 i.2⟩, σ)
  | (.inr (.inl p), σ) => .inl (Quot.mk _ (startDart F false p σ))
  | (.inr (.inr i), σ) => .inr (⟨(false, i), F.mem_uncrossed_iff.2 i.2⟩, σ)

theorem arcCycle_directedArc (a : Bool) (p : H.crossings) (σ : Bool) :
    arcCycle F (directedArc F a p σ) = .inl (Quot.mk _ (startDart F a p σ)) := by
  cases a <;> rfl

theorem arcCycle_eq_of_turns {d d' : DirectedArc F} (h : Turns F d d') :
    arcCycle F d = arcCycle F d' := by
  obtain ⟨a, p, σ, q, τ, rfl, rfl, h'⟩ := exists_of_turns F h
  rw [arcCycle_directedArc, arcCycle_directedArc, ← h']
  exact congrArg Sum.inl (Quot.sound ⟨a, rfl⟩)

theorem dartRegion_startDart (a : Bool) (p : H.crossings) (σ : Bool) :
    dartRegion F.isTransverse (startDart F a p σ) = leftRegion F (directedArc F a p σ) := by
  cases σ
  · rw [← dartRegion_edgeStep a, edgeStep_startDart]
    cases a <;> rfl
  · cases a <;> rfl

theorem cycleRegion_arcCycle (d : DirectedArc F) :
    cycleRegion F (arcCycle F d) = leftRegion F d := by
  have key : ∀ (a : Bool) (i : {i : Fin m // ¬(F.times a i).Nonempty}) (σ : Bool),
      cycleRegion F (.inr (⟨(a, i), F.mem_uncrossed_iff.2 i.2⟩, σ)) = arcSide F a σ (.inr i) :=
    fun a i σ => F.sideMem_unique (F.exists_sideMem (a := a) (i := i) (u := 0)
      (fun h => i.2 ⟨0, h⟩) σ).choose_spec (exists_sideMem_zero F i σ).choose_spec
  obtain ⟨(p | i) | (p | i), σ⟩ := d
  · exact dartRegion_startDart F true p σ
  · refine (key true i σ).trans ?_
    cases σ <;> rfl
  · exact dartRegion_startDart F false p σ
  · refine (key false i σ).trans ?_
    cases σ <;> rfl

/-- Each quadrant is to the left of the start of one directed arc. -/
theorem exists_startDart_eq (z : H.Dart) : ∃ a p σ, startDart F a p σ = z := by
  have key : ∀ a σ, dartOf F a z.1 σ σ = z → ∃ a p σ, startDart F a p σ = z := by
    intro a σ h
    obtain ⟨q, hq⟩ : ∃ q, (bif σ then q else next F a q) = z.1 := by
      cases σ
      exacts [(bijective_next F a).2 z.1, ⟨z.1, rfl⟩]
    exact ⟨a, q, σ, by rw [startDart, hq, h]⟩
  obtain ⟨σ, v, h⟩ := exists_dartOf_eq F true z
  by_cases hv : v = σ
  · exact key true σ (hv ▸ h)
  · obtain rfl : σ = !v := by cases σ <;> cases v <;> simp_all
    exact key false _ ((dartOf_not_eq F true z.1 v).symm.trans h)

theorem startDart_mod_two (a : Bool) (p : H.crossings) (σ : Bool) :
    (startDart F a p σ).2.val % 2 = bif a then 0 else 1 := by
  simp only [startDart, dartOf]
  generalize (signOf F a _ == σ) = s
  cases a <;> cases s <;> rfl

theorem startDart_injective {a a' : Bool} {p p' : H.crossings} {σ σ' : Bool}
    (h : startDart F a p σ = startDart F a' p' σ') : a = a' ∧ p = p' ∧ σ = σ' := by
  obtain rfl : a = a' := by
    have h1 := startDart_mod_two F a p σ
    rw [h, startDart_mod_two] at h1
    cases a <;> cases a' <;> simp_all
  obtain ⟨h1, rfl, -⟩ := dartOf_injective F h
  refine ⟨rfl, ?_, rfl⟩
  cases σ
  exacts [(bijective_next F a).1 h1, h1]

/-- Directed arcs on one boundary cycle follow one another. -/
theorem mk_directedArc_eq {R : H.Region} {z z' : H.Dart} (h : F.SameFace z z') :
    ∀ a p σ a' p' σ' (hR : leftRegion F (directedArc F a p σ) = R)
      (hR' : leftRegion F (directedArc F a' p' σ') = R), startDart F a p σ = z →
      startDart F a' p' σ' = z' →
      Quot.mk (fun d d' : {d : DirectedArc F // leftRegion F d = R} => Turns F d.1 d'.1)
        ⟨_, hR⟩ = Quot.mk _ ⟨_, hR'⟩ := by
  induction h with
  | refl z =>
    intro a p σ a' p' σ' hR hR' h h'
    obtain ⟨rfl, rfl, rfl⟩ := startDart_injective F (h.trans h'.symm)
    rfl
  | symm _ _ _ ih => exact fun a p σ a' p' σ' hR hR' h h' => (ih _ _ _ _ _ _ hR' hR h' h).symm
  | trans x y z hxy _ ih ih' =>
    intro a p σ a' p' σ' hR hR' h h'
    obtain ⟨b, q, τ, hy⟩ := exists_startDart_eq F y
    have hRy : leftRegion F (directedArc F b q τ) = R := by
      rw [← dartRegion_startDart, hy, ← SameFace.dartRegion_eq hxy, ← h, dartRegion_startDart, hR]
    exact (ih _ _ _ _ _ _ hR hRy h hy).trans (ih' _ _ _ _ _ _ hRy hR' hy h')
  | rel x y h =>
    obtain ⟨b, hb⟩ := h
    intro a p σ a' p' σ' hR hR' h h'
    have hpar := F.edgeStep_mod_two b x
    rw [hb, ← h, ← h', startDart_mod_two, startDart_mod_two] at hpar
    obtain rfl : a' = !a := by cases a <;> cases a' <;> simp_all
    by_cases hba : b = a
    · subst hba
      obtain ⟨q, τ, hq, ht⟩ := exists_turns F b p σ
      rw [h, hb, ← h'] at hq
      obtain ⟨-, rfl, rfl⟩ := startDart_injective F hq
      exact Quot.sound ht
    · obtain rfl : b = !a := by cases a <;> cases b <;> simp_all
      obtain ⟨q, τ, hq, ht⟩ := exists_turns F (!a) p' σ'
      rw [h', ← hb, F.involutive_edgeStep, ← h] at hq
      obtain ⟨h1, rfl, rfl⟩ := startDart_injective F hq
      rw [Bool.not_not] at ht
      refine Eq.symm (Quot.sound ?_)
      exact ht

/-- The boundary cycles of a region, read off the arcs. -/
theorem card_turns (R : H.Region) :
    Nat.card (Quot fun d d' : {d : DirectedArc F // leftRegion F d = R} => Turns F d.1 d'.1) =
      Nat.card {x : Cycle F // cycleRegion F x = R} := by
  refine Nat.card_eq_of_bijective (Quot.lift (fun d => ⟨arcCycle F d.1,
    (cycleRegion_arcCycle F d.1).trans d.2⟩) fun d d' h =>
      Subtype.ext (arcCycle_eq_of_turns F h)) ⟨?_, ?_⟩
  · intro x y hxy
    obtain ⟨⟨d, hd⟩, rfl⟩ := Quot.exists_rep x
    obtain ⟨⟨d', hd'⟩, rfl⟩ := Quot.exists_rep y
    have h : arcCycle F d = arcCycle F d' := congrArg Subtype.val hxy
    have key : ∀ a p σ a' p' σ', d = directedArc F a p σ → d' = directedArc F a' p' σ' →
        Quot.mk (fun d d' : {d : DirectedArc F // leftRegion F d = R} => Turns F d.1 d'.1)
          ⟨d, hd⟩ = Quot.mk _ ⟨d', hd'⟩ := by
      rintro a p σ a' p' σ' rfl rfl
      rw [arcCycle_directedArc, arcCycle_directedArc] at h
      exact mk_directedArc_eq F (Quot.eqvGen_exact (Sum.inl_injective h)) _ _ _ _ _ _ hd hd' rfl rfl
    obtain ⟨(p | i) | (p | i), σ⟩ := d <;> obtain ⟨(p' | i') | (p' | i'), σ'⟩ := d'
    · exact key true p σ true p' σ' rfl rfl
    · simp [arcCycle] at h
    · exact key true p σ false p' σ' rfl rfl
    · simp [arcCycle] at h
    · simp [arcCycle] at h
    · simp only [arcCycle, Sum.inr.injEq, Prod.mk.injEq, Subtype.mk.injEq, true_and] at h
      obtain ⟨h1, rfl⟩ := h
      obtain rfl := Subtype.ext h1
      rfl
    · simp [arcCycle] at h
    · simp [arcCycle] at h
    · exact key false p σ true p' σ' rfl rfl
    · simp [arcCycle] at h
    · exact key false p σ false p' σ' rfl rfl
    · simp [arcCycle] at h
    · simp [arcCycle] at h
    · simp [arcCycle] at h
    · simp [arcCycle] at h
    · simp only [arcCycle, Sum.inr.injEq, Prod.mk.injEq, Subtype.mk.injEq, true_and] at h
      obtain ⟨h1, rfl⟩ := h
      obtain rfl := Subtype.ext h1
      rfl
  · rintro ⟨x, hx⟩
    obtain ⟨d, rfl⟩ : ∃ d, arcCycle F d = x := by
      rcases x with z | ⟨⟨⟨a, i⟩, hi⟩, σ⟩
      · obtain ⟨z, rfl⟩ := Quot.exists_rep z
        obtain ⟨a, p, σ, rfl⟩ := exists_startDart_eq F z
        exact ⟨_, arcCycle_directedArc F a p σ⟩
      · cases a
        exacts [⟨(.inr (.inr ⟨i, F.mem_uncrossed_iff.1 hi⟩), σ), rfl⟩,
          ⟨(.inl (.inr ⟨i, F.mem_uncrossed_iff.1 hi⟩), σ), rfl⟩]
    exact ⟨Quot.mk _ ⟨d, (cycleRegion_arcCycle F d).symm.trans hx⟩, rfl⟩

theorem circleOf_of_arcEnds {a : Bool} {x : Arc F a} {p q : H.crossings}
    (h : arcEnds F a x = some (p, q)) :
    circleOf F a p = arcCircle F a x ∧ circleOf F a q = arcCircle F a x := by
  obtain ⟨rfl, rfl⟩ := (arcEnds_eq_some F).1 h
  exact ⟨rfl, circleOf_next F a p⟩

theorem existsUnique_start (a : Bool) (p : H.crossings) :
    ∃! x : Arc F a, ∃ q, arcEnds F a x = some (p, q) :=
  ⟨.inl p, ⟨_, rfl⟩, fun _ ⟨_, h⟩ => ((arcEnds_eq_some F).1 h).1⟩

theorem existsUnique_end (a : Bool) (q : H.crossings) :
    ∃! x : Arc F a, ∃ p, arcEnds F a x = some (p, q) := by
  obtain ⟨p, rfl⟩ := (bijective_next F a).2 q
  refine ⟨.inl p, ⟨_, rfl⟩, fun x ⟨p', h⟩ => ?_⟩
  obtain ⟨rfl, h'⟩ := (arcEnds_eq_some F).1 h
  rw [(bijective_next F a).1 h']

omit [T2Space S] in
theorem surjective_arcCircle (a : Bool) : Surjective (arcCircle F a) := fun i => by
  by_cases h : (F.times a i).Nonempty
  · obtain ⟨t, ht⟩ := h
    exact ⟨.inl ⟨_, ht⟩, core_circleOf_eq F rfl⟩
  · exact ⟨.inr ⟨i, h⟩, rfl⟩

theorem eq_of_arcEnds_eq_none {a : Bool} {x y : Arc F a} (h : arcEnds F a x = none)
    (hxy : arcCircle F a y = arcCircle F a x) : y = x := by
  have hcross : ∀ p : H.crossings, (F.times a (circleOf F a p)).Nonempty := fun p => by
    obtain ⟨t, ht⟩ := exists_core_circleOf F a p
    exact ⟨t, show F.core a _ t ∈ H.crossings from ht ▸ p.2⟩
  rcases x with p | i
  · simp [arcEnds] at h
  rcases y with q | j
  · exact absurd (hcross q) ((show circleOf F a q = i from hxy) ▸ i.2)
  · exact congrArg Sum.inr (Subtype.ext hxy)

theorem arcSide_of_arcEnds {a : Bool} {x : Arc F a} {p q : H.crossings}
    (h : arcEnds F a x = some (p, q)) (v : Bool) :
    arcSide F a v x = dartRegion F.isTransverse (dartOf F a p true v) ∧
      arcSide F a v x = dartRegion F.isTransverse (dartOf F a q false v) := by
  obtain ⟨rfl, rfl⟩ := (arcEnds_eq_some F).1 h
  refine ⟨rfl, ?_⟩
  rw [← edgeStep_dartOf_true, dartRegion_edgeStep]
  rfl

/-- As many arcs of a family have ends as there are crossings. -/
theorem card_isSome (a : Bool) :
    Nat.card {x : Arc F a // (arcEnds F a x).isSome} = Nat.card H.crossings := by
  refine (Nat.card_eq_of_bijective (fun p => ⟨.inl p, rfl⟩) ⟨fun p q h => ?_, ?_⟩).symm
  · exact Sum.inl_injective (congrArg Subtype.val h)
  · rintro ⟨p | i, h⟩
    exacts [⟨p, rfl⟩, absurd h (by simp [arcEnds])]

/-- The boundary cycles of all regions, read off the arcs. -/
theorem sum_card_turns [Fintype H.Region] :
    ∑ R, Nat.card (Quot fun d d' : {d : DirectedArc F // leftRegion F d = R} =>
      Turns F d.1 d'.1) = Nat.card (Cycle F) := by
  have := F.finite_faces
  simp only [card_turns]
  rw [← Nat.card_sigma]
  exact Nat.card_congr (Equiv.sigmaFiberEquiv (cycleRegion F))

end Frame

attribute [local instance] Canon.Floer.Heegaard.PointedHeegaardDiagram.topologicalSpace
  Canon.Floer.Heegaard.PointedHeegaardDiagram.compactSpace
  Canon.Floer.Heegaard.PointedHeegaardDiagram.t2Space
  Canon.Floer.Heegaard.PointedHeegaardDiagram.chartedSpace
  Canon.Floer.Heegaard.PointedHeegaardDiagram.isManifold

/-- The combinatorial diagram of a pointed Heegaard diagram whose circles are directed. -/
def code (D : Canon.Floer.Heegaard.PointedHeegaardDiagram)
    (F : D.curves.CurveFrame D.orientation) : _root_.PointedHeegaardDiagram where
  g := D.genus
  k := D.numBasepoints
  one_le_k := D.numBasepoints_pos
  Point := D.curves.crossings
  instFintypePoint := @Fintype.ofFinite _ F.finite_crossings.to_subtype
  alphaOf := circleOf F true
  betaOf := circleOf F false
  AlphaArc := Arc F true
  instFintypeAlphaArc := by
    have := F.finite_crossings.to_subtype
    exact Fintype.ofFinite _
  BetaArc := Arc F false
  instFintypeBetaArc := by
    have := F.finite_crossings.to_subtype
    exact Fintype.ofFinite _
  alphaCircle := arcCircle F true
  betaCircle := arcCircle F false
  alphaEnds := arcEnds F true
  betaEnds := arcEnds F false
  Region := D.curves.Region
  instFintypeRegion := Fintype.ofFinite _
  alphaLeft := arcSide F true true
  alphaRight := arcSide F true false
  betaLeft := arcSide F false true
  betaRight := arcSide F false false
  positive := isPositive F
  corner := corner F
  alphaEnds_circle _ _ _ h := circleOf_of_arcEnds F h
  betaEnds_circle _ _ _ h := circleOf_of_arcEnds F h
  alpha_tail := existsUnique_start F true
  alpha_head := existsUnique_end F true
  beta_tail := existsUnique_start F false
  beta_head := existsUnique_end F false
  alphaCircle_surjective := surjective_arcCircle F true
  betaCircle_surjective := surjective_arcCircle F false
  alpha_pointFree _ _ := eq_of_arcEnds_eq_none F
  beta_pointFree _ _ := eq_of_arcEnds_eq_none F
  alpha_oneCycle _ _ := reflTransGen_arc F
  beta_oneCycle _ _ := reflTransGen_arc F
  alpha_corner x p q h := by
    obtain ⟨h1, h2⟩ := arcSide_of_arcEnds F h true
    obtain ⟨h3, h4⟩ := arcSide_of_arcEnds F h false
    simp only [dartRegion_dartOf_true, beq_true, beq_false, Bool.not_not] at h1 h2 h3 h4
    exact ⟨h1, h3, h2, h4⟩
  beta_corner x p q h := by
    obtain ⟨h1, h2⟩ := arcSide_of_arcEnds F h true
    obtain ⟨h3, h4⟩ := arcSide_of_arcEnds F h false
    simp only [dartRegion_dartOf_false, beq_true, beq_false] at h1 h2 h3 h4
    exact ⟨h1, h3, h2, h4⟩
  connected R R' := by
    have : ConnectedSpace D.surface := D.isSurfaceOfGenus.connectedSpace
    obtain ⟨⟨z, hz⟩, rfl⟩ := ConnectedComponents.surjective_coe R
    obtain ⟨⟨z', hz'⟩, rfl⟩ := ConnectedComponents.surjective_coe R'
    refine eqvGen_region F isPreconnected_univ (fun a _ x => ?_) (mem_univ z) (mem_univ z')
      (mem_regionSet.2 ⟨hz, rfl⟩) (mem_regionSet.2 ⟨hz', rfl⟩)
    cases a
    exacts [.inr ⟨x, rfl, rfl⟩, .inl ⟨x, rfl, rfl⟩]
  euler_eq := by
    let : Fintype D.curves.Region := Fintype.ofFinite _
    have h := euler_count D F
    have h' := congrArg (Nat.cast (R := ℤ)) (sum_card_turns F)
    rw [Nat.cast_sum] at h'
    rw [Finset.sum_sub_distrib, card_isSome F true, card_isSome F false, Finset.sum_const,
      Finset.card_univ, ← Nat.card_eq_fintype_card, nsmul_eq_mul]
    refine (eq_of_sub_eq_zero ?_).trans (congrArg (fun x => _ - x - _ + _) h'.symm)
    linarith
  basepoint i := ConnectedComponents.mk ⟨D.curves.base i, D.base_mem_complement i⟩
  existsUnique_alpha R := by
    obtain ⟨⟨z, hz⟩, rfl⟩ := ConnectedComponents.surjective_coe R
    refine (existsUnique_congr fun i => ?_).2
      (D.existsUnique_base_alpha z ((mem_complement_iff true).1 hz).1)
    exact eqvGen_region_iff F false (mem_regionSet.2 ⟨hz, rfl⟩)
      (mem_regionSet.2 ⟨D.base_mem_complement i, rfl⟩)
  existsUnique_beta R := by
    obtain ⟨⟨z, hz⟩, rfl⟩ := ConnectedComponents.surjective_coe R
    refine (existsUnique_congr fun i => ?_).2
      (D.existsUnique_base_beta z ((mem_complement_iff true).1 hz).2)
    exact eqvGen_region_iff F true (mem_regionSet.2 ⟨hz, rfl⟩)
      (mem_regionSet.2 ⟨D.base_mem_complement i, rfl⟩)

end Published.Links.Heegaard

end
