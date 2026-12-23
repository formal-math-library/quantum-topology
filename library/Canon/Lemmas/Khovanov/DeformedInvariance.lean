/-
The deformed cube of a code with labelled components along tracked Reidemeister moves.
-/
import Canon.Lemmas.Diagram.MoveSigns
import Canon.Lemmas.Diagram.SignRestrict
import Canon.Lemmas.Diagram.TrackedChain
import Canon.Lemmas.Diagram.TriangleWrithe
import Canon.Lemmas.Khovanov.DeformedCodes
import Canon.Lemmas.Khovanov.DeformedDegree
import Canon.Lemmas.Khovanov.DeformedSigns
import Canon.Lemmas.Khovanov.DeformedWeights

/-!
# The deformed complex along tracked moves

For an oriented code with labelled components, weights of the labels and signs at the crossings
give numbers at the crossings, and with them the deformed cube, filtered by minus the quantum
grading.  Along a relabelling or one of the first two Reidemeister moves that carry directions and
labels this complex is kept up to filtered homotopy equivalence, for suitable signs on the smaller
code.

## Main definitions

* `KhovanovB.labelledWeight`, `KhovanovB.labelledDifferential`, `KhovanovB.labelledFiltration`.

## Main results

* `KhovanovB.exists_signs_of_isoTracking`: relabellings.
* `KhovanovB.exists_signs_of_isTrackedMove_curl`: the first move.
* `KhovanovB.exists_signs_of_isTrackedMove_bigon`: the second move.
* `KhovanovB.filteredHomotopyEquiv_labelled_signs`: the choice of the signs does not matter.
* `KhovanovB.filteredHomotopyEquiv_enhancedStates`: the same complex on the enhanced states.
-/

namespace KhovanovB

open FilteredComplex Diagram Diagram.PD CubeCommutes

variable {ι R : Type*} [CommRing R]

/-- The number at a crossing of a labelled code for weights of the labels and signs at the
crossings: the sign times the difference of the weights of the over and the under strand. -/
def labelledWeight (X : LabelledCode ι) (w : ι → R) (s : X.code.Crossing → ℤˣ)
    (c : X.code.Crossing) : R :=
  ((s c : ℤ) : R) * (w (X.label (X.code.overComponent c)) - w (X.label (X.code.underComponent c)))

/-- The differential of the deformed cube of a labelled code. -/
noncomputable def labelledDifferential (X : LabelledCode ι) (w : ι → R)
    (s : X.code.Crossing → ℤˣ) :
    ((Σ t : X.code.State, X.code.Circle t → Bool) → R) →ₗ[R]
      ((Σ t : X.code.State, X.code.Circle t → Bool) → R) :=
  (deformedMatrix X.code.circleOf (fun c => X.code.edgeOf (c, 0)) (fun c => X.code.edgeOf (c, 2))
    (labelledWeight X w s)).vecMulLinear

/-- The filtration of the deformed cube of a labelled code by minus the quantum grading. -/
noncomputable def labelledFiltration (R : Type*) [CommRing R] (X : LabelledCode ι) :
    ℤ → Submodule R ((Σ t : X.code.State, X.code.Circle t → Bool) → R) :=
  degreeFiltration (Pi.basisFun R (Σ t : X.code.State, X.code.Circle t → Bool)) fun x =>
    2 * ((Finset.univ.filter fun c => X.code.sign X.orient c = -1).card : ℤ) -
      ((Finset.univ.filter fun c => X.code.sign X.orient c = 1).card : ℤ) - CubeDegree.qDegree x

/-- A relabelling of labelled codes carries the numbers at the crossings. -/
theorem labelledWeight_of_carried {X Y : LabelledCode ι} {f : X.code.Crossing → Y.code.Crossing}
    {r : X.code.Crossing → ZMod 4}
    (hover : ∀ x i, Y.code.isOver (f x, i + r x) = X.code.isOver (x, i))
    (htrack : ∀ x i, Y.track (f x, i + r x) = X.track (x, i)) (w : ι → R)
    (s : Y.code.Crossing → ℤˣ) (c : X.code.Crossing) :
    labelledWeight Y w s (f c) = labelledWeight X w (fun x => s (f x)) c := by
  unfold labelledWeight
  rw [label_overComponent_of_carried (lab := X.label) (lab' := Y.label) (hover c) fun i =>
      congrArg Prod.snd (htrack c i),
    label_underComponent_of_carried (lab := X.label) (lab' := Y.label) (hover c) fun i =>
      congrArg Prod.snd (htrack c i)]

variable {X Y : LabelledCode ι}

/-- **The deformed complex along a relabelling.**  The signs of the relabelled code, carried
back, give an equivalent complex. -/
theorem exists_signs_of_isoTracking (hX : X.code.IsPlanar) (hY : Y.code.IsPlanar)
    (h : IsoTracking X Y) (w : ι → R) (s : Y.code.Crossing → ℤˣ)
    (hs : ∀ d : Y.code.Dart, s d.1 * s (Y.code.edge d).1 =
      if Y.code.isOver d = Y.code.isOver (Y.code.edge d) then -1 else 1) :
    ∃ t : X.code.Crossing → ℤˣ,
      (∀ d : X.code.Dart, t d.1 * t (X.code.edge d).1 =
        if X.code.isOver d = X.code.isOver (X.code.edge d) then -1 else 1) ∧
      FilteredHomotopyEquiv (labelledDifferential Y w s) (labelledFiltration R Y)
        (labelledDifferential X w t) (labelledFiltration R X) := by
  obtain ⟨hl, e, r, hedge, hover, htr⟩ := h
  have hc : IsoCarrying X.code Y.code X.orient.out Y.orient.out :=
    ⟨hl, e, r, hedge, hover, fun c i => congrArg Prod.fst (htr c i)⟩
  refine ⟨fun c => s (e c), signs_of_relabel hedge hover hs, ?_⟩
  unfold labelledFiltration
  rw [hc.card_filter_sign 1, hc.card_filter_sign (-1)]
  exact filteredHomotopyEquiv_deformed_of_isIsoVia hX hY ⟨hl, hedge, hover⟩ _ _
    (labelledWeight_of_carried hover htr w s) _

/-- **The deformed complex along the first Reidemeister move.**  The signs of the code with the
curl, restricted, give an equivalent complex. -/
theorem exists_signs_of_isTrackedMove_curl (hX : X.code.IsPlanar) (hY : Y.code.IsPlanar)
    {τ : Bool × Bool} (h : IsTrackedMove (.inl τ) X Y) (w : ι → R) (s : Y.code.Crossing → ℤˣ)
    (hs : ∀ d : Y.code.Dart, s d.1 * s (Y.code.edge d).1 =
      if Y.code.isOver d = Y.code.isOver (Y.code.edge d) then -1 else 1) :
    ∃ t : X.code.Crossing → ℤˣ,
      (∀ d : X.code.Dart, t d.1 * t (X.code.edge d).1 =
        if X.code.isOver d = X.code.isOver (X.code.edge d) then -1 else 1) ∧
      FilteredHomotopyEquiv (labelledDifferential Y w s) (labelledFiltration R Y)
        (labelledDifferential X w t) (labelledFiltration R X) := by
  obtain ⟨d, hd, -, -, hE⟩ := h
  obtain ⟨f, r, hvia, htr⟩ := hE
  have hc : Y.code.ErasesCarrying [d.1] X.code Y.orient.out X.orient.out :=
    ⟨f, r, hvia, fun x i => congrArg Prod.fst (htr x i)⟩
  refine ⟨fun c => s (f c), hvia.signs_of_curl hd hs, ?_⟩
  have key := filteredHomotopyEquiv_deformed_of_curl (R := R) hX hY hd hvia
    (labelledWeight X w fun c => s (f c)) (labelledWeight Y w s)
    (labelledWeight_of_carried hvia.2.2.2.2 htr w s)
    (deformedMatrix_circleOf_mul_self hY s hs fun a => w (Y.label a))
    (2 * ((Finset.univ.filter fun c => X.code.sign X.orient c = -1).card : ℤ) -
      ((Finset.univ.filter fun c => X.code.sign X.orient c = 1).card : ℤ))
  have hk : (2 * ((Finset.univ.filter fun c => X.code.sign X.orient c = -1).card : ℤ) -
        ((Finset.univ.filter fun c => X.code.sign X.orient c = 1).card : ℤ)) +
        (if Y.code.isOver d then 2 else -1) =
      2 * ((Finset.univ.filter fun c => Y.code.sign Y.orient c = -1).card : ℤ) -
        ((Finset.univ.filter fun c => Y.code.sign Y.orient c = 1).card : ℤ) := by
    rw [hc.card_filter_sign 1, hc.card_filter_sign (-1), List.toFinset_cons, List.toFinset_nil,
      insert_empty_eq, Finset.filter_singleton, Finset.filter_singleton,
      Y.code.sign_of_edge_eq_rot Y.orient d hd]
    cases Y.code.isOver d <;> simp <;> ring
  rw [hk] at key
  exact key

/-- **The deformed complex along the second Reidemeister move.**  The signs of the code with the
bigon, restricted, give an equivalent complex. -/
theorem exists_signs_of_isTrackedMove_bigon (hX : X.code.IsPlanar) (hY : Y.code.IsPlanar)
    {τ : Bool × Bool} (h : IsTrackedMove (.inr (.inl τ)) X Y) (w : ι → R)
    (s : Y.code.Crossing → ℤˣ)
    (hs : ∀ d : Y.code.Dart, s d.1 * s (Y.code.edge d).1 =
      if Y.code.isOver d = Y.code.isOver (Y.code.edge d) then -1 else 1) :
    ∃ t : X.code.Crossing → ℤˣ,
      (∀ d : X.code.Dart, t d.1 * t (X.code.edge d).1 =
        if X.code.isOver d = X.code.isOver (X.code.edge d) then -1 else 1) ∧
      FilteredHomotopyEquiv (labelledDifferential Y w s) (labelledFiltration R Y)
        (labelledDifferential X w t) (labelledFiltration R X) := by
  obtain ⟨a, b, hne, hab, hba, hoa, hob, -, -, hE⟩ := h
  obtain ⟨f, r, hvia, htr⟩ := hE
  have hover : Y.code.isOver a ≠ Y.code.isOver b := by
    rw [hoa, hob]
    exact Bool.noConfusion
  have hc : Y.code.ErasesCarrying [a.1, b.1] X.code Y.orient.out X.orient.out :=
    ⟨f, r, hvia, fun x i => congrArg Prod.fst (htr x i)⟩
  refine ⟨fun c => s (f c), hvia.signs_of_bigon hne hab hba hs, ?_⟩
  have key := filteredHomotopyEquiv_deformed_of_bigon (R := R) hX hY hne hab hba hover hvia
    (labelledWeight X w fun c => s (f c)) (labelledWeight Y w s)
    (labelledWeight_of_carried hvia.2.2.2.2 htr w s)
    (deformedMatrix_circleOf_mul_self hY s hs fun a => w (Y.label a))
    (2 * ((Finset.univ.filter fun c => X.code.sign X.orient c = -1).card : ℤ) -
      ((Finset.univ.filter fun c => X.code.sign X.orient c = 1).card : ℤ))
  have hsum := Y.code.sign_add_sign_of_bigon Y.orient a b hab hba hover
  have hcard : ∀ ε : ℤ, ε = 1 ∨ ε = -1 →
      (([a.1, b.1] : List Y.code.Crossing).toFinset.filter
        fun c' => Y.code.sign Y.orient c' = ε).card = 1 := by
    intro ε hε
    rw [List.toFinset_cons, List.toFinset_cons, List.toFinset_nil, insert_empty_eq,
      Finset.filter_insert, Finset.filter_singleton]
    rcases Y.code.sign_eq_one_or Y.orient a.1 with ha | ha <;>
      rcases Y.code.sign_eq_one_or Y.orient b.1 with hb | hb <;>
      rcases hε with rfl | rfl <;> rw [ha, hb] at hsum <;> simp [ha, hb] at hsum ⊢
  have hk : (2 * ((Finset.univ.filter fun c => X.code.sign X.orient c = -1).card : ℤ) -
        ((Finset.univ.filter fun c => X.code.sign X.orient c = 1).card : ℤ)) + 1 =
      2 * ((Finset.univ.filter fun c => Y.code.sign Y.orient c = -1).card : ℤ) -
        ((Finset.univ.filter fun c => Y.code.sign Y.orient c = 1).card : ℤ) := by
    rw [hc.card_filter_sign 1, hc.card_filter_sign (-1), hcard 1 (Or.inl rfl),
      hcard (-1) (Or.inr rfl)]
    push_cast
    ring
  rw [hk] at key
  exact key

/-- Two choices of signs on a planar labelled code give equivalent deformed complexes. -/
theorem filteredHomotopyEquiv_labelled_signs (hX : X.code.IsPlanar) (w : ι → R)
    {s s' : X.code.Crossing → ℤˣ}
    (hs : ∀ d : X.code.Dart, s d.1 * s (X.code.edge d).1 =
      if X.code.isOver d = X.code.isOver (X.code.edge d) then -1 else 1)
    (hs' : ∀ d : X.code.Dart, s' d.1 * s' (X.code.edge d).1 =
      if X.code.isOver d = X.code.isOver (X.code.edge d) then -1 else 1) :
    FilteredHomotopyEquiv (labelledDifferential X w s) (labelledFiltration R X)
      (labelledDifferential X w s') (labelledFiltration R X) :=
  filteredHomotopyEquiv_deformedMatrix_signs hX hs hs'
    (fun c => w (X.label (X.code.overComponent c)) - w (X.label (X.code.underComponent c))) _

/-- On the enhanced states the filtration of a labelled code, reindexed, is the filtration by
the quantum grading less a number `m`. -/
theorem filteredHomotopyEquiv_enhancedStates (X : LabelledCode ι) (w : ι → R)
    (s : X.code.Crossing → ℤˣ) (m : ℤ) :
    FilteredHomotopyEquiv (labelledDifferential X w s)
      (fun p => labelledFiltration R X (2 * p - m))
      ((deformedMatrix X.code.circleOf (fun c => X.code.edgeOf (c, 0))
        (fun c => X.code.edgeOf (c, 2)) (labelledWeight X w s)).submatrix
          (EnhancedState.equivSigma X.code) (EnhancedState.equivSigma X.code)).vecMulLinear
      (fun p => ⨆ (j : ℤ) (_ : j - m ≤ -2 * p), quantumGrading R X.code X.orient j) := by
  have key := (filteredHomotopyEquiv_reindex
    (deformedMatrix X.code.circleOf (fun c => X.code.edgeOf (c, 0))
        (fun c => X.code.edgeOf (c, 2)) (labelledWeight X w s))
    ((deformedMatrix X.code.circleOf (fun c => X.code.edgeOf (c, 0))
        (fun c => X.code.edgeOf (c, 2)) (labelledWeight X w s)).submatrix
          (EnhancedState.equivSigma X.code) (EnhancedState.equivSigma X.code))
    (EnhancedState.equivSigma X.code) (fun _ => 1)
    (fun x y => by simp [Matrix.submatrix_apply])
    (fun x => 2 * ((Finset.univ.filter fun c => X.code.sign X.orient c = -1).card : ℤ) -
      ((Finset.univ.filter fun c => X.code.sign X.orient c = 1).card : ℤ) -
        CubeDegree.qDegree x)).comap fun p => 2 * p - m
  have hF : (fun p : ℤ => ⨆ (j : ℤ) (_ : j - m ≤ -2 * p), quantumGrading R X.code X.orient j) =
      fun p => degreeFiltration (Pi.basisFun R (EnhancedState X.code)) (fun x =>
        2 * ((Finset.univ.filter fun c => X.code.sign X.orient c = -1).card : ℤ) -
          ((Finset.univ.filter fun c => X.code.sign X.orient c = 1).card : ℤ) -
            CubeDegree.qDegree (EnhancedState.equivSigma X.code x)) (2 * p - m) := by
    funext p
    ext f
    rw [mem_iSup_quantumGrading_iff, mem_degreeFiltration_basisFun_iff]
    refine forall_congr' fun x => imp_congr_right fun _ => ?_
    rw [quantumDegree_eq_qDegree]
    omega
  rw [hF]
  exact key

end KhovanovB
