/-
The first Reidemeister move on a Khovanov functor to the Burnside category: the generators that
survive and the generators that cancel.
-/
import Canon.Lemmas.Khovanov.BurnsideExists
import Canon.Lemmas.Khovanov.BurnsideFace
import Canon.Lemmas.Khovanov.CubeFaceDegree
import Canon.Lemmas.Khovanov.CurlCube
import Canon.Lemmas.Diagram.MoveSigns
import Canon.Lemmas.Diagram.MoveWrithe

/-!
# A curl and the Khovanov functor to the Burnside category

Let the diagram code `D'` be the code `D` with a curl added at the dart `d`
(`Diagram.PD.ErasesVia`), and let `b` tell whether `d` lies on the over strand: the loop of the
curl is a circle of its own in the states that smooth the new crossing by `b`.  The generators
of `D'` over these states whose loop carries the label `!b` are in bijection with the generators
of `D`, with the same quantum grading when the orientations correspond; the other generators
cancel in pairs along the edge of the new crossing.

For a functor `F'` on the cube of `D'` with the values of a Khovanov functor this gives a family
of surviving elements, closed under the correspondences of the edges in one direction, whose
complement is matched bijectively by the correspondences of the edges of the new crossing.

## Main results

* `KhovanovB.CubeFace.IsCurl.exists_matching`, `KhovanovB.CubeFace.IsCurl.existsUnique_below`,
  `KhovanovB.CubeFace.IsCurl.existsUnique_above`: the three kinds of generators of a cube of
  circles with a curl, and the partners along the edge of the curl.
* `KhovanovB.BurnsideCurl.exists_isCurl_loop`: the face of the states with the loop, on the
  darts.
* `KhovanovB.BurnsideCurl.qDegree_add_card_sign_lift_loop`: the quantum grading of a surviving
  generator.
* `KhovanovB.BurnsideCurl.survivors`, `KhovanovB.BurnsideCurl.mem_survivors_iff_exists_lift`:
  the surviving elements of a functor, which are the lifts from the smaller code.
* `KhovanovB.BurnsideCurl.target_mem_survivors`, `KhovanovB.BurnsideCurl.source_mem_survivors`,
  `KhovanovB.BurnsideCurl.closed_compl_survivors`: the surviving elements are closed forwards,
  or backwards, along the edges.
* `KhovanovB.BurnsideCurl.existsUnique_source_eq`, `KhovanovB.BurnsideCurl.existsUnique_target_eq`:
  the other elements cancel in pairs along the edges of the new crossing.
-/

namespace KhovanovB

open CategoryTheory Diagram Function ReidemeisterII CubeCommutes

namespace CubeFace

section Matching

variable {ι ι' X X' : Type*} [DecidableEq ι] [DecidableEq ι']
  {Circ : (ι → Bool) → Type*} {Circ' : (ι' → Bool) → Type*}
  {circ : ∀ s, X → Circ s} {p q : ι → X} {circ' : ∀ s, X' → Circ' s} {p' q' : ι' → X'}
  {j : ι → ι'} {κ : ι'} {ext : Bool → (ι → Bool) → ι' → Bool} {φ : X → X'} {W : Set X'} {Z : X'}
  {b : Bool}
  {m Δ : Bool → Bool → Bool → ℤ} {sgn : (ι → Bool) → ι → ℤ} {sgn' : (ι' → Bool) → ι' → ℤ}
  {inc : Gen Circ → Gen Circ → ℤ} {inc' : Gen Circ' → Gen Circ' → ℤ}

/-- Every state of the large cube lies over a state of the small cube. -/
theorem IsCurl.eq_ext (hC : IsCurl circ p q circ' p' q' j κ ext φ W Z b) (s' : ι' → Bool) :
    s' = ext (s' κ) fun c => s' (j c) := by
  funext c'
  rcases hC.cases c' with rfl | ⟨c, rfl⟩
  · rw [hC.ext_κ]
  · rw [hC.ext_j]

/-- Along an edge of the large cube other than the edge of the curl, between states in which
the small circle exists, a nonzero incidence number keeps the label of the small circle. -/
theorem IsCurl.label_eq_of_inc_ne_zero (hC : IsCurl circ p q circ' p' q' j κ ext φ W Z b)
    (hI' : IsCubeIncidence circ' p' q' m Δ sgn' inc') {x' y' : Gen Circ'} {c' : ι'}
    (hc' : x'.1 c' = false) (hy' : y'.1 = update x'.1 c' true) (hκ : x'.1 κ = b) (hne : c' ≠ κ)
    (h0 : inc' x' y' ≠ 0) {w : X'} (hw : w ∈ W) :
    y'.2 (circ' y'.1 w) = x'.2 (circ' x'.1 w) := by
  have hag : Agree circ' p' q' x' y' c' := by
    by_contra hna
    exact h0 (hI'.of_not_agree x' y' c' hc' hy' hna)
  obtain ⟨c, rfl⟩ := (hC.cases c').resolve_left hne
  have hx : x'.1 = ext b fun c => x'.1 (j c) := by
    conv_lhs => rw [hC.eq_ext x'.1, hκ]
  refine hag w ?_ ?_
  · rw [hx]
    exact fun h => (hC.pq_other c).1 ((hC.small _ w hw _).1 h)
  · rw [hx]
    exact fun h => (hC.pq_other c).2 ((hC.small _ w hw _).1 h)

/-- **Matching at a curl.**  The generators of the large cube are of three kinds, each in
bijection with the generators of the small cube: the generators `e (inl k)` over the states that
resolve the curl by `false`, and the generators `e (inr (inl k))` over the states that resolve
it by `true`, in both cases with the small circle labelled `b` where it exists; and the lifts
`e (inr (inr k))` with the small circle labelled `!b`.  The incidence number from a generator of
the first kind to a generator of the second kind is not zero exactly when they come from the
same generator of the small cube. -/
theorem IsCurl.exists_matching (hC : IsCurl circ p q circ' p' q' j κ ext φ W Z b)
    (hMS' : ∀ (s' : ι' → Bool) (c' : ι'), s' c' = false →
      MergeOrSplit (circ' s') (circ' (update s' c' true)) (p' c') (q' c'))
    (hMS : ∀ s c, s c = false → MergeOrSplit (circ s) (circ (update s c true)) (p c) (q c))
    (hI : IsCubeIncidence circ p q m Δ sgn inc) (hI' : IsCubeIncidence circ' p' q' m Δ sgn' inc')
    (hm : ∀ a b c, m a b c = m b a c) (hΔ : ∀ a b c, Δ a b c = Δ a c b) (hU : IsUnital m Δ)
    (hsgn : ∀ s c, s c = false → sgn' (ext b s) (j c) = sgn s c)
    (hsgnκ : ∀ s, sgn' (ext false s) κ ≠ 0) :
    ∃ e : Gen Circ ⊕ Gen Circ ⊕ Gen Circ ≃ Gen Circ',
      (∀ k, (e (Sum.inl k)).1 = ext false k.1) ∧
      (∀ k, (e (Sum.inr (Sum.inl k))).1 = ext true k.1) ∧
      (∀ k, ∀ w ∈ W, (e (Sum.inl k)).1 κ = b → (e (Sum.inl k)).2 (circ' _ w) = b) ∧
      (∀ k, ∀ w ∈ W, (e (Sum.inr (Sum.inl k))).1 κ = b →
        (e (Sum.inr (Sum.inl k))).2 (circ' _ w) = b) ∧
      (∀ k, Lift circ circ' (ext b) φ W (!b) k (e (Sum.inr (Sum.inr k)))) ∧
      ∀ k k', inc' (e (Sum.inl k)) (e (Sum.inr (Sum.inl k'))) ≠ 0 ↔ k = k' := by
  cases b with
  | false =>
    obtain ⟨e, h1, h2, h3, h4, h5, -, -⟩ :=
      hC.exists_matching_false hMS' hMS hI hI' hm hΔ hU hsgn
    refine ⟨e, fun k => (h1 k).1, fun k => (h2 k).1, fun k w hw _ => (h1 k).2.2 w hw,
      fun k w _ hκ => ?_, h3, fun k k' => ⟨fun h => ?_, fun h => ?_⟩⟩
    · rw [(h2 k).1, hC.ext_κ] at hκ
      exact Bool.noConfusion hκ
    · by_contra hne
      exact h (h5 k k' hne)
    · subst h
      rw [h4]
      exact hsgnκ k.1
  | true =>
    obtain ⟨e, h1, h2, h3, h4, h5, -, -⟩ :=
      hC.exists_matching_true hMS' hMS hI hI' hm hΔ hU hsgn
    refine ⟨e, fun k => (h1 k).1, fun k => (h2 k).1, fun k w _ hκ => ?_,
      fun k w hw _ => (h2 k).2.2 w hw, h3, fun k k' => ⟨fun h => ?_, fun h => ?_⟩⟩
    · rw [(h1 k).1, hC.ext_κ] at hκ
      exact Bool.noConfusion hκ
    · by_contra hne
      exact h (h5 k k' hne)
    · subst h
      rw [h4]
      exact hsgnκ k.1

/-- **The partner below.**  At a curl, a generator over a state that resolves the curl by
`true`, other than a lift with the small circle labelled `!b`, has exactly one generator of
this kind below it along the edge of the curl with a nonzero incidence number. -/
theorem IsCurl.existsUnique_below (hC : IsCurl circ p q circ' p' q' j κ ext φ W Z b)
    (hMS' : ∀ (s' : ι' → Bool) (c' : ι'), s' c' = false →
      MergeOrSplit (circ' s') (circ' (update s' c' true)) (p' c') (q' c'))
    (hMS : ∀ s c, s c = false → MergeOrSplit (circ s) (circ (update s c true)) (p c) (q c))
    (hI : IsCubeIncidence circ p q m Δ sgn inc) (hI' : IsCubeIncidence circ' p' q' m Δ sgn' inc')
    (hm : ∀ a b c, m a b c = m b a c) (hΔ : ∀ a b c, Δ a b c = Δ a c b) (hU : IsUnital m Δ)
    (hsgn : ∀ s c, s c = false → sgn' (ext b s) (j c) = sgn s c)
    (hsgnκ : ∀ s, sgn' (ext false s) κ ≠ 0) {w₀ : X'} (hw₀ : w₀ ∈ W)
    (x' : Gen Circ') (hκ : x'.1 κ = true)
    (hx : ¬ (x'.1 κ = b ∧ x'.2 (circ' x'.1 w₀) = !b)) :
    ∃! y' : Gen Circ', x'.1 = update y'.1 κ true ∧ y'.1 κ = false ∧
      ¬ (y'.1 κ = b ∧ y'.2 (circ' y'.1 w₀) = !b) ∧ inc' y' x' ≠ 0 := by
  obtain ⟨e, h1, h2, h3, h4, h5, h6⟩ :=
    hC.exists_matching hMS' hMS hI hI' hm hΔ hU hsgn hsgnκ
  have hnb : b ≠ !b := by cases b <;> decide
  obtain ⟨z, rfl⟩ := e.surjective x'
  rcases z with k | k | k
  · rw [h1, hC.ext_κ] at hκ
    exact Bool.noConfusion hκ
  · refine ⟨e (Sum.inl k), ⟨?_, ?_, ?_, (h6 k k).2 rfl⟩, ?_⟩
    · rw [h1, h2]
      exact hC.ext_eq_update true k.1
    · rw [h1, hC.ext_κ]
    · rintro ⟨hb, hl⟩
      exact hnb ((h3 k w₀ hw₀ hb).symm.trans hl)
    · rintro y'' ⟨hy1, hy2, hy3, hy4⟩
      obtain ⟨z'', rfl⟩ := e.surjective y''
      rcases z'' with k'' | k'' | k''
      · rw [(h6 k'' k).1 hy4]
      · rw [h2, hC.ext_κ] at hy2
        exact Bool.noConfusion hy2
      · refine absurd ⟨?_, (h5 k'').2.2 w₀ hw₀⟩ hy3
        rw [(h5 k'').1, hC.ext_κ]
  · refine absurd ⟨?_, (h5 k).2.2 w₀ hw₀⟩ hx
    rw [(h5 k).1, hC.ext_κ]

/-- **The partner above.**  At a curl, a generator over a state that resolves the curl by
`false`, other than a lift with the small circle labelled `!b`, has exactly one generator of
this kind above it along the edge of the curl with a nonzero incidence number. -/
theorem IsCurl.existsUnique_above (hC : IsCurl circ p q circ' p' q' j κ ext φ W Z b)
    (hMS' : ∀ (s' : ι' → Bool) (c' : ι'), s' c' = false →
      MergeOrSplit (circ' s') (circ' (update s' c' true)) (p' c') (q' c'))
    (hMS : ∀ s c, s c = false → MergeOrSplit (circ s) (circ (update s c true)) (p c) (q c))
    (hI : IsCubeIncidence circ p q m Δ sgn inc) (hI' : IsCubeIncidence circ' p' q' m Δ sgn' inc')
    (hm : ∀ a b c, m a b c = m b a c) (hΔ : ∀ a b c, Δ a b c = Δ a c b) (hU : IsUnital m Δ)
    (hsgn : ∀ s c, s c = false → sgn' (ext b s) (j c) = sgn s c)
    (hsgnκ : ∀ s, sgn' (ext false s) κ ≠ 0) {w₀ : X'} (hw₀ : w₀ ∈ W)
    (y' : Gen Circ') (hκ : y'.1 κ = false)
    (hy : ¬ (y'.1 κ = b ∧ y'.2 (circ' y'.1 w₀) = !b)) :
    ∃! x' : Gen Circ', x'.1 = update y'.1 κ true ∧
      ¬ (x'.1 κ = b ∧ x'.2 (circ' x'.1 w₀) = !b) ∧ inc' y' x' ≠ 0 := by
  obtain ⟨e, h1, h2, h3, h4, h5, h6⟩ :=
    hC.exists_matching hMS' hMS hI hI' hm hΔ hU hsgn hsgnκ
  have hnb : b ≠ !b := by cases b <;> decide
  obtain ⟨z, rfl⟩ := e.surjective y'
  rcases z with k | k | k
  · refine ⟨e (Sum.inr (Sum.inl k)), ⟨?_, ?_, (h6 k k).2 rfl⟩, ?_⟩
    · rw [h1, h2]
      exact hC.ext_eq_update true k.1
    · rintro ⟨hb, hl⟩
      exact hnb ((h4 k w₀ hw₀ hb).symm.trans hl)
    · rintro x'' ⟨hx1, hx2, hx3⟩
      have hx4 : x''.1 κ = true := by rw [hx1, update_self]
      obtain ⟨z'', rfl⟩ := e.surjective x''
      rcases z'' with k'' | k'' | k''
      · rw [h1, hC.ext_κ] at hx4
        exact Bool.noConfusion hx4
      · rw [(h6 k k'').1 hx3]
      · refine absurd ⟨?_, (h5 k'').2.2 w₀ hw₀⟩ hx2
        rw [(h5 k'').1, hC.ext_κ]
  · rw [h2, hC.ext_κ] at hκ
    exact Bool.noConfusion hκ
  · refine absurd ⟨?_, (h5 k).2.2 w₀ hw₀⟩ hy
    rw [(h5 k).1, hC.ext_κ]

end Matching

end CubeFace

namespace BurnsideCurl

variable {D D' : PD} {d : D'.Dart} {f : D.Crossing → D'.Crossing} {r : D.Crossing → ZMod 4}

/-- **The face of the loop.**  Let `D` be the code `D'` with the crossing of a curl at the dart
`d` erased.  The cube of circles of `D'` is that of `D` with a curl added, and in the states in
which the loop of the curl is a circle of its own, the image of the arc at a dart of `D` lies on
the circle of the corresponding dart of `D'`. -/
theorem exists_isCurl_loop (hd : D'.edge d = D'.rot d) (h : D'.ErasesVia [d.1] D f r) :
    ∃ (ext : Bool → D.State → D'.State) (φ : D.Edge → D'.Edge) (Z : D'.Edge),
      CubeFace.IsCurl D.circleOf (fun c => D.edgeOf (c, 0)) (fun c => D.edgeOf (c, 2))
        D'.circleOf (fun c => D'.edgeOf (c, 0)) (fun c => D'.edgeOf (c, 2)) f d.1 ext φ
        {D'.edgeOf d} Z (D'.isOver d) ∧
      ∀ (t : D.State) (x : D.Dart), D'.circleOf (ext (D'.isOver d) t) (φ (D.edgeOf x)) =
        D'.dartCircle (ext (D'.isOver d) t) (PD.relabelDart f r x) := by
  obtain ⟨ext, φ, Z, hC, hdart, -, -, -⟩ := PD.exists_isCurl_of_erasesVia_relabelDart hd h
  refine ⟨ext, φ, Z, hC, fun t x => ?_⟩
  have hMS' : ∀ (s' : D'.State) (c' : D'.Crossing), s' c' = false →
      MergeOrSplit (D'.circleOf s') (D'.circleOf (update s' c' true)) (D'.edgeOf (c', 0))
        (D'.edgeOf (c', 2)) := isMergeSplit_of_isPlanar D'.isPlanar
  have hx : D'.edgeOf (PD.relabelDart f r x) ∉ ({D'.edgeOf d} : Set D'.Edge) := by
    intro hmem
    have hmem' : D'.edgeOf (PD.relabelDart f r x) = D'.edgeOf d := hmem
    have hκ : ∀ y, f y ≠ d.1 := (h.2.2.1 d.1).1 (List.mem_singleton.2 rfl)
    rcases (ReidemeisterII.edgeOf_eq_edgeOf_iff _ _).1 hmem' with e | e
    · exact hκ x.1 (congrArg Prod.fst e).symm
    · have e' := congrArg D'.edge e
      rw [D'.edge_edge, hd] at e'
      exact hκ x.1 (congrArg Prod.fst e').symm
  exact ((hC.absorb hMS' t).1 _ (hC.notMem _) _ hx).1 (hdart t x)

/-- **The degree of a lift to the face of the loop.**  A generator of the code with the curl
that lies over a generator of the smaller code, in a state in which the loop is a circle of its
own labelled `!b`, has the degree of that generator lowered by `1` if the loop appears for the
`0`-smoothing of the new crossing, and raised by `2` if it appears for the `1`-smoothing. -/
theorem qDegree_lift_loop {ext : Bool → D.State → D'.State} {φ : D.Edge → D'.Edge} {Z : D'.Edge}
    {b : Bool}
    (hC : CubeFace.IsCurl D.circleOf (fun c => D.edgeOf (c, 0)) (fun c => D.edgeOf (c, 2))
      D'.circleOf (fun c => D'.edgeOf (c, 0)) (fun c => D'.edgeOf (c, 2)) f d.1 ext φ
      {D'.edgeOf d} Z b)
    {s : D.State} {l : D.Circle s → Bool} {l' : D'.Circle (ext b s) → Bool}
    (hl : CubeFace.Lift D.circleOf D'.circleOf (ext b) φ {D'.edgeOf d} (!b) ⟨s, l⟩
      ⟨ext b s, l'⟩) :
    (EnhancedState.mk (ext b s) l').qDegree =
      (EnhancedState.mk s l).qDegree + if b then 2 else -1 := by
  classical
  have hMS' : ∀ (s' : D'.State) (c' : D'.Crossing), s' c' = false →
      MergeOrSplit (D'.circleOf s') (D'.circleOf (update s' c' true)) (D'.edgeOf (c', 0))
        (D'.edgeOf (c', 2)) := isMergeSplit_of_isPlanar D'.isPlanar
  have hq := CubeFace.Lift.qDegree (hC.faceO hMS') hl
  have hne : ({D'.edgeOf d} : Set D'.Edge).Nonempty := Set.singleton_nonempty _
  rw [if_pos hne] at hq
  have hcard : (Finset.univ.filter fun c' => (∀ c, f c ≠ c') ∧ ext b s c' = true).card =
      if b then 1 else 0 := by
    have hset : (Finset.univ.filter fun c' => (∀ c, f c ≠ c') ∧ ext b s c' = true) =
        if b then {d.1} else ∅ := by
      ext c'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨h1, h2⟩
        rcases hC.cases c' with rfl | ⟨c, rfl⟩
        · rw [hC.ext_κ] at h2
          rw [h2]
          simp
        · exact absurd rfl (h1 c)
      · intro hc'
        cases b with
        | false => simp at hc'
        | true =>
          have hc'' : c' = d.1 := by simpa using hc'
          subst hc''
          exact ⟨fun c => hC.j_ne c, hC.ext_κ true s⟩
    rw [hset]
    cases b <;> simp
  rw [qDegree_eq_cube, qDegree_eq_cube]
  show CubeDegree.qDegree (⟨ext b s, l'⟩ : Σ s : D'.State, D'.Circle s → Bool) =
    CubeDegree.qDegree (⟨s, l⟩ : Σ s : D.State, D.Circle s → Bool) + _
  rw [hq, hcard]
  cases b <;> simp
  all_goals ring

/-- **The quantum grading of a lift to the face of the loop.**  Let the oriented code `(D, o)`
be the oriented code `(D', o')` with the crossing of a curl at the dart `d` erased.  A generator
of `D'` that lies over a generator of `D`, in a state in which the loop is a circle of its own
and carries the label opposite to the resolution of the new crossing, has the quantum grading
of that generator: the change of the degree is made up by the sign of the new crossing. -/
theorem qDegree_add_card_sign_lift_loop {o : D.Orientation} {o' : D'.Orientation}
    (hd : D'.edge d = D'.rot d) (hE : D'.ErasesCarrying [d.1] D o'.out o.out)
    {ext : Bool → D.State → D'.State} {φ : D.Edge → D'.Edge} {Z : D'.Edge}
    (hC : CubeFace.IsCurl D.circleOf (fun c => D.edgeOf (c, 0)) (fun c => D.edgeOf (c, 2))
      D'.circleOf (fun c => D'.edgeOf (c, 0)) (fun c => D'.edgeOf (c, 2)) f d.1 ext φ
      {D'.edgeOf d} Z (D'.isOver d))
    {s : D.State} {l : D.Circle s → Bool} {l' : D'.Circle (ext (D'.isOver d) s) → Bool}
    (hl : CubeFace.Lift D.circleOf D'.circleOf (ext (D'.isOver d)) φ {D'.edgeOf d}
      (!D'.isOver d) ⟨s, l⟩ ⟨ext (D'.isOver d) s, l'⟩) :
    (EnhancedState.mk (ext (D'.isOver d) s) l').qDegree +
        (Finset.univ.filter fun c => D'.sign o' c = 1).card -
      2 * (Finset.univ.filter fun c => D'.sign o' c = -1).card =
    (EnhancedState.mk s l).qDegree + (Finset.univ.filter fun c => D.sign o c = 1).card -
      2 * (Finset.univ.filter fun c => D.sign o c = -1).card := by
  have hp := hE.card_filter_sign 1
  have hn := hE.card_filter_sign (-1)
  have hs := D'.sign_of_edge_eq_rot o' d hd
  rw [qDegree_lift_loop hC hl, hp, hn, List.toFinset_cons, List.toFinset_nil, insert_empty_eq,
    Finset.filter_singleton, Finset.filter_singleton, hs]
  cases D'.isOver d <;> simp <;> ring

section Generators

variable {ext : Bool → D.State → D'.State} {φ : D.Edge → D'.Edge} {Z : D'.Edge} {b : Bool}

/-- The incidence numbers of the cube of a planar code, without their signs, form an incidence
function with all signs equal to `1`. -/
theorem isCubeIncidence_abs_planar (D : PD) :
    IsCubeIncidence D.circleOf (fun c => D.edgeOf (c, 0)) (fun c => D.edgeOf (c, 2))
      CubeCommutes.mulCoeff CubeCommutes.comulCoeff (fun _ _ => 1)
      fun x y => |PlanarCube.incidence D x y| := by
  have hsgn : ∀ (s : D.State) (c : D.Crossing), |CubeCommutes.edgeSign s c| = 1 := by
    intro s c
    unfold CubeCommutes.edgeSign
    rw [abs_pow, abs_neg, abs_one, one_pow]
  exact CubeFace.isCubeIncidence_abs (CubeFace.isCubeIncidence_cubeIncidence _ _ _ _ _) hsgn
    (by decide) (by decide)

/-- An entry of the Khovanov differential is not zero exactly when the incidence number of the
cube without its sign is not zero. -/
theorem incidence_ne_zero_iff_abs (D : PD) (x y : EnhancedState D) :
    incidence D x y ≠ 0 ↔
      |PlanarCube.incidence D (EnhancedState.equivSigma D x) (EnhancedState.equivSigma D y)| ≠
        0 := by
  rw [incidence_eq_planarCube D.isPlanar, abs_ne_zero]

/-- **The generators over the generators of the smaller code.**  In a state in which the loop
of the curl is a circle of its own, a labelling is a lift of a labelling of the smaller code
with the loop labelled `!b` exactly when it labels the loop by `!b`. -/
theorem exists_lift_iff
    (hC : CubeFace.IsCurl D.circleOf (fun c => D.edgeOf (c, 0)) (fun c => D.edgeOf (c, 2))
      D'.circleOf (fun c => D'.edgeOf (c, 0)) (fun c => D'.edgeOf (c, 2)) f d.1 ext φ
      {D'.edgeOf d} Z b) (s : D.State) (l' : D'.Circle (ext b s) → Bool) :
    (∃ l, CubeFace.Lift D.circleOf D'.circleOf (ext b) φ {D'.edgeOf d} (!b) ⟨s, l⟩
      ⟨ext b s, l'⟩) ↔ l' (D'.dartCircle (ext b s) d) = !b := by
  have hMS' : ∀ (s' : D'.State) (c' : D'.Crossing), s' c' = false →
      MergeOrSplit (D'.circleOf s') (D'.circleOf (update s' c' true)) (D'.edgeOf (c', 0))
        (D'.edgeOf (c', 2)) := isMergeSplit_of_isPlanar D'.isPlanar
  constructor
  · rintro ⟨l, hl⟩
    exact hl.2.2 (D'.edgeOf d) rfl
  · intro h
    obtain ⟨⟨t, l⟩, ℓ, ht, hx⟩ :=
      CubeFace.exists_lift_of_state (hC.faceO hMS') ⟨ext b s, l'⟩ s rfl
    dsimp only at ht
    subst ht
    have hℓ : ℓ = !b := (hx.2.2 (D'.edgeOf d) rfl).symm.trans h
    subst hℓ
    exact ⟨l, hx⟩

/-- **The label of the loop along the other edges.**  Between two states in which the loop of
the curl is a circle of its own, joined by an edge of the cube, a nonzero entry of the Khovanov
differential joins labellings with the same label on the loop. -/
theorem label_loop_eq_of_incidence_ne_zero
    (hC : CubeFace.IsCurl D.circleOf (fun c => D.edgeOf (c, 0)) (fun c => D.edgeOf (c, 2))
      D'.circleOf (fun c => D'.edgeOf (c, 0)) (fun c => D'.edgeOf (c, 2)) f d.1 ext φ
      {D'.edgeOf d} Z b) {s' : D'.State} {c' : D'.Crossing} (hc' : s' c' = false)
    (hκ : s' d.1 = b) (hne : c' ≠ d.1) {l : D'.Circle s' → Bool}
    {l' : D'.Circle (update s' c' true) → Bool}
    (h0 : incidence D' ⟨s', l⟩ ⟨update s' c' true, l'⟩ ≠ 0) :
    l' (D'.dartCircle (update s' c' true) d) = l (D'.dartCircle s' d) :=
  hC.label_eq_of_inc_ne_zero (isCubeIncidence_abs_planar D')
    (x' := ⟨s', l⟩) (y' := ⟨update s' c' true, l'⟩) hc' rfl hκ hne
    ((incidence_ne_zero_iff_abs D' _ _).1 h0) (w := D'.edgeOf d) rfl

/-- **The partner below.**  Let the state `s'` resolve the crossing of the curl by `0`.  A
labelling of the state above `s'` along the edge of the curl, other than a labelling of a state
with the loop that gives the loop the label `!b`, has exactly one labelling of `s'` of the same
kind in whose Khovanov differential it occurs. -/
theorem existsUnique_below
    (hC : CubeFace.IsCurl D.circleOf (fun c => D.edgeOf (c, 0)) (fun c => D.edgeOf (c, 2))
      D'.circleOf (fun c => D'.edgeOf (c, 0)) (fun c => D'.edgeOf (c, 2)) f d.1 ext φ
      {D'.edgeOf d} Z b) {s' : D'.State} (hs : s' d.1 = false)
    (l' : D'.Circle (update s' d.1 true) → Bool)
    (hl' : ¬ (update s' d.1 true d.1 = b ∧ l' (D'.dartCircle (update s' d.1 true) d) = !b)) :
    ∃! l : D'.Circle s' → Bool, ¬ (s' d.1 = b ∧ l (D'.dartCircle s' d) = !b) ∧
      incidence D' ⟨s', l⟩ ⟨update s' d.1 true, l'⟩ ≠ 0 := by
  have hMS' : ∀ (s' : D'.State) (c' : D'.Crossing), s' c' = false →
      MergeOrSplit (D'.circleOf s') (D'.circleOf (update s' c' true)) (D'.edgeOf (c', 0))
        (D'.edgeOf (c', 2)) := isMergeSplit_of_isPlanar D'.isPlanar
  obtain ⟨⟨t, l⟩, ⟨hy1, hy2, hy3, hy4⟩, huniq⟩ := hC.existsUnique_below hMS'
    (isMergeSplit_of_isPlanar D.isPlanar) (isCubeIncidence_abs_planar D)
    (isCubeIncidence_abs_planar D') CubeRelabel.mulCoeff_comm CubeRelabel.comulCoeff_comm
    isUnital_mulCoeff_comulCoeff (fun _ _ _ => rfl) (fun _ => one_ne_zero)
    (w₀ := D'.edgeOf d) rfl ⟨update s' d.1 true, l'⟩ (update_self _ _ _) hl'
  dsimp only at hy1 hy2 hy3 hy4
  have ht : t = s' := by
    funext c
    by_cases hc : c = d.1
    · rw [hc, hy2, hs]
    · have := congrFun hy1 c
      rw [update_of_ne hc, update_of_ne hc] at this
      exact this.symm
  subst ht
  refine ⟨l, ⟨hy3, (incidence_ne_zero_iff_abs D' _ _).2 hy4⟩, fun l₂ ⟨h1, h2⟩ => ?_⟩
  have := huniq ⟨t, l₂⟩ ⟨rfl, hs, h1, (incidence_ne_zero_iff_abs D' ⟨t, l₂⟩ _).1 h2⟩
  exact eq_of_heq (Sigma.mk.inj this).2

/-- **The partner above.**  Let the state `s'` resolve the crossing of the curl by `0`.  A
labelling of `s'`, other than a labelling of a state with the loop that gives the loop the
label `!b`, has exactly one labelling of the same kind of the state above `s'` along the edge
of the curl that occurs in its Khovanov differential. -/
theorem existsUnique_above
    (hC : CubeFace.IsCurl D.circleOf (fun c => D.edgeOf (c, 0)) (fun c => D.edgeOf (c, 2))
      D'.circleOf (fun c => D'.edgeOf (c, 0)) (fun c => D'.edgeOf (c, 2)) f d.1 ext φ
      {D'.edgeOf d} Z b) {s' : D'.State} (hs : s' d.1 = false)
    (l : D'.Circle s' → Bool) (hl : ¬ (s' d.1 = b ∧ l (D'.dartCircle s' d) = !b)) :
    ∃! l' : D'.Circle (update s' d.1 true) → Bool,
      ¬ (update s' d.1 true d.1 = b ∧ l' (D'.dartCircle (update s' d.1 true) d) = !b) ∧
      incidence D' ⟨s', l⟩ ⟨update s' d.1 true, l'⟩ ≠ 0 := by
  have hMS' : ∀ (s' : D'.State) (c' : D'.Crossing), s' c' = false →
      MergeOrSplit (D'.circleOf s') (D'.circleOf (update s' c' true)) (D'.edgeOf (c', 0))
        (D'.edgeOf (c', 2)) := isMergeSplit_of_isPlanar D'.isPlanar
  obtain ⟨⟨t, l'⟩, ⟨hx1, hx2, hx3⟩, huniq⟩ := hC.existsUnique_above hMS'
    (isMergeSplit_of_isPlanar D.isPlanar) (isCubeIncidence_abs_planar D)
    (isCubeIncidence_abs_planar D') CubeRelabel.mulCoeff_comm CubeRelabel.comulCoeff_comm
    isUnital_mulCoeff_comulCoeff (fun _ _ _ => rfl) (fun _ => one_ne_zero)
    (w₀ := D'.edgeOf d) rfl ⟨s', l⟩ hs hl
  dsimp only at hx1 hx2 hx3
  subst hx1
  refine ⟨l', ⟨hx2, (incidence_ne_zero_iff_abs D' _ _).2 hx3⟩, fun l₂ ⟨h1, h2⟩ => ?_⟩
  have := huniq ⟨update s' d.1 true, l₂⟩
    ⟨rfl, h1, (incidence_ne_zero_iff_abs D' _ ⟨update s' d.1 true, l₂⟩).1 h2⟩
  exact eq_of_heq (Sigma.mk.inj this).2

end Generators


section Functor

variable {ext : Bool → D.State → D'.State} {φ : D.Edge → D'.Edge} {Z : D'.Edge} {b : Bool}
  {P' : ∀ s : D'.State, (D'.Circle s → Bool) → Prop}
  {F' : StrictlyUnitaryLaxFunctor (LocallyDiscrete (Burnside.Cube D'.numCrossings))
    Burnside.FiniteSet.{0}}

/-- **The generators that survive a curl.**  Let `F'` be a functor on the cube of a code with
bijections `e'` from its values to labellings of the circles, let `d` be a dart of a curl and
`b` the resolution of its crossing for which the loop of the curl is a circle of its own.  The
surviving elements are those over the states that resolve the crossing by `b`, whose labelling
gives the loop the label `!b`. -/
def survivors (e' : ∀ s : D'.State, (F'.obj ⟨⟨s⟩⟩).carrier ≃ {l : D'.Circle s → Bool // P' s l})
    (d : D'.Dart) (b : Bool) (v : Burnside.Cube D'.numCrossings) : Set (F'.obj ⟨v⟩).carrier :=
  {x | v.vertex d.1 = b ∧ (e' v.vertex x).1 (D'.dartCircle v.vertex d) = !b}

variable {e' : ∀ s : D'.State, (F'.obj ⟨⟨s⟩⟩).carrier ≃ {l : D'.Circle s → Bool // P' s l}}

/-- **The surviving elements are the lifts.**  Over a state of the face of the loop, an element
survives exactly when its labelling is the lift of a labelling of the smaller code with the
loop labelled `!b`. -/
theorem mem_survivors_iff_exists_lift
    (hC : CubeFace.IsCurl D.circleOf (fun c => D.edgeOf (c, 0)) (fun c => D.edgeOf (c, 2))
      D'.circleOf (fun c => D'.edgeOf (c, 0)) (fun c => D'.edgeOf (c, 2)) f d.1 ext φ
      {D'.edgeOf d} Z b) (s : D.State) (x' : (F'.obj ⟨⟨ext b s⟩⟩).carrier) :
    x' ∈ survivors e' d b ⟨ext b s⟩ ↔
      ∃ l, CubeFace.Lift D.circleOf D'.circleOf (ext b) φ {D'.edgeOf d} (!b) ⟨s, l⟩
        ⟨ext b s, (e' (ext b s) x').1⟩ := by
  rw [exists_lift_iff hC]
  exact ⟨fun h => h.2, fun h => ⟨hC.ext_κ b s, h⟩⟩

section Edges

variable (hedge' : ∀ (s : D'.State) (c : D'.Crossing), s c = false →
      ∀ (f : (⟨⟨Function.update s c true⟩⟩ : LocallyDiscrete (Burnside.Cube D'.numCrossings)) ⟶
          ⟨⟨s⟩⟩)
        (x : (F'.obj ⟨⟨Function.update s c true⟩⟩).carrier) (y : (F'.obj ⟨⟨s⟩⟩).carrier),
        Nat.card {t : (F'.map f).carrier // (F'.map f).source t = x ∧ (F'.map f).target t = y} =
          if differentialCoeff D' ⟨Function.update s c true, (e' _ x).1⟩ ⟨s, (e' s y).1⟩ = 0
          then 0 else 1)

include hedge'

/-- **The survivors are closed forwards.**  If the loop of the curl appears for the
`0`-smoothing of its crossing, the correspondence of an edge of the cube leads from surviving
elements to surviving elements only. -/
theorem target_mem_survivors
    (hC : CubeFace.IsCurl D.circleOf (fun c => D.edgeOf (c, 0)) (fun c => D.edgeOf (c, 2))
      D'.circleOf (fun c => D'.edgeOf (c, 0)) (fun c => D'.edgeOf (c, 2)) f d.1 ext φ
      {D'.edgeOf d} Z false) (s : D'.State) (c : D'.Crossing) (hs : s c = false)
    (g : (⟨⟨update s c true⟩⟩ : LocallyDiscrete (Burnside.Cube D'.numCrossings)) ⟶ ⟨⟨s⟩⟩)
    (t : (F'.map g).carrier)
    (ht : (F'.map g).source t ∈ survivors e' d false ⟨update s c true⟩) :
    (F'.map g).target t ∈ survivors e' d false ⟨s⟩ := by
  obtain ⟨h1, h2⟩ := ht
  have h1' : update s c true d.1 = false := h1
  have hne : c ≠ d.1 := by
    intro hc
    rw [hc, update_self] at h1'
    exact Bool.noConfusion h1'
  have hκ : s d.1 = false := by
    rw [← h1']
    exact (update_of_ne (Ne.symm hne) _ _).symm
  have h0 := incidence_ne_zero_of_edges (e := e') hedge' hs rfl g t
  exact ⟨hκ, (label_loop_eq_of_incidence_ne_zero hC hs hκ hne h0).symm.trans h2⟩

/-- **The survivors are closed backwards.**  If the loop of the curl appears for the
`1`-smoothing of its crossing, the correspondence of an edge of the cube leads to surviving
elements from surviving elements only. -/
theorem source_mem_survivors
    (hC : CubeFace.IsCurl D.circleOf (fun c => D.edgeOf (c, 0)) (fun c => D.edgeOf (c, 2))
      D'.circleOf (fun c => D'.edgeOf (c, 0)) (fun c => D'.edgeOf (c, 2)) f d.1 ext φ
      {D'.edgeOf d} Z true) (s : D'.State) (c : D'.Crossing) (hs : s c = false)
    (g : (⟨⟨update s c true⟩⟩ : LocallyDiscrete (Burnside.Cube D'.numCrossings)) ⟶ ⟨⟨s⟩⟩)
    (t : (F'.map g).carrier) (ht : (F'.map g).target t ∈ survivors e' d true ⟨s⟩) :
    (F'.map g).source t ∈ survivors e' d true ⟨update s c true⟩ := by
  obtain ⟨h1, h2⟩ := ht
  have h1' : s d.1 = true := h1
  have hne : c ≠ d.1 := by
    intro hc
    rw [← hc, hs] at h1'
    exact Bool.noConfusion h1'
  have h0 := incidence_ne_zero_of_edges (e := e') hedge' hs rfl g t
  exact ⟨(update_of_ne (Ne.symm hne) _ _).trans h1',
    (label_loop_eq_of_incidence_ne_zero hC hs h1' hne h0).trans h2⟩

/-- **The elements that do not survive are closed in one direction.**  The correspondences of
the edges of the cube lead from elements that do not survive to such elements only, or they
lead to elements that do not survive from such elements only, according to the resolution for
which the loop of the curl appears. -/
theorem closed_compl_survivors
    (hC : CubeFace.IsCurl D.circleOf (fun c => D.edgeOf (c, 0)) (fun c => D.edgeOf (c, 2))
      D'.circleOf (fun c => D'.edgeOf (c, 0)) (fun c => D'.edgeOf (c, 2)) f d.1 ext φ
      {D'.edgeOf d} Z b) :
    (∀ (s : D'.State) (c : D'.Crossing), s c = false →
      ∀ (g : (⟨⟨update s c true⟩⟩ : LocallyDiscrete (Burnside.Cube D'.numCrossings)) ⟶ ⟨⟨s⟩⟩)
        (t : (F'.map g).carrier), (F'.map g).source t ∈ (survivors e' d b ⟨update s c true⟩)ᶜ →
          (F'.map g).target t ∈ (survivors e' d b ⟨s⟩)ᶜ) ∨
    (∀ (s : D'.State) (c : D'.Crossing), s c = false →
      ∀ (g : (⟨⟨update s c true⟩⟩ : LocallyDiscrete (Burnside.Cube D'.numCrossings)) ⟶ ⟨⟨s⟩⟩)
        (t : (F'.map g).carrier), (F'.map g).target t ∈ (survivors e' d b ⟨s⟩)ᶜ →
          (F'.map g).source t ∈ (survivors e' d b ⟨update s c true⟩)ᶜ) := by
  cases b with
  | false =>
    exact Or.inr fun s c hs g t ht hsrc => ht (target_mem_survivors hedge' hC s c hs g t hsrc)
  | true =>
    exact Or.inl fun s c hs g t hsrc htgt => hsrc (source_mem_survivors hedge' hC s c hs g t htgt)

/-- **Cancelling pairs, from above.**  Let the state `s` resolve the crossing of the curl by
`0`, and let the sets of labellings be closed under the Khovanov differential.  An element
over the state above `s` along the edge of the curl that does not survive is the source of
exactly one element of the correspondence of that edge whose target does not survive. -/
theorem existsUnique_source_eq
    (hC : CubeFace.IsCurl D.circleOf (fun c => D.edgeOf (c, 0)) (fun c => D.edgeOf (c, 2))
      D'.circleOf (fun c => D'.edgeOf (c, 0)) (fun c => D'.edgeOf (c, 2)) f d.1 ext φ
      {D'.edgeOf d} Z b)
    (hP' : ∀ (s : D'.State) (c : D'.Crossing) (l : D'.Circle s → Bool)
      (l' : D'.Circle (update s c true) → Bool),
      incidence D' ⟨s, l⟩ ⟨update s c true, l'⟩ ≠ 0 → (P' s l ↔ P' (update s c true) l'))
    (s : D'.State) (hs : s d.1 = false)
    (g : (⟨⟨update s d.1 true⟩⟩ : LocallyDiscrete (Burnside.Cube D'.numCrossings)) ⟶ ⟨⟨s⟩⟩)
    (x : (F'.obj ⟨⟨update s d.1 true⟩⟩).carrier)
    (hx : x ∉ survivors e' d b ⟨update s d.1 true⟩) :
    ∃! t : (F'.map g).carrier, (F'.map g).source t = x ∧
      (F'.map g).target t ∉ survivors e' d b ⟨s⟩ := by
  obtain ⟨l, ⟨hl1, hl2⟩, huniq⟩ := existsUnique_below hC hs (e' _ x).1 hx
  have hPl : P' s l := (hP' s d.1 l _ hl2).2 (e' _ x).2
  have hy : (e' s ((e' s).symm ⟨l, hPl⟩)).1 = l := by rw [Equiv.apply_symm_apply]
  have hcard := hedge' s d.1 hs g x ((e' s).symm ⟨l, hPl⟩)
  rw [if_neg (by rw [hy]; exact hl2)] at hcard
  have := (F'.map g).finite
  obtain ⟨⟨t, ht1, ht2⟩, -⟩ := Nat.card_eq_one_iff_exists.1 hcard
  refine ⟨t, ⟨ht1, ?_⟩, ?_⟩
  · rw [ht2]
    rintro ⟨h1, h2⟩
    exact hl1 ⟨h1, hy ▸ h2⟩
  · rintro t' ⟨ht1', ht2'⟩
    have h0 := incidence_ne_zero_of_edges (e := e') hedge' hs rfl g t'
    rw [ht1'] at h0
    have hl' := huniq (e' s ((F'.map g).target t')).1 ⟨ht2', h0⟩
    have hy' : (F'.map g).target t' = (e' s).symm ⟨l, hPl⟩ := by
      apply (e' s).injective
      apply Subtype.ext
      rw [hl', hy]
    exact eq_of_edges (e := e') hedge' hs rfl g (ht1'.trans ht1.symm) (hy'.trans ht2.symm)

/-- **Cancelling pairs, from below.**  Let the state `s` resolve the crossing of the curl by
`0`, and let the sets of labellings be closed under the Khovanov differential.  An element
over `s` that does not survive is the target of exactly one element of the correspondence of
the edge of the curl whose source does not survive. -/
theorem existsUnique_target_eq
    (hC : CubeFace.IsCurl D.circleOf (fun c => D.edgeOf (c, 0)) (fun c => D.edgeOf (c, 2))
      D'.circleOf (fun c => D'.edgeOf (c, 0)) (fun c => D'.edgeOf (c, 2)) f d.1 ext φ
      {D'.edgeOf d} Z b)
    (hP' : ∀ (s : D'.State) (c : D'.Crossing) (l : D'.Circle s → Bool)
      (l' : D'.Circle (update s c true) → Bool),
      incidence D' ⟨s, l⟩ ⟨update s c true, l'⟩ ≠ 0 → (P' s l ↔ P' (update s c true) l'))
    (s : D'.State) (hs : s d.1 = false)
    (g : (⟨⟨update s d.1 true⟩⟩ : LocallyDiscrete (Burnside.Cube D'.numCrossings)) ⟶ ⟨⟨s⟩⟩)
    (y : (F'.obj ⟨⟨s⟩⟩).carrier) (hy : y ∉ survivors e' d b ⟨s⟩) :
    ∃! t : (F'.map g).carrier, (F'.map g).target t = y ∧
      (F'.map g).source t ∉ survivors e' d b ⟨update s d.1 true⟩ := by
  obtain ⟨l', ⟨hl1, hl2⟩, huniq⟩ := existsUnique_above hC hs (e' s y).1 hy
  have hPl : P' (update s d.1 true) l' := (hP' s d.1 _ l' hl2).1 (e' s y).2
  have hx : (e' _ ((e' (update s d.1 true)).symm ⟨l', hPl⟩)).1 = l' := by
    rw [Equiv.apply_symm_apply]
  have hcard := hedge' s d.1 hs g ((e' (update s d.1 true)).symm ⟨l', hPl⟩) y
  rw [if_neg (by rw [hx]; exact hl2)] at hcard
  have := (F'.map g).finite
  obtain ⟨⟨t, ht1, ht2⟩, -⟩ := Nat.card_eq_one_iff_exists.1 hcard
  refine ⟨t, ⟨ht2, ?_⟩, ?_⟩
  · rw [ht1]
    rintro ⟨h1, h2⟩
    exact hl1 ⟨h1, hx ▸ h2⟩
  · rintro t' ⟨ht1', ht2'⟩
    have h0 := incidence_ne_zero_of_edges (e := e') hedge' hs rfl g t'
    rw [ht1'] at h0
    have hl'' := huniq (e' _ ((F'.map g).source t')).1 ⟨ht2', h0⟩
    have hx' : (F'.map g).source t' = (e' (update s d.1 true)).symm ⟨l', hPl⟩ := by
      apply (e' (update s d.1 true)).injective
      apply Subtype.ext
      rw [hl'', hx]
    exact eq_of_edges (e := e') hedge' hs rfl g (hx'.trans ht1.symm) (ht1'.trans ht2.symm)

end Edges

end Functor

end BurnsideCurl

end KhovanovB
