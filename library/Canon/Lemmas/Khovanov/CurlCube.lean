/-
A curl in a cube of circles: the two layers matched by the curl and the layer that is left.
-/
import Canon.Lemmas.Khovanov.CubeFace
import Canon.Lemmas.Khovanov.BigonDiagram

/-!
# A curl in a cube of circles

A cube of circles (see `Canon.Lemmas.Khovanov.BigonCube`) has a curl at a crossing `κ` when the
other crossings are those of a smaller cube and the two resolutions of `κ` behave as the two
smoothings of a kink of a link diagram: resolving `κ` by `!b` gives the circles of the small cube,
and resolving it by `b` gives one more circle, made of the points of a set `W`.

The generators of the large cube are then of three kinds, each in bijection with the generators
of the small cube: those over the states with `κ` resolved by `!b`, and those over the states with
`κ` resolved by `b` in which the small circle is labelled `false` or `true`.  The edge at `κ`
matches two of the three kinds, with incidence numbers `1` or `-1` on matched pairs and `0`
otherwise, and the third kind carries the incidence numbers of the small cube.  This is the input
of the cancellation lemmas for the first Reidemeister move.

## Main definitions and results

* `KhovanovB.CubeFace.inc_merge_small`, `KhovanovB.CubeFace.inc_split_small`: the incidence
  numbers along an edge that merges a small circle labelled `false` into another circle, or
  splits off a small circle labelled `true`.
* `KhovanovB.CubeFace.IsCurl`: the hypotheses.
* `KhovanovB.CubeFace.IsCurl.faceO`: the states with the small circle form a face of the large
  cube with a spectator circle.
* `KhovanovB.CubeFace.IsCurl.exists_matching_false`, `KhovanovB.CubeFace.IsCurl.exists_matching_true`:
  the three kinds of generators and their incidence numbers, when the small circle appears for
  the resolution `false`, respectively `true`, of `κ`.
-/

namespace KhovanovB

namespace CubeFace

open Function ReidemeisterII CubeCommutes

variable {Λ : Type*} [CommRing Λ]

section SmallCircle

variable {ι X : Type*} [DecidableEq ι] {Circ : (ι → Bool) → Type*} {circ : ∀ s, X → Circ s}
  {p q : ι → X} {m Δ : Bool → Bool → Bool → Λ} {sgn : (ι → Bool) → ι → Λ}
  {inc : Gen Circ → Gen Circ → Λ}

/-- **An edge that merges a small circle labelled `false`.**  Let the points of `W` form a circle
of the state `s`, let one of the two marked points at the crossing `κ` lie in `W` and the other
one be the point `Z` outside `W`.  For a generator `x` over `s` that labels this circle `false`
and a generator `y` over the state with `κ` resolved by `1` instead, the incidence number is the
sign of the edge if the labels of `x` and `y` agree away from `W`, and zero otherwise. -/
theorem inc_merge_small (hI : IsCubeIncidence circ p q m Δ sgn inc) (hU : IsUnital m Δ)
    {s : ι → Bool} {κ : ι} (hκ : s κ = false)
    (hms : MergeOrSplit (circ s) (circ (update s κ true)) (p κ) (q κ)) {W : Set X} {Z : X}
    (hZ : Z ∉ W) (hsmall : ∀ w ∈ W, ∀ y, circ s w = circ s y ↔ y ∈ W)
    (hpq : (p κ ∈ W ∧ q κ = Z) ∨ (q κ ∈ W ∧ p κ = Z)) {x y : Gen Circ} (hx : x.1 = s)
    (hy : y.1 = update s κ true) (hW : ∀ w ∈ W, x.2 (circ x.1 w) = false) :
    ((∀ z, z ∉ W → x.2 (circ x.1 z) = y.2 (circ y.1 z)) → inc x y = sgn s κ) ∧
      (¬ (∀ z, z ∉ W → x.2 (circ x.1 z) = y.2 (circ y.1 z)) → inc x y = 0) := by
  obtain ⟨sx, LO⟩ := x
  obtain ⟨sy, LI⟩ := y
  dsimp only at hx hy hW ⊢
  subst hx
  subst hy
  have hc : (⟨sx, LO⟩ : Gen Circ).1 κ = false := hκ
  have hedge : (⟨update sx κ true, LI⟩ : Gen Circ).1 =
      update (⟨sx, LO⟩ : Gen Circ).1 κ true := rfl
  have hne : circ sx (p κ) ≠ circ sx (q κ) := by
    rcases hpq with ⟨hp, hq⟩ | ⟨hq, hp⟩
    · intro h
      exact hZ (hq ▸ (hsmall _ hp _).1 h)
    · intro h
      exact hZ (hp ▸ (hsmall _ hq _).1 h.symm)
  have hA := absorb_of_refines (hms.merge hne) hsmall hpq
  have hpI : circ (update sx κ true) (p κ) = circ (update sx κ true) Z := by
    rcases hpq with ⟨hp, -⟩ | ⟨-, hp⟩
    · exact hA.2 _ hp
    · rw [hp]
  have hcore : Agree circ p q ⟨sx, LO⟩ ⟨update sx κ true, LI⟩ κ ↔
      ∀ z, z ∉ W → circ sx z ≠ circ sx Z → LO (circ sx z) = LI (circ (update sx κ true) z) := by
    unfold Agree
    dsimp only
    constructor
    · intro h z hz hzZ
      refine (h z ?_ ?_).symm
      · rcases hpq with ⟨hp, -⟩ | ⟨-, hp⟩
        · intro h'
          exact hz ((hsmall _ hp z).1 h'.symm)
        · rw [hp]
          exact hzZ
      · rcases hpq with ⟨-, hq⟩ | ⟨hq, -⟩
        · rw [hq]
          exact hzZ
        · intro h'
          exact hz ((hsmall _ hq z).1 h'.symm)
    · intro h z hzp hzq
      have hz : z ∉ W := by
        intro hzW
        rcases hpq with ⟨hp, -⟩ | ⟨hq, -⟩
        · exact hzp ((hsmall _ hzW _).2 hp)
        · exact hzq ((hsmall _ hzW _).2 hq)
      have hzZ : circ sx z ≠ circ sx Z := by
        rcases hpq with ⟨-, hq⟩ | ⟨-, hp⟩
        · rw [← hq]
          exact hzq
        · rw [← hp]
          exact hzp
      exact (h z hz hzZ).symm
  have hval : m (LO (circ sx (p κ))) (LO (circ sx (q κ))) (LI (circ (update sx κ true) (p κ))) =
      if LI (circ (update sx κ true) Z) = LO (circ sx Z) then 1 else 0 := by
    rw [hpI]
    rcases hpq with ⟨hp, hq⟩ | ⟨hq, hp⟩
    · rw [hW _ hp, hq, hU.m_left]
    · rw [hW _ hq, hp, hU.m_right]
  constructor
  · intro hM
    have hag : Agree circ p q ⟨sx, LO⟩ ⟨update sx κ true, LI⟩ κ :=
      hcore.2 fun z hz _ => hM z hz
    have key := hI.merge _ _ κ hc hedge hag hne
    dsimp only at key
    rw [key, hval, if_pos (hM Z hZ).symm, mul_one]
  · intro hM
    by_cases hag : Agree circ p q ⟨sx, LO⟩ ⟨update sx κ true, LI⟩ κ
    · have key := hI.merge _ _ κ hc hedge hag hne
      dsimp only at key
      rw [key, hval, if_neg, mul_zero]
      intro hZl
      apply hM
      intro z hz
      by_cases hzZ : circ sx z = circ sx Z
      · have hzI : circ (update sx κ true) z = circ (update sx κ true) Z :=
          (hA.1 z hz Z hZ).2 hzZ
        rw [hzZ, hzI, hZl]
      · exact hcore.1 hag z hz hzZ
    · exact hI.of_not_agree _ _ κ hc hedge hag

/-- **An edge that splits off a small circle labelled `true`.**  Let the points of `W` form a
circle of the state obtained from `s` by resolving the crossing `κ` by `1`, let one of the two
marked points at `κ` lie in `W` and the other one be the point `Z` outside `W`.  For a generator
`x` over `s` and a generator `y` over the other state that labels this circle `true`, the
incidence number is the sign of the edge if the labels of `x` and `y` agree away from `W`, and
zero otherwise. -/
theorem inc_split_small (hI : IsCubeIncidence circ p q m Δ sgn inc) (hU : IsUnital m Δ)
    {s : ι → Bool} {κ : ι} (hκ : s κ = false)
    (hms : MergeOrSplit (circ s) (circ (update s κ true)) (p κ) (q κ)) {W : Set X} {Z : X}
    (hZ : Z ∉ W)
    (hsmall : ∀ w ∈ W, ∀ y, circ (update s κ true) w = circ (update s κ true) y ↔ y ∈ W)
    (hpq : (p κ ∈ W ∧ q κ = Z) ∨ (q κ ∈ W ∧ p κ = Z)) {x y : Gen Circ} (hx : x.1 = s)
    (hy : y.1 = update s κ true) (hW : ∀ w ∈ W, y.2 (circ y.1 w) = true) :
    ((∀ z, z ∉ W → y.2 (circ y.1 z) = x.2 (circ x.1 z)) → inc x y = sgn s κ) ∧
      (¬ (∀ z, z ∉ W → y.2 (circ y.1 z) = x.2 (circ x.1 z)) → inc x y = 0) := by
  obtain ⟨sx, LI⟩ := x
  obtain ⟨sy, LO⟩ := y
  dsimp only at hx hy hW ⊢
  subst hx
  subst hy
  have hc : (⟨sx, LI⟩ : Gen Circ).1 κ = false := hκ
  have hedge : (⟨update sx κ true, LO⟩ : Gen Circ).1 =
      update (⟨sx, LI⟩ : Gen Circ).1 κ true := rfl
  have hne : circ (update sx κ true) (p κ) ≠ circ (update sx κ true) (q κ) := by
    rcases hpq with ⟨hp, hq⟩ | ⟨hq, hp⟩
    · intro h
      exact hZ (hq ▸ (hsmall _ hp _).1 h)
    · intro h
      exact hZ (hp ▸ (hsmall _ hq _).1 h.symm)
  have hA := absorb_of_refines (hms.resolve_left fun h' => hne h'.2.1) hsmall hpq
  have hpI : circ sx (p κ) = circ sx Z := by
    rcases hpq with ⟨hp, -⟩ | ⟨-, hp⟩
    · exact hA.2 _ hp
    · rw [hp]
  have hqI : circ sx (q κ) = circ sx Z := by
    rcases hpq with ⟨-, hq⟩ | ⟨hq, -⟩
    · rw [hq]
    · exact hA.2 _ hq
  have heq : circ sx (p κ) = circ sx (q κ) := hpI.trans hqI.symm
  have hcore : Agree circ p q ⟨sx, LI⟩ ⟨update sx κ true, LO⟩ κ ↔
      ∀ z, z ∉ W → circ (update sx κ true) z ≠ circ (update sx κ true) Z →
        LO (circ (update sx κ true) z) = LI (circ sx z) := by
    unfold Agree
    dsimp only
    constructor
    · intro h z hz hzZ
      refine h z ?_ ?_
      · rw [hpI]
        intro h'
        exact hzZ ((hA.1 z hz Z hZ).1 h')
      · rw [hqI]
        intro h'
        exact hzZ ((hA.1 z hz Z hZ).1 h')
    · intro h z hzp _
      have hz : z ∉ W := fun hzW => hzp ((hA.2 z hzW).trans hpI.symm)
      have hzZ : circ (update sx κ true) z ≠ circ (update sx κ true) Z := fun h' =>
        hzp (((hA.1 z hz Z hZ).2 h').trans hpI.symm)
      exact h z hz hzZ
  have hval : Δ (LI (circ sx (p κ))) (LO (circ (update sx κ true) (p κ)))
      (LO (circ (update sx κ true) (q κ))) =
      if LO (circ (update sx κ true) Z) = LI (circ sx Z) then 1 else 0 := by
    rw [hpI]
    rcases hpq with ⟨hp, hq⟩ | ⟨hq, hp⟩
    · rw [hW _ hp, hq, hU.Δ_left]
    · rw [hW _ hq, hp, hU.Δ_right]
  constructor
  · intro hM
    have hag : Agree circ p q ⟨sx, LI⟩ ⟨update sx κ true, LO⟩ κ :=
      hcore.2 fun z hz _ => hM z hz
    have key := hI.split _ _ κ hc hedge hag heq
    dsimp only at key
    rw [key, hval, if_pos (hM Z hZ), mul_one]
  · intro hM
    by_cases hag : Agree circ p q ⟨sx, LI⟩ ⟨update sx κ true, LO⟩ κ
    · have key := hI.split _ _ κ hc hedge hag heq
      dsimp only at key
      rw [key, hval, if_neg, mul_zero]
      intro hZl
      apply hM
      intro z hz
      by_cases hzZ : circ (update sx κ true) z = circ (update sx κ true) Z
      · have hzI : circ sx z = circ sx Z := (hA.1 z hz Z hZ).2 hzZ
        rw [hzZ, hzI, hZl]
      · exact hcore.1 hag z hz hzZ
    · exact hI.of_not_agree _ _ κ hc hedge hag

end SmallCircle

section Curl

variable {ι ι' X X' : Type*} [DecidableEq ι] [DecidableEq ι']
  {Circ : (ι → Bool) → Type*} {Circ' : (ι' → Bool) → Type*}

/-- The large cube (circles `circ'`, marked points `p'`, `q'`) is the small cube (circles `circ`,
marked points `p`, `q`) with a curl added at the crossing `κ`.  The crossings of the large cube
are `κ` and the crossings `j c`; the state `ext t s` resolves `κ` by `t` and `j c` as `s`
resolves `c`.  With `κ` resolved by `!b` the small cube is a face of the large one, by the map
`φ` of points, without spectator circle.  With `κ` resolved by `b` the points of the nonempty set
`W` form a circle of their own.  One of the two marked points at `κ` lies in `W`, the other one
is the point `Z` outside `W`; no other marked point and no image point lies in `W`. -/
structure IsCurl (circ : ∀ s, X → Circ s) (p q : ι → X) (circ' : ∀ s, X' → Circ' s)
    (p' q' : ι' → X') (j : ι → ι') (κ : ι') (ext : Bool → (ι → Bool) → ι' → Bool) (φ : X → X')
    (W : Set X') (Z : X') (b : Bool) : Prop where
  face : IsFace circ p q circ' p' q' j (ext (!b)) φ ∅
  ext_κ : ∀ t s, ext t s κ = t
  ext_j : ∀ t s c, ext t s (j c) = s c
  cases : ∀ c', c' = κ ∨ ∃ c, j c = c'
  surj' : ∀ s, Surjective (circ' (ext b s))
  nonempty : W.Nonempty
  Z_notMem : Z ∉ W
  notMem : ∀ x, φ x ∉ W
  small : ∀ s, ∀ w ∈ W, ∀ y, circ' (ext b s) w = circ' (ext b s) y ↔ y ∈ W
  pq_κ : (p' κ ∈ W ∧ q' κ = Z) ∨ (q' κ ∈ W ∧ p' κ = Z)
  pq_other : ∀ c, p' (j c) ∉ W ∧ q' (j c) ∉ W

variable {circ : ∀ s, X → Circ s} {p q : ι → X} {circ' : ∀ s, X' → Circ' s} {p' q' : ι' → X'}
  {j : ι → ι'} {κ : ι'} {ext : Bool → (ι → Bool) → ι' → Bool} {φ : X → X'} {W : Set X'} {Z : X'}
  {b : Bool}

/-- The crossing of the curl is not a crossing of the small cube. -/
theorem IsCurl.j_ne (hC : IsCurl circ p q circ' p' q' j κ ext φ W Z b) (c : ι) : j c ≠ κ := by
  intro h
  have h1 := hC.ext_j true (fun _ => false) c
  rw [h, hC.ext_κ] at h1
  exact Bool.noConfusion h1

/-- The two states of the large cube over a state of the small cube differ at the crossing of
the curl only. -/
theorem IsCurl.ext_eq_update (hC : IsCurl circ p q circ' p' q' j κ ext φ W Z b) (t : Bool)
    (s : ι → Bool) : ext t s = update (ext (!t) s) κ t := by
  funext c'
  rcases hC.cases c' with rfl | ⟨c, rfl⟩
  · rw [update_self, hC.ext_κ]
  · rw [update_of_ne (hC.j_ne c), hC.ext_j, hC.ext_j]

/-- Changing the resolution of a crossing of the small cube changes the resolution of the
corresponding crossing of the large cube. -/
theorem IsCurl.ext_update (hC : IsCurl circ p q circ' p' q' j κ ext φ W Z b) (t : Bool)
    (s : ι → Bool) (c : ι) (v : Bool) : ext t (update s c v) = update (ext t s) (j c) v := by
  funext c'
  rcases hC.cases c' with rfl | ⟨c₁, rfl⟩
  · rw [update_of_ne (hC.j_ne c).symm, hC.ext_κ, hC.ext_κ]
  · rw [hC.ext_j]
    by_cases h : c₁ = c
    · subst h
      rw [update_self, update_self]
    · rw [update_of_ne h, update_of_ne (fun h' => h (hC.face.inj h')), hC.ext_j]

/-- The state of the small cube is determined by either of the states over it. -/
theorem IsCurl.ext_injective (hC : IsCurl circ p q circ' p' q' j κ ext φ W Z b) {t t' : Bool}
    {s s' : ι → Bool} (h : ext t s = ext t' s') : s = s' := by
  funext c
  rw [← hC.ext_j t s c, ← hC.ext_j t' s' c, h]

/-- With the small circle present, the two marked points at the curl lie on different circles. -/
theorem IsCurl.circ_ne (hC : IsCurl circ p q circ' p' q' j κ ext φ W Z b) (s : ι → Bool) :
    circ' (ext b s) (p' κ) ≠ circ' (ext b s) (q' κ) := by
  rcases hC.pq_κ with ⟨hp, hq⟩ | ⟨hq, hp⟩
  · intro h
    exact hC.Z_notMem (hq ▸ (hC.small s _ hp _).1 h)
  · intro h
    exact hC.Z_notMem (hp ▸ (hC.small s _ hq _).1 h.symm)

variable (hMS' : ∀ (s' : ι' → Bool) (c' : ι'), s' c' = false →
  MergeOrSplit (circ' s') (circ' (update s' c' true)) (p' c') (q' c'))

include hMS'

/-- Resolving the curl the other way merges the small circle into the circle through the other
marked point. -/
theorem IsCurl.refines (hC : IsCurl circ p q circ' p' q' j κ ext φ W Z b) (s : ι → Bool) :
    Refines (circ' (ext b s)) (circ' (ext (!b) s)) (p' κ) (q' κ) := by
  have h := hMS' (ext false s) κ (hC.ext_κ false s)
  have e : ext true s = update (ext false s) κ true := hC.ext_eq_update true s
  rw [← e] at h
  have hne := hC.circ_ne s
  cases b with
  | false => exact h.merge hne
  | true => exact h.resolve_left fun h' => hne h'.2.1

/-- Away from the small circle the two resolutions of the curl have the same circles, and the
other resolution puts the points of the small circle on the circle through `Z`. -/
theorem IsCurl.absorb (hC : IsCurl circ p q circ' p' q' j κ ext φ W Z b) (s : ι → Bool) :
    (∀ x, x ∉ W → ∀ y, y ∉ W →
      (circ' (ext (!b) s) x = circ' (ext (!b) s) y ↔ circ' (ext b s) x = circ' (ext b s) y)) ∧
      ∀ w ∈ W, circ' (ext (!b) s) w = circ' (ext (!b) s) Z :=
  absorb_of_refines (hC.refines hMS' s) (hC.small s) hC.pq_κ

/-- The states in which the small circle is present form a face of the large cube, with the
small circle as spectator. -/
theorem IsCurl.faceO (hC : IsCurl circ p q circ' p' q' j κ ext φ W Z b) :
    IsFace circ p q circ' p' q' j (ext b) φ W where
  surj := hC.face.surj
  surj' := hC.surj'
  inj := hC.face.inj
  ext_apply := hC.ext_j b
  ext_update := fun s c v => hC.ext_update b s c v
  ext_off := by
    intro s t c' hc'
    rcases hC.cases c' with rfl | ⟨c, rfl⟩
    · rw [hC.ext_κ, hC.ext_κ]
    · exact absurd rfl (hc' c)
  iff := fun s x y => by
    rw [← (hC.absorb hMS' s).1 _ (hC.notMem x) _ (hC.notMem y)]
    exact hC.face.iff s x y
  cover := by
    intro s x' hx'
    obtain ⟨x, hx⟩ := hC.face.cover s x' (Set.notMem_empty x')
    exact ⟨x, ((hC.absorb hMS' s).1 _ hx' _ (hC.notMem x)).1 hx⟩
  spect := hC.small
  notMem := hC.notMem
  marked := by
    intro s c
    have hA := (hC.absorb hMS' s).1
    have hp := (hC.pq_other c).1
    have hq := (hC.pq_other c).2
    rcases hC.face.marked s c with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨(hA _ hp _ (hC.notMem _)).1 h1, (hA _ hq _ (hC.notMem _)).1 h2⟩
    · exact Or.inr ⟨(hA _ hp _ (hC.notMem _)).1 h1, (hA _ hq _ (hC.notMem _)).1 h2⟩

/-- A lift with the small circle and a lift without it, over generators with the same state,
have the same labels away from the small circle exactly when the generators are equal. -/
theorem IsCurl.lift_match_iff (hC : IsCurl circ p q circ' p' q' j κ ext φ W Z b)
    {k k' : Gen Circ} {xO xI : Gen Circ'} {ℓ ℓ' : Bool}
    (hO : Lift circ circ' (ext b) φ W ℓ k xO) (hI : Lift circ circ' (ext (!b)) φ ∅ ℓ' k' xI)
    (hs : k.1 = k'.1) :
    (∀ z, z ∉ W → xO.2 (circ' xO.1 z) = xI.2 (circ' xI.1 z)) ↔ k = k' := by
  obtain ⟨s, l⟩ := k
  obtain ⟨t, l'⟩ := k'
  obtain ⟨sO, LO⟩ := xO
  obtain ⟨sI, LI⟩ := xI
  obtain ⟨h1, h2, -⟩ := hO
  obtain ⟨k1, k2, -⟩ := hI
  dsimp only at h1 h2 k1 k2 hs ⊢
  subst hs
  subst h1
  subst k1
  constructor
  · intro h
    congr
    funext C
    obtain ⟨z, rfl⟩ := hC.face.surj s C
    rw [← h2 z, ← k2 z]
    exact h (φ z) (hC.notMem z)
  · intro h z hz
    have hl : l = l' := eq_of_heq (Sigma.mk.inj h).2
    subst hl
    obtain ⟨x, hx⟩ := (hC.faceO hMS').cover s z hz
    have hx' := ((hC.absorb hMS' s).1 z hz _ (hC.notMem x)).2 hx
    rw [hx, hx', h2, k2]

section Incidence

variable {m Δ : Bool → Bool → Bool → Λ} {sgn : (ι → Bool) → ι → Λ} {sgn' : (ι' → Bool) → ι' → Λ}
  {inc : Gen Circ → Gen Circ → Λ} {inc' : Gen Circ' → Gen Circ' → Λ}

omit [DecidableEq ι] [DecidableEq ι'] hMS' in
/-- Three injective maps with pairwise disjoint ranges that together cover the target give a
bijection from the disjoint union of their sources. -/
theorem exists_equiv_of_three {α β γ : Type*} (f g : α → β) (h : γ → β) (hf : Injective f)
    (hg : Injective g) (hh : Injective h) (hfg : ∀ a a', f a ≠ g a') (hfh : ∀ a a', f a ≠ h a')
    (hgh : ∀ a a', g a ≠ h a')
    (hcov : ∀ y, (∃ a, f a = y) ∨ (∃ a, g a = y) ∨ ∃ a, h a = y) :
    ∃ e : α ⊕ α ⊕ γ ≃ β, (∀ a, e (Sum.inl a) = f a) ∧ (∀ a, e (Sum.inr (Sum.inl a)) = g a) ∧
      ∀ a, e (Sum.inr (Sum.inr a)) = h a := by
  have hbij : Bijective (Sum.elim f (Sum.elim g h)) := by
    constructor
    · rintro (a | a | a) (a' | a' | a') hEq
      · exact congrArg Sum.inl (hf hEq)
      · exact absurd hEq (hfg a a')
      · exact absurd hEq (hfh a a')
      · exact absurd hEq.symm (hfg a' a)
      · exact congrArg (fun x => Sum.inr (Sum.inl x)) (hg hEq)
      · exact absurd hEq (hgh a a')
      · exact absurd hEq.symm (hfh a' a)
      · exact absurd hEq.symm (hgh a' a)
      · exact congrArg (fun x => Sum.inr (Sum.inr x)) (hh hEq)
    · intro y
      rcases hcov y with ⟨a, rfl⟩ | ⟨a, rfl⟩ | ⟨a, rfl⟩
      · exact ⟨Sum.inl a, rfl⟩
      · exact ⟨Sum.inr (Sum.inl a), rfl⟩
      · exact ⟨Sum.inr (Sum.inr a), rfl⟩
  exact ⟨Equiv.ofBijective _ hbij, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩

/-- The generators of the large cube are, each exactly once, the lifts of the generators of the
small cube without the small circle, with the small circle labelled `false`, and with the small
circle labelled `true`. -/
theorem IsCurl.exists_lifts (hC : IsCurl circ p q circ' p' q' j κ ext φ W Z b) :
    ∃ fI fO₀ fO₁ : Gen Circ → Gen Circ',
      (∀ k, Lift circ circ' (ext (!b)) φ ∅ false k (fI k)) ∧
      (∀ k, Lift circ circ' (ext b) φ W false k (fO₀ k)) ∧
      (∀ k, Lift circ circ' (ext b) φ W true k (fO₁ k)) ∧
      Injective fI ∧ Injective fO₀ ∧ Injective fO₁ ∧
      (∀ k k', fI k ≠ fO₀ k') ∧ (∀ k k', fI k ≠ fO₁ k') ∧ (∀ k k', fO₀ k ≠ fO₁ k') ∧
      ∀ y, (∃ k, fI k = y) ∨ (∃ k, fO₀ k = y) ∨ ∃ k, fO₁ k = y := by
  classical
  have hFO := hC.faceO hMS'
  choose fI hfI using fun k => exists_lift hC.face k false
  choose fO₀ hfO₀ using fun k => exists_lift hFO k false
  choose fO₁ hfO₁ using fun k => exists_lift hFO k true
  have hstate : ∀ (k k' : Gen Circ) (x y : Gen Circ'), x.1 = ext (!b) k.1 → y.1 = ext b k'.1 →
      x ≠ y := by
    intro k k' x y hx hy h
    have h3 := congrFun (hx.symm.trans ((congrArg Sigma.fst h).trans hy)) κ
    rw [hC.ext_κ, hC.ext_κ] at h3
    cases b <;> exact Bool.noConfusion h3
  refine ⟨fI, fO₀, fO₁, hfI, hfO₀, hfO₁, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k k' h
    exact Lift.unique_left hC.face (hfI k) (h ▸ hfI k')
  · intro k k' h
    exact Lift.unique_left hFO (hfO₀ k) (h ▸ hfO₀ k')
  · intro k k' h
    exact Lift.unique_left hFO (hfO₁ k) (h ▸ hfO₁ k')
  · intro k k'
    exact hstate k k' _ _ (hfI k).1 (hfO₀ k').1
  · intro k k'
    exact hstate k k' _ _ (hfI k).1 (hfO₁ k').1
  · intro k k' h
    obtain ⟨w, hw⟩ := hC.nonempty
    have h1 := (hfO₀ k).2.2 w hw
    have h2 := (hfO₁ k').2.2 w hw
    rw [h] at h1
    exact Bool.noConfusion (h1.symm.trans h2)
  · intro y
    have hy : y.1 = ext (y.1 κ) (fun c => y.1 (j c)) := by
      funext c'
      rcases hC.cases c' with rfl | ⟨c, rfl⟩
      · rw [hC.ext_κ]
      · rw [hC.ext_j]
    by_cases hκ : y.1 κ = b
    · have hy' : y.1 = ext b (fun c => y.1 (j c)) := hκ ▸ hy
      obtain ⟨x, ℓ, -, hx⟩ := exists_lift_of_state hFO y _ hy'
      cases ℓ with
      | false => exact Or.inr (Or.inl ⟨x, Lift.unique_right hFO (hfO₀ x) hx⟩)
      | true => exact Or.inr (Or.inr ⟨x, Lift.unique_right hFO (hfO₁ x) hx⟩)
    · have hnot : ∀ a c : Bool, ¬ a = c → a = !c := by
        intro a c h
        cases a <;> cases c <;> first | rfl | exact absurd rfl h
      have hκ' : y.1 κ = !b := hnot _ _ hκ
      have hy' : y.1 = ext (!b) (fun c => y.1 (j c)) := hκ' ▸ hy
      obtain ⟨x, ℓ, -, hx⟩ := exists_lift_of_state hC.face y _ hy'
      exact Or.inl ⟨x, Lift.unique_right hC.face (hfI x)
        ⟨hx.1, hx.2.1, fun w hw => absurd hw (Set.notMem_empty w)⟩⟩

/-- **Matching at a curl whose small circle appears for the resolution `false`.**  The
generators of the large cube are the lifts `e (inl k)` with the small circle labelled `false`,
the lifts `e (inr (inl k))` without small circle, and the lifts `e (inr (inr w))` with the small
circle labelled `true`.  The first two kinds are matched by the edge at the curl, with incidence
number the sign of that edge on matched pairs and zero otherwise; the third kind has the
incidence numbers of the small cube, and receives nothing from the first kind. -/
theorem IsCurl.exists_matching_false (hC : IsCurl circ p q circ' p' q' j κ ext φ W Z false)
    (hMS : ∀ s c, s c = false → MergeOrSplit (circ s) (circ (update s c true)) (p c) (q c))
    (hI : IsCubeIncidence circ p q m Δ sgn inc) (hI' : IsCubeIncidence circ' p' q' m Δ sgn' inc')
    (hm : ∀ a b c, m a b c = m b a c) (hΔ : ∀ a b c, Δ a b c = Δ a c b) (hU : IsUnital m Δ)
    (hsgn : ∀ s c, s c = false → sgn' (ext false s) (j c) = sgn s c) :
    ∃ e : Gen Circ ⊕ Gen Circ ⊕ Gen Circ ≃ Gen Circ',
      (∀ k, Lift circ circ' (ext false) φ W false k (e (Sum.inl k))) ∧
      (∀ k, Lift circ circ' (ext true) φ ∅ false k (e (Sum.inr (Sum.inl k)))) ∧
      (∀ w, Lift circ circ' (ext false) φ W true w (e (Sum.inr (Sum.inr w)))) ∧
      (∀ k, inc' (e (Sum.inl k)) (e (Sum.inr (Sum.inl k))) = sgn' (ext false k.1) κ) ∧
      (∀ k k', k ≠ k' → inc' (e (Sum.inl k)) (e (Sum.inr (Sum.inl k'))) = 0) ∧
      (∀ w w', inc' (e (Sum.inr (Sum.inr w))) (e (Sum.inr (Sum.inr w'))) = inc w w') ∧
      ∀ k w, inc' (e (Sum.inl k)) (e (Sum.inr (Sum.inr w))) = 0 := by
  obtain ⟨fI, fO₀, fO₁, hfI, hfO₀, hfO₁, iI, iO₀, iO₁, dI₀, dI₁, d₀₁, hcov⟩ :=
    hC.exists_lifts hMS'
  obtain ⟨e, e1, e2, e3⟩ := exists_equiv_of_three fO₀ fI fO₁ iO₀ iI iO₁
    (fun a a' h => dI₀ a' a h.symm) d₀₁ dI₁ (fun y => by
      rcases hcov y with h | h | h
      · exact Or.inr (Or.inl h)
      · exact Or.inl h
      · exact Or.inr (Or.inr h))
  have hFO := hC.faceO hMS'
  have hMSf : ∀ s c, s c = false → MergeOrSplit (circ' (ext false s))
      (circ' (ext false (update s c true))) (p' (j c)) (q' (j c)) := by
    intro s c hc
    rw [hC.ext_update]
    exact hMS' _ _ ((hC.ext_j false s c).trans hc)
  refine ⟨e, fun k => ?_, fun k => ?_, fun w => ?_, fun k => ?_, fun k k' hkk' => ?_,
    fun w w' => ?_, fun k w => ?_⟩
  · rw [e1]
    exact hfO₀ k
  · rw [e2]
    exact hfI k
  · rw [e3]
    exact hfO₁ w
  · rw [e1, e2]
    have hM := (hC.lift_match_iff hMS' (hfO₀ k) (hfI k) rfl).2 rfl
    exact (inc_merge_small hI' hU (hC.ext_κ false k.1) (hMS' _ κ (hC.ext_κ false k.1))
      hC.Z_notMem (hC.small k.1) hC.pq_κ (hfO₀ k).1
      ((hfI k).1.trans (hC.ext_eq_update true k.1)) (hfO₀ k).2.2).1 hM
  · rw [e1, e2]
    by_cases hs : k.1 = k'.1
    · have hM := (hC.lift_match_iff hMS' (hfO₀ k) (hfI k') hs).not.2 hkk'
      have hst : (fI k').1 = update (ext false k.1) κ true := by
        rw [hs]
        exact (hfI k').1.trans (hC.ext_eq_update true k'.1)
      exact (inc_merge_small hI' hU (hC.ext_κ false k.1) (hMS' _ κ (hC.ext_κ false k.1))
        hC.Z_notMem (hC.small k.1) hC.pq_κ (hfO₀ k).1 hst (hfO₀ k).2.2).2 hM
    · by_contra h0
      obtain ⟨c', -, hy⟩ := hI'.support _ _ h0
      have hy' : ext true k'.1 = update (ext false k.1) c' true := by
        rw [← (hfO₀ k).1, ← hy]
        exact (hfI k').1.symm
      rcases hC.cases c' with rfl | ⟨c, rfl⟩
      · have e' : ext true k.1 = update (ext false k.1) c' true := hC.ext_eq_update true k.1
        rw [← e'] at hy'
        exact hs (hC.ext_injective hy').symm
      · have h3 := congrFun hy' κ
        rw [hC.ext_κ, update_of_ne (hC.j_ne c).symm, hC.ext_κ] at h3
        exact Bool.noConfusion h3
  · rw [e3, e3]
    exact inc_lift hFO hI hI' hm hΔ hsgn hMS hMSf (hfO₁ w) (hfO₁ w')
  · rw [e1, e3]
    obtain ⟨w₀, hw₀⟩ := hC.nonempty
    exact inc_lift_of_ne hFO hI' (by decide : false ≠ true) hw₀ (hfO₀ k) (hfO₁ w)

/-- **Matching at a curl whose small circle appears for the resolution `true`.**  The
generators of the large cube are the lifts `e (inl k)` without small circle, the lifts
`e (inr (inl k))` with the small circle labelled `true`, and the lifts `e (inr (inr w))` with the
small circle labelled `false`.  The first two kinds are matched by the edge at the curl, with
incidence number the sign of that edge on matched pairs and zero otherwise; the third kind has
the incidence numbers of the small cube, and sends nothing to the second kind. -/
theorem IsCurl.exists_matching_true (hC : IsCurl circ p q circ' p' q' j κ ext φ W Z true)
    (hMS : ∀ s c, s c = false → MergeOrSplit (circ s) (circ (update s c true)) (p c) (q c))
    (hI : IsCubeIncidence circ p q m Δ sgn inc) (hI' : IsCubeIncidence circ' p' q' m Δ sgn' inc')
    (hm : ∀ a b c, m a b c = m b a c) (hΔ : ∀ a b c, Δ a b c = Δ a c b) (hU : IsUnital m Δ)
    (hsgn : ∀ s c, s c = false → sgn' (ext true s) (j c) = sgn s c) :
    ∃ e : Gen Circ ⊕ Gen Circ ⊕ Gen Circ ≃ Gen Circ',
      (∀ k, Lift circ circ' (ext false) φ ∅ false k (e (Sum.inl k))) ∧
      (∀ k, Lift circ circ' (ext true) φ W true k (e (Sum.inr (Sum.inl k)))) ∧
      (∀ w, Lift circ circ' (ext true) φ W false w (e (Sum.inr (Sum.inr w)))) ∧
      (∀ k, inc' (e (Sum.inl k)) (e (Sum.inr (Sum.inl k))) = sgn' (ext false k.1) κ) ∧
      (∀ k k', k ≠ k' → inc' (e (Sum.inl k)) (e (Sum.inr (Sum.inl k'))) = 0) ∧
      (∀ w w', inc' (e (Sum.inr (Sum.inr w))) (e (Sum.inr (Sum.inr w'))) = inc w w') ∧
      ∀ w k, inc' (e (Sum.inr (Sum.inr w))) (e (Sum.inr (Sum.inl k))) = 0 := by
  obtain ⟨fI, fO₀, fO₁, hfI, hfO₀, hfO₁, iI, iO₀, iO₁, dI₀, dI₁, d₀₁, hcov⟩ :=
    hC.exists_lifts hMS'
  obtain ⟨e, e1, e2, e3⟩ := exists_equiv_of_three fI fO₁ fO₀ iI iO₁ iO₀ dI₁ dI₀
    (fun a a' h => d₀₁ a' a h.symm) (fun y => by
      rcases hcov y with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inr h)
      · exact Or.inr (Or.inl h))
  have hFO := hC.faceO hMS'
  have hMSf : ∀ s c, s c = false → MergeOrSplit (circ' (ext true s))
      (circ' (ext true (update s c true))) (p' (j c)) (q' (j c)) := by
    intro s c hc
    rw [hC.ext_update]
    exact hMS' _ _ ((hC.ext_j true s c).trans hc)
  refine ⟨e, fun k => ?_, fun k => ?_, fun w => ?_, fun k => ?_, fun k k' hkk' => ?_,
    fun w w' => ?_, fun w k => ?_⟩
  · rw [e1]
    exact hfI k
  · rw [e2]
    exact hfO₁ k
  · rw [e3]
    exact hfO₀ w
  · rw [e1, e2]
    have hM := (hC.lift_match_iff hMS' (hfO₁ k) (hfI k) rfl).2 rfl
    have hup : ext true k.1 = update (ext false k.1) κ true := hC.ext_eq_update true k.1
    have hsm : ∀ w ∈ W, ∀ y, circ' (update (ext false k.1) κ true) w =
        circ' (update (ext false k.1) κ true) y ↔ y ∈ W := by
      rw [← hup]
      exact hC.small k.1
    exact (inc_split_small hI' hU (hC.ext_κ false k.1) (hMS' _ κ (hC.ext_κ false k.1))
      hC.Z_notMem hsm hC.pq_κ (hfI k).1 ((hfO₁ k).1.trans hup) (hfO₁ k).2.2).1 hM
  · rw [e1, e2]
    by_cases hs : k.1 = k'.1
    · have hM := (hC.lift_match_iff hMS' (hfO₁ k') (hfI k) hs.symm).not.2 (Ne.symm hkk')
      have hup : ext true k.1 = update (ext false k.1) κ true := hC.ext_eq_update true k.1
      have hsm : ∀ w ∈ W, ∀ y, circ' (update (ext false k.1) κ true) w =
          circ' (update (ext false k.1) κ true) y ↔ y ∈ W := by
        rw [← hup]
        exact hC.small k.1
      have hst : (fO₁ k').1 = update (ext false k.1) κ true := by
        rw [hs]
        exact (hfO₁ k').1.trans (hC.ext_eq_update true k'.1)
      exact (inc_split_small hI' hU (hC.ext_κ false k.1) (hMS' _ κ (hC.ext_κ false k.1))
        hC.Z_notMem hsm hC.pq_κ (hfI k).1 hst (hfO₁ k').2.2).2 hM
    · by_contra h0
      obtain ⟨c', -, hy⟩ := hI'.support _ _ h0
      have hy' : ext true k'.1 = update (ext false k.1) c' true := by
        rw [← (hfO₁ k').1, hy]
        exact congrArg (fun t => update t c' true) (hfI k).1
      rcases hC.cases c' with rfl | ⟨c, rfl⟩
      · have e' : ext true k.1 = update (ext false k.1) c' true := hC.ext_eq_update true k.1
        rw [← e'] at hy'
        exact hs (hC.ext_injective hy').symm
      · have h3 := congrFun hy' κ
        rw [hC.ext_κ, update_of_ne (hC.j_ne c).symm, hC.ext_κ] at h3
        exact Bool.noConfusion h3
  · rw [e3, e3]
    exact inc_lift hFO hI hI' hm hΔ hsgn hMS hMSf (hfO₀ w) (hfO₀ w')
  · rw [e3, e2]
    obtain ⟨w₀, hw₀⟩ := hC.nonempty
    exact inc_lift_of_ne hFO hI' (by decide : false ≠ true) hw₀ (hfO₀ w) (hfO₁ k)

end Incidence

end Curl

end CubeFace

end KhovanovB
