/-
Faces of a cube of circles: a smaller cube sitting inside a larger one.
-/
import Canon.Lemmas.Khovanov.BigonCube
import Canon.Lemmas.Khovanov.CubeCommutes

/-!
# Faces of a cube of circles

A cube of circles (see `Canon.Lemmas.Khovanov.BigonCube`) consists of crossings `ι`, points `X`,
circles `Circ s` for every state `s : ι → Bool`, the circle `circ s x` through each point, and two
marked points `p c`, `q c` at each crossing.  This file compares a cube with a larger one of which
it is a face: the crossings of the small cube are some of the crossings of the large cube, the
other crossings being resolved in a fixed way, the points of the small cube are mapped to points
of the large one so that circles correspond, and the states of the face may have one more circle,
the spectator, which no crossing of the small cube touches.

## Main definitions and results

* `KhovanovB.CubeFace.IsFace`: the hypotheses on the two cubes.
* `KhovanovB.CubeFace.Lift`: a generator of the large cube lies over a generator of the small
  one, with a given label on the spectator circle.
* `KhovanovB.CubeFace.exists_lift`, `KhovanovB.CubeFace.Lift.unique_right`,
  `KhovanovB.CubeFace.Lift.unique_left`, `KhovanovB.CubeFace.exists_lift_of_state`: lifting is a
  bijection between the generators of the small cube, with a label for the spectator, and the
  generators of the large cube over the states of the face.
* `KhovanovB.CubeFace.inc_lift`: incidence numbers of the large cube between lifts with the same
  spectator label are the incidence numbers of the small cube.
* `KhovanovB.CubeFace.inc_lift_of_ne`: lifts with different spectator labels have incidence zero.
* `KhovanovB.CubeFace.isCubeIncidence_cubeIncidence`: the incidence numbers of
  `Canon.Lemmas.Khovanov.CubeCommutes` satisfy the laws of an incidence function.
-/

namespace KhovanovB

namespace CubeFace

open Function ReidemeisterII CubeCommutes

variable {Λ : Type*} [CommRing Λ]

section Laws

variable {n : ℕ} {X : Type*} [Fintype X] {Circ : (Fin n → Bool) → Type*}
  [∀ s, DecidableEq (Circ s)]

omit [Fintype X] [∀ s, DecidableEq (Circ s)] in
/-- Two different crossings cannot both be the crossing in which two states differ. -/
theorem eq_of_update_eq_update {s : Fin n → Bool} {c c' : Fin n} (hc : s c = false)
    (h : update s c true = update s c' true) : c = c' := by
  by_contra hne
  have h1 := congrFun h c
  rw [update_self, update_of_ne hne, hc] at h1
  exact Bool.noConfusion h1

/-- The incidence numbers of the cube of resolutions, with the signs of its edges, form an
incidence function in the sense of `ReidemeisterII.IsCubeIncidence`. -/
theorem isCubeIncidence_cubeIncidence (circleOf : ∀ s, X → Circ s) (p q : Fin n → X)
    (m Δ : Bool → Bool → Bool → ℤ) :
    IsCubeIncidence circleOf p q m Δ edgeSign (cubeIncidence circleOf p q m Δ) := by
  have key : ∀ (x y : Gen Circ) (c : Fin n), x.1 c = false → y.1 = update x.1 c true →
      cubeIncidence circleOf p q m Δ x y =
        if (∀ z : X, circleOf x.1 z ≠ circleOf x.1 (p c) → circleOf x.1 z ≠ circleOf x.1 (q c) →
          y.2 (circleOf y.1 z) = x.2 (circleOf x.1 z)) then
          edgeSign x.1 c *
            (if circleOf x.1 (p c) = circleOf x.1 (q c) then
              Δ (x.2 (circleOf x.1 (p c))) (y.2 (circleOf y.1 (p c))) (y.2 (circleOf y.1 (q c)))
            else
              m (x.2 (circleOf x.1 (p c))) (x.2 (circleOf x.1 (q c))) (y.2 (circleOf y.1 (p c))))
        else 0 := by
    intro x y c hc hy
    unfold cubeIncidence
    rw [Finset.sum_eq_single c]
    · by_cases hag : ∀ z : X, circleOf x.1 z ≠ circleOf x.1 (p c) →
          circleOf x.1 z ≠ circleOf x.1 (q c) → y.2 (circleOf y.1 z) = x.2 (circleOf x.1 z)
      · rw [if_pos ⟨hc, hy, hag⟩, if_pos hag]
      · rw [if_neg (fun h => hag h.2.2), if_neg hag]
    · intro c' _ hne
      rw [if_neg]
      rintro ⟨hc', hy', -⟩
      exact hne (eq_of_update_eq_update hc (hy.symm.trans hy')).symm
    · intro h
      exact absurd (Finset.mem_univ c) h
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x y hxy
    by_contra hno
    apply hxy
    unfold cubeIncidence
    refine Finset.sum_eq_zero fun c _ => ?_
    rw [if_neg]
    rintro ⟨hc, hy, -⟩
    exact hno ⟨c, hc, hy⟩
  · intro x y c hc hy hag
    unfold Agree at hag
    rw [key x y c hc hy, if_neg hag]
  · intro x y c hc hy hag hpq
    unfold Agree at hag
    rw [key x y c hc hy, if_pos hag, if_pos hpq]
  · intro x y c hc hy hag hpq
    unfold Agree at hag
    rw [key x y c hc hy, if_pos hag, if_neg hpq]

end Laws

section Face

variable {ι ι' X X' : Type*} [DecidableEq ι] [DecidableEq ι']
  {Circ : (ι → Bool) → Type*} {Circ' : (ι' → Bool) → Type*}

/-- The cube with circles `circ` and marked points `p`, `q` is a face of the cube with circles
`circ'` and marked points `p'`, `q'`: the crossing `c` of the small cube is the crossing `j c`
of the large one, the state `s` of the small cube is the state `ext s` of the large one (the
crossings outside the image of `j` are resolved in a fixed way), and the point `x` of the small
cube is the point `φ x` of the large one.  Two points lie on one circle of `s` exactly when their
images lie on one circle of `ext s`; every point of the large cube outside the set `O` lies, in
every state of the face, on the circle of an image point; the set `O` is empty or is, in every
state of the face, a whole circle, the spectator, which contains no image point; and the circles
through the marked points at `j c` are the circles through the images of the marked points at
`c`, in this order or the opposite one. -/
structure IsFace (circ : ∀ s, X → Circ s) (p q : ι → X) (circ' : ∀ s, X' → Circ' s)
    (p' q' : ι' → X') (j : ι → ι') (ext : (ι → Bool) → ι' → Bool) (φ : X → X') (O : Set X') :
    Prop where
  surj : ∀ s, Surjective (circ s)
  surj' : ∀ s, Surjective (circ' (ext s))
  inj : Injective j
  ext_apply : ∀ s c, ext s (j c) = s c
  ext_update : ∀ s c b, ext (update s c b) = update (ext s) (j c) b
  ext_off : ∀ s t c', (∀ c, j c ≠ c') → ext s c' = ext t c'
  iff : ∀ s x y, circ' (ext s) (φ x) = circ' (ext s) (φ y) ↔ circ s x = circ s y
  cover : ∀ s x', x' ∉ O → ∃ x, circ' (ext s) x' = circ' (ext s) (φ x)
  spect : ∀ s, ∀ w ∈ O, ∀ y, circ' (ext s) w = circ' (ext s) y ↔ y ∈ O
  notMem : ∀ x, φ x ∉ O
  marked : ∀ s c,
    (circ' (ext s) (p' (j c)) = circ' (ext s) (φ (p c)) ∧
      circ' (ext s) (q' (j c)) = circ' (ext s) (φ (q c))) ∨
    (circ' (ext s) (p' (j c)) = circ' (ext s) (φ (q c)) ∧
      circ' (ext s) (q' (j c)) = circ' (ext s) (φ (p c)))

/-- The generator `x'` of the large cube lies over the generator `x` of the small cube, with the
spectator circle labelled `ℓ`: its state is the state of the face given by the state of `x`, it
labels the circle through the image of a point as `x` labels the circle through that point, and
it labels the circle of the points of `O` by `ℓ`. -/
def Lift (circ : ∀ s, X → Circ s) (circ' : ∀ s, X' → Circ' s) (ext : (ι → Bool) → ι' → Bool)
    (φ : X → X') (O : Set X') (ℓ : Bool) (x : Gen Circ) (x' : Gen Circ') : Prop :=
  x'.1 = ext x.1 ∧ (∀ z, x'.2 (circ' x'.1 (φ z)) = x.2 (circ x.1 z)) ∧
    ∀ w ∈ O, x'.2 (circ' x'.1 w) = ℓ

variable {circ : ∀ s, X → Circ s} {p q : ι → X} {circ' : ∀ s, X' → Circ' s} {p' q' : ι' → X'}
  {j : ι → ι'} {ext : (ι → Bool) → ι' → Bool} {φ : X → X'} {O : Set X'}

/-- The states of a face determine the states of the small cube. -/
theorem IsFace.ext_injective (hF : IsFace circ p q circ' p' q' j ext φ O) : Injective ext := by
  intro s t h
  funext c
  rw [← hF.ext_apply s c, ← hF.ext_apply t c, h]

/-- In a state of a face, a point of the spectator circle and an image point lie on different
circles. -/
theorem IsFace.circ_ne (hF : IsFace circ p q circ' p' q' j ext φ O) (s : ι → Bool) {w : X'}
    (hw : w ∈ O) (x : X) : circ' (ext s) w ≠ circ' (ext s) (φ x) :=
  fun h => hF.notMem x ((hF.spect s w hw (φ x)).1 h)

/-- In a state of a face, a point on the circle of a point of `O` lies in `O`. -/
theorem IsFace.mem_of_circ_eq (hF : IsFace circ p q circ' p' q' j ext φ O) (s : ι → Bool)
    {w y : X'} (hw : w ∈ O) (h : circ' (ext s) y = circ' (ext s) w) : y ∈ O :=
  (hF.spect s w hw y).1 h.symm

/-- Every generator of the small cube has a lift with a prescribed label on the spectator
circle. -/
theorem exists_lift (hF : IsFace circ p q circ' p' q' j ext φ O) (x : Gen Circ) (ℓ : Bool) :
    ∃ x' : Gen Circ', Lift circ circ' ext φ O ℓ x x' := by
  classical
  obtain ⟨s, l⟩ := x
  let g : X' → Bool := fun x' =>
    if h : x' ∈ O then ℓ else l (circ s (Classical.choose (hF.cover s x' h)))
  have hgO : ∀ w ∈ O, g w = ℓ := fun w hw => dif_pos hw
  have hgφ : ∀ (x' : X') (z : X), circ' (ext s) x' = circ' (ext s) (φ z) → g x' = l (circ s z) := by
    intro x' z hz
    have hx' : x' ∉ O := fun h => hF.circ_ne s h z hz
    have h1 : g x' = l (circ s (Classical.choose (hF.cover s x' hx'))) := dif_neg hx'
    rw [h1]
    congr 1
    exact (hF.iff s _ _).1 ((Classical.choose_spec (hF.cover s x' hx')).symm.trans hz)
  have hg : ∀ x' y', circ' (ext s) x' = circ' (ext s) y' → g x' = g y' := by
    intro x' y' h
    by_cases hx' : x' ∈ O
    · rw [hgO x' hx', hgO y' (hF.mem_of_circ_eq s hx' h.symm)]
    · obtain ⟨z, hz⟩ := hF.cover s x' hx'
      rw [hgφ x' z hz, hgφ y' z (h.symm.trans hz)]
  refine ⟨⟨ext s, fun C => g (surjInv (hF.surj' s) C)⟩, rfl, fun z => ?_, fun w hw => ?_⟩
  · show g (surjInv (hF.surj' s) (circ' (ext s) (φ z))) = l (circ s z)
    exact hgφ _ z (surjInv_eq (hF.surj' s) _)
  · show g (surjInv (hF.surj' s) (circ' (ext s) w)) = ℓ
    rw [hg _ w (surjInv_eq (hF.surj' s) _)]
    exact hgO w hw

/-- A generator of the small cube has at most one lift with a given label on the spectator
circle. -/
theorem Lift.unique_right (hF : IsFace circ p q circ' p' q' j ext φ O) {x : Gen Circ}
    {x' x'' : Gen Circ'} {ℓ : Bool} (h' : Lift circ circ' ext φ O ℓ x x')
    (h'' : Lift circ circ' ext φ O ℓ x x'') : x' = x'' := by
  obtain ⟨s', L'⟩ := x'
  obtain ⟨s'', L''⟩ := x''
  obtain ⟨h1, h2, h3⟩ := h'
  obtain ⟨k1, k2, k3⟩ := h''
  dsimp only at h1 k1 h2 k2 h3 k3
  subst h1
  subst k1
  congr
  funext C
  obtain ⟨pt, rfl⟩ := hF.surj' x.1 C
  by_cases hpt : pt ∈ O
  · rw [h3 pt hpt, k3 pt hpt]
  · obtain ⟨z, hz⟩ := hF.cover x.1 pt hpt
    rw [hz, h2 z, k2 z]

/-- A generator of the large cube is a lift of at most one generator of the small cube. -/
theorem Lift.unique_left (hF : IsFace circ p q circ' p' q' j ext φ O) {x y : Gen Circ}
    {x' : Gen Circ'} {ℓ ℓ' : Bool} (hx : Lift circ circ' ext φ O ℓ x x')
    (hy : Lift circ circ' ext φ O ℓ' y x') : x = y := by
  obtain ⟨s, l⟩ := x
  obtain ⟨t, l'⟩ := y
  obtain ⟨h1, h2, -⟩ := hx
  obtain ⟨k1, k2, -⟩ := hy
  dsimp only at h1 k1 h2 k2
  have hst : s = t := hF.ext_injective (h1.symm.trans k1)
  subst hst
  congr
  funext C
  obtain ⟨z, rfl⟩ := hF.surj s C
  rw [← h2 z, ← k2 z]

omit [DecidableEq ι] [DecidableEq ι'] in
/-- The label of a nonempty spectator circle is determined by the lift. -/
theorem Lift.label_eq (hO : O.Nonempty) {x y : Gen Circ} {x' : Gen Circ'} {ℓ ℓ' : Bool}
    (hx : Lift circ circ' ext φ O ℓ x x') (hy : Lift circ circ' ext φ O ℓ' y x') : ℓ = ℓ' := by
  obtain ⟨w, hw⟩ := hO
  rw [← hx.2.2 w hw, ← hy.2.2 w hw]

/-- Every generator of the large cube over a state of the face is a lift. -/
theorem exists_lift_of_state (hF : IsFace circ p q circ' p' q' j ext φ O) (x' : Gen Circ')
    (s : ι → Bool) (hs : x'.1 = ext s) :
    ∃ (x : Gen Circ) (ℓ : Bool), x.1 = s ∧ Lift circ circ' ext φ O ℓ x x' := by
  classical
  obtain ⟨s', L⟩ := x'
  dsimp only at hs
  subst hs
  refine ⟨⟨s, fun C => L (circ' (ext s) (φ (surjInv (hF.surj s) C)))⟩,
    if h : O.Nonempty then L (circ' (ext s) h.some) else false, rfl, rfl, fun z => ?_,
    fun w hw => ?_⟩
  · show L (circ' (ext s) (φ z)) = L (circ' (ext s) (φ (surjInv (hF.surj s) (circ s z))))
    congr 1
    exact ((hF.iff s _ _).2 (surjInv_eq (hF.surj s) (circ s z))).symm
  · have hO : O.Nonempty := ⟨w, hw⟩
    rw [dif_pos hO]
    show L (circ' (ext s) w) = L (circ' (ext s) hO.some)
    congr 1
    exact (hF.spect s w hw hO.some).2 hO.some_mem

section Incidence

variable {m Δ : Bool → Bool → Bool → Λ} {sgn : (ι → Bool) → ι → Λ} {sgn' : (ι' → Bool) → ι' → Λ}
  {inc : Gen Circ → Gen Circ → Λ} {inc' : Gen Circ' → Gen Circ' → Λ}

/-- In a state of a face, the image of a point lies on the circle of one of the marked points at
`j c` exactly when the point lies on the circle of one of the marked points at `c`. -/
theorem IsFace.circ_marked_iff (hF : IsFace circ p q circ' p' q' j ext φ O) (s : ι → Bool)
    (c : ι) (z : X) :
    (circ' (ext s) (φ z) = circ' (ext s) (p' (j c)) ∨
        circ' (ext s) (φ z) = circ' (ext s) (q' (j c))) ↔
      (circ s z = circ s (p c) ∨ circ s z = circ s (q c)) := by
  rcases hF.marked s c with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1, h2, hF.iff, hF.iff]
  · rw [h1, h2, hF.iff, hF.iff, or_comm]

/-- In a state of a face, the marked points at `j c` lie on one circle exactly when the marked
points at `c` do. -/
theorem IsFace.marked_eq_iff (hF : IsFace circ p q circ' p' q' j ext φ O) (s : ι → Bool)
    (c : ι) :
    circ' (ext s) (p' (j c)) = circ' (ext s) (q' (j c)) ↔ circ s (p c) = circ s (q c) := by
  rcases hF.marked s c with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1, h2, hF.iff]
  · rw [h1, h2, hF.iff, eq_comm]

/-- Along an edge of a face, the labels of two lifts agree away from the crossing in the large
cube exactly when the labels of the two generators agree away from the crossing in the small
cube. -/
theorem agree_lift_iff (hF : IsFace circ p q circ' p' q' j ext φ O)
    (hMS' : ∀ s c, s c = false → MergeOrSplit (circ' (ext s)) (circ' (ext (update s c true)))
      (p' (j c)) (q' (j c)))
    {x y : Gen Circ} {x' y' : Gen Circ'} {ℓ : Bool} (hx : Lift circ circ' ext φ O ℓ x x')
    (hy : Lift circ circ' ext φ O ℓ y y') {c : ι} (hc : x.1 c = false)
    (hyx : y.1 = update x.1 c true) :
    Agree circ' p' q' x' y' (j c) ↔ Agree circ p q x y c := by
  obtain ⟨s, l⟩ := x
  obtain ⟨t, l'⟩ := y
  obtain ⟨s', L⟩ := x'
  obtain ⟨t', L'⟩ := y'
  obtain ⟨h1, h2, h3⟩ := hx
  obtain ⟨k1, k2, k3⟩ := hy
  dsimp only at h1 k1 h2 k2 h3 k3 hc hyx
  subst h1
  subst k1
  subst hyx
  unfold Agree
  dsimp only
  constructor
  · intro h z hzp hzq
    have hz := h (φ z) (fun e => ?_) (fun e => ?_)
    · rw [k2 z, h2 z] at hz
      exact hz
    · rcases (hF.circ_marked_iff s c z).1 (Or.inl e) with e' | e'
      · exact hzp e'
      · exact hzq e'
    · rcases (hF.circ_marked_iff s c z).1 (Or.inr e) with e' | e'
      · exact hzp e'
      · exact hzq e'
  · intro h z' hzp hzq
    by_cases hz' : z' ∈ O
    · rw [k3 z' hz', h3 z' hz']
    · obtain ⟨z, hz⟩ := hF.cover s z' hz'
      have hzp' : circ s z ≠ circ s (p c) := fun e => by
        rcases (hF.circ_marked_iff s c z).2 (Or.inl e) with e' | e'
        · exact hzp (hz.trans e')
        · exact hzq (hz.trans e')
      have hzq' : circ s z ≠ circ s (q c) := fun e => by
        rcases (hF.circ_marked_iff s c z).2 (Or.inr e) with e' | e'
        · exact hzp (hz.trans e')
        · exact hzq (hz.trans e')
      have hkey : circ' (ext (update s c true)) z' = circ' (ext (update s c true)) (φ z) := by
        rcases hMS' s c hc with hr | hr
        · exact hr.of_fine_eq hz
        · rcases (hr.2.2 z' (φ z)).1 hz with e | ⟨e, -⟩
          · exact e
          · exact absurd ((hr.coarse_eq_iff z').2 e) hzp
      rw [hkey, k2 z, hz, h2 z]
      exact h z hzp' hzq'

/-- **Incidence numbers of a face.**  Let the small cube be a face of the large cube, let both
incidence functions have the same symmetric structure constants, and the same signs along the
edges of the face.  If every edge of the small cube, and every edge of the face in the large
cube, merges two circles or splits one, then two lifts with the same label on the spectator
circle have the incidence number of the generators they lie over. -/
theorem inc_lift (hF : IsFace circ p q circ' p' q' j ext φ O)
    (hI : IsCubeIncidence circ p q m Δ sgn inc) (hI' : IsCubeIncidence circ' p' q' m Δ sgn' inc')
    (hm : ∀ a b c, m a b c = m b a c) (hΔ : ∀ a b c, Δ a b c = Δ a c b)
    (hsgn : ∀ s c, s c = false → sgn' (ext s) (j c) = sgn s c)
    (hMS : ∀ s c, s c = false → MergeOrSplit (circ s) (circ (update s c true)) (p c) (q c))
    (hMS' : ∀ s c, s c = false → MergeOrSplit (circ' (ext s)) (circ' (ext (update s c true)))
      (p' (j c)) (q' (j c)))
    {x y : Gen Circ} {x' y' : Gen Circ'} {ℓ : Bool} (hx : Lift circ circ' ext φ O ℓ x x')
    (hy : Lift circ circ' ext φ O ℓ y y') : inc' x' y' = inc x y := by
  by_cases hex : ∃ c, x.1 c = false ∧ y.1 = update x.1 c true
  · obtain ⟨c, hc, hyx⟩ := hex
    have hag := agree_lift_iff hF hMS' hx hy hc hyx
    obtain ⟨s, l⟩ := x
    obtain ⟨t, l'⟩ := y
    obtain ⟨s', L⟩ := x'
    obtain ⟨t', L'⟩ := y'
    obtain ⟨h1, h2, h3⟩ := hx
    obtain ⟨k1, k2, k3⟩ := hy
    dsimp only at h1 k1 h2 k2 h3 k3 hc hyx
    subst h1
    subst k1
    subst hyx
    have hc' : (⟨ext s, L⟩ : Gen Circ').1 (j c) = false := (hF.ext_apply s c).trans hc
    have hyx' : (⟨ext (update s c true), L'⟩ : Gen Circ').1 =
        update (⟨ext s, L⟩ : Gen Circ').1 (j c) true := hF.ext_update s c true
    by_cases ha : Agree circ p q ⟨s, l⟩ ⟨update s c true, l'⟩ c
    · have ha' := hag.2 ha
      by_cases hpq : circ s (p c) = circ s (q c)
      · have hpq' : circ' (ext s) (p' (j c)) = circ' (ext s) (q' (j c)) :=
          (hF.marked_eq_iff s c).2 hpq
        rw [hI.split _ _ c hc rfl ha hpq, hI'.split _ _ (j c) hc' hyx' ha' hpq', hsgn s c hc]
        dsimp only
        have e1 : L (circ' (ext s) (p' (j c))) = l (circ s (p c)) := by
          rcases hF.marked s c with ⟨m1, -⟩ | ⟨m1, -⟩
          · rw [m1, h2]
          · rw [m1, h2, hpq]
        rcases hF.marked (update s c true) c with ⟨m1, m2⟩ | ⟨m1, m2⟩
        · rw [e1, m1, m2, k2, k2]
        · rw [e1, m1, m2, k2, k2, hΔ]
      · have hpq' : circ' (ext s) (p' (j c)) ≠ circ' (ext s) (q' (j c)) := fun e =>
          hpq ((hF.marked_eq_iff s c).1 e)
        rw [hI.merge _ _ c hc rfl ha hpq, hI'.merge _ _ (j c) hc' hyx' ha' hpq', hsgn s c hc]
        dsimp only
        have hmerged : circ (update s c true) (p c) = circ (update s c true) (q c) :=
          ((hMS s c hc).merge hpq).2.1
        have e1 : L' (circ' (ext (update s c true)) (p' (j c))) =
            l' (circ (update s c true) (p c)) := by
          rcases hF.marked (update s c true) c with ⟨m1, -⟩ | ⟨m1, -⟩
          · rw [m1, k2]
          · rw [m1, k2, hmerged]
        rcases hF.marked s c with ⟨m1, m2⟩ | ⟨m1, m2⟩
        · rw [e1, m1, m2, h2, h2]
        · rw [e1, m1, m2, h2, h2, hm]
    · have ha' : ¬ Agree circ' p' q' ⟨ext s, L⟩ ⟨ext (update s c true), L'⟩ (j c) := fun e =>
        ha (hag.1 e)
      rw [hI.of_not_agree _ _ c hc rfl ha, hI'.of_not_agree _ _ (j c) hc' hyx' ha']
  · have h0 : inc x y = 0 := by
      by_contra hne
      exact hex (hI.support x y hne)
    rw [h0]
    by_contra hne
    obtain ⟨c', hc', hy'⟩ := hI'.support x' y' hne
    apply hex
    have hx1 := hx.1
    have hy1 := hy.1
    by_cases hj : ∃ c, j c = c'
    · obtain ⟨c, rfl⟩ := hj
      refine ⟨c, ?_, ?_⟩
      · rw [← hF.ext_apply x.1 c, ← hx1]
        exact hc'
      · apply hF.ext_injective
        rw [hF.ext_update, ← hx1, ← hy1]
        exact hy'
    · exfalso
      have h1 : ext x.1 c' = ext y.1 c' := hF.ext_off x.1 y.1 c' fun c e => hj ⟨c, e⟩
      rw [← hx1, ← hy1, hy', update_self, hc'] at h1
      exact Bool.noConfusion h1

/-- Two lifts with different labels on a nonempty spectator circle have incidence number zero:
the edges of a face do not touch the spectator circle. -/
theorem inc_lift_of_ne (hF : IsFace circ p q circ' p' q' j ext φ O)
    (hI' : IsCubeIncidence circ' p' q' m Δ sgn' inc')
    {x y : Gen Circ} {x' y' : Gen Circ'} {ℓ ℓ' : Bool} (hne : ℓ ≠ ℓ') {w : X'} (hw : w ∈ O)
    (hx : Lift circ circ' ext φ O ℓ x x') (hy : Lift circ circ' ext φ O ℓ' y y') :
    inc' x' y' = 0 := by
  by_contra h0
  obtain ⟨c', hc', hy'⟩ := hI'.support x' y' h0
  have hx1 := hx.1
  have hy1 := hy.1
  by_cases hj : ∃ c, j c = c'
  · obtain ⟨c, rfl⟩ := hj
    have hc : x.1 c = false := by
      rw [← hF.ext_apply x.1 c, ← hx1]
      exact hc'
    have hyx : y.1 = update x.1 c true := by
      apply hF.ext_injective
      rw [hF.ext_update, ← hx1, ← hy1]
      exact hy'
    have hag : Agree circ' p' q' x' y' (j c) := by
      by_contra hna
      exact h0 (hI'.of_not_agree x' y' (j c) hc' hy' hna)
    have hwp : circ' x'.1 w ≠ circ' x'.1 (p' (j c)) := by
      rw [hx1]
      rcases hF.marked x.1 c with ⟨m1, -⟩ | ⟨m1, -⟩
      · rw [m1]
        exact hF.circ_ne x.1 hw _
      · rw [m1]
        exact hF.circ_ne x.1 hw _
    have hwq : circ' x'.1 w ≠ circ' x'.1 (q' (j c)) := by
      rw [hx1]
      rcases hF.marked x.1 c with ⟨-, m2⟩ | ⟨-, m2⟩
      · rw [m2]
        exact hF.circ_ne x.1 hw _
      · rw [m2]
        exact hF.circ_ne x.1 hw _
    have h1 := hag w hwp hwq
    rw [hy.2.2 w hw, hx.2.2 w hw] at h1
    exact hne h1.symm
  · have h1 : ext x.1 c' = ext y.1 c' := hF.ext_off x.1 y.1 c' fun c e => hj ⟨c, e⟩
    rw [← hx1, ← hy1, hy', update_self, hc'] at h1
    exact Bool.noConfusion h1

end Incidence

end Face

end CubeFace

end KhovanovB
