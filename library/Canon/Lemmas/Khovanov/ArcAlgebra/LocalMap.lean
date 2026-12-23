/-
The actions of the arc algebras on the cubes of closures are local maps.
-/
import Canon.Lemmas.Khovanov.ArcAlgebra.ContractionLocality
import Canon.Lemmas.Homology.MatchingHomotopy
import Canon.Lemmas.Khovanov.CubeFace
import Canon.Lemmas.KhovanovR3.TriangleReduced

/-!
# Local maps between cubes of closures

For a fixed basis vector of an arc algebra the left or right action is, at every resolution, a
map from the labellings of one closure to those of another which is local: it keeps the labels of
the circles through no end point and only depends on how the circles join the end points.  The
matrix of such a family on the generators of the cubes of resolutions keeps the states and meets
the hypotheses under which cancelling a curl, a bigon or a triangle is natural.

## Main definitions and results

* `KhovanovArc.IsLocalMap`, with `KhovanovArc.isLocalMap_left`, `KhovanovArc.isLocalMap_right`.
* `KhovanovArc.stateMatrix`: the matrix on the generators of the cubes, with
  `KhovanovArc.stateMatrix_supported`.
* `KhovanovArc.IsLocalMap.label_eq`: labels of small circles are kept.
* `KhovanovArc.IsLocalMap.stateMatrix_lift`: equal entries along lifts over a face.
* `KhovanovArc.IsLocalMap.stateMatrix_partner`: equal entries at partners across a triangle.
-/

open TangleB Homology KhovanovB.CubeFace

namespace KhovanovArc

variable {m n : ℕ} {a a' : Matching n} {c c' : Matching m}

/-- A family of maps between the labellings of the closures by `(a, c)` and by `(a', c')`, one for
each resolution, is local if it keeps the labels of circles through no end point and two
resolutions whose points correspond, with labels that agree there, have the same entries. -/
structure IsLocalMap (κ : ∀ (D : PD (2 * n) (2 * m)) (s : D.State),
    (Circle D s a c → Bool) → (Circle D s a' c' → Bool) → ℤ) : Prop where
  inner : ∀ {D : PD (2 * n) (2 * m)} {s : D.State} {ℓ ℓ'}, κ D s ℓ ℓ' ≠ 0 → ∀ {x : Point D},
    (∀ e, circleAt D s a c x ≠ circleAt D s a c (endPoint D e)) →
      ℓ (circleAt D s a c x) = ℓ' (circleAt D s a' c' x)
  transfer : ∀ {D D' : PD (2 * n) (2 * m)} {s : D.State} {t : D'.State} {Y : Type}
    {φ : Y → Point D} {φ' : Y → Point D'} {O : Set (Point D)} {O' : Set (Point D')} {ℓ ℓ' L L'},
    PointsMatch s t φ φ' O O' a c → PointsMatch s t φ φ' O O' a' c' →
    (∀ y, L (circleAt D' t a c (φ' y)) = ℓ (circleAt D s a c (φ y))) →
    (∀ y, L' (circleAt D' t a' c' (φ' y)) = ℓ' (circleAt D s a' c' (φ y))) →
    (∀ w ∈ O, ℓ (circleAt D s a c w) = ℓ' (circleAt D s a' c' w)) →
    (∀ w ∈ O', L (circleAt D' t a c w) = L' (circleAt D' t a' c' w)) →
    κ D s ℓ ℓ' = κ D' t L L'

/-- The left action of a basis vector is local. -/
theorem isLocalMap_left (a : Matching n) (c d : Matching m)
    (ℓ₁ : Circle (vertical m) (verticalState m) c d → Bool) :
    IsLocalMap (a := a) (c := c) (a' := a) (c' := d)
      fun D s ℓ ℓ' => leftSurfaceCoeff D s a c d ℓ₁ ℓ ℓ' where
  inner h _ hx := eq_of_leftSurfaceCoeff_ne_zero h hx
  transfer hc hd h₂ h' hO hO' := leftSurfaceCoeff_transfer hc hd h₂ h' hO hO'

/-- The right action of a basis vector is local. -/
theorem isLocalMap_right (a a' : Matching n) (c : Matching m)
    (ℓ₂ : Circle (vertical n) (verticalState n) a a' → Bool) :
    IsLocalMap (a := a') (c := c) (a' := a) (c' := c)
      fun D s ℓ ℓ' => rightSurfaceCoeff D s a a' c ℓ ℓ₂ ℓ' where
  inner h _ hx := eq_of_rightSurfaceCoeff_ne_zero h hx
  transfer ha' ha h₁ h' hO hO' := rightSurfaceCoeff_transfer ha' ha h₁ h' hO hO'

variable {S : Type*} [DecidableEq S]
  (κ : ∀ (D : PD (2 * n) (2 * m)) (s : D.State),
    (Circle D s a c → Bool) → (Circle D s a' c' → Bool) → ℤ)

/-- The matrix of a family of maps on the generators of two cubes of closures, the states of the
cubes being read through `σ`. -/
def stateMatrix (D : PD (2 * n) (2 * m)) (σ : S → D.State) :
    Matrix (Σ s, Circle D (σ s) a c → Bool) (Σ s, Circle D (σ s) a' c' → Bool) ℤ :=
  Matrix.of fun x y => if h : x.1 = y.1 then κ D (σ x.1) x.2 (h ▸ y.2) else 0

variable {κ} {D : PD (2 * n) (2 * m)} {σ : S → D.State}

/-- The matrix keeps the states. -/
theorem stateMatrix_supported :
    Supported (stateMatrix κ D σ) fun x y => x.1 = y.1 := fun x y hne => by
  by_contra h
  exact hne (dif_neg h)

/-- **Small circles keep their labels.**  A circle of points through no end point keeps its label
under the matrix of a local family. -/
theorem IsLocalMap.label_eq (hκ : IsLocalMap κ) {x : Σ s, Circle D (σ s) a c → Bool}
    {y : Σ s, Circle D (σ s) a' c' → Bool} (hne : stateMatrix κ D σ x y ≠ 0) {W : Set (Point D)}
    (hW : ∀ e, endPoint D e ∉ W)
    (hsmall : ∀ w ∈ W, ∀ z, circleAt D (σ x.1) a c w = circleAt D (σ x.1) a c z ↔ z ∈ W)
    {w : Point D} (hw : w ∈ W) :
    x.2 (circleAt D (σ x.1) a c w) = y.2 (circleAt D (σ y.1) a' c' w) := by
  obtain ⟨s, ℓ⟩ := x
  obtain ⟨s', ℓ'⟩ := y
  obtain rfl : s = s' := stateMatrix_supported _ _ hne
  rw [stateMatrix, Matrix.of_apply, dif_pos rfl] at hne
  exact hκ.inner hne fun e he => hW e ((hsmall w hw _).1 he)

/-- The maps of points of a face give corresponding points. -/
theorem pointsMatch_of_isFace {ι ι' : Type*} [DecidableEq ι] [DecidableEq ι']
    {D' : PD (2 * n) (2 * m)} {p q : ι → Point D} {p' q' : ι' → Point D'} {j : ι → ι'}
    {ext : (ι → Bool) → ι' → Bool} {φ : Point D → Point D'} {O : Set (Point D')}
    {σ : (ι → Bool) → D.State} {σ' : (ι' → Bool) → D'.State}
    (hF : IsFace (fun s => circleAt D (σ s) a c) p q (fun s => circleAt D' (σ' s) a c) p' q' j ext φ
      O)
    (hends : ∀ e, φ (endPoint D e) = endPoint D' e) (s : ι → Bool) :
    PointsMatch (σ s) (σ' (ext s)) id φ ∅ O a c where
  cover x _ := ⟨x, rfl⟩
  cover' x hx := hF.cover s x hx
  iff y y' := (hF.iff s y y').symm
  ends e := ⟨endPoint D e, rfl, by rw [hends]⟩

/-- **Equal entries along lifts.**  Over a face whose map of points keeps the end points, the
entries of a local family at two lifts, with the spectator labelled alike, are those at the
generators below. -/
theorem IsLocalMap.stateMatrix_lift (hκ : IsLocalMap κ) {k k' : ℕ} {D' : PD (2 * n) (2 * m)}
    {p q : Fin k → Point D} {p' q' : Fin k' → Point D'} {j : Fin k → Fin k'}
    {ext : (Fin k → Bool) → Fin k' → Bool} {φ : Point D → Point D'} {O : Set (Point D')}
    {σ : (Fin k → Bool) → D.State} {σ' : (Fin k' → Bool) → D'.State}
    (hF : IsFace (fun s => circleAt D (σ s) a c) p q (fun s => circleAt D' (σ' s) a c) p' q' j ext φ
      O)
    (hF' : IsFace (fun s => circleAt D (σ s) a' c') p q (fun s => circleAt D' (σ' s) a' c') p' q' j
      ext φ O)
    (hends : ∀ e, φ (endPoint D e) = endPoint D' e) {ℓ : Bool}
    {w : Σ s, Circle D (σ s) a c → Bool} {w' : Σ s, Circle D (σ s) a' c' → Bool}
    {x : Σ s, Circle D' (σ' s) a c → Bool} {y : Σ s, Circle D' (σ' s) a' c' → Bool}
    (hx : Lift (fun s => circleAt D (σ s) a c) (fun s => circleAt D' (σ' s) a c) ext φ O ℓ w x)
    (hy : Lift (fun s => circleAt D (σ s) a' c') (fun s => circleAt D' (σ' s) a' c') ext φ O ℓ
      w' y) :
    stateMatrix κ D' σ' x y = stateMatrix κ D σ w w' := by
  obtain ⟨s, l⟩ := w
  obtain ⟨s', l'⟩ := w'
  obtain ⟨u, L⟩ := x
  obtain ⟨u', L'⟩ := y
  obtain ⟨rfl, hxl, hxo⟩ := hx
  obtain ⟨rfl, hyl, hyo⟩ := hy
  rw [stateMatrix, stateMatrix, Matrix.of_apply, Matrix.of_apply]
  by_cases hs : s = s'
  · subst hs
    rw [dif_pos rfl, dif_pos rfl]
    exact (hκ.transfer (pointsMatch_of_isFace hF hends s) (pointsMatch_of_isFace hF' hends s)
      hxl hyl (fun _ h => absurd h (Set.notMem_empty _))
      fun z hz => (hxo z hz).trans (hyo z hz).symm).symm
  · have hne : ext s ≠ ext s' := fun h => hs (funext fun i => by
      rw [← hF.ext_apply s i, ← hF.ext_apply s' i, h])
    rw [dif_neg hne, dif_neg hs]

/-- **Equal entries at partners.**  Across a triangle whose common points contain the end
points, the entries of a local family at partners are equal. -/
theorem IsLocalMap.stateMatrix_partner (hκ : IsLocalMap κ) {k : ℕ} {D' : PD (2 * n) (2 * m)}
    {Y : Type} {φ : Y → Point D} {φ' : Y → Point D'} {σ : (Fin k → Bool) → D.State}
    {σ' : (Fin k → Bool) → D'.State} {k₁ k₂ k₃ : Fin k} {b₃ : Bool}
    (h13 : k₁ ≠ k₃) (h23 : k₂ ≠ k₃)
    (hends : ∀ e, ∃ y, φ y = endPoint D e ∧ φ' y = endPoint D' e)
    {x : Σ s, Circle D (σ s) a c → Bool} {y : Σ s, Circle D (σ s) a' c' → Bool}
    {x' : Σ s, Circle D' (σ' s) a c → Bool} {y' : Σ s, Circle D' (σ' s) a' c' → Bool}
    (hx : KhovanovR3.Partner φ φ' (fun s => circleAt D (σ s) a c)
      (fun s => circleAt D' (σ' s) a c) k₁ k₂ k₃ b₃ x x')
    (hy : KhovanovR3.Partner φ φ' (fun s => circleAt D (σ s) a' c')
      (fun s => circleAt D' (σ' s) a' c') k₁ k₂ k₃ b₃ y y') :
    stateMatrix κ D' σ' x' y' = stateMatrix κ D σ x y := by
  obtain ⟨s, l⟩ := x
  obtain ⟨s', l'⟩ := y
  obtain ⟨u, L⟩ := x'
  obtain ⟨u', L'⟩ := y'
  obtain ⟨⟨hm, hl⟩, rfl⟩ := hx
  obtain ⟨⟨hm', hl'⟩, rfl⟩ := hy
  rw [stateMatrix, stateMatrix, Matrix.of_apply, Matrix.of_apply]
  by_cases hs : s = s'
  · subst hs
    rw [dif_pos rfl, dif_pos rfl]
    exact (hκ.transfer (O := ∅) (O' := ∅)
      ⟨fun z _ => hm.cover z, fun z _ => hm.cover' z, hm.iff, fun e =>
        (hends e).imp fun _ h => ⟨by rw [h.1], by rw [h.2]⟩⟩
      ⟨fun z _ => hm'.cover z, fun z _ => hm'.cover' z, hm'.iff, fun e =>
        (hends e).imp fun _ h => ⟨by rw [h.1], by rw [h.2]⟩⟩
      hl hl' (fun _ h => absurd h (Set.notMem_empty _))
      fun _ h => absurd h (Set.notMem_empty _)).symm
  · have hne : KhovanovR3.partnerState k₁ k₂ k₃ b₃ s ≠
        KhovanovR3.partnerState k₁ k₂ k₃ b₃ s' := fun h => hs (by
      rw [← KhovanovR3.partnerState_partnerState (b₃ := b₃) h13 h23 s, h,
        KhovanovR3.partnerState_partnerState h13 h23 s'])
    rw [dif_neg hne, dif_neg hs]

end KhovanovArc
