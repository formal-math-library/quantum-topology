/-
Canonical generators of the Lee homology of a planar diagram.
-/
import Canon.Khovanov.Lee
import Canon.Lemmas.Khovanov.LeeCanonical
import Canon.Lemmas.Khovanov.IncidenceBridge
import Canon.Lemmas.Diagram.MergeSplit
import Canon.Lemmas.Filtration.Basic

/-!
# Canonical generators of Lee homology

For a planar diagram `D`, Lee homology `Kh′(D)` has a basis indexed by the *alternating* enhanced
states of `D`: those in which the two arcs of the smoothing at every crossing lie on circles with
different labels.  These are Lee's canonical generators; reading the label of a circle as a
colour `a` or `b`, an alternating enhanced state is the oriented smoothing of an orientation of
the link with Lee's colouring of its Seifert circles.

## Main definitions and results

* `KhovanovB.EnhancedState.IsAlternating`: the alternating enhanced states.
* `KhovanovB.leeCoord x`: the value of a chain at the colouring `x` (its coordinate at the
  idempotent of `x`); it vanishes on boundaries when `x` is alternating.
* `Khovanov.leeCanonicalCycle x`: the idempotent of the colouring `x`, a cycle of Lee's
  differential when `x` is alternating (`Khovanov.leeDifferential_leeCanonicalCycle`).
* `KhovanovB.leeCoordEquiv`: Lee homology of a planar diagram is the space of functions on the
  alternating enhanced states; `Khovanov.leeCanonical`: the class of the idempotent of an
  alternating enhanced state, the dual basis (`Khovanov.eq_sum_leeCanonical`).
* `KhovanovB.leeHomologyMap`: the map induced on Lee homology by a chain map; its matrix on
  canonical classes is read off the idempotents
  (`Khovanov.leeCoordEquiv_homologyMap_leeCanonical`).
* `KhovanovB.leeFlip e`, `KhovanovB.leeFlipH`: the change of the label of the circle through the
  arc `e` (multiplication by `x` on that circle), a chain map, and the map that it induces on
  homology; the canonical classes are its eigenvectors (`Khovanov.leeFlipH_leeCanonical`), and
  an eigenvector has no coordinate at the canonical classes of another eigenvalue
  (`KhovanovB.leeCoordEquiv_eq_zero_of_leeFlipH_eq_smul`).
-/

namespace KhovanovB

open Diagram

variable {D : PD}

namespace EnhancedState

/-- An enhanced state is alternating when at every crossing the two arcs of the smoothing lie on
circles with different labels. -/
def IsAlternating (x : EnhancedState D) : Prop :=
  ∀ c : D.Crossing, x.label (D.dartCircle x.state (c, 0)) ≠ x.label (D.dartCircle x.state (c, 2))

/-- Whether an enhanced state is alternating can be decided. -/
instance (x : EnhancedState D) : Decidable x.IsAlternating := by
  unfold IsAlternating
  infer_instance

/-- The enhanced state `x` with the label of its circle through the arc `e` changed. -/
def flip (e : D.Edge) (x : EnhancedState D) : EnhancedState D :=
  ⟨x.state, Function.update x.label (D.circleOf x.state e) (!x.label (D.circleOf x.state e))⟩

/-- Changing the label of the circle through an arc twice gives back the enhanced state. -/
theorem flip_flip (e : D.Edge) (x : EnhancedState D) : flip e (flip e x) = x := by
  obtain ⟨s, ℓ⟩ := x
  unfold flip
  simp

end EnhancedState

/-- The value of a chain of Lee's complex at the colouring `x` of the circles of a state: its
coordinate at `x` in the basis of the idempotents of `ℚ[x]/(x² - 1)` on every circle. -/
def leeCoord (x : EnhancedState D) : (EnhancedState D → ℚ) →ₗ[ℚ] ℚ :=
  LeeCube.coord (EnhancedState.equivSigma D x) ∘ₗ
    LinearMap.funLeft ℚ ℚ (EnhancedState.equivSigma D).symm

/-- The value of a chain at a colouring is the sum of its coefficients at the labellings of the
same state, with the signs of the character table. -/
theorem leeCoord_apply (x : EnhancedState D) (f : EnhancedState D → ℚ) :
    leeCoord x f = ∑ ε : D.Circle x.state → Bool, f ⟨x.state, ε⟩ * LeeCube.chi ε x.label :=
  LeeCube.coord_apply _ _

/-- The idempotent of the colouring `x` of the circles of a state, as a chain of Lee's complex:
the tensor product over the circles of `(1 + x) / 2` on the circles labelled `false` and
`(1 - x) / 2` on the circles labelled `true`. -/
def leeCanonicalCycle (x : EnhancedState D) : EnhancedState D → ℚ :=
  fun y => LeeCube.canonicalCycle (EnhancedState.equivSigma D x) (EnhancedState.equivSigma D y)

/-- The value of the idempotent of `x` at a colouring `y` is `1` if `y = x` and `0` otherwise. -/
theorem leeCoord_leeCanonicalCycle (x y : EnhancedState D) :
    leeCoord y (leeCanonicalCycle x) = if y = x then 1 else 0 := by
  have h := LeeCube.coord_canonicalCycle (EnhancedState.equivSigma D x)
    (EnhancedState.equivSigma D y)
  by_cases hxy : y = x
  · rw [if_pos hxy]
    rw [if_pos (congrArg _ hxy)] at h
    exact h
  · rw [if_neg hxy]
    rw [if_neg (fun h' => hxy ((EnhancedState.equivSigma D).injective h'))] at h
    exact h

/-- Lee's structure constants are those of `KhovanovB.LeeCube`. -/
theorem leeMulCoeff_eq : leeMulCoeff = LeeCube.leeMul := by
  funext a b c
  revert a b c
  decide

/-- The structure constants of Lee's comultiplication are those of the abstract cube. -/
theorem leeComulCoeff_eq : leeComulCoeff = LeeCube.leeComul := by
  funext a b c
  revert a b c
  decide

/-- On a planar diagram every edge of the cube of resolutions merges two circles or splits
one. -/
theorem mergeOrSplit_of_isPlanar (h : D.IsPlanar) (s s' : D.State) (c : D.Crossing)
    (hs : s c = false) (hs' : s' = Function.update s c true) :
    CubeCommutes.MergeOrSplit (D.circleOf s) (D.circleOf s') (D.edgeOf (c, 0))
      (D.edgeOf (c, 2)) :=
  CubeCommutes.mergeOrSplit_of_forall D.circleOf (fun c => D.edgeOf (c, 0))
    (fun c => D.edgeOf (c, 2)) (fun s c hs => h.circleOf_merge_or_split s c hs) s s' c hs hs'

/-- The entries of Lee's differential of a planar diagram are those of Lee's matrix of the cube
of resolutions of the diagram. -/
theorem leeIncidence_eq_leeMatrix (h : D.IsPlanar) (x y : EnhancedState D) :
    (leeIncidence D x y : ℚ) = LeeCube.leeMatrix D.circleOf (fun c => D.edgeOf (c, 0))
      (fun c => D.edgeOf (c, 2)) (EnhancedState.equivSigma D x) (EnhancedState.equivSigma D y) := by
  unfold leeIncidence LeeCube.leeMatrix
  rw [cubeIncidence_eq_of_isPlanar h, leeMulCoeff_eq, leeComulCoeff_eq]

/-- Lee's differential of a planar diagram, written on pairs of a state and a labelling. -/
theorem leeDifferential_eq_vecMul (h : D.IsPlanar) (f : EnhancedState D → ℚ) :
    leeDifferential D f = fun y => Matrix.vecMul (fun z => f ((EnhancedState.equivSigma D).symm z))
      (LeeCube.leeMatrix D.circleOf (fun c => D.edgeOf (c, 0)) (fun c => D.edgeOf (c, 2)))
      (EnhancedState.equivSigma D y) := by
  funext y
  show Matrix.vecMul f (Matrix.of fun x y => (leeIncidence D x y : ℚ)) y = _
  simp only [Matrix.vecMul, dotProduct]
  rw [← Equiv.sum_comp (EnhancedState.equivSigma D)]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Equiv.symm_apply_apply, Matrix.of_apply, leeIncidence_eq_leeMatrix h]

/-- The alternating enhanced states are those whose two strands at every crossing carry different
colours in the cube of resolutions of the diagram. -/
theorem isAlternating_iff_col (x : EnhancedState D) :
    x.IsAlternating ↔ ∀ c, LeeCube.col D.circleOf (EnhancedState.equivSigma D x) (D.edgeOf (c, 0)) ≠
      LeeCube.col D.circleOf (EnhancedState.equivSigma D x) (D.edgeOf (c, 2)) :=
  Iff.rfl

/-- **The canonical cycles.** On a planar diagram the idempotent of an alternating colouring is
a cycle of Lee's differential. -/
theorem leeDifferential_leeCanonicalCycle (h : D.IsPlanar) {x : EnhancedState D}
    (hx : x.IsAlternating) : leeDifferential D (leeCanonicalCycle x) = 0 := by
  rw [leeDifferential_eq_vecMul h]
  funext y
  have h1 := LeeCube.vecMul_canonicalCycle_leeMatrix D.circleOf _ _ D.circleOf_surjective
    (mergeOrSplit_of_isPlanar h) (x := EnhancedState.equivSigma D x)
    ((isAlternating_iff_col x).1 hx)
  have h2 : (fun z => leeCanonicalCycle x ((EnhancedState.equivSigma D).symm z)) =
      LeeCube.canonicalCycle (EnhancedState.equivSigma D x) := by
    funext z
    unfold leeCanonicalCycle
    rw [Equiv.apply_symm_apply]
  rw [h2, h1]
  rfl

/-- **Canonical coordinates on Lee homology.** Lee homology of a planar diagram is the space of
functions on the alternating enhanced states: a class goes to the values of any of its cycles
at the alternating colourings. -/
noncomputable def leeCoordEquiv (h : D.IsPlanar) :
    LeeHomology D ≃ₗ[ℚ] ({x : EnhancedState D // x.IsAlternating} → ℚ) :=
  ((homologyCongrSigma (Matrix.of fun x y => (leeIncidence D x y : ℚ))
      (LeeCube.leeMatrix D.circleOf (fun c => D.edgeOf (c, 0)) (fun c => D.edgeOf (c, 2)))
      (fun x y => leeIncidence_eq_leeMatrix h x y)).trans
    (LeeCube.coordEquiv D.circleOf _ _ D.circleOf_surjective (mergeOrSplit_of_isPlanar h))).trans
    (LinearEquiv.funCongrLeft ℚ ℚ
      ((EnhancedState.equivSigma D).subtypeEquiv fun x => isAlternating_iff_col x))

/-- The canonical coordinates of the class of a cycle are its values at the alternating
colourings. -/
theorem leeCoordEquiv_mk (h : D.IsPlanar) (z : LinearMap.ker (leeDifferential D))
    (x : {x : EnhancedState D // x.IsAlternating}) :
    leeCoordEquiv h (Submodule.Quotient.mk z : LeeHomology D) x =
      leeCoord x.1 (z : EnhancedState D → ℚ) :=
  rfl

/-- The canonical class of an alternating enhanced state of a planar diagram: the class of Lee
homology whose canonical coordinates are `1` at that state and `0` elsewhere.  It is the class
of the idempotent of the colouring (`Khovanov.leeCanonical_eq_mk`). -/
noncomputable def leeCanonical (h : D.IsPlanar) (x : {x : EnhancedState D // x.IsAlternating}) :
    LeeHomology D :=
  (leeCoordEquiv h).symm (Pi.single x 1)

/-- The coordinates of a canonical class: `1` at its own alternating state and `0` elsewhere. -/
theorem leeCoordEquiv_leeCanonical (h : D.IsPlanar)
    (x : {x : EnhancedState D // x.IsAlternating}) :
    leeCoordEquiv h (leeCanonical h x) = Pi.single x 1 :=
  (leeCoordEquiv h).apply_symm_apply _

/-- The canonical class is the class of the idempotent of the colouring. -/
theorem leeCanonical_eq_mk (h : D.IsPlanar) (x : {x : EnhancedState D // x.IsAlternating}) :
    leeCanonical h x = (Submodule.Quotient.mk ⟨leeCanonicalCycle x.1,
      LinearMap.mem_ker.2 (leeDifferential_leeCanonicalCycle h x.2)⟩ : LeeHomology D) := by
  apply (leeCoordEquiv h).injective
  rw [leeCoordEquiv_leeCanonical]
  funext y
  rw [leeCoordEquiv_mk]
  show (Pi.single x (1 : ℚ) : {x : EnhancedState D // x.IsAlternating} → ℚ) y =
    leeCoord y.1 (leeCanonicalCycle x.1)
  rw [leeCoord_leeCanonicalCycle, Pi.single_apply]
  by_cases hxy : y = x
  · rw [if_pos hxy, if_pos (congrArg Subtype.val hxy)]
  · rw [if_neg hxy, if_neg (fun h' => hxy (Subtype.ext h'))]

/-- **The canonical classes are a basis of Lee homology.** Every class of the Lee homology of a
planar diagram is the combination of the canonical classes with its canonical coordinates as
coefficients. -/
theorem eq_sum_leeCanonical (h : D.IsPlanar) (v : LeeHomology D) :
    v = ∑ x, leeCoordEquiv h v x • leeCanonical h x := by
  apply (leeCoordEquiv h).injective
  rw [map_sum]
  funext y
  rw [Finset.sum_apply, Finset.sum_eq_single y]
  · rw [map_smul, leeCoordEquiv_leeCanonical, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul,
      mul_one]
  · intro x _ hx
    rw [map_smul, leeCoordEquiv_leeCanonical, Pi.smul_apply, Pi.single_eq_of_ne (Ne.symm hx),
      smul_zero]
  · intro hy
    exact absurd (Finset.mem_univ _) hy

/-- The change of the label of the circle through the arc `e`, on the chains of Lee's complex:
multiplication by `x` on that circle. -/
def leeFlip (e : D.Edge) : (EnhancedState D → ℚ) →ₗ[ℚ] (EnhancedState D → ℚ) :=
  LinearMap.funLeft ℚ ℚ (EnhancedState.flip e)

/-- The map `leeFlip e` composes a chain with the change of label of the circle through `e`. -/
theorem leeFlip_apply (e : D.Edge) (f : EnhancedState D → ℚ) (y : EnhancedState D) :
    leeFlip e f y = f (y.flip e) :=
  rfl

/-- The change of the label of a circle, written on pairs of a state and a labelling. -/
theorem leeFlip_eq_flipMap (e : D.Edge) (f : EnhancedState D → ℚ) :
    (fun z => leeFlip e f ((EnhancedState.equivSigma D).symm z)) =
      LeeCube.flipMap D.circleOf e fun z => f ((EnhancedState.equivSigma D).symm z) :=
  rfl

/-- **Multiplication by `x` on a circle is a chain map.** On a planar diagram the change of the
label of the circle through an arc commutes with Lee's differential. -/
theorem leeFlip_comp_leeDifferential (h : D.IsPlanar) (e : D.Edge) :
    leeFlip e ∘ₗ leeDifferential D = leeDifferential D ∘ₗ leeFlip e := by
  refine LinearMap.ext fun f => ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply]
  rw [leeDifferential_eq_vecMul h, leeDifferential_eq_vecMul h, leeFlip_eq_flipMap,
    ← LeeCube.flipMap_vecMul_leeMatrix D.circleOf _ _ (mergeOrSplit_of_isPlanar h)]
  rfl

/-- **The canonical coordinates are eigenfunctionals.** The value at a colouring `x` of a chain
with the label of the circle through `e` changed is the value of the chain times the colour of
`e` in `x`: `1` if its circle is labelled `false`, `-1` if it is labelled `true`. -/
theorem leeCoord_leeFlip (e : D.Edge) (x : EnhancedState D) (f : EnhancedState D → ℚ) :
    leeCoord x (leeFlip e f) = LeeCube.sg (x.label (D.circleOf x.state e)) * leeCoord x f :=
  LeeCube.coord_flipMap D.circleOf e (EnhancedState.equivSigma D x)
    fun z => f ((EnhancedState.equivSigma D).symm z)

/-- The map induced on Lee homology by a chain map between the Lee complexes of two diagrams. -/
def leeHomologyMap {D' : PD} (φ : (EnhancedState D → ℚ) →ₗ[ℚ] (EnhancedState D' → ℚ))
    (hφ : φ ∘ₗ leeDifferential D = leeDifferential D' ∘ₗ φ) : LeeHomology D →ₗ[ℚ] LeeHomology D' :=
  FilteredComplex.homologyMap (leeDifferential D) (leeDifferential D') φ hφ

/-- The induced map sends the class of a cycle `z` to the class of `φ z`. -/
theorem leeHomologyMap_mk {D' : PD} (φ : (EnhancedState D → ℚ) →ₗ[ℚ] (EnhancedState D' → ℚ))
    (hφ : φ ∘ₗ leeDifferential D = leeDifferential D' ∘ₗ φ)
    (z : LinearMap.ker (leeDifferential D)) :
    leeHomologyMap φ hφ (Submodule.Quotient.mk z : LeeHomology D) =
      (Submodule.Quotient.mk ⟨φ z, FilteredComplex.map_mem_ker hφ z⟩ : LeeHomology D') :=
  rfl

/-- The map induced on the Lee homology of a planar diagram by the change of the label of the
circle through the arc `e`. -/
noncomputable def leeFlipH (h : D.IsPlanar) (e : D.Edge) : LeeHomology D →ₗ[ℚ] LeeHomology D :=
  leeHomologyMap (leeFlip e) (leeFlip_comp_leeDifferential h e)

/-- The canonical coordinates of the image of a class under the change of the label of a
circle. -/
theorem leeCoordEquiv_leeFlipH (h : D.IsPlanar) (e : D.Edge) (v : LeeHomology D)
    (x : {x : EnhancedState D // x.IsAlternating}) :
    leeCoordEquiv h (leeFlipH h e v) x =
      LeeCube.sg (x.1.label (D.circleOf x.1.state e)) * leeCoordEquiv h v x := by
  obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ v
  exact leeCoord_leeFlip e x.1 z

/-- **The canonical classes are eigenvectors.** The change of the label of the circle through an
arc multiplies the canonical class of an alternating enhanced state by the colour of that arc. -/
theorem leeFlipH_leeCanonical (h : D.IsPlanar) (e : D.Edge)
    (x : {x : EnhancedState D // x.IsAlternating}) :
    leeFlipH h e (leeCanonical h x) =
      LeeCube.sg (x.1.label (D.circleOf x.1.state e)) • leeCanonical h x := by
  apply (leeCoordEquiv h).injective
  funext y
  rw [leeCoordEquiv_leeFlipH, map_smul, leeCoordEquiv_leeCanonical, Pi.smul_apply, smul_eq_mul]
  by_cases hxy : y = x
  · rw [hxy]
  · rw [Pi.single_eq_of_ne hxy, mul_zero, mul_zero]

/-- **Eigenvectors have canonical coordinates only at their own colour.** If the change of the
label of the circle through the arc `e` multiplies a class by `σ`, then the canonical
coordinates of the class vanish at the alternating enhanced states in which the colour of `e`
is not `σ`. -/
theorem leeCoordEquiv_eq_zero_of_leeFlipH_eq_smul (h : D.IsPlanar) {e : D.Edge}
    {v : LeeHomology D} {σ : ℚ} (hv : leeFlipH h e v = σ • v)
    (x : {x : EnhancedState D // x.IsAlternating})
    (hx : LeeCube.sg (x.1.label (D.circleOf x.1.state e)) ≠ σ) : leeCoordEquiv h v x = 0 := by
  have h1 := leeCoordEquiv_leeFlipH h e v x
  rw [hv, map_smul, Pi.smul_apply, smul_eq_mul] at h1
  have h2 : (LeeCube.sg (x.1.label (D.circleOf x.1.state e)) - σ) * leeCoordEquiv h v x = 0 := by
    rw [sub_mul, h1, sub_self]
  rcases mul_eq_zero.1 h2 with h3 | h3
  · exact absurd (sub_eq_zero.1 h3) hx
  · exact h3

/-- **The matrix of a chain map on canonical classes.** For a chain map `φ` between the Lee
complexes of two planar diagrams, the canonical coordinates of the image of a canonical class
are the values of the image of the idempotent at the alternating colourings. -/
theorem leeCoordEquiv_homologyMap_leeCanonical {D' : PD} (h : D.IsPlanar) (h' : D'.IsPlanar)
    (φ : (EnhancedState D → ℚ) →ₗ[ℚ] (EnhancedState D' → ℚ))
    (hφ : φ ∘ₗ leeDifferential D = leeDifferential D' ∘ₗ φ)
    (x : {x : EnhancedState D // x.IsAlternating})
    (y : {y : EnhancedState D' // y.IsAlternating}) :
    leeCoordEquiv h' (leeHomologyMap φ hφ (leeCanonical h x)) y =
      leeCoord y.1 (φ (leeCanonicalCycle x.1)) := by
  rw [leeCanonical_eq_mk]
  rfl

end KhovanovB
