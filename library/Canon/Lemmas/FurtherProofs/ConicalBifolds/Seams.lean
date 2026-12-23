/-
Bifolds along the seams of a foam.
-/
import Canon.InstantonFloer.Webs.Foam
import Canon.Lemmas.GaugeAnalysis.WebAtlas.LorentzRays
import Canon.Lemmas.FurtherProofs.ConicalBifolds.LocalIso

/-!
# Bifolds along seams

Near a seam a foam consists of three half-planes along a line.  A vector field which is radial about
the seam and an inner product on its normal spaces single out coordinates, and in these coordinates
a quotient by the even sign changes of three axes.

## Main definitions

* `FoamBifolds.IsSeamAt`: points of a seam.
* `FoamBifolds.IsRadialData`, `FoamBifolds.IsNormalFrame`: radial fields with inner products, and
  the coordinates in which they are standard.
* `FoamBifolds.seamChart`, `FoamBifolds.IsFoldedAt`: the quotient of space-time in such coordinates,
  and bifolds which look like it.
* `FoamBifolds.IsFoldMap`: maps which lift to two such quotients.

## Main results

* `FoamBifolds.IsFoldMap.trans`, `FoamBifolds.IsFoldMap.isIsoAt`
-/

open scoped ContDiff Topology Manifold RealInnerProductSpace
open Set Filter InstantonWeb GaugeAnalysis.WebAtlas

noncomputable section

namespace FoamBifolds

/-- The vector `v` is tangent to the set `S` at `p`: smooth functions which vanish on `S` have
derivative zero in its direction. -/
def IsTangentAt (S : Set SpaceTime) (p v : SpaceTime) : Prop :=
  ∀ g : SpaceTime → ℝ, ContDiffAt ℝ ∞ g p → (∀ᶠ x in 𝓝 p, x ∈ S → g x = 0) → fderiv ℝ g p v = 0

/-- Near `z` the set `S` consists of three half-planes along the line `Z`. -/
def IsSeamAt (S Z : Set SpaceTime) (z : SpaceTime) : Prop :=
  ∃ (κ : SpaceTime → SpaceTime) (d : Fin 3 → Space), κ z = 0 ∧ (∀ i, d i ≠ 0) ∧
    (∀ i j, i ≠ j → ¬ SameRay ℝ (d i) (d j)) ∧
    IsLocalDiffeomorphAt 𝓘(ℝ, SpaceTime) 𝓘(ℝ, SpaceTime) ∞ κ z ∧
    ∀ᶠ x in 𝓝 z, (x ∈ S ↔ (κ x).2 ∈ rays d) ∧ (x ∈ Z ↔ (κ x).2 = 0)

/-- Near `z` the vector field `E` is radial about the seam `Z` and tangent to `S`, and `G` is an
inner product on the normal spaces of the seam. -/
structure IsRadialData (S Z : Set SpaceTime) (E : SpaceTime → SpaceTime)
    (G : SpaceTime → SpaceTime →L[ℝ] SpaceTime →L[ℝ] ℝ) (z : SpaceTime) : Prop where
  /-- Both are smooth. -/
  smooth : ∀ᶠ p in 𝓝 z, ContDiffAt ℝ ∞ E p ∧ ContDiffAt ℝ ∞ G p
  /-- On the seam the field vanishes, and its derivative is the identity on normal vectors. -/
  eq_zero : ∀ᶠ p in 𝓝 z, p ∈ Z → E p = 0 ∧ ∀ v, IsTangentAt Z p (fderiv ℝ E p v - v)
  /-- The field is tangent to the half-planes. -/
  isTangentAt : ∀ᶠ p in 𝓝 z, p ∈ S → IsTangentAt S p (E p)
  /-- On the seam the form is symmetric, and positive on normal vectors. -/
  inner : ∀ᶠ p in 𝓝 z, p ∈ Z → (∀ v w, G p v w = G p w v) ∧
    ∀ v, 0 ≤ G p v v ∧ (G p v v = 0 ↔ IsTangentAt Z p v)

/-- The map `ψ` is a system of coordinates at a point of the seam `Z` in which `S` consists of the
rays in the directions `m`. -/
structure IsSeamFrame (S Z : Set SpaceTime) (ψ : SpaceTime → SpaceTime)
    (m : ℝ → Fin 3 → Space) : Prop where
  /-- It is a local diffeomorphism. -/
  isLocalDiffeomorphAt : IsLocalDiffeomorphAt 𝓘(ℝ, SpaceTime) 𝓘(ℝ, SpaceTime) ∞ ψ 0
  /-- The directions are different points of the unit sphere which change smoothly. -/
  directions : ∀ᶠ s in 𝓝 0, ContDiffAt ℝ ∞ m s ∧ (∀ i, ‖m s i‖ = 1) ∧ ∀ i j, i ≠ j → m s i ≠ m s j
  /-- The seam is the line `0`, and `S` consists of the rays. -/
  mem_iff : ∀ᶠ q in 𝓝 0, (ψ q ∈ S ↔ q.2 ∈ rays (m q.1)) ∧ (ψ q ∈ Z ↔ q.2 = 0)

/-- In these coordinates `E` is the radial field and `G` the standard inner product. -/
structure IsNormalFrame (S Z : Set SpaceTime) (E : SpaceTime → SpaceTime)
    (G : SpaceTime → SpaceTime →L[ℝ] SpaceTime →L[ℝ] ℝ) (ψ : SpaceTime → SpaceTime)
    (m : ℝ → Fin 3 → Space) : Prop extends IsSeamFrame S Z ψ m where
  /-- The field is radial. -/
  radial : ∀ᶠ q in 𝓝 0, E (ψ q) = fderiv ℝ ψ q (0, q.2)
  /-- The form is standard on the seam. -/
  inner : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ v w : Space,
    G (ψ (s, 0)) (fderiv ℝ ψ (s, 0) (0, v)) (fderiv ℝ ψ (s, 0) (0, w)) = ⟪v, w⟫

/-- The quotient map of space by the even sign changes of three axes whose axes go to the rays in
the directions `m`. -/
def fold (m : Fin 3 → Space) (v : Space) : Space := radial (rayMap m) (corner v)

/-- The quotient map of space-time by the even sign changes of three axes, in the coordinates `ψ`
in which the axes go to the directions `m`. -/
def seamChart (ψ : SpaceTime → SpaceTime) (m : ℝ → Fin 3 → Space) (q : SpaceTime) : SpaceTime :=
  ψ (q.1, fold (m q.1) q.2)

/-- Near the point `ψ 0` the bifold is the quotient by the even sign changes of three axes in the
coordinates `ψ`. -/
def IsFoldedAt {S : Set SpaceTime} (A : BifoldAtlas 4 𝓘(ℝ, SpaceTime) SpaceTime S)
    (ψ : SpaceTime → SpaceTime) (m : ℝ → Fin 3 → Space) : Prop :=
  ∃ (i : A.Index) (φ : SpaceTime → Coord 4), φ 0 ∈ A.domain i ∧
    IsLocalDiffeomorphAt 𝓘(ℝ, SpaceTime) 𝓘(ℝ, Coord 4) ∞ φ 0 ∧
    ∀ᶠ q in 𝓝 0, A.chart i (φ q) = seamChart ψ m q

/-- The map `H` lifts to the quotients given by two systems of coordinates. -/
def IsFoldMap (H ψ : SpaceTime → SpaceTime) (m : ℝ → Fin 3 → Space) (ψ' : SpaceTime → SpaceTime)
    (m' : ℝ → Fin 3 → Space) : Prop :=
  ∃ g : SpaceTime → SpaceTime, g 0 = 0 ∧
    IsLocalDiffeomorphAt 𝓘(ℝ, SpaceTime) 𝓘(ℝ, SpaceTime) ∞ g 0 ∧
    ∀ᶠ q in 𝓝 0, seamChart ψ' m' (g q) = H (seamChart ψ m q)

/-- The vector field `E` lifts to the bifold `A` at the point `z`. -/
def IsLiftedAt {S : Set SpaceTime} (A : BifoldAtlas 4 𝓘(ℝ, SpaceTime) SpaceTime S)
    (E : SpaceTime → SpaceTime) (z : SpaceTime) : Prop :=
  ∃ (i : A.Index) (F : Coord 4 → Coord 4), ∃ x ∈ A.domain i, A.chart i x = z ∧
    ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ F y ∧
      (IsFree (A.axes i) y → fderiv ℝ (A.chart i) y (F y) = E (A.chart i y))

variable {S S' : Set SpaceTime} {H H' ψ ψ' ψ'' : SpaceTime → SpaceTime}
  {m m' m'' : ℝ → Fin 3 → Space}

theorem fold_zero (m : Fin 3 → Space) : fold m 0 = 0 := by
  simp [fold, corner_zero, radial]

theorem seamChart_zero : seamChart ψ m 0 = ψ 0 := by
  simp [seamChart, fold_zero]; rfl

theorem IsFoldMap.trans (h : IsFoldMap H ψ m ψ' m') (h' : IsFoldMap H' ψ' m' ψ'' m'') :
    IsFoldMap (H' ∘ H) ψ m ψ'' m'' := by
  obtain ⟨g, h0, hg, hc⟩ := h
  obtain ⟨g', h0', hg', hc'⟩ := h'
  rw [← h0] at hg' hc'
  refine ⟨g' ∘ g, by rw [Function.comp_apply, h0, h0'], hg.comp (g := g') _ _ hg', ?_⟩
  filter_upwards [hc, hg.contMDiffAt.continuousAt.eventually hc'] with q h1 h2
  rw [Function.comp_apply, h2, h1, Function.comp_apply]

/-- Maps which lift to the quotients are isomorphisms of bifolds which look like these. -/
theorem IsFoldMap.isIsoAt {A : BifoldAtlas 4 𝓘(ℝ, SpaceTime) SpaceTime S}
    {A' : BifoldAtlas 4 𝓘(ℝ, SpaceTime) SpaceTime S'} (h : IsFoldMap H ψ m ψ' m')
    (hA : IsFoldedAt A ψ m) (hA' : IsFoldedAt A' ψ' m') : A.IsIsoAt A' H (ψ 0) := by
  obtain ⟨g, h0, hg, hc⟩ := h
  obtain ⟨i, φ, hi, hφ, he⟩ := hA
  obtain ⟨j, φ', hj, hφ', he'⟩ := hA'
  have hl : hφ.localInverse (φ 0) = 0 := hφ.localInverse_left_inv hφ.localInverse_mem_target
  have h1 := hφ.localInverse_isLocalDiffeomorphAt
  rw [← hl] at hg
  have h2 := h1.comp (g := g) _ _ hg
  rw [← h0, ← hl] at hφ'
  refine ⟨i, j, φ' ∘ g ∘ hφ.localInverse, φ 0, hi, he.self_of_nhds.trans seamChart_zero, ?_,
    h2.comp (g := φ') _ _ hφ', ?_⟩
  · rwa [Function.comp_apply, Function.comp_apply, hl, h0]
  have h3 : Tendsto hφ.localInverse (𝓝 (φ 0)) (𝓝 0) := by
    simpa only [ContinuousAt, hl] using h1.contMDiffAt.continuousAt
  have h4 : Tendsto (g ∘ hφ.localInverse) (𝓝 (φ 0)) (𝓝 0) := by
    simpa only [ContinuousAt, Function.comp_apply, hl, h0] using h2.contMDiffAt.continuousAt
  filter_upwards [h3.eventually hc, h3.eventually he, h4.eventually he',
    hφ.localInverse_eventuallyEq_right] with r h5 h6 h7 h8
  exact (h7.trans h5).trans (congrArg H (h6.symm.trans (congrArg (A.chart i) h8)))

end FoamBifolds
