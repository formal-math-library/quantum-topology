/-
The data and the conclusion of the gluing of Kleinian groups along boundary components.
-/
import Canon.Lemmas.Hyperbolic.Reflection.TileSphere
import Canon.Lemmas.Kleinian.ConicalNull
import Canon.Lemmas.MeasurableRiemannMapping.Weak
import Mathlib.GroupTheory.Index
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

/-!
# Gluing data for Kleinian groups

Finitely many discrete groups `G i` of isometries of hyperbolic space are given, which may contain
orientation-reversing elements, and finitely many discs `U j` of the sphere at infinity, each a
component of the domain of discontinuity of its group `G (piece j)`, representing all of them up
to the groups.  A fixed-point-free involution `τ` of the discs comes with equivariant
orientation-reversing quasiconformal maps `f j : U j → U (τ j)`.  Gluing asks for quasiconformal
deformations of the groups in which every `f j` is realised by an isometry carrying the disc onto
the exterior of its partner.  The hypotheses are those of Thurston's theorem: no chain of cylinders
closes up, and no stabiliser of a disc is, up to finite index, that of another disc of its group.

## Main definitions

* `Kleinian.Gluing.GluingData`, `Kleinian.Gluing.GluingData.IsValid`: the data and the hypotheses
  on each group and disc.
* `Kleinian.Gluing.GluingData.Linked`, `Kleinian.Gluing.GluingData.IsAtoroidal`: the two
  hypotheses on the gluing.
* `Kleinian.Gluing.GluingData.Solution`: what gluing provides.
-/

open Set MeasureTheory Hyperbolic MeasurableRiemann StableMappingClass.Moduli
open scoped MatrixGroups ENNReal ContDiff

noncomputable section

namespace Kleinian.Gluing

/-- The isometries whose extension to the sphere at infinity maps a set onto itself. -/
def setStabiliser (U : Set (OnePoint ℂ)) :
    Subgroup (UpperHalfSpace ≃ᵢ UpperHalfSpace) where
  carrier := {g | sphereMap g '' U = U}
  one_mem' := by
    show sphereMap 1 '' U = U
    rw [show sphereMap 1 = id from funext sphereMap_one, image_id]
  mul_mem' {g h} (hg : sphereMap g '' U = U) (hh : sphereMap h '' U = U) := by
    show sphereMap (g * h) '' U = U
    rw [show sphereMap (g * h) = sphereMap g ∘ sphereMap h from funext (sphereMap_mul g h),
      image_comp, hh, hg]
  inv_mem' {g} (hg : sphereMap g '' U = U) := by
    show sphereMap g⁻¹ '' U = U
    conv_lhs => rw [← hg, ← image_comp,
      show sphereMap g⁻¹ ∘ sphereMap g = id from funext (sphereMap_inv_apply g), image_id]

/-- Membership in the stabiliser of a set. -/
theorem mem_setStabiliser {U : Set (OnePoint ℂ)} {g : UpperHalfSpace ≃ᵢ UpperHalfSpace} :
    g ∈ setStabiliser U ↔ sphereMap g '' U = U :=
  Iff.rfl

/-- An isometry which is the extension of a loxodromic Möbius transformation: the square of the
trace is not a real number between `0` and `4`. -/
def IsLoxodromic (h : UpperHalfSpace ≃ᵢ UpperHalfSpace) : Prop :=
  ∃ A : SL(2, ℂ), moebius A = h ∧
    ¬((A.val.trace ^ 2).im = 0 ∧ 0 ≤ (A.val.trace ^ 2).re ∧ (A.val.trace ^ 2).re ≤ 4)

/-- `g` is quasiconformal on the open set `W` of the plane with dilatation at most `k`, in the weak
sense: its distributional Wirtinger derivatives are locally square integrable there and satisfy
`‖∂̄g‖ ≤ k ‖∂g‖`. -/
structure IsQuasiconformalOn (k : ℝ) (g : ℂ → ℂ) (W : Set ℂ) : Prop where
  /-- The dilatation is less than one. -/
  nonneg_lt_one : 0 ≤ k ∧ k < 1
  /-- The derivatives. -/
  exists_derivatives : ∃ p q : ℂ → ℂ,
    (∀ K ⊆ W, IsCompact K → MemLp p 2 (volume.restrict K) ∧ MemLp q 2 (volume.restrict K)) ∧
    (∀ φ : ℂ → ℂ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ W →
      ∫ z, g z * wirtinger φ z = -∫ z, p z * φ z) ∧
    (∀ φ : ℂ → ℂ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ W →
      ∫ z, g z * wirtingerBar φ z = -∫ z, q z * φ z) ∧
    ∀ᵐ z ∂volume.restrict W, ‖q z‖ ≤ k * ‖p z‖

/-- A map of a part of the sphere is quasiconformal and orientation-reversing on `U`: followed by
complex conjugation it is quasiconformal where it and its argument are finite. -/
def IsReversingQuasiconformalOn (f : OnePoint ℂ → OnePoint ℂ) (U : Set (OnePoint ℂ)) : Prop :=
  ∃ k, IsQuasiconformalOn k (fun z => starRingEnd ℂ ((f (z : OnePoint ℂ)).getD 0))
    {z : ℂ | (z : OnePoint ℂ) ∈ U ∧ f (z : OnePoint ℂ) ≠ OnePoint.infty}

/-- `U` is an open disc whose boundary is a Jordan curve: the image of the upper half-plane under
a homeomorphism of the sphere. -/
def IsJordanDisc (U : Set (OnePoint ℂ)) : Prop :=
  ∃ ψ : OnePoint ℂ ≃ₜ OnePoint ℂ, U = ψ '' ((↑) '' {z : ℂ | 0 < z.im})

/-- The surface of a disc modulo the orientation-preserving elements of a group which preserve it
has finite hyperbolic area: in a Riemann map of a Möbius image of the disc a set of finite area
meets every orbit. -/
def HasFiniteArea (G : Subgroup (UpperHalfSpace ≃ᵢ UpperHalfSpace)) (U : Set (OnePoint ℂ)) :
    Prop :=
  ∃ (A : SL(2, ℂ)) (h : ℂ → ℂ) (D : Set ℂ), DifferentiableOn ℂ h {z : ℂ | 0 < z.im} ∧
    InjOn h {z : ℂ | 0 < z.im} ∧
    ((↑) ∘ h) '' {z : ℂ | 0 < z.im} = moebiusAtInfinity A '' U ∧
    D ⊆ {z : ℂ | 0 < z.im} ∧ MeasurableSet D ∧
    ∫⁻ z in D, ENNReal.ofReal (1 / z.im ^ 2) < ⊤ ∧
    ∀ x ∈ U, ∃ g ∈ G ⊓ setStabiliser U, g ∈ orientationPreserving ∧
      moebiusAtInfinity A (sphereMap g x) ∈ ((↑) ∘ h) '' D

/-- Finitely many groups, discs at infinity and the maps that pair the discs. -/
structure GluingData (I J : Type*) where
  /-- The groups. -/
  G : I → Subgroup (UpperHalfSpace ≃ᵢ UpperHalfSpace)
  /-- The group to which a disc belongs. -/
  piece : J → I
  /-- The discs. -/
  U : J → Set (OnePoint ℂ)
  /-- The pairing of the discs. -/
  τ : J → J
  /-- The maps between paired discs. -/
  f : J → OnePoint ℂ → OnePoint ℂ

namespace GluingData

variable {I J : Type*} (𝒢 : GluingData I J)

/-- The elements of its group which preserve a disc. -/
def stab (j : J) : Subgroup (UpperHalfSpace ≃ᵢ UpperHalfSpace) :=
  𝒢.G (𝒢.piece j) ⊓ setStabiliser (𝒢.U j)

/-- The union of all translates of the discs of one group. -/
def domain (i : I) : Set (OnePoint ℂ) :=
  ⋃ j, ⋃ (_ : 𝒢.piece j = i), ⋃ g ∈ 𝒢.G i, sphereMap g '' 𝒢.U j

/-- `h'` is the element to which the map of the disc `j` carries `h`. -/
def Carries (j : J) (h h' : UpperHalfSpace ≃ᵢ UpperHalfSpace) : Prop :=
  ∀ x ∈ 𝒢.U j, 𝒢.f j (sphereMap h x) = sphereMap h' (𝒢.f j x)

/-- The properties of each group and disc and of the pairing. -/
structure IsValid : Prop where
  /-- The groups are discrete. -/
  discrete : ∀ i, DiscreteTopology ((𝒢.G i).comap moebius)
  /-- Each has a torsion-free orientation-preserving normal subgroup of finite index. -/
  virtuallyTorsionFree : ∀ i, ∃ N : Subgroup (𝒢.G i), N.Normal ∧ N.FiniteIndex ∧
    ∀ g ∈ N, (g : UpperHalfSpace ≃ᵢ UpperHalfSpace) ∈ orientationPreserving ∧
      (IsOfFinOrder g → g = 1)
  /-- The discs are Jordan discs. -/
  isJordanDisc : ∀ j, IsJordanDisc (𝒢.U j)
  /-- Translates of discs of one group are equal or disjoint, and equal only for one disc. -/
  precise : ∀ j k, 𝒢.piece j = 𝒢.piece k → ∀ g ∈ 𝒢.G (𝒢.piece j),
    (sphereMap g '' 𝒢.U j ∩ 𝒢.U k).Nonempty → j = k ∧ g ∈ 𝒢.stab j
  /-- The boundaries of the discs lie outside the domain. -/
  frontier_subset : ∀ j, frontier (𝒢.U j) ⊆ (𝒢.domain (𝒢.piece j))ᶜ
  /-- The rest of the sphere is null. -/
  null : ∀ i, volume (((↑) : ℂ → OnePoint ℂ) ⁻¹' (𝒢.domain i)ᶜ) = 0
  /-- The rest of the sphere is connected. -/
  connected : ∀ i, IsConnected (𝒢.domain i)ᶜ
  /-- The surfaces have finite area. -/
  finiteArea : ∀ j, HasFiniteArea (𝒢.G (𝒢.piece j)) (𝒢.U j)
  /-- The pairing is an involution. -/
  τ_τ : ∀ j, 𝒢.τ (𝒢.τ j) = j
  /-- The pairing has no fixed point. -/
  τ_ne : ∀ j, 𝒢.τ j ≠ j
  /-- The maps go from a disc into its partner. -/
  mapsTo : ∀ j, MapsTo (𝒢.f j) (𝒢.U j) (𝒢.U (𝒢.τ j))
  /-- Paired maps are inverse to each other. -/
  leftInv : ∀ j, ∀ x ∈ 𝒢.U j, 𝒢.f (𝒢.τ j) (𝒢.f j x) = x
  /-- The maps are continuous. -/
  continuousOn : ∀ j, ContinuousOn (𝒢.f j) (𝒢.U j)
  /-- The maps are orientation-reversing and quasiconformal. -/
  quasiconformal : ∀ j, IsReversingQuasiconformalOn (𝒢.f j) (𝒢.U j)
  /-- The maps are equivariant: they carry one stabiliser onto the other. -/
  exists_carries : ∀ j, ∀ h ∈ 𝒢.stab j, ∃ h' ∈ 𝒢.stab (𝒢.τ j), 𝒢.Carries j h h'

/-- A loxodromic element of a disc stabiliser is linked to one of another disc: a power of it is
conjugate inside its group, through a different disc `k` of the group, to a power of an element
which the map of `k` carries to a conjugate, up to powers, of the second. -/
def Linked (x y : J × (UpperHalfSpace ≃ᵢ UpperHalfSpace)) : Prop :=
  ∃ (k : J) (g c h h' : UpperHalfSpace ≃ᵢ UpperHalfSpace) (a b a' b' : ℤ),
    IsLoxodromic x.2 ∧ x.2 ∈ 𝒢.stab x.1 ∧ 𝒢.piece k = 𝒢.piece x.1 ∧
    g ∈ 𝒢.G (𝒢.piece x.1) ∧ sphereMap g '' 𝒢.U k ≠ 𝒢.U x.1 ∧
    a ≠ 0 ∧ b ≠ 0 ∧ h ∈ 𝒢.stab k ∧ x.2 ^ a = g * h ^ b * g⁻¹ ∧ 𝒢.Carries k h h' ∧
    y.1 = 𝒢.τ k ∧ y.2 ∈ 𝒢.stab y.1 ∧ IsLoxodromic y.2 ∧ c ∈ 𝒢.stab y.1 ∧
    a' ≠ 0 ∧ b' ≠ 0 ∧ y.2 ^ a' = c * h' ^ b' * c⁻¹

/-- The two hypotheses of gluing: no chain of linked elements closes up, and no disc stabiliser
is, up to finite index, inside the stabiliser of another disc of its group. -/
structure IsAtoroidal : Prop where
  /-- No chain of cylinders closes up. -/
  acyclic : ∀ x, ¬ Relation.TransGen 𝒢.Linked x x
  /-- No interval bundle over a boundary surface. -/
  relIndex_eq_zero : ∀ j k, 𝒢.piece k = 𝒢.piece j → ∀ g ∈ 𝒢.G (𝒢.piece j),
    sphereMap g '' 𝒢.U k ≠ 𝒢.U j →
      (setStabiliser (sphereMap g '' 𝒢.U k)).relIndex (𝒢.stab j) = 0

/-- What gluing provides: deformed groups with homeomorphisms of the sphere that conjugate them
outside the translates of the discs and carry the translates as the groups do, and for each disc an isometry which carries its image onto the exterior of that of its
partner and conjugates the stabilisers as the given map does. -/
structure Solution where
  /-- The deformed representations. -/
  ρ : ∀ i, 𝒢.G i →* (UpperHalfSpace ≃ᵢ UpperHalfSpace)
  /-- The conjugating homeomorphisms. -/
  ψ : I → OnePoint ℂ ≃ₜ OnePoint ℂ
  /-- The gluing isometries. -/
  s : J → UpperHalfSpace ≃ᵢ UpperHalfSpace
  /-- Outside the translates of the discs the homeomorphism conjugates the group to its
  deformation. -/
  conj : ∀ i (g : 𝒢.G i), ∀ x ∈ (𝒢.domain i)ᶜ,
    ψ i (sphereMap (g : UpperHalfSpace ≃ᵢ UpperHalfSpace) x) = sphereMap (ρ i g) (ψ i x)
  /-- A deformed element carries the image of a disc to the image of its translate. -/
  image_conj : ∀ j (g : 𝒢.G (𝒢.piece j)),
    sphereMap (ρ (𝒢.piece j) g) '' (ψ (𝒢.piece j) '' 𝒢.U j) =
      ψ (𝒢.piece j) '' (sphereMap (g : UpperHalfSpace ≃ᵢ UpperHalfSpace) '' 𝒢.U j)
  /-- The deformed groups are discrete. -/
  discrete : ∀ i, DiscreteTopology ((ρ i).range.comap moebius)
  /-- Deformation keeps the orientation behaviour. -/
  orientation : ∀ i (g : 𝒢.G i), ρ i g ∈ orientationPreserving ↔
    (g : UpperHalfSpace ≃ᵢ UpperHalfSpace) ∈ orientationPreserving
  /-- Gluing isometries of paired discs are inverse. -/
  s_τ : ∀ j, s (𝒢.τ j) = (s j)⁻¹
  /-- The gluing isometries preserve the orientation. -/
  s_orientation : ∀ j, s j ∈ orientationPreserving
  /-- The image of a disc goes onto the exterior of that of its partner. -/
  s_image : ∀ j, sphereMap (s j) '' (ψ (𝒢.piece j) '' 𝒢.U j) =
    (closure (ψ (𝒢.piece (𝒢.τ j)) '' 𝒢.U (𝒢.τ j)))ᶜ
  /-- The stabilisers are conjugated as by the given maps. -/
  s_conj : ∀ j (h : 𝒢.G (𝒢.piece j)) (h' : 𝒢.G (𝒢.piece (𝒢.τ j))),
    (h : UpperHalfSpace ≃ᵢ UpperHalfSpace) ∈ 𝒢.stab j →
    (h' : UpperHalfSpace ≃ᵢ UpperHalfSpace) ∈ 𝒢.stab (𝒢.τ j) → 𝒢.Carries j h h' →
      s j * ρ (𝒢.piece j) h * (s j)⁻¹ = ρ (𝒢.piece (𝒢.τ j)) h'

end GluingData

end Kleinian.Gluing
