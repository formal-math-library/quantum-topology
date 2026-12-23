/-
Spaces of maps of the half plane up to symmetries, and neighbourhoods of buildings.
-/
import Canon.KnotContact.Conormal
import Mathlib.Analysis.Complex.UpperHalfPlane.ProperAction
import Mathlib.Topology.CompactOpen

/-!
# Maps of the half plane up to symmetries

A punctured disc is known by its restriction to the open half plane, so the discs of one kind form
a subspace of the continuous maps with the compact-open topology.  The symmetries are the Möbius
transformations of the half plane and scalings of the covectors.  A map is near a building when it
is near the central disc and, zoomed in at some of its punctures, near the discs that hang there.

## Main definitions

* `KnotContact.HalfMap`, `KnotContact.HalfMap.move`: maps and their symmetries.
* `KnotContact.MapModuli S A`: the maps in `A` up to the symmetries with scalings in `S`.
* `KnotContact.IsNearBuilding`: the maps near a building.
-/

open Set Topology UpperHalfPlane
open scoped MatrixGroups

noncomputable section

namespace KnotContact

/-- The continuous maps of the open half plane to pairs of a point and a covector. -/
abbrev HalfMap : Type :=
  C(ℍ, Phase)

/-- The map `z ↦ u (g z)` with its covectors multiplied by `c`. -/
def HalfMap.move (g : SL(2, ℝ)) (c : ℝ) (u : HalfMap) : HalfMap where
  toFun z := ((u (g • z)).1, c • (u (g • z)).2)
  continuous_toFun := by
    have h := u.continuous.comp (continuous_const_smul g)
    exact h.fst.prodMk (h.snd.const_smul c)

/-- The matrix that moves `I` to `w` acts by an affine map. -/
theorem coe_toSL2R_smul (w z : ℍ) : ((w.toSL2R • z : ℍ) : ℂ) = w.im * z + w.re := by
  have h : (√w.im : ℂ) ≠ 0 := by exact_mod_cast Real.sqrt_ne_zero'.2 w.im_pos
  have h1 : (w.im : ℂ) = √w.im * √w.im := by exact_mod_cast (Real.mul_self_sqrt w.im_pos.le).symm
  suffices (√w.im * z + w.re / √w.im : ℂ) = (w.im * z + w.re) * (√w.im : ℂ)⁻¹ by
    rw [coe_specialLinearGroup_apply, div_eq_iff (mod_cast denom_ne_zero w.toSL2R z)]
    simpa
  rw [h1]
  field_simp

/-- Two maps agree up to a symmetry of the half plane and a scaling of the covectors in `S`. -/
def HalfMap.IsMoved (S : Subgroup ℝˣ) (u v : HalfMap) : Prop :=
  ∃ (g : SL(2, ℝ)) (c : ℝˣ), c ∈ S ∧ HalfMap.move g c u = v

theorem HalfMap.isMoved_equivalence (S : Subgroup ℝˣ) : Equivalence (HalfMap.IsMoved S) where
  refl u := ⟨1, 1, S.one_mem, by ext z <;> simp [move]⟩
  symm := by
    rintro u _ ⟨g, c, hc, rfl⟩
    exact ⟨g⁻¹, c⁻¹, S.inv_mem hc, by ext z <;> simp [move]⟩
  trans := by
    rintro u _ _ ⟨g, c, hc, rfl⟩ ⟨g', c', hc', rfl⟩
    exact ⟨g * g', c' * c, S.mul_mem hc' hc, by ext z <;> simp [move, mul_smul]⟩

/-- The maps in `A` up to the symmetries. -/
def MapModuli (S : Subgroup ℝˣ) (A : Set HalfMap) : Type :=
  Quotient ((⟨_, HalfMap.isMoved_equivalence S⟩ : Setoid HalfMap).comap ((↑) : A → HalfMap))

instance (S : Subgroup ℝˣ) (A : Set HalfMap) : TopologicalSpace (MapModuli S A) :=
  inferInstanceAs (TopologicalSpace (Quotient _))

/-- The class of a map. -/
def MapModuli.mk (S : Subgroup ℝˣ) {A : Set HalfMap} (u : A) : MapModuli S A :=
  Quotient.mk _ u

/-- The maps `u` and `v` are within `ε` of each other away from the real line and infinity. -/
def IsNearMap (ε : ℝ) (u v : HalfMap) : Prop :=
  ∀ z : ℍ, ‖(z : ℂ)‖ ≤ ε⁻¹ → ε ≤ z.im → ‖u z - v z‖ < ε

/-- The point `z` of the half plane is within `ε` of the point `x` of its boundary. -/
def IsNearBoundary (ε : ℝ) (z : ℍ) : OnePoint ℝ → Prop
  | none => ε⁻¹ < ‖(z : ℂ)‖
  | some x => ‖(z : ℂ) - x‖ < ε

/-- The map `u` is within `ε` of a building: up to a symmetry it is near the central map `D`, and
zoomed in near the boundary points `x i` it is up to a scaling near the maps `E i`, seen from which
`D` is near the boundary point `y i`.  The scalings are in `S` at the centre and in `S'`
elsewhere. -/
def IsNearBuilding (S S' : Set ℝˣ) {ι : Type*} (D : HalfMap) (E : ι → HalfMap)
    (x y : ι → OnePoint ℝ) (ε : ℝ) (u : HalfMap) : Prop :=
  ∃ (g : SL(2, ℝ)) (c : ℝˣ), c ∈ S ∧ IsNearMap ε (HalfMap.move g c u) D ∧
    ∀ i, ∃ (h : SL(2, ℝ)) (c' : ℝˣ), c' ∈ S' ∧ IsNearBoundary ε (h • I) (x i) ∧
      IsNearBoundary ε (h⁻¹ • I) (y i) ∧ IsNearMap ε (HalfMap.move (g * h) c' u) (E i)

/-- The classes of the maps within `ε` of a building. -/
def buildingNhd {S₀ : Subgroup ℝˣ} (S S' : Set ℝˣ) (A : Set HalfMap) {ι : Type*} (D : HalfMap)
    (E : ι → HalfMap) (x y : ι → OnePoint ℝ) (ε : ℝ) : Set (MapModuli S₀ A) :=
  MapModuli.mk S₀ '' {u | IsNearBuilding S S' D E x y ε u}

end KnotContact

end
