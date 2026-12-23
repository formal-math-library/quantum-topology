/-
The class of the all-x oriented resolution in Khovanov homology with its shifts.
-/
import Canon.Khovanov.CycleClass
import Canon.Lemmas.Khovanov.Transverse.RelabelClass

/-!
# The class of the oriented resolution in `H^{i,j}`

The oriented resolution with all labels `x` is a cycle of homological degree `0` and quantum
degree the writhe less the number of Seifert circles, and of no other bidegree.  A relabelling
that keeps the directions gives an isomorphism of Khovanov homology in each bidegree, computed on
cycles by carrying the enhanced states, with signs; it sends that class to plus or minus that of
the other diagram.

## Main results

* `KhovanovB.single_allX_mem_shiftedCycles`: the bidegree of the cycle.
* `KhovanovB.eq_of_single_allX_mem_shiftedCycles`: there is no other.
* `KhovanovB.exists_homologyEquiv_of_isIsoVia`: the isomorphism of a relabelling, on cycles.
* `KhovanovB.cycleClass_allX_of_isIsoVia`: the image of the class.
-/

namespace KhovanovB

open Diagram

universe u

variable {D D' : PD} {f : D.Crossing ≃ D'.Crossing} {r : D.Crossing → ZMod 4}

/-- The oriented resolution with all labels `x` is a cycle of homological degree `0` and quantum
degree the writhe less the number of Seifert circles. -/
theorem single_allX_mem_shiftedCycles (R : Type u) [CommRing R] (o : D.Orientation) :
    (Pi.single ⟨D.seifertResolution o, fun _ => true⟩ 1 : EnhancedState D → R) ∈
      shiftedCycles R D o 0 (D.writhe o - D.numCircles (D.seifertResolution o)) := by
  refine ⟨differential_single_allX_seifertResolution R D.isPlanar o,
    single_allX_mem_bracketPiece R o (zero_add _) ?_⟩
  rw [LinkPoly.writhe_eq_sub]
  ring

/-- Over a nontrivial ring this cycle has no other bidegree. -/
theorem eq_of_single_allX_mem_shiftedCycles {R : Type u} [CommRing R] [Nontrivial R]
    {o : D.Orientation} {i j : ℤ}
    (h : (Pi.single ⟨D.seifertResolution o, fun _ => true⟩ 1 : EnhancedState D → R) ∈
      shiftedCycles R D o i j) :
    i = 0 ∧ j = D.writhe o - D.numCircles (D.seifertResolution o) := by
  obtain ⟨h1, h2⟩ := h.2 ⟨D.seifertResolution o, fun _ => true⟩ (by simp)
  rw [height_allX_seifertResolution] at h1
  rw [qDegree_allX_seifertResolution] at h2
  rw [LinkPoly.writhe_eq_sub]
  exact ⟨by linarith, by linarith⟩

/-- Corresponding orientations of relabelled diagrams have equally many crossings of each
sign. -/
theorem card_filter_sign_of_isIsoVia (h : D.IsIsoVia D' f r) (o : D.Orientation)
    (o' : D'.Orientation) (ho : ∀ d, o'.out d = (h.mapOrientation o).out d) (ε : ℤ) :
    (Finset.univ.filter fun c => D'.sign o' c = ε).card =
      (Finset.univ.filter fun c => D.sign o c = ε).card := by
  have hs : ∀ c, D'.sign o' c = D'.sign (h.mapOrientation o) c := fun c => by
    simp only [PD.sign, ho]
  convert h.card_filter_sign o ε using 4
  rw [hs]

/-- The equivalence of a relabelling on a cycle: the class of `z'` goes to that of `z` when `z'`
is `z` carried along, with the signs of the order of the 1-smoothed crossings. -/
theorem bracketHomologyEquivOfIso_mk (R : Type u) [CommRing R] (h : D.IsIsoVia D' f r)
    (hD : D.IsPlanar) {i j i' j' : ℤ} (hi : i' = i) (hj : j' = j)
    (z' : ↥(LinearMap.ker (differential R D') ⊓ bracketPiece R D' i' j'))
    (z : ↥(LinearMap.ker (differential R D) ⊓ bracketPiece R D i j))
    (hz : ∀ S, z'.1 (EnhancedState.isoEquiv h S) =
      ((CubeRelabel.reorderSign f S.state : ℤ) : R) * z.1 S) :
    bracketHomologyEquivOfIso R h hD hi hj (Submodule.Quotient.mk z') = Submodule.Quotient.mk z := by
  refine congrArg Submodule.Quotient.mk (Subtype.ext (funext fun S => ?_))
  show z'.1 (EnhancedState.isoEquiv h S) * ((CubeRelabel.reorderSign f S.state : ℤ) : R) = z.1 S
  rw [hz]
  rcases neg_one_pow_eq_or ℤ (CubeRelabel.inversions f S.state) with hs | hs <;>
    simp [CubeRelabel.reorderSign, hs]

/-- **The isomorphism of a relabelling.**  A relabelling that keeps the directions gives, in each
bidegree, an isomorphism of Khovanov homology that sends the class of a cycle to the class of the
cycle carried along with the signs of the order of the 1-smoothed crossings. -/
theorem exists_homologyEquiv_of_isIsoVia (R : Type u) [CommRing R] (h : D.IsIsoVia D' f r)
    (o : D.Orientation) (o' : D'.Orientation) (ho : ∀ d, o'.out d = (h.mapOrientation o).out d)
    (i j : ℤ) :
    ∃ e : homology R D o i j ≃ₗ[R] homology R D' o' i j,
      ∀ (z : shiftedCycles R D o i j) (z' : shiftedCycles R D' o' i j),
        (∀ S, z'.1 (EnhancedState.isoEquiv h S) =
          ((CubeRelabel.reorderSign f S.state : ℤ) : R) * z.1 S) →
        e (cycleClass R D o i j z) = cycleClass R D' o' i j z' := by
  have hc := fun ε => congrArg (Nat.cast : ℕ → ℤ) (card_filter_sign_of_isIsoVia h o o' ho ε)
  let g : homology R D' o' i j ≃ₗ[R] homology R D o i j :=
    bracketHomologyEquivOfIso R h D.isPlanar (by simp [hc]) (by simp [hc])
  refine ⟨g.symm, fun z z' hz => ?_⟩
  rw [LinearEquiv.symm_apply_eq]
  exact (bracketHomologyEquivOfIso_mk R h D.isPlanar _ _ z' z hz).symm

/-- A map of homology that carries cycles along a relabelling sends the class of the oriented
resolution with all labels `x` to that of the other diagram, up to sign. -/
theorem cycleClass_allX_of_isIsoVia {R : Type u} [CommRing R] (h : D.IsIsoVia D' f r)
    (o : D.Orientation) (o' : D'.Orientation) (ho : ∀ d, o'.out d = (h.mapOrientation o).out d)
    {i j : ℤ} (e : homology R D o i j →ₗ[R] homology R D' o' i j)
    (he : ∀ (z : shiftedCycles R D o i j) (z' : shiftedCycles R D' o' i j),
      (∀ S, z'.1 (EnhancedState.isoEquiv h S) =
        ((CubeRelabel.reorderSign f S.state : ℤ) : R) * z.1 S) →
      e (cycleClass R D o i j z) = cycleClass R D' o' i j z')
    (z : shiftedCycles R D o i j) (hz : z.1 = Pi.single ⟨D.seifertResolution o, fun _ => true⟩ 1)
    (z' : shiftedCycles R D' o' i j)
    (hz' : z'.1 = Pi.single ⟨D'.seifertResolution o', fun _ => true⟩ 1) :
    e (cycleClass R D o i j z) = cycleClass R D' o' i j z' ∨
      e (cycleClass R D o i j z) = -cycleClass R D' o' i j z' := by
  set s : R := ((CubeRelabel.reorderSign f (D.seifertResolution o) : ℤ) : R)
  have he' := he z (s • z') fun S => by
    rw [Submodule.coe_smul, hz', hz, Pi.smul_apply, smul_eq_mul,
      ← isoEquiv_allX_seifertResolution h o o' ho]
    by_cases hS : S = ⟨D.seifertResolution o, fun _ => true⟩
    · subst hS
      simp [s]
    · rw [Pi.single_eq_of_ne hS,
        Pi.single_eq_of_ne fun h' => hS ((EnhancedState.isoEquiv h).injective h')]
      simp
  rw [he', map_smul]
  rcases neg_one_pow_eq_or ℤ (CubeRelabel.inversions f (D.seifertResolution o)) with hs | hs <;>
    simp [s, CubeRelabel.reorderSign, hs]

end KhovanovB
