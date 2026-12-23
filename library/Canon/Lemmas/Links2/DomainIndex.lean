/-
The regions and the generators of the sphere with two circles and two basepoints.
-/
import Canon.Lemmas.HeegaardFloer.SmallDiagrams
import Canon.Topology.ThreeManifold.HeegaardFloer.AdmissibleDiagram
import Canon.Topology.ThreeManifold.HeegaardFloer.EmptyPolygon
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Ring

/-!
# The sphere with two circles, for the tests of the index of a domain

Two circles on the sphere that meet in the points `p` and `q` cut it into four bigons.

## Main results

* `Published2.DomainIndex.sphereGenerator a`: the generator at the point `a`.
* `Published2.DomainIndex.card_boundaryCycles_sphere`, `card_corner_sphere`: a region has one
  boundary cycle and two corners.
* `Published2.DomainIndex.sum_measure_sphere`: sums over the regions.
* `Published2.DomainIndex.mem_domainsZero_sphere`: the domains that avoid the basepoints.
-/

namespace Published2.DomainIndex

open PointedHeegaardDiagram PointedHeegaardDiagram.Examples

/-- The generator of the sphere diagram at the point `a`. -/
def sphereGenerator (a : Pt) : genusZeroTwoPoints.Generator where
  points := {a}
  card_points := rfl
  alpha_mem _ := ⟨a, Finset.mem_singleton_self a, Subsingleton.elim (α := Fin 1) _ _⟩
  beta_mem _ := ⟨a, Finset.mem_singleton_self a, Subsingleton.elim (α := Fin 1) _ _⟩

/-- The turn on the darts of a region of the sphere is decidable. -/
local instance (R : genusZeroTwoPoints.Region) :
    DecidableRel (genusZeroTwoPoints.boundaryTurn R) :=
  fun d d' => by unfold boundaryTurn; infer_instance

/-- Every region of the sphere diagram has one boundary cycle. -/
theorem card_boundaryCycles_sphere (R : genusZeroTwoPoints.Region) :
    Nat.card (genusZeroTwoPoints.boundaryCycles R) = 1 :=
  (natCard_quot (genusZeroTwoPoints.boundaryTurn R) 3 (by revert R; decide +kernel)).trans
    (by revert R; decide +kernel)

/-- Every region of the sphere diagram has two corners. -/
theorem card_corner_sphere (R : genusZeroTwoPoints.Region) :
    Nat.card {c : genusZeroTwoPoints.Point × Bool × Bool //
      genusZeroTwoPoints.corner c.1 c.2.1 c.2.2 = R} = 2 := by
  rw [Nat.card_eq_fintype_card]
  revert R
  decide +kernel

/-- The sum over the regions of the sphere of their coefficients times `c` less the number of their
boundary cycles and less the `k`-th part of the number of their corners. -/
theorem sum_measure_sphere (φ : Bool × Bool → ℤ) (c k : ℚ) :
    ∑ R : genusZeroTwoPoints.Region, (φ R : ℚ) *
        (c - Nat.card (genusZeroTwoPoints.boundaryCycles R) -
          Nat.card {c : genusZeroTwoPoints.Point × Bool × Bool //
            genusZeroTwoPoints.corner c.1 c.2.1 c.2.2 = R} / k) =
      (φ (true, true) + φ (true, false) + φ (false, true) + φ (false, false)) *
        (c - 1 - 2 / k) := by
  have h : ∀ R : genusZeroTwoPoints.Region, (φ R : ℚ) *
      (c - Nat.card (genusZeroTwoPoints.boundaryCycles R) -
        Nat.card {c : genusZeroTwoPoints.Point × Bool × Bool //
          genusZeroTwoPoints.corner c.1 c.2.1 c.2.2 = R} / k) = φ R * (c - 1 - 2 / k) := fun R => by
    rw [card_boundaryCycles_sphere, card_corner_sphere, Nat.cast_one, Nat.cast_two]
  rw [Finset.sum_congr rfl fun R _ => h R, Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_bool,
    Fintype.sum_bool]
  ring

/-- The domains from `a` to `b` on the sphere that avoid the basepoints, for `a ≠ b`. -/
theorem mem_domainsZero_sphere (a b : Pt) (h : a ≠ b) (φ : Bool × Bool → ℤ) :
    φ ∈ genusZeroTwoPoints.domainsZero (sphereGenerator a) (sphereGenerator b) ↔
      φ (true, true) = 0 ∧ φ (false, false) = 0 ∧
        φ (true, false) + φ (false, true) = if a = .q then 1 else -1 := by
  have key : ∀ c, genusZeroTwoPoints.alphaBoundary φ c =
      (φ (true, true) - φ (false, true)) * ((if Pt.q = c then 1 else 0) - if Pt.p = c then 1 else 0) +
        (φ (true, false) - φ (false, false)) *
          ((if Pt.p = c then 1 else 0) - if Pt.q = c then 1 else 0) := fun c =>
    Finset.sum_pair (by decide)
  have hb : (∀ i, φ (genusZeroTwoPoints.basepoint i) = 0) ↔
      φ (true, true) = 0 ∧ φ (false, false) = 0 :=
    ⟨fun h => ⟨h (0 : Fin 2), h (1 : Fin 2)⟩, fun h => Fin.forall_fin_two.2 h⟩
  have hd : φ ∈ genusZeroTwoPoints.domains (sphereGenerator a) (sphereGenerator b) ↔
      ∀ c, genusZeroTwoPoints.alphaBoundary φ c =
        (sphereGenerator b).chain c - (sphereGenerator a).chain c := funext_iff
  have hp : ∀ c d, (sphereGenerator c).chain d = if d = c then 1 else 0 := fun c d => by
    cases c <;> cases d <;> rfl
  rw [← and_assoc, ← hb]
  refine Iff.trans and_comm (and_congr_right fun h0 => ?_)
  obtain ⟨h1, h2⟩ := hb.1 h0
  rw [hd]
  simp only [key, hp, h1, h2]
  constructor
  · intro h'
    have := h' .q
    cases a <;> cases b <;> simp_all <;> omega
  · intro h' c
    cases a <;> cases b <;> cases c <;> simp_all <;> omega

end Published2.DomainIndex
