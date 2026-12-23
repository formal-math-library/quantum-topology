import Canon.Lemmas.HigherFusion.Ribbon.Bundles.Fibred.Basic
import Canon.Lemmas.HigherFusion.Ribbon.Bundles.Transport

/-!
# Constructible bundles isomorphic to bundles in products with given fibres

Isomorphisms from the unzips of a constructible bundle to open parts of the products of given fibres
with the cubes carry the link maps over to these.

## Main definitions

* `HigherFusion.FibredBundle.transport`: the bundle in the products.
* `HigherFusion.FibredBundle.transportIso`: the isomorphism with it.
-/

open CategoryTheory Set

noncomputable section

namespace HigherFusion.FibredBundle

open ParameterSpace (cube)

variable {P : ParameterSpace} {n : ℕ} (X : ConstructibleBundle P n)
  {D : Fin (n + 1) → FramedFamily P} (hD : ∀ j, (D j).IsManifold univ)
  {U : ∀ j : Fin (n + 1), Set ((P.prod (cube j)).Points (D j).dim)}
  (hU : ∀ j, ∃ O, IsOpen O ∧ U j = O ∩ (D j).cubeSpace j)
  (hU' : ∀ (j : Fin (n + 1)) (x : (P.prod (cube j)).Points (D j).dim),
    (x.1, x.2.1) ∈ (D j).space → x.2 ∈ overStratum P j → x ∈ U j)
  (Φ : ∀ j, (X.unzip j).Iso ((D j).part (U j)) (overCube P j))

/-- The bundle with the given points of the products as unzips. -/
def transport : FibredBundle D where
  U := U
  link := X.transportLink Φ
  frame := X.transportFrame Φ
  exists_isOpen := hU
  generic := hU'
  isFramedMap _ j h := X.isFramedMap_transportLink Φ ((hD j).part (hU j)).subset h
  refl j _ hx := X.transportLink_refl Φ (fun j => (hD j).part (hU j))
    ⟨have ⟨_, _, h⟩ := hU j; (h.le hx).2.1, hx⟩
  trans _ _ k h h' _ hx := X.transportLink_trans Φ h h'
    ⟨have ⟨_, _, h⟩ := hU k; (h.le hx).2.1, hx⟩

/-- The isomorphism with the bundle with the given points of the products as unzips. -/
def transportIso (hD' : ∀ j, (D j).IsFibreBundle univ) :
    X ≅ (transport X hD hU hU' Φ).toConstructible hD hD' :=
  X.transportIso Φ _ _

end HigherFusion.FibredBundle

end
