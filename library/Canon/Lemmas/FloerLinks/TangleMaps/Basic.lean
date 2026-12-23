/-
Chain maps made of pieces in a disc, natural in what lies outside.
-/
import Canon.Lemmas.FloerLinks.FoamKom
import Canon.Lemmas.FloerLinks.Monochrome.Cycle
import Canon.Lemmas.FloerLinks.RootValue.Values

/-!
# Tangle maps

A chain map over a disc is a tangle map when it is made of pieces in the disc and the same pieces
make a chain map between any two diagrams that are the two given tangles inside and agree outside.
The map of a Reidemeister move is one.  A pair of tangles is rigid when two tangle maps of one
degree between its completions with one power of the value of a sphere as root value are homotopic.

The root value of a map is the coefficient of the monochrome cycle after it, in the factors of the
two diagrams.  A death changes root values of other cycles by no common factor, and a birth does
not send the monochrome cycle to a multiple of one; a map is balanced when it does both as the
power says, and a balanced map composed with a root normal one is root normal.

## Main definitions

* `FloerLinks.TangleMaps.IsTangleTerms`: pieces that give chain maps whatever lies outside.
* `FloerLinks.TangleMaps.IsTangleMap`: tangle maps.
* `FloerLinks.TangleMaps.IsRootNormal`: the root value is one power of a sphere's.
* `FloerLinks.TangleMaps.IsRootBalanced`: the monochrome functional and cycle are carried by it.
* `FloerLinks.TangleMaps.IsRigid`: tangle maps of a pair of tangles are told by the root value.

## Main results

* `FloerLinks.TangleMaps.IsTangleMap.exists_of_isReidemeisterMap`: moves give tangle maps.
* `FloerLinks.TangleMaps.IsTangleMap.of_sameInside`: pieces may change their outside.
-/

noncomputable section

open GlFoam FoamCat

namespace FloerLinks.TangleMaps

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

variable {N : ℕ} {D D' E E' : DrawnDiagram} {d : ℤ} {U : Set (ℝ × ℝ)} {m m' : ℕ}

/-- The pieces make a chain map of degree `d` between all diagrams that agree outside the disc and
are the tangles of `D` and `D'` inside. -/
def IsTangleTerms (D D' : DrawnDiagram) (U : Set (ℝ × ℝ)) (m : ℕ)
    (tf : (ℕ → ℕ) → (ℕ → ℕ) → List (LocalTerm N)) (d : ℤ) : Prop :=
  ∀ (E E' : DrawnDiagram) (m' : ℕ), AgreeOutside E E' U m' → SameInside D E U m m' →
    SameInside D' E' U m m' → ∃ f : GradedChainMap N E E' d, IsLocalMapWith U m' tf f

/-- The chain map is made of pieces in the disc that make chain maps whatever lies outside. -/
def IsTangleMap (U : Set (ℝ × ℝ)) (m : ℕ) (f : GradedChainMap N D D' d) : Prop :=
  AgreeOutside D D' U m ∧ ∃ tf : (ℕ → ℕ) → (ℕ → ℕ) → List (LocalTerm N),
    IsLocalMapWith U m tf f ∧ IsTangleTerms D D' U m tf d

/-- The `p`-th power of the value of a sphere, in the factors of the oriented resolutions. -/
def rootFactor (p : ℤ) (D D' : DrawnDiagram) (a : Fin N) : RatFunInt N :=
  RootValue.sphereRoot a ^ p * RootValue.rootGauge (D'.resolution (RootValue.orientedState D')) a *
    (RootValue.rootGauge (D.resolution (RootValue.orientedState D)) a)⁻¹

/-- At every pigment the coefficient of the monochrome cycle after the map is the `p`-th power of
the value of a sphere, in the factors of the diagrams. -/
def IsRootNormal (p : ℤ) (f : GradedChainMap N D D' d) : Prop :=
  ∀ (hD : D.IsUncoloured) (a : Fin N),
    Monochrome.monochromeValue hD a (f.toFun 0) = rootFactor p D D' a

/-- At every pigment the map carries the monochrome functional and the monochrome cycle with the
`p`-th power of the value of a sphere, in the factors of the diagrams. -/
def IsRootBalanced (p : ℤ) (f : GradedChainMap N D D' d) : Prop :=
  ∀ (hD : D.IsUncoloured) (hD' : D'.IsUncoloured) (a : Fin N),
    Monochrome.CarriesFunctional (Monochrome.monochromeFunctional D a)
        (Monochrome.monochromeFunctional D' a) (f.toFun 0) (rootFactor p D D' a) ∧
      Monochrome.CarriesVector (Monochrome.monochromeCycle hD a)
        (Monochrome.monochromeCycle hD' a) (f.toFun 0) (rootFactor p D D' a)

/-- Tangle maps of degree `d` between completions of the two tangles whose root values are one
power of the value of a sphere are homotopic. -/
def IsRigid (N : ℕ) (D D' : DrawnDiagram) (U : Set (ℝ × ℝ)) (m : ℕ) (d : ℤ) : Prop :=
  ∀ (E E' : DrawnDiagram) (m' : ℕ), AgreeOutside E E' U m' → SameInside D E U m m' →
    SameInside D' E' U m m' → ∀ (p : ℤ) (f g : GradedChainMap N E E' d), IsTangleMap U m' f →
      IsTangleMap U m' g → IsRootNormal p f → IsRootNormal p g → FoamKom.IsHomotopic f g

/-- Being one tangle inside is transitive. -/
theorem sameInside_trans {F : DrawnDiagram} {n : ℕ}
    (h : SameInside D E U m m') (h' : SameInside E F U m' n) : SameInside D F U m n := by
  obtain ⟨hs, hn, hc⟩ := h
  obtain ⟨hs', hn', hc'⟩ := h'
  refine ⟨hs.trans hs', by omega, fun c c'' hmc e => ?_⟩
  have hc₁ : (c : ℕ) + m' < E.numCrossings + m := by have := c.2; omega
  obtain ⟨h₁, h₂, h₃, h₄⟩ := hc c ⟨(c : ℕ) + m' - m, by omega⟩ hmc (by simp; omega)
  obtain ⟨k₁, k₂, k₃, k₄⟩ := hc' ⟨(c : ℕ) + m' - m, by omega⟩ c'' (by simp; omega) (by simp; omega)
  exact ⟨h₁.trans k₁, h₂.trans k₂, h₃.trans k₃, h₄.trans k₄⟩

/-- Pieces that make chain maps whatever lies outside make a tangle map in each completion. -/
theorem IsTangleMap.of_sameInside {tf : (ℕ → ℕ) → (ℕ → ℕ) → List (LocalTerm N)}
    (hA : AgreeOutside E E' U m') (hs : SameInside D E U m m') (hs' : SameInside D' E' U m m')
    (ht : IsTangleTerms D D' U m tf d) {f : GradedChainMap N E E' d}
    (hf : IsLocalMapWith U m' tf f) : IsTangleMap U m' f :=
  ⟨hA, tf, hf, fun F F' n hA' hF hF' => ht F F' n hA'
    (sameInside_trans hs hF) (sameInside_trans hs' hF')⟩

/-- The map of a Reidemeister move is a tangle map. -/
theorem IsTangleMap.exists_of_isReidemeisterMap {f : GradedChainMap N D D' 0}
    (h : IsReidemeisterMap U f) : ∃ m, IsTangleMap U m f := by
  obtain ⟨m, tf, tg, hA, hf, ht, -⟩ := h
  exact ⟨m, hA, tf, hf, fun E E' m' hA' hs hs' =>
    let ⟨F, _, hF, _⟩ := ht E E' m' hA' hs hs'
    ⟨F, hF⟩⟩

end FloerLinks.TangleMaps

end
