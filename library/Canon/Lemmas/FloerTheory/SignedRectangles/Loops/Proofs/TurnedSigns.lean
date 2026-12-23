/-
Lemmas only: systems of orientations of the auxiliary quadruple with one turn.
-/
import Canon.Lemmas.FloerTheory.SignedRectangles.Loops.Proofs.AuxLensPaths
import Canon.Lemmas.FloerTheory.SignedRectangles.Loops.TurnedLenses
import Canon.Lemmas.FloerAnalysis.TRI.Proofs.GenericPaths

/-!
# One turn of the systems of the auxiliary quadruple

Near the complex structure the regular paths of the six pairs have units at all lenses for every
choice of systems of orientations, and one turn by the jumps at the loops makes the tops of the
three pairs of consecutive families cancel (Ozsváth and Szabó, *Holomorphic disks and topological
invariants for closed three-manifolds*, Section 9.1, with signs).

## Main definitions

* `FloerTheory.SignedRectangles.systemSigns`: the signs of discs of the systems.
* `FloerTheory.SignedRectangles.IsTurn`: signs of bands and families that make them a tree of lens
  paths.

## Main results

* `FloerTheory.SignedRectangles.exists_nhds_turn`: such signs exist near the complex structure.
-/

open Set Filter Topology Function Manifold Manifold3 HeegaardFloer HeegaardFloer.CurveFamily
  FloerAnalysis FloerAnalysis.Surgery FloerAnalysis.Isotopy FloerAnalysis.Surgery.TriangleFrame
open FloerAnalysis.Degeneration (Gen Disc)
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace FloerTheory.SignedRectangles

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {t : ℕ} (F : TriangleFrame S t) {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1) (hε8 : ε < 1 / 8)
  (hr : ε ≤ F.radius) (hS : _root_.Surface.IsOfType S (t + 1) 0 0)
  (hconn : ∀ i, i ≠ 0 → IsPreconnected (circleSet (F.families hε hε' i))ᶜ)
  {Δ : MultiAnalyticData (F.auxQuadruple hε hε' hε8 hr hS hconn)}
  (os : ∀ (a b : Fin 4) (h : a < b), CoherentOrientation {P | (Δ.pairData a b h.ne).IsPath P}
    (torus (range ∘ (F.auxQuadruple hε hε' hε8 hr hS hconn).curve a))
    (torus (range ∘ (F.auxQuadruple hε hε' hε8 hr hS hconn).curve b)))
  (J : Fin 4 → Fin 4 →
    EndomorphismPath 𝓘(ℝ, Fin (t + 1) → ℂ) (SymmetricProductSpace S (t + 1)))

/-- The signs of the discs of the systems of the six pairs. -/
def systemSigns (a b : Fin 4) (x y : Gen (F.auxFamilies hε hε' a) (F.auxFamilies hε hε' b))
    (d : Disc (F.auxFamilies hε hε' a) (F.auxFamilies hε hε' b) (J a b) x y) : ℤ :=
  if h : a < b then (os a b h).diskSign (x := x) (y := y) (J a b) d.1.1 d.2.1 else 0

variable (u : Fin t → Fin 4 → ℤˣ)

/-- With the turn the six pairs have units at all lenses and the tops of the three pairs of
consecutive families cancel. -/
structure IsTurn : Prop where
  /-- Units at the lenses. -/
  lens : ∀ a b (h : a < b), IsUnitLensPath F hε hε' hε8 hr hS hconn (0 : ℤ) a b h.ne
    (turnedDiscs F hε hε' u (systemSigns F hε hε' hε8 hr hS hconn os J a b))
  /-- Tops that cancel. -/
  tree : ∀ a b (h : a < b), a.1 + 1 = b.1 →
    IsSignedLensPath F hε hε' hε8 hr hS hconn (0 : ℤ) a b h.ne
      (turnedDiscs F hε hε' u (systemSigns F hε hε' hε8 hr hS hconn os J a b))

omit J u in
/-- **One turn near the complex structure** for every choice of regular paths and systems. -/
theorem exists_nhds_turn [Fact (1 ≤ (3 : ℝ≥0∞))] (hε20 : ε < 1 / 20)
    (Δ : MultiAnalyticData (F.auxQuadruple hε hε' hε8 hr hS hconn)) :
    ∃ O ∈ 𝓝 (complexStructurePath (d := t + 1) (SymmetricProductSpace S (t + 1))),
      ∀ J : Fin 4 → Fin 4 →
          EndomorphismPath 𝓘(ℝ, Fin (t + 1) → ℂ) (SymmetricProductSpace S (t + 1)),
        (∀ a b (h : a < b), J a b ∈ O ∧ Δ.IsRegularPath 3 a b h.ne (J a b)) →
        ∀ os : ∀ (a b : Fin 4) (h : a < b),
          CoherentOrientation {P | (Δ.pairData a b h.ne).IsPath P}
            (torus (range ∘ (F.auxQuadruple hε hε' hε8 hr hS hconn).curve a))
            (torus (range ∘ (F.auxQuadruple hε hε' hε8 hr hS hconn).curve b)),
        ∃ u, IsTurn F hε hε' hε8 hr hS hconn os J u := by
  choose O hO hOP using fun e : {p : Fin 4 × Fin 4 // p.1 < p.2} =>
    mem_nhdsWithin_iff_exists_mem_nhds_inter.1
      (eventually_isUnitLensPath F hε hε' hε20 hr hS hconn Δ e.2 ℤ)
  refine ⟨⋂ e, O e, Filter.iInter_mem.2 hO, fun J hJ os => ?_⟩
  have hunit : ∀ a b (h : a < b), IsUnitLensPath F hε hε' hε8 hr hS hconn (0 : ℤ) a b h.ne
      (systemSigns F hε hε' hε8 hr hS hconn os J a b) := fun a b h => by
    obtain ⟨hmem, hreg⟩ := hJ a b h
    have hmin : ((F.auxQuadruple hε hε' hε8 hr hS hconn).pair a b h.ne).IsMinusRegular 3
        (J a b) := fun x y φ w hw hne => by
      obtain ⟨z, hz⟩ := hne
      obtain ⟨-, hW, -, hhol⟩ := id hw
      exact hreg.regular hreg.path x y w ⟨hW, hhol⟩
        ⟨z, ⟨-Complex.I, by simp⟩, fun e => hz (e.trans (hW.1 _ rfl))⟩
    have key := hOP ⟨(a, b), h⟩ ⟨mem_iInter.1 hmem _, hreg.path⟩ hmin (os a b h)
    rwa [show systemSigns F hε hε' hε8 hr hS hconn os J a b = fun x y d =>
      (os a b h).diskSign (x := x) (y := y) (J a b) d.1.1 d.2.1 from
        funext fun x => funext fun y => funext fun d => dif_pos h]
  obtain ⟨u, hu⟩ := exists_turn_isSignedLensPath F hε hε' hε8 hr hε20
    (systemSigns F hε hε' hε8 hr hS hconn os J) fun a b h _ => hunit a b h
  exact ⟨u, fun a b h => (hunit a b h).turn F hε hε' hε8 hr u, hu⟩

end FloerTheory.SignedRectangles

end
