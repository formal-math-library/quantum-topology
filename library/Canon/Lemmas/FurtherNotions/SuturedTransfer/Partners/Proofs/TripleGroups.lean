/-
Equal twisted groups of the two outer pairs of three families.
-/
import Canon.Lemmas.FurtherNotions.SuturedTransfer.Partners.Proofs.LowerRule

/-!
# Twisted groups of the outer pairs of a triple

Let the second and third of three families of circles be combinations of each other, with a cycle of
their pair near the complex structure.  If the hat maps of systems of the two outer pairs keep the
groups of two closed sets of generators, then these sets have the same twisted groups, for any
numbers on the circles of the first family.

## Main results

* `FurtherNotions.SuturedTransfer.hasTwistedGroups_iff_of_triple`: the equality.
-/

open scoped Manifold ContDiff ENNReal
open Set HeegaardFloer FloerAnalysis FarFloer.Based FarFloer.Sutured
open FarFloer.Signs (HasLoopsIn)

noncomputable section

namespace FurtherNotions.SuturedTransfer

variable {k : ℕ} {N : FarFloer.Based.MultiDiagram k} {Δ : MultiAnalyticData N} {i j l : Fin k}
  {hij : i ≠ j} {hjl : j ≠ l} {hil : i ≠ l} [Fact ((1 : ℝ≥0∞) ≤ 4)]

/-- **The outer pairs of a triple have the same twisted groups** on closed sets whose groups hat
maps keep at some pair of paths in any two generic sets. -/
theorem hasTwistedGroups_iff_of_triple (hadm : N.IsAdmissible)
    (hjoined : ∀ y y' : N.Generator j l,
      Nonempty (WhitneyClass (torus (range ∘ N.curve j)) (torus (range ∘ N.curve l))
        (y : SymmetricProductSpace N.Surface N.d) y'))
    {obc : Systems (Δ.pairData j l hjl)} {θ : N.Generator j l} (hθ : HasNearCycle Δ hjl obc θ)
    (hd : 2 ≤ N.d ∨ HasLoopsIn (torus (range ∘ N.curve j)) (torus (range ∘ N.curve l)) ∧
      HasLoopsIn (torus (range ∘ N.curve l)) (torus (range ∘ N.curve j)))
    (hspan : ∀ m, ∃ e : Fin N.d → ℤ, ∀ u : C(N.Surface, Circle),
      Circle.degree (u.comp ⟨N.curve l m, (N.curve_isSmoothEmbedding l m).isEmbedding.continuous⟩) =
        ∑ c, e c * Circle.degree
          (u.comp ⟨N.curve j c, (N.curve_isSmoothEmbedding j c).isEmbedding.continuous⟩))
    (hspan' : ∀ m, ∃ e : Fin N.d → ℤ, ∀ u : C(N.Surface, Circle),
      Circle.degree (u.comp ⟨N.curve j m, (N.curve_isSmoothEmbedding j m).isEmbedding.continuous⟩) =
        ∑ c, e c * Circle.degree
          (u.comp ⟨N.curve l c, (N.curve_isSmoothEmbedding l c).isEmbedding.continuous⟩))
    {S : Set (N.pair i j hij).Generator} {S' : Set (N.pair i l hil).Generator}
    (hS : IsClassClosed S) (hS' : IsClassClosed S')
    (hmap : ∀ (o : Systems (Δ.pairData i j hij)) (o' : Systems (Δ.pairData i l hil)),
      HasGenericHatMap Δ hij hjl hil o o' θ → ∀ Good Good',
        (Δ.pairData i l hil).HoldsForGenericPath Good →
        (Δ.pairData i j hij).HoldsForGenericPath Good' →
          ∃ J J', Good J ∧ Good' J' ∧ Nonempty (hatGroupOn o J' S ≃+ hatGroupOn o' J S'))
    {Λ : Type*} (n : Λ → Fin N.d → ℤ) (G : Λ → ModuleCat.{0} ℤ) :
    HasTwistedGroups (fun a => lowerRule (N.pair i j hij) (n a)) S G ↔
      HasTwistedGroups (fun a => lowerRule (N.pair i l hil) (n a)) S' G :=
  hasTwistedGroups_iff_of_maps (hjl := hjl) (θ := θ) hadm hS hS'
    (haveTripleSigns_lowerRule (N.isCurveFamily_curve i) (N.isCurveFamily_curve j)
      (N.isCurveFamily_curve l) (N.transverse i j hij) (N.transverse i l hil) n)
    (fun _ => isTotalOn_lowerRule _ _ _) (fun _ => isTotalOn_lowerRule _ _ _)
    (exists_third_haveTwistedMaps hadm hjoined hθ (hd.imp_right And.left) hspan)
    (exists_first_haveTwistedMaps hadm hjoined hθ (hd.imp_right And.right) hspan') hmap G

end FurtherNotions.SuturedTransfer

end
