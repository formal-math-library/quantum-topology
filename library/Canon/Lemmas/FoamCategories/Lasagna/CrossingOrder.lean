/-
Drawn links as links with a regular projection and an order of its double points.
-/
import Canon.Lemmas.FloerLinks.Picture.Existence
import Canon.Lemmas.FoamCategories.Lasagna.Placement
import Canon.Lemmas.FoamCategories.Lasagna.RenumberMap

/-!
# Drawn links and ordered crossings

The crossings of a drawn link lie over the double points of the projection of its link, one over
each, and their numbers put these points in an order.  Every link with a regular projection and
every order of its double points come from a drawn link, which is unique up to an isotopy of the
plane.  So a drawn link is a link with a regular projection and an order of its crossings.

## Main definitions and results

* `FoamCat.doublePoints L`: the double points of the vertical projection of the link `L`.
* `FoamCat.DrawnLink.crossingOrder`: the order of the double points given by a drawn link.
* `FoamCat.DrawnLink.exists_crossingOrder_eq`: every order of the double points of a regular
  projection is that of a drawn link.
* `FoamCat.DrawnLink.exists_planeIsotopy_of_crossingOrder_eq`: drawn links with one link and one
  order differ by an isotopy of the plane that keeps the numbers of the crossings.
-/

noncomputable section

namespace FoamCat

open GlFoam Set Placement
open scoped Manifold ContDiff

variable {n : ℕ}

/-- The double points of the vertical projection of a link: the points of the plane over which
two different points of the link lie. -/
def doublePoints (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n) :
    Set (ℝ × ℝ) :=
  {p | ∃ x ∈ L.carrier, ∃ y ∈ L.carrier, x ≠ y ∧ planeProj x = p ∧ planeProj y = p}

/-- A diagram with renumbered crossings is drawn on the same links. -/
theorem Draws.renumber {D : DrawnDiagram}
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    {h : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)} (hD : Draws D L h) (σ : Equiv.Perm (Fin D.numCrossings)) :
    Draws (FoamCat.renumber D σ) L h := by
  obtain ⟨h₁, h₂, comp, u, h₃, h₄, h₅, h₆⟩ := hD
  exact ⟨h₁, h₂, comp, u, h₃, h₄, h₅, fun c => h₆ (σ.symm c)⟩

/-- The crossings of a diagram stay apart when they are renumbered. -/
theorem CrossingsApart.renumber {D : DrawnDiagram} (hD : CrossingsApart D)
    (σ : Equiv.Perm (Fin D.numCrossings)) : CrossingsApart (FoamCat.renumber D σ) :=
  fun e e' he => (hD e e' he).imp (fun h c => h (σ.symm c)) fun h c => h (σ.symm c)

namespace DrawnLink

/-- **The order of the crossings of a drawn link.**  The crossing with the number `c` lies over a
double point of the projection of the link, and every double point has one crossing over it. -/
def crossingOrder (A : DrawnLink) : Fin A.diagram.numCrossings ≃ doublePoints A.link :=
  Equiv.ofBijective
    (fun c => ⟨A.chart (exists_crossPoint c).choose,
      isDouble_crossPoint A.draws (exists_crossPoint c).choose_spec.1⟩) <| by
    refine ⟨fun c d h => ?_, fun ⟨p, x, hx, y, hy, hxy, ex, ey⟩ => ?_⟩
    · have h' := A.chart.injective (congrArg Subtype.val h)
      exact crossPoint_injective (exists_crossPoint c).choose_spec.1
        (h' ▸ (exists_crossPoint d).choose_spec.1)
    · obtain ⟨c, hc⟩ := exists_crossPoint_of_double A.draws hx hy hxy (ex.trans ey.symm)
      refine ⟨c, Subtype.ext ?_⟩
      show A.chart (exists_crossPoint c).choose = p
      rw [crossPoint_unique (exists_crossPoint c).choose_spec.1 hc, Homeomorph.apply_symm_apply,
        ex]

/-- The double point with the number `c` is the place at which the segments of the crossing `c`
meet. -/
theorem crossingOrder_apply (A : DrawnLink) {c : Fin A.diagram.numCrossings} {p : ℝ × ℝ}
    (hp : IsCrossPoint A.diagram c p) : (A.crossingOrder c : ℝ × ℝ) = A.chart p :=
  congrArg A.chart (crossPoint_unique (exists_crossPoint c).choose_spec.1 hp)

/-- **Every link with a regular projection and an order of its double points is a drawn link.** -/
theorem exists_crossingOrder_eq
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    {P : Diagram.PlaneDiagram n} (hP : P.IsProjectionOf L) {N : ℕ} (q : Fin N ≃ doublePoints L) :
    ∃ (D : DrawnDiagram) (hu : D.IsUncoloured) (ha : CrossingsApart D) (h : (ℝ × ℝ) ≃ₜ (ℝ × ℝ))
      (hD : Draws D L h) (hN : D.numCrossings = N),
      ∀ c, crossingOrder ⟨D, hu, ha, n, L, h, hD⟩ c = q (c.cast hN) := by
  obtain ⟨D, h, hu, ha, hD⟩ := FloerLinks.Picture.exists_drawnLink_of_isProjectionOf hP
  let A : DrawnLink := ⟨D, hu, ha, n, L, h, hD⟩
  have hN : D.numCrossings = N := by
    simpa using Fintype.card_congr (A.crossingOrder.trans q.symm)
  subst hN
  let σ : Equiv.Perm (Fin D.numCrossings) := A.crossingOrder.trans q.symm
  refine ⟨FoamCat.renumber D σ, hu, ha.renumber σ, h, hD.renumber σ, rfl, fun c => ?_⟩
  obtain ⟨p, hp, -⟩ := exists_crossPoint (D := FoamCat.renumber D σ) c
  refine Subtype.ext ((crossingOrder_apply _ hp).trans ?_)
  refine (A.crossingOrder_apply (c := σ.symm c) hp).symm.trans (congrArg Subtype.val ?_)
  show A.crossingOrder (A.crossingOrder.symm (q c)) = q c
  exact A.crossingOrder.apply_symm_apply _

/-- **A drawn link is determined by its link and the order of the double points**, up to an
isotopy of the plane: it carries one diagram to the other and crossings to crossings with the same
numbers. -/
theorem exists_planeIsotopy_of_crossingOrder_eq
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    {D D' : DrawnDiagram} {hu : D.IsUncoloured} {hu' : D'.IsUncoloured} {ha : CrossingsApart D}
    {ha' : CrossingsApart D'} {h h' : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)} {hD : Draws D L h} {hD' : Draws D' L h'}
    (hN : D.numCrossings = D'.numCrossings)
    (H : ∀ c, crossingOrder ⟨D, hu, ha, n, L, h, hD⟩ c =
      crossingOrder ⟨D', hu', ha', n, L, h', hD'⟩ (c.cast hN)) :
    ∃ ψ : PlaneIsotopy, ψ.toFun 1 '' diagramSupport D = diagramSupport D' ∧
      ∀ c p, IsCrossPoint D c p → IsCrossPoint D' (c.cast hN) (ψ.toFun 1 p) := by
  obtain ⟨ψ, σ, hψ, hsupp, hσ⟩ := exists_renumbering hD hD'
  refine ⟨ψ, hsupp, fun c p hp => ?_⟩
  have h₁ := hσ c p hp
  have e := congrArg Subtype.val (H c)
  rw [crossingOrder_apply ⟨D, hu, ha, n, L, h, hD⟩ hp] at e
  have h₂ : σ c = c.cast hN := by
    refine (crossingOrder ⟨D', hu', ha', n, L, h', hD'⟩).injective (Subtype.ext ?_)
    rw [crossingOrder_apply ⟨D', hu', ha', n, L, h', hD'⟩ h₁]
    exact (hψ p).trans e
  exact h₂ ▸ h₁

end DrawnLink

end FoamCat

end
