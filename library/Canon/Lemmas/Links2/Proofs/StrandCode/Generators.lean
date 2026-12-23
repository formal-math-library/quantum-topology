/-
The circles and the generators of a strand code and of an annular diagram.
-/
import Canon.Lemmas.FloerLinks.GrigsbyNi.Seam.RayCode
import Canon.Published2.SuturedKhovanov.TangleGenerators

/-!
# The generators of a strand code are those of the annular diagram

A plane diagram whose meetings with a ray and whose crossings are numbered has a strand code `S`
(`IsCode`), and codes as a link diagram `D` (`Diagram.PD`, read off by `IsMarking`) and as a diagram
`A` on the annulus (`Diagram.AnnularPD`, whose path runs through the same meetings).  The circles
of the states, the generators, their annular degrees and the generators of top degree are the same.

## Main results

* `Published2.Links.StrandCode.exists_circleEquiv`: the circles of a state of `S` are the circles of
  the state of `D`, the circle through a point of the diagram being matched with the circle through
  the same point.
* `Published2.Links.StrandCode.exists_genEquiv`: the generators of `S` are the enhanced states of
  `D`, with the same states and the same labels.
* `Published2.Links.StrandCode.exists_topGenEquiv`: the annular degree of a generator of `S` is the
  annular grading of the enhanced state of `A`, and the generators of top degree of `S` are the
  generators of the sutured Khovanov complex read off `A`.
* `Published2.Links.StrandCode.exists_annular_topGenEquiv`: every strand code of a plane diagram has
  such a diagram on the annulus.
-/

open Diagram FloerLinks.GrigsbyNi.Seam Function KhovanovB KhovanovB.CircleWeight
open KhovanovB.CubeRelabel Published2.SuturedKhovanov

namespace Published2.Links.StrandCode

variable {k n m : ℕ} {P : PlaneDiagram k} {α : ℝ} {x : Fin n → Fin k × ℝ}
  {pt : Fin m → Bool → Fin k × ℝ} {S : StrandCode n m}

section Plane

variable {D : PD} {o : D.Orientation} {comp : D.Dart → Fin k} {par : D.Dart → ℝ}
  {loop : Fin D.loops → Fin k}

/-- **The circles of a strand code are the circles of the link diagram.**  Let `S` be the strand
code and `D` the code as a link diagram of one plane diagram.  With one numbering `π` of the
crossings, the circles of every state of `S` are matched with the circles of the same state of `D`:
if `a` is the arc of `D` at a node of `S`, then the circle of `S` through the node belongs to the
circle of `D` through `a`. -/
theorem exists_circleEquiv (h : IsRayData P α x pt) (hS : IsCode P x pt S)
    (hm : D.IsMarking o P comp par) (hl : Injective loop)
    (hfree : ∀ l t, P (loop l) t ∉ P.crossings)
    (hloop : ∀ i, (∀ t, P i t ∉ P.crossings) → ∃ l, loop l = i) :
    ∃ (π : Fin m ≃ D.Crossing) (e : ∀ s, S.Circle s ≃ D.Circle (relabelState π s)),
      ∀ s q a, IsArcAt D o P comp par loop (pos x pt q) a →
        e s (S.circ s q) = D.circleOf (relabelState π s) a := by
  obtain ⟨π, φ, hφ, harc, hker, -⟩ := hS.exists_arcMap h hm hl hfree hloop
  refine ⟨π, circleEquiv S.circ D.circleOf π φ S.circ_surjective D.circleOf_surjective hφ hker,
    fun s q a ha => ?_⟩
  rw [ha.unique hm hl hfree (harc q)]
  exact equivOfSurjective_apply _ _ _ _ _ q

/-- **The generators of a strand code are the enhanced states of the link diagram.**  Let `S` be the
strand code and `D` the code as a link diagram of one plane diagram.  With the numbering `π` of the
crossings and the matching `e` of the circles of `exists_circleEquiv`, a generator of `S` belongs to
the enhanced state of `D` with the same state and with the same label on every circle. -/
theorem exists_genEquiv (h : IsRayData P α x pt) (hS : IsCode P x pt S)
    (hm : D.IsMarking o P comp par) (hl : Injective loop)
    (hfree : ∀ l t, P (loop l) t ∉ P.crossings)
    (hloop : ∀ i, (∀ t, P i t ∉ P.crossings) → ∃ l, loop l = i) :
    ∃ (π : Fin m ≃ D.Crossing) (e : ∀ s, S.Circle s ≃ D.Circle (relabelState π s))
      (g : S.Gen ≃ EnhancedState D),
      (∀ s q a, IsArcAt D o P comp par loop (pos x pt q) a →
        e s (S.circ s q) = D.circleOf (relabelState π s) a) ∧
      ∀ y, g y = ⟨relabelState π y.1, fun C => y.2 ((e y.1).symm C)⟩ := by
  obtain ⟨π, e, he⟩ := exists_circleEquiv h hS hm hl hfree hloop
  exact ⟨π, e, (Equiv.sigmaCongr (relabelState π) fun s =>
    Equiv.arrowCongr (e s) (Equiv.refl Bool)).trans (EnhancedState.equivSigma D).symm, he,
    fun _ => rfl⟩

end Plane

section Annular

variable {A : AnnularPD} {o : A.toPD.Orientation} {comp : A.toPD.Dart → Fin k}
  {par : A.toPD.Dart → ℝ} {loop : Fin A.toPD.loops → Fin k}

/-- **The annular degree and the generators of top degree.**  Let `S` be the strand code and `A` the
code on the annulus of one plane diagram, with the same meetings with the ray.  Then the matching
`g` of the generators of `S` with the enhanced states of `A` (`exists_genEquiv`) carries the degree
of `S` to the annular grading, and so the generators of top degree of `S` to the generators of the
sutured Khovanov complex read off `A`. -/
theorem exists_topGenEquiv (h : IsRayData P α x pt) (hS : IsCode P x pt S)
    (hm : A.toPD.IsMarking o P comp par) (hl : Injective loop)
    (hfree : ∀ l t, P (loop l) t ∉ P.crossings)
    (hloop : ∀ i, (∀ t, P i t ∉ P.crossings) → ∃ l, loop l = i) (hn : A.gamma.length = n)
    (hmeet : ∀ j, IsArcAt A.toPD o P comp par loop (x (Fin.cast hn j))
      (A.toPD.sideEdge (A.gamma.get j))) :
    ∃ (π : Fin m ≃ A.toPD.Crossing) (e : ∀ s, S.Circle s ≃ A.toPD.Circle (relabelState π s))
      (g : S.Gen ≃ EnhancedState A.toPD) (t : S.TopGen ≃ tangleGenerators A),
      (∀ s q a, IsArcAt A.toPD o P comp par loop (pos x pt q) a →
        e s (S.circ s q) = A.toPD.circleOf (relabelState π s) a) ∧
      (∀ y, g y = ⟨relabelState π y.1, fun C => y.2 ((e y.1).symm C)⟩) ∧
      (∀ y, kDegree A (g y) = S.deg y) ∧ ∀ y, (t y : EnhancedState A.toPD) = g y.1 := by
  obtain ⟨π, e, g, he, hg⟩ := exists_genEquiv h hS hm hl hfree hloop
  have hweight : ∀ s C, circleWeight (A.toPD.circleOf _) A.arcSign (e s C) =
      circleWeight (S.circ s) StrandCode.weight C := fun s C => by
    rw [A.circleWeight_arcSign_eq_sum, S.circleWeight_eq_sum]
    refine Fintype.sum_equiv (finCongr hn) _ _ fun j => if_congr ?_ rfl rfl
    rw [← (e s).injective.eq_iff, he s (Sum.inl (finCongr hn j)) _ (hmeet j)]
    rfl
  have hdeg : ∀ y, kDegree A (g y) = S.deg y := fun y => by
    rw [← (isAnnularWeight_arcSign A).kDegree_eq, hg]
    symm
    refine Fintype.sum_equiv (e y.1) _ _ fun C => ?_
    rw [← hweight]
    exact congrArg (fun b => _ * labelSign b) (congrArg y.2 ((e y.1).symm_apply_apply C)).symm
  have htop : ∀ y, S.deg y = n ↔ g y ∈ tangleGenerators A := fun y => by
    rw [← hdeg, tangleGenerators, Set.mem_ofPred_eq, hn]
  exact ⟨π, e, g, g.subtypeEquiv htop, he, hg, hdeg, fun _ => rfl⟩

/-- **Every strand code of a plane diagram has a diagram on the annulus.**  For the strand code `S`
of a plane diagram there is a code `A` of this diagram on the annulus whose enhanced states are the
generators of `S`, with equal degrees, so that the generators of top degree of `S` are the
generators of the sutured Khovanov complex read off `A`. -/
theorem exists_annular_topGenEquiv (h : IsRayData P α x pt) (hS : IsCode P x pt S) :
    ∃ (A : AnnularPD) (o : A.toPD.Orientation) (g : S.Gen ≃ EnhancedState A.toPD)
      (t : S.TopGen ≃ tangleGenerators A), A.Presents o P ∧
      (∀ y, kDegree A (g y) = S.deg y) ∧ ∀ y, (t y : EnhancedState A.toPD) = g y.1 := by
  obtain ⟨A, o, comp, par, loop, hn, hA, hm, hl, hfree, hloop, hmeet⟩ := h.exists_annularPD
  obtain ⟨-, -, g, t, -, -, hdeg, ht⟩ := exists_topGenEquiv h hS hm hl hfree hloop hn hmeet
  exact ⟨A, o, g, t, hA, hdeg, ht⟩

end Annular

end Published2.Links.StrandCode
