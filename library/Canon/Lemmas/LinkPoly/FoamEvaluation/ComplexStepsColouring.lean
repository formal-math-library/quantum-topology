/-
The colourings of membrane foams.
-/
import Canon.LinkPoly.FoamEvaluation.Membrane
import Canon.Lemmas.LinkPoly.FoamEvaluation.PolygonStepEdges
import Canon.Lemmas.LinkPoly.FoamEvaluation.PolygonStepPigments
import Canon.Lemmas.LinkPoly.FoamEvaluation.StackColouring

/-!
# The colourings of membrane foams

The pigments of a colouring of a membrane foam are constant on each fan and balance at the edges of
the middle plane, a membrane being the foam of a polygon step with four sides.

* `GlFoam.pigments_membraneFan`: the fans have one set of pigments each.
* `GlFoam.bottomPigments_membrane`, `GlFoam.topPigments_membrane`: the pigments on the two webs.
* `GlFoam.pigmentFlow_membrane`: the flows of the pigments in the two webs.
-/

namespace GlFoam

open Triangulation

variable {Γ Γ' : PlaneWeb} {P : Fin 4 → ℝ × ℝ} {N : ℕ} (h : IsSquareStep Γ Γ' P)

/-- The triangles of a fan lie in one facet, so they have the same pigments. -/
theorem pigments_membraneFan (c : Colouring N (membraneFoam h))
    (i : MembraneFanIndex Γ Γ') (j : Fin 4) :
    c.pigments (membraneFan Γ Γ' i j) = c.pigments (membraneFan Γ Γ' i 0) := by
  have key : ∀ j : Fin 4, c.pigments (membraneFan Γ Γ' i (j + 1)) =
      c.pigments (membraneFan Γ Γ' i j) := by
    intro j
    rcases membraneFan_edge_cases h (membraneFan Γ Γ' i j, 1) with ⟨s', hset, hne, -, -⟩ |
      ⟨i', j', e, -⟩
    · have hmem : (membraneFan Γ Γ' i (j + 1), (2 : Fin 3)) ∈
          sidesAlong (membraneVertex Γ Γ' P) (membraneFan Γ Γ' i j, 1) := by
        simp [sidesAlong, edge, tail, head, membraneVertex_membraneFan]
      refine c.pigments_eq_of_regular (s := (membraneFan Γ Γ' i j, 1))
        (s' := (membraneFan Γ Γ' i (j + 1), 2)) ?_ ?_
      · show (sidesAlong (membraneVertex Γ Γ' P) (membraneFan Γ Γ' i j, 1)).card = 2
        rw [hset, Finset.card_pair hne]
      · exact (Finset.mem_filter.1 hmem).2
    · exact absurd (congrArg Prod.snd e) (by simp)
  obtain rfl | rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
  · rfl
  · exact key 0
  · exact (key 1).trans (key 0)
  · exact ((key 2).trans (key 1)).trans (key 0)

/-- The membrane has one pigment. -/
theorem exists_membranePigment (c : Colouring N (membraneFoam h)) :
    ∃ p, c.pigments (membraneFan Γ Γ' (Sum.inr (Sum.inr ())) 0) = {p} :=
  Finset.card_eq_one.1 ((c.2.1 _).trans (membraneLabel_membraneFan _ _))

/-- The bottom web reads the pigments of the lower walls. -/
theorem bottomPigments_membrane (c : Colouring N (membraneFoam h)) (e : Fin Γ.numEdges) :
    (FoamBetween.membrane h).bottomPigments c e =
      c.pigments (membraneFan Γ Γ' (Sum.inl e) 0) := by
  set W := FoamBetween.membrane h
  have h₀ : tail W.vertex (rimSide Γ Γ' (Sum.inl e) 0) = (Γ.head e, 0) := by
    show tail (membraneVertex Γ Γ' P) _ = _
    simp [tail, membraneVertex_membraneFan, fanCorner]
  have h₁ : head W.vertex (rimSide Γ Γ' (Sum.inl e) 0) = (Γ.tail e, 0) := by
    show head (membraneVertex Γ Γ' P) _ = _
    simp [head, membraneVertex_membraneFan, fanCorner]
  obtain ⟨e', he'⟩ := (FoamBetween.exists_bottomSide W).choose_spec.2.1
    (rimSide Γ Γ' (Sum.inl e) 0) (congrArg Prod.snd h₀) (congrArg Prod.snd h₁)
  have hb : W.bottomSide e' = rimSide Γ Γ' (Sum.inl e) 0 := he'.symm
  obtain rfl : e' = e := Γ.eq_of_ends (by
    obtain ⟨b₀, b₁, -⟩ := W.bottomSide_spec e'
    rw [hb, h₀] at b₀
    rw [hb, h₁] at b₁
    rw [(Prod.mk.inj b₀).1, (Prod.mk.inj b₁).1])
  show c.pigments (W.bottomSide e').1 = _
  rw [hb]

/-- The top web reads the pigments of the upper walls. -/
theorem topPigments_membrane (c : Colouring N (membraneFoam h)) (e : Fin Γ'.numEdges) :
    (FoamBetween.membrane h).topPigments c e =
      c.pigments (membraneFan Γ Γ' (Sum.inr (Sum.inl e)) 0) := by
  set W := FoamBetween.membrane h
  have h₀ : tail W.vertex (rimSide Γ Γ' (Sum.inr (Sum.inl e)) 0) = (Γ'.tail e, 1) := by
    show tail (membraneVertex Γ Γ' P) _ = _
    simp [tail, membraneVertex_membraneFan, fanCorner]
  have h₁ : head W.vertex (rimSide Γ Γ' (Sum.inr (Sum.inl e)) 0) = (Γ'.head e, 1) := by
    show head (membraneVertex Γ Γ' P) _ = _
    simp [head, membraneVertex_membraneFan, fanCorner]
  obtain ⟨e', he'⟩ := W.exists_topSide.choose_spec.2.1
    (rimSide Γ Γ' (Sum.inr (Sum.inl e)) 0) (congrArg Prod.snd h₀) (congrArg Prod.snd h₁)
  have hb : W.topSide e' = rimSide Γ Γ' (Sum.inr (Sum.inl e)) 0 := he'.symm
  obtain rfl : e' = e := Γ'.eq_of_ends (by
    obtain ⟨b₀, b₁, -⟩ := W.topSide_spec e'
    rw [hb, h₀] at b₀
    rw [hb, h₁] at b₁
    rw [(Prod.mk.inj b₀).1, (Prod.mk.inj b₁).1])
  show c.pigments (W.topSide e').1 = _
  rw [hb]

open Classical in
/-- The two webs differ in the flow of a pigment by one unit round the quadrilateral if it is the
pigment of the membrane, and not at all otherwise. -/
theorem pigmentFlow_membrane (c : Colouring N (membraneFoam h)) (i : Fin N) (p q : ℝ × ℝ) :
    Γ'.pigmentFlow ((FoamBetween.membrane h).topPigments c) i p q =
      Γ.pigmentFlow ((FoamBetween.membrane h).bottomPigments c) i p q +
        (if i ∈ c.pigments (membraneFan Γ Γ' (Sum.inr (Sum.inr ())) 0) then 1 else 0) *
          (((Finset.univ.filter fun j => P j = p ∧ P (j + 1) = q).card : ℤ) -
            (Finset.univ.filter fun j => P j = q ∧ P (j + 1) = p).card) := by
  set γ := (FoamBetween.membrane h).bottomPigments c
  set γ' := (FoamBetween.membrane h).topPigments c
  set S := c.pigments (membraneFan Γ Γ' (Sum.inr (Sum.inr ())) 0)
  have hπ : polygonPigments γ γ' S 4 = c.pigments := by
    funext t
    obtain ⟨f, k, rfl⟩ := membraneFan_surjective t
    refine Eq.trans ?_ (pigments_membraneFan h c f k).symm
    rcases f with e | e | u
    · exact (polygonPigments_lower γ γ' S (e, k)).trans (bottomPigments_membrane h c e)
    · exact (polygonPigments_upper γ γ' S (e, k)).trans (topPigments_membrane h c e)
    · exact polygonPigments_membrane γ γ' S k
  have hstep : IsPigmentStep γ γ' S P := by
    refine isPigmentStep_of_balance γ γ' S h.isPolygonStep.toFlowStep.isFanTriangulation
      fun t a b h₀ h₁ j => ?_
    rw [hπ]
    refine c.pigmentBalance_eq_zero (F := membraneFoam h) (s := (t, 0)) (fun hb => ?_) j
    rcases membrane_boundary_mem_planes h (t, 0) hb with ⟨e, -⟩ | ⟨e, -⟩ <;>
      simp only [tail] at e <;>
      rw [show membraneVertex Γ Γ' P t 0 = (a, 1 / 2) from h₀] at e <;> norm_num at e
  rw [hstep i p q, polygonTurns, Finset.sum_sub_distrib, Finset.sum_boole, Finset.sum_boole]
  split_ifs <;> ring

end GlFoam
