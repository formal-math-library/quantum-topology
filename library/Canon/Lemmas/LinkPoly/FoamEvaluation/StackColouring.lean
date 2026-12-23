/-
Colourings of stacked foams.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.StackAssoc

/-!
# Colourings of a stack

Each segment of the middle web carries one side of the lower and one of the upper foam.  A
colouring of a stack is the same as a colouring of the lower and one of the upper foam that give
each segment of the middle web the same pigments.

* `GlFoam.FoamBetween.topSide`, `GlFoam.FoamBetween.bottomSide`: the sides on the two planes.
* `GlFoam.FoamBetween.topPigments`, `GlFoam.FoamBetween.bottomPigments`: the colouring of a
  bounding web induced by one of a foam.
* `GlFoam.FoamBetween.stackColouringEquiv`: colourings of a stack as pairs.
-/

namespace GlFoam

open Triangulation

namespace FoamBetween

variable {Γ₀ Γ₁ Γ₂ : PlaneWeb} {N : ℕ}

/-- The side of a foam over a segment of its top web. -/
noncomputable def topSide (F : FoamBetween Γ₀ Γ₁) (e : Fin Γ₁.numEdges) :
    Fin F.numTriangles × Fin 3 :=
  F.exists_topSide.choose e

/-- The side of a foam over a segment of its bottom web. -/
noncomputable def bottomSide (G : FoamBetween Γ₁ Γ₂) (e : Fin Γ₁.numEdges) :
    Fin G.numTriangles × Fin 3 :=
  (exists_bottomSide G).choose e

/-- The pigments that a colouring puts on the segments of the top web. -/
noncomputable def topPigments (F : FoamBetween Γ₀ Γ₁) (c : Colouring N F.toFoam)
    (e : Fin Γ₁.numEdges) : Finset (Fin N) :=
  c.pigments (F.topSide e).1

/-- The pigments that a colouring puts on the segments of the bottom web. -/
noncomputable def bottomPigments (G : FoamBetween Γ₁ Γ₂) (c : Colouring N G.toFoam)
    (e : Fin Γ₁.numEdges) : Finset (Fin N) :=
  c.pigments (G.bottomSide e).1

/-- The top side runs along its segment. -/
theorem topSide_spec (F : FoamBetween Γ₀ Γ₁) (e : Fin Γ₁.numEdges) :
    tail F.vertex (F.topSide e) = (Γ₁.tail e, 1) ∧ head F.vertex (F.topSide e) = (Γ₁.head e, 1) ∧
      F.thickness (F.toFoam.facet (F.topSide e).1) = Γ₁.thickness e :=
  F.exists_topSide.choose_spec.1 e

/-- The bottom side runs against its segment. -/
theorem bottomSide_spec (G : FoamBetween Γ₁ Γ₂) (e : Fin Γ₁.numEdges) :
    tail G.vertex (G.bottomSide e) = (Γ₁.head e, 0) ∧
      head G.vertex (G.bottomSide e) = (Γ₁.tail e, 0) ∧
      G.thickness (G.toFoam.facet (G.bottomSide e).1) = Γ₁.thickness e :=
  (exists_bottomSide G).choose_spec.1 e

/-- The pigments on the top web are as many as the thickness. -/
theorem card_topPigments (F : FoamBetween Γ₀ Γ₁) (c : Colouring N F.toFoam)
    (e : Fin Γ₁.numEdges) : (F.topPigments c e).card = Γ₁.thickness e :=
  (c.2.1 _).trans (F.topSide_spec e).2.2

variable (F : FoamBetween Γ₀ Γ₁) (G : FoamBetween Γ₁ Γ₂)

/-- The middle sides meet in the stack, and a lower and an upper side meet only so. -/
theorem edge_lowerSide_eq_upperSide_iff (u : Fin F.numTriangles × Fin 3)
    (w : Fin G.numTriangles × Fin 3) :
    edge (F.stackVertex G) (F.lowerSide G u) = edge (F.stackVertex G) (F.upperSide G w) ↔
      ∃ e, u = F.topSide e ∧ w = G.bottomSide e := by
  refine ⟨fun h => F.exists_segment_of_edge_eq G F.topSide_spec G.bottomSide_spec
    F.exists_topSide.choose_spec.2.1 (exists_bottomSide G).choose_spec.2.1 h, ?_⟩
  rintro ⟨e, rfl, rfl⟩
  simp [edge, (F.topSide_spec e).1, (F.topSide_spec e).2.1, (G.bottomSide_spec e).1,
    (G.bottomSide_spec e).2.1, Sym2.eq_swap, lowerHalf, upperHalf, tail_lowerSide, head_lowerSide,
    tail_upperSide, head_upperSide]

/-- The lower and the upper triangle over a segment of the middle web lie in one facet. -/
theorem regularAdj_middle (e : Fin Γ₁.numEdges) :
    RegularAdj (F.stackVertex G) (F.lowerSide G (F.topSide e)).1
      (F.upperSide G (G.bottomSide e)).1 := by
  refine ⟨fun h => ?_, (F.lowerSide G (F.topSide e)).2, (F.upperSide G (G.bottomSide e)).2,
    (F.edge_lowerSide_eq_upperSide_iff G _ _).2 ⟨e, rfl, rfl⟩, ?_⟩
  · have := congrArg Fin.val h
    simp only [Fin.val_castAdd, Fin.val_natAdd] at this
    omega
  · show Triangulation.IsRegular (F.stackVertex G) (F.lowerSide G (F.topSide e))
    have h := (F.sidesAlong_middle G F.topSide_spec G.bottomSide_spec
      F.exists_topSide.choose_spec.2.1 (exists_bottomSide G).choose_spec.2.1 e).1
    rw [Triangulation.IsRegular, h, Finset.card_pair (F.lowerSide_ne_upperSide G _ _)]

/-- The two restrictions of a colouring of a stack agree on the middle web. -/
theorem topPigments_lowerColouring (c : Colouring N (F.stack G).toFoam) :
    F.topPigments (F.lowerColouring G c) = G.bottomPigments (F.upperColouring G c) :=
  funext fun e => congrArg c.1 (Quot.sound (F.regularAdj_middle G e))

/-- The pigments of the triangles of two foams that agree on the middle web. -/
noncomputable def gluedPigments (c₁ : Colouring N F.toFoam) (c₂ : Colouring N G.toFoam) :
    Fin (F.numTriangles + G.numTriangles) → Finset (Fin N) :=
  Fin.append c₁.pigments c₂.pigments

/-- Glued pigments are constant on facets. -/
theorem gluedPigments_eq_of_regularAdj {c₁ : Colouring N F.toFoam} {c₂ : Colouring N G.toFoam}
    (h : F.topPigments c₁ = G.bottomPigments c₂) (t t' : Fin (F.numTriangles + G.numTriangles))
    (ha : RegularAdj (F.stackVertex G) t t') :
    F.gluedPigments G c₁ c₂ t = F.gluedPigments G c₁ c₂ t' := by
  obtain ⟨hne, k, k', he, hr⟩ := ha
  induction t using Fin.addCases with
  | left a =>
    induction t' using Fin.addCases with
    | left b =>
      simp only [gluedPigments, Fin.append_left]
      have hne' : a ≠ b := fun e => hne (congrArg _ e)
      have he' : edge F.vertex (b, k') = edge F.vertex (a, k) := by
        apply Sym2.map.injective lowerHalf_injective
        rw [← edge_lowerSide F G, ← edge_lowerSide F G]
        exact he.symm
      refine congrArg c₁.1 (Quot.sound ⟨hne', k, k', he'.symm, ?_⟩)
      rcases F.card_sidesAlong_lowerSide G (a, k) with hc | ⟨hb, -⟩
      · exact hc.symm.trans hr
      · exfalso
        have hsub : ({(a, k), (b, k')} : Finset (Fin F.numTriangles × Fin 3)) ⊆
            sidesAlong F.vertex (a, k) := by
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> simp [sidesAlong, he']
        have := Finset.card_le_card hsub
        rw [Finset.card_pair (fun e => hne' (congrArg Prod.fst e))] at this
        unfold IsBoundary at hb
        omega
    | right b =>
      simp only [gluedPigments, Fin.append_left, Fin.append_right]
      obtain ⟨e, hu, hw⟩ := (F.edge_lowerSide_eq_upperSide_iff G (a, k) (b, k')).1 he
      have := congrFun h e
      simpa [topPigments, bottomPigments, ← hu, ← hw] using this
  | right a =>
    induction t' using Fin.addCases with
    | left b =>
      simp only [gluedPigments, Fin.append_left, Fin.append_right]
      obtain ⟨e, hu, hw⟩ := (F.edge_lowerSide_eq_upperSide_iff G (b, k') (a, k)).1 he.symm
      have := (congrFun h e).symm
      simpa [topPigments, bottomPigments, ← hu, ← hw] using this
    | right b =>
      simp only [gluedPigments, Fin.append_right]
      have hne' : a ≠ b := fun e => hne (congrArg _ e)
      have he' : edge G.vertex (b, k') = edge G.vertex (a, k) := by
        apply Sym2.map.injective upperHalf_injective
        rw [← edge_upperSide F G, ← edge_upperSide F G]
        exact he.symm
      refine congrArg c₂.1 (Quot.sound ⟨hne', k, k', he'.symm, ?_⟩)
      rcases F.card_sidesAlong_upperSide G (a, k) with hc | ⟨hb, -⟩
      · exact hc.symm.trans hr
      · exfalso
        have hsub : ({(a, k), (b, k')} : Finset (Fin G.numTriangles × Fin 3)) ⊆
            sidesAlong G.vertex (a, k) := by
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> simp [sidesAlong, he']
        have := Finset.card_le_card hsub
        rw [Finset.card_pair (fun e => hne' (congrArg Prod.fst e))] at this
        unfold IsBoundary at hb
        omega

/-- Two colourings that agree on the middle web, glued to a colouring of the stack. -/
noncomputable def glueColouring (c₁ : Colouring N F.toFoam) (c₂ : Colouring N G.toFoam)
    (h : F.topPigments c₁ = G.bottomPigments c₂) : Colouring N (F.stack G).toFoam :=
  ⟨Quot.lift (F.gluedPigments G c₁ c₂) (F.gluedPigments_eq_of_regularAdj G h), fun f => by
    induction f using Quot.ind with
    | _ t =>
      show (F.gluedPigments G c₁ c₂ t).card = F.stackLabel G t
      induction t using Fin.addCases with
      | left a => simp only [gluedPigments, stackLabel, Fin.append_left]; exact c₁.2.1 _
      | right a => simp only [gluedPigments, stackLabel, Fin.append_right]; exact c₂.2.1 _,
    fun s hs => by
    show F.gluedPigments G c₁ c₂ (F.stackNext G s).1 ∪
      F.gluedPigments G c₁ c₂ (F.stackNext G (F.stackNext G s)).1 = F.gluedPigments G c₁ c₂ s.1
    rcases F.stackSide_cases G s with ⟨u, rfl⟩ | ⟨u, rfl⟩
    · rw [stackNext_lowerSide, stackNext_lowerSide]
      simp only [gluedPigments, Fin.append_left]
      exact c₁.2.2 u ((F.isThick_lowerSide G u).1 hs)
    · rw [stackNext_upperSide, stackNext_upperSide]
      simp only [gluedPigments, Fin.append_right]
      exact c₂.2.2 u ((F.isThick_upperSide G u).1 hs)⟩

/-- **Colourings of a stack** are the pairs of colourings of the two foams that agree on the middle
web. -/
noncomputable def stackColouringEquiv :
    Colouring N (F.stack G).toFoam ≃
      {p : Colouring N F.toFoam × Colouring N G.toFoam //
        F.topPigments p.1 = G.bottomPigments p.2} where
  toFun c := ⟨(F.lowerColouring G c, F.upperColouring G c), F.topPigments_lowerColouring G c⟩
  invFun p := F.glueColouring G p.1.1 p.1.2 p.2
  left_inv c := by
    refine Subtype.ext (funext fun f => ?_)
    induction f using Quot.ind with
    | _ t =>
      show F.gluedPigments G (F.lowerColouring G c) (F.upperColouring G c) t = c.1 (Quot.mk _ t)
      induction t using Fin.addCases with
      | left a => simp only [gluedPigments, Fin.append_left]; rfl
      | right a => simp only [gluedPigments, Fin.append_right]; rfl
  right_inv p := by
    obtain ⟨⟨c₁, c₂⟩, h⟩ := p
    refine Subtype.ext (Prod.ext (Subtype.ext (funext fun f => ?_))
      (Subtype.ext (funext fun f => ?_)))
    · induction f using Quot.ind with
      | _ t => exact Fin.append_left c₁.pigments c₂.pigments t
    · induction f using Quot.ind with
      | _ t => exact Fin.append_right c₁.pigments c₂.pigments t

/-- The pigments of the lower triangles of a stack. -/
theorem pigments_castAdd (c : Colouring N (F.stack G).toFoam) (t : Fin F.numTriangles) :
    c.pigments (Fin.castAdd G.numTriangles t) = (F.lowerColouring G c).pigments t :=
  rfl

/-- The pigments of the upper triangles of a stack. -/
theorem pigments_natAdd (c : Colouring N (F.stack G).toFoam) (t : Fin G.numTriangles) :
    c.pigments (Fin.natAdd F.numTriangles t) = (F.upperColouring G c).pigments t :=
  rfl

end FoamBetween

end GlFoam
