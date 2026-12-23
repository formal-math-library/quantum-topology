/-
Colourings of stacked slab foams.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.SlabFoamStack
import Canon.Lemmas.LinkPoly.FoamEvaluation.StackSurfaces

/-!
# Colourings of stacked slab foams

A colouring of a stack of slab foams is a pair of colourings of the two that give each segment of
the common web the same pigments.  Its numerator is the product of theirs, and the Euler
characteristic of a surface that it cuts out is the sum of theirs less that of the common
segments.

* `GlFoam.SlabFoam.stackColouringEquiv`: colourings of a stack as pairs.
* `GlFoam.SlabFoam.numerator_stack`: the numerator.
* `GlFoam.SlabFoam.eulerChar_stack`: the additivity.
-/

namespace GlFoam

open Triangulation

namespace SlabFoam

variable {Γ₀ Γ₁ Γ₂ : PlaneWeb} {N : ℕ}

section

/-- The side of a foam over a segment of its top web. -/
noncomputable def topSide (F : SlabFoam Γ₀ Γ₁) (e : Fin Γ₁.numEdges) :
    Fin F.numTriangles × Fin 3 :=
  F.exists_topSide.choose e

/-- The side of a foam over a segment of its bottom web. -/
noncomputable def bottomSide (G : SlabFoam Γ₁ Γ₂) (e : Fin Γ₁.numEdges) :
    Fin G.numTriangles × Fin 3 :=
  (exists_bottomSide G).choose e

/-- The pigments that a colouring puts on the segments of the top web. -/
noncomputable def topPigments (F : SlabFoam Γ₀ Γ₁) (c : Colouring N F.toFoam)
    (e : Fin Γ₁.numEdges) : Finset (Fin N) :=
  c.pigments (F.topSide e).1

/-- The pigments that a colouring puts on the segments of the bottom web. -/
noncomputable def bottomPigments (G : SlabFoam Γ₁ Γ₂) (c : Colouring N G.toFoam)
    (e : Fin Γ₁.numEdges) : Finset (Fin N) :=
  c.pigments (G.bottomSide e).1

/-- The top side runs along its segment. -/
theorem topSide_spec (F : SlabFoam Γ₀ Γ₁) (e : Fin Γ₁.numEdges) :
    tail F.vertex (F.topSide e) = (Γ₁.tail e, 1) ∧ head F.vertex (F.topSide e) = (Γ₁.head e, 1) ∧
      F.thickness (F.toFoam.facet (F.topSide e).1) = Γ₁.thickness e :=
  F.exists_topSide.choose_spec.1 e

/-- The bottom side runs against its segment. -/
theorem bottomSide_spec (G : SlabFoam Γ₁ Γ₂) (e : Fin Γ₁.numEdges) :
    tail G.vertex (G.bottomSide e) = (Γ₁.head e, 0) ∧
      head G.vertex (G.bottomSide e) = (Γ₁.tail e, 0) ∧
      G.thickness (G.toFoam.facet (G.bottomSide e).1) = Γ₁.thickness e :=
  (exists_bottomSide G).choose_spec.1 e

variable (F : SlabFoam Γ₀ Γ₁) (G : SlabFoam Γ₁ Γ₂)

/-- A colouring of a stack restricted to the lower foam. -/
noncomputable def lowerColouring (c : Colouring N (F.stack G).toFoam) :
    Colouring N F.toFoam :=
  ⟨fun f => c.1 (F.lowerPart G f),
    fun f => (c.2.1 _).trans (F.stackThickness_lowerPart G f).symm, fun s hs => by
    have h := c.2.2 (F.lowerSide G s) ((F.isThick_lowerSide G s).2 hs)
    simp only [show (F.stack G).prev = F.stackNext G from rfl, stackNext_lowerSide] at h
    exact h⟩

/-- A colouring of a stack restricted to the upper foam. -/
noncomputable def upperColouring (c : Colouring N (F.stack G).toFoam) :
    Colouring N G.toFoam :=
  ⟨fun f => c.1 (F.upperPart G f),
    fun f => (c.2.1 _).trans (F.stackThickness_upperPart G f).symm, fun s hs => by
    have h := c.2.2 (F.upperSide G s) ((F.isThick_upperSide G s).2 hs)
    simp only [show (F.stack G).prev = F.stackNext G from rfl, stackNext_upperSide] at h
    exact h⟩

/-- The numerator of a stack is the product of the numerators of the two foams. -/
theorem numerator_stack (c : Colouring N (F.stack G).toFoam) :
    (F.stack G).numerator c =
      F.numerator (F.lowerColouring G c) * G.numerator (F.upperColouring G c) := by
  classical
  let _ : Fintype (Facet (F.stackVertex G)) := Fintype.ofFinite _
  let _ : Fintype (Facet F.vertex) := Fintype.ofFinite _
  let _ : Fintype (Facet G.vertex) := Fintype.ofFinite _
  show ∏ f : Facet (F.stackVertex G),
      MvPolynomial.rename ((c.1 f).orderEmbOfFin (c.2.1 f)) (F.stackDecoration G f).1 =
    (∏ g : Facet F.vertex, MvPolynomial.rename (((F.lowerColouring G c).1 g).orderEmbOfFin
        ((F.lowerColouring G c).2.1 g)) (F.decoration g).1) *
      ∏ g : Facet G.vertex, MvPolynomial.rename (((F.upperColouring G c).1 g).orderEmbOfFin
        ((F.upperColouring G c).2.1 g)) (G.decoration g).1
  rw [← Finset.prod_fiberwise Finset.univ (F.lowerPart G),
    ← Finset.prod_fiberwise Finset.univ (F.upperPart G), ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun f _ => ?_
  unfold stackDecoration
  rw [MulMemClass.coe_mul]
  refine (map_mul _ _ _).trans ?_
  simp only [finprod_eq_prod_of_fintype, SubmonoidClass.coe_finsetProd]
  refine congrArg₂ (· * ·) ?_ ?_
  all_goals
    refine (map_prod _ _ _).trans ?_
    rw [Finset.prod_filter]
    refine Finset.prod_congr rfl fun g _ => ?_
  · by_cases hg : F.lowerPart G g = f
    · rw [if_pos hg]
      erw [finprod_eq_dif, dif_pos hg]
      subst hg
      exact rename_castDecoration _ _ _ _
    · rw [if_neg hg]
      erw [finprod_eq_dif, dif_neg hg]
      exact map_one _
  · by_cases hg : F.upperPart G g = f
    · rw [if_pos hg]
      erw [finprod_eq_dif, dif_pos hg]
      subst hg
      exact rename_castDecoration _ _ _ _
    · rw [if_neg hg]
      erw [finprod_eq_dif, dif_neg hg]
      exact map_one _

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

end

section Surfaces

variable {Γ₀ Γ₁ Γ₂ : PlaneWeb} (F : SlabFoam Γ₀ Γ₁) (G : SlabFoam Γ₁ Γ₂) {N : ℕ}

/-- A triangle with a vertex in the upper plane lies in the facet over a segment at that point. -/
theorem exists_segment_of_top (F : SlabFoam Γ₀ Γ₁) (t : Fin F.numTriangles) (k : Fin 3)
    (hk : (F.vertex t k).2 = 1) :
    ∃ e, (Γ₁.tail e = (F.vertex t k).1 ∨ Γ₁.head e = (F.vertex t k).1) ∧
      F.toFoam.facet t = F.toFoam.facet (F.topSide e).1 := by
  obtain ⟨ε, hε, fan, hfan, hcover⟩ := F.upper_collar
  choose _hth r hr using hfan
  obtain ⟨e, he, hf⟩ := exists_segment_of_height (F := F.toFoam) (fun _ => rfl)
    (z := 1) (z' := 1 - ε) ((sub_lt_self _ hε.1).ne') fan r hr hcover t k hk
  refine ⟨e, he, hf.trans ?_⟩
  have e₀ := hr e 0 0
  have e₁ := hr e 0 1
  rw [zero_add] at e₀
  rw [add_comm] at e₁
  have ht : tail F.vertex (fan (e, 0), r e 0) = (Γ₁.tail e, 1) := e₀
  have hh : head F.vertex (fan (e, 0), r e 0) = (Γ₁.head e, 1) := e₁
  obtain ⟨e', he'⟩ := F.exists_topSide.choose_spec.2.1 (fan (e, 0), r e 0)
    (by rw [ht]) (by rw [hh])
  obtain rfl : e' = e := Γ₁.eq_of_ends (by
    have h₁ := (F.topSide_spec e').1
    have h₂ := (F.topSide_spec e').2.1
    rw [show F.topSide e' = (fan (e, 0), r e 0) from he'.symm, ht] at h₁
    rw [show F.topSide e' = (fan (e, 0), r e 0) from he'.symm, hh] at h₂
    simp only [Prod.mk.injEq, and_true] at h₁ h₂
    rw [h₁, h₂])
  exact congrArg F.toFoam.facet (congrArg Prod.fst he')

open Classical in
/-- **Additivity.**  The Euler characteristic of the part of a stack selected by a condition on
pigments is the sum of those of the two parts less that of their common segments. -/
theorem eulerChar_stack (P : Finset (Fin N) → Prop) (c : Colouring N (F.stack G).toFoam) :
    eulerChar (F.stack G).vertex (Finset.univ.filter fun t => P (c.pigments t)) =
      eulerChar F.vertex (Finset.univ.filter fun t => P ((F.lowerColouring G c).pigments t)) +
        eulerChar G.vertex (Finset.univ.filter fun t => P ((F.upperColouring G c).pigments t)) -
        Γ₁.eulerOf (Finset.univ.filter fun e => P (F.topPigments (F.lowerColouring G c) e)) := by
  set c₁ := F.lowerColouring G c
  set c₂ := F.upperColouring G c
  set A₁ := Finset.univ.filter fun t => P (c₁.pigments t) with hA₁
  set A₂ := Finset.univ.filter fun t => P (c₂.pigments t) with hA₂
  set S := Finset.univ.filter fun e => P (F.topPigments c₁ e) with hS
  have hbot : ∀ e, F.topPigments c₁ e = G.bottomPigments c₂ e :=
    congrFun (F.topPigments_lowerColouring G c)
  have hlow : ∀ u : Fin F.numTriangles × Fin 3, u.1 ∈ A₁ ↔ P (c₁.pigments u.1) := fun u => by
    simp [hA₁]
  have hup : ∀ u : Fin G.numTriangles × Fin 3, u.1 ∈ A₂ ↔ P (c₂.pigments u.1) := fun u => by
    simp [hA₂]
  let castL : Fin F.numTriangles ↪ Fin (F.numTriangles + G.numTriangles) :=
    ⟨Fin.castAdd G.numTriangles, Fin.castAdd_injective _ _⟩
  let natU : Fin G.numTriangles ↪ Fin (F.numTriangles + G.numTriangles) :=
    ⟨Fin.natAdd F.numTriangles, Fin.natAdd_injective _ _⟩
  have hA : ∀ t : Fin (F.numTriangles + G.numTriangles),
      t ∈ A₁.map castL ∪ A₂.map natU ↔ P (c.pigments t) := by
    intro t
    simp only [Finset.mem_union, Finset.mem_map, castL, natU, Function.Embedding.coeFn_mk]
    constructor
    · rintro (⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩)
      · rw [pigments_castAdd]; simpa [hA₁] using hu
      · rw [pigments_natAdd]; simpa [hA₂] using hu
    · intro ht
      induction t using Fin.addCases with
      | left u => exact Or.inl ⟨u, by simp only [hA₁, Finset.mem_filter]
                                      exact ⟨Finset.mem_univ _, ht⟩, rfl⟩
      | right u => exact Or.inr ⟨u, by simp only [hA₂, Finset.mem_filter]
                                       exact ⟨Finset.mem_univ _, ht⟩, rfl⟩
  have hset : (Finset.univ.filter fun t : Fin (F.numTriangles + G.numTriangles) =>
      P (c.pigments t)) = A₁.map castL ∪ A₂.map natU := by
    ext t
    rw [hA t]
    simp
  have hside : ∀ {β : Type} [DecidableEq β]
      (f : Fin (F.numTriangles + G.numTriangles) × Fin 3 → β),
      (((A₁.map castL ∪ A₂.map natU) ×ˢ (Finset.univ : Finset (Fin 3))).image f) =
        (A₁ ×ˢ Finset.univ).image (fun u => f (F.lowerSide G u)) ∪
          (A₂ ×ˢ Finset.univ).image (fun u => f (F.upperSide G u)) := by
    intro β _ f
    ext x
    simp only [Finset.mem_image, Finset.mem_union, Finset.mem_product, Finset.mem_univ, and_true,
      Finset.mem_map, castL, natU, Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨⟨t, k⟩, ⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩, rfl⟩
      exacts [Or.inl ⟨(u, k), hu, rfl⟩, Or.inr ⟨(u, k), hu, rfl⟩]
    · rintro (⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩)
      exacts [⟨_, Or.inl ⟨u.1, hu, rfl⟩, rfl⟩, ⟨_, Or.inr ⟨u.1, hu, rfl⟩, rfl⟩]
  -- the vertices
  set V₁ := (A₁ ×ˢ Finset.univ).image fun u => tail F.vertex u with hV₁
  set V₂ := (A₂ ×ˢ Finset.univ).image fun u => tail G.vertex u with hV₂
  have hV : ((A₁.map castL ∪ A₂.map natU) ×ˢ (Finset.univ : Finset (Fin 3))).image
      (fun s => tail (F.stackVertex G) s) = V₁.image lowerHalf ∪ V₂.image upperHalf := by
    rw [hside, hV₁, hV₂, Finset.image_image, Finset.image_image]
    simp only [tail_lowerSide, tail_upperSide]
    rfl
  have hVi : V₁.image lowerHalf ∩ V₂.image upperHalf =
      (S.image Γ₁.tail ∪ S.image Γ₁.head).image fun p => (p, (1 / 2 : ℝ)) := by
    ext x
    simp only [Finset.mem_inter, Finset.mem_image, Finset.mem_union, hV₁, hV₂, Finset.mem_product,
      Finset.mem_univ, and_true]
    constructor
    · rintro ⟨⟨v, ⟨u, hu, rfl⟩, rfl⟩, ⟨w, ⟨u', -, rfl⟩, he⟩⟩
      obtain ⟨h₁, -, -⟩ :=
        FoamBetween.heights_of_lowerHalf_eq (F.height_mem u.1 u.2) (G.height_mem u'.1 u'.2)
        he.symm
      obtain ⟨e, hend, hfacet⟩ := F.exists_segment_of_top u.1 u.2 h₁
      have hP : e ∈ S := by
        have hp : c₁.pigments u.1 = F.topPigments c₁ e := congrArg c₁.1 hfacet
        simpa [hS, ← hp] using (hlow u).1 hu
      have hx : lowerHalf (tail F.vertex u) = ((F.vertex u.1 u.2).1, 1 / 2) := by
        rw [lowerHalf, tail, h₁]
      refine ⟨_, ?_, hx.symm⟩
      rcases hend with h | h
      exacts [Or.inl ⟨e, hP, h⟩, Or.inr ⟨e, hP, h⟩]
    · rintro ⟨p, hp, rfl⟩
      obtain ⟨e, he, hpe⟩ : ∃ e ∈ S, Γ₁.tail e = p ∨ Γ₁.head e = p := by
        rcases hp with ⟨e, he, h⟩ | ⟨e, he, h⟩
        exacts [⟨e, he, Or.inl h⟩, ⟨e, he, Or.inr h⟩]
      have hPe : P (F.topPigments c₁ e) := by simpa [hS] using he
      obtain ⟨t₀, t₁, -⟩ := F.topSide_spec e
      obtain ⟨b₀, b₁, -⟩ := G.bottomSide_spec e
      have hmL : ∀ k, ((F.topSide e).1, k).1 ∈ A₁ := fun k =>
        (hlow ((F.topSide e).1, k)).2 hPe
      have hmU : ∀ k, ((G.bottomSide e).1, k).1 ∈ A₂ := fun k =>
        (hup ((G.bottomSide e).1, k)).2 (by rw [hbot e] at hPe; exact hPe)
      rcases hpe with h | h
      · refine ⟨⟨_, ⟨F.topSide e, hmL _, rfl⟩, ?_⟩,
          _, ⟨((G.bottomSide e).1, (G.bottomSide e).2 + 1), hmU _, rfl⟩, ?_⟩
        · rw [t₀, h]; simp [lowerHalf]
        · rw [show tail G.vertex ((G.bottomSide e).1, (G.bottomSide e).2 + 1) =
            head G.vertex (G.bottomSide e) from rfl, b₁, h]
          simp [upperHalf]
      · refine ⟨⟨_, ⟨((F.topSide e).1, (F.topSide e).2 + 1), hmL _, rfl⟩, ?_⟩,
          _, ⟨G.bottomSide e, hmU _, rfl⟩, ?_⟩
        · rw [show tail F.vertex ((F.topSide e).1, (F.topSide e).2 + 1) =
            head F.vertex (F.topSide e) from rfl, t₁, h]
          simp [lowerHalf]
        · rw [b₀, h]; simp [upperHalf]
  -- the edges
  set E₁ := (A₁ ×ˢ Finset.univ).image fun u => edge F.vertex u with hE₁
  set E₂ := (A₂ ×ˢ Finset.univ).image fun u => edge G.vertex u with hE₂
  have hE : ((A₁.map castL ∪ A₂.map natU) ×ˢ (Finset.univ : Finset (Fin 3))).image
      (fun s => edge (F.stackVertex G) s) =
        E₁.image (Sym2.map lowerHalf) ∪ E₂.image (Sym2.map upperHalf) := by
    rw [hside, hE₁, hE₂, Finset.image_image, Finset.image_image]
    simp only [edge_lowerSide, edge_upperSide]
    rfl
  set mid : Fin Γ₁.numEdges → Sym2 ((ℝ × ℝ) × ℝ) := fun e =>
    (s(Γ₁.tail e, Γ₁.head e)).map fun p => (p, (1 / 2 : ℝ)) with hmid
  have htopEdge : ∀ e, (edge F.vertex (F.topSide e)).map lowerHalf = mid e := fun e => by
    simp [hmid, edge, lowerHalf, (F.topSide_spec e).1, (F.topSide_spec e).2.1]
  have hEi : E₁.image (Sym2.map lowerHalf) ∩ E₂.image (Sym2.map upperHalf) = S.image mid := by
    ext x
    simp only [Finset.mem_inter, Finset.mem_image, hE₁, hE₂, Finset.mem_product,
      Finset.mem_univ, and_true]
    constructor
    · rintro ⟨⟨v, ⟨u, hu, rfl⟩, rfl⟩, ⟨w, ⟨u', -, rfl⟩, he⟩⟩
      rw [← edge_upperSide F G, ← edge_lowerSide F G] at he
      obtain ⟨e, rfl, -⟩ := (F.edge_lowerSide_eq_upperSide_iff G u u').1 he.symm
      exact ⟨e, Finset.mem_filter.2 ⟨Finset.mem_univ _, (hlow _).1 hu⟩, (htopEdge e).symm⟩
    · rintro ⟨e, he, rfl⟩
      have hPe : P (F.topPigments c₁ e) := by simpa [hS] using he
      refine ⟨⟨_, ⟨F.topSide e, (hlow _).2 hPe, rfl⟩, htopEdge e⟩,
        _, ⟨G.bottomSide e, (hup _).2 (by rw [hbot e] at hPe; exact hPe), rfl⟩, ?_⟩
      rw [← edge_upperSide F G, ← (F.edge_lowerSide_eq_upperSide_iff G _ _).2 ⟨e, rfl, rfl⟩,
        edge_lowerSide, htopEdge]
  have hdisj : Disjoint (A₁.map castL) (A₂.map natU) := by
    rw [Finset.disjoint_left]
    simp only [Finset.mem_map, castL, natU, Function.Embedding.coeFn_mk]
    rintro _ ⟨u, -, rfl⟩ ⟨w, -, hw⟩
    have := congrArg Fin.val hw
    simp only [Fin.val_castAdd, Fin.val_natAdd] at this
    omega
  have kV := Finset.card_union_add_card_inter (V₁.image lowerHalf) (V₂.image upperHalf)
  rw [hVi, Finset.card_image_of_injective _ lowerHalf_injective,
    Finset.card_image_of_injective _ upperHalf_injective,
    Finset.card_image_of_injective _ (fun p q h => congrArg Prod.fst h)] at kV
  have kE := Finset.card_union_add_card_inter (E₁.image (Sym2.map lowerHalf))
    (E₂.image (Sym2.map upperHalf))
  rw [hEi, Finset.card_image_of_injective _ (Sym2.map.injective lowerHalf_injective),
    Finset.card_image_of_injective _ (Sym2.map.injective upperHalf_injective),
    Finset.card_image_of_injective _ (fun e e' h => Γ₁.eq_of_ends
      (Sym2.map.injective (fun p q h => congrArg Prod.fst h) h))] at kE
  have kT : (A₁.map castL ∪ A₂.map natU).card = A₁.card + A₂.card := by
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_map]
  show eulerChar (F.stackVertex G) (Finset.univ.filter fun t => P (c.pigments t)) = _
  rw [hset]
  unfold eulerChar PlaneWeb.eulerOf
  rw [hV, hE, kT, ← hV₁, ← hV₂, ← hE₁, ← hE₂]
  push_cast
  omega

open Classical in
/-- The monochrome surfaces of a stack. -/
theorem eulerChar_monochrome_stack (c : Colouring N (F.stack G).toFoam) (i : Fin N) :
    eulerChar (F.stack G).vertex (c.monochrome i) =
      eulerChar F.vertex ((F.lowerColouring G c).monochrome i) +
        eulerChar G.vertex ((F.upperColouring G c).monochrome i) -
        Γ₁.eulerOf (Finset.univ.filter fun e =>
          i ∈ F.topPigments (F.lowerColouring G c) e) := by
  have := F.eulerChar_stack G (fun s => i ∈ s) c
  unfold Colouring.monochrome
  convert this using 5

open Classical in
/-- The bichrome surfaces of a stack. -/
theorem eulerChar_bichrome_stack (c : Colouring N (F.stack G).toFoam) (i j : Fin N) :
    eulerChar (F.stack G).vertex (c.bichrome i j) =
      eulerChar F.vertex ((F.lowerColouring G c).bichrome i j) +
        eulerChar G.vertex ((F.upperColouring G c).bichrome i j) -
        Γ₁.eulerOf (Finset.univ.filter fun e =>
          ¬ (i ∈ F.topPigments (F.lowerColouring G c) e ↔
            j ∈ F.topPigments (F.lowerColouring G c) e)) := by
  have := F.eulerChar_stack G (fun s => ¬ (i ∈ s ↔ j ∈ s)) c
  unfold Colouring.bichrome
  convert this using 5

end Surfaces

end SlabFoam

end GlFoam
