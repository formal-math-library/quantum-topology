/-
The surfaces of a colouring of a stack.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.CollarFacets

/-!
# Surfaces in a stack

A surface cut out of a stack by a colouring is glued from those of the two foams along the
segments of the middle web that it contains, so its Euler characteristic is the sum of theirs
less that of these segments.

* `GlFoam.PlaneWeb.eulerOf`: the Euler characteristic of some segments of a web.
* `GlFoam.FoamBetween.eulerChar_stack`: the additivity.
* `GlFoam.FoamBetween.eulerChar_monochrome_stack`, `GlFoam.FoamBetween.eulerChar_bichrome_stack`:
  the two kinds of surfaces.
-/

namespace GlFoam

open Triangulation

/-- The Euler characteristic of some segments of a web: their ends less their number. -/
noncomputable def PlaneWeb.eulerOf (Γ : PlaneWeb) (S : Finset (Fin Γ.numEdges)) : ℤ :=
  ((S.image Γ.tail ∪ S.image Γ.head).card : ℤ) - S.card

namespace FoamBetween

variable {Γ₀ Γ₁ Γ₂ : PlaneWeb} (F : FoamBetween Γ₀ Γ₁) (G : FoamBetween Γ₁ Γ₂) {N : ℕ}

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
      obtain ⟨h₁, -, -⟩ := heights_of_lowerHalf_eq (F.height_mem u.1 u.2) (G.height_mem u'.1 u'.2)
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

end FoamBetween

end GlFoam
