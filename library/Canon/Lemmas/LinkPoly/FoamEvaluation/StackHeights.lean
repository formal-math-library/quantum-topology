/-
Heights on the triangles of a stack.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.CircleParity
import Canon.Lemmas.LinkPoly.FoamEvaluation.FoamWeights

/-!
# Heights in a stack

Heights of the surface of a pigment on the triangles of two foams that agree over the web between
them are heights of the stack.  The Euler characteristic of the part with an odd height is the sum
of those of the two parts less that of the segments of the web that it contains.

* `GlFoam.FoamBetween.append_eq_of_regularAdj`: functions on the facets of a stack.
* `GlFoam.FoamBetween.eulerChar_stack_parts`: the Euler characteristic of selected triangles.
* `GlFoam.Colouring.IsLowerHeight.exists_stack`: heights of a stack.
-/

namespace GlFoam

open Triangulation

namespace FoamBetween

variable {Γ₀ Γ₁ Γ₂ : PlaneWeb} (F : FoamBetween Γ₀ Γ₁) (G : FoamBetween Γ₁ Γ₂) {N : ℕ}

/-- Functions on the facets of two foams that agree over the web between them give a function on
the facets of the stack. -/
theorem append_eq_of_regularAdj {X : Type*} {f : Fin F.numTriangles → X}
    {g : Fin G.numTriangles → X} (hf : ∀ t t', RegularAdj F.vertex t t' → f t = f t')
    (hg : ∀ t t', RegularAdj G.vertex t t' → g t = g t')
    (hm : ∀ e, f (F.topSide e).1 = g (G.bottomSide e).1)
    {t t' : Fin (F.numTriangles + G.numTriangles)} (h : RegularAdj (F.stackVertex G) t t') :
    Fin.append f g t = Fin.append f g t' := by
  obtain ⟨hne, k, k', he, hr⟩ := h
  have hmem : (t', k') ∈ sidesAlong (F.stackVertex G) (t, k) := by simp [sidesAlong, he]
  have hr' : (sidesAlong (F.stackVertex G) (t, k)).card = 2 := hr
  rcases F.stackSide_spec G (t, k) with ⟨u, hu, h⟩ | ⟨u, hu, h⟩ | ⟨u, w, hs, -, -, h, -⟩
  · rw [h] at hmem hr'
    obtain ⟨w, hw, hw'⟩ := Finset.mem_image.1 hmem
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hu
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hw'
    rw [Fin.append_left, Fin.append_left]
    refine hf _ _ ⟨fun e => hne (congrArg _ e), _, _, (Foam.mem_sidesAlong.1 hw).symm, ?_⟩
    rwa [Finset.card_image_of_injective _ (F.lowerSide_injective G)] at hr'
  · rw [h] at hmem hr'
    obtain ⟨w, hw, hw'⟩ := Finset.mem_image.1 hmem
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hu
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hw'
    rw [Fin.append_right, Fin.append_right]
    refine hg _ _ ⟨fun e => hne (congrArg _ e), _, _, (Foam.mem_sidesAlong.1 hw).symm, ?_⟩
    rwa [Finset.card_image_of_injective _ (F.upperSide_injective G)] at hr'
  · have hu : F.lowerSide G u ∈ sidesAlong (F.stackVertex G) (t, k) := by simp [h]
    have hw : F.upperSide G w ∈ sidesAlong (F.stackVertex G) (t, k) := by simp [h]
    obtain ⟨e, rfl, rfl⟩ := (F.edge_lowerSide_eq_upperSide_iff G u w).1
      ((Finset.mem_filter.1 hu).2.trans (Finset.mem_filter.1 hw).2.symm)
    have key : Fin.append f g (F.lowerSide G (F.topSide e)).1 =
        Fin.append f g (F.upperSide G (G.bottomSide e)).1 := by
      rw [Fin.append_left, Fin.append_right, hm]
    rw [h] at hmem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hs with hs | hs <;> rcases hmem with h' | h'
    · exact absurd (congrArg Prod.fst (hs.trans h'.symm)) hne
    · rw [← congrArg Prod.fst hs, ← congrArg Prod.fst h'] at key
      exact key
    · rw [← congrArg Prod.fst hs, ← congrArg Prod.fst h'] at key
      exact key.symm
    · exact absurd (congrArg Prod.fst (hs.trans h'.symm)) hne

/-- **Additivity.**  The Euler characteristic of a selection of triangles of a stack that is a
union of facets near the web in the middle is the sum of those of its two parts less that of the
segments of this web that it contains. -/
theorem eulerChar_stack_parts (A : Finset (Fin F.numTriangles)) (B : Finset (Fin G.numTriangles))
    (hA : ∀ t t', F.toFoam.facet t = F.toFoam.facet t' → t ∈ A → t' ∈ A)
    (hm : ∀ e, (F.topSide e).1 ∈ A → (G.bottomSide e).1 ∈ B) :
    eulerChar (F.stackVertex G)
        (A.map (Fin.castAddEmb G.numTriangles) ∪ B.map (Fin.natAddEmb F.numTriangles)) =
      eulerChar F.vertex A + eulerChar G.vertex B -
        Γ₁.eulerOf (Finset.univ.filter fun e => (F.topSide e).1 ∈ A) := by
  set S := Finset.univ.filter fun e => (F.topSide e).1 ∈ A
  have hS : ∀ e, e ∈ S ↔ (F.topSide e).1 ∈ A := fun e => by simp [S]
  have hside : ∀ {β : Type} [DecidableEq β]
      (f : Fin (F.numTriangles + G.numTriangles) × Fin 3 → β),
      ((A.map (Fin.castAddEmb G.numTriangles) ∪ B.map (Fin.natAddEmb F.numTriangles)) ×ˢ
          (Finset.univ : Finset (Fin 3))).image f =
        (A ×ˢ Finset.univ).image (fun u => f (F.lowerSide G u)) ∪
          (B ×ˢ Finset.univ).image (fun u => f (F.upperSide G u)) := by
    intro β _ f
    ext x
    simp only [Finset.mem_image, Finset.mem_union, Finset.mem_product, Finset.mem_univ, and_true,
      Finset.mem_map]
    constructor
    · rintro ⟨⟨t, k⟩, ⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩, rfl⟩
      exacts [Or.inl ⟨(u, k), hu, rfl⟩, Or.inr ⟨(u, k), hu, rfl⟩]
    · rintro (⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩)
      exacts [⟨_, Or.inl ⟨u.1, hu, rfl⟩, rfl⟩, ⟨_, Or.inr ⟨u.1, hu, rfl⟩, rfl⟩]
  have hV : (A ×ˢ Finset.univ).image (fun u => tail (F.stackVertex G) (F.lowerSide G u)) ∩
      (B ×ˢ Finset.univ).image (fun u => tail (F.stackVertex G) (F.upperSide G u)) =
      (S.image Γ₁.tail ∪ S.image Γ₁.head).image fun p => (p, (1 / 2 : ℝ)) := by
    ext x
    simp only [Finset.mem_inter, Finset.mem_image, Finset.mem_union, Finset.mem_product,
      Finset.mem_univ, and_true, tail_lowerSide, tail_upperSide, hS]
    constructor
    · rintro ⟨⟨u, hu, rfl⟩, u', -, he⟩
      obtain ⟨h₁, -⟩ := heights_of_lowerHalf_eq (F.height_mem u.1 u.2) (G.height_mem u'.1 u'.2)
        he.symm
      obtain ⟨e, hend, hfacet⟩ := F.exists_segment_of_top u.1 u.2 h₁
      refine ⟨(F.vertex u.1 u.2).1, ?_, by rw [lowerHalf, tail, h₁]⟩
      exact hend.imp (fun h => ⟨e, hA _ _ hfacet hu, h⟩) fun h => ⟨e, hA _ _ hfacet hu, h⟩
    · rintro ⟨p, hp, rfl⟩
      obtain ⟨e, he, hpe⟩ : ∃ e, (F.topSide e).1 ∈ A ∧ (Γ₁.tail e = p ∨ Γ₁.head e = p) := by
        rcases hp with ⟨e, he, h⟩ | ⟨e, he, h⟩
        exacts [⟨e, he, Or.inl h⟩, ⟨e, he, Or.inr h⟩]
      obtain ⟨t₀, t₁, -⟩ := F.topSide_spec e
      obtain ⟨b₀, b₁, -⟩ := G.bottomSide_spec e
      have h₀ : tail F.vertex ((F.topSide e).1, (F.topSide e).2 + 1) = (Γ₁.head e, 1) := t₁
      have h₁ : tail G.vertex ((G.bottomSide e).1, (G.bottomSide e).2 + 1) = (Γ₁.tail e, 0) := b₁
      rcases hpe with h | h
      · exact ⟨⟨F.topSide e, he, by rw [t₀, h]; simp [lowerHalf]⟩,
          ((G.bottomSide e).1, (G.bottomSide e).2 + 1), hm e he, by rw [h₁, h]; simp [upperHalf]⟩
      · exact ⟨⟨((F.topSide e).1, (F.topSide e).2 + 1), he, by rw [h₀, h]; simp [lowerHalf]⟩,
          G.bottomSide e, hm e he, by rw [b₀, h]; simp [upperHalf]⟩
  have hE : (A ×ˢ Finset.univ).image (fun u => edge (F.stackVertex G) (F.lowerSide G u)) ∩
      (B ×ˢ Finset.univ).image (fun u => edge (F.stackVertex G) (F.upperSide G u)) =
      S.image fun e => edge (F.stackVertex G) (F.lowerSide G (F.topSide e)) := by
    ext x
    simp only [Finset.mem_inter, Finset.mem_image, Finset.mem_product, Finset.mem_univ, and_true,
      hS]
    constructor
    · rintro ⟨⟨u, hu, rfl⟩, u', -, he⟩
      obtain ⟨e, rfl, -⟩ := (F.edge_lowerSide_eq_upperSide_iff G u u').1 he.symm
      exact ⟨e, hu, rfl⟩
    · rintro ⟨e, he, rfl⟩
      exact ⟨⟨_, he, rfl⟩, _, hm e he,
        ((F.edge_lowerSide_eq_upperSide_iff G _ _).2 ⟨e, rfl, rfl⟩).symm⟩
  have hd : Disjoint (A.map (Fin.castAddEmb G.numTriangles))
      (B.map (Fin.natAddEmb F.numTriangles)) := by
    rw [Finset.disjoint_left]
    simp only [Finset.mem_map]
    rintro _ ⟨u, -, rfl⟩ ⟨w, -, hw⟩
    exact F.lowerSide_ne_upperSide G (u, 0) (w, 0) (Prod.ext hw.symm rfl)
  have card_image : ∀ {β γ δ : Type} [DecidableEq β] [DecidableEq γ] (X : Finset δ) (f : δ → β)
      {g : β → γ}, Function.Injective g → (X.image fun u => g (f u)).card = (X.image f).card :=
    fun X f g hg => by rw [← Finset.card_image_of_injective _ hg, Finset.image_image]; rfl
  have kV := Finset.card_union_add_card_inter
    ((A ×ˢ Finset.univ).image fun u => tail (F.stackVertex G) (F.lowerSide G u))
    ((B ×ˢ Finset.univ).image fun u => tail (F.stackVertex G) (F.upperSide G u))
  have kE := Finset.card_union_add_card_inter
    ((A ×ˢ Finset.univ).image fun u => edge (F.stackVertex G) (F.lowerSide G u))
    ((B ×ˢ Finset.univ).image fun u => edge (F.stackVertex G) (F.upperSide G u))
  rw [hV, ← hside, Finset.card_image_of_injective (S.image Γ₁.tail ∪ S.image Γ₁.head)
    fun p q h => congrArg Prod.fst h] at kV
  rw [hE, ← hside, Finset.card_image_of_injective S fun e e' h => ?_] at kE
  · simp only [tail_lowerSide, tail_upperSide, edge_lowerSide, edge_upperSide] at kV kE
    rw [card_image _ _ lowerHalf_injective, card_image _ _ upperHalf_injective] at kV
    rw [card_image _ _ (Sym2.map.injective lowerHalf_injective),
      card_image _ _ (Sym2.map.injective upperHalf_injective)] at kE
    have euler : ∀ {T : ℕ} (v : Fin T → Fin 3 → (ℝ × ℝ) × ℝ) (X : Finset (Fin T)),
        eulerChar v X = (((X ×ˢ Finset.univ).image (tail v)).card : ℤ) -
          ((X ×ˢ Finset.univ).image (edge v)).card + X.card := fun _ _ => rfl
    rw [euler, euler, euler, PlaneWeb.eulerOf, Finset.card_union_of_disjoint hd, Finset.card_map,
      Finset.card_map]
    push_cast
    omega
  · rw [edge_lowerSide, edge_lowerSide, (Sym2.map.injective lowerHalf_injective).eq_iff] at h
    have ends : ∀ e, edge F.vertex (F.topSide e) =
        Sym2.map (fun p : ℝ × ℝ => (p, (1 : ℝ))) s(Γ₁.tail e, Γ₁.head e) := fun e => by
      rw [edge, (F.topSide_spec e).1, (F.topSide_spec e).2.1]
      rfl
    rw [ends, ends] at h
    exact Γ₁.eq_of_ends (Sym2.map.injective (fun _ _ h => congrArg Prod.fst h) h)

end FoamBetween

namespace Colouring.IsLowerHeight

open FoamBetween

variable {Γ₀ Γ₁ Γ₂ : PlaneWeb} {F : FoamBetween Γ₀ Γ₁} {G : FoamBetween Γ₁ Γ₂} {N : ℕ}

/-- Heights of a stack from those of its parts. -/
theorem stack {c : Colouring N (F.stack G).toFoam} {j : Fin N}
    {η : Fin F.numTriangles → ℤ} {θ : Fin G.numTriangles → ℤ}
    (h : (F.lowerColouring G c).IsLowerHeight j η) (h' : (F.upperColouring G c).IsLowerHeight j θ)
    (hm : ∀ e, η (F.topSide e).1 = θ (G.bottomSide e).1) :
    c.IsLowerHeight j (Fin.append η θ) where
  facet _ _ := F.append_eq_of_regularAdj G h.facet h'.facet hm
  next s hs := by
    show Fin.append η θ (F.stackNext G s).1 = _
    rcases F.stackSide_cases G s with ⟨u, rfl⟩ | ⟨u, rfl⟩
    · rw [stackNext_lowerSide, Fin.append_left, Fin.append_left]
      exact h.next u ((F.isThick_lowerSide G u).1 hs)
    · rw [stackNext_upperSide, Fin.append_right, Fin.append_right]
      exact h'.next u ((F.isThick_upperSide G u).1 hs)
  last s hs := by
    show Fin.append η θ (F.stackNext G (F.stackNext G s)).1 =
      _ + if j ∈ c.pigments (F.stackNext G s).1 then 1 else 0
    rcases F.stackSide_cases G s with ⟨u, rfl⟩ | ⟨u, rfl⟩
    · rw [stackNext_lowerSide, stackNext_lowerSide, Fin.append_left, Fin.append_left]
      exact h.last u ((F.isThick_lowerSide G u).1 hs)
    · rw [stackNext_upperSide, stackNext_upperSide, Fin.append_right, Fin.append_right]
      exact h'.last u ((F.isThick_upperSide G u).1 hs)

/-- **Heights of a stack** that extend those of its parts, and the part of the surface of `i` with
an odd height on its lower side. -/
theorem exists_stack {c : Colouring N (F.stack G).toFoam} {j : Fin N}
    {η : Fin F.numTriangles → ℤ} {θ : Fin G.numTriangles → ℤ}
    (h : (F.lowerColouring G c).IsLowerHeight j η) (h' : (F.upperColouring G c).IsLowerHeight j θ)
    (hm : ∀ e, η (F.topSide e).1 = θ (G.bottomSide e).1) :
    ∃ ζ : Fin (F.stack G).numTriangles → ℤ, c.IsLowerHeight j ζ ∧
      (∀ e, ζ ((F.stack G).bottomSide e).1 = η (F.bottomSide e).1) ∧
      (∀ e, ζ ((F.stack G).topSide e).1 = θ (G.topSide e).1) ∧ ∀ i,
      eulerChar (F.stack G).vertex ((c.monochrome i).filter fun t => Odd (ζ t)) =
        eulerChar F.vertex (((F.lowerColouring G c).monochrome i).filter fun t => Odd (η t)) +
          eulerChar G.vertex (((F.upperColouring G c).monochrome i).filter fun t => Odd (θ t)) -
          Γ₁.eulerOf (Finset.univ.filter fun e => i ∈ F.topPigments (F.lowerColouring G c) e ∧
            Odd (η (F.topSide e).1)) := by
  refine ⟨Fin.append η θ, h.stack h' hm, fun e => ?_, fun e => ?_, fun i => ?_⟩
  · rw [bottomSide_stack]
    exact Fin.append_left η θ _
  · rw [topSide_stack]
    exact Fin.append_right η θ _
  · have hη : ∀ t t', F.toFoam.facet t = F.toFoam.facet t' → η t = η t' := fun t t' e =>
      congrArg (Quot.lift η h.facet) e
    have hmono : ∀ {K : Foam ((ℝ × ℝ) × ℝ)} (d : Colouring N K) (ζ : Fin K.numTriangles → ℤ) t,
        t ∈ (d.monochrome i).filter (fun t => Odd (ζ t)) ↔ i ∈ d.pigments t ∧ Odd (ζ t) :=
      fun d ζ t => by simp [monochrome]
    have hset : ∀ t : Fin (F.numTriangles + G.numTriangles),
        t ∈ (((F.lowerColouring G c).monochrome i).filter fun t => Odd (η t)).map
            (Fin.castAddEmb G.numTriangles) ∪
          (((F.upperColouring G c).monochrome i).filter fun t => Odd (θ t)).map
            (Fin.natAddEmb F.numTriangles) ↔ i ∈ c.pigments t ∧ Odd (Fin.append η θ t) := by
      intro t
      simp only [Finset.mem_union, Finset.mem_map, hmono]
      constructor
      · rintro (⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩)
        · exact ⟨hu.1, by rw [Fin.castAddEmb_apply, Fin.append_left]; exact hu.2⟩
        · exact ⟨hu.1, by rw [Fin.natAddEmb_apply, Fin.append_right]; exact hu.2⟩
      · intro ht
        induction t using Fin.addCases with
        | left u => exact Or.inl ⟨u, ⟨ht.1, by rw [Fin.append_left] at ht; exact ht.2⟩, rfl⟩
        | right u => exact Or.inr ⟨u, ⟨ht.1, by rw [Fin.append_right] at ht; exact ht.2⟩, rfl⟩
    refine (congrArg (eulerChar (F.stackVertex G)) (Finset.ext fun t =>
      (hmono c _ t).trans (hset t).symm)).trans ((F.eulerChar_stack_parts G _ _ (fun t t' e => ?_)
        fun e => ?_).trans ?_)
    · rw [hmono, hmono, hη t t' e, show (F.lowerColouring G c).pigments t =
        (F.lowerColouring G c).pigments t' from congrArg (F.lowerColouring G c).1 e]
      exact id
    · rw [hmono, hmono, ← hm e]
      exact And.imp_left fun he => (Finset.ext_iff.1
        (congrFun (F.topPigments_lowerColouring G c) e) i).1 he
    · simp only [hmono]
      rfl

end Colouring.IsLowerHeight

end GlFoam
