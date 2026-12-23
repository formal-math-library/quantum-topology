/-
Two pyramids with a flat tetrahedron between them, as a filling.
-/
import Canon.ThreeDIndex.Subordinate
import Canon.Lemmas.ThreeDIndex.Quadrilateral
import Canon.Lemmas.FurtherTheory.ThreeDIndex.PillowBall

/-!
# A filling with a non-empty bridge

On the ball of five tetrahedra the pyramids above and below the quadrilateral are triangulated with
different diagonals of it, and the flat tetrahedron is the layering between the two.

## Main results

* `FurtherTheory.PillowBall.isFilled_pillow`: the five lifts fill the two pyramids.
-/

noncomputable section

open Set Hyperbolic TuraevViro TuraevViro.GluedTetrahedra
open scoped Manifold OnePoint
open Complex OnePoint

namespace FurtherTheory.PillowBall

/-- The lift of the tetrahedron `t`. -/
def pillowLift (t : Fin 5) : triangulation.Lift DoubledBall.hyperbolicStructure :=
  ⟨t, liftMap t, fun x => proj_liftMap t x⟩

/-- A lift is the one of its tetrahedron. -/
theorem eq_pillowLift (L : triangulation.Lift DoubledBall.hyperbolicStructure) :
    L = pillowLift L.tet := by
  obtain ⟨t, f, hf⟩ := L
  unfold pillowLift
  congr 1
  ext1 x
  exact DoubledBall.eq_of_proj_eq ((hf x).trans (proj_liftMap t x).symm)

/-- The ideal points given to a lift. -/
abbrev liftVertices (L : triangulation.Lift DoubledBall.hyperbolicStructure) :
    Fin 4 → OnePoint ℂ :=
  vertices L.tet

/-- Sides of one face with equal corners are glued. -/
theorem isGluedSide_pillowLift (t : Fin 5) (a : Fin 4)
    (h : sideVertices liftVertices (pillowLift t, a) =
      sideVertices liftVertices (pillowLift (name t a), place (name t a) t)) :
    IsGluedSide liftVertices (pillowLift t, a) (pillowLift (name t a), place (name t a) t) :=
  ⟨⟨(congrArg Prod.fst (neighbourSide_triangulation t a)).symm,
      fun x y hx hy => liftMap_eq t a x y hx hy⟩,
    congrArg Prod.snd (neighbourSide_triangulation t a), h⟩

/-- The sides of the pyramids have equal corners in pairs. -/
theorem sideVertices_values (t u : Fin 5) (a b : Fin 4)
    (h : (t, a, u, b) ∈ ({(2, 0, 0, 1), (4, 0, 0, 3), (1, 0, 0, 0), (3, 0, 0, 2)} :
      Set (Fin 5 × Fin 4 × Fin 5 × Fin 4))) :
    sideVertices liftVertices (pillowLift t, a) = sideVertices liftVertices (pillowLift u, b) := by
  have s0 : ({c : Fin 4 | c ≠ 0}) = {1, 2, 3} := by ext c; fin_cases c <;> simp
  have s1 : ({c : Fin 4 | c ≠ 1}) = {0, 2, 3} := by ext c; fin_cases c <;> simp
  have s2 : ({c : Fin 4 | c ≠ 2}) = {0, 1, 3} := by ext c; fin_cases c <;> simp
  have s3 : ({c : Fin 4 | c ≠ 3}) = {0, 1, 2} := by ext c; fin_cases c <;> simp
  simp only [mem_insert_iff, mem_singleton_iff, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl, rfl⟩ <;> ext p <;>
    simp [sideVertices, pillowLift, s0, s1, s2, s3, eq_comm]
  all_goals tauto

/-- The tetrahedra with all corners in one pyramid. -/
theorem mem_iff (t : Fin 5) :
    (range (vertices t) ⊆ upper ↔ t = 0 ∨ t = 2 ∨ t = 4) ∧
      (range (vertices t) ⊆ lower ↔ t = 0 ∨ t = 1 ∨ t = 3) := by
  simp only [range_subset_iff, Fin.forall_fin_succ, upper, lower]
  fin_cases t <;> simp [vertices, DoubledBall.flat, Complex.ext_iff] <;> norm_num

/-- The pyramids share the quadrilateral alone. -/
theorem inter_eq : upper ∩ lower = range DoubledBall.flat := by
  have hI : ((I : ℂ) : OnePoint ℂ) ∉ lower := by
    simp [lower, DoubledBall.flat, Complex.ext_iff]
    norm_num
  rw [upper, insert_inter_of_notMem hI, lower, inter_eq_left]
  exact subset_insert _ _

/-- The solid tetrahedra of the upper pyramid. -/
theorem isSolidIn_upper (L : triangulation.Lift DoubledBall.hyperbolicStructure) :
    IsSolidIn liftVertices upper L ↔ L.tet = 2 ∨ L.tet = 4 := by
  rw [IsSolidIn, isPositive_vertices, (mem_iff _).1]
  generalize L.tet = t
  revert t
  decide

/-- The solid tetrahedra of the lower pyramid. -/
theorem isSolidIn_lower (L : triangulation.Lift DoubledBall.hyperbolicStructure) :
    IsSolidIn liftVertices lower L ↔ L.tet = 1 ∨ L.tet = 3 := by
  rw [IsSolidIn, isPositive_vertices, (mem_iff _).2]
  generalize L.tet = t
  revert t
  decide

/-- The sides of the pyramids along the quadrilateral. -/
theorem sidesAlong_eq :
    sidesAlong liftVertices upper lower = {(pillowLift 2, 0), (pillowLift 4, 0)} ∧
      sidesAlong liftVertices lower upper = {(pillowLift 1, 0), (pillowLift 3, 0)} := by
  constructor
  · ext ⟨L, b⟩
    rw [sidesAlong, mem_ofPred_eq, isSolidIn_upper]
    constructor
    · rintro ⟨ht, hb⟩
      dsimp only at ht hb
      have : b = 0 := by
        by_contra h
        have := hb 0 (Ne.symm h)
        rcases ht with ht | ht <;>
          · simp [liftVertices, ht, vertices, lower, DoubledBall.flat, Complex.ext_iff] at this
            try norm_num at this
      subst this
      rw [eq_pillowLift L]
      rcases ht with ht | ht <;> simp [ht]
    · rintro (h | h) <;> cases h
      · exact ⟨.inl rfl, fun a ha => by
          fin_cases a <;>
            simp [liftVertices, pillowLift, vertices, lower, DoubledBall.flat] at ha ⊢⟩
      · exact ⟨.inr rfl, fun a ha => by
          fin_cases a <;>
            simp [liftVertices, pillowLift, vertices, lower, DoubledBall.flat] at ha ⊢⟩
  · ext ⟨L, b⟩
    rw [sidesAlong, mem_ofPred_eq, isSolidIn_lower]
    constructor
    · rintro ⟨ht, hb⟩
      dsimp only at ht hb
      have : b = 0 := by
        by_contra h
        have := hb 0 (Ne.symm h)
        rcases ht with ht | ht <;>
          · simp [liftVertices, ht, vertices, upper, DoubledBall.flat, Complex.ext_iff] at this
            try norm_num at this
      subst this
      rw [eq_pillowLift L]
      rcases ht with ht | ht <;> simp [ht]
    · rintro (h | h) <;> cases h
      · exact ⟨.inl rfl, fun a ha => by
          fin_cases a <;>
            simp [liftVertices, pillowLift, vertices, upper, DoubledBall.flat] at ha ⊢⟩
      · exact ⟨.inr rfl, fun a ha => by
          fin_cases a <;>
            simp [liftVertices, pillowLift, vertices, upper, DoubledBall.flat] at ha ⊢⟩

/-- Two sides whose triangles are cut off by one diagonal triangulate the quadrilateral. -/
theorem isPolygonTriangulation_pair {s s' : triangulation.Lift DoubledBall.hyperbolicStructure ×
    Fin 4} {b b' : Fin 4} (hb : (b, b') = (1, 3) ∨ (b, b') = (0, 2))
    (hs : sideVertices liftVertices s = DoubledBall.flat '' {a | a ≠ b})
    (hs' : sideVertices liftVertices s' = DoubledBall.flat '' {a | a ≠ b'}) :
    IsPolygonTriangulation liftVertices (range DoubledBall.flat) {s, s'} := by
  obtain ⟨hU, hI⟩ := DoubledBall.flat_diagonals b b' hb
  have hne : DoubledBall.flat '' {a | a ≠ b} ≠ DoubledBall.flat '' {a | a ≠ b'} := fun he => by
    have := DoubledBall.injective_flat.mem_set_image.1 (he ▸ mem_image_of_mem DoubledBall.flat
      (show b' ∈ {a | a ≠ b} by rcases hb with h | h <;> cases h <;> decide))
    exact this rfl
  refine ⟨by rw [ncard_range_of_injective DoubledBall.injective_flat, Nat.card_fin]; norm_num,
    ?_, ?_, ?_, ?_⟩
  · rintro x (rfl | rfl) y (rfl | rfl) he
    exacts [rfl, absurd (hs.symm.trans (he.trans hs')) hne,
      absurd (hs.symm.trans (he.symm.trans hs')) hne, rfl]
  · rintro x (rfl | rfl) <;> simp only [hs, hs'] <;>
      exact ⟨image_subset_range _ _, DoubledBall.ncard_flat_image _⟩
  · rw [biUnion_insert, biUnion_singleton, hs, hs']
    exact hU
  · rintro x (rfl | rfl) y (rfl | rfl)
    · rw [inter_self, inter_self]
    · rw [hs, hs']
      exact hI
    · rw [hs, hs', inter_comm, inter_comm (DoubledBall.flat '' _)]
      exact hI
    · rw [inter_self, inter_self]

/-- The flat tetrahedron is laid between the two diagonals, in either direction. -/
theorem isBridge_values :
    IsBridge liftVertices upper lower [pillowLift 0] ∧
      IsBridge liftVertices lower upper [pillowLift 0] := by
  have hF : ∀ b, sideVertices liftVertices (pillowLift 0, b) =
      DoubledBall.flat '' {a | a ≠ b} := fun b => rfl
  have h2 := sideVertices_values 2 0 0 1 (by simp)
  have h4 := sideVertices_values 4 0 0 3 (by simp)
  have h1 := sideVertices_values 1 0 0 0 (by simp)
  have h3 := sideVertices_values 3 0 0 2 (by simp)
  have g2 : IsGluedSide liftVertices (pillowLift 2, 0) (pillowLift 0, 1) :=
    isGluedSide_pillowLift 2 0 h2
  have g4 : IsGluedSide liftVertices (pillowLift 4, 0) (pillowLift 0, 3) :=
    isGluedSide_pillowLift 4 0 h4
  have g1 : IsGluedSide liftVertices (pillowLift 1, 0) (pillowLift 0, 0) :=
    isGluedSide_pillowLift 1 0 h1
  have g3 : IsGluedSide liftVertices (pillowLift 3, 0) (pillowLift 0, 2) :=
    isGluedSide_pillowLift 3 0 h3
  have g2' : IsGluedSide liftVertices (pillowLift 0, 1) (pillowLift 2, 0) :=
    isGluedSide_pillowLift 0 1 h2.symm
  have g4' : IsGluedSide liftVertices (pillowLift 0, 3) (pillowLift 4, 0) :=
    isGluedSide_pillowLift 0 3 h4.symm
  have g1' : IsGluedSide liftVertices (pillowLift 0, 0) (pillowLift 1, 0) :=
    isGluedSide_pillowLift 0 0 h1.symm
  have g3' : IsGluedSide liftVertices (pillowLift 0, 2) (pillowLift 3, 0) :=
    isGluedSide_pillowLift 0 2 h3.symm
  have hN := isPolygonTriangulation_pair (.inl rfl) (h2.trans (hF 1)) (h4.trans (hF 3))
  have hS := isPolygonTriangulation_pair (.inr rfl) (h1.trans (hF 0)) (h3.trans (hF 2))
  have hN' := isPolygonTriangulation_pair (.inl rfl) (hF 1) (hF 3)
  have hS' := isPolygonTriangulation_pair (.inr rfl) (hF 0) (hF 2)
  constructor
  · rw [IsBridge, inter_eq, sidesAlong_eq.1, sidesAlong_eq.2]
    refine IsLayered.cons (s := (pillowLift 2, 0)) (s' := (pillowLift 4, 0)) (a := 1) (a' := 3)
      hN (mem_insert _ _) (mem_insert_of_mem _ rfl) (by decide) g2 g4 ?_
    rw [show (({(pillowLift 2, 0), (pillowLift 4, 0)} : Set _) \
        {(pillowLift 2, 0), (pillowLift 4, 0)}) ∪
        {x : _ × Fin 4 | x.1 = pillowLift 0 ∧ x.2 ≠ 1 ∧ x.2 ≠ 3} =
        {(pillowLift 0, 0), (pillowLift 0, 2)} by
      ext ⟨K, b⟩
      fin_cases b <;> simp]
    refine IsLayered.nil hS' hS ?_
    rintro x (rfl | rfl)
    exacts [⟨_, Or.inl rfl, g1'⟩, ⟨_, Or.inr rfl, g3'⟩]
  · rw [IsBridge, inter_comm, inter_eq, sidesAlong_eq.1, sidesAlong_eq.2]
    refine IsLayered.cons (s := (pillowLift 1, 0)) (s' := (pillowLift 3, 0)) (a := 0) (a' := 2)
      hS (mem_insert _ _) (mem_insert_of_mem _ rfl) (by decide) g1 g3 ?_
    rw [show (({(pillowLift 1, 0), (pillowLift 3, 0)} : Set _) \
        {(pillowLift 1, 0), (pillowLift 3, 0)}) ∪
        {x : _ × Fin 4 | x.1 = pillowLift 0 ∧ x.2 ≠ 0 ∧ x.2 ≠ 2} =
        {(pillowLift 0, 1), (pillowLift 0, 3)} by
      ext ⟨K, b⟩
      fin_cases b <;> simp]
    refine IsLayered.nil hN' hN ?_
    rintro x (rfl | rfl)
    exacts [⟨_, Or.inl rfl, g2'⟩, ⟨_, Or.inr rfl, g4'⟩]

/-- The tetrahedra other than `0` are not flat. -/
theorem affineIndependent_vertices {t : Fin 5} (ht : t ≠ 0) :
    AffineIndependent ℝ (kleinPoint ∘ vertices t) := by
  have hk : ∀ a, kleinPoint (vertices t a) =
      (![![![0, 0, -1], ![1, 0, 0], ![4 / 5, 0, 3 / 5], ![0, 0, 1]],
        ![![0, -1, 0], ![1, 0, 0], ![0, 0, 1], ![4 / 5, 0, 3 / 5]],
        ![![0, 1, 0], ![0, 0, -1], ![4 / 5, 0, 3 / 5], ![0, 0, 1]],
        ![![0, -1, 0], ![0, 0, -1], ![0, 0, 1], ![1, 0, 0]],
        ![![0, 1, 0], ![0, 0, -1], ![1, 0, 0], ![4 / 5, 0, 3 / 5]]] :
        Fin 5 → Fin 4 → Fin 3 → ℝ) t a := fun a => by
    ext j
    fin_cases t <;> fin_cases a <;> fin_cases j <;>
      simp [vertices, DoubledBall.flat, kleinPoint, idealPointMatrix] <;> norm_num
  rw [affineIndependent_iff_of_fintype]
  intro w hw hv
  rw [Finset.weightedVSub_eq_linear_combination _ hw] at hv
  simp only [Function.comp_apply, hk] at hv
  simp only [Fin.sum_univ_four] at hw
  have h0 := congrFun hv 0
  have h1 := congrFun hv 1
  have h2 := congrFun hv 2
  fin_cases t
  · exact absurd rfl ht
  all_goals
    simp [Fin.sum_univ_four] at h0 h1 h2
    intro a
    fin_cases a <;> simp <;> linarith

/-- Both pyramids are triangulated by their solid tetrahedra. -/
theorem isTriangulatedCell_values :
    IsTriangulatedCell liftVertices upper ∧ IsTriangulatedCell liftVertices lower := by
  have hinj : ∀ L L' : triangulation.Lift DoubledBall.hyperbolicStructure,
      range (liftVertices L) = range (liftVertices L') → L = L' := fun L L' h => by
    rw [eq_pillowLift L, eq_pillowLift L']
    refine congrArg pillowLift ?_
    have h' : ∀ t u : Fin 5, (∀ a, vertices t a ∈ range (vertices u)) → t = u := by
      intro t u hall
      simp only [Fin.forall_fin_succ] at hall
      fin_cases t <;> fin_cases u <;>
        simp [vertices, DoubledBall.flat, Complex.ext_iff] at hall ⊢
    exact h' _ _ fun a => h ▸ mem_range_self a
  have hR : ∀ (P : Set (OnePoint ℂ)) (t u : Fin 5),
      (∀ L, IsSolidIn liftVertices P L ↔ L.tet = t ∨ L.tet = u) →
      {R | ∃ L, IsSolidIn liftVertices P L ∧ R = kleinPoint '' range (liftVertices L)} =
        {range (kleinPoint ∘ vertices t), range (kleinPoint ∘ vertices u)} := by
    intro P t u hs
    ext R
    simp only [range_comp]
    constructor
    · rintro ⟨L, hL, rfl⟩
      exact ((hs L).1 hL).imp (fun h => by rw [liftVertices, h]) fun h => by
        rw [liftVertices, h]; rfl
    · rintro (rfl | rfl)
      exacts [⟨pillowLift t, (hs _).2 (.inl rfl), rfl⟩, ⟨pillowLift u, (hs _).2 (.inr rfl), rfl⟩]
  have hup : kleinPoint ∘ vertices 4 = Function.update (kleinPoint ∘ vertices 2) 3
      (kleinPoint ((1 : ℂ) : OnePoint ℂ)) ∘ Equiv.swap (2 : Fin 4) 3 := by
    funext a
    fin_cases a <;> simp [vertices, Equiv.swap_apply_def]
  have hlo : kleinPoint ∘ vertices 3 = Function.update (kleinPoint ∘ vertices 1) 3
      (kleinPoint ((0 : ℂ) : OnePoint ℂ)) ∘ Equiv.swap (1 : Fin 4) 3 := by
    funext a
    fin_cases a <;> simp [vertices, Equiv.swap_apply_def]
  constructor
  · refine ⟨?_, fun L _ L' _ h => hinj L L' h⟩
    rw [hR _ 2 4 isSolidIn_upper, show kleinPoint '' upper =
        insert (kleinPoint ((1 : ℂ) : OnePoint ℂ)) (range (kleinPoint ∘ vertices 2)) by
      rw [range_comp, ← image_insert_eq]
      congr 1
      ext p
      simp [upper, DoubledBall.flat, vertices]
      tauto, hup, EquivLike.range_comp]
    have hind : AffineIndependent ℝ (Function.update (kleinPoint ∘ vertices 2) 3
        (kleinPoint ((1 : ℂ) : OnePoint ℂ))) := by
      rw [← affineIndependent_equiv (Equiv.swap (2 : Fin 4) 3), ← hup]
      exact affineIndependent_vertices (by decide)
    refine isRegular_two (p := 1 / 3) (q := 2 / 3) (r := ![0, 1 / 6, 5 / 6, 0])
      (affineIndependent_vertices (by decide)) hind (by norm_num) (by norm_num) (by norm_num) rfl
      (by simp [Fin.sum_univ_four]; norm_num) (fun i => by fin_cases i <;> norm_num) ?_
    ext j
    fin_cases j <;> simp [Fin.sum_univ_four, vertices, kleinPoint, idealPointMatrix] <;> norm_num
  · refine ⟨?_, fun L _ L' _ h => hinj L L' h⟩
    rw [hR _ 1 3 isSolidIn_lower, show kleinPoint '' lower =
        insert (kleinPoint ((0 : ℂ) : OnePoint ℂ)) (range (kleinPoint ∘ vertices 1)) by
      rw [range_comp, ← image_insert_eq]
      congr 1
      ext p
      simp [lower, DoubledBall.flat, vertices]
      tauto, hlo, EquivLike.range_comp]
    have hind : AffineIndependent ℝ (Function.update (kleinPoint ∘ vertices 1) 3
        (kleinPoint ((0 : ℂ) : OnePoint ℂ))) := by
      rw [← affineIndependent_equiv (Equiv.swap (1 : Fin 4) 3), ← hlo]
      exact affineIndependent_vertices (by decide)
    refine isRegular_two (p := 5 / 6) (q := 1 / 6) (r := ![0, 2 / 3, 1 / 3, 0])
      (affineIndependent_vertices (by decide)) hind (by norm_num) (by norm_num) (by norm_num) rfl
      (by simp [Fin.sum_univ_four]; norm_num) (fun i => by fin_cases i <;> norm_num) ?_
    ext j
    fin_cases j <;> simp [Fin.sum_univ_four, vertices, kleinPoint, idealPointMatrix] <;> norm_num

/-- **Two pyramids with a pillow.** The five lifts fill the pyramids, and the flat one, solid in
neither, bridges their common quadrilateral. -/
theorem isFilled_pillow :
    IsFilled liftVertices {upper, lower} ∧
      ∃ L, IsBridge liftVertices upper lower [L] ∧ ¬IsPositiveTetrahedron (liftVertices L) := by
  obtain ⟨hUL, hLU⟩ := isBridge_values
  have h0 : ¬IsPositiveTetrahedron (liftVertices (pillowLift 0)) := fun h =>
    (isPositive_vertices 0).1 h rfl
  refine ⟨⟨?_, ?_, fun L => ?_⟩, _, hUL, h0⟩
  · rintro P (rfl | rfl)
    exacts [isTriangulatedCell_values.1, isTriangulatedCell_values.2]
  · rintro P (rfl | rfl) P' (rfl | rfl) hne -
    exacts [absurd rfl hne, ⟨_, hUL⟩, ⟨_, hLU⟩, absurd rfl hne]
  · have hne : upper ≠ lower := fun h => by
      have : ((I : ℂ) : OnePoint ℂ) ∈ lower := h ▸ mem_insert _ _
      simp [lower, DoubledBall.flat, Complex.ext_iff] at this
      norm_num at this
    have h3 : 3 ≤ (upper ∩ lower).ncard := by
      rw [inter_eq, ncard_range_of_injective DoubledBall.injective_flat, Nat.card_fin]
      norm_num
    have h5 : ∀ t : Fin 5, t = 0 ∨ (t = 2 ∨ t = 4) ∨ (t = 1 ∨ t = 3) := by decide
    rcases h5 L.tet with h | h | h
    · refine Or.inr ⟨upper, .inl rfl, lower, .inr rfl, hne, h3, _, hUL, ?_⟩
      rw [eq_pillowLift L, h]
      exact List.mem_singleton_self _
    · exact Or.inl ⟨upper, .inl rfl, (isSolidIn_upper L).2 h⟩
    · exact Or.inl ⟨lower, .inr rfl, (isSolidIn_lower L).2 h⟩

end FurtherTheory.PillowBall

end
