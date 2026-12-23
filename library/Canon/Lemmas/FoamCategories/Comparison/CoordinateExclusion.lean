/-
Exclusion of marks given by coordinates.
-/
import Canon.Lemmas.FoamCategories.Comparison.ContractMarks
import Canon.Lemmas.FoamCategories.Comparison.DiagramComplex
import Canon.Lemmas.FoamCategories.Comparison.RotationMarks

/-!
# Exclusion of marks given by coordinates

Two diagrams whose pieces on coordinates differ by arcs that can be left out have the same
homology of the complexes of their factors.

* `FoamCat.ColouredKR.CoordContracts`: the conditions on coordinates.
* `FoamCat.ColouredKR.sameTotal_factors`: the comparison of the two diagrams.
-/

namespace FoamCat.ColouredKR

open Diagram.Layered

variable {n : ℕ}

/-- A list whose image is a permutation of a given list can be permuted onto it. -/
theorem exists_perm_map {α β : Type*} (f : α → β) : ∀ {m : List β} {l : List α},
    (l.map f).Perm m → ∃ l', l.Perm l' ∧ l'.map f = m
  | [], l, h => ⟨[], by simp_all, rfl⟩
  | b :: m, l, h => by
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 (h.mem_iff.2 List.mem_cons_self)
    obtain ⟨u, v, rfl⟩ := List.append_of_mem ha
    rw [List.map_append, List.map_cons] at h
    have h' := (List.perm_cons (f a)).1 (List.perm_middle.symm.trans h)
    rw [← List.map_append] at h'
    obtain ⟨l', hl, e⟩ := exists_perm_map f h'
    exact ⟨a :: l', List.perm_middle.trans (hl.cons a), by rw [List.map_cons, e]⟩

/-- Tags can be put back. -/
theorem exists_tagged {α β γ : Type*} (f : α → β) : ∀ (L₀ : List (γ × β)) (l : List α),
    l.map f = L₀.map Prod.snd →
      ∃ L : List (γ × α), L.map Prod.snd = l ∧ L.map (Prod.map id f) = L₀
  | [], l, h => ⟨[], by simpa [eq_comm] using h, rfl⟩
  | c :: L₀, l, h => by
    obtain ⟨a, l', rfl, ha, hl⟩ := List.map_eq_cons_iff.1 h
    obtain ⟨L, h₁, h₂⟩ := exists_tagged f L₀ l' hl
    exact ⟨(c.1, a) :: L, by simp [h₁], by simp [h₂, ha]⟩

/-- The coordinates of a mark give its colour. -/
theorem colour_markCoord (D : LinkDiagram n) (v : Point D) :
    ((wordAt [] D.1 (markCoord D v).1)[(markCoord D v).2]?).map Strand.colour =
      some (pointColour D v) := by
  simp [markCoord, pointColour]

/-- The coordinates of a strand are those of a mark of its colour. -/
theorem exists_markCoord (D : LinkDiagram n) {i j c : ℕ} (hi : i ≤ D.1.length)
    (h : ((wordAt [] D.1 i)[j]?).map Strand.colour = some c) :
    ∃ u : Point D, markCoord D u = (i, j) ∧ pointColour D u = c := by
  obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.1 h
  obtain ⟨hj, rfl⟩ := List.getElem?_eq_some_iff.1 hz
  exact ⟨⟨⟨i, by omega⟩, ⟨j, hj⟩⟩, rfl, rfl⟩

/-- An arc is determined by the coordinates of its ends. -/
theorem arcCoord_injective (D : LinkDiagram n) : Function.Injective (arcCoord D) := by
  intro A B h
  simp only [arcCoord, Prod.mk.injEq] at h
  exact Subtype.ext (Prod.ext (markCoord_injective D h.1) (markCoord_injective D h.2))

/-- A crossing is determined by its data on coordinates. -/
theorem cornersCoord_injective (D : LinkDiagram n) : Function.Injective (cornersCoord D) := by
  rintro ⟨a, b, s, φ, hφ⟩ ⟨a', b', s', φ', hφ'⟩ h
  simp only [cornersCoord, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl, h⟩ := h
  obtain rfl : φ = φ' := funext fun j => markCoord_injective D (congrFun h j)
  rfl

/-- The pieces of `D'` become those of `D` under `f` once the tagged arcs `L₀` are left out;
`g` is a section of `f` that misses the marks that go. -/
structure CoordContracts (D' D : LinkDiagram n) (L₀ : List (Bool × (ℕ × ℕ) × (ℕ × ℕ)))
    (R₀ : List ((ℕ × ℕ) × (ℕ × ℕ))) (f g : ℕ × ℕ → ℕ × ℕ) : Prop where
  /-- Every mark has an image of its colour. -/
  exists_image : ∀ v : Point D', ∃ u : Point D,
    markCoord D u = f (markCoord D' v) ∧ pointColour D u = pointColour D' v
  /-- Every mark has a lift. -/
  exists_lift : ∀ u : Point D, ∃ v : Point D',
    markCoord D' v = g (markCoord D u) ∧ f (g (markCoord D u)) = markCoord D u
  /-- The arcs split into those left out and the rest. -/
  arcs_perm : (rawArcs 0 D'.1).Perm (L₀.map Prod.snd ++ R₀)
  /-- The rest becomes the arcs of `D`. -/
  image_arcs : (R₀.map (Prod.map f f)).Perm (rawArcs 0 D.1)
  /-- The crossings become those of `D`. -/
  image_crossings : ((rawCrossings 0 D'.1).map fun C => (C.1, C.2.1, C.2.2.1, f ∘ C.2.2.2)).Perm
    (rawCrossings 0 D.1)
  /-- The ends of an arc left out have one image. -/
  merged : ∀ A ∈ L₀, f A.2.1 = f A.2.2
  /-- No arc left out is a loop. -/
  loop : ∀ A ∈ L₀, goneCoord A ≠ keptCoord A
  /-- A mark that has gone is not met again. -/
  order : L₀.Pairwise fun A B => goneCoord B ≠ goneCoord A ∧ keptCoord B ≠ goneCoord A
  /-- Every mark goes or is a lift. -/
  complete : ∀ v : Point D', markCoord D' v ∈ L₀.map goneCoord ∨
    g (f (markCoord D' v)) = markCoord D' v
  /-- Lifts do not go. -/
  disjoint : ∀ u : Point D, g (markCoord D u) ∉ L₀.map goneCoord

variable {k : Type} [Field k] [CharZero k]

/-- **Diagrams that differ by arcs left out have the same homology.** -/
theorem sameTotal_factors {D' D : LinkDiagram n} {L₀ : List (Bool × (ℕ × ℕ) × (ℕ × ℕ))}
    {R₀ : List ((ℕ × ℕ) × (ℕ × ℕ))} {f g : ℕ × ℕ → ℕ × ℕ} (h : CoordContracts D' D L₀ R₀ f g)
    (χ : ∀ a b (_positive : Bool) (t t' : CrossingState a b),
      (crossingWeb a b t).Space k →ₗ[k] (crossingWeb a b t').Space k)
    (hχ : ∀ a b positive t t', CrossingStep positive t t' →
      MarkedWeb.IsMorphism n (χ a b positive t t') 1) :
    SameTotal MarkedWeb.varDegree MarkedWeb.varDegree ((n : ℤ) + 1)
      (listFamily (factors k D' χ)) (listFamily (factors k D χ)) := by
  classical
  choose π hπc hπ using h.exists_image
  choose s hs hfs using h.exists_lift
  obtain ⟨l, hl, hl'⟩ := exists_perm_map (arcCoord D') (l := arcs D')
    (m := L₀.map Prod.snd ++ R₀) ((pieces_coord D').1 ▸ h.arcs_perm)
  obtain ⟨l₁, R, rfl, hl₁, hR⟩ := List.map_eq_append_iff.1 hl'
  obtain ⟨L, hL₁, hL⟩ := exists_tagged (arcCoord D') L₀ l₁ hl₁
  subst hL₁
  have hgone : ∀ A : Bool × Arc (pointColour D'),
      markCoord D' (goneMark A) = goneCoord (Prod.map id (arcCoord D') A) ∧
        markCoord D' (keptMark A) = keptCoord (Prod.map id (arcCoord D') A) := by
    rintro ⟨_ | _, A⟩ <;> exact ⟨rfl, rfl⟩
  have hmem : ∀ {A}, A ∈ L → Prod.map id (arcCoord D') A ∈ L₀ := fun hA =>
    hL ▸ List.mem_map_of_mem hA
  have hgones : L₀.map goneCoord = (L.map goneMark).map (markCoord D') := by
    rw [← hL, List.map_map, List.map_map]
    exact List.map_congr_left fun A _ => (hgone A).1.symm
  have hC : Contracts L π s := by
    refine ⟨fun y => markCoord_injective D ?_, fun A hA => markCoord_injective D ?_,
      fun A hA e => h.loop _ (hmem hA) ?_, ?_, fun v => ?_, fun y hy => h.disjoint y ?_⟩
    · rw [hπc, hs, hfs]
    · rw [hπc, hπc]
      exact h.merged _ (hmem hA)
    · rw [← (hgone A).1, ← (hgone A).2, e]
    · have ho := h.order
      rw [← hL, List.pairwise_map] at ho
      exact ho.imp fun {A B} hAB =>
        ⟨fun e => hAB.1 (by rw [← (hgone A).1, ← (hgone B).1, e]),
          fun e => hAB.2 (by rw [← (hgone A).1, ← (hgone B).2, e])⟩
    · rcases h.complete v with hv | hv
      · rw [hgones, List.mem_map_of_injective (markCoord_injective D')] at hv
        exact Or.inl hv
      · exact Or.inr (markCoord_injective D' (by rw [hs, hπc, hv]))
    · rw [hgones, ← hs]
      exact List.mem_map_of_mem hy
  let cornersFactor : Corners (pointColour D') → Factor k (Σ p, Fin (pointColour D' p)) := fun C =>
    Factor.ofCrossing n C.1 C.2.1 C.2.2.1 (χ C.1 C.2.1 C.2.2.1) C.2.2.2.1 C.2.2.2.2
  let F := R.map (Arc.factor k n) ++ (crossings D').map cornersFactor
  have hperm : (factors k D' χ).Perm (L.map (fun A => A.2.factor k n) ++ F) := by
    refine ((hl.map (Arc.factor k n)).append_right _).trans (List.Perm.of_eq ?_)
    simp [F, cornersFactor, List.append_assoc, Function.comp_def]
  have hmorph : ∀ (E : LinkDiagram n), ∀ G ∈ factors k E χ,
      ∃ w, G.IsMorphic MarkedWeb.varDegree ((n : ℤ) + 1) w := by
    intro E G hG
    rcases List.mem_append.1 hG with hG | hG <;> obtain ⟨A, -, rfl⟩ := List.mem_map.1 hG
    · exact ⟨_, Arc.isMorphic_factor n A⟩
    · exact ⟨_, Corners.isMorphic_factor n A (hχ _ _ _)⟩
  have hA : (R.map (Arc.push π hπ)).Perm (arcs D) := by
    refine (List.map_perm_map_iff (arcCoord_injective D)).1 ?_
    rw [(pieces_coord D).1]
    refine (List.Perm.of_eq ?_).trans h.image_arcs
    rw [← hR, List.map_map, List.map_map]
    exact List.map_congr_left fun A _ => Prod.ext (hπc _) (hπc _)
  have hX : ((crossings D').map (Corners.push π hπ)).Perm (crossings D) := by
    refine (List.map_perm_map_iff (cornersCoord_injective D)).1 ?_
    rw [(pieces_coord D).2]
    refine (List.Perm.of_eq ?_).trans h.image_crossings
    rw [← (pieces_coord D').2, List.map_map, List.map_map]
    exact List.map_congr_left fun C _ =>
      congrArg (fun φ => (C.1, C.2.1, C.2.2.1, φ)) (funext fun j => hπc _)
  have hlast : ((F.map (Factor.map · (pushHom k π hπ).toRingHom))).Perm (factors k D χ) := by
    refine (List.Perm.of_eq ?_).trans ((hA.map (Arc.factor k n)).append
      (hX.map fun C => Factor.ofCrossing n C.1 C.2.1 C.2.2.1 (χ C.1 C.2.1 C.2.2.1) C.2.2.2.1
        C.2.2.2.2))
    simp only [F, List.map_append, List.map_map]
    exact congrArg₂ (· ++ ·) (List.map_congr_left fun A _ => Arc.factor_map π hπ n A)
      (List.map_congr_left fun C _ => Factor.ofCrossing_map π hπ n _ _ _ _ _ _)
  exact ((sameTotal_perm hperm (hmorph D')).trans
    (sameTotal_contract L π s hC hπ F)).trans
      (sameTotal_perm hlast fun G hG => hmorph D G (hlast.mem_iff.1 hG))

end FoamCat.ColouredKR
