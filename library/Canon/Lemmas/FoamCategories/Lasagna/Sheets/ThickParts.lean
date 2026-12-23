/-
The parts of one thickness of pieces of foam.
-/
import Canon.Lemmas.FoamCategories.Lasagna.Sheets.Walls

/-!
# Parts of one thickness

The triangles of one thickness in a membrane foam are walls over the segments of this thickness
and, if it is that of the membrane, the membrane.  Stacks of pieces have the stacks of their parts.

* `FoamCat.thickPart`: the points of the triangles of one thickness.
* `FoamCat.thickPart_stackTiles`: stacks.
* `FoamCat.IsPolygonShaped.thickPart_eq_union`, `FoamCat.IsPolygonShaped.thickPart_eq`: membranes.
* `FoamCat.thickPart_downFoam_subset`: straight pieces.
* `FoamCat.IsRouted.thickRoad_two`: where two strands run together.
-/

open GlFoam FloerLinks

namespace FoamCat

variable {k : ℕ} {U : Set (ℝ × ℝ)} {Γ Γ' : PlaneWeb}

/-- The points of the triangles of thickness `k`. -/
def thickPart (k : ℕ) (P : Set ((Fin 3 → Space) × ℕ)) : Set Space :=
  ⋃ p ∈ {p ∈ P | p.2 = k}, convexHull ℝ (Set.range p.1)

/-- **The part of one thickness of a stack** is the stack of those parts. -/
theorem thickPart_stackTiles (P P' : Set ((Fin 3 → Space) × ℕ)) :
    thickPart k (stackTiles P P') = stackSet (thickPart k P) (thickPart k P') := by
  rw [stackSet_eq]
  refine subset_antisymm (Set.iUnion₂_subset ?_) (Set.union_subset ?_ ?_)
  · rintro _ ⟨⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩, hk⟩
    · simp only [(hull_halves p.1).1]
      exact (Set.image_mono (Set.subset_biUnion_of_mem
        (u := fun p : (Fin 3 → Space) × ℕ => convexHull ℝ (Set.range p.1))
        (show p ∈ {p ∈ P | p.2 = k} from ⟨hp, hk⟩))).trans Set.subset_union_left
    · simp only [(hull_halves p.1).2]
      exact (Set.image_mono (Set.subset_biUnion_of_mem
        (u := fun p : (Fin 3 → Space) × ℕ => convexHull ℝ (Set.range p.1))
        (show p ∈ {p ∈ P' | p.2 = k} from ⟨hp, hk⟩))).trans Set.subset_union_right
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨p, ⟨hp, hk⟩, hx⟩ := Set.mem_iUnion₂.1 hx
    refine Set.mem_iUnion₂.2 ⟨_, ⟨.inl ⟨p, hp, rfl⟩, hk⟩, ?_⟩
    simp only [(hull_halves p.1).1]
    exact ⟨x, hx, rfl⟩
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨p, ⟨hp, hk⟩, hx⟩ := Set.mem_iUnion₂.1 hx
    refine Set.mem_iUnion₂.2 ⟨_, ⟨.inr ⟨p, hp, rfl⟩, hk⟩, ?_⟩
    simp only [(hull_halves p.1).2]
    exact ⟨x, hx, rfl⟩

/-- The points of the segments of thickness `k` of a web inside a set. -/
def thickRoad (k : ℕ) (U : Set (ℝ × ℝ)) (Γ : PlaneWeb) : Set (ℝ × ℝ) :=
  ⋃ e ∈ {e : InnerEdge U Γ | Γ.thickness e = k}, segment ℝ (Γ.tail e) (Γ.head e)

/-- **If the segments run along two roads, those of thickness two are the common ones.** -/
theorem IsRouted.thickRoad_two {t : Fin 2 → Set ((ℝ × ℝ) × (ℝ × ℝ))} (ht : IsRouted U Γ t) :
    thickRoad 2 U Γ = road (t 0 ∩ t 1) := by
  have two : ∀ A : Set (Fin 2), A.ncard = 2 ↔ 0 ∈ A ∧ 1 ∈ A := fun A => by
    constructor
    · intro h
      have e : A = Set.univ := Set.eq_of_subset_of_ncard_le (Set.subset_univ _)
        (by rw [Set.ncard_univ, Nat.card_fin, h])
      simp [e]
    · rintro ⟨h₀, h₁⟩
      have e : A = Set.univ := Set.eq_univ_of_forall fun i => by
        fin_cases i
        exacts [h₀, h₁]
      rw [e, Set.ncard_univ, Nat.card_fin]
  refine subset_antisymm (Set.iUnion₂_subset fun e he => ?_) (Set.iUnion₂_subset ?_)
  · rw [Set.mem_ofPred_eq, ht.thickness e e.2.1 e.2.2, two] at he
    exact Set.subset_biUnion_of_mem (u := fun s : (ℝ × ℝ) × (ℝ × ℝ) => segment ℝ s.1 s.2)
      (show (Γ.tail e, Γ.head e) ∈ t 0 ∩ t 1 from he)
  · rintro s hs
    obtain ⟨e, h₁, h₂, rfl⟩ := ht.exists_edge 0 s hs.1
    refine Set.subset_biUnion_of_mem (u := fun e : InnerEdge U Γ =>
      segment ℝ (Γ.tail e) (Γ.head e)) (show (⟨e, h₁, h₂⟩ : InnerEdge U Γ) ∈ _ from ?_)
    rw [Set.mem_ofPred_eq, ht.thickness e h₁ h₂, two]
    exact hs

/-- **The part of one thickness of a membrane foam** consists of walls and perhaps the membrane. -/
theorem IsPolygonShaped.thickPart_eq_union {l m : ℕ} [NeZero l] {W : FoamBetween Γ Γ'}
    {Q : Fin l → ℝ × ℝ} {C : ℝ × ℝ} (hW : IsPolygonShaped W Q C m) (hU : Convex ℝ U)
    (hQ : m = k → (∀ j, Q j ∈ U) ∧ C ∈ U) (hΓ : IsClearOutside U Γ) (hΓ' : IsClearOutside U Γ') :
    thickPart k (localPieces U W) = thickRoad k U Γ ×ˢ Set.Icc (0 : ℝ) (1 / 2) ∪
      thickRoad k U Γ' ×ˢ Set.Icc (1 / 2 : ℝ) 1 ∪
        {x ∈ polygonFan Q C | m = k} ×ˢ {(1 / 2 : ℝ)} := by
  refine subset_antisymm (Set.iUnion₂_subset ?_) (Set.union_subset (Set.union_subset ?_ ?_) ?_)
  · rintro p ⟨hp, hk⟩
    rcases hW.hull_cases hU hΓ hΓ' hp with ⟨e, j, he, h⟩ | ⟨e, j, he, h⟩ | ⟨j, he, h⟩
    · rw [he]
      intro x hx
      obtain ⟨h₁, h₂⟩ := wall_proj hx
      rw [segment_symm] at h₁
      rw [segment_eq_Icc (by norm_num)] at h₂
      exact .inl (.inl ⟨Set.mem_iUnion₂.2 ⟨e, h.symm.trans hk, h₁⟩, h₂⟩)
    · rw [he]
      intro x hx
      obtain ⟨h₁, h₂⟩ := wall_proj hx
      rw [segment_symm, segment_eq_Icc (by norm_num)] at h₂
      exact .inl (.inr ⟨Set.mem_iUnion₂.2 ⟨e, h.symm.trans hk, h₁⟩, h₂⟩)
    · rw [he]
      exact fun x hx => .inr ⟨⟨Set.mem_iUnion.2 ⟨j, hx.1⟩, h.symm.trans hk⟩, hx.2⟩
  all_goals
    obtain ⟨φ, hφ⟩ := hW.exists_numbering
    have mem : ∀ t, (∀ i, (polygonVertex Γ Γ' Q C t i).1 ∈ U) → polygonLabel Γ Γ' l m t = k →
        convexHull ℝ (Set.range (polygonVertex Γ Γ' Q C t)) ⊆ thickPart k (localPieces U W) := by
      intro t ht hk x hx
      refine Set.mem_iUnion₂.2 ⟨(fun i => W.vertex (φ t) (i + 0),
        W.thickness (W.toFoam.facet (φ t))), ⟨⟨φ t, 0, by rwa [(hφ t).1], rfl, rfl⟩,
          (hφ t).2.trans hk⟩, ?_⟩
      rw [range_add (W.vertex (φ t)), (hφ t).1]
      exact hx
    rintro x ⟨h₁, h₂⟩
  · obtain ⟨e, he, h₁⟩ := Set.mem_iUnion₂.1 h₁
    obtain ⟨j, hj⟩ := Set.mem_iUnion.1 (prod_subset_iUnion_collarFan (Γ.head e) (Γ.tail e) 0
      (1 / 2) ⟨by rwa [segment_symm], by rwa [segment_eq_Icc (by norm_num)]⟩)
    refine mem (polygonLower Γ Γ' l (e, j)) (fun i => ?_) ?_ ?_
    · rw [polygonVertex_lower]
      exact hU.segment_subset e.2.2 e.2.1 (collarFan_mem_segment _ _ _ _ j i)
    · rw [polygonLabel_lower]
      exact he
    · rwa [polygonVertex_lower]
  · obtain ⟨e, he, h₁⟩ := Set.mem_iUnion₂.1 h₁
    obtain ⟨j, hj⟩ := Set.mem_iUnion.1 (prod_subset_iUnion_collarFan (Γ'.tail e) (Γ'.head e) 1
      (1 / 2) ⟨h₁, by rwa [segment_symm, segment_eq_Icc (by norm_num)]⟩)
    refine mem (polygonUpper Γ Γ' l (e, j)) (fun i => ?_) ?_ ?_
    · rw [polygonVertex_upper]
      exact hU.segment_subset e.2.1 e.2.2 (collarFan_mem_segment _ _ _ _ j i)
    · rw [polygonLabel_upper]
      exact he
    · rwa [polygonVertex_upper]
  · obtain ⟨h₁, hk⟩ := h₁
    obtain ⟨j, h₁⟩ := Set.mem_iUnion.1 h₁
    refine mem (polygonMembrane Γ Γ' j) (fun i => ?_) ((polygonLabel_membrane ..).trans hk) ?_
    · rw [polygonVertex_membrane]
      fin_cases i
      exacts [(hQ hk).1 j, (hQ hk).1 (j + 1), (hQ hk).2]
    · rw [polygonVertex_membrane, hull_membrane]
      exact ⟨h₁, h₂⟩

/-- **The part of another thickness than the membrane** consists of walls. -/
theorem IsPolygonShaped.thickPart_eq {l m : ℕ} [NeZero l] {W : FoamBetween Γ Γ'}
    {Q : Fin l → ℝ × ℝ} {C : ℝ × ℝ} (hW : IsPolygonShaped W Q C m) (hm : m ≠ k) (hU : Convex ℝ U)
    (hΓ : IsClearOutside U Γ) (hΓ' : IsClearOutside U Γ') :
    thickPart k (localPieces U W) = thickRoad k U Γ ×ˢ Set.Icc (0 : ℝ) (1 / 2) ∪
      thickRoad k U Γ' ×ˢ Set.Icc (1 / 2 : ℝ) 1 := by
  simpa [hm] using hW.thickPart_eq_union hU (fun h => absurd h hm) hΓ hΓ'

/-- The part of one thickness of a straight piece lies over the segments of this thickness. -/
theorem thickPart_downFoam_subset {parent : Fin Γ'.numEdges → Fin Γ.numEdges}
    (h : IsSubdivision Γ Γ' parent)
    (hends : ∀ e', Γ'.tail e' = Γ.tail (parent e') ∧ Γ'.head e' = Γ.head (parent e'))
    (hU : Convex ℝ U) (hΓ : IsClearOutside U Γ) :
    thickPart k (localPieces U h.downFoam) ⊆ thickRoad k U Γ ×ˢ Set.univ := by
  refine Set.iUnion₂_subset ?_
  rintro p ⟨⟨s, r, hall, h₁, h₂⟩, hk⟩
  obtain ⟨e, hseg, hmid, hl⟩ := exists_thickness_downFoam h hends s
  obtain ⟨e₀, -, hmid₀, hiff⟩ := exists_segment_downFoam_iff h hends hU hΓ s
  obtain rfl := Γ.segmentMiddle_injective (hmid₀.symm.trans hmid)
  rw [h₁, range_add]
  refine (convexHull_min ?_ ((convex_segment _ _).prod convex_univ)).trans
    (Set.prod_mono (Set.subset_biUnion_of_mem (u := fun e : InnerEdge U Γ =>
      segment ℝ (Γ.tail e) (Γ.head e)) (show (⟨e₀, hiff.1 hall⟩ : InnerEdge U Γ) ∈ _ from
        (hl.symm.trans h₂.symm).trans hk)) subset_rfl)
  rintro _ ⟨i, rfl⟩
  exact ⟨hseg i, trivial⟩

end FoamCat
