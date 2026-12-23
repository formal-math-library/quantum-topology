/-
The links of the vertices of two stacked foams.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.CollarStar
import Canon.Lemmas.LinkPoly.FoamEvaluation.StackEmbedded

/-!
# Links in a stack

Off the middle plane a vertex of a stack keeps the star it had in its foam.  A vertex in the
middle plane lies over an end point of the common web; its star consists of two collar stars glued
along the segments there, and the two turns about the upright edge are inverse to each other by
the right-hand rule, the one edge pointing down and the other up.

* `GlFoam.FoamBetween.stack_link`: every vertex of a stack has the link of a point of a foam.
* `GlFoam.FoamBetween.stack_compatible`: the cyclic orders around every vertex are compatible.
-/

namespace GlFoam

open Triangulation

namespace Triangulation.IsTransport

variable {α β : Type} [DecidableEq α] [DecidableEq β] {T T' : ℕ}
  {vertex : Fin T → Fin 3 → α} {next : Fin T × Fin 3 → Fin T × Fin 3}
  {vertex' : Fin T' → Fin 3 → β} {next' : Fin T' × Fin 3 → Fin T' × Fin 3}
  {ι : Fin T → Fin T'} {φ : α → β}

omit [DecidableEq α] [DecidableEq β] in
/-- Darts at an edge are mapped to darts at the image edge, and only these. -/
theorem isDartAt_map (h : IsTransport vertex next vertex' next' ι φ) {t : Fin T} {v w : α}
    {d : (Fin T × Fin 3) × Bool} :
    IsDartAt vertex' (ι t) (φ v) (φ w) (mapDart ι d) ↔ IsDartAt vertex t v w d := by
  simp only [IsDartAt, h.dartPoint_map]
  simp only [mapDart, h.edge_map, h.inj_index.eq_iff, h.inj_point.eq_iff]
  rw [← Sym2.map_mk, (Sym2.map.injective h.inj_point).eq_iff]

/-- A turn from one given triangle to another at an edge with a full end is transported. -/
theorem turnsTo_iff_map (h : IsTransport vertex next vertex' next' ι φ) {t₁ t₂ : Fin T} {v w : α}
    (hfull : IsFull vertex' ι φ w)
    (hF : ∀ d y, IsDartAt vertex t₁ v w d →
      (TurnsTo vertex next d y ↔ IsDartAt vertex t₂ v w y))
    {d y : (Fin T' × Fin 3) × Bool} (hd : IsDartAt vertex' (ι t₁) (φ v) (φ w) d) :
    TurnsTo vertex' next' d y ↔ IsDartAt vertex' (ι t₂) (φ v) (φ w) y := by
  obtain ⟨⟨⟨t, k⟩, b⟩, rfl⟩ : ∃ d₀, mapDart ι d₀ = d :=
    ⟨((t₁, d.1.2), d.2), Prod.ext (Prod.ext hd.1.symm rfl) rfl⟩
  have hd₀ := h.isDartAt_map.1 hd
  have hw : w ∈ edge vertex ((t, k), b).1 := hd₀.2.2 ▸ Sym2.mem_mk_right _ _
  constructor
  · intro hy
    obtain ⟨y₀, rfl⟩ := h.exists_mapDart hw hfull hy.2.1
    exact h.isDartAt_map.2 ((hF _ _ hd₀).1 ((h.turnsTo_map hw hfull).1 hy))
  · intro hy
    obtain ⟨y₀, rfl⟩ : ∃ y₀, mapDart ι y₀ = y :=
      ⟨((t₂, y.1.2), y.2), Prod.ext (Prod.ext hy.1.symm rfl) rfl⟩
    exact (h.turnsTo_map hw hfull).2 ((hF _ _ hd₀).2 (h.isDartAt_map.1 hy))

end Triangulation.IsTransport

namespace FoamBetween

variable {Γ₀ Γ₁ Γ₂ : PlaneWeb} (F : FoamBetween Γ₀ Γ₁) (G : FoamBetween Γ₁ Γ₂)

/-- The lower foam sits in the stack. -/
theorem isTransport_lower : IsTransport F.vertex F.prev (F.stackVertex G) (F.stackNext G)
    (Fin.castAdd G.numTriangles) lowerHalf :=
  ⟨Fin.castAdd_injective _ _, lowerHalf_injective,
    fun t k => by rw [F.stackVertex_castAdd G], fun s => F.stackNext_lowerSide G s⟩

/-- The upper foam sits in the stack. -/
theorem isTransport_upper : IsTransport G.vertex G.prev (F.stackVertex G) (F.stackNext G)
    (Fin.natAdd F.numTriangles) upperHalf :=
  ⟨Fin.natAdd_injective _ _, upperHalf_injective,
    fun t k => by rw [F.stackVertex_natAdd G], fun s => F.stackNext_upperSide G s⟩

/-- Below the middle plane all triangles of the stack come from the lower foam. -/
theorem isFull_lower {v : Space} (h0 : 0 ≤ v.2) (h1 : v.2 < 1) :
    IsFull (F.stackVertex G) (Fin.castAdd G.numTriangles) lowerHalf v := by
  intro t ht
  induction t using Fin.addCases with
  | left t => exact ⟨t, rfl⟩
  | right t =>
    rw [F.stackVertex_natAdd G] at ht
    obtain ⟨k, hk⟩ := ht
    have := (heights_of_lowerHalf_eq ⟨h0, h1.le⟩ (G.height_mem t k) hk.symm).1
    linarith

/-- Above the middle plane all triangles of the stack come from the upper foam. -/
theorem isFull_upper {v : Space} (h0 : 0 < v.2) (h1 : v.2 ≤ 1) :
    IsFull (F.stackVertex G) (Fin.natAdd F.numTriangles) upperHalf v := by
  intro t ht
  induction t using Fin.addCases with
  | right t => exact ⟨t, rfl⟩
  | left t =>
    rw [F.stackVertex_castAdd G] at ht
    obtain ⟨k, hk⟩ := ht
    have := (heights_of_lowerHalf_eq (F.height_mem t k) ⟨h0.le, h1⟩ hk).2.1
    linarith

/-- A vertex of the lower foam in the upper plane lies over an end point of its web. -/
theorem nonempty_segmentsAt {t : Fin F.numTriangles} {k : Fin 3} (hk : (F.vertex t k).2 = 1) :
    Nonempty (Γ₁.SegmentsAt (F.vertex t k).1) := by
  rcases F.exists_segment_upper t with h | ⟨e, he⟩
  · exact absurd hk (h k)
  · exact ⟨⟨e, (he k hk).imp Eq.symm Eq.symm⟩⟩

/-- A vertex of the upper foam in the lower plane lies over an end point of its web. -/
theorem nonempty_segmentsAt_lower {t : Fin G.numTriangles} {k : Fin 3}
    (hk : (G.vertex t k).2 = 0) : Nonempty (Γ₁.SegmentsAt (G.vertex t k).1) := by
  rcases G.exists_segment_lower t with h | ⟨e, he⟩
  · exact absurd hk (h k)
  · exact ⟨⟨e, (he k hk).imp Eq.symm Eq.symm⟩⟩

/-- A point of the middle plane over an end point of the common web has the link of an interior
point, with compatible cyclic orders. -/
theorem stack_middle {p : ℝ × ℝ} (hp : Nonempty (Γ₁.SegmentsAt p)) :
    IsInteriorLink (linkGraph (F.stackVertex G) (p, 1 / 2)) ∧
      IsCompatibleAt (F.stackVertex G) (F.stackNext G) (p, 1 / 2) := by
  classical
  obtain ⟨ε, ⟨hε0, hε1⟩, fanF, hfanF, hcovF⟩ := F.upper_collar
  obtain ⟨δ, ⟨hδ0, hδ1⟩, fanG, hfanG, hcovG⟩ := G.lower_collar
  obtain ⟨topF, sideF, hF⟩ := exists_isCollarStar fanF Γ₁.tail Γ₁.head
    (fun _ => Or.inl ⟨rfl, rfl⟩) (z := 1) (z' := 1 - ε) (by linarith)
    (fun e j => (hfanF e j).2) hcovF p
  obtain ⟨topG, sideG, hG⟩ := exists_isCollarStar fanG Γ₁.head Γ₁.tail
    (fun _ => Or.inr ⟨rfl, rfl⟩) (z := 0) (z' := δ) (by linarith)
    (fun e j => (hfanG e j).2) hcovG p
  have hE := Γ₁.card_segmentsAt hp
  obtain ⟨f, hf, hfne, hf3⟩ := hF.exists_turn F.embedded hE
  obtain ⟨g, hg, hgne, hg3⟩ := hG.exists_turn G.embedded hE
  -- one edge points down and the other up, so the turns are inverse
  have hgf : ∀ e, g (f e) = e := by
    intro e
    by_contra hne
    rcases hE with h2 | h3
    · have := Finset.card_le_univ ({g (f e), f e, e} : Finset (Γ₁.SegmentsAt p))
      rw [Finset.card_insert_of_notMem (by simp [hgne (f e), hne]),
        Finset.card_pair (hfne e), h2] at this
      omega
    · obtain ⟨hffe, hoF⟩ := hf3 h3 e
      obtain ⟨hgge, hoG⟩ := hg3 h3 (f e)
      have hall : ∀ x, x = e ∨ x = f e ∨ x = f (f e) := fun x => by
        have := Finset.eq_univ_of_card ({e, f e, f (f e)} : Finset (Γ₁.SegmentsAt p)) (by
          rw [Finset.card_insert_of_notMem (by simp [(hfne e).symm, hffe.symm]),
            Finset.card_pair (hfne (f e)).symm, h3])
        have hx := Finset.mem_univ x
        rw [← this] at hx
        simpa using hx
      have e1 : g (f e) = f (f e) := by
        rcases hall (g (f e)) with h | h | h
        · exact absurd h hne
        · exact absurd h (hgne _)
        · exact h
      have e2 : g (g (f e)) = e := by
        rcases hall (g (g (f e))) with h | h | h
        · exact h
        · exact absurd h hgge
        · rw [e1] at h
          exact absurd h (hgne _)
      rw [e1] at hoG
      rw [e1] at e2
      rw [e2] at hoG
      simp only [Prod.mk_sub_mk, sub_self, sub_zero] at hoF hoG
      exact not_rightHandOrder_up_down hδ0 (by linarith : (1 - ε) - 1 < (0 : ℝ))
        hoG.rotate.rotate hoF
  let σ : Equiv.Perm (Γ₁.SegmentsAt p) := Equiv.ofBijective f
    ⟨(Function.LeftInverse.injective hgf),
      Finite.injective_iff_surjective.1 (Function.LeftInverse.injective hgf)⟩
  have hσ : ∀ e, σ.symm e = g e := fun e =>
    (hgf (σ.symm e)).symm.trans (congrArg g (σ.apply_symm_apply e))
  let ν : GluedPoint (Γ₁.SegmentsAt p) → Space := fun
    | .inl s => cond s (upperHalf (p, δ)) (lowerHalf (p, 1 - ε))
    | .inr (.inl e) => (Γ₁.farEnd e, 1 / 2)
    | .inr (.inr (s, e)) => cond s (upperHalf (Γ₁.segmentMiddle e.1, (0 + δ) / 2))
        (lowerHalf (Γ₁.segmentMiddle e.1, (1 + (1 - ε)) / 2))
  have hlow : lowerHalf (p, 1) = (p, 1 / 2) := rfl
  have hupp : upperHalf (p, 0) = (p, 1 / 2) := by simp [upperHalf]
  have hν : Function.Injective ν := by
    rintro ((_ | _) | a | ⟨_ | _, a⟩) ((_ | _) | b | ⟨_ | _, b⟩) he <;>
      simp [ν, lowerHalf, upperHalf] at he ⊢
    all_goals first
      | linarith [he.2]
      | linarith
      | exact Γ₁.farEnd_injective he
      | exact Subtype.ext (Γ₁.segmentMiddle_injective he)
  have hstar : IsGluedStar (F.stackVertex G) (p, 1 / 2) ν
      (fun s e => cond s (Fin.natAdd F.numTriangles (topG e)) (Fin.castAdd G.numTriangles (topF e)))
      (fun s e => cond s (Fin.natAdd F.numTriangles (sideG e))
        (Fin.castAdd G.numTriangles (sideF e))) := by
    refine ⟨F.stackVertex_injective G, hν, ?_, ?_, ?_, ?_⟩
    · rintro ((_ | _) | a | ⟨_ | _, a⟩) h <;> simp [ν, lowerHalf, upperHalf] at h
      all_goals first
        | linarith [h.2]
        | linarith
        | exact Γ₁.farEnd_ne a h
    · rintro (_ | _) e <;> simp only [cond_true, cond_false]
      · rw [(F.isTransport_lower G).range_map, hF.range_top, Set.image_insert_eq,
          Set.image_pair, hlow]
        rfl
      · rw [(F.isTransport_upper G).range_map, hG.range_top, Set.image_insert_eq,
          Set.image_pair, hupp]
        simp [ν, upperHalf]
    · rintro (_ | _) e <;> simp only [cond_true, cond_false]
      · rw [(F.isTransport_lower G).range_map, hF.range_side, Set.image_insert_eq,
          Set.image_pair, hlow]
        rfl
      · rw [(F.isTransport_upper G).range_map, hG.range_side, Set.image_insert_eq,
          Set.image_pair, hupp]
        rfl
    · intro t ht
      induction t using Fin.addCases with
      | left t =>
        rw [(F.isTransport_lower G).range_map, ← hlow, lowerHalf_injective.mem_set_image] at ht
        obtain ⟨e, he⟩ := hF.exhaust t ht
        exact ⟨false, e, he.imp (congrArg (Fin.castAdd G.numTriangles))
          (congrArg (Fin.castAdd G.numTriangles))⟩
      | right t =>
        rw [(F.isTransport_upper G).range_map, ← hupp, upperHalf_injective.mem_set_image] at ht
        obtain ⟨e, he⟩ := hG.exhaust t ht
        exact ⟨true, e, he.imp (congrArg (Fin.natAdd F.numTriangles))
          (congrArg (Fin.natAdd F.numTriangles))⟩
  refine ⟨hstar.isInteriorLink hE, hstar.isCompatibleAt hE σ fun s e d y hd => ?_⟩
  cases s
  · rw [← hlow] at hd ⊢
    exact (F.isTransport_lower G).turnsTo_iff_map
      (F.isFull_lower G (by linarith : (0 : ℝ) ≤ 1 - ε) (by linarith : 1 - ε < (1 : ℝ))) (hf e) hd
  · rw [← hupp] at hd ⊢
    simp only [cond_true, hσ] at hd ⊢
    exact (F.isTransport_upper G).turnsTo_iff_map
      (F.isFull_upper G (v := (p, δ)) hδ0 hδ1.le) (hg e) hd

/-- Every vertex of the stack is a point of one of the two foams off the middle plane or a point
over an end point of the common web in it. -/
theorem stack_points_cases {v : Space} (hv : v ∈ points (F.stackVertex G)) :
    (∃ w ∈ points F.vertex, w.2 < 1 ∧ lowerHalf w = v) ∨
      (∃ w ∈ points G.vertex, 0 < w.2 ∧ upperHalf w = v) ∨
      ∃ p, Nonempty (Γ₁.SegmentsAt p) ∧ v = (p, 1 / 2) := by
  obtain ⟨⟨t, k⟩, -, hk⟩ := Finset.mem_image.1 hv
  induction t using Fin.addCases with
  | left t =>
    simp only [F.stackVertex_castAdd G] at hk
    rcases (F.height_mem t k).2.lt_or_eq with h | h
    · exact Or.inl ⟨_, Finset.mem_image.2 ⟨(t, k), Finset.mem_univ _, rfl⟩, h, hk⟩
    · exact Or.inr (Or.inr ⟨_, F.nonempty_segmentsAt h, by rw [← hk, lowerHalf, h]⟩)
  | right t =>
    simp only [F.stackVertex_natAdd G] at hk
    rcases (G.height_mem t k).1.lt_or_eq with h | h
    · exact Or.inr (Or.inl ⟨_, Finset.mem_image.2 ⟨(t, k), Finset.mem_univ _, rfl⟩, h, hk⟩)
    · exact Or.inr (Or.inr ⟨_, G.nonempty_segmentsAt_lower h.symm,
        by rw [← hk, upperHalf, ← h, zero_add]⟩)

/-- Every vertex of the stack has the link of a point of a foam. -/
theorem stack_link : ∀ v ∈ points (F.stackVertex G),
    IsInteriorLink (linkGraph (F.stackVertex G) v) ∨
      IsBoundaryLink (linkGraph (F.stackVertex G) v) := by
  intro v hv
  rcases F.stack_points_cases G hv with ⟨w, hw, h, rfl⟩ | ⟨w, hw, h, rfl⟩ | ⟨p, hp, rfl⟩
  · exact (F.isTransport_lower G).link_map (F.isFull_lower G (F.mem_slab w hw).1 h) (F.link w hw)
  · exact (F.isTransport_upper G).link_map (F.isFull_upper G h (G.mem_slab w hw).2) (G.link w hw)
  · exact Or.inl (F.stack_middle G hp).1

/-- The cyclic orders around every vertex of the stack are compatible. -/
theorem stack_compatible : ∀ v ∈ points (F.stackVertex G),
    IsCompatibleAt (F.stackVertex G) (F.stackNext G) v := by
  intro v hv
  rcases F.stack_points_cases G hv with ⟨w, hw, h, rfl⟩ | ⟨w, hw, h, rfl⟩ | ⟨p, hp, rfl⟩
  · exact (F.isTransport_lower G).compatible_map (F.isFull_lower G (F.mem_slab w hw).1 h)
      (F.compatible w hw)
  · exact (F.isTransport_upper G).compatible_map (F.isFull_upper G h (G.mem_slab w hw).2)
      (G.compatible w hw)
  · exact (F.stack_middle G hp).2

end FoamBetween

end GlFoam
