/-
Stacking slab foams.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.SlabFoamLaws

/-!
# The composite of two slab foams

A vertex of a stack of slab foams off the middle plane keeps the star it had.  One in the middle
plane lies over an end point of the common web: its star is made of two collar stars, and as both
foams are right-handed at the upright edge there, one edge pointing down and the other up, their
turns are inverse to each other.  So the stack is again a slab foam.

* `GlFoam.SlabFoam.stack_link`, `GlFoam.SlabFoam.stack_compatible`: the laws at the vertices.
* `GlFoam.SlabFoam.stack`: the composite, which is that of foams between webs for such foams.
-/

namespace GlFoam

open Triangulation

namespace SlabFoam

variable {Γ₀ Γ₁ Γ₂ : PlaneWeb} (F : SlabFoam Γ₀ Γ₁) (G : SlabFoam Γ₁ Γ₂)

/-- The vertices of a triangle of the lower foam in the stack. -/
theorem stackVertex_castAdd (t : Fin F.numTriangles) :
    F.stackVertex G (Fin.castAdd G.numTriangles t) = fun k => lowerHalf (F.vertex t k) := by
  simp [stackVertex]

/-- The vertices of a triangle of the upper foam in the stack. -/
theorem stackVertex_natAdd (t : Fin G.numTriangles) :
    F.stackVertex G (Fin.natAdd F.numTriangles t) = fun k => upperHalf (G.vertex t k) := by
  simp [stackVertex]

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
    have := (FoamBetween.heights_of_lowerHalf_eq ⟨h0, h1.le⟩ (G.height_mem t k) hk.symm).1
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
    have := (FoamBetween.heights_of_lowerHalf_eq (F.height_mem t k) ⟨h0.le, h1⟩ hk).2.1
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
  obtain ⟨f, hf, hfne, hf3⟩ := hF.exists_turn_of_rightHandOrder
    (fun s hs he => F.rightHand s hs ⟨(p, 1), he ▸ Sym2.mem_mk_left _ _, Or.inr rfl⟩) hE
  obtain ⟨g, hg, hgne, hg3⟩ := hG.exists_turn_of_rightHandOrder
    (fun s hs he => G.rightHand s hs ⟨(p, 0), he ▸ Sym2.mem_mk_left _ _, Or.inl rfl⟩) hE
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

/-- The stacked foams lie in the slab. -/
theorem stack_mem_slab : ∀ v ∈ points (F.stackVertex G), v.2 ∈ Set.Icc (0 : ℝ) 1 := by
  intro v hv
  obtain ⟨⟨t, k⟩, -, rfl⟩ := Finset.mem_image.1 hv
  induction t using Fin.addCases with
  | left t =>
    have h := F.height_mem t k
    simp only [stackVertex_castAdd, lowerHalf, Set.mem_Icc] at h ⊢
    constructor <;> linarith [h.1, h.2]
  | right t =>
    have h := G.height_mem t k
    simp only [stackVertex_natAdd, upperHalf, Set.mem_Icc] at h ⊢
    constructor <;> linarith [h.1, h.2]

/-- Near the lower plane the stacked foams are the collar of the lower foam, squeezed. -/
theorem stack_lower_collar : ∃ ε ∈ Set.Ioo (0 : ℝ) 1,
    ∃ fan : Fin Γ₀.numEdges × Fin 4 → Fin (F.numTriangles + G.numTriangles),
      (∀ e j, F.stackLabel G (fan (e, j)) = Γ₀.thickness e ∧
        ∃ r, ∀ k, F.stackVertex G (fan (e, j)) (k + r) =
          collarFan (Γ₀.head e) (Γ₀.tail e) 0 ε j k) ∧
      ∀ t k, (F.stackVertex G t k).2 = 0 → t ∈ Set.range fan := by
  obtain ⟨ε, hε, fan, hfan, hfan'⟩ := F.lower_collar
  refine ⟨ε / 2, ⟨by linarith [hε.1], by linarith [hε.1, hε.2]⟩,
    fun x => Fin.castAdd G.numTriangles (fan x), fun e j => ?_, fun t k hk => ?_⟩
  · obtain ⟨ht, r, hr⟩ := hfan e j
    refine ⟨(Fin.append_left _ _ _).trans ht, r, fun k => ?_⟩
    rw [stackVertex_castAdd]
    simp only [hr]
    have h := collarFan_map (fun x => x / 2) (fun x y => by ring) (Γ₀.head e) (Γ₀.tail e) 0 ε j k
    simp only [zero_div] at h
    exact h
  · induction t using Fin.addCases with
    | left t =>
      obtain ⟨x, rfl⟩ := hfan' t k (by simpa [stackVertex_castAdd, lowerHalf] using hk)
      exact ⟨x, rfl⟩
    | right t =>
      have h := G.height_mem t k
      simp only [stackVertex_natAdd, upperHalf, Set.mem_Icc] at h hk
      linarith [h.1]

/-- Near the upper plane the stacked foams are the collar of the upper foam, squeezed. -/
theorem stack_upper_collar : ∃ ε ∈ Set.Ioo (0 : ℝ) 1,
    ∃ fan : Fin Γ₂.numEdges × Fin 4 → Fin (F.numTriangles + G.numTriangles),
      (∀ e j, F.stackLabel G (fan (e, j)) = Γ₂.thickness e ∧
        ∃ r, ∀ k, F.stackVertex G (fan (e, j)) (k + r) =
          collarFan (Γ₂.tail e) (Γ₂.head e) 1 (1 - ε) j k) ∧
      ∀ t k, (F.stackVertex G t k).2 = 1 → t ∈ Set.range fan := by
  obtain ⟨ε, hε, fan, hfan, hfan'⟩ := G.upper_collar
  refine ⟨ε / 2, ⟨by linarith [hε.1], by linarith [hε.1, hε.2]⟩,
    fun x => Fin.natAdd F.numTriangles (fan x), fun e j => ?_, fun t k hk => ?_⟩
  · obtain ⟨ht, r, hr⟩ := hfan e j
    refine ⟨(Fin.append_right _ _ _).trans ht, r, fun k => ?_⟩
    rw [stackVertex_natAdd]
    simp only [hr]
    have h := collarFan_map (fun x => (x + 1) / 2) (fun x y => by ring) (Γ₂.tail e) (Γ₂.head e)
      1 (1 - ε) j k
    simp only [show ((1 : ℝ) + 1) / 2 = 1 by norm_num,
      show ((1 : ℝ) - ε + 1) / 2 = 1 - ε / 2 by ring] at h
    exact h
  · induction t using Fin.addCases with
    | right t =>
      obtain ⟨x, rfl⟩ := hfan' t k (by
        simp only [stackVertex_natAdd, upperHalf] at hk; linarith)
      exact ⟨x, rfl⟩
    | left t =>
      have h := F.height_mem t k
      simp only [stackVertex_castAdd, lowerHalf, Set.mem_Icc] at h hk
      linarith [h.2]

/-- A boundary side of the stacked foams does not lie in the middle plane. -/
theorem stack_boundary_mem_planes (s : Fin (F.numTriangles + G.numTriangles) × Fin 3)
    (hs : IsBoundary (F.stackVertex G) s) :
    ((tail (F.stackVertex G) s).2 = 0 ∧ (head (F.stackVertex G) s).2 = 0) ∨
      ((tail (F.stackVertex G) s).2 = 1 ∧ (head (F.stackVertex G) s).2 = 1) := by
  classical
  obtain ⟨t, k⟩ := s
  -- a side in the middle plane has a partner in the other foam
  have hno : ∀ s', edge (F.stackVertex G) s' = edge (F.stackVertex G) (t, k) → s' = (t, k) := by
    intro s' h'
    refine Finset.card_le_one.1 (le_of_eq hs) s' ?_ (t, k) ?_ <;> simp [sidesAlong, h']
  induction t using Fin.addCases with
  | left t =>
    have hb : IsBoundary F.vertex (t, k) := by
      refine Finset.card_eq_one.2 ⟨(t, k), Finset.eq_singleton_iff_unique_mem.2
        ⟨by simp [sidesAlong], fun x hx => ?_⟩⟩
      have h' := hno (Fin.castAdd G.numTriangles x.1, x.2) (by
        have hx' : edge F.vertex x = edge F.vertex (t, k) := (Finset.mem_filter.1 hx).2
        simp only [edge, tail, head, stackVertex_castAdd] at hx' ⊢
        rcases Sym2.eq_iff.1 hx' with ⟨a, b⟩ | ⟨a, b⟩
        · rw [a, b]
        · rw [a, b, Sym2.eq_swap])
      simp only [Prod.mk.injEq, Fin.castAdd_inj] at h'
      exact Prod.ext h'.1 h'.2
    rcases F.boundary_mem_planes (t, k) hb with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · left
      simp only [tail, head, stackVertex_castAdd, lowerHalf] at h1 h2 ⊢
      rw [h1, h2]; norm_num
    · exfalso
      simp only [tail, head] at h1 h2
      rcases F.exists_segment_upper t with hn | ⟨e, he⟩
      · exact hn k h1
      obtain ⟨ε, hε, fan, hfan, -⟩ := G.lower_collar
      obtain ⟨-, r, hr⟩ := hfan e 0
      have e1 : (F.vertex t k).1 ≠ (F.vertex t (k + 1)).1 := fun h => by
        have := F.vertex_injective t (Prod.ext h (h1.trans h2.symm))
        omega
      have h' := hno (Fin.natAdd F.numTriangles (fan (e, 0)), 0 + r) (by
        have hr0 := hr 0
        have hr1 := hr 1
        simp only [edge, tail, head, stackVertex_natAdd, stackVertex_castAdd]
        rw [hr0, show 0 + r + 1 = 1 + r by omega, hr1]
        simp only [lowerHalf, upperHalf, h1, h2, (collarFan_first _ _ _ _).1,
          (collarFan_first _ _ _ _).2, zero_add]
        rcases he k h1 with a | a <;> rcases he (k + 1) h2 with b | b
        · exact absurd (a.trans b.symm) e1
        · rw [a, b, Sym2.eq_swap]
        · rw [a, b]
        · exact absurd (a.trans b.symm) e1)
      have := congrArg Fin.val (congrArg Prod.fst h')
      simp at this
      omega
  | right t =>
    have hb : IsBoundary G.vertex (t, k) := by
      refine Finset.card_eq_one.2 ⟨(t, k), Finset.eq_singleton_iff_unique_mem.2
        ⟨by simp [sidesAlong], fun x hx => ?_⟩⟩
      have h' := hno (Fin.natAdd F.numTriangles x.1, x.2) (by
        have hx' : edge G.vertex x = edge G.vertex (t, k) := (Finset.mem_filter.1 hx).2
        simp only [edge, tail, head, stackVertex_natAdd] at hx' ⊢
        rcases Sym2.eq_iff.1 hx' with ⟨a, b⟩ | ⟨a, b⟩
        · rw [a, b]
        · rw [a, b, Sym2.eq_swap])
      simp only [Prod.mk.injEq, Fin.natAdd_inj] at h'
      exact Prod.ext h'.1 h'.2
    rcases G.boundary_mem_planes (t, k) hb with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exfalso
      simp only [tail, head] at h1 h2
      rcases G.exists_segment_lower t with hn | ⟨e, he⟩
      · exact hn k h1
      obtain ⟨ε, hε, fan, hfan, -⟩ := F.upper_collar
      obtain ⟨-, r, hr⟩ := hfan e 0
      have e1 : (G.vertex t k).1 ≠ (G.vertex t (k + 1)).1 := fun h => by
        have := G.vertex_injective t (Prod.ext h (h1.trans h2.symm))
        omega
      have h' := hno (Fin.castAdd G.numTriangles (fan (e, 0)), 0 + r) (by
        have hr0 := hr 0
        have hr1 := hr 1
        simp only [edge, tail, head, stackVertex_natAdd, stackVertex_castAdd]
        rw [hr0, show 0 + r + 1 = 1 + r by omega, hr1]
        simp only [lowerHalf, upperHalf, h1, h2, (collarFan_first _ _ _ _).1,
          (collarFan_first _ _ _ _).2, zero_add]
        rcases he k h1 with a | a <;> rcases he (k + 1) h2 with b | b
        · exact absurd (a.trans b.symm) e1
        · rw [a, b]
        · rw [a, b, Sym2.eq_swap]
        · exact absurd (a.trans b.symm) e1)
      have := congrArg Fin.val (congrArg Prod.fst h')
      simp at this
      omega
    · right
      simp only [tail, head, stackVertex_natAdd, upperHalf] at h1 h2 ⊢
      rw [h1, h2]; norm_num

/-- At a binding of the stack that leaves an outer plane the facets follow each other by the right
hand, as they do in the foam it comes from. -/
theorem stack_rightHand (s : Fin (F.numTriangles + G.numTriangles) × Fin 3)
    (hs : IsThick (F.stackVertex G) (F.stackNext G) s)
    (hv : ∃ v ∈ edge (F.stackVertex G) s, v.2 = 0 ∨ v.2 = 1) :
    RightHandOrder (tail (F.stackVertex G) s - head (F.stackVertex G) s)
      (F.stackVertex G s.1 (s.2 + 2) - head (F.stackVertex G) s)
      (F.stackVertex G (F.stackNext G s).1 ((F.stackNext G s).2 + 2) - head (F.stackVertex G) s)
      (F.stackVertex G (F.stackNext G (F.stackNext G s)).1
        ((F.stackNext G (F.stackNext G s)).2 + 2) - head (F.stackVertex G) s) := by
  have hpos : ∀ x : ℝ, 0 < x / 2 ↔ 0 < x := fun x => by constructor <;> intro <;> linarith
  obtain ⟨v, hv, hv'⟩ := hv
  rcases F.stackSide_cases G s with ⟨u, rfl⟩ | ⟨u, rfl⟩
  · rw [edge_lowerSide, Sym2.mem_map] at hv
    obtain ⟨w, hw, rfl⟩ := hv
    have := F.rightHand u ((F.isThick_lowerSide G u).1 hs) ⟨w, hw, by
      obtain h | h := hv' <;> simp only [lowerHalf] at h
      · exact Or.inl (by linarith)
      · have hb : w.2 ≤ 1 := by
          rcases Sym2.mem_iff.1 hw with rfl | rfl <;> exact (F.height_mem _ _).2
        linarith⟩
    rw [stackNext_lowerSide, stackNext_lowerSide]
    simp only [RightHandOrder, tail, head] at this ⊢
    simpa only [stackVertex_castAdd, det3_lowerHalf, hpos] using this
  · rw [edge_upperSide, Sym2.mem_map] at hv
    obtain ⟨w, hw, rfl⟩ := hv
    have := G.rightHand u ((F.isThick_upperSide G u).1 hs) ⟨w, hw, by
      obtain h | h := hv' <;> simp only [upperHalf] at h
      · have hb : 0 ≤ w.2 := by
          rcases Sym2.mem_iff.1 hw with rfl | rfl <;> exact (G.height_mem _ _).1
        linarith
      · exact Or.inr (by linarith)⟩
    rw [stackNext_upperSide, stackNext_upperSide]
    simp only [RightHandOrder, tail, head] at this ⊢
    simpa only [stackVertex_natAdd, det3_upperHalf, hpos] using this

/-- The thickness of a facet of a stack. -/
noncomputable def stackThickness : Facet (F.stackVertex G) → ℕ :=
  Quot.lift (F.stackLabel G) (F.stackLabel_eq_of_regularAdj G)

/-- The facet of a stack that contains a facet of the lower foam. -/
noncomputable def lowerPart : Facet F.vertex → Facet (F.stackVertex G) :=
  Quot.lift (fun t => facetOf (F.stackVertex G) (Fin.castAdd G.numTriangles t))
    fun _ _ h => Quot.sound (F.regularAdj_castAdd G h)

/-- The facet of a stack that contains a facet of the upper foam. -/
noncomputable def upperPart : Facet G.vertex → Facet (F.stackVertex G) :=
  Quot.lift (fun t => facetOf (F.stackVertex G) (Fin.natAdd F.numTriangles t))
    fun _ _ h => Quot.sound (F.regularAdj_natAdd G h)

/-- The facet of a stack around a facet of the lower foam has its thickness. -/
theorem stackThickness_lowerPart (f : Facet F.vertex) :
    F.thickness f = F.stackThickness G (F.lowerPart G f) := by
  induction f using Quot.ind with
  | _ t =>
    show F.thickness (F.toFoam.facet t) = F.stackLabel G (Fin.castAdd G.numTriangles t)
    rw [stackLabel, Fin.append_left]

/-- The facet of a stack around a facet of the upper foam has its thickness. -/
theorem stackThickness_upperPart (f : Facet G.vertex) :
    G.thickness f = F.stackThickness G (F.upperPart G f) := by
  induction f using Quot.ind with
  | _ t =>
    show G.thickness (G.toFoam.facet t) = F.stackLabel G (Fin.natAdd F.numTriangles t)
    rw [stackLabel, Fin.append_right]

open Classical in
/-- The decoration of a facet of a stack: the product of the decorations of the facets of the two
foams that lie in it. -/
noncomputable def stackDecoration (f : Facet (F.stackVertex G)) :
    MvPolynomial.symmetricSubalgebra (Fin (F.stackThickness G f)) ℤ :=
  (∏ᶠ (g : Facet F.vertex) (h : F.lowerPart G g = f),
      castDecoration ((F.stackThickness_lowerPart G g).trans (congrArg _ h)) (F.decoration g)) *
    ∏ᶠ (g : Facet G.vertex) (h : F.upperPart G g = f),
      castDecoration ((F.stackThickness_upperPart G g).trans (congrArg _ h)) (G.decoration g)

/-- The composite of two slab foams: the first squeezed into the lower half of the slab and the
second into the upper half, each facet decorated by the product of the decorations glued into
it. -/
noncomputable def stack : SlabFoam Γ₀ Γ₂ where
  numTriangles := F.numTriangles + G.numTriangles
  vertex := F.stackVertex G
  prev := F.stackNext G
  vertex_injective := F.stackVertex_injective G
  triangle_injective := F.stack_triangle_injective G
  sides_le := F.stack_sides_le G
  regular_opposite := F.stack_regular_opposite G
  prev_of_not_binding := F.stack_prev_of_not_binding G
  prev_of_binding := F.stack_prev_of_binding G
  exists_thick := F.stack_exists_thick G
  thickness := F.stackThickness G
  thickness_pos f := by induction f using Quot.ind with | _ t => exact F.stackLabel_pos G t
  flow := F.stack_flow G
  link := F.stack_link G
  compatible := F.stack_compatible G
  decoration := F.stackDecoration G
  mem_slab := F.stack_mem_slab G
  lower_collar := F.stack_lower_collar G
  upper_collar := F.stack_upper_collar G
  boundary_mem_planes := F.stack_boundary_mem_planes G
  rightHand := F.stack_rightHand G

/-- Stacking two foams between webs is stacking them as slab foams. -/
theorem toSlab_stack {Γ₀ Γ₁ Γ₂ : PlaneWeb} (F : FoamBetween Γ₀ Γ₁) (G : FoamBetween Γ₁ Γ₂) :
    (F.stack G).toSlab = F.toSlab.stack G.toSlab :=
  rfl

end SlabFoam

end GlFoam
