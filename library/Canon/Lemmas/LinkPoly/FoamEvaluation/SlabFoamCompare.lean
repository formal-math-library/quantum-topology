/-
Slab foams with the same colour matrix.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.CircleContract
import Canon.Lemmas.LinkPoly.FoamEvaluation.SlabFoamMatrix

/-!
# Comparing slab foams

The weight of a colouring of a closed foam depends on the Euler characteristics of its surfaces
and on the numbers of its positive circles.  So two slab foams between the same webs have the same
colour matrix if their colourings correspond with the same ends and numerators, their surfaces
have the same Euler characteristics, and moves that fix the two planes carry the circles of each
to those of the other, all circles reaching the planes.

* `GlFoam.Colouring.colourWeight_congr`: weights from surfaces and circles.
* `GlFoam.SlabFoam.positiveCircleCount_stack_stack_eq`: the circles between two fillings.
* `GlFoam.SlabFoam.colourMatrix_eq_of_maps`: the comparison.
-/

namespace GlFoam

open Triangulation

/-- Colourings with surfaces of the same Euler characteristics and as many positive circles have
the same weight. -/
theorem Colouring.colourWeight_congr {α β : Type} [DecidableEq α] [DecidableEq β] {N : ℕ}
    {F : Foam α} {F' : Foam β} (c : Colouring N F) (c' : Colouring N F')
    (hmono : ∀ i, eulerChar F.vertex (c.monochrome i) = eulerChar F'.vertex (c'.monochrome i))
    (hbi : ∀ i j, eulerChar F.vertex (c.bichrome i j) = eulerChar F'.vertex (c'.bichrome i j))
    (hcirc : ∀ i j, c.positiveCircleCount i j = c'.positiveCircleCount i j) :
    c.colourWeight = c'.colourWeight := by
  unfold Colouring.colourWeight Colouring.sign Colouring.denominator
  simp only [hmono, hbi, hcirc]

namespace SlabFoam

variable {N : ℕ} {Γ₀ Γ Γ' Γ₃ : PlaneWeb}

/-- The place of the middle foam in a stack of three. -/
noncomputable def middleStorey (v : (ℝ × ℝ) × ℝ) : (ℝ × ℝ) × ℝ := (v.1, (v.2 + 1) / 4)

/-- The middle storey by the squeezes. -/
theorem lowerHalf_comp_upperHalf : lowerHalf ∘ upperHalf = middleStorey := by
  funext v
  simp [lowerHalf, upperHalf, middleStorey]
  ring

section Sides

variable (F : SlabFoam Γ₀ Γ) (S : SlabFoam Γ Γ') (G : SlabFoam Γ' Γ₃)
  (d : Colouring N ((F.stack S).stack G).toFoam) (i j : Fin N)

/-- A circle side of a stack of three lies in one of them. -/
theorem circleSide_stack_stack_cases {s} (hs : d.IsCircleSide i j s) :
    (∃ u, (F.lowerColouring S ((F.stack S).lowerColouring G d)).IsCircleSide i j u ∧
      (edge F.vertex u).map (lowerHalf ∘ lowerHalf) = edge ((F.stack S).stack G).vertex s ∧
      (d.IsPositiveSide i j s ↔
        (F.lowerColouring S ((F.stack S).lowerColouring G d)).IsPositiveSide i j u)) ∨
    (∃ u, (F.upperColouring S ((F.stack S).lowerColouring G d)).IsCircleSide i j u ∧
      (edge S.vertex u).map middleStorey = edge ((F.stack S).stack G).vertex s) ∨
    ∃ u, ((F.stack S).upperColouring G d).IsCircleSide i j u ∧
      (edge G.vertex u).map upperHalf = edge ((F.stack S).stack G).vertex s ∧
      (d.IsPositiveSide i j s ↔
        ((F.stack S).upperColouring G d).IsPositiveSide i j u) := by
  rcases (F.stack S).stackSide_cases G s with ⟨u, rfl⟩ | ⟨u, rfl⟩
  · obtain ⟨k₁, k₂⟩ := circleSide_lowerSide (F.stack S) G d i j u
    rw [k₁] at hs
    rw [k₂, show edge ((F.stack S).stack G).vertex _ = _ from edge_lowerSide _ G u]
    rcases F.stackSide_cases S u with ⟨u, rfl⟩ | ⟨u, rfl⟩
    · obtain ⟨k₃, k₄⟩ := circleSide_lowerSide F S ((F.stack S).lowerColouring G d) i j u
      refine Or.inl ⟨u, k₃.1 hs, ?_, k₄⟩
      rw [show edge (F.stack S).vertex _ = _ from edge_lowerSide F S u, Sym2.map_map]
    · refine Or.inr (Or.inl ⟨u, (circleSide_upperSide F S _ i j u).1.1 hs, ?_⟩)
      rw [show edge (F.stack S).vertex _ = _ from edge_upperSide F S u, Sym2.map_map,
        lowerHalf_comp_upperHalf]
  · obtain ⟨k₁, k₂⟩ := circleSide_upperSide (F.stack S) G d i j u
    refine Or.inr (Or.inr ⟨u, k₁.1 hs, ?_, k₂⟩)
    rw [show edge ((F.stack S).stack G).vertex _ = _ from edge_upperSide _ G u]

/-- The circle sides of the three foams are circle sides of their stack. -/
theorem exists_circleSide_stack_stack :
    (∀ u, (F.lowerColouring S ((F.stack S).lowerColouring G d)).IsCircleSide i j u →
      ∃ s, d.IsCircleSide i j s ∧
        edge ((F.stack S).stack G).vertex s = (edge F.vertex u).map (lowerHalf ∘ lowerHalf) ∧
        (d.IsPositiveSide i j s ↔
          (F.lowerColouring S ((F.stack S).lowerColouring G d)).IsPositiveSide i j u)) ∧
    (∀ u, (F.upperColouring S ((F.stack S).lowerColouring G d)).IsCircleSide i j u →
      ∃ s, d.IsCircleSide i j s ∧
        edge ((F.stack S).stack G).vertex s = (edge S.vertex u).map middleStorey) ∧
    ∀ u, ((F.stack S).upperColouring G d).IsCircleSide i j u →
      ∃ s, d.IsCircleSide i j s ∧
        edge ((F.stack S).stack G).vertex s = (edge G.vertex u).map upperHalf ∧
        (d.IsPositiveSide i j s ↔
          ((F.stack S).upperColouring G d).IsPositiveSide i j u) := by
  refine ⟨fun u hu => ?_, fun u hu => ?_, fun u hu => ?_⟩
  · obtain ⟨a₁, b₁⟩ := circleSide_lowerSide F S ((F.stack S).lowerColouring G d) i j u
    obtain ⟨a₂, b₂⟩ := circleSide_lowerSide (F.stack S) G d i j (F.lowerSide S u)
    refine ⟨_, a₂.2 (a₁.2 hu), ((edge_lowerSide (F.stack S) G (F.lowerSide S u)).trans
      (congrArg (Sym2.map lowerHalf) (edge_lowerSide F S u))).trans ?_, b₂.trans b₁⟩
    rw [Sym2.map_map]
  · obtain ⟨a₁, -⟩ := circleSide_upperSide F S ((F.stack S).lowerColouring G d) i j u
    obtain ⟨a₂, -⟩ := circleSide_lowerSide (F.stack S) G d i j (F.upperSide S u)
    refine ⟨_, a₂.2 (a₁.2 hu), ((edge_lowerSide (F.stack S) G (F.upperSide S u)).trans
      (congrArg (Sym2.map lowerHalf) (edge_upperSide F S u))).trans ?_⟩
    rw [Sym2.map_map, lowerHalf_comp_upperHalf]
  · obtain ⟨a₂, b₂⟩ := circleSide_upperSide (F.stack S) G d i j u
    exact ⟨_, a₂.2 hu, edge_upperSide _ G u, b₂⟩

end Sides

/-- The heights outside the middle of three stacked foams. -/
theorem height_outer_stack_stack (F : SlabFoam Γ₀ Γ) (G : SlabFoam Γ' Γ₃) :
    (∀ u v, v ∈ (edge F.vertex u).map (lowerHalf ∘ lowerHalf) → v.2 ≤ 1 / 4 ∨ 1 / 2 ≤ v.2) ∧
      ∀ u v, v ∈ (edge G.vertex u).map upperHalf → v.2 ≤ 1 / 4 ∨ 1 / 2 ≤ v.2 := by
  refine ⟨fun u v hv => ?_, fun u v hv => ?_⟩ <;>
    obtain ⟨w, hw, rfl⟩ := Sym2.mem_map.1 hv
  · refine Or.inl ?_
    have : w.2 ≤ 1 := by
      rcases Sym2.mem_iff.1 hw with rfl | rfl
      · exact (F.height_mem u.1 u.2).2
      · exact (F.height_mem u.1 (u.2 + 1)).2
    simp only [Function.comp_apply, lowerHalf]
    linarith
  · refine Or.inr ?_
    have : 0 ≤ w.2 := by
      rcases Sym2.mem_iff.1 hw with rfl | rfl
      · exact (G.height_mem u.1 u.2).1
      · exact (G.height_mem u.1 (u.2 + 1)).1
    simp only [upperHalf]
    linarith

open Classical in
/-- A move of the slab that fixes the planes, carried to the middle of a stack of three. -/
noncomputable def middleMove (f : (ℝ × ℝ) × ℝ → (ℝ × ℝ) × ℝ) (v : (ℝ × ℝ) × ℝ) : (ℝ × ℝ) × ℝ :=
  if v.2 ≤ 1 / 4 ∨ 1 / 2 ≤ v.2 then v else middleStorey (f (v.1, 4 * v.2 - 1))

/-- The carried move on the middle storey. -/
theorem middleMove_middleStorey {f : (ℝ × ℝ) × ℝ → (ℝ × ℝ) × ℝ}
    (hf : ∀ v, (v.2 ≤ 0 ∨ 1 ≤ v.2) → f v = v) (v : (ℝ × ℝ) × ℝ) :
    middleMove f (middleStorey v) = middleStorey (f v) := by
  have e : ((middleStorey v).1, 4 * (middleStorey v).2 - 1) = v := by
    simp [middleStorey]
    ring_nf
  unfold middleMove
  rw [e]
  split_ifs with h
  · rw [hf v]
    simp only [middleStorey] at h
    rcases h with h | h
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
  · rfl

open Classical in
/-- **Circles between two fillings.**  Two slab foams with the same fillings give as many positive
circles if at each point of the planes at most one circle edge of either ends, their circles reach
the planes, and moves that fix the planes carry the circles of each into those of the other. -/
theorem positiveCircleCount_stack_stack_eq {S S' : SlabFoam Γ Γ'}
    (F : SlabFoam PlaneWeb.empty Γ) (G : SlabFoam Γ' PlaneWeb.empty)
    (d : Colouring N ((F.stack S).stack G).toFoam) (d' : Colouring N ((F.stack S').stack G).toFoam)
    (c : Colouring N S.toFoam) (c' : Colouring N S'.toFoam)
    (hc : F.upperColouring S ((F.stack S).lowerColouring G d) = c)
    (hc' : F.upperColouring S' ((F.stack S').lowerColouring G d') = c')
    (hlow : F.lowerColouring S ((F.stack S).lowerColouring G d) =
      F.lowerColouring S' ((F.stack S').lowerColouring G d'))
    (hupp : (F.stack S).upperColouring G d = (F.stack S').upperColouring G d') (i j : Fin N)
    (f g : (ℝ × ℝ) × ℝ → (ℝ × ℝ) × ℝ)
    (hf : ∀ v, (v.2 ≤ 0 ∨ 1 ≤ v.2) → f v = v) (hg : ∀ v, (v.2 ≤ 0 ∨ 1 ≤ v.2) → g v = v)
    (huniq : ∀ v, (v.2 ≤ 0 ∨ 1 ≤ v.2) → ∀ u u', c.IsCircleSide i j u → c.IsCircleSide i j u' →
      v ∈ edge S.vertex u → v ∈ edge S.vertex u' → edge S.vertex u = edge S.vertex u')
    (huniq' : ∀ v, (v.2 ≤ 0 ∨ 1 ≤ v.2) → ∀ u u', c'.IsCircleSide i j u →
      c'.IsCircleSide i j u' → v ∈ edge S'.vertex u → v ∈ edge S'.vertex u' →
        edge S'.vertex u = edge S'.vertex u')
    (hout : ∀ u, c.IsCircleSide i j u → ∃ w : (ℝ × ℝ) × ℝ,
      (w.2 ≤ 0 ∨ 1 ≤ w.2) ∧ (c.circleGraph i j).Reachable (tail S.vertex u) w)
    (hout' : ∀ u, c'.IsCircleSide i j u → ∃ w : (ℝ × ℝ) × ℝ,
      (w.2 ≤ 0 ∨ 1 ≤ w.2) ∧ (c'.circleGraph i j).Reachable (tail S'.vertex u) w)
    (hcarry : ∀ u, c.IsCircleSide i j u →
      (c'.circleGraph i j).Reachable (f (tail S.vertex u)) (f (head S.vertex u)))
    (hcarry' : ∀ u, c'.IsCircleSide i j u →
      (c.circleGraph i j).Reachable (g (tail S'.vertex u)) (g (head S'.vertex u))) :
    d.positiveCircleCount i j = d'.positiveCircleCount i j := by
  have side : ∀ {S S' : SlabFoam Γ Γ'} (d : Colouring N ((F.stack S).stack G).toFoam)
      (d' : Colouring N ((F.stack S').stack G).toFoam)
      (c : Colouring N S.toFoam) (c' : Colouring N S'.toFoam),
      F.upperColouring S ((F.stack S).lowerColouring G d) = c →
      F.upperColouring S' ((F.stack S').lowerColouring G d') = c' →
      F.lowerColouring S ((F.stack S).lowerColouring G d) =
        F.lowerColouring S' ((F.stack S').lowerColouring G d') →
      (F.stack S).upperColouring G d = (F.stack S').upperColouring G d' →
      ∀ f : (ℝ × ℝ) × ℝ → (ℝ × ℝ) × ℝ, (∀ v, (v.2 ≤ 0 ∨ 1 ≤ v.2) → f v = v) →
      (∀ v, (v.2 ≤ 0 ∨ 1 ≤ v.2) → ∀ u u', c.IsCircleSide i j u → c.IsCircleSide i j u' →
        v ∈ edge S.vertex u → v ∈ edge S.vertex u' → edge S.vertex u = edge S.vertex u') →
      (∀ u, c.IsCircleSide i j u → ∃ w : (ℝ × ℝ) × ℝ,
        (w.2 ≤ 0 ∨ 1 ≤ w.2) ∧ (c.circleGraph i j).Reachable (tail S.vertex u) w) →
      (∀ u, c.IsCircleSide i j u →
        (c'.circleGraph i j).Reachable (f (tail S.vertex u)) (f (head S.vertex u))) →
      (∀ s, d.IsCircleSide i j s → (d'.circleGraph i j).Reachable
          (middleMove f (tail ((F.stack S).stack G).vertex s))
          (middleMove f (head ((F.stack S).stack G).vertex s))) ∧
      (∀ s, d.IsCircleSide i j s → ∃ v ∈ {v : (ℝ × ℝ) × ℝ | v.2 ≤ 1 / 4 ∨ 1 / 2 ≤ v.2},
        (d.circleGraph i j).Reachable (tail ((F.stack S).stack G).vertex s) v) ∧
      ∀ v : (ℝ × ℝ) × ℝ, (v.2 ≤ 1 / 4 ∨ 1 / 2 ≤ v.2) → d.PositiveAt i j v →
        d'.PositiveAt i j v := by
    intro S S' d d' c c' hc hc' hlow hupp f hf huniq hout hcarry
    subst hc hc'
    obtain ⟨lo, hi⟩ := height_outer_stack_stack F G
    obtain ⟨qlow, qmid, qupp⟩ := exists_circleSide_stack_stack F S' G d' i j
    obtain ⟨-, pmid, -⟩ := exists_circleSide_stack_stack F S G d i j
    have adj : ∀ {S : SlabFoam Γ Γ'} (d : Colouring N ((F.stack S).stack G).toFoam) (s) (e),
        d.IsCircleSide i j s → edge ((F.stack S).stack G).vertex s = e →
        ∀ a b, s(a, b) = e → (d.circleGraph i j).Reachable a b := by
      rintro S d s _ hs rfl a b hab
      have hadj := (d.circleGraph_adj hs).reachable
      rcases Sym2.eq_iff.1 hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [hadj, hadj.symm]
    have up : ∀ {S : SlabFoam Γ Γ'} (d : Colouring N ((F.stack S).stack G).toFoam),
        ∀ {v w}, ((F.upperColouring S ((F.stack S).lowerColouring G d)).circleGraph i j).Reachable
          v w → (d.circleGraph i j).Reachable (middleStorey v) (middleStorey w) := by
      intro S d v w hr
      obtain ⟨-, mid, -⟩ := exists_circleSide_stack_stack F S G d i j
      rw [SimpleGraph.reachable_iff_reflTransGen] at hr
      induction hr with
      | refl => exact SimpleGraph.Reachable.refl _
      | @tail v w _ hadj ih =>
        obtain ⟨⟨u, hu, he⟩, -⟩ := (SimpleGraph.fromEdgeSet_adj _).1 hadj
        obtain ⟨s, hs, hse⟩ := mid u hu
        refine ih.trans (adj d s _ hs hse _ _ ?_)
        rw [he, Sym2.map_mk]
    have ends : ∀ (s : ((F.stack S).stack G).Side) e,
        edge ((F.stack S).stack G).vertex s = e →
        s(tail ((F.stack S).stack G).vertex s, head ((F.stack S).stack G).vertex s) = e :=
      fun s e he => he
    have fixed : ∀ {v : (ℝ × ℝ) × ℝ}, (v.2 ≤ 1 / 4 ∨ 1 / 2 ≤ v.2) → middleMove f v = v :=
      fun hv => if_pos hv
    refine ⟨fun s hs => ?_, fun s hs => ?_, fun v hv hpv => ?_⟩
    · rcases circleSide_stack_stack_cases F S G d i j hs with
        ⟨u, hu, he, -⟩ | ⟨u, hu, he⟩ | ⟨u, hu, he, -⟩
      · obtain ⟨s', hs', he', -⟩ := qlow u (hlow ▸ hu)
        have hh := ends s _ he.symm
        rw [fixed (lo u _ (hh ▸ Sym2.mem_mk_left _ _)),
          fixed (lo u _ (hh ▸ Sym2.mem_mk_right _ _))]
        exact adj d' s' _ hs' he' _ _ hh
      · have k := up d' (hcarry u hu)
        rw [← middleMove_middleStorey hf, ← middleMove_middleStorey hf] at k
        rcases Sym2.eq_iff.1 ((ends s _ he.symm).trans (Sym2.map_mk _ _ _)) with
          ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩ <;> rw [e₁, e₂]
        exacts [k, k.symm]
      · obtain ⟨s', hs', he', -⟩ := qupp u (hupp ▸ hu)
        have hh := ends s _ he.symm
        rw [fixed (hi u _ (hh ▸ Sym2.mem_mk_left _ _)),
          fixed (hi u _ (hh ▸ Sym2.mem_mk_right _ _))]
        exact adj d' s' _ hs' he' _ _ hh
    · rcases circleSide_stack_stack_cases F S G d i j hs with
        ⟨u, -, he, -⟩ | ⟨u, hu, he⟩ | ⟨u, -, he, -⟩
      · exact ⟨_, lo u _ (ends s _ he.symm ▸ Sym2.mem_mk_left _ _), SimpleGraph.Reachable.refl _⟩
      · obtain ⟨w, hw, hr⟩ := hout u hu
        refine ⟨middleStorey w, ?_, SimpleGraph.Reachable.trans ?_ (up d hr)⟩
        · simp only [Set.mem_ofPred_eq, middleStorey]
          rcases hw with hw | hw
          · exact Or.inl (by linarith)
          · exact Or.inr (by linarith)
        · have k := adj d s _ hs he.symm
          rcases Sym2.eq_iff.1 ((ends s _ he.symm).trans (Sym2.map_mk _ _ _)) with
            ⟨e₁, -⟩ | ⟨e₁, -⟩ <;> rw [e₁]
          exact k _ _ (by rw [edge, Sym2.map_mk, Sym2.eq_swap])
      · exact ⟨_, hi u _ (ends s _ he.symm ▸ Sym2.mem_mk_left _ _), SimpleGraph.Reachable.refl _⟩
    · obtain ⟨s, hs, hp, hsv⟩ := hpv
      have hd : ((F.stack S).stack G).toFoam.IsClosed := isClosed_of_empty _
      have memv : ∀ s : ((F.stack S).stack G).Side,
          (tail ((F.stack S).stack G).vertex s = v ∨ head ((F.stack S).stack G).vertex s = v) →
          v ∈ edge ((F.stack S).stack G).vertex s := fun s hh =>
        Sym2.mem_iff.2 (hh.imp Eq.symm Eq.symm)
      let IsMiddle := fun e : Sym2 ((ℝ × ℝ) × ℝ) => ∃ u,
        (F.upperColouring S ((F.stack S).lowerColouring G d)).IsCircleSide i j u ∧
          (edge S.vertex u).map middleStorey = e
      have one : ∀ e e', IsMiddle e → IsMiddle e' → v ∈ e → v ∈ e' → e = e' := by
        rintro _ _ ⟨u, hu, rfl⟩ ⟨u', hu', rfl⟩ hve hve'
        obtain ⟨w, hw, rfl⟩ := Sym2.mem_map.1 hve
        obtain ⟨w', hw', e⟩ := Sym2.mem_map.1 hve'
        obtain rfl : w' = w := by
          simp only [middleStorey, Prod.mk.injEq] at e
          exact Prod.ext e.1 (by linarith [e.2])
        refine congrArg _ (huniq w' ?_ u u' hu hu' hw hw')
        simp only [middleStorey] at hv
        rcases hv with hv | hv
        · exact Or.inl (by linarith)
        · exact Or.inr (by linarith)
      obtain ⟨s', hs', hp', hv', hnm⟩ : ∃ s', d.IsCircleSide i j s' ∧
          d.IsPositiveSide i j s' ∧ v ∈ edge ((F.stack S).stack G).vertex s' ∧
          ¬ IsMiddle (edge ((F.stack S).stack G).vertex s') := by
        by_cases hm : IsMiddle (edge ((F.stack S).stack G).vertex s)
        · obtain ⟨s', hs', hne, hsv'⟩ := d.exists_other_circleSide hd hs hsv
          exact ⟨s', hs', d.isPositiveSide_of_point hd hs hs' hp hsv hsv', memv s' hsv',
            fun hm' => hne (one _ _ hm' hm (memv s' hsv') (memv s hsv))⟩
        · exact ⟨s, hs, hp, memv s hsv, hm⟩
      have found : ∀ e, v ∈ e → (∃ t, d'.IsCircleSide i j t ∧
          edge ((F.stack S').stack G).vertex t = e ∧ d'.IsPositiveSide i j t) →
          d'.PositiveAt i j v := by
        rintro _ hve ⟨t, ht, rfl, htp⟩
        exact ⟨t, ht, htp, (Sym2.mem_iff.1 hve).imp Eq.symm Eq.symm⟩
      rcases circleSide_stack_stack_cases F S G d i j hs' with
        ⟨u, hu, he, hiff⟩ | ⟨u, hu, he⟩ | ⟨u, hu, he, hiff⟩
      · obtain ⟨t, ht, hte, htp⟩ := qlow u (hlow ▸ hu)
        exact found _ (he ▸ hv') ⟨t, ht, hte, htp.2 (hlow ▸ hiff.1 hp')⟩
      · exact absurd ⟨u, hu, he⟩ hnm
      · obtain ⟨t, ht, hte, htp⟩ := qupp u (hupp ▸ hu)
        exact found _ (he ▸ hv') ⟨t, ht, hte, htp.2 (hupp ▸ hiff.1 hp')⟩
  obtain ⟨hfs, hA, hpq⟩ := side d d' c c' hc hc' hlow hupp f hf huniq hout hcarry
  obtain ⟨hgs, hA', hqp⟩ :=
    side d' d c' c hc' hc hlow.symm hupp.symm g hg huniq' hout' hcarry'
  exact d.positiveCircleCount_eq_of_maps d' (isClosed_of_empty _) (isClosed_of_empty _) _
    (middleMove f) (middleMove g) (fun v hv => if_pos hv) (fun v hv => if_pos hv) hfs hgs hA hA'
    fun v hv => ⟨hpq v hv, hqp v hv⟩

open Classical in
/-- **Comparison.**  Slab foams whose colourings correspond with the same ends, numerators and
Euler characteristics, and with circles that moves fixing the planes carry into one another, have
the same colour matrix. -/
theorem colourMatrix_eq_of_maps {S S' : SlabFoam Γ Γ'}
    (σ : Colouring N S.toFoam ≃ Colouring N S'.toFoam)
    (hb : ∀ c, S'.bottomPigments (σ c) = S.bottomPigments c)
    (ht : ∀ c, S'.topPigments (σ c) = S.topPigments c)
    (hnum : ∀ c, S'.numerator (σ c) = S.numerator c)
    (hmono : ∀ c i, eulerChar S'.vertex ((σ c).monochrome i) =
      eulerChar S.vertex (c.monochrome i))
    (hbi : ∀ c i j, eulerChar S'.vertex ((σ c).bichrome i j) =
      eulerChar S.vertex (c.bichrome i j))
    (f g : Colouring N S.toFoam → Fin N → Fin N → (ℝ × ℝ) × ℝ → (ℝ × ℝ) × ℝ)
    (hf : ∀ c i j v, (v.2 ≤ 0 ∨ 1 ≤ v.2) → f c i j v = v)
    (hg : ∀ c i j v, (v.2 ≤ 0 ∨ 1 ≤ v.2) → g c i j v = v)
    (huniq : ∀ (c : Colouring N S.toFoam) i j, ∀ v : (ℝ × ℝ) × ℝ, (v.2 ≤ 0 ∨ 1 ≤ v.2) → ∀ u u',
      c.IsCircleSide i j u → c.IsCircleSide i j u' → v ∈ edge S.vertex u →
        v ∈ edge S.vertex u' → edge S.vertex u = edge S.vertex u')
    (huniq' : ∀ c i j, ∀ v : (ℝ × ℝ) × ℝ, (v.2 ≤ 0 ∨ 1 ≤ v.2) → ∀ u u',
      (σ c).IsCircleSide i j u → (σ c).IsCircleSide i j u' → v ∈ edge S'.vertex u →
        v ∈ edge S'.vertex u' → edge S'.vertex u = edge S'.vertex u')
    (hout : ∀ (c : Colouring N S.toFoam) i j, ∀ u, c.IsCircleSide i j u → ∃ w : (ℝ × ℝ) × ℝ,
      (w.2 ≤ 0 ∨ 1 ≤ w.2) ∧ (c.circleGraph i j).Reachable (tail S.vertex u) w)
    (hout' : ∀ c i j, ∀ u, (σ c).IsCircleSide i j u → ∃ w : (ℝ × ℝ) × ℝ,
      (w.2 ≤ 0 ∨ 1 ≤ w.2) ∧ ((σ c).circleGraph i j).Reachable (tail S'.vertex u) w)
    (hcarry : ∀ c i j, ∀ u, c.IsCircleSide i j u →
      ((σ c).circleGraph i j).Reachable (f c i j (tail S.vertex u))
        (f c i j (head S.vertex u)))
    (hcarry' : ∀ c i j, ∀ u, (σ c).IsCircleSide i j u →
      (c.circleGraph i j).Reachable (g c i j (tail S'.vertex u)) (g c i j (head S'.vertex u))) :
    colourMatrix N S = colourMatrix N S' := by
  funext γ γ'
  unfold colourMatrix
  refine Finset.sum_equiv σ (fun c => by simp [hb c, ht c]) fun c _ => ?_
  rw [hnum c]
  congr 1
  by_cases hfill : FoamBetween.IsFillable (S.bottomPigments c) ∧
      FoamBetween.IsFillable (S.topPigments c)
  · obtain ⟨F, G₀, c₀, e₁⟩ := id hfill.1
    obtain ⟨F₁, G, c₁, e₂⟩ := id hfill.2
    set x := F.lowerColouring G₀ c₀
    set z := F₁.upperColouring G c₁
    have e₂' : S.topPigments c = G.bottomPigments z :=
      e₂.symm.trans (F₁.topPigments_lowerColouring G c₁)
    have glue : ∀ {T : SlabFoam Γ Γ'} (y : Colouring N T.toFoam),
        F.topPigments x = T.bottomPigments y → T.topPigments y = G.bottomPigments z →
        ∃ d : Colouring N ((F.toSlab.stack T).stack G.toSlab).toFoam,
          F.toSlab.lowerColouring T ((F.toSlab.stack T).lowerColouring G.toSlab d) = x ∧
          F.toSlab.upperColouring T ((F.toSlab.stack T).lowerColouring G.toSlab d) = y ∧
          (F.toSlab.stack T).upperColouring G.toSlab d = z := by
      intro T y ey ey'
      obtain ⟨hl, hr⟩ := restrict_glueColouring F.toSlab T x y ey
      refine ⟨(F.toSlab.stack T).glueColouring G.toSlab (F.toSlab.glueColouring T x y ey) z
        (by rw [topPigments_stack, hr]; exact ey'), ?_⟩
      obtain ⟨hl', hr'⟩ := restrict_glueColouring (F.toSlab.stack T) G.toSlab
        (F.toSlab.glueColouring T x y ey) z (by rw [topPigments_stack, hr]; exact ey')
      exact ⟨(congrArg (F.toSlab.lowerColouring T) hl').trans hl,
        (congrArg (F.toSlab.upperColouring T) hl').trans hr, hr'⟩
    obtain ⟨d, dx, dy, dz⟩ := glue c e₁ e₂'
    obtain ⟨d', dx', dy', dz'⟩ := glue (σ c) (e₁.trans (hb c).symm) ((ht c).trans e₂')
    have k := colourWeight_stack_stack F S G d (by rw [dy]; exact hfill.1)
      (by rw [dy]; exact hfill.2)
    have k' := colourWeight_stack_stack F S' G d' (by rw [dy', hb c]; exact hfill.1)
      (by rw [dy', ht c]; exact hfill.2)
    rw [dx, dy, dz] at k
    rw [dx', dy', dz'] at k'
    have hw : d.colourWeight = d'.colourWeight := by
      refine d.colourWeight_congr d' (fun i => ?_) (fun i k => ?_) fun i k =>
        positiveCircleCount_stack_stack_eq F.toSlab G.toSlab d d' c (σ c) dy dy'
          (dx.trans dx'.symm) (dz.trans dz'.symm) i k (f c i k) (g c i k) (hf c i k) (hg c i k)
          (huniq c i k) (huniq' c i k) (hout c i k) (hout' c i k) (hcarry c i k) (hcarry' c i k)
      · rw [eulerChar_monochrome_stack, eulerChar_monochrome_stack, eulerChar_monochrome_stack,
          eulerChar_monochrome_stack, topPigments_stack, topPigments_stack, dx, dy, dz, dx', dy',
          dz', hmono c i, ht c]
      · rw [eulerChar_bichrome_stack, eulerChar_bichrome_stack, eulerChar_bichrome_stack,
          eulerChar_bichrome_stack, topPigments_stack, topPigments_stack, dx, dy, dz, dx', dy',
          dz', hbi c i k, ht c]
    rw [k, k'] at hw
    exact mul_left_cancel₀ ((FoamBetween.lowerWeight_ne_zero_iff F x).2 (e₁.symm ▸ hfill.1))
      (mul_right_cancel₀ ((FoamBetween.upperWeight_ne_zero_iff G z).2 (e₂' ▸ hfill.2)) hw)
  · rw [transferWeight, dif_neg hfill, transferWeight, dif_neg (by rwa [hb c, ht c])]

end SlabFoam

end GlFoam
