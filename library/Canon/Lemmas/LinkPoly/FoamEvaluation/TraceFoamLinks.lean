/-
The links of the straight foam of a subdivision.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.TraceFoamEdges
import Canon.Lemmas.LinkPoly.FoamEvaluation.TraceFoamEmbedded
import Canon.Lemmas.LinkPoly.FoamEvaluation.TraceFoamJunction
import Canon.Lemmas.LinkPoly.FoamEvaluation.TraceFoamRegular

/-!
# The links of the straight foam of a subdivision

The centre of a fan is a regular point whose link is the rim, a point in a bounding plane has a
star, a point at a level over an end of the web lies between two layers of walls, and a point
where two pieces of one segment follow each other has a circle of six arcs.

* `GlFoam.IsSubdivision.straight_laws`: every vertex has the link of a point of a foam, with
  compatible cyclic orders.
-/

namespace GlFoam

open Triangulation

/-- A circle of six arcs. -/
def hexagonChart : LinkChart (Fin 6) (Fin 6) where
  node x := if x.2 then x.1 else x.1 + 1
  turn x := if x.2 then (x.1 - 1, false) else (x.1 + 1, true)

/-- The laws of the circle of six arcs. -/
theorem hexagonChart_laws :
    IsInteriorLink hexagonChart.graph ∧ ChartLaws hexagonChart ∧
      ∀ x, (hexagonChart.endsWith x).card ≠ 3 := by
  have hs : hexagonChart.IsSound := by decide +kernel
  have hn : Function.Surjective hexagonChart.node := fun n => ⟨(n, true), rfl⟩
  exact ⟨LinkChart.InteriorCheck.isInteriorLink (root := (0 : Fin 6)) (m := 8) hexagonChart hn
      (by decide +kernel),
    ⟨hs, hn, LinkChart.RegionCheck.count hexagonChart (code := fun x => 2 * x.1.val + x.2.toNat)
      (k := 8) (by decide +kernel) (by decide +kernel)⟩, by decide +kernel⟩

namespace IsSubdivision

variable {Γ Γ' : PlaneWeb} {parent : Fin Γ'.numEdges → Fin Γ.numEdges} {rev : Bool}
  (h : IsSubdivision Γ Γ' parent)

include h

/-- The straight foam follows the right-hand rule. -/
theorem straight_isRightHanded :
    IsRightHanded (subdivisionVertex Γ Γ' parent rev)
      (rightHandNext (subdivisionVertex Γ Γ' parent rev)) :=
  ⟨subdivisionVertex_injective, next_of_binding_of_edgeShape subdivisionVertex_injective h.edgeShape,
    exists_thick_of_edgeShape subdivisionVertex_injective h.edgeShape,
    fun s hs => (thick_of_edgeShape subdivisionVertex_injective h.edgeShape s hs).2⟩

omit h in
/-- The corners of a triangle. -/
theorem range_cell (i : SubdivisionCell Γ Γ') :
    Set.range (subdivisionVertex Γ Γ' parent rev (subdivisionCell Γ Γ' i)) =
      {rimTail Γ Γ' rev i, rimHead Γ Γ' rev i, fanApex Γ Γ' rev (cellFan Γ Γ' parent i)} := by
  rw [subdivisionVertex_cell]
  ext x
  simp
  tauto

/-- No two triangles have the same corners. -/
theorem straight_triangle_injective : Function.Injective fun t =>
    Finset.univ.image (subdivisionVertex Γ Γ' parent rev t) := by
  intro t t' ht
  obtain ⟨i, rfl⟩ := (subdivisionCell Γ Γ').surjective t
  obtain ⟨j, rfl⟩ := (subdivisionCell Γ Γ').surjective t'
  have hr := congrArg (fun A : Finset ((ℝ × ℝ) × ℝ) => (A : Set ((ℝ × ℝ) × ℝ))) ht
  simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ, range_cell] at hr
  have key : ∀ a b : SubdivisionCell Γ Γ', ∀ v ∈ ({rimTail Γ Γ' rev b, rimHead Γ Γ' rev b,
      fanApex Γ Γ' rev (cellFan Γ Γ' parent b)} : Set _),
      (v = fanApex Γ Γ' rev (cellFan Γ Γ' parent a) →
        cellFan Γ Γ' parent a = cellFan Γ Γ' parent b) ∧
      ((v = rimTail Γ Γ' rev a ∨ v = rimHead Γ Γ' rev a) →
        v = rimTail Γ Γ' rev b ∨ v = rimHead Γ Γ' rev b) := by
    intro a b v hv
    obtain ⟨n₁, n₂⟩ := fanApex_ne_rim (rev := rev) (cellFan Γ Γ' parent a) b
    obtain ⟨m₁, m₂⟩ := fanApex_ne_rim (rev := rev) (cellFan Γ Γ' parent b) a
    rcases hv with hv | hv | hv
    · exact ⟨fun e => absurd (e.symm.trans hv) n₁, fun _ => Or.inl hv⟩
    · exact ⟨fun e => absurd (e.symm.trans hv) n₂, fun _ => Or.inr hv⟩
    · exact ⟨fun e => fanApex_injective (e.symm.trans hv), fun e => e.elim
        (fun e => absurd (hv.symm.trans e) m₁) fun e => absurd (hv.symm.trans e) m₂⟩
  have hf : cellFan Γ Γ' parent i = cellFan Γ Γ' parent j :=
    (key i j _ (hr ▸ Or.inr (Or.inr rfl))).1 rfl
  have h₁ := (key i j _ (hr ▸ Or.inl rfl)).2 (Or.inl rfl)
  have h₂ := (key i j _ (hr ▸ Or.inr (Or.inl rfl))).2 (Or.inr rfl)
  rcases h₁ with h₁ | h₁
  · exact congrArg _ (h.rim_inj hf (Or.inl h₁))
  rcases h₂ with h₂ | h₂
  swap
  · exact congrArg _ (h.rim_inj hf (Or.inr h₂))
  -- the rim of a fan has no two sides that are opposite
  exfalso
  have hinj := (subdivisionLevel_ne (rev := rev)).1
  rcases i with ⟨a, x⟩ | ⟨a, x⟩ | ⟨a, x⟩ | a <;> rcases j with ⟨b, y⟩ | ⟨b, y⟩ | ⟨b, y⟩ | b <;>
    simp only [cellFan, reduceCtorEq, Sum.inl.injEq, Sum.inr.injEq] at hf
  · subst hf
    have := (fan_ends Γ rev a).1
    fin_cases x <;> fin_cases y <;>
      simp [rimTail, rimHead, hinj.eq_iff, this, this.symm] at h₁ h₂
  · subst hf
    have := (fan_ends Γ' rev a).1
    fin_cases x <;> fin_cases y <;>
      simp [rimTail, rimHead, hinj.eq_iff, this, this.symm] at h₁ h₂
  · subst hf
    have := (fan_ends Γ rev a).1
    fin_cases x <;> fin_cases y <;>
      simp [rimTail, rimHead, hinj.eq_iff, this, this.symm] at h₁ h₂
  · fin_cases x <;> simp [rimTail, rimHead, hinj.eq_iff] at h₁ h₂
  · fin_cases y <;> simp [rimTail, rimHead, hinj.eq_iff] at h₁ h₂
  · obtain ⟨-, l₁, -⟩ := h.along_lt a
    obtain ⟨-, l₂, -⟩ := h.along_lt b
    simp [rimTail, rimHead] at h₁ h₂
    rw [← hf] at l₂
    cases rev <;> simp only [fanStart, fanFinish, cond_true, cond_false] at h₁ h₂ <;>
      rw [h₁, h₂] at l₁ <;> linarith

/-- The centre of a fan. -/
theorem straight_apex_laws {u : SubdivisionFan Γ Γ'} (hu : ∃ i, cellFan Γ Γ' parent i = u) :
    IsInteriorLink (linkGraph (subdivisionVertex Γ Γ' parent rev) (fanApex Γ Γ' rev u)) ∧
      IsCompatibleAt (subdivisionVertex Γ Γ' parent rev)
        (rightHandNext (subdivisionVertex Γ Γ' parent rev)) (fanApex Γ Γ' rev u) := by
  classical
  set V := subdivisionVertex Γ Γ' parent rev with hV
  set G := linkGraph V (fanApex Γ Γ' rev u)
  refine regularPoint_laws subdivisionVertex_injective h.straight_triangle_injective
    (fun s hs => ?_) ?_
  · obtain ⟨t, k⟩ := s
    obtain ⟨i, rfl⟩ := (subdivisionCell Γ Γ').surjective t
    obtain rfl | hk : k = 0 ∨ k ≠ 0 := em _
    · rw [edge, (rimSide_ends i).1, (rimSide_ends i).2, Sym2.mem_iff] at hs
      exact absurd hs (not_or.2 (fanApex_ne_rim u i))
    · obtain ⟨s', h1, h2, h3, -⟩ := h.spoke_pair i hk
      exact ⟨s', h1, h2, h3⟩
  · have hmem : ∀ i, cellFan Γ Γ' parent i = u →
        rimTail Γ Γ' rev i ∈ neighbours V (fanApex Γ Γ' rev u) ∧
          rimHead Γ Γ' rev i ∈ neighbours V (fanApex Γ Γ' rev u) := by
      intro i hi
      refine ⟨⟨(subdivisionCell Γ Γ' i, 2), ?_⟩, ⟨(subdivisionCell Γ Γ' i, 1), ?_⟩⟩ <;>
        simp [edge, tail, head, hV, subdivisionVertex_cell, hi, Sym2.eq_swap]
    have hr : ∀ i, Set.range (V (subdivisionCell Γ Γ' i)) =
        {rimTail Γ Γ' rev i, rimHead Γ Γ' rev i, fanApex Γ Γ' rev (cellFan Γ Γ' parent i)} :=
      fun i => range_cell i
    have hadj : ∀ i (hi : cellFan Γ Γ' parent i = u), G.Reachable ⟨_, (hmem i hi).1⟩
        ⟨_, (hmem i hi).2⟩ := by
      intro i hi
      refine SimpleGraph.Adj.reachable ⟨fun e => (rim_levels (rev := rev) i).2.2
        (congrArg Subtype.val e), subdivisionCell Γ Γ' i, ?_, ?_, ?_⟩ <;>
        rw [hr] <;> simp [hi]
    have hall : ∀ w : neighbours V (fanApex Γ Γ' rev u), ∃ i, ∃ hi : cellFan Γ Γ' parent i = u,
        G.Reachable w ⟨_, (hmem i hi).1⟩ := by
      rintro ⟨w, ⟨t, k⟩, hs⟩
      obtain ⟨i, rfl⟩ := (subdivisionCell Γ Γ').surjective t
      obtain ⟨n₁, n₂⟩ := fanApex_ne_rim (rev := rev) u i
      obtain rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 := by omega
      all_goals simp [edge, tail, head, hV, subdivisionVertex_cell] at hs
      · tauto
      · rcases hs with ⟨e₁, -⟩ | ⟨e₁, e₂⟩
        · exact absurd e₁.symm n₂
        · have hi := fanApex_injective e₂
          subst e₁
          exact ⟨i, hi, (hadj i hi).symm⟩
      · rcases hs with ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩
        · have hi := fanApex_injective e₁
          subst e₂
          exact ⟨i, hi, SimpleGraph.Reachable.refl _⟩
        · exact absurd e₂.symm n₁
    have link : ∀ i j (hi : cellFan Γ Γ' parent i = u) (hj : cellFan Γ Γ' parent j = u),
        rimTail Γ Γ' rev j = rimHead Γ Γ' rev i →
          G.Reachable ⟨_, (hmem i hi).1⟩ ⟨_, (hmem j hj).1⟩ := by
      intro i j hi hj e
      rw [show (⟨_, (hmem j hj).1⟩ : neighbours V _) = ⟨_, (hmem i hi).2⟩ from Subtype.ext e]
      exact hadj i hi
    obtain ⟨root, hroot⟩ : ∃ root, ∀ i (hi : cellFan Γ Γ' parent i = u),
        G.Reachable ⟨_, (hmem i hi).1⟩ root := by
      rcases u with e | e | e
      · refine ⟨⟨_, (hmem (.inl (e, 0)) rfl).1⟩, fun i hi => ?_⟩
        rcases i with ⟨a, j⟩ | ⟨a, j⟩ | ⟨a, j⟩ | a <;> simp [cellFan] at hi
        subst hi
        have hl := fun j : Fin 4 => link (.inl (a, j)) (.inl (a, j + 1)) rfl rfl rfl
        fin_cases j
        · exact SimpleGraph.Reachable.refl _
        · exact (hl 0).symm
        · exact (hl 2).trans (hl 3)
        · exact hl 3
      · refine ⟨⟨_, (hmem (.inr (.inl (e, 0))) rfl).1⟩, fun i hi => ?_⟩
        rcases i with ⟨a, j⟩ | ⟨a, j⟩ | ⟨a, j⟩ | a <;> simp [cellFan] at hi
        subst hi
        have hl := fun j : Fin 4 => link (.inr (.inl (a, j))) (.inr (.inl (a, j + 1))) rfl rfl rfl
        fin_cases j
        · exact SimpleGraph.Reachable.refl _
        · exact (hl 0).symm
        · exact (hl 2).trans (hl 3)
        · exact hl 3
      · set i₀ : SubdivisionCell Γ Γ' := .inr (.inr (.inl (e, 0)))
        set i₁ : SubdivisionCell Γ Γ' := .inr (.inr (.inl (e, 1)))
        set i₂ : SubdivisionCell Γ Γ' := .inr (.inr (.inl (e, 2)))
        refine ⟨⟨_, (hmem i₀ rfl).1⟩, ?_⟩
        have l01 := link i₀ i₁ rfl rfl rfl
        have l20 := link i₂ i₀ rfl rfl rfl
        intro i hi
        rcases i with ⟨a, j⟩ | ⟨a, j⟩ | ⟨a, j⟩ | f <;> simp [cellFan] at hi
        · subst hi
          fin_cases j
          · exact SimpleGraph.Reachable.refl _
          · exact l01.symm
          · exact l20
        · -- along the pieces, from the two upper corners
          suffices ∀ (hi : cellFan Γ Γ' parent (.inr (.inr (.inr f))) = .inr (.inr e)),
              G.Reachable ⟨_, (hmem _ hi).1⟩ ⟨_, (hmem i₀ rfl).1⟩ ∧
                G.Reachable ⟨_, (hmem _ hi).2⟩ ⟨_, (hmem i₀ rfl).1⟩ from
            (this (by simp [cellFan, hi])).1
          refine h.induction f (motive := fun f =>
            ∀ (hi : cellFan Γ Γ' parent (.inr (.inr (.inr f))) = .inr (.inr e)),
              G.Reachable ⟨_, (hmem _ hi).1⟩ ⟨_, (hmem i₀ rfl).1⟩ ∧
                G.Reachable ⟨_, (hmem _ hi).2⟩ ⟨_, (hmem i₀ rfl).1⟩) ?_ ?_
          · intro f hf hi
            have he : parent f = e := by simpa [cellFan] using hi
            subst he
            cases rev
            · have hx : rimTail Γ Γ' false (.inr (.inr (.inr f))) = rimHead Γ Γ' false i₁ := by
                simp [rimTail, rimHead, i₁, fanFinish, hf]
              have h1 : G.Reachable ⟨_, (hmem _ hi).1⟩ ⟨_, (hmem i₀ rfl).1⟩ := by
                rw [show (⟨_, (hmem _ hi).1⟩ : neighbours V _) = ⟨_, (hmem i₁ rfl).2⟩ from
                  Subtype.ext hx]
                exact (hadj i₁ rfl).symm.trans l01.symm
              exact ⟨h1, (hadj _ hi).symm.trans h1⟩
            · have hx : rimHead Γ Γ' true (.inr (.inr (.inr f))) = rimTail Γ Γ' true i₂ := by
                simp [rimTail, rimHead, i₂, fanStart, hf]
              have h1 : G.Reachable ⟨_, (hmem _ hi).2⟩ ⟨_, (hmem i₀ rfl).1⟩ := by
                rw [show (⟨_, (hmem _ hi).2⟩ : neighbours V _) = ⟨_, (hmem i₂ rfl).1⟩ from
                  Subtype.ext hx]
                exact l20
              exact ⟨(hadj _ hi).trans h1, h1⟩
          · intro g f hgf heq hg hi
            have hgi : cellFan Γ Γ' parent (.inr (.inr (.inr g))) = .inr (.inr e) := by
              simpa [cellFan, hgf] using hi
            obtain ⟨g1, g2⟩ := hg hgi
            cases rev
            · have hx : rimTail Γ Γ' false (.inr (.inr (.inr f))) =
                  rimHead Γ Γ' false (.inr (.inr (.inr g))) := by
                simp [rimTail, rimHead, fanStart, fanFinish, heq]
              have h1 : G.Reachable ⟨_, (hmem _ hi).1⟩ ⟨_, (hmem i₀ rfl).1⟩ := by
                rw [show (⟨_, (hmem _ hi).1⟩ : neighbours V _) = ⟨_, (hmem _ hgi).2⟩ from
                  Subtype.ext hx]
                exact g2
              exact ⟨h1, (hadj _ hi).symm.trans h1⟩
            · have hx : rimHead Γ Γ' true (.inr (.inr (.inr f))) =
                  rimTail Γ Γ' true (.inr (.inr (.inr g))) := by
                simp [rimTail, rimHead, fanStart, fanFinish, heq]
              have h1 : G.Reachable ⟨_, (hmem _ hi).2⟩ ⟨_, (hmem i₀ rfl).1⟩ := by
                rw [show (⟨_, (hmem _ hi).2⟩ : neighbours V _) = ⟨_, (hmem _ hgi).1⟩ from
                  Subtype.ext hx]
                exact g1
              exact ⟨(hadj _ hi).trans h1, h1⟩
    obtain ⟨i, hi⟩ := hu
    have : Nonempty (neighbours V (fanApex Γ Γ' rev u)) := ⟨⟨_, (hmem i hi).1⟩⟩
    refine SimpleGraph.Connected.mk fun a b => ?_
    obtain ⟨i, hi, ha⟩ := hall a
    obtain ⟨j, hj, hb⟩ := hall b
    exact (ha.trans (hroot i hi)).trans (hb.trans (hroot j hj)).symm

/-- A point over an end of the web at the level of its walls. -/
theorem straight_lower_junction {p : ℝ × ℝ} (hp : Nonempty (Γ.SegmentsAt p)) :
    IsInteriorLink (linkGraph (subdivisionVertex Γ Γ' parent rev) (p, subdivisionLevel rev 1)) ∧
      IsCompatibleAt (subdivisionVertex Γ Γ' parent rev)
        (rightHandNext (subdivisionVertex Γ Γ' parent rev)) (p, subdivisionLevel rev 1) := by
  classical
  obtain ⟨hinj, hmids⟩ := subdivisionLevel_ne (rev := rev)
  have hend : ∀ e : Γ.SegmentsAt p,
      (fanStart Γ rev e.1 = p ∧ fanFinish Γ rev e.1 = Γ.farEnd e) ∨
        (fanStart Γ rev e.1 ≠ p ∧ fanFinish Γ rev e.1 = p ∧ fanStart Γ rev e.1 = Γ.farEnd e) := by
    rintro ⟨e, he⟩
    have := Γ.tail_ne_head e
    have := (Γ.tail_ne_head e).symm
    unfold PlaneWeb.farEnd
    rcases he with he | he <;> cases rev <;> simp_all [fanStart, fanFinish]
  refine vertical_junction_laws h.straight_isRightHanded Γ hp
    (fun s => cond s (subdivisionLevel rev 2) (subdivisionLevel rev 0))
    (fun s => cond s ((subdivisionLevel rev 1 + subdivisionLevel rev 2) / 2)
      ((subdivisionLevel rev 0 + subdivisionLevel rev 1) / 2))
    (fun _ e => Γ.segmentMiddle e.1)
    (fun _ e => ⟨1 / 2, by norm_num, Γ.segmentMiddle_sub e⟩) ?_
    (top := fun s e => subdivisionCell Γ Γ' (cond s (.inr (.inr (.inl (e.1, 0)))) (.inl (e.1, 2))))
    (side := fun s e => subdivisionCell Γ Γ' (cond s
      (.inr (.inr (.inl (e.1, if fanStart Γ rev e.1 = p then 2 else 1))))
      (.inl (e.1, if fanStart Γ rev e.1 = p then 3 else 1))))
    ⟨subdivisionVertex_injective, ?_, ?_, fun s e => ?_, fun s e => ?_, fun t ht => ?_⟩
  · cases rev
    · exact Or.inl ⟨by norm_num [subdivisionLevel], by norm_num [subdivisionLevel]⟩
    · exact Or.inr ⟨by norm_num [subdivisionLevel], by norm_num [subdivisionLevel]⟩
  · rintro ((_ | _) | a | ⟨_ | _, a⟩) ((_ | _) | b | ⟨_ | _, b⟩) he <;>
      simp [hinj.eq_iff, (hmids 0).1, (hmids 0).2.1, (hmids 1).1, (hmids 1).2.1, (hmids 2).1,
        (hmids 2).2.1, (hmids 0).1.symm, (hmids 0).2.1.symm, (hmids 1).1.symm, (hmids 1).2.1.symm,
        (hmids 2).1.symm, (hmids 2).2.1.symm] at he ⊢
    all_goals first
      | exact Γ.farEnd_injective he
      | exact Subtype.ext (Γ.segmentMiddle_injective he)
      | exact Subtype.ext (Γ.segmentMiddle_injective he.1)
      | (obtain ⟨-, he⟩ := he; cases rev <;> norm_num [subdivisionLevel] at he)
  · rintro ((_ | _) | a | ⟨_ | _, a⟩) he <;>
      simp [hinj.eq_iff, (hmids 1).1.symm, (hmids 1).2.1.symm] at he
    exact Γ.farEnd_ne a he
  · rw [range_cell]
    ext x
    rcases hend e with ⟨h1, h2⟩ | ⟨-, h1, h2⟩ <;> cases s <;>
      simp [rimTail, rimHead, cellFan, fanApex, h1, h2] <;> tauto
  · rw [range_cell]
    ext x
    rcases hend e with ⟨h1, h2⟩ | ⟨h0, h1, h2⟩
    · cases s <;> simp [rimTail, rimHead, cellFan, fanApex, h1, h2] <;> tauto
    · cases s <;> simp [rimTail, rimHead, cellFan, fanApex, h0, h1] <;> tauto
  · obtain ⟨i, rfl⟩ := (subdivisionCell Γ Γ').surjective t
    rw [range_cell] at ht
    have hat : ∀ a, fanStart Γ rev a = p ∨ fanFinish Γ rev a = p → Γ.tail a = p ∨ Γ.head a = p :=
      fun a ha => by cases rev <;> simpa [fanStart, fanFinish, or_comm] using ha
    have hnot : ∀ u : SubdivisionFan Γ Γ',
        (p, subdivisionLevel rev 1) ≠ fanApex Γ Γ' rev u := fun u e =>
      fanApex_ne_level u 1 (congrArg Prod.snd e).symm
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, hnot, or_false] at ht
    rcases i with ⟨a, j⟩ | ⟨a, j⟩ | ⟨a, j⟩ | a
    all_goals try fin_cases j
    all_goals simp [rimTail, rimHead, hinj.eq_iff] at ht
    · exact ⟨false, ⟨a, hat a (Or.inr ht.symm)⟩, Or.inr (by
        simp [show fanStart Γ rev a ≠ p from fun e => (fan_ends Γ rev a).1 (e.trans ht)])⟩
    · exact ⟨false, ⟨a, hat a (ht.elim (fun e => Or.inr e.symm) fun e => Or.inl e.symm)⟩,
        Or.inl rfl⟩
    · exact ⟨false, ⟨a, hat a (Or.inl ht.symm)⟩, Or.inr (by simp [ht.symm])⟩
    · exact ⟨true, ⟨a, hat a (ht.elim (fun e => Or.inl e.symm) fun e => Or.inr e.symm)⟩,
        Or.inl rfl⟩
    · exact ⟨true, ⟨a, hat a (Or.inr ht.symm)⟩, Or.inr (by
        simp [show fanStart Γ rev a ≠ p from fun e => (fan_ends Γ rev a).1 (e.trans ht)])⟩
    · exact ⟨true, ⟨a, hat a (Or.inl ht.symm)⟩, Or.inr (by simp [ht.symm])⟩

/-- A point over an end of the web at the level of the pieces. -/
theorem straight_upper_junction {p : ℝ × ℝ} (hp : Nonempty (Γ.SegmentsAt p)) :
    IsInteriorLink (linkGraph (subdivisionVertex Γ Γ' parent rev) (p, subdivisionLevel rev 2)) ∧
      IsCompatibleAt (subdivisionVertex Γ Γ' parent rev)
        (rightHandNext (subdivisionVertex Γ Γ' parent rev)) (p, subdivisionLevel rev 2) := by
  classical
  obtain ⟨hinj, hmids⟩ := subdivisionLevel_ne (rev := rev)
  obtain ⟨⟨e₀, he₀⟩⟩ := hp
  -- a piece and its segment at the point have the same role there
  have hrole : ∀ f : Fin Γ'.numEdges, (Γ'.tail f = p → Γ.tail (parent f) = p) ∧
      (Γ'.head f = p → Γ.head (parent f) = p) := by
    intro f
    have hends : ∀ (hseg : p ∈ segment ℝ (Γ.tail (parent f)) (Γ.head (parent f))),
        Γ.tail (parent f) = p ∨ Γ.head (parent f) = p := by
      intro hseg
      rcases eq_or_ne (parent f) e₀ with e | hne
      · rw [e]; exact he₀
      · have hmem : p ∈ segment ℝ (Γ.tail e₀) (Γ.head e₀) := by
          rcases he₀ with e | e <;> rw [← e]
          exacts [left_mem_segment ℝ _ _, right_mem_segment ℝ _ _]
        rcases (Γ.meet _ _ hne ⟨hseg, hmem⟩).1 with e | e
        exacts [Or.inl e.symm, Or.inr (Set.mem_singleton_iff.1 e).symm]
    obtain ⟨l0, l1, l2⟩ := h.along_lt f
    obtain ⟨a0, a1⟩ := Γ.along_ends (parent f)
    constructor
    · intro hf
      refine (hends (hf ▸ h.tail_mem f)).resolve_right fun e => ?_
      rw [hf, ← e, a1] at l1
      linarith
    · intro hf
      refine (hends (hf ▸ h.head_mem f)).resolve_left fun e => ?_
      rw [hf, ← e, a0] at l1
      linarith
  have hat : ∀ f : Γ'.SegmentsAt p, Γ.tail (parent f.1) = p ∨ Γ.head (parent f.1) = p :=
    fun f => f.2.imp (hrole f.1).1 (hrole f.1).2
  have hinjp : ∀ f g : Γ'.SegmentsAt p, parent f.1 = parent g.1 → f = g := by
    rintro ⟨f, hf⟩ ⟨g, hg⟩ (e : parent f = parent g)
    have := Γ.tail_ne_head (parent g)
    rcases hf with hf | hf <;> rcases hg with hg | hg
    · exact Subtype.ext (h.tail_unique e (hf.trans hg.symm))
    · exact absurd ((e ▸ (hrole f).1 hf).trans ((hrole g).2 hg).symm) this
    · exact absurd (((hrole g).1 hg).trans (e ▸ (hrole f).2 hf).symm) this
    · exact Subtype.ext (h.head_unique e (hf.trans hg.symm))
  have hp' : Nonempty (Γ'.SegmentsAt p) := by
    obtain ⟨f, -, hf⟩ := h.exists_piece_at he₀
    exact ⟨⟨f, hf⟩⟩
  have hend : ∀ f : Γ'.SegmentsAt p,
      (fanStart Γ rev (parent f.1) = p ∧ fanStart Γ' rev f.1 = p ∧
          fanFinish Γ' rev f.1 = Γ'.farEnd f) ∨
        (fanStart Γ rev (parent f.1) ≠ p ∧ fanFinish Γ rev (parent f.1) = p ∧
          fanFinish Γ' rev f.1 = p ∧ fanStart Γ' rev f.1 = Γ'.farEnd f) := by
    rintro ⟨f, hf⟩
    have n := Γ.tail_ne_head (parent f)
    have n' := Γ'.tail_ne_head f
    have m := n.symm
    have m' := n'.symm
    unfold PlaneWeb.farEnd
    rcases hf with hf | hf
    · have := (hrole f).1 hf
      cases rev <;> simp_all [fanStart, fanFinish]
    · have := (hrole f).2 hf
      cases rev <;> simp_all [fanStart, fanFinish]
  refine vertical_junction_laws h.straight_isRightHanded Γ' hp'
    (fun s => cond s (subdivisionLevel rev 1) (subdivisionLevel rev 3))
    (fun s => cond s ((subdivisionLevel rev 1 + subdivisionLevel rev 2) / 2)
      ((subdivisionLevel rev 2 + subdivisionLevel rev 3) / 2))
    (fun s f => cond s (Γ.segmentMiddle (parent f.1)) (Γ'.segmentMiddle f.1)) ?_ ?_
    (top := fun s f => subdivisionCell Γ Γ' (cond s (.inr (.inr (.inr f.1)))
      (.inr (.inl (f.1, 2)))))
    (side := fun s f => subdivisionCell Γ Γ' (cond s
      (.inr (.inr (.inl (parent f.1, if fanStart Γ rev (parent f.1) = p then 2 else 1))))
      (.inr (.inl (f.1, if fanStart Γ rev (parent f.1) = p then 1 else 3)))))
    ⟨subdivisionVertex_injective, ?_, ?_, fun s e => ?_, fun s e => ?_, fun t ht => ?_⟩
  · rintro (_ | _) f
    · exact ⟨1 / 2, by norm_num, Γ'.segmentMiddle_sub f⟩
    · obtain ⟨t, ht, hd⟩ := h.forward f.1
      refine ⟨1 / (2 * t), by positivity, ?_⟩
      have hm : Γ.segmentMiddle (parent f.1) =
          (1 / 2 : ℝ) • (Γ.tail (parent f.1) + Γ.head (parent f.1)) := rfl
      have hne := Γ'.tail_ne_head f.1
      rcases f.2 with hf | hf
      · have e : Γ'.farEnd f = Γ'.head f.1 := by simp [PlaneWeb.farEnd, hf]
        rw [e, cond_true, hm, (hrole f.1).1 hf,
          show Γ'.head f.1 - p = t • (Γ.head (parent f.1) - p) by
            rw [hf, (hrole f.1).1 hf] at hd; exact hd]
        rw [smul_smul, show 1 / (2 * t) * t = 1 / 2 by field_simp]
        module
      · have e : Γ'.farEnd f = Γ'.tail f.1 := by
          unfold PlaneWeb.farEnd
          rw [if_neg]
          intro h'
          exact hne (h'.trans hf.symm)
        rw [e, cond_true, hm, (hrole f.1).2 hf,
          show Γ'.tail f.1 - p = t • (Γ.tail (parent f.1) - p) by
            rw [hf, (hrole f.1).2 hf] at hd
            rw [← neg_sub, hd]; module]
        rw [smul_smul, show 1 / (2 * t) * t = 1 / 2 by field_simp]
        module
  · cases rev
    · exact Or.inr ⟨by norm_num [subdivisionLevel], by norm_num [subdivisionLevel]⟩
    · exact Or.inl ⟨by norm_num [subdivisionLevel], by norm_num [subdivisionLevel]⟩
  · rintro ((_ | _) | a | ⟨_ | _, a⟩) ((_ | _) | b | ⟨_ | _, b⟩) he <;>
      simp [hinj.eq_iff, (hmids 1).2.1, (hmids 1).2.2, (hmids 2).2.1, (hmids 2).2.2,
        (hmids 3).2.1, (hmids 3).2.2, (hmids 1).2.1.symm, (hmids 1).2.2.symm, (hmids 2).2.1.symm,
        (hmids 2).2.2.symm, (hmids 3).2.1.symm, (hmids 3).2.2.symm] at he ⊢
    all_goals first
      | exact Γ'.farEnd_injective he
      | exact Subtype.ext (Γ'.segmentMiddle_injective he)
      | exact hinjp a b (Γ.segmentMiddle_injective he)
      | (obtain ⟨-, he⟩ := he; cases rev <;> norm_num [subdivisionLevel] at he)
  · rintro ((_ | _) | a | ⟨_ | _, a⟩) he <;>
      simp [hinj.eq_iff, (hmids 2).2.1.symm, (hmids 2).2.2.symm] at he
    exact Γ'.farEnd_ne a he
  · rw [range_cell]
    ext x
    rcases hend e with ⟨-, h1, h2⟩ | ⟨-, -, h1, h2⟩ <;> cases s <;>
      simp [rimTail, rimHead, cellFan, fanApex, h1, h2] <;> tauto
  · rw [range_cell]
    ext x
    rcases hend e with ⟨h1, h2, -⟩ | ⟨h0, h1, h2, -⟩
    · cases s <;> simp [rimTail, rimHead, cellFan, fanApex, h1, h2] <;> tauto
    · cases s <;> simp [rimTail, rimHead, cellFan, fanApex, h0, h1, h2] <;> tauto
  · obtain ⟨i, rfl⟩ := (subdivisionCell Γ Γ').surjective t
    rw [range_cell] at ht
    have hat' : ∀ a, fanStart Γ' rev a = p ∨ fanFinish Γ' rev a = p →
        Γ'.tail a = p ∨ Γ'.head a = p := fun a ha => by
      cases rev <;> simpa [fanStart, fanFinish, or_comm] using ha
    have hnot : ∀ u : SubdivisionFan Γ Γ',
        (p, subdivisionLevel rev 2) ≠ fanApex Γ Γ' rev u := fun u e =>
      fanApex_ne_level u 2 (congrArg Prod.snd e).symm
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, hnot, or_false] at ht
    -- the role of a piece in terms of its segment
    have hpar : ∀ f : Γ'.SegmentsAt p,
        (fanStart Γ' rev f.1 = p → fanStart Γ rev (parent f.1) = p) ∧
          (fanFinish Γ' rev f.1 = p → fanStart Γ rev (parent f.1) ≠ p) := by
      intro f
      have := (fan_ends Γ' rev f.1).1
      rcases hend f with ⟨h1, h2, h3⟩ | ⟨h0, -, h2, h3⟩
      · exact ⟨fun _ => h1, fun e => absurd (h2.trans e.symm) this⟩
      · exact ⟨fun e => absurd (e.trans h2.symm) this, fun _ => h0⟩
    -- a segment at the point has a piece there
    have hpiece : ∀ a, Γ.tail a = p ∨ Γ.head a = p →
        ∃ f : Γ'.SegmentsAt p, parent f.1 = a := fun a ha => by
      obtain ⟨f, hf, hf'⟩ := h.exists_piece_at ha
      exact ⟨⟨f, hf'⟩, hf⟩
    rcases i with ⟨a, j⟩ | ⟨a, j⟩ | ⟨a, j⟩ | a
    all_goals try fin_cases j
    all_goals simp [rimTail, rimHead, hinj.eq_iff] at ht
    · exact ⟨false, ⟨a, hat' a (Or.inl ht.symm)⟩, Or.inr (by
        simp [(hpar ⟨a, hat' a (Or.inl ht.symm)⟩).1 ht.symm])⟩
    · exact ⟨false, ⟨a, hat' a (ht.elim (fun e => Or.inl e.symm) fun e => Or.inr e.symm)⟩,
        Or.inl rfl⟩
    · exact ⟨false, ⟨a, hat' a (Or.inr ht.symm)⟩, Or.inr (by
        simp [(hpar ⟨a, hat' a (Or.inr ht.symm)⟩).2 ht.symm])⟩
    · obtain ⟨f, rfl⟩ := hpiece a (by cases rev <;> simp [fanFinish] at ht <;> simp [ht])
      exact ⟨true, f, Or.inr (by
        simp [show fanStart Γ rev (parent f.1) ≠ p from fun e =>
          (fan_ends Γ rev _).1 (e.trans ht)])⟩
    · obtain ⟨f, rfl⟩ := hpiece a (by cases rev <;> simp [fanStart] at ht <;> simp [ht])
      exact ⟨true, f, Or.inr (by simp [ht.symm])⟩
    · exact ⟨true, ⟨a, hat' a (ht.elim (fun e => Or.inr e.symm) fun e => Or.inl e.symm)⟩,
        Or.inl rfl⟩

/-- A point where two pieces of one segment follow each other, at their level. -/
theorem straight_inner_point {p : ℝ × ℝ} (hp : Nonempty (Γ'.SegmentsAt p))
    (hold : ¬ Nonempty (Γ.SegmentsAt p)) :
    IsInteriorLink (linkGraph (subdivisionVertex Γ Γ' parent rev) (p, subdivisionLevel rev 2)) ∧
      IsCompatibleAt (subdivisionVertex Γ Γ' parent rev)
        (rightHandNext (subdivisionVertex Γ Γ' parent rev)) (p, subdivisionLevel rev 2) := by
  classical
  obtain ⟨hinj, hmids⟩ := subdivisionLevel_ne (rev := rev)
  obtain ⟨⟨f₀, hf₀⟩⟩ := hp
  have hno : ∀ a, Γ.tail a ≠ p ∧ Γ.head a ≠ p :=
    fun a => ⟨fun e => hold ⟨⟨a, Or.inl e⟩⟩, fun e => hold ⟨⟨a, Or.inr e⟩⟩⟩
  -- the two pieces
  obtain ⟨g, f, hgp, hfp, hpar⟩ : ∃ g f, fanStart Γ' rev g = p ∧ fanFinish Γ' rev f = p ∧
      parent g = parent f := by
    obtain ⟨x, y, hx, hy, e⟩ : ∃ x y, Γ'.head x = p ∧ Γ'.tail y = p ∧ parent x = parent y := by
      rcases hf₀ with hf | hf
      · obtain ⟨x, hx, hx'⟩ := h.exists_head_eq f₀ (hf ▸ (hno _).1.symm)
        exact ⟨x, f₀, hx'.trans hf, hf, hx⟩
      · obtain ⟨y, hy, hy'⟩ := h.exists_tail_eq f₀ (hf ▸ (hno _).2.symm)
        exact ⟨f₀, y, hf, hy'.trans hf, hy.symm⟩
    cases rev
    · exact ⟨x, y, hx, hy, e⟩
    · exact ⟨y, x, hy, hx, e.symm⟩
  have honly : ∀ a, fanStart Γ' rev a = p ∨ fanFinish Γ' rev a = p →
      (fanStart Γ' rev a = p ∧ a = g) ∨ (fanFinish Γ' rev a = p ∧ a = f) := by
    intro a ha
    have hmem : ∀ b, fanStart Γ' rev b = p ∨ fanFinish Γ' rev b = p →
        p ∈ segment ℝ (Γ'.tail b) (Γ'.head b) := by
      intro b hb
      cases rev <;> rcases hb with hb | hb <;> rw [← hb] <;>
        first | exact left_mem_segment ℝ _ _ | exact right_mem_segment ℝ _ _
    have hp' : parent a = parent g := by
      by_contra hne
      rcases (h.mem_ends_of_parent_ne hne (hmem a ha) (hmem g (Or.inl hgp))).1 with e | e
      · exact (hno _).1 e.symm
      · exact (hno _).2 (Set.mem_singleton_iff.1 e).symm
    rcases ha with ha | ha
    · refine Or.inl ⟨ha, ?_⟩
      cases rev
      exacts [h.head_unique hp' (ha.trans hgp.symm), h.tail_unique hp' (ha.trans hgp.symm)]
    · refine Or.inr ⟨ha, ?_⟩
      cases rev
      exacts [h.tail_unique (hp'.trans hpar) (ha.trans hfp.symm),
        h.head_unique (hp'.trans hpar) (ha.trans hfp.symm)]
  obtain ⟨hint, ⟨hsound, hsurj, hcount⟩, hthree⟩ := hexagonChart_laws
  have hgf : fanFinish Γ' rev g ≠ fanStart Γ' rev f := by
    intro e
    obtain ⟨-, l1, -⟩ := h.along_lt g
    obtain ⟨-, l2, -⟩ := h.along_lt f
    rw [hpar] at l1
    cases rev <;> simp only [fanStart, fanFinish, cond_true, cond_false] at e hgp hfp <;>
      rw [hgp, e] at l1 <;> rw [hfp] at l2 <;> linarith
  have hne : g ≠ f := fun e => (fan_ends Γ' rev f).1 ((e ▸ hgp).trans hfp.symm)
  have hchart : hexagonChart.IsChartAt (subdivisionVertex Γ Γ' parent rev)
      (p, subdivisionLevel rev 2)
      ![(Γ.segmentMiddle (parent g), (subdivisionLevel rev 1 + subdivisionLevel rev 2) / 2),
        (fanFinish Γ' rev g, subdivisionLevel rev 2),
        (Γ'.segmentMiddle g, (subdivisionLevel rev 2 + subdivisionLevel rev 3) / 2),
        (p, subdivisionLevel rev 3),
        (Γ'.segmentMiddle f, (subdivisionLevel rev 2 + subdivisionLevel rev 3) / 2),
        (fanStart Γ' rev f, subdivisionLevel rev 2)]
      ![subdivisionCell Γ Γ' (.inr (.inr (.inr g))), subdivisionCell Γ Γ' (.inr (.inl (g, 2))),
        subdivisionCell Γ Γ' (.inr (.inl (g, 1))), subdivisionCell Γ Γ' (.inr (.inl (f, 3))),
        subdivisionCell Γ Γ' (.inr (.inl (f, 2))), subdivisionCell Γ Γ' (.inr (.inr (.inr f)))] := by
    refine ⟨hsurj, ?_, ?_, ?_, ?_, ?_⟩
    · intro a b hab
      fin_cases a <;> fin_cases b <;> simp [hinj.eq_iff, (hmids 2).2.1, (hmids 2).2.2,
        (hmids 2).2.1.symm, (hmids 2).2.2.symm, (hmids 3).2.1, (hmids 3).2.2, (hmids 3).2.1.symm,
        (hmids 3).2.2.symm, hgf, hgf.symm] at hab ⊢
      all_goals first
        | exact absurd (Γ'.segmentMiddle_injective hab) hne
        | exact absurd (Γ'.segmentMiddle_injective hab).symm hne
        | (obtain ⟨-, hab⟩ := hab; cases rev <;> norm_num [subdivisionLevel] at hab)
    · intro n
      fin_cases n <;> simp [hinj.eq_iff, (hmids 2).2.1.symm, (hmids 2).2.2.symm]
      · exact fun e => (fan_ends Γ' rev g).1 (hgp.trans e.symm)
      · exact fun e => (fan_ends Γ' rev f).1 (e.trans hfp.symm)
    · intro a b hab
      fin_cases a <;> fin_cases b <;> simp [hne, hne.symm] at hab ⊢
    · intro a
      fin_cases a <;> simp [hexagonChart, range_cell, rimTail, rimHead, cellFan, fanApex, hgp,
        hfp, hpar]
      all_goals (ext x; simp; tauto)
    · intro t ht
      obtain ⟨i, rfl⟩ := (subdivisionCell Γ Γ').surjective t
      rw [range_cell] at ht
      have hnot : ∀ u : SubdivisionFan Γ Γ',
          (p, subdivisionLevel rev 2) ≠ fanApex Γ Γ' rev u := fun u e =>
        fanApex_ne_level u 2 (congrArg Prod.snd e).symm
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, hnot, or_false] at ht
      have hno' : ∀ a, fanStart Γ rev a ≠ p ∧ fanFinish Γ rev a ≠ p := fun a => by
        cases rev
        exacts [⟨(hno a).2, (hno a).1⟩, hno a]
      rcases i with ⟨a, j⟩ | ⟨a, j⟩ | ⟨a, j⟩ | a
      all_goals try fin_cases j
      all_goals simp [rimTail, rimHead, hinj.eq_iff] at ht
      all_goals first
        | exact absurd ht.symm (hno' a).1
        | exact absurd ht.symm (hno' a).2
        | skip
      · rcases honly a (Or.inl ht.symm) with ⟨-, rfl⟩ | ⟨e, -⟩
        · exact ⟨2, rfl⟩
        · exact absurd (ht.symm.trans e.symm) (fan_ends Γ' rev a).1
      · rcases honly a (ht.elim (fun e => Or.inl e.symm) fun e => Or.inr e.symm) with
          ⟨-, rfl⟩ | ⟨-, rfl⟩
        · exact ⟨1, rfl⟩
        · exact ⟨4, rfl⟩
      · rcases honly a (Or.inr ht.symm) with ⟨e, -⟩ | ⟨-, rfl⟩
        · exact absurd (e.trans ht) (fan_ends Γ' rev a).1
        · exact ⟨3, rfl⟩
      · rcases honly a (ht.elim (fun e => Or.inr e.symm) fun e => Or.inl e.symm) with
          ⟨-, rfl⟩ | ⟨-, rfl⟩
        · exact ⟨0, rfl⟩
        · exact ⟨5, rfl⟩
  exact ⟨hchart.isInteriorLink subdivisionVertex_injective hint,
    hchart.isCompatibleAt h.straight_isRightHanded hsound hcount fun x hx => absurd hx (hthree x)⟩

/-- Every vertex has the link of a point of a foam, with compatible cyclic orders. -/
theorem straight_laws {v : (ℝ × ℝ) × ℝ}
    (hv : v ∈ points (subdivisionVertex Γ Γ' parent rev)) :
    (IsInteriorLink (linkGraph (subdivisionVertex Γ Γ' parent rev) v) ∨
        IsBoundaryLink (linkGraph (subdivisionVertex Γ Γ' parent rev) v)) ∧
      IsCompatibleAt (subdivisionVertex Γ Γ' parent rev)
        (rightHandNext (subdivisionVertex Γ Γ' parent rev)) v := by
  classical
  obtain ⟨⟨t, k⟩, -, hk⟩ := Finset.mem_image.1 hv
  obtain ⟨i, rfl⟩ := (subdivisionCell Γ Γ').surjective t
  obtain ⟨hinj, hmids⟩ := subdivisionLevel_ne (rev := rev)
  simp only [subdivisionVertex_cell] at hk
  -- a level, and whose end the point is
  have key : ∀ w, (w = rimTail Γ Γ' rev i ∨ w = rimHead Γ Γ' rev i) → ∃ p l,
      w = (p, subdivisionLevel rev l) ∧ ((l = 0 ∨ l = 1) ∧ Nonempty (Γ.SegmentsAt p) ∨
        (l = 3 ∧ Nonempty (Γ'.SegmentsAt p)) ∨
        l = 2 ∧ (Nonempty (Γ.SegmentsAt p) ∨ Nonempty (Γ'.SegmentsAt p))) := by
    intro w hw
    have m : ∀ (Δ : PlaneWeb) (a : Fin Δ.numEdges), Nonempty (Δ.SegmentsAt (fanStart Δ rev a)) ∧
        Nonempty (Δ.SegmentsAt (fanFinish Δ rev a)) := fun Δ a => by
      cases rev <;> exact ⟨⟨⟨a, by simp [fanStart]⟩⟩, ⟨⟨a, by simp [fanFinish]⟩⟩⟩
    rcases hw with rfl | rfl
    all_goals rcases i with ⟨a, j⟩ | ⟨a, j⟩ | ⟨a, j⟩ | a
    all_goals try fin_cases j
    all_goals refine ⟨_, _, rfl, ?_⟩
    all_goals simp [m Γ, m Γ']
  have rim : ∀ w, (w = rimTail Γ Γ' rev i ∨ w = rimHead Γ Γ' rev i) → v = w →
      (IsInteriorLink (linkGraph (subdivisionVertex Γ Γ' parent rev) v) ∨
          IsBoundaryLink (linkGraph (subdivisionVertex Γ Γ' parent rev) v)) ∧
        IsCompatibleAt (subdivisionVertex Γ Γ' parent rev)
          (rightHandNext (subdivisionVertex Γ Γ' parent rev)) v := by
    intro w hw hvw
    subst hvw
    obtain ⟨p, l, rfl, hl⟩ := key v hw
    have hcov : ∀ (l : Fin 4) (t : Fin (subdivisionSize Γ Γ')) (k : Fin 3),
        (subdivisionVertex Γ Γ' parent rev t k).2 = subdivisionLevel rev l → (l = 0 →
          t ∈ Set.range fun x : Fin Γ.numEdges × Fin 4 =>
            subdivisionCell Γ Γ' (.inl (x.1, x.2))) ∧
        (l = 3 → t ∈ Set.range fun x : Fin Γ'.numEdges × Fin 4 =>
          subdivisionCell Γ Γ' (.inr (.inl (x.1, x.2)))) := by
      intro l t k hh
      obtain ⟨i, rfl⟩ := (subdivisionCell Γ Γ').surjective t
      rw [subdivisionVertex_cell] at hh
      constructor <;> rintro rfl <;> rcases i with ⟨a, j⟩ | ⟨a, j⟩ | ⟨a, j⟩ | a
      all_goals first
        | exact ⟨(a, j), rfl⟩
        | (exfalso
           first
            | (fin_cases k <;>
                simp [rimTail, rimHead, cellFan, fanApex, hinj.eq_iff, (hmids 0).2.1.symm,
                  (hmids 0).2.2.symm, (hmids 3).1.symm, (hmids 3).2.1.symm] at hh
               done)
            | (fin_cases k <;> fin_cases j <;>
                simp [rimTail, rimHead, cellFan, fanApex, hinj.eq_iff, (hmids 0).2.1.symm,
                  (hmids 0).2.2.symm, (hmids 3).1.symm, (hmids 3).2.1.symm] at hh))
    rcases hl with ⟨rfl | rfl, hp⟩ | ⟨rfl, hp⟩ | ⟨rfl, hp⟩
    · exact (plane_link h.straight_isRightHanded Γ
        (fun x => subdivisionCell Γ Γ' (.inl (x.1, x.2))) (fanStart Γ rev) (fanFinish Γ rev)
        (fun e => (fan_ends Γ rev e).2) (hinj.ne (show (0 : Fin 4) ≠ 1 by decide))
        (fun e j => ⟨0, fun k => by rw [add_zero, subdivisionVertex_lower]⟩)
        (fun t k hh => (hcov 0 t k hh).1 rfl) hp).imp Or.inr id
    · exact (h.straight_lower_junction hp).imp Or.inl id
    · exact (plane_link h.straight_isRightHanded Γ'
        (fun x => subdivisionCell Γ Γ' (.inr (.inl (x.1, x.2)))) (fanFinish Γ' rev)
        (fanStart Γ' rev) (fun e => (fan_ends Γ' rev e).2.symm.imp And.symm And.symm)
        (hinj.ne (show (3 : Fin 4) ≠ 2 by decide))
        (fun e j => ⟨0, fun k => by rw [add_zero, subdivisionVertex_upper]⟩)
        (fun t k hh => (hcov 3 t k hh).2 rfl) hp).imp Or.inr id
    · by_cases hold : Nonempty (Γ.SegmentsAt p)
      · exact (h.straight_upper_junction hold).imp Or.inl id
      · exact (h.straight_inner_point (hp.resolve_left hold) hold).imp Or.inl id
  fin_cases k
  · exact rim _ (Or.inl rfl) hk.symm
  · exact rim _ (Or.inr rfl) hk.symm
  · obtain rfl : fanApex Γ Γ' rev (cellFan Γ Γ' parent i) = v := hk
    exact (h.straight_apex_laws ⟨i, rfl⟩).imp Or.inl id

end IsSubdivision

end GlFoam
