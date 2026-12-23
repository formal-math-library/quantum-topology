/-
The centres of standard walls.
-/
import Canon.Lemmas.FloerLinks.TangleMaps.Enlarge.Fans
import Canon.Lemmas.FloerLinks.TangleMaps.Enlarge.Shortening
import Canon.Lemmas.LinkPoly.FoamEvaluation.TraceFoamRegular

/-!
# The centres of standard walls

At the centre of a rectangle of standard walls there are the cells of its rim alone, which go
once round it.

## Main results

* `FloerLinks.TangleMaps.WallFrame.centre_cases`: the triangles at a centre.
* `FloerLinks.TangleMaps.WallFrame.centre_laws`: the two laws of a foam at a centre.
-/

noncomputable section

open GlFoam GlFoam.Triangulation FoamCat Set FloerLinks.OneLine

namespace FloerLinks.TangleMaps

variable {Γ Γ' : PlaneWeb} {U : Set (ℝ × ℝ)} {W : FoamBetween Γ Γ'} {ε ε' : ℝ}

namespace WallFrame

variable (h : WallFrame U W ε ε')
include h

/-- A triangle at the centre of a rectangle is one of its cells. -/
theorem centre_cases (c : FanCell U W ε ε') {t : Fin (fanSize U W ε ε')}
    (ht : cellVertex U W ε ε' c 2 ∈ range (fanVertex U W ε ε' t)) :
    ∃ d, t = fanIndex U W ε ε' (.inr d) ∧ d.1 = c.1 := by
  have hmid : Γ.segmentMiddle c.1.1.1 ∈ segment ℝ (Γ.tail c.1.1.1) (Γ.head c.1.1.1) :=
    ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, (smul_add _ _ _).symm⟩
  obtain ⟨g₁, g₂⟩ := Γ.segmentMiddle_ne c.1.1.1
  rcases fanIndex_cases t with ⟨u, rfl⟩ | ⟨d, rfl⟩ <;> rw [fanVertex_index] at ht
  · obtain ⟨-, he, -⟩ := h.exists_end_of_mem u.2 c (subset_convexHull ℝ _ ht)
      (subset_convexHull ℝ _ (mem_range_self 2))
    exact absurd (PlaneWeb.mem_segmentsThrough.1 he)
      (not_or.2 ⟨fun e => g₁ e.symm, fun e => g₂ e.symm⟩)
  obtain ⟨k, hk⟩ := ht
  refine ⟨d, rfl, ?_⟩
  have hend : ∀ v : (ℝ × ℝ) × ℝ, v.1 = Γ.tail d.1.1.1 ∨ v.1 = Γ.head d.1.1.1 →
      v ≠ cellVertex U W ε ε' c 2 := by
    intro v hv e
    rw [e, cell_centre] at hv
    by_cases hg : c.1.1.1 = d.1.1.1
    · rw [← hg] at hv
      exact hv.elim g₁ g₂
    · have hd : Γ.segmentMiddle c.1.1.1 ∈ segment ℝ (Γ.tail d.1.1.1) (Γ.head d.1.1.1) := by
        rcases hv with e' | e' <;> rw [show Γ.segmentMiddle c.1.1.1 = _ from e']
        exacts [left_mem_segment ℝ _ _, right_mem_segment ℝ _ _]
      exact (Γ.meet _ _ hg ⟨hmid, hd⟩).1.elim g₁ g₂
  obtain ⟨p₁, p₂, -, -⟩ := (h.isLayer d.1).side_ends d.2.2
  fin_cases k
  · exact absurd hk (hend _ p₁)
  · exact absurd hk (hend _ p₂)
  · change cellVertex U W ε ε' d 2 = _ at hk
    rw [cell_centre, cell_centre, Prod.mk.injEq] at hk
    refine Prod.ext (Subtype.ext (Γ.segmentMiddle_injective hk.1)) ?_
    have h₂ := hk.2
    generalize d.1.2 = a, c.1.2 = b at h₂
    fin_cases a <;> fin_cases b <;>
      first | rfl | (exfalso; simp [wallLevel] at h₂; linarith [h.pos, h.posTop, h.room])

/-- **The two laws of a foam at the centre of a rectangle.** -/
theorem centre_laws (c : FanCell U W ε ε')
    {next : Fin (fanSize U W ε ε') × Fin 3 → Fin (fanSize U W ε ε') × Fin 3} :
    IsInteriorLink (linkGraph (fanVertex U W ε ε') (cellVertex U W ε ε' c 2)) ∧
      IsCompatibleAt (fanVertex U W ε ε') next (cellVertex U W ε ε' c 2) := by
  classical
  obtain ⟨x, s₀⟩ := c
  have L := h.isLayer x
  set a := Γ.tail x.1.1
  set b := Γ.head x.1.1
  set lo := wallLevel ε ε' x.2.castSucc
  set hi := wallLevel ε ε' x.2.succ
  set C := cellVertex U W ε ε' ⟨x, s₀⟩ 2
  -- the cell at a step and its triangle
  let tri : ↥(wallSides (localPieces U W) ε ε' a b x.2) → Fin (fanSize U W ε ε') := fun s =>
    fanIndex U W ε ε' (.inr ⟨x, s⟩)
  have hv : ∀ s, fanVertex U W ε ε' (tri s) = cellVertex U W ε ε' ⟨x, s⟩ := fun s =>
    fanVertex_index _
  have hC : ∀ s : ↥(wallSides (localPieces U W) ε ε' a b x.2), s.1.1 ≠ C ∧ s.1.2 ≠ C :=
    fun s => ⟨(L.centre_ne s.2).1.symm, (L.centre_ne s.2).2.symm⟩
  have hcases : ∀ t, C ∈ range (fanVertex U W ε ε' t) → ∃ s, t = tri s := by
    intro t ht
    obtain ⟨⟨y, s⟩, rfl, e⟩ := h.centre_cases ⟨x, s₀⟩ ht
    change y = x at e
    subst e
    exact ⟨s, rfl⟩
  refine regularPoint_laws h.fan_vertex_injective h.fan_triangle_injective (fun S hS => ?_) ?_
  · -- two opposite sides along an edge from the centre
    have hS' : ∀ S' : Fin (fanSize U W ε ε') × Fin 3,
        edge (fanVertex U W ε ε') S' = edge (fanVertex U W ε ε') S →
        ∃ s, S'.1 = tri s ∧ (S'.2 = 1 ∨ S'.2 = 2) := by
      rintro ⟨t, k⟩ e
      rw [← e] at hS
      rcases Sym2.mem_iff.1 hS with e' | e' <;>
        obtain ⟨s, rfl⟩ := hcases t ⟨_, e'.symm⟩ <;> refine ⟨s, rfl, ?_⟩ <;>
        obtain rfl | hk : k = 0 ∨ (k = 1 ∨ k = 2) := by omega
      all_goals first
        | exact hk
        | (rw [tail, hv] at e'; exact absurd e'.symm (hC s).1)
        | (rw [head, hv] at e'; exact absurd e'.symm (hC s).2)
    obtain ⟨s, hs₁, hk⟩ := hS' S rfl
    obtain ⟨t, k⟩ := S
    dsimp only at hs₁ hk
    subst hs₁
    have h1 : ∀ s, tail (fanVertex U W ε ε') (tri s, 1) = s.1.2 ∧
        head (fanVertex U W ε ε') (tri s, 1) = C ∧ tail (fanVertex U W ε ε') (tri s, 2) = C ∧
        head (fanVertex U W ε ε') (tri s, 2) = s.1.1 := fun s => by
      simp only [tail, head, hv]
      exact ⟨rfl, rfl, rfl, rfl⟩
    rcases hk with rfl | rfl
    · obtain ⟨s', hs', e⟩ := L.exists_succ s.2
      refine ⟨(tri ⟨s', hs'⟩, 2), ?_, fun e' => by simpa using congrArg Prod.snd e',
        by rw [(h1 _).2.2.1, (h1 s).2.1]⟩
      ext S'
      simp only [sidesAlong, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      refine ⟨fun e' => ?_, ?_⟩
      · obtain ⟨u, hu, hk'⟩ := hS' S' e'
        obtain ⟨t', k'⟩ := S'
        dsimp only at hu hk'
        subst hu
        rcases hk' with rfl | rfl <;> simp only [edge, h1] at e'
        · rcases Sym2.eq_iff.1 e' with ⟨e₁, -⟩ | ⟨e₁, -⟩
          · exact Or.inl (by rw [show u = s from Subtype.ext (L.eq_of_head u.2 s.2 e₁)])
          · exact absurd e₁ (hC u).2
        · rcases Sym2.eq_iff.1 e' with ⟨e₁, -⟩ | ⟨-, e₁⟩
          · exact absurd e₁.symm (hC s).2
          · exact Or.inr (by
              rw [show u = ⟨s', hs'⟩ from Subtype.ext (L.eq_of_tail u.2 hs' (e₁.trans e.symm))])
      · rintro (rfl | rfl)
        · rfl
        · simp only [edge, h1, e, Sym2.eq_swap]
    · obtain ⟨s', hs', e⟩ := L.exists_pred s.2
      refine ⟨(tri ⟨s', hs'⟩, 1), ?_, fun e' => by simpa using congrArg Prod.snd e',
        by rw [(h1 _).1, (h1 s).2.2.2, e]⟩
      ext S'
      simp only [sidesAlong, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      refine ⟨fun e' => ?_, ?_⟩
      · obtain ⟨u, hu, hk'⟩ := hS' S' e'
        obtain ⟨t', k'⟩ := S'
        dsimp only at hu hk'
        subst hu
        rcases hk' with rfl | rfl <;> simp only [edge, h1] at e'
        · rcases Sym2.eq_iff.1 e' with ⟨e₁, -⟩ | ⟨e₁, -⟩
          · exact absurd e₁ (hC u).2
          · exact Or.inr (by
              rw [show u = ⟨s', hs'⟩ from Subtype.ext (L.eq_of_head u.2 hs' (e₁.trans e.symm))])
        · rcases Sym2.eq_iff.1 e' with ⟨-, e₁⟩ | ⟨e₁, -⟩
          · exact Or.inl (by rw [show u = s from Subtype.ext (L.eq_of_tail u.2 s.2 e₁)])
          · exact absurd e₁.symm (hC s).1
      · rintro (rfl | rfl)
        · rfl
        · simp only [edge, h1, e, Sym2.eq_swap]
  · -- the rim is connected
    let G := linkGraph (fanVertex U W ε ε') C
    have hn : ∀ s : ↥(wallSides (localPieces U W) ε ε' a b x.2),
        s.1.1 ∈ neighbours (fanVertex U W ε ε') C ∧
        s.1.2 ∈ neighbours (fanVertex U W ε ε') C := fun s => by
      refine ⟨(LinkCorners.mem_neighbours_iff h.fan_vertex_injective).2 ⟨(hC s).1, tri s, ?_, ?_⟩,
        (LinkCorners.mem_neighbours_iff h.fan_vertex_injective).2 ⟨(hC s).2, tri s, ?_, ?_⟩⟩
      all_goals rw [hv]
      exacts [⟨2, rfl⟩, ⟨0, rfl⟩, ⟨2, rfl⟩, ⟨1, rfl⟩]
    have hstart : ((b, lo), (a, lo)) ∈ wallSides (localPieces U W) ε ε' a b x.2 :=
      Or.inl (Or.inl (Or.inl rfl))
    set A : ↥(neighbours (fanVertex U W ε ε') C) :=
      ⟨(a, lo), (hn ⟨_, hstart⟩).2⟩
    let Ok : (ℝ × ℝ) × ℝ → Prop := fun p => ∀ hp, G.Reachable A ⟨p, hp⟩
    have step : ∀ s, s ∈ wallSides (localPieces U W) ε ε' a b x.2 → (Ok s.1 ↔ Ok s.2) := by
      intro s hs
      have hne : s.1 ≠ s.2 := fun e => absurd
        (((L.affineIndependent hs).injective) (a₁ := 0) (a₂ := 1) e) (by decide)
      have adj : G.Adj ⟨s.1, (hn ⟨s, hs⟩).1⟩ ⟨s.2, (hn ⟨s, hs⟩).2⟩ :=
        ⟨fun e => hne (congrArg Subtype.val e), tri ⟨s, hs⟩, by rw [hv]; exact ⟨2, rfl⟩,
          by rw [hv]; exact ⟨0, rfl⟩, by rw [hv]; exact ⟨1, rfl⟩⟩
      exact ⟨fun e hp => (e (hn ⟨s, hs⟩).1).trans adj.reachable,
        fun e hp => (e (hn ⟨s, hs⟩).2).trans adj.symm.reachable⟩
    have hA : Ok (a, lo) := fun _ => SimpleGraph.Reachable.refl _
    have hB : Ok (b, lo) := (step _ hstart).2 hA
    have chain : ∀ (p : ℝ × ℝ) (S : Set (ℝ × ℝ)), IsStepChain lo hi S → Ok (p, lo) →
        (∀ z ∈ S, (Ok (p, z.1) ↔ Ok (p, z.2))) → ∀ z ∈ S, Ok (p, z.1) ∧ Ok (p, z.2) := by
      intro p S hS h₀ hz z hzS
      suffices ∀ z ∈ S, Ok (p, z.1) from ⟨this z hzS, (hz z hzS).1 (this z hzS)⟩
      by_contra hbad
      push Not at hbad
      obtain ⟨z₀, hz₀, hno⟩ := hbad
      obtain ⟨w, ⟨hw, hwno⟩, hmin⟩ := (Set.exists_min_image {z | z ∈ S ∧ ¬ Ok (p, z.1)}
        Prod.fst (hS.finite.subset fun _ e => e.1) ⟨z₀, hz₀, hno⟩)
      have hne : w.1 ≠ lo := fun e => hwno (e ▸ h₀)
      obtain ⟨u, hu, e⟩ := hS.exists_prev L.lt hw hne
      have hok : Ok (p, u.1) := not_not.1 fun hn' => by
        linarith [hmin u ⟨hu, hn'⟩, (hS.mem u hu).2.1]
      exact hwno (e ▸ (hz u hu).1 hok)
    have chainA := chain a _ L.left hA fun z hz => step _ (Or.inl (Or.inr ⟨z, hz, rfl⟩))
    have chainB := chain b _ L.right hB fun z hz => (step _ (Or.inr ⟨z, hz, rfl⟩)).symm
    have htop : ∀ s, s ∈ wallSides (localPieces U W) ε ε' a b x.2 → Ok s.1 := by
      rintro s (((rfl | rfl) | ⟨z, hz, rfl⟩) | ⟨z, hz, rfl⟩)
      · exact hB
      · obtain ⟨w, hw, e⟩ := L.left.exists_last L.lt
        show Ok (a, hi)
        exact e ▸ (chainA w hw).2
      · exact (chainA z hz).1
      · exact (chainB z hz).2
    refine (SimpleGraph.connected_iff _).2 ⟨fun p q => ?_, ⟨A⟩⟩
    have reach : ∀ p : ↥(neighbours (fanVertex U W ε ε') C), G.Reachable A p := by
      rintro ⟨p, hp⟩
      obtain ⟨hne, t, hCt, k, hk⟩ :=
        (LinkCorners.mem_neighbours_iff h.fan_vertex_injective).1 hp
      obtain ⟨s, rfl⟩ := hcases t hCt
      rw [hv] at hk
      obtain rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 := by omega
      · subst hk; exact htop s.1 s.2 _
      · subst hk; exact (step s.1 s.2).1 (htop s.1 s.2) _
      · exact absurd hk.symm hne
    exact (reach p).symm.trans (reach q)

end WallFrame

end FloerLinks.TangleMaps

end
