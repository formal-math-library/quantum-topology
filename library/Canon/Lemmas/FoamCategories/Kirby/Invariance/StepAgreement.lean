/-
Every move of framed isotopy has markings that agree.
-/
import Canon.Lemmas.FoamCategories.Kirby.Invariance.MoveAgreement
import Canon.Lemmas.FoamCategories.Kirby.Invariance.SpannedStates

/-!
# Agreement across every move

A step of framed isotopy changes a region of layers, or empties a diagram.  The markings whose
ways correspond around the region agree.

## Main results

* `FoamCat.TangleMarking.exists_agree_of_tangleStep`: markings of the two sides that agree.
-/

open CategoryTheory BarNatan Diagram.Layered

noncomputable section

namespace FoamCat

variable {k : Type} [Field k] {r : ℕ} {u v : List Bool}

/-- **Every move has markings that agree**, where annuli are essential. -/
theorem TangleMarking.exists_agree_of_tangleStep
    (hes : ∀ (T : FramedTangle r u v) (M : TangleMarking T), M.HasEssentialAnnuli k)
    {T T' : FramedTangle r u v} (h : TangleStep T.layers T'.layers) :
    ∃ (M : TangleMarking T) (M' : TangleMarking T'), M.Agree k M' := by
  rcases exists_moveRegion_of_tangleStep h T.isPath T'.isPath with
    e | ⟨B, C, R, R', P, Q, hreg, hR, hR', eT, eT', -, -⟩
  · exact agree_of_step_nil h e
  obtain ⟨M, M', hps⟩ := exists_corresponding_markings hreg hR hR' eT eT'
  choose ps hp hp' hcorr hfirst hadj hlift using hps
  have hpt : ∀ c, 0 < (M.point c).1 ∧
      ((M.point c).1 ≤ B.length ∨ B.length + R.length ≤ (M.point c).1) ∧
      M'.point c = movePoint B.length R.length R'.length (M.point c) := fun c =>
    ⟨(point_outside eT (hp c) (hfirst c)).1, (point_outside eT (hp c) (hfirst c)).2,
      point_moveLevel hR eT eT' (hp c) (hp' c) (hcorr c) (hfirst c)⟩
  have hpt' : ∀ c, (M'.point c).1 ≤ B.length ∨ B.length + R'.length ≤ (M'.point c).1 := fun c => by
    have := hpt c
    rw [this.2.2, movePoint]
    simp only
    split_ifs <;> omega
  refine ⟨M, M', agree_of_region (List.length_pos_of_ne_nil hR) (List.length_pos_of_ne_nil hR')
    (by simp [eT]) (by simp [eT']) (fun c => ⟨(hpt c).1, (hpt c).2.1⟩) (fun c => (hpt c).2.2)
    (fun m i a => markedStrand_moveLevel hreg hR hR' eT eT' (hp i) (hp' i) (hcorr i) (hfirst i) m a)
    hp hp' hcorr hfirst hadj (hes T M) (hes T' M') (fun t m => ?_)
    (fun t m i a δ ha n _ hn => ?_) (fun t m i a δ ha n hn hout => ?_)
    (fun t t' m m' i a ha hi hti hoth n hn hl => ?_)⟩
  · obtain ⟨e, he⟩ := exists_regionMap_cable (k := k) hreg hR hR' eT eT' hpt t m
    exact ⟨⟨e.hom, e.inv, e.hom_inv_id, e.inv_hom_id⟩, he⟩
  · obtain ⟨P₁, Q₁, L, L', hL, -, -, eL, eL', hin, hin'⟩ := hlift i n hn.le
    obtain ⟨E, hE⟩ := exists_regionMap_prefix (k := k) hR hR' eT eT' hpt t δ ha (hp i) (hcorr i) n
      hL eL eL' hin hin' (M.towerAfter_turnbackTower t m i _ a δ)
      (M'.towerAfter_turnbackTower t m i _ a δ)
    exact ⟨E.hom, hE⟩
  · obtain ⟨P₁, Q₁, L, L', hL, -, -, -, eL', -, hin'⟩ := hlift i (n + 1) hn.le
    intro S₁ W W₂ S₂ l e hl hW hW₂ e₁ e₂ hl₁ hl₂ hl₃
    refine exists_spanned_prefix (k := k) hR' eT' hpt' ha (hp' i) (hcorr i) (hfirst i)
      (fun z hz => ?_) hL eL' hin' t δ S₁ W W₂ S₂ l e hl hW hW₂ e₁ e₂ hl₁ hl₂ hl₃
    rw [List.getLast?_eq_getElem?, List.length_take, Nat.min_eq_left hn.le,
      List.getElem?_take, if_pos (by omega), Nat.add_sub_cancel,
      List.getElem?_eq_getElem (by omega), Option.mem_some_iff] at hz
    exact hz ▸ hout
  · obtain ⟨P₁, Q₁, L, L', hL, -, -, -, eL', -, hin'⟩ := hlift i (n + 1) (by omega)
    have hlast : ∀ z ∈ ((ps i).take (n + 1)).getLast?,
        ∃ s, (s.1 < B.length ∨ B.length + R.length ≤ s.1) ∧ z.1 = [s] := by
      intro z hz
      rw [List.getLast?_eq_getElem?, List.length_take, Nat.min_eq_left (by omega),
        List.getElem?_take, if_pos (by omega), Nat.add_sub_cancel,
        List.getElem?_eq_getElem (by omega), Option.mem_some_iff] at hz
      subst hz
      refine (hadj i n (by omega)).resolve_right fun ⟨s, hs, e⟩ => ?_
      have hl' := hl _ (by rw [List.getLast?_eq_getElem?, show (ps i).length - 1 = n + 1 by omega,
        List.getElem?_eq_getElem (by omega)]; rfl)
      rcases hcorr i _ (List.getElem_mem (show n + 1 < (ps i).length by omega)) with
        ⟨z, hz, -, ey⟩ | ⟨-, -, hx, -⟩
      · have := moveLevel_outside (d' := R'.length) hz
        have := hl' (moveLevel B.length R.length R'.length z) (by simp [ey])
        omega
      · have := hx s (by simp [e])
        omega
    have hrun : ∀ z ∈ (ps i).drop (n + 1),
        ∀ s ∈ z.2, B.length ≤ s.1 ∧ s.1 < B.length + R'.length := by
      intro z hz
      rw [List.drop_eq_getElem_cons (by omega), List.drop_eq_nil_of_le (by omega),
        List.mem_singleton] at hz
      exact hl z (by
        rw [List.getLast?_eq_getElem?, show (ps i).length - 1 = n + 1 by omega, hz]
        exact List.getElem?_eq_getElem _)
    constructor <;> intro S₁ W W₂ S₂ l e hl₀ hW hW₂ e₁ e₂ hl₁ hl₂ hl₃
    · exact exists_spanned_birth (k := k) hR' eT' hpt' ha (hp' i) (hcorr i) (hfirst i) hlast hL
        eL' hin' hi hoth hti hrun S₁ W W₂ S₂ l e hl₀ hW hW₂ hl₁ hl₂ hl₃ e₁ e₂
    · exact exists_spanned_death (k := k) hR' eT' hpt' ha (hp' i) (hcorr i) (hfirst i) hlast hL
        eL' hin' hi hoth hti hrun S₁ W W₂ S₂ l e hl₀ hW hW₂ hl₁ hl₂ hl₃ e₁ e₂

end FoamCat

end
