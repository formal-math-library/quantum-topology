/-
The laws of standard walls over the ends of inner segments.
-/
import Canon.Lemmas.FloerLinks.TangleMaps.Enlarge.EndSteps
import Canon.Lemmas.FloerLinks.TangleMaps.Enlarge.FanEdges
import Canon.Lemmas.FloerLinks.TangleMaps.Enlarge.SameStar
import Canon.Lemmas.LinkPoly.FoamEvaluation.RightHandSides

/-!
# Standard walls over ends of inner segments

Over the outer end of an inner segment the standard walls keep the piece and the collars and
replace the walls between the two turns by the two cells at them, so they have the laws of the
foam there.

## Main results

* `FloerLinks.TangleMaps.WallFrame.middle_height`: middle walls do not reach the planes.
* `FloerLinks.TangleMaps.WallFrame.isTurn_of_middle`: kept nodes of middle walls are turns.
* `FloerLinks.TangleMaps.WallFrame.end_laws`: the two laws at such points.
-/

noncomputable section

open GlFoam GlFoam.Triangulation FoamCat Set FloerLinks.OneLine FloerLinks.LinkCorners

namespace FloerLinks.TangleMaps

variable {Γ Γ' : PlaneWeb} {U : Set (ℝ × ℝ)} {W : FoamBetween Γ Γ'} {ε ε' : ℝ}
  {e : Fin Γ.numEdges} {p : ℝ × ℝ} {z : ℝ}

namespace WallFrame

variable (h : WallFrame U W ε ε')
include h

/-- A middle wall has no vertex in the planes. -/
theorem middle_height {u : Fin W.numTriangles} (hu : IsMiddleWall U W ε ε' u) {x : (ℝ × ℝ) × ℝ}
    (hxu : x ∈ range (W.vertex u)) : x.2 ≠ 0 ∧ x.2 ≠ 1 := by
  have rot : ∀ {T T' : ℕ} {V : Fin T → Fin 3 → (ℝ × ℝ) × ℝ} {V' : Fin T' → Fin 3 → (ℝ × ℝ) × ℝ}
      {g : Fin 3 → (ℝ × ℝ) × ℝ} {t : Fin T} {t' : Fin T'} {r r' : Fin 3},
      (∀ k, V t (k + r) = g k) → (∀ k, V' t' (k + r') = g k) → range (V t) = range (V' t') := by
    intro T T' V V' g t t' r r' h₁ h₂
    refine (range_subset_iff.2 fun i => ?_).antisymm (range_subset_iff.2 fun i => ?_)
    exacts [⟨i - r + r', by rw [h₂, ← h₁, sub_add_cancel]⟩,
      ⟨i - r' + r, by rw [h₁, ← h₂, sub_add_cancel]⟩]
  have main : ∀ (t : Fin (fanSize U W ε ε')) (y : ℝ), (y = 0 ∨ y = 1) → x.2 = y →
      range (fanVertex U W ε ε' t) = range (W.vertex u) → False := by
    intro t y hy hxy hr
    rcases fanIndex_cases t with ⟨l, rfl⟩ | ⟨d, rfl⟩ <;>
      rw [fanVertex_index] at hr
    · refine hu.1 fun i => ?_
      obtain ⟨m, hm⟩ : W.vertex u i ∈ range (W.vertex l.1) := hr ▸ mem_range_self i
      exact hm ▸ l.2 m
    · refine hu.2 d (fun hl => ?_) hr.symm
      obtain ⟨k, hk⟩ : x ∈ range (cellVertex U W ε ε' d) := hr ▸ hxu
      have hb := (h.cell_mem_box d (subset_convexHull ℝ _ (mem_range_self k))).2
      rw [hk, hl, hxy] at hb
      rcases hy with rfl | rfl
      · linarith [show ε ≤ 0 from hb.1, h.pos]
      · linarith [show 1 ≤ 1 - ε' from hb.2, h.posTop]
  obtain ⟨k, hk⟩ := hxu
  constructor <;> intro hx
  · obtain ⟨f, hf, hcov⟩ := h.lower
    obtain ⟨g, hg, -⟩ := h.exists_lower_fan
    obtain ⟨⟨e', j⟩, hej⟩ := hcov u k (by rw [hk, hx])
    obtain ⟨r, hr⟩ := (hf e' j).2
    obtain ⟨r', hr'⟩ := (hg e' j).2
    exact main (g (e', j)) 0 (Or.inl rfl) hx ((rot hr' hr).trans (by rw [hej]))
  · obtain ⟨f, hf, hcov⟩ := h.upper
    obtain ⟨g, hg, -⟩ := h.exists_upper_fan
    obtain ⟨⟨e', j⟩, hej⟩ := hcov u k (by rw [hk, hx])
    obtain ⟨r, hr⟩ := (hf e' j).2
    obtain ⟨r', hr'⟩ := (hg e' j).2
    exact main (g (e', j)) 1 (Or.inr rfl) hx ((rot hr' hr).trans (by rw [hej]))

variable (hx : IsOuterEnd U Γ e p)
include hx

/-- A point of a middle wall at the end that is over the end too, or in the piece or a cell of an
outer layer at the point, is a turn. -/
theorem isTurn_of_middle (hz : z ∈ Ioo (0 : ℝ) 1) {u : Fin W.numTriangles}
    (hu : IsMiddleWall U W ε ε' u) (hv : (p, z) ∈ range (W.vertex u)) {x : (ℝ × ℝ) × ℝ}
    (hxu : x ∈ range (W.vertex u)) (hxv : x ≠ (p, z))
    (hk : x.1 = p ∨ (∃ t, IsLocal U W t ∧ x ∈ range (W.vertex t)) ∨
      ∃ d : FanCell U W ε ε', d.1.2 ≠ 1 ∧ (p, z) ∈ range (cellVertex U W ε ε' d) ∧
        x ∈ range (cellVertex U W ε ε' d)) :
    IsTurn U W ε ε' e p z x := by
  classical
  obtain ⟨i, hi⟩ := id hv
  obtain ⟨j, hj⟩ := id hxu
  by_cases hxp : x.1 = p
  · -- a step of the upright line
    refine Or.inl ⟨hxp, ?_⟩
    have hne : x.2 ≠ z := fun r => hxv (Prod.ext hxp r)
    obtain ⟨h0, h1⟩ := h.middle_height hu hxu
    have hi₁ : (W.vertex u i).1 = p := congrArg Prod.fst hi
    have hj₁ : (W.vertex u j).1 = p := by rw [hj]; exact hxp
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have hs := h.upright_step_of_two hx hj₁ hi₁ (by rw [hi, hj]; exact hlt)
      rw [hi, hj] at hs
      rcases (h.step_cases hx hz).1 hs with r | r
      exacts [absurd r.2 h0, Or.inl r.2]
    · have hs := h.upright_step_of_two hx hi₁ hj₁ (by rw [hi, hj]; exact hlt)
      rw [hi, hj] at hs
      rcases (h.step_cases hx hz).2 hs with r | r
      exacts [absurd r.2 h1, Or.inr r.2]
  obtain ⟨c, hc0, hc⟩ := h.wall_ray hx hu.1 (i := i) (congrArg Prod.fst hi) j
  rw [hj] at hc
  have hcpos : 0 < c := lt_of_le_of_ne hc0 fun r => hxp (by
    rw [← r, zero_smul, sub_eq_zero] at hc; exact hc)
  rcases hk with hk | ⟨t, ht, hxt⟩ | ⟨d, hd, hvd, hxd⟩
  · exact absurd hk hxp
  · obtain ⟨m, hm⟩ := hxt
    exact absurd (show p + c • (Γ.segmentMiddle e - p) ∈ U by
      rw [← hc, add_sub_cancel, ← hm]; exact ht m) (h.ray_notMem hx hcpos)
  obtain ⟨hseg, hbox⟩ := h.cell_mem_box d (subset_convexHull ℝ _ hvd)
  have hde : d.1.1.1 = e := h.eq_of_outer hx d.1.1.2 hseg
  obtain ⟨⟨⟨e', he'⟩, l⟩, σ, hσ⟩ := d
  dsimp only at hde hd hbox hvd hxd
  subst hde
  have hpmid : p ≠ Γ.segmentMiddle e' := fun r => by
    obtain ⟨g₁, g₂⟩ := Γ.segmentMiddle_ne e'
    exact hx.end_eq.elim (fun r' => g₁ (r.symm.trans r'.symm))
      fun r' => g₂ (r.symm.trans r'.symm)
  have L := h.isLayer (⟨e', he'⟩, l)
  have hvs : (p, z) = σ.1 ∨ (p, z) = σ.2 := by
    rw [range_cellVertex, cell_centre] at hvd
    rcases hvd with r | r | r
    exacts [Or.inl r, Or.inr r, absurd (congrArg Prod.fst r) hpmid]
  rw [range_cellVertex] at hxd
  dsimp only at hxd
  rcases hxd with r | r | r
  rotate_left 2
  · -- with the centre there are only the two collar triangles
    exfalso
    obtain ⟨σ', hσ', hne', hvs'⟩ :
        ∃ σ' ∈ wallSides (localPieces U W) ε ε' (Γ.tail e') (Γ.head e') l, σ' ≠ σ ∧ ((p, z) = σ'.1 ∨ (p, z) = σ'.2) := by
      have hne : σ.1 ≠ σ.2 := fun r =>
        absurd ((L.affineIndependent hσ).injective (a₁ := 0) (a₂ := 1) r) (by decide)
      rcases hvs with r' | r'
      · obtain ⟨σ', hσ', r''⟩ := L.exists_pred hσ
        exact ⟨σ', hσ', fun i => hne (by rw [i] at r''; exact r''.symm),
          Or.inr (r'.trans r''.symm)⟩
      · obtain ⟨σ', hσ', r''⟩ := L.exists_succ hσ
        exact ⟨σ', hσ', fun i => hne (by rw [i] at r''; exact r''),
          Or.inl (r'.trans r''.symm)⟩
    obtain ⟨u₁, -, hu₁⟩ := h.exists_collar_twin ⟨(⟨e', he'⟩, l), σ, hσ⟩ hd
    obtain ⟨u₂, -, hu₂⟩ := h.exists_collar_twin ⟨(⟨e', he'⟩, l), σ', hσ'⟩ hd
    obtain ⟨u', -, hall⟩ := h.exists_other_triangle hx hz hcpos hc hv hxu
    have hin : ∀ τ (hτ : τ ∈ wallSides (localPieces U W) ε ε' (Γ.tail e') (Γ.head e') l),
        ((p, z) = τ.1 ∨ (p, z) = τ.2) →
        (p, z) ∈ range (cellVertex U W ε ε' ⟨(⟨e', he'⟩, l), τ, hτ⟩) ∧
          x ∈ range (cellVertex U W ε ε' ⟨(⟨e', he'⟩, l), τ, hτ⟩) := fun τ hτ hv' => by
      rw [range_cellVertex, cell_centre]
      rw [cell_centre] at r
      exact ⟨hv'.elim (fun i => Or.inl i) fun i => Or.inr (Or.inl i), Or.inr (Or.inr r)⟩
    have h₁ := (hall u₁).1 (by rw [hu₁]; exact hin σ hσ hvs)
    have h₂ := (hall u₂).1 (by rw [hu₂]; exact hin σ' hσ' hvs')
    rcases h₁ with i₁ | i₁
    · exact hu.2 _ hd (i₁ ▸ hu₁)
    rcases h₂ with i₂ | i₂
    · exact hu.2 _ hd (i₂ ▸ hu₂)
    have := congrArg Subtype.val (eq_of_heq (Sigma.mk.inj_iff.1
      (h.cell_eq_of_range (hu₁.symm.trans ((i₁.trans i₂.symm) ▸ hu₂)))).2)
    exact hne' this.symm
  all_goals
    have hend : x.1 = Γ.tail e' ∨ x.1 = Γ.head e' := by
      rw [r]
      first
        | exact (L.side_ends hσ).1
        | exact (L.side_ends hσ).2.1
    have hlev : x.2 = z ∧ (z = ε ∨ z = 1 - ε') := by
      have hlv : ∀ w, w = wallLevel ε ε' l.castSucc ∨ w = wallLevel ε ε' l.succ →
          w ∈ Ioo (0 : ℝ) 1 → w = ε ∨ w = 1 - ε' := by
        intro w hw hw'
        rcases (show l = 0 ∨ l = 1 ∨ l = 2 by omega) with rfl | rfl | rfl <;> rcases hw with i | i
        · exact absurd i hw'.1.ne'
        · exact Or.inl i
        · exact absurd rfl hd
        · exact absurd rfl hd
        · exact Or.inr i
        · exact absurd i hw'.2.ne
      rcases IsLayer.side_cases hσ with i | i | ⟨w, -, i⟩ | ⟨w, -, i⟩
      all_goals rw [i] at r hvs; dsimp only at r hvs
      · have hzlo : z = wallLevel ε ε' l.castSucc :=
          hvs.elim (congrArg Prod.snd) (congrArg Prod.snd)
        exact ⟨(congrArg Prod.snd r).trans hzlo.symm, hlv z (Or.inl hzlo) hz⟩
      · have hzhi : z = wallLevel ε ε' l.succ :=
          hvs.elim (congrArg Prod.snd) (congrArg Prod.snd)
        exact ⟨(congrArg Prod.snd r).trans hzhi.symm, hlv z (Or.inr hzhi) hz⟩
      all_goals exact absurd ((congrArg Prod.fst r).trans
        (hvs.elim (fun i => (congrArg Prod.fst i).symm) fun i => (congrArg Prod.fst i).symm)) hxp
    exact Or.inr ⟨hlev.2, hlev.1, hxp, hend⟩

/-- **The two laws of a foam over the outer end of an inner segment.** -/
theorem end_laws
    {next : Fin (fanSize U W ε ε') × Fin 3 → Fin (fanSize U W ε ε') × Fin 3}
    (hR : IsRightHanded (fanVertex U W ε ε') next)
    (hmid : ∀ e : Fin Γ.numEdges, (Γ.tail e ∉ U ∨ Γ.head e ∉ U) → ∀ z, z = ε ∨ z = 1 - ε' →
      ∀ t, (Γ.tail e, z) ∈ range (W.vertex t) → (Γ.head e, z) ∈ range (W.vertex t) →
        ∃ k, (W.vertex t k).1 = Γ.segmentMiddle e)
    (hz : z ∈ Ioo (0 : ℝ) 1) {t₀ : Fin (fanSize U W ε ε')}
    (ht₀ : (p, z) ∈ range (fanVertex U W ε ε' t₀)) :
    IsInteriorLink (linkGraph (fanVertex U W ε ε') (p, z)) ∧
      IsCompatibleAt (fanVertex U W ε ε') next (p, z) := by
  classical
  have hinj' := h.fan_vertex_injective
  obtain ⟨a, b, hab, ha, hb, hturns⟩ := h.exists_two_turns hx hz ht₀
  obtain ⟨da, hda, hra⟩ := h.exists_turn_cell hx ha
  obtain ⟨db, hdb, hrb⟩ := h.exists_turn_cell hx hb
  set C : (ℝ × ℝ) × ℝ := (Γ.segmentMiddle e, (ε + (1 - ε')) / 2)
  obtain ⟨Wa, ⟨hWam, hWav, hWaa⟩, hWauniq⟩ := h.existsUnique_middleWall hx hmid hz ha
  obtain ⟨Wb, ⟨hWbm, hWbv, hWbb⟩, hWbuniq⟩ := h.existsUnique_middleWall hx hmid hz hb
  set ta := fanIndex U W ε ε' (.inr da) with hta
  set tb := fanIndex U W ε ε' (.inr db) with htb
  have hpmid : p ≠ Γ.segmentMiddle e := fun r => by
    obtain ⟨g₁, g₂⟩ := Γ.segmentMiddle_ne e
    exact hx.end_eq.elim (fun r' => g₁ (r.symm.trans r'.symm))
      fun r' => g₂ (r.symm.trans r'.symm)
  have hrta : range (fanVertex U W ε ε' ta) = {(p, z), a, C} := by
    rw [hta, fanVertex_index]; exact hra
  have hrtb : range (fanVertex U W ε ε' tb) = {(p, z), C, b} := by
    rw [htb, fanVertex_index, show ({(p, z), C, b} : Set ((ℝ × ℝ) × ℝ)) = {(p, z), b, C} from
      congrArg (insert (p, z)) (Set.pair_comm C b)]
    exact hrb
  have hne_turn := fun {x} (r : IsTurn U W ε ε' e p z x) =>
    turn_ne (h.rimSteps_isChain hx.through hx.outer) r
  have turn_C : ∀ {x}, IsTurn U W ε ε' e p z x → x ≠ C := fun {x} r i => by
    have i' : x.1 = Γ.segmentMiddle e := congrArg Prod.fst i
    obtain ⟨g₁, g₂⟩ := Γ.segmentMiddle_ne e
    rcases r with ⟨r', -⟩ | ⟨-, -, -, r'⟩
    · exact hpmid (r'.symm.trans i')
    · exact r'.elim (fun q => g₁ (i'.symm.trans q)) fun q => g₂ (i'.symm.trans q)
  have htab : ta ≠ tb := fun r => by
    have : b ∈ range (fanVertex U W ε ε' ta) := by rw [r, hrtb]; simp
    rw [hrta] at this
    rcases this with i | i | i
    exacts [hne_turn hb i, hab i.symm, turn_C hb i]
  have hCray : Γ.segmentMiddle e ∉ U := fun r =>
    h.ray_notMem hx one_pos (by rwa [one_smul, add_sub_cancel])
  have hlocC : ∀ u, IsLocal U W u → C ∉ range (W.vertex u) := by
    rintro u hu ⟨m, hm⟩
    exact hCray ((show (W.vertex u m).1 = Γ.segmentMiddle e from congrArg Prod.fst hm) ▸ hu m)
  have hcentre : ∀ d : FanCell U W ε ε', d.1 = (⟨e, hx.outer⟩, 1) →
      cellVertex U W ε ε' d 2 = C := fun d hd => by rw [cell_centre, hd]; rfl
  have hcellC : ∀ d : FanCell U W ε ε', C ∈ range (cellVertex U W ε ε' d) →
      d.1 = (⟨e, hx.outer⟩, 1) := fun d hd => by
    obtain ⟨d', e₁, e₂⟩ := h.centre_cases da (t := fanIndex U W ε ε' (.inr d))
      (by rw [fanVertex_index, hcentre da hda]; exact hd)
    obtain rfl : d = d' := Sum.inr.inj ((fanIndex U W ε ε').injective e₁)
    rw [e₂, hda]
  -- the kept triangles
  have hkept : ∀ t, (p, z) ∈ range (fanVertex U W ε ε' t) →
      C ∉ range (fanVertex U W ε ε' t) → ∃ u, range (W.vertex u) = range (fanVertex U W ε ε' t) ∧
        ¬ IsMiddleWall U W ε ε' u := by
    intro t hvt hCt
    rcases fanIndex_cases t with ⟨u, rfl⟩ | ⟨d, rfl⟩ <;> rw [fanVertex_index] at hvt hCt ⊢
    · exact ⟨u.1, rfl, fun r => r.1 u.2⟩
    · have hde : d.1.1.1 = e := h.eq_of_outer hx d.1.1.2
        (h.cell_mem_box d (subset_convexHull ℝ _ hvt)).1
      have hd1 : d.1.2 ≠ 1 := fun r => hCt (by
        rw [show C = cellVertex U W ε ε' d 2 from
          (hcentre d (Prod.ext (Subtype.ext hde) r)).symm]
        exact mem_range_self 2)
      obtain ⟨u, -, hu⟩ := h.exists_collar_twin d hd1
      exact ⟨u, hu, fun r => r.2 d hd1 hu⟩
  let Ψ : Fin (fanSize U W ε ε') → Fin W.numTriangles := fun t =>
    if t = ta then Wa else if t = tb then Wb else
      if hk : (p, z) ∈ range (fanVertex U W ε ε' t) ∧ C ∉ range (fanVertex U W ε ε' t) then
        (hkept t hk.1 hk.2).choose else Wa
  have hΨa : Ψ ta = Wa := if_pos rfl
  have hΨb : Ψ tb = Wb := by
    simp [Ψ, htab.symm]
  have atC : ∀ t, (p, z) ∈ range (fanVertex U W ε ε' t) → C ∈ range (fanVertex U W ε ε' t) →
      t = ta ∨ t = tb := by
    intro t hvt hCt
    rcases fanIndex_cases t with ⟨u, rfl⟩ | ⟨⟨x, s⟩, rfl⟩ <;> rw [fanVertex_index] at hvt hCt
    · exact absurd hCt (hlocC u.1 u.2)
    have hx₁ : x = (⟨e, hx.outer⟩, 1) := hcellC ⟨x, s⟩ hCt
    subst hx₁
    obtain ⟨xa, sa⟩ := da
    obtain ⟨xb, sb⟩ := db
    dsimp only at hda hdb
    subst hda hdb
    have L := h.isLayer (⟨e, hx.outer⟩, 1)
    have slot : ∀ s : ↥(wallSides (localPieces U W) ε ε' (Γ.tail e) (Γ.head e) 1),
        (p, z) ∈ range (cellVertex U W ε ε' ⟨(⟨e, hx.outer⟩, 1), s⟩) →
        (p, z) = s.1.1 ∨ (p, z) = s.1.2 := fun s hs => by
      rw [range_cellVertex, cell_centre] at hs
      rcases hs with r | r | r
      exacts [Or.inl r, Or.inr r, absurd (congrArg Prod.fst r) hpmid]
    have hsab : sa ≠ sb := fun r => htab (by rw [hta, htb, r])
    have ea := slot sa (by rw [hra]; simp)
    have eb := slot sb (by rw [hrb]; simp)
    have tl : ∀ s s' : ↥(wallSides (localPieces U W) ε ε' (Γ.tail e) (Γ.head e) 1),
        (p, z) = s.1.1 → (p, z) = s'.1.1 → s = s' := fun s s' i j =>
      Subtype.ext (L.eq_of_tail s.2 s'.2 (i.symm.trans j))
    have hd : ∀ s s' : ↥(wallSides (localPieces U W) ε ε' (Γ.tail e) (Γ.head e) 1),
        (p, z) = s.1.2 → (p, z) = s'.1.2 → s = s' := fun s s' i j =>
      Subtype.ext (L.eq_of_head s.2 s'.2 (i.symm.trans j))
    have key : s = sa ∨ s = sb := by
      rcases ea with i | i <;> rcases eb with j | j <;> rcases slot s hvt with k | k
      all_goals first
        | exact absurd (tl sa sb i j) hsab
        | exact absurd (hd sa sb i j) hsab
        | exact Or.inl (tl s sa k i)
        | exact Or.inl (hd s sa k i)
        | exact Or.inr (tl s sb k j)
        | exact Or.inr (hd s sb k j)
    exact key.imp (fun r => by rw [hta, r]) fun r => by rw [htb, r]
  have img : ∀ t, (p, z) ∈ range (fanVertex U W ε ε' t) →
      (t = ta ∧ Ψ t = Wa) ∨ (t = tb ∧ Ψ t = Wb) ∨ (C ∉ range (fanVertex U W ε ε' t) ∧
        range (W.vertex (Ψ t)) = range (fanVertex U W ε ε' t) ∧
        ¬ IsMiddleWall U W ε ε' (Ψ t)) := by
    intro t hvt
    by_cases hC' : C ∈ range (fanVertex U W ε ε' t)
    · rcases atC t hvt hC' with rfl | rfl
      exacts [Or.inl ⟨rfl, hΨa⟩, Or.inr (Or.inl ⟨rfl, hΨb⟩)]
    · have n₁ : t ≠ ta := fun r => hC' (by rw [r, hrta]; simp)
      have n₂ : t ≠ tb := fun r => hC' (by rw [r, hrtb]; simp)
      have e₁ : Ψ t = (hkept t hvt hC').choose := by
        simp only [Ψ, if_neg n₁, if_neg n₂]
        rw [dif_pos ⟨hvt, hC'⟩]
      rw [e₁]
      exact Or.inr (Or.inr ⟨hC', (hkept t hvt hC').choose_spec⟩)
  have hkeep : ∀ t, (p, z) ∈ range (fanVertex U W ε ε' t) →
      C ∉ range (fanVertex U W ε ε' t) →
      range (W.vertex (Ψ t)) = range (fanVertex U W ε ε' t) := by
    intro t hvt hC'
    rcases img t hvt with ⟨r, -⟩ | ⟨r, -⟩ | ⟨-, r, -⟩
    exacts [absurd (by rw [r, hrta]; simp) hC', absurd (by rw [r, hrtb]; simp) hC', r]
  have hpm : ∀ t, (p, z) ∈ range (fanVertex U W ε ε' t) → (p, z) ∈ range (W.vertex (Ψ t)) ∧
      ∀ w ∈ range (fanVertex U W ε ε' t), w ≠ C → w ∈ range (W.vertex (Ψ t)) := by
    intro t hvt
    rcases img t hvt with ⟨r, r'⟩ | ⟨r, r'⟩ | ⟨-, r, -⟩
    · rw [r', r, hrta]
      refine ⟨hWav, ?_⟩
      rintro w (i | i | i) hw
      exacts [i ▸ hWav, i ▸ hWaa, absurd i hw]
    · rw [r', r, hrtb]
      refine ⟨hWbv, ?_⟩
      rintro w (i | i | i) hw
      exacts [i ▸ hWbv, absurd i hw, i ▸ hWbb]
    · rw [r]; exact ⟨hvt, fun w hw _ => hw⟩
  have hWne : Wa ≠ Wb := fun r =>
    hab (h.eq_of_turns hx hmid ha hb hWav hWaa (r ▸ hWbb))
  have hinjOn : InjOn Ψ {t | (p, z) ∈ range (fanVertex U W ε ε' t)} := by
    intro t hvt t' hvt' r
    rcases img t hvt with ⟨rfl, i⟩ | ⟨rfl, i⟩ | ⟨-, i, i'⟩ <;>
      rcases img t' hvt' with ⟨rfl, j⟩ | ⟨rfl, j⟩ | ⟨-, j, j'⟩
    · rfl
    · exact absurd (i.symm.trans (r.trans j)) hWne
    · exact absurd (i.symm.trans r ▸ hWam : IsMiddleWall U W ε ε' (Ψ t')) j'
    · exact absurd (i.symm.trans (r.trans j)) hWne.symm
    · rfl
    · exact absurd (i.symm.trans r ▸ hWbm : IsMiddleWall U W ε ε' (Ψ t')) j'
    · exact absurd (r.trans j ▸ i') (not_not.2 hWam)
    · exact absurd (r.trans j ▸ i') (not_not.2 hWbm)
    · exact h.fan_triangle_injective (Finset.coe_injective (by
        simp only [Finset.coe_image, Finset.coe_univ, image_univ]
        rw [← i, r, j]))
  have sameW : ∀ {u u'}, range (W.vertex u) = range (W.vertex u') → u = u' := fun {u u'} r =>
    W.triangle_injective (Finset.coe_injective (by
      simpa only [Finset.coe_image, Finset.coe_univ, image_univ] using r))
  have hinl : ∀ u (hu : IsLocal U W u), (p, z) ∈ range (W.vertex u) →
      Ψ (fanIndex U W ε ε' (.inl ⟨u, hu⟩)) = u := fun u hu hvu => sameW (by
    rw [hkeep _ (by rw [fanVertex_index]; exact hvu)
      (by rw [fanVertex_index]; exact hlocC u hu), fanVertex_index]
    rfl)
  have hmiddle : ∀ u, (p, z) ∈ range (W.vertex u) →
      (∀ t, (p, z) ∈ range (fanVertex U W ε ε' t) → C ∉ range (fanVertex U W ε ε' t) → Ψ t ≠ u) →
      IsMiddleWall U W ε ε' u := by
    intro u hvu hnot
    refine ⟨fun hu => hnot (fanIndex U W ε ε' (.inl ⟨u, hu⟩))
      (by rw [fanVertex_index]; exact hvu) (by rw [fanVertex_index]; exact hlocC u hu)
      (hinl u hu hvu), fun d hd r => ?_⟩
    have e₁ : fanVertex U W ε ε' (fanIndex U W ε ε' (.inr d)) = cellVertex U W ε ε' d :=
      fanVertex_index _
    have hvd : (p, z) ∈ range (fanVertex U W ε ε' (fanIndex U W ε ε' (.inr d))) := by
      rw [e₁, ← r]; exact hvu
    have hCd : C ∉ range (fanVertex U W ε ε' (fanIndex U W ε ε' (.inr d))) := fun i =>
      hd (by rw [hcellC d (e₁ ▸ i)])
    exact hnot _ hvd hCd (sameW ((hkeep _ hvd hCd).trans (by rw [e₁, r])))
  -- the vertex in the foam
  have hnb : ∀ s, (p, z) ∈ edge W.vertex s → ¬ IsBoundary W.vertex s := fun s hs hb => by
    rcases Sym2.mem_iff.1 hs with r | r <;> rcases W.boundary_mem_planes s hb with ⟨i, j⟩ | ⟨i, j⟩
    · exact hz.1.ne' ((congrArg Prod.snd r).trans i)
    · exact hz.2.ne ((congrArg Prod.snd r).trans i)
    · exact hz.1.ne' ((congrArg Prod.snd r).trans j)
    · exact hz.2.ne ((congrArg Prod.snd r).trans j)
  have hpts : ((p, z) : (ℝ × ℝ) × ℝ) ∈ points W.vertex := by
    obtain ⟨m, hm⟩ := hWav
    exact Finset.mem_image.2 ⟨(Wa, m), Finset.mem_univ _, hm⟩
  have hI := LinkCorners.isInteriorLink_of_no_boundary W.toFoam hpts hnb
  have hWC := W.compatible (p, z) hpts
  -- turns at kept nodes
  have hS : IsShortening W.vertex W.toFoam.prev (fanVertex U W ε ε') next (p, z) a b C ta tb Ψ := by
    refine ⟨W.vertex_injective, W.triangle_injective, hinj', hab, hrta, hrtb, atC, hinjOn, hkeep,
      ?_, ?_, fun t hvt hnot x hxt hxv => ?_, fun t x hvt hxt hxv hnk => ?_,
      fun t' w hvt hwt hwv hwC => ?_⟩
    · rw [hΨa]
      exact ⟨hWav, hWaa, fun r => hab (h.eq_of_turns hx hmid ha hb hWav hWaa r)⟩
    · rw [hΨb]
      exact ⟨hWbv, hWbb, fun r => hab (h.eq_of_turns hx hmid ha hb hWbv r hWbb)⟩
    · have hm := hmiddle t hvt hnot
      refine ⟨fun hk => hturns x ?_, fun r => ?_, fun r => ?_⟩
      · rcases hk with r | r | ⟨t', hvt', hCt', hxt'⟩
        · exact r ▸ ha
        · exact r ▸ hb
        refine h.isTurn_of_middle hx hz hm hvt hxt hxv ?_
        rcases fanIndex_cases t' with ⟨u, rfl⟩ | ⟨d, rfl⟩ <;>
          rw [fanVertex_index] at hvt' hCt' hxt'
        · exact Or.inr (Or.inl ⟨u.1, u.2, hxt'⟩)
        · refine Or.inr (Or.inr ⟨d, fun r => hCt' ?_, hvt', hxt'⟩)
          have hde : d.1.1.1 = e := h.eq_of_outer hx d.1.1.2
            (h.cell_mem_box d (subset_convexHull ℝ _ hvt')).1
          rw [← hcentre d (Prod.ext (Subtype.ext hde) r)]
          exact mem_range_self 2
      · rw [hΨa]; exact hWauniq t ⟨hm, hvt, r ▸ hxt⟩
      · rw [hΨb]; exact hWbuniq t ⟨hm, hvt, r ▸ hxt⟩
    · -- an inner node
      have notlocal : ∀ u, IsLocal U W u → (p, z) ∈ range (W.vertex u) →
          x ∉ range (W.vertex u) := fun u hu hvu hxu =>
        hnk (Or.inr (Or.inr ⟨fanIndex U W ε ε' (.inl ⟨u, hu⟩),
          by rw [fanVertex_index]; exact hvu, by rw [fanVertex_index]; exact hlocC u hu,
          by rw [fanVertex_index]; exact hxu⟩))
      obtain ⟨i, hi⟩ := id hvt
      obtain ⟨j, hj⟩ := id hxt
      obtain ⟨c, hc0, hc⟩ := h.wall_ray hx (fun hl => notlocal t hl hvt hxt)
        (i := i) (congrArg Prod.fst hi) j
      rw [hj] at hc
      refine h.exists_other_triangle hx hz (lt_of_le_of_ne hc0 fun r => ?_) hc hvt hxt
      rw [← r, zero_smul, sub_eq_zero] at hc
      have hne : x.2 ≠ z := fun i => hxv (Prod.ext hc i)
      have hi₁ : (W.vertex t i).1 = p := congrArg Prod.fst hi
      have hj₁ : (W.vertex t j).1 = p := by rw [hj]; exact hc
      have hx' : x = (p, x.2) := Prod.ext hc rfl
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · have hs := h.upright_step_of_two hx hj₁ hi₁ (by rw [hi, hj]; exact hlt)
        rw [hi, hj] at hs
        obtain ⟨u, hu, h₁, h₂⟩ := h.exists_step_triangle hx hs
        exact notlocal u hu h₂ (hx' ▸ h₁)
      · have hs := h.upright_step_of_two hx hi₁ hj₁ (by rw [hi, hj]; exact hlt)
        rw [hi, hj] at hs
        obtain ⟨u, hu, h₁, h₂⟩ := h.exists_step_triangle hx hs
        exact notlocal u hu h₁ (hx' ▸ h₂)
    -- turns at a kept node
    have hΨv := (hpm t' hvt).1
    have hΨw := (hpm t' hvt).2 w hwt hwC
    by_cases hl : ∃ l, IsLocal U W l ∧ (p, z) ∈ range (W.vertex l) ∧ w ∈ range (W.vertex l)
    · obtain ⟨l, hl, hvl, hwl⟩ := hl
      obtain ⟨β, hβl, hβ⟩ := h.exists_local_side_map hl hwv.symm hvl hwl
      have hcard : Nat.card {u // (p, z) ∈ range (W.vertex u) ∧ w ∈ range (W.vertex u)} = 2 ∨
          Nat.card {u // (p, z) ∈ range (W.vertex u) ∧ w ∈ range (W.vertex u)} = 3 := by
        obtain ⟨k, hk⟩ := exists_side hvl hwl hwv.symm
        rw [← card_sidesAlong_eq W.vertex_injective hk]
        have h₁ := W.sides_le (l, k)
        have h₂ : 0 < (sidesAlong W.vertex (l, k)).card :=
          Finset.card_pos.2 ⟨(l, k), by simp [sidesAlong]⟩
        have h₃ := hnb (l, k) (hk ▸ Sym2.mem_mk_left _ _)
        unfold IsBoundary at h₃
        omega
      have hcomp : ∀ u, Ψ (β u).1 = u.1 := by
        intro u
        by_cases hu : IsLocal U W u.1
        · rw [hβl u hu]; exact hinl u.1 hu u.2.1
        have hcell : ¬ ∃ m, (β u).1 = fanIndex U W ε ε' (.inl m) := by
          rintro ⟨m, hm⟩
          have hmv := (β u).2
          rw [hm, fanVertex_index] at hmv
          have : β ⟨m.1, hmv⟩ = β u := Subtype.ext ((hβl ⟨m.1, hmv⟩ m.2).trans hm.symm)
          exact hu (congrArg Subtype.val (β.injective this) ▸ m.2)
        obtain ⟨d, hd⟩ := (fanIndex_cases (β u).1).resolve_left hcell
        have hvb := (β u).2.1
        have hwb := (β u).2.2
        have hnl : ¬ IsLocal U W (Ψ (β u).1) := by
          rcases img _ hvb with ⟨-, r⟩ | ⟨-, r⟩ | ⟨-, r, -⟩
          · rw [r]; exact hWam.1
          · rw [r]; exact hWbm.1
          · intro hl'
            rw [hd, fanVertex_index] at r
            obtain ⟨m, hm⟩ := h.cell_not_local d
            obtain ⟨n, hn⟩ : cellVertex U W ε ε' d m ∈ range (W.vertex (Ψ (β u).1)) := by
              rw [hd, r]; exact mem_range_self m
            exact hm (hn ▸ hl' n)
        obtain ⟨i, hi⟩ := u.2.1
        obtain ⟨j, hj⟩ := u.2.2
        obtain ⟨c, hc0, hc⟩ := h.wall_ray hx hu (i := i) (congrArg Prod.fst hi) j
        rw [hj] at hc
        obtain ⟨n, hn⟩ := id hwl
        have hwU : w.1 ∈ U := hn ▸ hl n
        have hw₁ : w.1 = p := by
          by_contra r
          refine h.ray_notMem hx (lt_of_le_of_ne hc0 fun i => r ?_)
            (by rwa [← hc, add_sub_cancel])
          rw [← i, zero_smul, sub_eq_zero] at hc; exact hc
        obtain ⟨i', hi'⟩ := (hpm _ hvb).1
        obtain ⟨j', hj'⟩ := (hpm _ hvb).2 w hwb hwC
        have hij : i ≠ j := fun r => hwv (by rw [← hj, ← r, hi])
        exact (eq_of_walls_upright h.walls h.strict h.rim hx.mem hx.inner
          (exists_of_not_isLocal hu) (exists_of_not_isLocal hnl) hij (congrArg Prod.fst hi)
          (by rw [hj]; exact hw₁) (hi'.trans hi.symm) (hj'.trans hj.symm)).symm
      set t := β.symm ⟨t', hvt, hwt⟩
      have ht : (β t).1 = t' := by simp [t]
      obtain ⟨u, hu, hu'⟩ := exists_follows_pair W.embedded hR hwv.symm β hcard hβ t
      refine ⟨(β u).1, ht ▸ hu', ?_⟩
      rw [hcomp u, show Ψ t' = t.1 by rw [← ht]; exact hcomp t]
      exact hu
    · -- two triangles on both sides
      obtain ⟨i, hi⟩ := id hΨv
      obtain ⟨j, hj⟩ := id hΨw
      obtain ⟨c, hc0, hc⟩ := h.wall_ray hx (fun r => hl ⟨_, r, hΨv, hΨw⟩)
        (i := i) (congrArg Prod.fst hi) j
      rw [hj] at hc
      have hcpos : 0 < c := lt_of_le_of_ne hc0 fun r => by
        rw [← r, zero_smul, sub_eq_zero] at hc
        have hne : w.2 ≠ z := fun i => hwv (Prod.ext hc i)
        have hi₁ : (W.vertex (Ψ t') i).1 = p := congrArg Prod.fst hi
        have hj₁ : (W.vertex (Ψ t') j).1 = p := by rw [hj]; exact hc
        have hw' : w = (p, w.2) := Prod.ext hc rfl
        rcases lt_or_gt_of_ne hne with hlt | hlt
        · have hs := h.upright_step_of_two hx hj₁ hi₁ (by rw [hi, hj]; exact hlt)
          rw [hi, hj] at hs
          obtain ⟨u, hu, h₁, h₂⟩ := h.exists_step_triangle hx hs
          exact hl ⟨u, hu, h₂, hw' ▸ h₁⟩
        · have hs := h.upright_step_of_two hx hi₁ hj₁ (by rw [hi, hj]; exact hlt)
          rw [hi, hj] at hs
          obtain ⟨u, hu, h₁, h₂⟩ := h.exists_step_triangle hx hs
          exact hl ⟨u, hu, h₁, hw' ▸ h₂⟩
      obtain ⟨u, hu, hall⟩ := h.exists_other_triangle hx hz hcpos hc hΨv hΨw
      obtain ⟨k, hk⟩ := exists_side hvt hwt hwv.symm
      obtain ⟨s', hs', hne⟩ : ∃ s' ∈ sidesAlong (fanVertex U W ε ε') (t', k), s' ≠ (t', k) := by
        rcases h.fan_edgeShape (t', k) with ⟨-, hpl⟩ | ⟨s', hs', hne, -, -⟩ | ⟨a', b', c', h3, hmem⟩
        · exfalso
          rcases Sym2.eq_iff.1 hk with ⟨r, -⟩ | ⟨-, r⟩ <;> rcases hpl with ⟨i, j⟩ | ⟨i, j⟩
          · exact hz.1.ne' ((congrArg Prod.snd r).symm.trans i)
          · exact hz.2.ne ((congrArg Prod.snd r).symm.trans i)
          · exact hz.1.ne' ((congrArg Prod.snd r).symm.trans j)
          · exact hz.2.ne ((congrArg Prod.snd r).symm.trans j)
        · exact ⟨s', by rw [hs']; simp, hne.symm⟩
        · have hmem' : (t', k) ∈ sidesAlong (fanVertex U W ε ε') a' := by
            rw [h3.sides]; simpa using hmem
          rw [sidesAlong_eq_of_mem hmem', h3.sides]
          rcases hmem with r | r | r
          exacts [⟨b', by simp, r ▸ h3.ne_ab.symm⟩, ⟨a', by simp, r ▸ h3.ne_ab⟩,
            ⟨a', by simp, r ▸ h3.ne_ac⟩]
      have hedge : edge (fanVertex U W ε ε') s' = s((p, z), w) := by
        simp only [sidesAlong, Finset.mem_filter, Finset.mem_univ, true_and] at hs'
        rw [hs', hk]
      obtain ⟨hv', hw'⟩ := mem_range_of_edge hedge
      have hne' : s'.1 ≠ t' := fun r => hne (by
        obtain ⟨s₁, s₂⟩ := s'
        dsimp only at r
        subst r
        rw [side_unique hinj' (hedge.trans hk.symm)])
      have hother : ∀ y, (p, z) ∈ range (fanVertex U W ε ε' y) →
          w ∈ range (fanVertex U W ε ε' y) → y ≠ t' → Ψ y = u := fun y hy hy' hne =>
        ((hall _).1 ⟨(hpm y hy).1, (hpm y hy).2 w hy' hwC⟩).resolve_left fun r =>
          hne (hinjOn hy hvt r)
      refine ⟨s'.1, follows_of_two hinj' hne' fun y => ⟨fun ⟨hy, hy'⟩ => ?_, ?_⟩, ?_⟩
      · by_cases r : y = t'
        · exact Or.inl r
        · exact Or.inr (hinjOn hy hv' ((hother y hy hy' r).trans (hother _ hv' hw' hne').symm))
      · rintro (rfl | rfl)
        exacts [⟨hvt, hwt⟩, ⟨hv', hw'⟩]
      · rw [hother _ hv' hw' hne']
        exact follows_of_two W.vertex_injective hu hall
  exact ⟨hS.isInteriorLink hI, hS.isCompatibleAt hI hWC⟩

end WallFrame

end FloerLinks.TangleMaps

end
