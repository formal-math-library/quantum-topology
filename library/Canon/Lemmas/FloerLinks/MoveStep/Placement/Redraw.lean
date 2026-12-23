/-
A diagram redrawn around a tangle in a smaller disc.
-/
import Canon.Lemmas.FloerLinks.MoveStep.Placement.Collar
import Canon.Lemmas.FloerLinks.MoveStep.Placement.Connectors
import Canon.Lemmas.FloerLinks.MoveStep.Placement.Pieces
import Canon.Lemmas.FloerLinks.MoveStep.Placement.Redrawing

/-!
# Redrawing

The outside of a diagram, connectors and a tangle in a smaller concentric disc whose ends they
meet form a diagram.

## Main definitions and results

* `FloerLinks.MovePlacement.connectorPiece`: connectors as a piece of a diagram.
* `FloerLinks.MovePlacement.exists_redrawing`: the redrawn diagram.
-/

noncomputable section

open Set GlFoam FoamCat

namespace FloerLinks.MovePlacement

variable {c : ℝ × ℝ} {r R : ℝ} {n K : ℕ} {φ ψ : ℕ → ℝ} {v : ℕ → ℕ → ℝ × ℝ} {ρ : ℕ → ℝ}
  {β : ℕ → ℝ → ℝ}

theorem connectorEnds_pair (v : ℕ → ℕ → ℝ × ℝ) (b : Bool) (i s : ℕ) :
    segment ℝ (connectorEnds v b i s).1 (connectorEnds v b i s).2 =
        segment ℝ (v i (s + 1)) (v i s) ∧
      ({(connectorEnds v b i s).1, (connectorEnds v b i s).2} : Set (ℝ × ℝ)) =
        {v i (s + 1), v i s} := by
  cases b
  · exact ⟨segment_symm ℝ _ _, pair_comm _ _⟩
  · exact ⟨rfl, rfl⟩

/-- The vertices of connectors are distinct. -/
theorem IsConnectors.vertex_inj (hc : IsConnectors c r R n φ ψ K v ρ β) (hr : 0 < r) {i j : ℕ}
    (hi : i < n) (hj : j < n) {s t : ℕ} (hs : s ≤ K) (ht : t ≤ K) (h : v i s = v j t) :
    i = j ∧ s = t := by
  have hρ : ρ s = ρ t := by rw [← hc.norm_vertex i s hs, ← hc.norm_vertex j t ht, h]
  have hmono : ∀ {a b : ℕ}, a < b → b ≤ K → ρ b < ρ a := fun {a b} hab hb =>
    (hc.radius_le (Nat.succ_le_of_lt hab) hb).trans_lt (hc.radius_lt a (by omega))
  obtain rfl : s = t := by
    rcases lt_trichotomy s t with hlt | heq | hlt
    exacts [absurd hρ (hmono hlt ht).ne', heq, absurd hρ (hmono hlt hs).ne]
  refine ⟨?_, rfl⟩
  obtain ⟨t, ht', hst⟩ : ∃ t < K, s = t ∨ s = t + 1 := by
    rcases Nat.eq_zero_or_pos s with rfl | h0
    exacts [⟨0, hc.pos, .inl rfl⟩, ⟨s - 1, by omega, .inr (by omega)⟩]
  have key : ∀ k < n, ∃ σ, 0 < σ ∧ σ = ρ s ∧ v k s = polarPoint c σ (β k σ) := fun k hk => by
    obtain ⟨σ, hσ, e⟩ := (hc.mem_segment_iff k hk.le t ht' (v k s)).1 (by
      rcases hst with rfl | rfl
      exacts [right_mem_segment ℝ _ _, left_mem_segment ℝ _ _])
    have hpos : 0 < σ := hr.trans_le ((hc.radius_bounds (show t + 1 ≤ K from ht')).1.trans hσ.1)
    refine ⟨σ, hpos, ?_, e⟩
    rw [← hc.norm_vertex k s hs, e, norm_planeVector_polarPoint c hpos.le]
  obtain ⟨σ, hσ, rfl, e₁⟩ := key i hi
  obtain ⟨_, -, rfl, e₂⟩ := key j hj
  obtain ⟨k, hk⟩ := angle_eq_of_polarPoint_eq hσ (e₁.symm.trans (h.trans e₂))
  exact ((hc.knots _).eq_of_eq_add_int hi hj hk).1

/-- The segments of the connectors, run inwards for `false`, as a piece. -/
def connectorPiece (hr : 0 < r) (hc : IsConnectors c r R n φ ψ K v ρ β) (side : Fin n → Bool) :
    Piece (Fin n × Fin K) Empty where
  tail e := (connectorEnds v (side e.1) e.1 e.2).1
  head e := (connectorEnds v (side e.1) e.1 e.2).2
  overEdge := Empty.elim
  underEdge := Empty.elim
  tail_ne_head := by
    rintro ⟨i, s⟩ h
    rcases hb : side i <;> simp only [connectorEnds, hb, Bool.false_eq_true, if_false, if_true] at h
    · exact absurd (hc.vertex_inj hr i.isLt i.isLt s.isLt.le s.isLt h).2 (Nat.lt_succ_self _).ne
    · exact absurd (hc.vertex_inj hr i.isLt i.isLt s.isLt s.isLt.le h).2 (Nat.succ_ne_self _)
  tail_injective := by
    rintro ⟨i, s⟩ ⟨j, t⟩ h
    have key : ∀ p q, p ≤ K → q ≤ K → v i p = v j q → i = j ∧ p = q := fun p q hp hq e =>
      (hc.vertex_inj hr i.isLt j.isLt hp hq e).imp Fin.ext id
    rcases hb : side i <;> rcases hb' : side j <;>
      simp only [connectorEnds, hb, hb', Bool.false_eq_true, if_false, if_true] at h <;>
      obtain ⟨rfl, e⟩ := key _ _ (by omega) (by omega) h <;> simp_all [Fin.ext_iff]
  head_injective := by
    rintro ⟨i, s⟩ ⟨j, t⟩ h
    have key : ∀ p q, p ≤ K → q ≤ K → v i p = v j q → i = j ∧ p = q := fun p q hp hq e =>
      (hc.vertex_inj hr i.isLt j.isLt hp hq e).imp Fin.ext id
    rcases hb : side i <;> rcases hb' : side j <;>
      simp only [connectorEnds, hb, hb', Bool.false_eq_true, if_false, if_true] at h <;>
      obtain ⟨rfl, e⟩ := key _ _ (by omega) (by omega) h <;> simp_all [Fin.ext_iff]
  crossing_injective := by rintro (⟨⟨⟩⟩ | ⟨⟨⟩⟩)
  crosses := by rintro ⟨⟩
  meet := by
    rintro ⟨i, s⟩ ⟨j, t⟩ hne -
    rw [(connectorEnds_pair v _ _ _).1, (connectorEnds_pair v _ _ _).1,
      (connectorEnds_pair v _ _ _).2, (connectorEnds_pair v _ _ _).2]
    exact hc.segment_inter hr i.isLt j.isLt s.isLt t.isLt fun e =>
      hne (Prod.ext (Fin.ext (Prod.mk.inj e).1) (Fin.ext (Prod.mk.inj e).2))
  quad_edge := by rintro ⟨⟩
  quad_quad := by rintro ⟨⟩

variable {D S : DrawnDiagram} {a m : ℕ} {L LS : Fin a → ℕ} {g : Fin a → ℕ → Fin D.numEdges}
  {gS : Fin a → ℕ → Fin S.numEdges}

/-- **Redrawing.**  A diagram is redrawn with a tangle in a smaller disc, connectors joining the
ends of corresponding arcs. -/
theorem exists_redrawing (hr : 0 < r) (hrR : r < R) (hD : FitsDisc D (roundDisc c R) m)
    (hclean : IsCleanRim D (roundDisc c R)) (h : IsArcIndex D (roundDisc c R) L g)
    (hS : FitsDisc S (roundDisc c r) 0) (hS' : IsArcIndex S (roundDisc c r) LS gS)
    {f : Fin n → Fin a × Bool} (hf : Function.Bijective f)
    (hc : IsConnectors c r R n φ ψ K v ρ β)
    (hφ : ∀ i : Fin n, h.rimPoint (f i) = polarPoint c R (φ i))
    (hψ : ∀ i : Fin n, hS'.rimPoint (f i) = polarPoint c r (ψ i)) :
    ∃ E, E.IsUncoloured ∧ IsRedrawing E D S c R r m K (fun i => (f i).2) v := by
  classical
  have hR := hr.trans hrR
  set side : Fin n → Bool := fun i => (f i).2 with hside
  have hv0 : ∀ i : Fin n, v i 0 = h.rimPoint (f i) := fun i => (hc.start i).trans (hφ i).symm
  have hvK : ∀ i : Fin n, v i K = hS'.rimPoint (f i) := fun i => (hc.finish i).trans (hψ i).symm
  -- radii
  have hvb : ∀ (i : Fin n) (s : ℕ), s ≤ K →
      r ≤ ‖planeVector c (v i s)‖ ∧ ‖planeVector c (v i s)‖ ≤ R ∧
        (s < K → r < ‖planeVector c (v i s)‖) ∧ (0 < s → ‖planeVector c (v i s)‖ < R) := by
    intro i s hs
    rw [hc.norm_vertex i s hs]
    refine ⟨(hc.radius_bounds hs).1, (hc.radius_bounds hs).2, fun hlt => ?_, fun h0 => ?_⟩
    · exact lt_of_le_of_lt (hc.radius_bounds (show s + 1 ≤ K from hlt)).1 (hc.radius_lt s hlt)
    · obtain ⟨d, rfl⟩ : ∃ d, s = d + 1 := ⟨s - 1, by omega⟩
      exact lt_of_lt_of_le (hc.radius_lt d hs) (hc.radius_bounds (show d ≤ K by omega)).2
  have hseg : ∀ (i : Fin n), ∀ s < K, ∀ x ∈ segment ℝ (v i (s + 1)) (v i s),
      r ≤ ‖planeVector c x‖ ∧ (‖planeVector c x‖ ≤ r → s + 1 = K ∧ x = v i K) := by
    intro i s hs x hx
    obtain ⟨σ, hσ, rfl⟩ := (hc.mem_segment_iff i i.isLt.le s hs x).1 hx
    have hrσ : r ≤ σ := (hc.radius_bounds (show s + 1 ≤ K from hs)).1.trans hσ.1
    rw [norm_planeVector_polarPoint c (hr.le.trans hrσ)]
    refine ⟨hrσ, fun hle => ?_⟩
    obtain rfl : σ = r := le_antisymm hle hrσ
    have hsK : s + 1 = K := by
      by_contra hne
      have := hc.radius_lt (s + 1) (by omega)
      linarith [(hc.radius_bounds (show s + 1 + 1 ≤ K by omega)).1, hσ.1]
    exact ⟨hsK, by rw [hc.finish i, hc.angle_inside i i.isLt.le σ le_rfl]⟩
  -- the three pieces
  let P₀ := Piece.ofDiagram D (fun e => ¬InDisc D (roundDisc c R) e)
    (Fin.castLE hD.1 : Fin m → Fin D.numCrossings) (Fin.castLE_injective _)
    (fun x => (not_inDisc_of_outer (strictConvex_roundDisc c R).convex
      ⟨c, lt_mem_interior (by simp; positivity)⟩ hD x.isLt).1)
    (fun x => (not_inDisc_of_outer (strictConvex_roundDisc c R).convex
      ⟨c, lt_mem_interior (by simp; positivity)⟩ hD x.isLt).2)
    fun x hx _ => ⟨⟨x, not_le.1 fun hle => hx (hD.2.2.2 x hle).1⟩, rfl⟩
  let P₁ := connectorPiece hr hc side
  let Q := Piece.ofDiagram S (fun e => InDisc S (roundDisc c r) e) id Function.injective_id
    (fun x => (hS.2.2.2 x (Nat.zero_le _)).1) (fun x => (hS.2.2.2 x (Nat.zero_le _)).2)
    fun x _ _ => ⟨x, rfl⟩
  have hint : ∀ {ρ : ℝ}, 0 < ρ → ∀ {x : ℝ × ℝ}, ρ ≤ ‖planeVector c x‖ →
      x ∉ interior (roundDisc c ρ) := by
    intro ρ hρ x hx hi
    exact hx.not_gt ((mem_interior_roundDisc_iff hρ).1 hi)
  have hQin : Q.Inside (roundDisc c r) := fun e => e.2
  have hP₁out : P₁.Outside (roundDisc c r) := by
    refine ⟨?_, fun x => x.elim⟩
    rintro ⟨i, s⟩
    refine eq_empty_iff_forall_notMem.2 fun x hx => hint hr ?_ hx.2
    exact (hseg i s s.isLt x ((connectorEnds_pair v _ _ _).1 ▸ hx.1)).1
  have hP₁Q : P₁.MeetsProperly Q (roundDisc c r) := by
    intro x hx hxi
    have hxr : ‖planeVector c x‖ ≤ r := (mem_roundDisc_iff hr.le).1 (by
      rcases hx with ⟨e, rfl⟩ | ⟨e, rfl⟩
      exacts [(hQin e).1, (hQin e).2])
    refine ⟨?_, fun y => y.elim⟩
    rintro ⟨i, s⟩ hxs
    obtain ⟨hsK, rfl⟩ := (hseg i s s.isLt x ((connectorEnds_pair v _ _ _).1 ▸ hxs)).2 hxr
    show _ ∈ ({(connectorEnds v (side i) i s).1, (connectorEnds v (side i) i s).2} : Set (ℝ × ℝ))
    rw [(connectorEnds_pair v _ _ _).2]
    exact .inl (congrArg (v i) hsK.symm)
  have hrim : ∀ x, hS'.rimPoint x ∈ roundDisc c r := hS'.rimPoint_mem
  have hP₁Qt : ∀ e e', P₁.tail e ≠ Q.tail e' := by
    rintro ⟨i, s⟩ ⟨e', he'⟩ he
    have hle := (mem_roundDisc_iff hr.le).1 he'.1
    change (connectorEnds v (side i) i s).1 = S.tail e' at he
    rcases hb : (f i).2 <;>
      simp only [hside, connectorEnds, hb, Bool.false_eq_true, if_false, if_true] at he <;>
      rw [← he] at hle
    · exact hle.not_gt ((hvb i s s.isLt.le).2.2.1 s.isLt)
    · obtain ⟨hsK, -⟩ := (hseg i s s.isLt _ (left_mem_segment ℝ _ _)).2 hle
      rw [hsK, hvK i, show f i = ((f i).1, true) from Prod.ext rfl hb] at he
      obtain ⟨j, l, hl, rfl⟩ := hS'.cover e' he'
      rcases l with _ | d
      · exact hS'.ends_ne (f i).1 j he
      · obtain ⟨rfl, hd⟩ := hS'.inj (f i).1 j _ (Nat.sub_lt (hS'.length_pos _) one_pos) d (by omega)
          (S.head_injective (he.trans (hS'.next j d hl)))
        omega
  have hP₁Qh : ∀ e e', P₁.head e ≠ Q.head e' := by
    rintro ⟨i, s⟩ ⟨e', he'⟩ he
    have hle := (mem_roundDisc_iff hr.le).1 he'.2
    change (connectorEnds v (side i) i s).2 = S.head e' at he
    rcases hb : (f i).2 <;>
      simp only [hside, connectorEnds, hb, Bool.false_eq_true, if_false, if_true] at he <;>
      rw [← he] at hle
    · obtain ⟨hsK, -⟩ := (hseg i s s.isLt _ (left_mem_segment ℝ _ _)).2 hle
      rw [hsK, hvK i, show f i = ((f i).1, false) from Prod.ext rfl hb] at he
      obtain ⟨j, l, hl, rfl⟩ := hS'.cover e' he'
      rcases Nat.lt_or_ge (l + 1) (LS j) with hlt | hge
      · obtain ⟨rfl, h0⟩ := hS'.inj (f i).1 j 0 (hS'.length_pos _) (l + 1) hlt
          (S.tail_injective (he.trans (hS'.next j l hlt).symm))
        omega
      · obtain rfl : l = LS j - 1 := by omega
        exact hS'.ends_ne j (f i).1 he.symm
    · exact hle.not_gt ((hvb i s s.isLt.le).2.2.1 s.isLt)
  let M := P₁.glue Q (strictConvex_roundDisc c r) hP₁out hQin hP₁Q hP₁Qt hP₁Qh
  have hrR' : roundDisc c r ⊆ roundDisc c R := fun x hx =>
    (mem_roundDisc_iff hR.le).2 (((mem_roundDisc_iff hr.le).1 hx).trans hrR.le)
  have hMin : M.Inside (roundDisc c R) := by
    rintro (⟨i, s⟩ | e)
    · have key : ∀ p ≤ K, v i p ∈ roundDisc c R := fun p hp =>
        (mem_roundDisc_iff hR.le).2 (hvb i p hp).2.1
      show (connectorEnds v (side i) i s).1 ∈ _ ∧ (connectorEnds v (side i) i s).2 ∈ _
      rcases hb : side i <;> simp only [connectorEnds, Bool.false_eq_true, if_false, if_true]
      exacts [⟨key _ s.isLt.le, key _ s.isLt⟩, ⟨key _ s.isLt, key _ s.isLt.le⟩]
    · exact ⟨hrR' (hQin e).1, hrR' (hQin e).2⟩
  -- a vertex of the middle on the rim is where a connector starts
  have hMrim : ∀ x ∈ M.vertices, x ∉ interior (roundDisc c R) →
      ∃ i : Fin n, x = h.rimPoint (f i) := by
    intro x hx hxi
    have hge : R ≤ ‖planeVector c x‖ := not_lt.1 fun hlt =>
      hxi ((mem_interior_roundDisc_iff hR).2 hlt)
    have hconn : ∀ (i : Fin n) (p : ℕ), p ≤ K → x = v i p → x = h.rimPoint (f i) := by
      rintro i p hp rfl
      rcases Nat.eq_zero_or_pos p with rfl | hp0
      exacts [hv0 i, absurd hge ((hvb i p hp).2.2.2 hp0).not_ge]
    have hsmall : x ∉ roundDisc c r := fun hin =>
      (((mem_roundDisc_iff hr.le).1 hin).trans_lt hrR).not_ge hge
    rcases hx with ⟨⟨i, s⟩ | e, rfl⟩ | ⟨⟨i, s⟩ | e, rfl⟩
    · refine ⟨i, ?_⟩
      rcases hb : side i
      exacts [hconn i s s.isLt.le (by simp [M, Piece.glue, P₁, connectorPiece, connectorEnds, hb]),
        hconn i (s + 1) s.isLt (by simp [M, Piece.glue, P₁, connectorPiece, connectorEnds, hb])]
    · exact absurd (hQin e).1 hsmall
    · refine ⟨i, ?_⟩
      rcases hb : side i
      exacts [hconn i (s + 1) s.isLt (by simp [M, Piece.glue, P₁, connectorPiece, connectorEnds, hb]),
        hconn i s s.isLt.le (by simp [M, Piece.glue, P₁, connectorPiece, connectorEnds, hb])]
    · exact absurd (hQin e).2 hsmall
  have hP₀out : P₀.Outside (roundDisc c R) :=
    ⟨fun e => (hD.2.1 e.1).resolve_left e.2, fun x => hD.2.2.1 _ x.isLt⟩
  have hP₀M : P₀.MeetsProperly M (roundDisc c R) := by
    intro x hx hxi
    obtain ⟨i, rfl⟩ := hMrim x hx hxi
    constructor
    · rintro ⟨e, he⟩ hxe
      rcases hclean e he _ hxe (h.rimPoint_mem _) with ⟨q, -⟩ | ⟨q, -⟩
      exacts [.inl q, .inr q]
    · intro y hy
      obtain ⟨e, he, hend⟩ : ∃ e, InDisc D (roundDisc c R) e ∧
          h.rimPoint (f i) ∈ ({D.tail e, D.head e} : Set (ℝ × ℝ)) := by
        obtain ⟨j, _ | _⟩ := f i
        exacts [⟨_, (h.isEntry j).1, .inl rfl⟩, ⟨_, (h.isExit j).1, .inr rfl⟩]
      have hno : ¬InDisc D (roundDisc c R) (D.overEdge (Fin.castLE hD.1 y)) := (P₀.overEdge y).2
      have hnu : ¬InDisc D (roundDisc c R) (D.underEdge (Fin.castLE hD.1 y)) := (P₀.underEdge y).2
      exact (D.quad_edge (Fin.castLE hD.1 y) e (fun q => hno (q ▸ he))
        (fun q => hnu (q ▸ he)) ⟨hy, segment_pair_subset hend⟩).1
  have hP₀Mt : ∀ e e', P₀.tail e ≠ M.tail e' := by
    rintro ⟨e, he⟩ e' heq
    change D.tail e = _ at heq
    have hxi : M.tail e' ∉ interior (roundDisc c R) :=
      heq ▸ notMem_interior_of_not_inDisc hD he (left_mem_segment ℝ _ _)
    rcases e' with ⟨i, s⟩ | e'
    · have hxv : M.tail (.inl (i, s)) = (connectorEnds v (side i) i s).1 := rfl
      rw [hxv] at hxi heq
      rcases hb : (f i).2 <;>
        simp only [hside, connectorEnds, hb, Bool.false_eq_true, if_false, if_true] at hxi heq
      · have hs0 : (s : ℕ) = 0 := by
          by_contra h0
          exact hxi ((mem_interior_roundDisc_iff hR).2
            ((hvb i s s.isLt.le).2.2.2 (Nat.pos_of_ne_zero h0)))
        rw [hs0, hv0, show f i = ((f i).1, false) from Prod.ext rfl hb] at heq
        exact he (D.tail_injective heq ▸ (h.isEntry _).1)
      · exact hxi ((mem_interior_roundDisc_iff hR).2
          ((hvb i _ s.isLt).2.2.2 (Nat.succ_pos _)))
    · exact hxi ((mem_interior_roundDisc_iff hR).2
        (((mem_roundDisc_iff hr.le).1 (hQin e').1).trans_lt hrR))
  have hP₀Mh : ∀ e e', P₀.head e ≠ M.head e' := by
    rintro ⟨e, he⟩ e' heq
    change D.head e = _ at heq
    have hxi : M.head e' ∉ interior (roundDisc c R) :=
      heq ▸ notMem_interior_of_not_inDisc hD he (right_mem_segment ℝ _ _)
    rcases e' with ⟨i, s⟩ | e'
    · have hxv : M.head (.inl (i, s)) = (connectorEnds v (side i) i s).2 := rfl
      rw [hxv] at hxi heq
      rcases hb : (f i).2 <;>
        simp only [hside, connectorEnds, hb, Bool.false_eq_true, if_false, if_true] at hxi heq
      · exact hxi ((mem_interior_roundDisc_iff hR).2
          ((hvb i _ s.isLt).2.2.2 (Nat.succ_pos _)))
      · have hs0 : (s : ℕ) = 0 := by
          by_contra h0
          exact hxi ((mem_interior_roundDisc_iff hR).2
            ((hvb i s s.isLt.le).2.2.2 (Nat.pos_of_ne_zero h0)))
        rw [hs0, hv0, show f i = ((f i).1, true) from Prod.ext rfl hb] at heq
        exact he (D.head_injective heq ▸ (h.isExit _).1)
    · exact hxi ((mem_interior_roundDisc_iff hR).2
        (((mem_roundDisc_iff hr.le).1 (hQin e').2).trans_lt hrR))
  let W := P₀.glue M (strictConvex_roundDisc c R) hP₀out hMin hP₀M hP₀Mt hP₀Mh
  -- closedness
  have hconn : ∀ x : Fin a × Bool, ∃ i : Fin n, f i = x := hf.2
  have hclosed : W.IsClosed := by
    constructor
    · rintro (⟨e, he⟩ | ⟨i, s⟩ | ⟨e, he⟩)
      · obtain ⟨e', he'⟩ := (D.existsUnique_next e).exists
        by_cases hin : InDisc D (roundDisc c R) e'
        · obtain ⟨j, k, hk, rfl⟩ := h.cover e' hin
          rcases k with _ | d
          · obtain ⟨i, hi⟩ := hconn (j, false)
            refine ⟨.inr (.inl (i, ⟨0, hc.pos⟩)), ?_⟩
            show (connectorEnds v (side i) i 0).1 = _
            rw [connectorEnds, show side i = false from congrArg Prod.snd hi, if_neg Bool.false_ne_true,
              hv0, hi]
            exact he'
          · exact absurd (D.head_injective ((h.next j d hk).symm.trans he') ▸
              h.inDisc j d (by omega)) he
        · exact ⟨.inl ⟨e', hin⟩, he'⟩
      · show ∃ e', W.tail e' = (connectorEnds v (side i) i s).2
        rcases hb : (f i).2 <;>
          simp only [hside, connectorEnds, hb, Bool.false_eq_true, if_false, if_true]
        · rcases Nat.lt_or_ge (s + 1 : ℕ) K with hlt | hge
          · refine ⟨.inr (.inl (i, ⟨s + 1, hlt⟩)), ?_⟩
            show (connectorEnds v (side i) i (s + 1)).1 = _
            simp [hside, connectorEnds, hb]
          · refine ⟨.inr (.inr ⟨gS (f i).1 0, (hS'.isEntry _).1⟩), ?_⟩
            rw [show (s : ℕ) + 1 = K by omega, hvK, show f i = ((f i).1, false) from Prod.ext rfl hb]
            rfl
        · rcases Nat.eq_zero_or_pos (s : ℕ) with h0 | h0
          · refine ⟨.inl ⟨h.stub ((f i).1, true), h.not_inDisc_stub _⟩, ?_⟩
            rw [h0, hv0, show f i = ((f i).1, true) from Prod.ext rfl hb]
            exact h.tail_stub_true _
          · refine ⟨.inr (.inl (i, ⟨s - 1, by omega⟩)), ?_⟩
            show (connectorEnds v (side i) i ((s : ℕ) - 1)).1 = _
            simp only [hside, connectorEnds, hb, if_true]
            rw [Nat.sub_add_cancel h0]
      · obtain ⟨j, k, hk, rfl⟩ := hS'.cover e he
        rcases Nat.lt_or_ge (k + 1) (LS j) with hlt | hge
        · exact ⟨.inr (.inr ⟨gS j (k + 1), hS'.inDisc j _ hlt⟩), hS'.next j k hlt⟩
        · obtain ⟨i, hi⟩ := hconn (j, true)
          refine ⟨.inr (.inl (i, ⟨K - 1, Nat.sub_lt hc.pos one_pos⟩)), ?_⟩
          show (connectorEnds v (side i) i (K - 1)).1 = S.head (gS j k)
          rw [connectorEnds, show side i = true from congrArg Prod.snd hi, if_pos rfl,
            Nat.sub_add_cancel hc.pos, hvK, hi, show k = LS j - 1 by omega]
          rfl
    · rintro (⟨e, he⟩ | ⟨i, s⟩ | ⟨e, he⟩)
      · obtain ⟨e', he'⟩ := (D.existsUnique_prev e).exists
        by_cases hin : InDisc D (roundDisc c R) e'
        · obtain ⟨j, k, hk, rfl⟩ := h.cover e' hin
          rcases Nat.lt_or_ge (k + 1) (L j) with hlt | hge
          · exact absurd (D.tail_injective ((h.next j k hlt).trans he') ▸
              h.inDisc j (k + 1) hlt) he
          · obtain ⟨i, hi⟩ := hconn (j, true)
            refine ⟨.inr (.inl (i, ⟨0, hc.pos⟩)), ?_⟩
            show (connectorEnds v (side i) i 0).2 = _
            rw [connectorEnds, show side i = true from congrArg Prod.snd hi, if_pos rfl, hv0, hi]
            rw [show k = L j - 1 by omega] at he'
            exact he'
        · exact ⟨.inl ⟨e', hin⟩, he'⟩
      · show ∃ e', W.head e' = (connectorEnds v (side i) i s).1
        rcases hb : (f i).2 <;>
          simp only [hside, connectorEnds, hb, Bool.false_eq_true, if_false, if_true]
        · rcases Nat.eq_zero_or_pos (s : ℕ) with h0 | h0
          · refine ⟨.inl ⟨h.stub ((f i).1, false), h.not_inDisc_stub _⟩, ?_⟩
            rw [h0, hv0, show f i = ((f i).1, false) from Prod.ext rfl hb]
            exact h.head_stub_false _
          · refine ⟨.inr (.inl (i, ⟨s - 1, by omega⟩)), ?_⟩
            show (connectorEnds v (side i) i ((s : ℕ) - 1)).2 = _
            simp only [hside, connectorEnds, hb, Bool.false_eq_true, if_false]
            rw [Nat.sub_add_cancel h0]
        · rcases Nat.lt_or_ge (s + 1 : ℕ) K with hlt | hge
          · refine ⟨.inr (.inl (i, ⟨s + 1, hlt⟩)), ?_⟩
            show (connectorEnds v (side i) i (s + 1)).2 = _
            simp [hside, connectorEnds, hb]
          · refine ⟨.inr (.inr ⟨gS (f i).1 (LS (f i).1 - 1), (hS'.isExit _).1⟩), ?_⟩
            rw [show (s : ℕ) + 1 = K by omega, hvK, show f i = ((f i).1, true) from Prod.ext rfl hb]
            rfl
      · obtain ⟨j, k, hk, rfl⟩ := hS'.cover e he
        rcases k with _ | d
        · obtain ⟨i, hi⟩ := hconn (j, false)
          refine ⟨.inr (.inl (i, ⟨K - 1, Nat.sub_lt hc.pos one_pos⟩)), ?_⟩
          show (connectorEnds v (side i) i (K - 1)).2 = S.tail (gS j 0)
          rw [connectorEnds, show side i = false from congrArg Prod.snd hi,
            if_neg Bool.false_ne_true, Nat.sub_add_cancel hc.pos, hvK, hi]
          rfl
        · exact ⟨.inr (.inr ⟨gS j d, hS'.inDisc j d (by omega)⟩), (hS'.next j d hk).symm⟩
  -- the diagram
  let eι := Fintype.equivFin
    ({e // ¬InDisc D (roundDisc c R) e} ⊕ (Fin n × Fin K) ⊕ {e // InDisc S (roundDisc c r) e})
  let eκ : Fin m ⊕ Empty ⊕ Fin S.numCrossings ≃ Fin (m + S.numCrossings) :=
    ((Equiv.refl _).sumCongr (Equiv.emptySum _ _)).trans finSumFinEquiv
  let E := W.toDiagram hclosed eι eκ
  have hpair : ∀ y, (E.tail (eι y), E.head (eι y)) = (W.tail y, W.head y) := fun y => by
    simp [E, Piece.toDiagram]
  have hout₀ : ∀ e : {e // ¬InDisc D (roundDisc c R) e},
      ¬InDisc E (roundDisc c r) (eι (.inl e)) := by
    rintro ⟨e, he⟩ ⟨h₁, -⟩
    rw [(Prod.mk.inj (hpair _)).1] at h₁
    exact notMem_interior_of_not_inDisc hD he (left_mem_segment ℝ _ _)
      ((mem_interior_roundDisc_iff hR).2 (((mem_roundDisc_iff hr.le).1 h₁).trans_lt hrR))
  have hout₁ : ∀ e : Fin n × Fin K, ¬InDisc E (roundDisc c r) (eι (.inr (.inl e))) := by
    rintro ⟨i, s⟩ ⟨h₁, h₂⟩
    rw [(Prod.mk.inj (hpair _)).1] at h₁
    rw [(Prod.mk.inj (hpair _)).2] at h₂
    change (connectorEnds v (side i) i s).1 ∈ _ at h₁
    change (connectorEnds v (side i) i s).2 ∈ _ at h₂
    rw [mem_roundDisc_iff hr.le] at h₁ h₂
    have := (hvb i s s.isLt.le).2.2.1 s.isLt
    rcases hb : side i <;> simp only [connectorEnds, hb, Bool.false_eq_true, if_false, if_true] at h₁ h₂
    exacts [this.not_ge h₁, this.not_ge h₂]
  have hin₂ : ∀ e, InDisc E (roundDisc c r) (eι (.inr (.inr e))) := fun e => by
    refine ⟨?_, ?_⟩
    · rw [(Prod.mk.inj (hpair _)).1]; exact (hQin e).1
    · rw [(Prod.mk.inj (hpair _)).2]; exact (hQin e).2
  have hover : ∀ y, E.overEdge (eκ y) = eι (W.overEdge y) ∧
      E.underEdge (eκ y) = eι (W.underEdge y) := fun y => by
    simp [E, Piece.toDiagram]
  refine ⟨E, fun _ => rfl, ⟨?_, ⟨?_, ?_, ?_⟩, ⟨Nat.le_add_right _ _, ?_, ?_, ?_⟩, ?_⟩⟩
  · ext x
    simp only [mem_ofPred_eq, mem_union]
    constructor
    · rintro ⟨i, hi, rfl⟩
      obtain ⟨y, rfl⟩ := eι.surjective i
      rw [hpair]
      rcases y with ⟨e, he⟩ | ⟨i', s⟩ | e
      exacts [.inl ⟨e, he, rfl⟩, .inr ⟨i', s, s.isLt, rfl⟩, absurd (hin₂ e) hi]
    · rintro (⟨e, he, rfl⟩ | ⟨i, s, hs, rfl⟩)
      exacts [⟨_, hout₀ ⟨e, he⟩, (hpair (.inl ⟨e, he⟩)).symm⟩,
        ⟨_, hout₁ (i, ⟨s, hs⟩), (hpair (.inr (.inl (i, ⟨s, hs⟩)))).symm⟩]
  · ext x
    simp only [mem_ofPred_eq]
    constructor
    · rintro ⟨e, he, rfl⟩
      exact ⟨_, hin₂ ⟨e, he⟩, (hpair (.inr (.inr ⟨e, he⟩))).symm⟩
    · rintro ⟨i, hi, rfl⟩
      obtain ⟨y, rfl⟩ := eι.surjective i
      rw [hpair]
      rcases y with e | e | ⟨e, he⟩
      exacts [absurd hi (hout₀ e), absurd hi (hout₁ e), ⟨e, he, rfl⟩]
  · show S.numCrossings + m = m + S.numCrossings + 0
    omega
  · intro x x' _ hx
    obtain rfl : eκ (.inr (.inr x)) = x' := Fin.ext (by simp [eκ] at hx ⊢; omega)
    rw [(hover _).1, (hover _).2]
    have h₁ := Prod.mk.inj (hpair (W.overEdge (.inr (.inr x))))
    have h₂ := Prod.mk.inj (hpair (W.underEdge (.inr (.inr x))))
    exact ⟨h₁.1.symm, h₁.2.symm, h₂.1.symm, h₂.2.symm⟩
  · intro i
    obtain ⟨y, rfl⟩ := eι.surjective i
    rw [(Prod.mk.inj (hpair y)).1, (Prod.mk.inj (hpair y)).2]
    rcases y with ⟨e, he⟩ | ⟨i', s⟩ | e
    · refine .inr (eq_empty_iff_forall_notMem.2 fun z hz => ?_)
      exact notMem_interior_of_not_inDisc hD he hz.1 (interior_mono hrR' hz.2)
    · exact .inr (hP₁out.1 (i', s))
    · exact .inl (hin₂ e)
  · intro x hx
    obtain ⟨y, rfl⟩ := eκ.surjective x
    rcases y with y | y | y
    · refine eq_empty_iff_forall_notMem.2 fun z hz => ?_
      refine eq_empty_iff_forall_notMem.1 (hP₀out.2 y) z ⟨?_, interior_mono hrR' hz.2⟩
      have : z ∈ convexHull ℝ ({E.tail (E.overEdge (eκ (.inl y))),
          E.head (E.overEdge (eκ (.inl y))), E.tail (E.underEdge (eκ (.inl y))),
          E.head (E.underEdge (eκ (.inl y)))} : Set (ℝ × ℝ)) := hz.1
      rw [(hover _).1, (hover _).2, (Prod.mk.inj (hpair _)).1, (Prod.mk.inj (hpair _)).2,
        (Prod.mk.inj (hpair _)).1, (Prod.mk.inj (hpair _)).2] at this
      exact this
    · exact y.elim
    · simp [eκ] at hx
  · intro x hx
    obtain ⟨y, rfl⟩ := eκ.surjective x
    rcases y with y | y | y
    · simp [eκ] at hx; omega
    · exact y.elim
    · rw [(hover _).1, (hover _).2]
      exact ⟨hin₂ _, hin₂ _⟩
  · intro x y hxy hlt
    obtain ⟨z, rfl⟩ := eκ.surjective x
    rcases z with z | z | z
    · have hzy : Fin.castLE hD.1 z = y := Fin.ext (by simpa [eκ] using hxy)
      have h₁ := Prod.mk.inj (hpair (W.overEdge (.inl z)))
      have h₂ := Prod.mk.inj (hpair (W.underEdge (.inl z)))
      rw [(hover _).1, (hover _).2, ← hzy]
      exact ⟨h₁.1, h₁.2, h₂.1, h₂.2⟩
    · exact z.elim
    · simp [eκ] at hlt

end FloerLinks.MovePlacement

end
