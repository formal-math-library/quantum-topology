/-
The third Reidemeister move on plane diagrams, read on Gauss diagrams.
-/
import Canon.Lemmas.GaussDiagram.PlaneChange
import Canon.Lemmas.GaussDiagram.PlaneDiagram
import Canon.Lemmas.GaussDiagram.ThirdMove
import Canon.Lemmas.Diagram.PresentsTriangle

/-!
# The third Reidemeister move, from plane diagrams to Gauss diagrams  It proves that moving a strand of a plane diagram across a crossing
changes each of its Gauss diagrams by a third Reidemeister move on Gauss diagrams:
`Diagram.PlaneDiagram.SlidesTriangle.isOmega3Move`.

The arrows of the two Gauss diagrams correspond through their crossings: a crossing outside the
disc of the move is kept, and the three crossings of the triangle become the three crossings of
the triangle after the move.  The arrow ends correspond through their positions on the circles,
by the passage of the crossing parameters `Diagram.PlaneDiagram.triRel`: on each of the three
strands the two ends change places.  The orders of the ends on the three strands obey the rule of
the third move on Gauss diagrams because the three corners of the triangle turn the same way
(`Diagram.PlaneDiagram.SlidesTriangle.turns`, `GaussDiagramB.triangle_order_rule`).
-/

open Set

namespace GaussDiagramB

/-- The rule of the orders in a triangle.  Let `P`, `Q`, `R` say which of the two crossings comes
first on the top, the middle and the bottom strand of a triangle, and let `εx`, `εy`, `εz` be the
signs of the three crossings.  If the three corners turn the same way, then the order on the top
strand is given by the order on the bottom strand and the signs of the crossings of the middle
strand, and the order on the middle strand by the order on the bottom strand and the signs of the
crossings of the top strand. -/
theorem triangle_order_rule {P Q R : Prop} {εx εy εz o : ℤˣ}
    (h1 : ((P ↔ Q) ↔ εx = 1) ↔ ((P ↔ R) ↔ εy = 1))
    (h2 : ((P ↔ R) ↔ εy = 1) ↔ ((Q ↔ R) ↔ εz = 1)) (ho : o = 1 ↔ R) :
    (P ↔ o * εx * εz = 1) ∧ (Q ↔ o * εx * εy = 1) := by
  have hne : (-1 : ℤˣ) ≠ 1 := by decide
  rcases Int.units_eq_one_or εx with rfl | rfl <;> rcases Int.units_eq_one_or εy with rfl | rfl <;>
    rcases Int.units_eq_one_or εz with rfl | rfl <;> rcases Int.units_eq_one_or o with rfl | rfl <;>
    by_cases hP : P <;> by_cases hQ : Q <;> by_cases hR : R <;>
    simp_all

end GaussDiagramB

namespace Diagram

namespace PlaneDiagram

open GaussDiagramB

variable {n : ℕ} {D D' : PlaneDiagram n} {c : EuclideanSpace ℝ (Fin 2)} {r : ℝ}

/-- **The third Reidemeister move on Gauss diagrams.**  If the plane diagram `D'` is obtained from
the plane diagram `D` by moving a strand across a crossing, then every Gauss diagram of `D'` is
obtained from every Gauss diagram of `D` by a third Reidemeister move on Gauss diagrams: the
arrows of the three crossings of the triangle exchange their ends along the three strands. -/
theorem SlidesTriangle.isOmega3Move {i j k : Fin n} {a b a' b' a'' b'' : ℝ}
    {x y z x' y' z' : ℝ × ℝ}
    (h : SlidesTriangle D D' c r i j k a b a' b' a'' b'' x y z x' y' z')
    {G G' : GaussDiagramB n} (hG : D.HasGaussDiagram G) (hG' : D'.HasGaussDiagram G') :
    VirtualEquiv.IsOmega3Move G G' := by
  have hcard : G.arrows = G'.arrows := by
    rw [(D.arrows_eq_crossingNumber_and_writhe_eq G hG).1,
      (D'.arrows_eq_crossingNumber_and_writhe_eq G' hG').1, h.crossingNumber_eq]
  obtain ⟨ends, θ, hc, hsort, hθ, harr, hsurj⟩ := hG
  obtain ⟨ends', θ', hc', hsort', hθ', harr', hsurj'⟩ := hG'
  simp only [] at harr hsurj harr' hsurj'
  have hmem : ∀ e : Fin G.arrows × Bool, ∃ i₁, e ∈ ends i₁ ∧ ∀ j, e ∈ ends j → j = i₁ :=
    fun e => exists_unique_list_of_circle_eq G hc e
  have hmem' : ∀ e : Fin G'.arrows × Bool, ∃ i₁, e ∈ ends' i₁ ∧ ∀ j, e ∈ ends' j → j = i₁ :=
    fun e => exists_unique_list_of_circle_eq G' hc' e
  have hT := h.2.1
  have hT' := h.2.2.1
  have hch := h.changedInDisc
  -- the three crossings of the triangle, before and after the move
  have hx := hT.mem_top_middle
  have hy := hT.mem_top_bottom
  have hz := hT.mem_middle_bottom
  have hx' := hT'.mem_top_middle
  have hy' := hT'.mem_top_bottom
  have hz' := hT'.mem_middle_bottom
  obtain ⟨ox, oy, oz⟩ := hT.2.2.2.2.2.2.2
  obtain ⟨ox', oy', oz'⟩ := hT'.2.2.2.2.2.2.2
  have ux : ¬ D.IsOver j x.2 := (D.isOver_xor hx.2.2 h.not_sameParam_top_middle).1 ox
  have uy : ¬ D.IsOver k y.2 := (D.isOver_xor hy.2.2 h.not_sameParam_top_bottom).1 oy
  have uz : ¬ D.IsOver k z.2 := (D.isOver_xor hz.2.2 h.not_sameParam_middle_bottom).1 oz
  have ux' : ¬ D'.IsOver j x'.2 :=
    (D'.isOver_xor hx'.2.2 h.reverse.not_sameParam_top_middle).1 ox'
  have uy' : ¬ D'.IsOver k y'.2 :=
    (D'.isOver_xor hy'.2.2 h.reverse.not_sameParam_top_bottom).1 oy'
  have uz' : ¬ D'.IsOver k z'.2 :=
    (D'.isOver_xor hz'.2.2 h.reverse.not_sameParam_middle_bottom).1 oz'
  -- their arrows
  obtain ⟨ax, hax1, hax2, tax1, tax2⟩ := exists_arrow_of_cross hsurj hx.2.2 ox ux
  obtain ⟨ay, hay1, hay2, tay1, tay2⟩ := exists_arrow_of_cross hsurj hy.2.2 oy uy
  obtain ⟨az, haz1, haz2, taz1, taz2⟩ := exists_arrow_of_cross hsurj hz.2.2 oz uz
  obtain ⟨ax', hax1', hax2', tax1', tax2'⟩ := exists_arrow_of_cross hsurj' hx'.2.2 ox' ux'
  obtain ⟨ay', hay1', hay2', tay1', tay2'⟩ := exists_arrow_of_cross hsurj' hy'.2.2 oy' uy'
  obtain ⟨az', haz1', haz2', taz1', taz2'⟩ := exists_arrow_of_cross hsurj' hz'.2.2 oz' uz'
  have pax : D i (θ (ax, false)) = D i x.1 := by
    rw [tax1]
    exact D.apply_eq_of_sameParam (sameParam_circleRep i x.1)
  have pay : D i (θ (ay, false)) = D i y.1 := by
    rw [tay1]
    exact D.apply_eq_of_sameParam (sameParam_circleRep i y.1)
  have paz : D j (θ (az, false)) = D j z.1 := by
    rw [taz1]
    exact D.apply_eq_of_sameParam (sameParam_circleRep j z.1)
  have pax' : D' i (θ' (ax', false)) = D' i x'.1 := by
    rw [tax1']
    exact D'.apply_eq_of_sameParam (sameParam_circleRep i x'.1)
  have pay' : D' i (θ' (ay', false)) = D' i y'.1 := by
    rw [tay1']
    exact D'.apply_eq_of_sameParam (sameParam_circleRep i y'.1)
  have paz' : D' j (θ' (az', false)) = D' j z'.1 := by
    rw [taz1']
    exact D'.apply_eq_of_sameParam (sameParam_circleRep j z'.1)
  -- the pairs of a crossing point of the triangle before the move and the same one after it
  obtain ⟨S, hS⟩ : ∃ S : Set (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)),
      ∀ q, q ∈ S ↔ (q = (D i x.1, D' i x'.1) ∨ q = (D i y.1, D' i y'.1) ∨
        q = (D j z.1, D' j z'.1)) :=
    ⟨{(D i x.1, D' i x'.1), (D i y.1, D' i y'.1), (D j z.1, D' j z'.1)}, fun q => Iff.rfl⟩
  have hS1 : ∀ q ∈ S, q.1 ∈ Metric.closedBall c r := by
    intro q hq
    rcases (hS q).1 hq with rfl | rfl | rfl
    · exact Metric.ball_subset_closedBall h.apply_top_middle_mem_ball
    · exact Metric.ball_subset_closedBall h.apply_top_bottom_mem_ball
    · exact Metric.ball_subset_closedBall h.apply_middle_bottom_mem_ball
  have hS2 : ∀ q ∈ S, ∀ q₂ ∈ S, q.1 = q₂.1 → q = q₂ := by
    intro q hq q₂ hq₂ e
    rcases (hS q).1 hq with rfl | rfl | rfl <;> rcases (hS q₂).1 hq₂ with rfl | rfl | rfl
    · rfl
    · exact absurd e h.apply_top_ne
    · exact absurd e h.apply_middle_ne
    · exact absurd e.symm h.apply_top_ne
    · rfl
    · exact absurd e h.apply_bottom_ne
    · exact absurd e.symm h.apply_middle_ne
    · exact absurd e.symm h.apply_bottom_ne
    · rfl
  -- the correspondence of the crossing parameters: kept outside the disc, and a parameter of a
  -- crossing of the triangle corresponds to the parameters of the same crossing after the move
  obtain ⟨R, hR⟩ : ∃ R : Fin n → ℝ → ℝ → Prop, ∀ l s s', R l s s' ↔
      ((D l s ∉ Metric.closedBall c r ∧ s' = s) ∨ ∃ q ∈ S, D l s = q.1 ∧ D' l s' = q.2) :=
    ⟨_, fun _ _ _ => Iff.rfl⟩
  have htr : ∀ (i₁ : Fin n) (s₁ : ℝ) (j₁ : Fin n) (t₁ : ℝ), 0 ≤ s₁ → s₁ < 2 * Real.pi → 0 ≤ t₁ →
      t₁ < 2 * Real.pi → (D i₁ s₁ = D j₁ t₁ ∧ D.IsOver i₁ s₁ ∧ ¬ D.IsOver j₁ t₁) →
      ∃ s' t', (0 ≤ s' ∧ s' < 2 * Real.pi) ∧ (0 ≤ t' ∧ t' < 2 * Real.pi) ∧ R i₁ s₁ s' ∧
        R j₁ t₁ t' ∧ (D' i₁ s' = D' j₁ t' ∧ D'.IsOver i₁ s' ∧ ¬ D'.IsOver j₁ t') ∧
        (D.localWrithe (D i₁ s₁) = 1 ↔ D'.localWrithe (D' i₁ s') = 1) := by
    intro i₁ s₁ j₁ t₁ h1 h2 h3 h4 hcr
    by_cases hb : D i₁ s₁ ∈ Metric.closedBall c r
    · -- a crossing of the triangle
      have key : ∀ {l m : Fin n} {w w' : ℝ × ℝ}, D l w.1 = D m w.2 → D.IsOver l w.1 →
          ¬ D.IsOver m w.2 → D' l w'.1 = D' m w'.2 → D'.IsOver l w'.1 → ¬ D'.IsOver m w'.2 →
          D'.localWrithe (D' l w'.1) = D.localWrithe (D l w.1) → (D l w.1, D' l w'.1) ∈ S →
          D i₁ s₁ = D l w.1 →
          ∃ s' t', (0 ≤ s' ∧ s' < 2 * Real.pi) ∧ (0 ≤ t' ∧ t' < 2 * Real.pi) ∧ R i₁ s₁ s' ∧
            R j₁ t₁ t' ∧ (D' i₁ s' = D' j₁ t' ∧ D'.IsOver i₁ s' ∧ ¬ D'.IsOver j₁ t') ∧
            (D.localWrithe (D i₁ s₁) = 1 ↔ D'.localWrithe (D' i₁ s') = 1) := by
        intro l m w w' e1 o1 u1 e1' o1' u1' hw hq e
        have hne := D.not_sameParam_of_over o1 u1
        have s1 : SameParam i₁ l s₁ w.1 := by
          rcases D.sameParam_or_sameParam e1 e hne with h4 | h4
          · exact h4
          · exact absurd ((D.over_iff_of_sameParam h4).1 hcr.2.1) u1
        have s2 : SameParam j₁ m t₁ w.2 := by
          rcases D.sameParam_or_sameParam e1 (hcr.1.symm.trans e) hne with h4 | h4
          · exact absurd ((D.over_iff_of_sameParam h4).2 o1) hcr.2.2
          · exact h4
        have hil : l = i₁ := s1.1.symm
        have hjm : m = j₁ := s2.1.symm
        subst hil
        subst hjm
        refine ⟨circleRep w'.1, circleRep w'.2, circleRep_mem _, circleRep_mem _,
          (hR _ _ _).2 (Or.inr ⟨_, hq, e, D'.apply_eq_of_sameParam (sameParam_circleRep _ _)⟩),
          (hR _ _ _).2 (Or.inr ⟨_, hq, hcr.1.symm.trans e,
            (D'.apply_eq_of_sameParam (sameParam_circleRep _ _)).trans e1'.symm⟩), ?_, ?_⟩
        · rw [D'.apply_eq_of_sameParam (sameParam_circleRep _ w'.1),
            D'.apply_eq_of_sameParam (sameParam_circleRep _ w'.2),
            D'.over_iff_of_sameParam (sameParam_circleRep _ w'.1),
            D'.over_iff_of_sameParam (sameParam_circleRep _ w'.2)]
          exact ⟨e1', o1', u1'⟩
        · rw [e, D'.apply_eq_of_sameParam (sameParam_circleRep _ w'.1), hw]
      rcases hT.eq_of_mem_crossings
        (D.mem_crossings hcr.1 (D.not_sameParam_of_over hcr.2.1 hcr.2.2)) hb with e | e | e
      · exact key hx.2.2 ox ux hx'.2.2 ox' ux' h.localWrithe_eq.1
          ((hS _).2 (Or.inl rfl)) e
      · exact key hy.2.2 oy uy hy'.2.2 oy' uy' h.localWrithe_eq.2.1
          ((hS _).2 (Or.inr (Or.inl rfl))) e
      · exact key hz.2.2 oz uz hz'.2.2 oz' uz' h.localWrithe_eq.2.2
          ((hS _).2 (Or.inr (Or.inr rfl))) e
    · -- a crossing outside the disc
      have hO1 : ¬ (InArc i a b i₁ s₁ ∨ InArc j a' b' i₁ s₁ ∨ InArc k a'' b'' i₁ s₁) :=
        fun hO => hb (Metric.ball_subset_closedBall ((hch.2.1.2 i₁ s₁).2 hO))
      have hO2 : ¬ (InArc i a b j₁ t₁ ∨ InArc j a' b' j₁ t₁ ∨ InArc k a'' b'' j₁ t₁) :=
        fun hO => hb (by
          rw [hcr.1]
          exact Metric.ball_subset_closedBall ((hch.2.1.2 j₁ t₁).2 hO))
      refine ⟨s₁, t₁, ⟨h1, h2⟩, ⟨h3, h4⟩, (hR _ _ _).2 (Or.inl ⟨hb, rfl⟩),
        (hR _ _ _).2 (Or.inl ⟨by rw [← hcr.1]; exact hb, rfl⟩), (hch.cross_iff hO1 hO2).2 hcr, ?_⟩
      rw [(hch.1 i₁ s₁ hO1).1, hch.localWrithe_eq hb]
  obtain ⟨f, hf, hsign⟩ := exists_arrow_map_of_rel
    (cross := fun i s j t => D i s = D j t ∧ D.IsOver i s ∧ ¬ D.IsOver j t)
    (pos := fun i s _ _ => D.localWrithe (D i s) = 1)
    (cross' := fun i s j t => D' i s = D' j t ∧ D'.IsOver i s ∧ ¬ D'.IsOver j t)
    (pos' := fun i s _ _ => D'.localWrithe (D' i s) = 1)
    hc hθ harr harr' hsurj' R htr
  -- the point of an end is the crossing of its arrow
  have hpt : ∀ a₀ β l, (a₀, β) ∈ ends l → ∀ l₀, (a₀, false) ∈ ends l₀ →
      D l (θ (a₀, β)) = D l₀ (θ (a₀, false)) := by
    intro a₀ β l hl l₀ hl₀
    cases β
    · obtain ⟨l₁, -, hu⟩ := hmem (a₀, false)
      rw [hu l hl, hu l₀ hl₀]
    · exact (harr a₀ l₀ l hl₀ hl).1.1.symm
  -- an arrow with its crossing in the disc is one of the three
  have hspecial : ∀ a₀ l₀, (a₀, false) ∈ ends l₀ →
      D l₀ (θ (a₀, false)) ∈ Metric.closedBall c r → a₀ = ax ∨ a₀ = ay ∨ a₀ = az := by
    intro a₀ l₀ hl₀ hb
    rcases hT.eq_of_mem_crossings (apply_mem_crossings_of_mem_ends hc harr hl₀) hb with e | e | e
    · exact Or.inl (arrow_eq_of_apply_eq hc hsort hθ harr hl₀ hax1 (e.trans pax.symm))
    · exact Or.inr (Or.inl (arrow_eq_of_apply_eq hc hsort hθ harr hl₀ hay1 (e.trans pay.symm)))
    · exact Or.inr (Or.inr (arrow_eq_of_apply_eq hc hsort hθ harr hl₀ haz1 (e.trans paz.symm)))
  -- the map of arrows keeps the parameters outside the disc
  have hkeep : ∀ a₀ β l, (a₀, β) ∈ ends l → D l (θ (a₀, β)) ∉ Metric.closedBall c r →
      θ' (f a₀, β) = θ (a₀, β) := by
    intro a₀ β l hl hb
    rcases (hR _ _ _).1 (hf a₀ β l hl).2 with ⟨-, e⟩ | ⟨q, hq, e, -⟩
    · exact e
    · exact absurd (e ▸ hS1 q hq) hb
  -- and carries the arrow of a crossing of the triangle to the arrow of the same crossing
  have hfS : ∀ a₀ l, (a₀, false) ∈ ends l → ∀ q ∈ S, D l (θ (a₀, false)) = q.1 →
      D' l (θ' (f a₀, false)) = q.2 := by
    intro a₀ l hl q hq e
    rcases (hR _ _ _).1 (hf a₀ false l hl).2 with ⟨hb, -⟩ | ⟨q₂, hq₂, e₂, e₂'⟩
    · exact absurd (e ▸ hS1 q hq) hb
    · rw [hS2 q hq q₂ hq₂ (e.symm.trans e₂)]
      exact e₂'
  have hfx : f ax = ax' :=
    arrow_eq_of_apply_eq hc' hsort' hθ' harr' (hf ax false i hax1).1 hax1'
      ((hfS ax i hax1 _ ((hS _).2 (Or.inl rfl)) pax).trans pax'.symm)
  have hfy : f ay = ay' :=
    arrow_eq_of_apply_eq hc' hsort' hθ' harr' (hf ay false i hay1).1 hay1'
      ((hfS ay i hay1 _ ((hS _).2 (Or.inr (Or.inl rfl))) pay).trans pay'.symm)
  have hfz : f az = az' :=
    arrow_eq_of_apply_eq hc' hsort' hθ' harr' (hf az false j haz1).1 haz1'
      ((hfS az j haz1 _ ((hS _).2 (Or.inr (Or.inr rfl))) paz).trans paz'.symm)
  -- the map of arrows is onto
  have hfsurj : Function.Surjective f := by
    intro a₀'
    obtain ⟨l, hl, -⟩ := hmem' (a₀', false)
    obtain ⟨m, hm, -⟩ := hmem' (a₀', true)
    have hcr := (harr' a₀' l m hl hm).1
    by_cases hb : D' l (θ' (a₀', false)) ∈ Metric.closedBall c r
    · rcases hT'.eq_of_mem_crossings (apply_mem_crossings_of_mem_ends hc' harr' hl) hb with
        e | e | e
      · exact ⟨ax, hfx.trans
          (arrow_eq_of_apply_eq hc' hsort' hθ' harr' hl hax1' (e.trans pax'.symm)).symm⟩
      · exact ⟨ay, hfy.trans
          (arrow_eq_of_apply_eq hc' hsort' hθ' harr' hl hay1' (e.trans pay'.symm)).symm⟩
      · exact ⟨az, hfz.trans
          (arrow_eq_of_apply_eq hc' hsort' hθ' harr' hl haz1' (e.trans paz'.symm)).symm⟩
    · have hO1 : ¬ (InArc i a b l (θ' (a₀', false)) ∨ InArc j a' b' l (θ' (a₀', false)) ∨
          InArc k a'' b'' l (θ' (a₀', false))) :=
        fun hO => hb (Metric.ball_subset_closedBall ((hch.2.2.2 _ _).2 hO))
      have hO2 : ¬ (InArc i a b m (θ' (a₀', true)) ∨ InArc j a' b' m (θ' (a₀', true)) ∨
          InArc k a'' b'' m (θ' (a₀', true))) :=
        fun hO => hb (by
          rw [hcr.1]
          exact Metric.ball_subset_closedBall ((hch.2.2.2 _ _).2 hO))
      have hcrD := (hch.cross_iff hO1 hO2).1 hcr
      obtain ⟨a₀, h1, h2, h3, h4⟩ := hsurj l _ m _ (hθ' _).1 (hθ' _).2 (hθ' _).1 (hθ' _).2 hcrD
      refine ⟨a₀, ?_⟩
      have hb' : D l (θ (a₀, false)) ∉ Metric.closedBall c r := by
        rw [h3, ← (hch.1 _ _ hO1).1]
        exact hb
      have h5 := eq_of_pairwise_lt_of_eq (hsort' l) (hf a₀ false l h1).1 hl
        ((hkeep a₀ false l h1 hb').trans h3)
      exact congrArg Prod.fst h5
  have hfbij : Function.Bijective f :=
    (Fintype.bijective_iff_surjective_and_card f).2 ⟨hfsurj, by simp [hcard]⟩
  obtain ⟨σ, hσ⟩ : ∃ σ : Fin G.arrows ≃ Fin G'.arrows, ∀ a₀, σ a₀ = f a₀ :=
    ⟨Equiv.ofBijective f hfbij, fun _ => rfl⟩
  -- the three arrows are different
  have hxy : ax ≠ ay := by
    intro e
    apply h.apply_top_ne
    rw [← pax, ← pay, e]
  have hxz : ax ≠ az := by
    intro e
    have hij : i = j := by
      obtain ⟨l₁, -, hu⟩ := hmem (ax, false)
      rw [hu i hax1, hu j (e ▸ haz1)]
    apply h.apply_middle_ne
    rw [← pax, ← paz, e, hij]
  have hyz : ay ≠ az := by
    intro e
    have hij : i = j := by
      obtain ⟨l₁, -, hu⟩ := hmem (ay, false)
      rw [hu i hay1, hu j (e ▸ haz1)]
    apply h.apply_bottom_ne
    rw [← pay, ← paz, e, hij]
  -- the exchange of the ends, followed by the map of arrows
  have hts := isTripleSwap_triangleSwap hxy hxz hyz
  obtain ⟨π, hπ⟩ : ∃ π : Fin G.arrows × Bool → Fin G'.arrows × Bool,
      π = Prod.map σ id ∘ triangleSwap ax ay az := ⟨_, rfl⟩
  have hπval : ∀ e, π e = (f (triangleSwap ax ay az e).1, (triangleSwap ax ay az e).2) := by
    intro e
    rw [hπ, Function.comp_apply, Prod.map_apply, hσ, id]
  have π1 : π (ax, false) = (ay', false) := by
    rw [hπval, show ((ax, false) : Fin G.arrows × Bool) = tail ax from rfl, hts.apply_p₁]
    exact congrArg (fun u => (u, false)) hfy
  have π2 : π (ay, false) = (ax', false) := by
    rw [hπval, show ((ay, false) : Fin G.arrows × Bool) = tail ay from rfl, hts.apply_q₁]
    exact congrArg (fun u => (u, false)) hfx
  have π3 : π (ax, true) = (az', false) := by
    rw [hπval, show ((ax, true) : Fin G.arrows × Bool) = head ax from rfl, hts.apply_p₂]
    exact congrArg (fun u => (u, false)) hfz
  have π4 : π (az, false) = (ax', true) := by
    rw [hπval, show ((az, false) : Fin G.arrows × Bool) = tail az from rfl, hts.apply_q₂]
    exact congrArg (fun u => (u, true)) hfx
  have π5 : π (ay, true) = (az', true) := by
    rw [hπval, show ((ay, true) : Fin G.arrows × Bool) = head ay from rfl, hts.apply_p₃]
    exact congrArg (fun u => (u, true)) hfz
  have π6 : π (az, true) = (ay', true) := by
    rw [hπval, show ((az, true) : Fin G.arrows × Bool) = head az from rfl, hts.apply_q₃]
    exact congrArg (fun u => (u, true)) hfy
  have π0 : ∀ a₀ β, a₀ ≠ ax → a₀ ≠ ay → a₀ ≠ az → π (a₀, β) = (f a₀, β) := by
    intro a₀ β h1 h2 h3
    have hne : ∀ (u : Fin G.arrows) (β' : Bool), a₀ ≠ u →
        ((a₀, β) : Fin G.arrows × Bool) ≠ (u, β') :=
      fun u β' hu e => hu (congrArg Prod.fst e)
    rw [hπval, hts.apply_of_ne _ (hne _ _ h1) (hne _ _ h2) (hne _ _ h1) (hne _ _ h3) (hne _ _ h2)
      (hne _ _ h3)]
  -- every end is carried to an end on the same circle, at the parameter that the passage of the
  -- crossing parameters assigns to it
  have hcase : ∀ {l₀ : Fin n} {e : Fin G.arrows × Bool} {e' : Fin G'.arrows × Bool} {u u' : ℝ},
      e ∈ ends l₀ → θ e = circleRep u → π e = e' → e' ∈ ends' l₀ → θ' e' = circleRep u' →
      (∀ m : ℤ, triRel i j k a b a' b' a'' b'' x y z x' y' z' l₀ (u + m * (2 * Real.pi))
        (u' + m * (2 * Real.pi))) →
      ∀ l, e ∈ ends l → ∃ u'', triRel i j k a b a' b' a'' b'' x y z x' y' z' l (θ e) u'' ∧
        π e ∈ ends' l ∧ ∃ m : ℤ, u'' = θ' (π e) + m * (2 * Real.pi) := by
    intro l₀ e e' u u' he hθe hπe he' hθe' htri l hl
    have hll : l = l₀ := by
      obtain ⟨l₁, -, hu⟩ := hmem e
      rw [hu l hl, hu l₀ he]
    subst hll
    obtain ⟨m, hm⟩ := exists_circleRep_eq u
    obtain ⟨m', hm'⟩ := exists_circleRep_eq u'
    refine ⟨u' + m * (2 * Real.pi), ?_, ?_, m - m', ?_⟩
    · rw [hθe, hm]
      exact htri m
    · rw [hπe]
      exact he'
    · rw [hπe, hθe', hm']
      push_cast
      ring
  have hends : ∀ l (e : Fin G.arrows × Bool), ∃ u'', e ∈ ends l →
      (triRel i j k a b a' b' a'' b'' x y z x' y' z' l (θ e) u'' ∧ π e ∈ ends' l ∧
        ∃ m : ℤ, u'' = θ' (π e) + m * (2 * Real.pi)) := by
    intro l e
    by_cases hl : e ∈ ends l
    swap
    · exact ⟨0, fun hl' => absurd hl' hl⟩
    suffices hsuf : ∃ u'', triRel i j k a b a' b' a'' b'' x y z x' y' z' l (θ e) u'' ∧
        π e ∈ ends' l ∧ ∃ m : ℤ, u'' = θ' (π e) + m * (2 * Real.pi) by
      obtain ⟨u'', hu''⟩ := hsuf
      exact ⟨u'', fun _ => hu''⟩
    obtain ⟨a₀, β⟩ := e
    obtain ⟨l₀, hl₀, -⟩ := hmem (a₀, false)
    have hp0 := hpt a₀ β l hl l₀ hl₀
    by_cases hb : D l (θ (a₀, β)) ∈ Metric.closedBall c r
    · -- an end of one of the three arrows
      rcases hspecial a₀ l₀ hl₀ (hp0 ▸ hb) with rfl | rfl | rfl
      · cases β
        · exact hcase hax1 tax1 π1 hay1' tay1' h.triRel_top_fst l hl
        · exact hcase hax2 tax2 π3 haz1' taz1' h.triRel_middle_fst l hl
      · cases β
        · exact hcase hay1 tay1 π2 hax1' tax1' h.triRel_top_snd l hl
        · exact hcase hay2 tay2 π5 haz2' taz2' h.triRel_bottom_fst l hl
      · cases β
        · exact hcase haz1 taz1 π4 hax2' tax2' h.triRel_middle_snd l hl
        · exact hcase haz2 taz2 π6 hay2' tay2' h.triRel_bottom_snd l hl
    · -- an end of another arrow: it is kept
      have h1 : a₀ ≠ ax := by
        rintro rfl
        apply hb
        rw [hpt a₀ β l hl i hax1, pax]
        exact Metric.ball_subset_closedBall h.apply_top_middle_mem_ball
      have h2 : a₀ ≠ ay := by
        rintro rfl
        apply hb
        rw [hpt a₀ β l hl i hay1, pay]
        exact Metric.ball_subset_closedBall h.apply_top_bottom_mem_ball
      have h3 : a₀ ≠ az := by
        rintro rfl
        apply hb
        rw [hpt a₀ β l hl j haz1, paz]
        exact Metric.ball_subset_closedBall h.apply_middle_bottom_mem_ball
      refine ⟨θ (a₀, β), h.triRel_of_notMem_ball
        (fun hball => hb (Metric.ball_subset_closedBall hball)), ?_, 0, ?_⟩
      · rw [π0 a₀ β h1 h2 h3]
        exact (hf a₀ β l hl).1
      · rw [π0 a₀ β h1 h2 h3, hkeep a₀ β l hl hb]
        simp
  choose U hU using hends
  -- the circles
  have hcircle : ∀ l, G'.circle l = (G.circle l).map (Prod.map σ id ∘ triangleSwap ax ay az) := by
    intro l
    rw [hc l, hc' l, ← hπ, Cycle.map_coe]
    refine (Cycle.coe_eq_coe.2 ?_).symm
    refine isRotated_map_of_pairwise_lt (U := U l) (θ' := θ') (T := 2 * Real.pi) ?_ ?_ (hsort' l)
      (fun e _ => hθ' e) π (fun e he => (hU l e he).2) ?_
    · exact (hsort l).imp_of_mem fun he he' hlt => h.triRel_lt (hU l _ he).1 (hU l _ he').1 hlt
    · intro e he e' he'
      have h1 := h.triRel_lt (hU l e' he').1 ((hU l e he).1.add 1)
        (by push_cast; linarith [(hθ e').2, (hθ e).1])
      push_cast at h1
      linarith
    · intro e' he'
      obtain ⟨e, rfl⟩ : ∃ e, π e = e' :=
        ⟨(triangleSwap ax ay az).symm (σ.symm e'.1, e'.2), by rw [hπ]; simp⟩
      obtain ⟨l₂, hl₂, -⟩ := hmem e
      have hl : l₂ = l := by
        obtain ⟨l₁, -, hu⟩ := hmem' (π e)
        rw [hu l₂ (hU l₂ e hl₂).2.1, hu l he']
      subst hl
      exact ⟨e, hl₂, rfl⟩
  -- the neighbours on the three strands
  have hTop : (x.1 < y.1 → G.next (tail ax) = tail ay) ∧
      (y.1 < x.1 → G.next (tail ay) = tail ax) :=
    ⟨fun hlt => next_eq_of_forall_notMem_crossings hc hsort hθ harr hax1 hay1 tax1 tay1 hlt
        fun w hw => h.notMem_crossings_top ⟨hx.1.1.trans hw.1.le, hw.2.le.trans hy.1.2⟩
          hw.1.ne' hw.2.ne,
      fun hlt => next_eq_of_forall_notMem_crossings hc hsort hθ harr hay1 hax1 tay1 tax1 hlt
        fun w hw => h.notMem_crossings_top ⟨hy.1.1.trans hw.1.le, hw.2.le.trans hx.1.2⟩
          hw.2.ne hw.1.ne'⟩
  have hMid : (x.2 < z.1 → G.next (head ax) = tail az) ∧
      (z.1 < x.2 → G.next (tail az) = head ax) :=
    ⟨fun hlt => next_eq_of_forall_notMem_crossings hc hsort hθ harr hax2 haz1 tax2 taz1 hlt
        fun w hw => h.notMem_crossings_middle ⟨hx.2.1.1.trans hw.1.le, hw.2.le.trans hz.1.2⟩
          hw.1.ne' hw.2.ne,
      fun hlt => next_eq_of_forall_notMem_crossings hc hsort hθ harr haz1 hax2 taz1 tax2 hlt
        fun w hw => h.notMem_crossings_middle ⟨hz.1.1.trans hw.1.le, hw.2.le.trans hx.2.1.2⟩
          hw.2.ne hw.1.ne'⟩
  have hBot : (y.2 < z.2 → G.next (head ay) = head az) ∧
      (z.2 < y.2 → G.next (head az) = head ay) :=
    ⟨fun hlt => next_eq_of_forall_notMem_crossings hc hsort hθ harr hay2 haz2 tay2 taz2 hlt
        fun w hw => h.notMem_crossings_bottom ⟨hy.2.1.1.trans hw.1.le, hw.2.le.trans hz.2.1.2⟩
          hw.1.ne' hw.2.ne,
      fun hlt => next_eq_of_forall_notMem_crossings hc hsort hθ harr haz2 hay2 taz2 tay2 hlt
        fun w hw => h.notMem_crossings_bottom ⟨hz.2.1.1.trans hw.1.le, hw.2.le.trans hy.2.1.2⟩
          hw.2.ne hw.1.ne'⟩
  -- the signs of the three arrows and the senses of the three crossings
  have hsgn : ∀ {l m : Fin n} {w : ℝ × ℝ} {a₀ : Fin G.arrows}, D l w.1 = D m w.2 →
      ¬ SameParam l m w.1 w.2 → D.IsOver l w.1 → (a₀, false) ∈ ends l → (a₀, true) ∈ ends m →
      D l (θ (a₀, false)) = D l w.1 →
      (0 < planeDet (deriv (D l) w.1) (deriv (D m) w.2) ↔ G.sign a₀ = 1) := by
    intro l m w a₀ e hne ho h1 h2 hp
    rw [(harr a₀ l m h1 h2).2, hp, D.localWrithe_of_over e hne ho]
    by_cases hpos : 0 < planeDet (deriv (D l) w.1) (deriv (D m) w.2)
    · simp [hpos]
    · simp [hpos]
  have sx := hsgn hx.2.2 h.not_sameParam_top_middle ox hax1 hax2 pax
  have sy := hsgn hy.2.2 h.not_sameParam_top_bottom oy hay1 hay2 pay
  have sz := hsgn hz.2.2 h.not_sameParam_middle_bottom oz haz1 haz2 paz
  -- the rule of the orders
  obtain ⟨o, ho⟩ : ∃ o : ℤˣ, o = 1 ↔ y.2 < z.2 := by
    by_cases hlt : y.2 < z.2
    · exact ⟨1, iff_of_true rfl hlt⟩
    · exact ⟨-1, iff_of_false (by decide) hlt⟩
  obtain ⟨t1, t2⟩ := h.turns
  rw [sx, sy] at t1
  rw [sy, sz] at t2
  obtain ⟨k1, k2⟩ := triangle_order_rule t1 t2 ho
  have hone : ∀ u : ℤˣ, u ≠ 1 → u = -1 := fun u hu =>
    (Int.units_eq_one_or u).resolve_left hu
  refine ⟨ax, ay, az, o, σ, hxy, hxz, hyz, ?_, ?_, ?_, hcircle, fun a₀ => ?_⟩
  · rcases lt_or_gt_of_ne h.top_ne with hlt | hlt
    · exact Or.inl ⟨k1.1 hlt, hTop.1 hlt⟩
    · exact Or.inr ⟨hone _ fun e => lt_asymm hlt (k1.2 e), hTop.2 hlt⟩
  · rcases lt_or_gt_of_ne h.middle_ne with hlt | hlt
    · exact Or.inl ⟨k2.1 hlt, hMid.1 hlt⟩
    · exact Or.inr ⟨hone _ fun e => lt_asymm hlt (k2.2 e), hMid.2 hlt⟩
  · rcases lt_or_gt_of_ne h.bottom_ne with hlt | hlt
    · exact Or.inl ⟨ho.2 hlt, hBot.1 hlt⟩
    · exact Or.inr ⟨hone _ fun e => lt_asymm hlt (ho.1 e), hBot.2 hlt⟩
  · rw [hσ]
    exact (hsign a₀).symm

end PlaneDiagram

end Diagram
