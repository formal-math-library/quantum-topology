/-
The circles of an open foam from the paths of its arcs.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.ArcContract
import Canon.Lemmas.LinkPoly.FoamEvaluation.OpenCircles
import Canon.Lemmas.LinkPoly.FoamEvaluation.SlabFoamArcs

/-!
# Open circles from paths

In a coloured slab foam between fillable colourings a circle side next to a positive one is
positive, so the path of arcs from the start of a positive arc consists of positive ones.  If all
arcs lie on given paths between the planes, the circles with references are those of the system
with one arc for each path.

* `GlFoam.Colouring.IsArcLocal`: the laws of circle sides at their ends.
* `GlFoam.SlabFoam.isArcLocal_of_fillable`, `GlFoam.SlabFoam.isOpenArcs_of_fillable`: they hold
  between fillable colourings.
* `GlFoam.SlabFoam.openCircleCount_eq_paths`: the count by paths.
-/

namespace GlFoam

open Triangulation

namespace Colouring

variable {N : ℕ} {α : Type} [DecidableEq α] {F : Foam α}

/-- At most one circle side starts and one ends at a point, and a side that follows another has
the same sense. -/
structure IsArcLocal (c : Colouring N F) (i j : Fin N) : Prop where
  head_inj : ∀ s s', c.IsCircleSide i j s → c.IsCircleSide i j s' →
    head F.vertex s = head F.vertex s' → s = s'
  tail_inj : ∀ s s', c.IsCircleSide i j s → c.IsCircleSide i j s' →
    tail F.vertex s = tail F.vertex s' → s = s'
  positive : ∀ s s', c.IsCircleSide i j s → c.IsCircleSide i j s' →
    head F.vertex s' = tail F.vertex s →
    (c.IsPositiveSide i j s ↔ c.IsPositiveSide i j s')

/-- In a closed foam the laws hold. -/
theorem isArcLocal_of_isClosed (c : Colouring N F) (hF : F.IsClosed) (i j : Fin N) :
    c.IsArcLocal i j :=
  have hc := c.circlesLocal hF i j
  ⟨hc.head_inj, hc.tail_inj, hc.positive⟩

end Colouring

namespace SlabFoam

variable {Γ Γ' Γ₀ Γ₁ Γ₂ : PlaneWeb} {N : ℕ} {i j : Fin N}

/-- The laws pass to the lower part of a stack. -/
theorem isArcLocal_lower {F : SlabFoam Γ₀ Γ₁} {G : SlabFoam Γ₁ Γ₂}
    {c : Colouring N (F.stack G).toFoam} (hc : c.IsArcLocal i j) :
    (F.lowerColouring G c).IsArcLocal i j := by
  have side : ∀ u, (F.lowerColouring G c).IsCircleSide i j u →
      c.IsCircleSide i j (F.lowerSide G u) :=
    fun u hu => (F.circleSide_lowerSide G c i j u).1.2 hu
  refine ⟨fun s s' hs hs' e => F.lowerSide_injective G
      (hc.head_inj _ _ (side s hs) (side s' hs') ?_),
    fun s s' hs hs' e => F.lowerSide_injective G (hc.tail_inj _ _ (side s hs) (side s' hs') ?_),
    fun s s' hs hs' e => ?_⟩
  · exact (F.head_lowerSide G s).trans ((congrArg lowerHalf e).trans (F.head_lowerSide G s').symm)
  · exact (F.tail_lowerSide G s).trans ((congrArg lowerHalf e).trans (F.tail_lowerSide G s').symm)
  · rw [← (F.circleSide_lowerSide G c i j s).2, ← (F.circleSide_lowerSide G c i j s').2]
    exact hc.positive _ _ (side s hs) (side s' hs')
      ((F.head_lowerSide G s').trans ((congrArg lowerHalf e).trans (F.tail_lowerSide G s).symm))

/-- The laws pass to the upper part of a stack. -/
theorem isArcLocal_upper {F : SlabFoam Γ₀ Γ₁} {G : SlabFoam Γ₁ Γ₂}
    {c : Colouring N (F.stack G).toFoam} (hc : c.IsArcLocal i j) :
    (F.upperColouring G c).IsArcLocal i j := by
  have side : ∀ u, (F.upperColouring G c).IsCircleSide i j u →
      c.IsCircleSide i j (F.upperSide G u) :=
    fun u hu => (F.circleSide_upperSide G c i j u).1.2 hu
  refine ⟨fun s s' hs hs' e => F.upperSide_injective G
      (hc.head_inj _ _ (side s hs) (side s' hs') ?_),
    fun s s' hs hs' e => F.upperSide_injective G (hc.tail_inj _ _ (side s hs) (side s' hs') ?_),
    fun s s' hs hs' e => ?_⟩
  · exact (F.head_upperSide G s).trans ((congrArg upperHalf e).trans (F.head_upperSide G s').symm)
  · exact (F.tail_upperSide G s).trans ((congrArg upperHalf e).trans (F.tail_upperSide G s').symm)
  · rw [← (F.circleSide_upperSide G c i j s).2, ← (F.circleSide_upperSide G c i j s').2]
    exact hc.positive _ _ (side s hs) (side s' hs')
      ((F.head_upperSide G s').trans ((congrArg upperHalf e).trans (F.tail_upperSide G s).symm))

variable {W : SlabFoam Γ Γ'} {y : Colouring N W.toFoam}

/-- A coloured slab foam between fillable colourings is part of a closed one. -/
theorem exists_closed_extension (hb : FoamBetween.IsFillable (W.bottomPigments y))
    (ht : FoamBetween.IsFillable (W.topPigments y)) :
    ∃ (F : SlabFoam PlaneWeb.empty Γ) (G : SlabFoam Γ' PlaneWeb.empty)
      (c : Colouring N ((F.stack W).stack G).toFoam),
      F.upperColouring W ((F.stack W).lowerColouring G c) = y := by
  obtain ⟨F, G₀, c₀, e₀⟩ := id hb
  obtain ⟨F₁, G, c₁, e₁⟩ := id ht
  have e : F.toSlab.topPigments (F.lowerColouring G₀ c₀) = W.bottomPigments y := e₀
  obtain ⟨-, hy⟩ := restrict_glueColouring F.toSlab W _ y e
  have htop : (F.toSlab.stack W).topPigments (F.toSlab.glueColouring W _ y e) =
      G.toSlab.bottomPigments (F₁.upperColouring G c₁) := by
    rw [topPigments_stack, hy]
    exact e₁.symm.trans (F₁.topPigments_lowerColouring G c₁)
  exact ⟨F.toSlab, G.toSlab, (F.toSlab.stack W).glueColouring G.toSlab _ _ htop, by
    rw [(restrict_glueColouring (F.toSlab.stack W) G.toSlab _ _ htop).1, hy]⟩

/-- Between fillable colourings the laws hold. -/
theorem isArcLocal_of_fillable (hb : FoamBetween.IsFillable (W.bottomPigments y))
    (ht : FoamBetween.IsFillable (W.topPigments y)) : y.IsArcLocal i j := by
  obtain ⟨F, G, c, rfl⟩ := exists_closed_extension hb ht
  exact isArcLocal_upper (isArcLocal_lower (c.isArcLocal_of_isClosed (isClosed_of_empty _) i j))

/-- Between fillable colourings the positive arcs go on. -/
theorem isOpenArcs_of_fillable (hb : FoamBetween.IsFillable (W.bottomPigments y))
    (ht : FoamBetween.IsFillable (W.topPigments y)) : y.IsOpenArcs i j := by
  obtain ⟨F, G, c, rfl⟩ := exists_closed_extension hb ht
  exact isOpenArcs_upper (isOpenArcs_lower (c.isOpenArcs_of_isClosed i j (isClosed_of_empty _)))

/-- The positive arcs as steps between points. -/
def PositiveStep (y : Colouring N W.toFoam) (i j : Fin N) :
    (ℝ × ℝ) × ℝ → (ℝ × ℝ) × ℝ → Prop :=
  ArcStep (fun x : y.PositiveSides i j => head W.vertex x.1) fun x => tail W.vertex x.1

/-- An end of a positive arc. -/
def IsPositivePoint (y : Colouring N W.toFoam) (i j : Fin N) (v : (ℝ × ℝ) × ℝ) :
    Prop :=
  ∃ x : y.PositiveSides i j, head W.vertex x.1 = v ∨ tail W.vertex x.1 = v

/-- Along arcs one stays on positive ones. -/
theorem positive_of_eqvGen (hy : y.IsArcLocal i j)
    {R : (ℝ × ℝ) × ℝ → (ℝ × ℝ) × ℝ → Prop} (hR : HasArcs y i j R) {v w : (ℝ × ℝ) × ℝ}
    (hvw : Relation.EqvGen R v w) :
    (IsPositivePoint y i j v → IsPositivePoint y i j w ∧
        Relation.EqvGen (PositiveStep y i j) v w) ∧
      (IsPositivePoint y i j w → IsPositivePoint y i j v ∧
        Relation.EqvGen (PositiveStep y i j) v w) := by
  induction hvw with
  | rel v w hR' =>
    obtain ⟨u, hu, he⟩ := hR.2 v w hR'
    have key : ∀ z, (head W.vertex u = z ∨ tail W.vertex u = z) → IsPositivePoint y i j z →
        y.IsPositiveSide i j u := by
      rintro z hz ⟨x, hx⟩
      rcases hz with hz | hz <;> rcases hx with hx | hx
      · rw [hy.head_inj u x.1 hu x.2.1 (hz.trans hx.symm)]; exact x.2.2
      · exact (hy.positive x.1 u x.2.1 hu (hz.trans hx.symm)).1 x.2.2
      · exact (hy.positive u x.1 hu x.2.1 (hx.trans hz.symm)).2 x.2.2
      · rw [hy.tail_inj u x.1 hu x.2.1 (hz.trans hx.symm)]; exact x.2.2
    have all : y.IsPositiveSide i j u → IsPositivePoint y i j v ∧ IsPositivePoint y i j w ∧
        Relation.EqvGen (PositiveStep y i j) v w := by
      intro hp
      rcases Sym2.eq_iff.1 he with ⟨a, b⟩ | ⟨a, b⟩
      · exact ⟨⟨⟨u, hu, hp⟩, Or.inr a⟩, ⟨⟨u, hu, hp⟩, Or.inl b⟩,
          (Relation.EqvGen.rel _ _ ⟨⟨u, hu, hp⟩, b, a⟩).symm _ _⟩
      · exact ⟨⟨⟨u, hu, hp⟩, Or.inl b⟩, ⟨⟨u, hu, hp⟩, Or.inr a⟩,
          .rel _ _ ⟨⟨u, hu, hp⟩, b, a⟩⟩
    have hv : head W.vertex u = v ∨ tail W.vertex u = v := by
      rcases Sym2.eq_iff.1 he with ⟨a, -⟩ | ⟨-, b⟩
      exacts [Or.inr a, Or.inl b]
    have hw : head W.vertex u = w ∨ tail W.vertex u = w := by
      rcases Sym2.eq_iff.1 he with ⟨-, b⟩ | ⟨a, -⟩
      exacts [Or.inl b, Or.inr a]
    exact ⟨fun hp => (all (key v hv hp)).2, fun hp =>
      ⟨(all (key w hw hp)).1, (all (key w hw hp)).2.2⟩⟩
  | refl v => exact ⟨fun hp => ⟨hp, .refl _⟩, fun hp => ⟨hp, .refl _⟩⟩
  | symm v w _ ih =>
    exact ⟨fun hp => ⟨(ih.2 hp).1, (ih.2 hp).2.symm _ _⟩,
      fun hp => ⟨(ih.1 hp).1, (ih.1 hp).2.symm _ _⟩⟩
  | trans u v w _ _ ih₁ ih₂ =>
    refine ⟨fun hp => ?_, fun hp => ?_⟩
    · exact ⟨(ih₂.1 (ih₁.1 hp).1).1, (ih₁.1 hp).2.trans _ _ _ (ih₂.1 (ih₁.1 hp).1).2⟩
    · exact ⟨(ih₁.2 (ih₂.2 hp).1).1, (ih₁.2 (ih₂.2 hp).1).2.trans _ _ _ (ih₂.2 hp).2⟩

variable {R : (ℝ × ℝ) × ℝ → (ℝ × ℝ) × ℝ → Prop} {R₀ R₁ : Finset ((ℝ × ℝ) × (ℝ × ℝ))}

/-- **Circles by paths.**  If every arc leads to one of the planes, and `sP`, `tP` are the ends of
the paths that start at the points where positive arcs enter, the circles with references are
those of the system with one arc for each path. -/
theorem openCircleCount_eq_paths (hb : FoamBetween.IsFillable (W.bottomPigments y))
    (ht : FoamBetween.IsFillable (W.topPigments y))
    (h₀ : IsLevelReference R₀ (y.startsAt i j 0) (y.endsAt i j 0))
    (h₁ : IsLevelReference R₁ (y.endsAt i j 1) (y.startsAt i j 1))
    (hR : HasArcs y i j R)
    (hexit : ∀ a b, R a b → ∃ w, (w.2 = 0 ∨ w.2 = 1) ∧ Relation.EqvGen R a w)
    {P : Type} {sP tP : P → (ℝ × ℝ) × ℝ} (hinj : Function.Injective sP)
    (hconn : ∀ p, Relation.EqvGen R (sP p) (tP p))
    (hstarts : ∀ v : (ℝ × ℝ) × ℝ, (∃ p, sP p = v) ↔
      (v.2 = 0 ∧ v.1 ∈ y.startsAt i j 0) ∨ (v.2 = 1 ∧ v.1 ∈ y.startsAt i j 1))
    (hends : ∀ v : (ℝ × ℝ) × ℝ, (∃ p, tP p = v) ↔
      (v.2 = 0 ∧ v.1 ∈ y.endsAt i j 0) ∨ (v.2 = 1 ∧ v.1 ∈ y.endsAt i j 1)) :
    y.openCircleCount i j R₀ R₁ =
      arcCircleCount (Sum.elim sP (Sum.elim (fun r : ↥R₀ => (r.1.2, 0)) fun r : ↥R₁ => (r.1.1, 1)))
        (Sum.elim tP (Sum.elim (fun r : ↥R₀ => (r.1.1, 0)) fun r : ↥R₁ => (r.1.2, 1))) := by
  have hy := isArcLocal_of_fillable (i := i) (j := j) hb ht
  have hfine := W.isArcSystem_open (isOpenArcs_of_fillable hb ht) h₀ h₁
  have d : ∀ z : ℝ, z = 0 ∨ z = 1 → ∀ p, p ∈ y.startsAt i j z → p ∉ y.endsAt i j z :=
    fun z hz p hp hp' => Set.disjoint_left.1 (disjoint_startsAt_endsAt W y i j hz) hp hp'
  have hsv : ∀ p, ((sP p).2 = 0 ∨ (sP p).2 = 1) ∧ (sP p).1 ∈ y.startsAt i j (sP p).2 :=
    fun p => by
    rcases (hstarts _).1 ⟨p, rfl⟩ with ⟨e, hm⟩ | ⟨e, hm⟩ <;> rw [e]
    exacts [⟨Or.inl rfl, hm⟩, ⟨Or.inr rfl, hm⟩]
  have htv : ∀ p, ((tP p).2 = 0 ∨ (tP p).2 = 1) ∧ (tP p).1 ∈ y.endsAt i j (tP p).2 := fun p => by
    rcases (hends _).1 ⟨p, rfl⟩ with ⟨e, hm⟩ | ⟨e, hm⟩ <;> rw [e]
    exacts [⟨Or.inl rfl, hm⟩, ⟨Or.inr rfl, hm⟩]
  have hpath : ∀ p, Relation.EqvGen (PositiveStep y i j) (sP p) (tP p) := fun p => by
    obtain ⟨x, hx⟩ := (hsv p).2
    exact ((positive_of_eqvGen hy hR (hconn p)).1 ⟨x, Or.inl (hx.trans rfl)⟩).2
  have hloop : ∀ p, sP p ≠ tP p := fun p e =>
    d _ (hsv p).1 _ (hsv p).2 (by rw [e]; exact (htv p).2)
  have hall : ∀ x : y.PositiveSides i j,
      ∃ p, Relation.EqvGen (PositiveStep y i j) (head W.vertex x.1) (sP p) := by
    intro x
    have hx : IsPositivePoint y i j (head W.vertex x.1) := ⟨x, Or.inl rfl⟩
    obtain ⟨a, b, hab, he⟩ := hR.1 x.1 x.2.1
    obtain ⟨w, hw, hr⟩ := hexit a b hab
    have hxa : Relation.EqvGen R (head W.vertex x.1) a := by
      rcases Sym2.eq_iff.1 he with ⟨-, e⟩ | ⟨-, e⟩ <;> rw [e]
      exacts [(Relation.EqvGen.rel _ _ hab).symm _ _, .refl _]
    obtain ⟨⟨z, hz⟩, hxw⟩ := (positive_of_eqvGen hy hR (hxa.trans _ _ _ hr)).1 hx
    rcases hz with hz | hz
    · obtain ⟨p, hp⟩ := (hstarts w).2 (hw.imp
        (fun e => ⟨e, z, by rw [← e]; exact hz⟩) fun e => ⟨e, z, by rw [← e]; exact hz⟩)
      exact ⟨p, hp ▸ hxw⟩
    · obtain ⟨p, hp⟩ := (hends w).2 (hw.imp
        (fun e => ⟨e, z, by rw [← e]; exact hz⟩) fun e => ⟨e, z, by rw [← e]; exact hz⟩)
      exact ⟨p, hxw.trans _ _ _ (hp ▸ (hpath p).symm _ _)⟩
  have hPfin : Finite P := by
    have hfinS : ∀ z : ℝ, (y.startsAt i j z).Finite := fun z =>
      (Set.finite_range fun x : y.PositiveSides i j => (head W.vertex x.1).1).subset
        fun p ⟨x, hx⟩ => ⟨x, congrArg Prod.fst hx⟩
    have := (((hfinS 0).prod (Set.finite_singleton (0 : ℝ))).union
      ((hfinS 1).prod (Set.finite_singleton (1 : ℝ)))).to_subtype
    exact Finite.of_injective (fun p => (⟨sP p, ((hstarts (sP p)).1 ⟨p, rfl⟩).imp
      (fun e => ⟨e.2, e.1⟩) fun e => ⟨e.2, e.1⟩⟩ :
        ↥((y.startsAt i j 0) ×ˢ ({0} : Set ℝ) ∪ (y.startsAt i j 1) ×ˢ ({1} : Set ℝ))))
      fun p q e => hinj (congrArg Subtype.val e)
  have htinj : Function.Injective tP := fun p q e => hinj (eq_of_eqvGen_of_source
    (hfine.start_injective.comp Sum.inl_injective) (hfine.end_injective.comp Sum.inl_injective)
    ((hpath p).trans _ _ _ (e ▸ (hpath q).symm _ _))
    (fun x hx => d _ (hsv p).1 _ (hsv p).2 ⟨x, hx.trans rfl⟩)
    fun x hx => d _ (hsv q).1 _ (hsv q).2 ⟨x, hx.trans rfl⟩)
  have hcoarse : IsArcSystem
      (Sum.elim sP (Sum.elim (fun r : ↥R₀ => ((r.1.2, (0 : ℝ)) : (ℝ × ℝ) × ℝ))
        fun r : ↥R₁ => (r.1.1, 1)))
      (Sum.elim tP (Sum.elim (fun r : ↥R₀ => ((r.1.1, (0 : ℝ)) : (ℝ × ℝ) × ℝ))
        fun r : ↥R₁ => (r.1.2, 1))) := by
    refine ⟨hinj.sumElim (hfine.start_injective.comp Sum.inr_injective) ?_,
      htinj.sumElim (hfine.end_injective.comp Sum.inr_injective) ?_, ?_⟩
    · rintro p (r | r) e
      · exact d 0 (Or.inl rfl) r.1.2 (by simpa [e] using (hsv p).2)
          ((h₀.mem_down _).2 ⟨r.1, r.2, rfl⟩)
      · exact d 1 (Or.inr rfl) r.1.1 (by simpa [e] using (hsv p).2)
          ((h₁.mem_up _).2 ⟨r.1, r.2, rfl⟩)
    · rintro p (r | r) e
      · exact d 0 (Or.inl rfl) r.1.1 ((h₀.mem_up _).2 ⟨r.1, r.2, rfl⟩)
          (by simpa [e] using (htv p).2)
      · exact d 1 (Or.inr rfl) r.1.2 ((h₁.mem_down _).2 ⟨r.1, r.2, rfl⟩)
          (by simpa [e] using (htv p).2)
    rintro (p | r | r)
    · rcases (hends _).1 ⟨p, rfl⟩ with ⟨e, hm⟩ | ⟨e, hm⟩
      · obtain ⟨r, hr, hp⟩ := (h₀.mem_down _).1 hm
        exact ⟨Sum.inr (Sum.inl ⟨r, hr⟩), Prod.ext hp e.symm⟩
      · obtain ⟨r, hr, hp⟩ := (h₁.mem_up _).1 hm
        exact ⟨Sum.inr (Sum.inr ⟨r, hr⟩), Prod.ext hp e.symm⟩
    · obtain ⟨p, hp⟩ := (hstarts (r.1.1, 0)).2 (Or.inl ⟨rfl, (h₀.mem_up _).2 ⟨r.1, r.2, rfl⟩⟩)
      exact ⟨Sum.inl p, hp⟩
    · obtain ⟨p, hp⟩ := (hstarts (r.1.2, 1)).2 (Or.inr ⟨rfl, (h₁.mem_down _).2 ⟨r.1, r.2, rfl⟩⟩)
      exact ⟨Sum.inl p, hp⟩
  exact arcCircleCount_contract hfine hcoarse hpath
    (fun p x hx => d _ (hsv p).1 _ (hsv p).2 ⟨x, hx.trans rfl⟩)
    (fun p x hx => d _ (htv p).1 _ ⟨x, hx.trans rfl⟩ (htv p).2) hloop hall

end SlabFoam

end GlFoam
