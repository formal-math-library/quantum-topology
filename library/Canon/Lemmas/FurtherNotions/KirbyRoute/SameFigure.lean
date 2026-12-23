/-
Ribbon diagrams with the same ribbons and squares.
-/
import Canon.Lemmas.DefectTQFT.PointCategory
import Canon.Lemmas.FurtherNotions.KirbyPlug.ValueMap
import Canon.Lemmas.FurtherNotions.KirbyRoute.Recoloured
import Canon.Lemmas.FurtherNotions.KirbyRoute.Shape
import Canon.Lemmas.RibbonGraph.EvalLaws.FigureCorrespondence

/-!
# Diagrams with the same ribbons and squares

Two ribbon diagrams may have the same ribbons and squares in the cube and other colours.  The second
one then has the figure of the first one with another colouring.

## Main results

* `FurtherNotions.KirbyRoute.exists_figure_eq_recoloured`: the colouring of the first diagram that gives
  the second one.
-/

open Set RibbonGraphB CategoryTheory LatticeConjectures.Skein

noncomputable section

namespace FurtherNotions.KirbyRoute

attribute [local instance] DefectTQFT.PointCategory.rightRigid

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The points of a boundary without their colours. -/
def uncolouredBoundary (A : Boundary C) : Boundary (Discrete PUnit.{1}) where
  pts := mapPt (Functor.star C) '' A.pts
  finite := A.finite.image _
  mem_openSquare := by
    rintro _ ⟨a, ha, rfl⟩
    exact A.mem_openSquare a ha
  framing_ne_zero := by
    rintro _ ⟨a, ha, rfl⟩
    exact A.framing_ne_zero a ha
  position_injective := by
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ h
    obtain rfl := A.position_injective a ha b hb h
    rfl

variable {A B : Boundary C}

/-- A ribbon diagram without its colours. -/
abbrev uncoloured (D : Diagram A B) : Diagram (uncolouredBoundary A) (uncolouredBoundary B) :=
  mapColours (F := Functor.star C) ⟨Subsingleton.elim _ _,
    fun _ _ => Subsingleton.elim _ _, fun _ => Subsingleton.elim _ _⟩ rfl rfl D

variable {D D' : Diagram A B}

/-- The correspondence of the ribbons and coupons of two diagrams with the same ribbons and squares,
whatever their colours. -/
theorem exists_correspondence (hs : shape D.figure = shape D'.figure) :
    ∃ (e : Fin D.graph.coupons ≃ Fin D'.graph.coupons)
      (f : Fin D.graph.ribbons → Fin D'.graph.ribbons)
      (m : Fin D.graph.ribbons × Bool → Fin D'.graph.ribbons × Bool),
      (∀ b, (m b).1 = f b.1) ∧ (∀ w, ∀ q ∈ unitSquare, D'.plaque (e w) q = D.plaque w q) ∧
      (∀ w top, D'.graph.legs (e w) top = (D.graph.legs w top).map m) ∧
      (∀ b, D.graph.annular b.1 = false → ∀ top, D'.graph.upward (m b) top = D.graph.upward b top) ∧
      (∀ r r', ∀ σ ∈ Icc (0 : ℝ) 1, ∀ σ' ∈ Icc (0 : ℝ) 1,
        D'.strand r' σ' = D.strand r σ → r' = f r) ∧
      ∀ b, D.graph.IsFree b → D'.graph.IsFree (m b) ∧
        D'.strand (m b).1 (level (m b).2) = D.strand b.1 (level b.2) := by
  have h : (uncoloured D).figure = (uncoloured D').figure := by
    refine (figure_mapColours ..).trans
      (Eq.trans ?_ (figure_mapColours ..).symm)
    have h₃ := congrArg (fun S => (fun y : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × ℝ × ℝ × ℝ =>
      (y.1, y.2.1, y.2.2, Discrete.mk PUnit.unit)) '' S) (congrArg Prod.fst hs)
    have h₄ := congrArg (fun S => (fun y : unitSquare → ℝ × ℝ × ℝ =>
      (y, Arrow.mk (𝟙 (Discrete.mk PUnit.unit)))) '' S) (congrArg Prod.snd hs)
    simp only [shape, image_image] at h₃ h₄
    exact Prod.ext h₃ h₄
  exact ⟨Diagram.couponEquiv (W := uncoloured D) (X := uncoloured D') h,
    Diagram.ribbonEquiv (W := uncoloured D) (X := uncoloured D') h,
    Diagram.baseMap (W := uncoloured D) (X := uncoloured D') h, fun _ => rfl,
    fun w q hq => Diagram.plaque_couponEquiv h w hq, Diagram.legs_couponEquiv h,
    fun b hb => Diagram.upward_baseMap h hb,
    fun r r' σ hσ σ' hσ' hp => Diagram.eq_ribbonEquiv h hσ hσ' hp,
    fun b hb => ⟨(Diagram.isFree_baseMap h b).2 hb, Diagram.strand_baseMap h hb.1⟩⟩

/-- **Diagrams with the same ribbons and squares** differ by their colours only. -/
theorem exists_figure_eq_recoloured (hs : shape D.figure = shape D'.figure) :
    ∃ (κ : D.graph.Colouring C) (h : ∀ b, D.graph.IsFree b →
      κ.ribbon b.1 = D.colouring.ribbon b.1), D'.figure = (recoloured D κ h).figure := by
  obtain ⟨e, f, m, hm, hp, hl, hu, hr, hf⟩ := exists_correspondence hs
  have hA : ∀ w top, D.graph.baseColour (fun r => D'.colouring.ribbon (f r)) w top =
      D'.graph.baseColour D'.colouring.ribbon (e w) top := by
    intro w top
    unfold baseColour
    rw [hl, List.map_map]
    congr 1
    refine List.map_congr_left fun b hb => ?_
    rw [Function.comp_apply, legColour, legColour, hu b (D.annular_eq_false_of_mem_legs hb)]
    have h3 : D'.colouring.ribbon (f b.1) = D'.colouring.ribbon (m b).1 := by rw [hm]
    split
    · exact h3
    · exact congrArg (fun X : C => Xᘁ) h3
  refine ⟨⟨fun r => D'.colouring.ribbon (f r), fun w => eqToHom (hA w false) ≫
    D'.colouring.coupon (e w) ≫ eqToHom (hA w true).symm⟩, ?_, ?_⟩
  · intro b hb
    obtain ⟨top, a, ha, h2, -, h, -⟩ := D.free_end b hb
    obtain ⟨h3, h4⟩ := hf b hb
    obtain ⟨top', a', ha', h5, -, h6, -⟩ := D'.free_end (m b) h3
    have h7 : (a'.1.1, a'.1.2, level top') = (a.1.1, a.1.2, level top) := by rw [← h6, h4, h]
    obtain rfl := Diagram.level_inj (congrArg (·.2.2) h7)
    obtain rfl := (if top' then B else A).position_injective a' ha' a ha
      (Prod.ext (congrArg (·.1) h7) (congrArg (·.2.1) h7))
    rw [hm] at h5
    exact h5.trans h2.symm
  · refine Prod.ext (Set.ext fun z => ⟨?_, ?_⟩) ?_
    · intro hz
      obtain ⟨_, ⟨r, σ, hσ, a, ha, b, hb, c, rfl⟩, h⟩ :=
        (congrArg Prod.fst hs).ge (mem_image_of_mem _ hz)
      obtain ⟨r', σ', hσ', a', -, b', -, c', rfl⟩ := hz
      simp only [Prod.mk.injEq] at h
      obtain rfl := hr r r' σ hσ σ' hσ' h.1.symm
      exact ⟨r, σ, hσ, a, ha, b, hb, c, by rw [← h.1, ← h.2.1, ← h.2.2]; rfl⟩
    · rintro ⟨r, σ, hσ, a, ha, b, hb, c, rfl⟩
      obtain ⟨z, hz, h⟩ := (congrArg Prod.fst hs).le
        (mem_image_of_mem _ ⟨r, σ, hσ, a, ha, b, hb, c, rfl⟩)
      obtain ⟨r', σ', hσ', a', ha', b', hb', c', rfl⟩ := hz
      simp only [Prod.mk.injEq] at h
      obtain rfl := hr r r' σ hσ σ' hσ' h.1
      exact ⟨f r, σ', hσ', a', ha', b', hb', c', by rw [h.1, h.2.1, h.2.2]; rfl⟩
    · refine (e.surjective.range_comp _).symm.trans (congrArg range (funext fun w => ?_))
      exact Prod.ext (funext fun q => hp w q q.2)
        (RibbonGraphB.arrow_mk_eqToHom_comp _ _ _).symm

end FurtherNotions.KirbyRoute

end
