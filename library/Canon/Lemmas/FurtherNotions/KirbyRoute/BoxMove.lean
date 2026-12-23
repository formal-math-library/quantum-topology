/-
A morphism is led once round a component of a link in a picture with a box.
-/
import Canon.Lemmas.FurtherNotions.KirbyRoute.BoxLegs
import Canon.Lemmas.FurtherNotions.KirbyRoute.SameFigure
import Canon.Lemmas.FurtherNotions.KirbyRoute.Walk
import Canon.Lemmas.RibbonGraph.EvalLaws.PresentedVal

/-!
# A morphism is led once round a component of a link

In the picture of a link in a handlebody, a box has been put in, through which two strands run side
by side.  The second one belongs to a component of the link, which may run over the handles.  A
morphism at this strand in the box may be led once round the component, until it comes back into the
box from the other side.  The number of strands of the component changes in doing so, and the value
stays the same.

## Main definitions

* `FurtherNotions.RelativeHandlebody.OneHandlebody.plugSquares`: the coupons in the feet of the handles.

## Main results

* `FurtherNotions.RelativeHandlebody.OneHandlebody.ShowsBox.presentedVal_eq`: the values before and
  after.
-/

open CategoryTheory MonoidalCategory Set FurtherNotions.KirbyPlug FurtherNotions.KirbyRoute
open Function (Injective)
open RibbonGraphB hiding strands

noncomputable section

namespace FurtherNotions.RelativeHandlebody.OneHandlebody

attribute [local instance] KirbyValue.rightRigidCategory

variable {M N p q s t n : ℕ} {V : OneHandlebody s t} {c : AttachingMap → ℝ}
  {g : Fin n → ℝ × ℝ → V.region.Front}

variable (V c) in
/-- The coupons in the feet of the handles `ι j`, when all strands run through the handles.  The
handle `ι j` has the number `k j`. -/
def plugSquares (ι : Fin N → AttachingMap) (k : Fin N → Fin M) :
    Set ((unitSquare → ℝ × ℝ × ℝ) × Arrow (KirbyFeet M)) :=
  {z | ∃ j e m m', z = (unitSquare.domRestrict (V.footSquare (cutRadius c) (ι j) e),
    Arrow.mk (plug (k j) e m m'))}

variable {A B : Boundary (KirbyFeet M)} {D D' : Diagram A B} {i : Fin n} {w : ℝ × ℝ → ℝ × ℝ × ℝ}

/-- **A morphism is led once round a component of a link.**  The component is the core `i`. -/
theorem ShowsBox.presentedVal_eq (hD : V.ShowsBox (cutRadius c) g i w D)
    (hg : V.IsStraight (cutRadius c) g) (hup : ∀ φ ∈ V.region.feet, IsUpright φ)
    (hs : shape D.figure = shape D'.figure) {ι : Fin N → AttachingMap} (hι : Injective ι)
    (hf : ∀ j, ι j ∈ V.region.feet) {k : Fin N → Fin M}
    (hp : ∀ z ∈ D.figure.1, (z.1 ∈ V.coreSet g i → z.2.2.2 = strands p) ∧
      (z.1 ∉ V.coreSet g i → z.2.2.2 = strands 1))
    (hq : ∀ z ∈ D'.figure.1, (z.1 ∈ V.coreSet g i → z.2.2.2 = strands q) ∧
      (z.1 ∉ V.coreSet g i → z.2.2.2 = strands 1))
    {K K' : Set ((unitSquare → ℝ × ℝ × ℝ) × Arrow (KirbyFeet M))} (hK : K ⊆ V.plugSquares c ι k)
    (hK' : K' ⊆ V.plugSquares c ι k) (f : (strands p : KirbyFeet M) ⟶ strands q)
    (v : (strands 1 ⊗ strands q : KirbyFeet M) ⟶ strands 1 ⊗ strands p)
    (hw : D.figure.2 = insert (unitSquare.domRestrict w, Arrow.mk (strands 1 ◁ f ≫ v)) K)
    (hw' : D'.figure.2 = insert (unitSquare.domRestrict w, Arrow.mk (v ≫ strands 1 ◁ f)) K')
    (hA : A.IsCentred) (hB : B.IsCentred) :
    D.presentedVal (Enlargement.isRibbon_twistIso _ KirbyValue.isRibbon_twist) hA hB =
      D'.presentedVal (Enlargement.isRibbon_twistIso _ KirbyValue.isRibbon_twist) hA hB := by
  obtain ⟨d₀, hd₀⟩ := hw.ge (mem_insert _ _)
  obtain ⟨R, hR, hRf⟩ := hD.exists_route hg hup hι hf (d := d₀) fun a ha =>
    congrFun (congrArg Prod.fst hd₀) ⟨a, ha⟩
  obtain ⟨κ, h, hκ⟩ := exists_figure_eq_recoloured hs
  rw [Diagram.presentedVal_eq_of_figure_eq _ hA hB hκ]
  -- the ribbons
  have h1 : ∀ r, (r ∈ R.arcs → D.strand r 0 ∈ V.coreSet g i) ∧
      (r ∉ R.arcs → D.strand r 0 ∉ V.coreSet g i) := by
    intro r
    have h2 : D.strand r 0 ∈ D.strand r '' Icc 0 1 := ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩
    rw [hR]
    exact ⟨fun h => h h2, fun h =>
      disjoint_left.1 ((hD.shows.subset_or_disjoint hg hup i r).resolve_left h) h2⟩
  have h2 : ∀ r, ∃ z ∈ D.figure.1, z.1 = D.strand r 0 ∧ z.2.2.2 = D.colouring.ribbon r := fun r =>
    ⟨_, ⟨r, 0, ⟨le_rfl, zero_le_one⟩, 1, one_pos, 1, one_pos, 0, rfl⟩, rfl, rfl⟩
  have h3 : ∀ r, ∃ z ∈ D'.figure.1, z.1 = D.strand r 0 ∧ z.2.2.2 = κ.ribbon r := fun r => by
    rw [hκ]
    exact ⟨_, ⟨r, 0, ⟨le_rfl, zero_le_one⟩, 1, one_pos, 1, one_pos, 0, rfl⟩, rfl, rfl⟩
  -- the coupons
  have h4 : ((1 / 2 : ℝ), (1 / 2 : ℝ)) ∈ unitSquare := by constructor <;> constructor <;> norm_num
  have h5 : ∀ i, unitSquare.domRestrict (D.plaque (R.foot i)) ≠ unitSquare.domRestrict w := by
    intro i h
    refine hD.shows.footSquare_notMem _ (hf i.1) i.2 _ h4 ?_
    rw [← hRf i.1 i.2 h4]
    exact ⟨_, ⟨h4.1, by norm_num, by norm_num⟩, (congrFun h ⟨_, h4⟩).symm⟩
  have h6 : ∀ {d j e}, unitSquare.domRestrict (D.plaque d) =
      unitSquare.domRestrict (V.footSquare (cutRadius c) (ι j) e) → R.foot (j, e) = d := by
    intro d j e h
    exact (D.plaque_injective _ _ _ _ h4 h4 ((hRf j e h4).trans (congrFun h ⟨_, h4⟩).symm)).1
  have h7 : ∀ d, (unitSquare.domRestrict (D.plaque d), Arrow.mk (D.colouring.coupon d)) ∈
      D.figure.2 := fun d => ⟨d, rfl⟩
  have h8 : ∀ d, (unitSquare.domRestrict (D.plaque d), Arrow.mk (κ.coupon d)) ∈
      D'.figure.2 := fun d => by
    rw [hκ]
    exact ⟨d, rfl⟩
  refine R.presentedVal_eq hA hB f k h (fun r hr => ?_) (fun r hr => ?_)
    (fun r hr => ⟨?_, ?_⟩) (fun i => ⟨?_, ?_⟩) fun d hd => ?_
  · obtain ⟨z, hz, h9, h10⟩ := h2 r
    exact h10 ▸ (hp z hz).1 (h9 ▸ (h1 r).1 hr)
  · obtain ⟨z, hz, h9, h10⟩ := h3 r
    exact h10 ▸ (hq z hz).1 (h9 ▸ (h1 r).1 hr)
  · obtain ⟨z, hz, h9, h10⟩ := h2 r
    exact h10 ▸ (hp z hz).2 (h9 ▸ (h1 r).2 hr)
  · obtain ⟨z, hz, h9, h10⟩ := h3 r
    exact h10 ▸ (hq z hz).2 (h9 ▸ (h1 r).2 hr)
  · obtain ⟨j, e, m, m', h9⟩ := hK ((hw.le (h7 (R.foot i))).resolve_left fun h =>
      h5 i (congrArg Prod.fst h))
    obtain rfl := R.foot_injective (h6 (congrArg Prod.fst h9))
    exact ⟨m, m', congrArg Prod.snd h9⟩
  · obtain ⟨j, e, m, m', h9⟩ := hK' ((hw'.le (h8 (R.foot i))).resolve_left fun h =>
      h5 i (congrArg Prod.fst h))
    obtain rfl := R.foot_injective (h6 (congrArg Prod.fst h9))
    exact ⟨m, m', congrArg Prod.snd h9⟩
  · have h9 := (hw.le (h7 d)).resolve_right fun h => by
      obtain ⟨j, e, m, m', h⟩ := hK h
      exact hd _ (h6 (congrArg Prod.fst h))
    have h10 := (hw'.le (h8 d)).resolve_right fun h => by
      obtain ⟨j, e, m, m', h⟩ := hK' h
      exact hd _ (h6 (congrArg Prod.fst h))
    have h11 : EqOn (D.plaque d) w unitSquare := fun a ha =>
      congrFun (congrArg Prod.fst h9) ⟨a, ha⟩
    obtain ⟨b₁, ⟨r, e⟩, h12, h13, h14, h15⟩ := hD.exists_legs hg hup h11 false
    obtain ⟨b₂, ⟨r', e'⟩, h16, h17, h18, h19⟩ := hD.exists_legs hg hup h11 true
    obtain rfl : e = D.graph.dir r := by simpa using h15
    obtain rfl : e' = !D.graph.dir r' := by simpa using h19
    rw [show Arrow.mk (D.colouring.coupon d) = _ from congrArg Prod.snd h9,
      show Arrow.mk (κ.coupon d) = _ from congrArg Prod.snd h10]
    exact Route.isMoved_box (hR ▸ h14) (hR ▸ h18) (hR ▸ h13) (hR ▸ h17) h12 h16 v

end FurtherNotions.RelativeHandlebody.OneHandlebody

end
