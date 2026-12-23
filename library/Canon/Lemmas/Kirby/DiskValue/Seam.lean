/-
Two diagrams of strands over each other, with directions that match on the common face.
-/
import Canon.Lemmas.FurtherNotions.KirbyValue.AnyDirections
import Canon.Lemmas.Tangle.MatchingDirections

/-!
# The seam of a stack of diagrams

Two ribbon diagrams of strands can be stacked when the top of the first one is the bottom of the
second one.  If the two faces have the same points only, then they agree after some strands have
been run backwards: the ribbons of both diagrams form curves, and each curve has a direction.

## Main definitions

* `Kirby.DiskValue.directed`: a boundary with other directions of its points.

## Main results

* `Kirby.DiskValue.exists_directed`: a diagram of strands with other directions.
* `Kirby.DiskValue.exists_seam`: diagrams that fit together.
-/

open CategoryTheory MonoidalCategory Set RibbonGraphB RibbonGraphB.Diagram FurtherNotions.KirbyValue

universe v u

noncomputable section

namespace Kirby.DiskValue

variable {C : Type u}

/-- The boundary `P` with the directions `u` of its points. -/
def directed (P : Boundary C) (u : ℝ × ℝ → Bool) : Boundary C where
  pts := (fun a => (a.1, a.2.1, a.2.2.1, u a.1)) '' P.pts
  finite := P.finite.image _
  mem_openSquare := by
    rintro _ ⟨a, ha, rfl⟩
    exact P.mem_openSquare a ha
  framing_ne_zero := by
    rintro _ ⟨a, ha, rfl⟩
    exact P.framing_ne_zero a ha
  position_injective := by
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ e
    rw [P.position_injective a ha b hb e]

/-- Other directions keep a boundary centred. -/
theorem isCentred_directed {P : Boundary C} (hP : P.IsCentred) (u : ℝ × ℝ → Bool) :
    (directed P u).IsCentred := by
  rintro _ ⟨a, ha, rfl⟩
  exact hP a ha

/-- Centred boundaries of one colour over the same points agree when they have the same
directions. -/
theorem directed_eq_directed {X : C} {P Q : Boundary C} (hP : P.IsCentred) (hQ : Q.IsCentred)
    (cP : ∀ a ∈ P.pts, a.2.2.1 = X) (cQ : ∀ a ∈ Q.pts, a.2.2.1 = X)
    (h : Prod.fst '' P.pts = Prod.fst '' Q.pts) (u : ℝ × ℝ → Bool) :
    directed P u = directed Q u := by
  have key {P : Boundary C} (hP : P.IsCentred) (cP : ∀ a ∈ P.pts, a.2.2.1 = X) :
      (directed P u).pts = (fun p => (p, (1, 0), X, u p)) '' (Prod.fst '' P.pts) := by
    rw [image_image]
    exact image_congr fun a ha => by rw [(hP a ha).2, cP a ha]
  exact (Boundary.mk.injEq ..).mpr ((key hP cP).trans ((congrArg _ h).trans (key hQ cQ).symm))

variable [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] {X : C}

/-- **A diagram without coupons with other directions** `d` of its ribbons. -/
theorem exists_directed {A B : Boundary C} (D : Diagram A B) (h0 : D.graph.coupons = 0)
    (hD : IsColoured X D) (d : Fin D.graph.ribbons → Bool) {u u' : ℝ × ℝ → Bool}
    (hu : ∀ b top (p : ℝ × ℝ), D.graph.IsFree b → D.strand b.1 (level b.2) = (p.1, p.2, level top) →
      (if top then u' else u) p = ((b.2 == d b.1) == top)) :
    ∃ D' : Diagram (directed A u) (directed B u'), D'.graph.coupons = 0 ∧
      IsColoured X D' ∧ framedPoints D'.figure = framedPoints D.figure ∧
      ∀ z ∈ D'.figure.1, ∃ r, ∃ s ∈ Icc (0 : ℝ) 1, z.1 = D.strand r s ∧
        ∃ x > (0 : ℝ), z.2.1 = x • outward (d r) • deriv (D.strand r) s := by
  have hc : IsEmpty (Fin D.graph.coupons) := by
    rw [h0]
    infer_instance
  let D' : Diagram (directed A u) (directed B u') :=
    { graph := { D.graph with dir := d }
      colouring := { ribbon := D.colouring.ribbon, coupon := fun c => hc.elim c }
      strand := D.strand
      framing := D.framing
      plaque := D.plaque
      boundary_covered := by
        rintro (_ | _) _ ⟨a, ha, rfl⟩
        exacts [D.boundary_covered false a ha, D.boundary_covered true a ha]
      plaque_upward := D.plaque_upward
      strand_contDiff := D.strand_contDiff
      framing_contDiff := D.framing_contDiff
      plaque_contDiff := D.plaque_contDiff
      framing_independent := D.framing_independent
      plaque_immersion := D.plaque_immersion
      annular_periodic := D.annular_periodic
      strand_injective := D.strand_injective
      plaque_injective := D.plaque_injective
      strand_plaque := D.strand_plaque
      legs_attached := D.legs_attached
      strand_mem_openCube := D.strand_mem_openCube
      plaque_mem_openCube := D.plaque_mem_openCube
      free_end := fun b hb => by
        obtain ⟨top, a, ha, h1, -, h3⟩ := D.free_end b hb
        have h4 := hu b top a.1 hb h3.1
        cases top
        exacts [⟨false, _, mem_image_of_mem _ ha, h1, h4, h3⟩,
          ⟨true, _, mem_image_of_mem _ ha, h1, h4, h3⟩] }
  refine ⟨D', h0, ?_, ?_, ?_⟩
  · rintro _ ⟨r, s, hs, a, ha, b, hb, c, rfl⟩
    have h1 := hD _ ⟨r, s, hs, a, ha, b, hb, c, rfl⟩
    exact h1
  · ext q
    constructor <;>
    · rintro ⟨_, ⟨r, s, hs, a, ha, b, hb, c, rfl⟩, rfl⟩
      exact ⟨_, ⟨r, s, hs, a, ha, b, hb, c, rfl⟩, rfl⟩
  · rintro _ ⟨r, s, hs, a, ha, b, hb, c, rfl⟩
    exact ⟨r, s, hs, rfl, a, ha, mul_smul _ _ _⟩

/-- Different free ends of the ribbons of a diagram are at different places. -/
theorem end_injective {A B : Boundary C} (D : Diagram A B) {b b' : Fin D.graph.ribbons × Bool}
    (hb : D.graph.annular b.1 = false)
    (h : D.strand b.1 (level b.2) = D.strand b'.1 (level b'.2)) : b = b' := by
  obtain ⟨h1, h2 | h2⟩ := D.strand_injective _ _ _ _ (level_mem_Icc _) (level_mem_Icc _) h
  · exact Prod.ext h1 (level_eq_level_iff.1 h2)
  · exact absurd h2.1 (by simp [hb])

/-- **The seam of a stack of diagrams.**  Two diagrams of strands which meet the common face in the
same points fit together when some strands are run backwards. -/
theorem exists_seam {A₁ B₁ A₂ B₂ : Boundary C} (D₁ : Diagram A₁ B₁) (D₂ : Diagram A₂ B₂)
    (h₁ : D₁.graph.coupons = 0) (h₂ : D₂.graph.coupons = 0) (c₁ : IsColoured X D₁)
    (c₂ : IsColoured X D₂) (hA₁ : A₁.IsCentred) (hB₁ : B₁.IsCentred) (hA₂ : A₂.IsCentred)
    (hB₂ : B₂.IsCentred) (hseam : Prod.fst '' B₁.pts = Prod.fst '' A₂.pts) :
    ∃ (A M B : Boundary C) (D₁' : Diagram A M) (D₂' : Diagram M B), A.IsCentred ∧ M.IsCentred ∧
      B.IsCentred ∧ D₁'.graph.coupons = 0 ∧ D₂'.graph.coupons = 0 ∧ IsColoured X D₁' ∧
      IsColoured X D₂' ∧ framedPoints D₁'.figure = framedPoints D₁.figure ∧
      framedPoints D₂'.figure = framedPoints D₂.figure := by
  classical
  let α {A B : Boundary C} (D : Diagram A B) : Type :=
    {b : Fin D.graph.ribbons × Bool // D.graph.annular b.1 = false}
  let q {A B : Boundary C} (D : Diagram A B) (b : α D) : ℝ × ℝ × ℝ := D.strand b.1.1 (level b.1.2)
  let σ {A B : Boundary C} (D : Diagram A B) (b : α D) : α D := ⟨(b.1.1, !b.1.2), b.2⟩
  let p : α D₁ ⊕ α D₂ → ℝ × ℝ × ℝ := Sum.elim (q D₁) fun b => q D₂ b + (0, 0, 1)
  have hq {A B : Boundary C} (D : Diagram A B) : Function.Injective (q D) :=
    fun b b' h => Subtype.ext (end_injective D b.2 h)
  have hσ {A B : Boundary C} (D : Diagram A B) (b : α D) : σ D b ≠ b := fun h =>
    Bool.not_ne_self _ (congrArg (fun b : α D => b.1.2) h)
  have h3 (e e') (h : p (.inl e) = p (.inl e')) : e = e' := hq D₁ h
  have h4 (e e') (h : p (.inr e) = p (.inr e')) : e = e' := hq D₂ (add_right_cancel h)
  obtain ⟨v, hv, hm⟩ := TangleB.exists_bool_of_meet (σ := Sum.map (σ D₁) (σ D₂))
    (by rintro (e | e) <;> simp [σ])
    (by rintro (e | e) h; exacts [hσ _ _ (Sum.inl_injective h), hσ _ _ (Sum.inr_injective h)])
    (p := p) (by
      rintro (x | x) (y | y) (z | z) e e'
      · exact Or.inl (congrArg _ (h3 _ _ e))
      · exact Or.inl (congrArg _ (h3 _ _ e))
      · exact Or.inr (Or.inl (congrArg _ (h3 _ _ e')))
      · exact Or.inr (Or.inr (congrArg _ (h4 _ _ (e.symm.trans e'))))
      · exact Or.inr (Or.inr (congrArg _ (h3 _ _ (e.symm.trans e'))))
      · exact Or.inr (Or.inl (congrArg _ (h4 _ _ e')))
      · exact Or.inl (congrArg _ (h4 _ _ e))
      · exact Or.inl (congrArg _ (h4 _ _ e)))
  -- the directions of the ribbons, and of the points of a face
  have hd {A B : Boundary C} (D : Diagram A B) (v : α D → Bool) (hv : ∀ e, v (σ D e) = !v e) :
      ∃ d : Fin D.graph.ribbons → Bool, ∀ e : α D, (e.1.2 == d e.1.1) = v e := by
    refine ⟨fun r => if h : D.graph.annular r = false then v ⟨(r, true), h⟩ else false, ?_⟩
    rintro ⟨⟨r, e⟩, h⟩
    have h5 := hv ⟨(r, true), h⟩
    dsimp only at h ⊢
    rw [dif_pos h]
    cases e
    · exact (Bool.false_beq _).trans h5.symm
    · exact Bool.true_beq _
  have hf {A B : Boundary C} (D : Diagram A B) (v : α D → Bool) (top : Bool) :
      ∃ w : ℝ × ℝ → Bool, ∀ e x, q D e = (x.1, x.2, level top) → w x = (v e == top) := by
    refine ⟨fun x => decide (∃ e, q D e = (x.1, x.2, level top) ∧ v e = top), fun e x h => ?_⟩
    rw [Bool.beq_eq_decide_eq, decide_eq_decide]
    exact ⟨fun ⟨e', h', h5⟩ => hq D (h'.trans h.symm) ▸ h5, fun h5 => ⟨e, h, h5⟩⟩
  have hc {A B : Boundary C} {D : Diagram A B} (hD : IsColoured X D) (top : Bool) :
      ∀ a ∈ (if top then B else A).pts, a.2.2.1 = X := fun a ha => by
    obtain ⟨τ, h1⟩ := D.exists_mem_figure_of_mem_pts top ha
    exact hD _ h1
  obtain ⟨d₁, hd₁⟩ := hd D₁ (fun e => v (.inl e)) fun e => hv (.inl e)
  obtain ⟨d₂, hd₂⟩ := hd D₂ (fun e => v (.inr e)) fun e => hv (.inr e)
  obtain ⟨w₁, hw₁⟩ := hf D₁ (fun e => v (.inl e)) false
  obtain ⟨w, hw⟩ := hf D₁ (fun e => v (.inl e)) true
  obtain ⟨w₂, hw₂⟩ := hf D₂ (fun e => v (.inr e)) true
  obtain ⟨D₁', h5, h5', h5'', -⟩ := exists_directed D₁ h₁ c₁ d₁ (u := w₁) (u' := w)
      fun b top x hb h => by
    rw [hd₁ ⟨b, hb.1⟩]
    cases top
    exacts [hw₁ ⟨b, hb.1⟩ x h, hw ⟨b, hb.1⟩ x h]
  obtain ⟨D₂', h6⟩ : ∃ D₂' : Diagram (directed B₁ w) (directed B₂ w₂), D₂'.graph.coupons = 0 ∧
      IsColoured X D₂' ∧ framedPoints D₂'.figure = framedPoints D₂.figure := by
    rw [directed_eq_directed hB₁ hA₂ (hc c₁ true) (hc c₂ false) hseam w]
    refine (exists_directed D₂ h₂ c₂ d₂ fun b top x hb h => ?_).imp fun _ h =>
      ⟨h.1, h.2.1, h.2.2.1⟩
    rw [hd₂ ⟨b, hb.1⟩]
    cases top
    · obtain ⟨a, ha, rfl⟩ : x ∈ Prod.fst '' B₁.pts := by
        obtain ⟨top, a, ha, -, -, h7, -⟩ := D₂.free_end b hb
        obtain ⟨h8, h9, h10⟩ : a.1.1 = x.1 ∧ a.1.2 = x.2 ∧ level top = level false := by
          simpa only [Prod.mk.injEq] using h7.symm.trans h
        obtain rfl := level_eq_level_iff.1 h10
        exact hseam ▸ ⟨a, ha, Prod.ext h8 h9⟩
      obtain ⟨b', hb', h'⟩ := D₁.boundary_covered true a ha
      have h7 : p (.inl ⟨b', hb'.1⟩) = p (.inr ⟨b, hb.1⟩) := by
        change D₁.strand _ _ = D₂.strand _ _ + _
        rw [h, h']
        simp [level]
      change w a.1 = _
      rw [hw ⟨b', hb'.1⟩ a.1 h', hm _ _ h7 Sum.inl_ne_inr, beq_true, beq_false,
        Bool.not_not]
    · exact hw₂ ⟨b, hb.1⟩ x h
  exact ⟨_, _, _, D₁', D₂', isCentred_directed hA₁ _, isCentred_directed hB₁ _,
    isCentred_directed hB₂ _, h5, h6.1, h5', h6.2.1, h5'', h6.2.2⟩

end Kirby.DiskValue

end
