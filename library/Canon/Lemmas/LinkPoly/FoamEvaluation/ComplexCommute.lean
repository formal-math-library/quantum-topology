/-
Steps at two different crossings commute.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.ComplexStepSurfaces
import Canon.Lemmas.LinkPoly.FoamEvaluation.StoreyCircles

/-!
# Steps at different crossings commute

Colourings of the foams of two steps at different crossings correspond to those of the steps in
the other order: the two membranes keep their pigments.  The surfaces have equal Euler
characteristics and the positive circles are equal in number, so the maps of the foams commute.

* `GlFoam.DrawnDiagram.Exchanged`: the correspondence of colourings.
* `GlFoam.DrawnDiagram.colourWeight_fillPair_exchange`: equal weights.
* `GlFoam.DrawnDiagram.foamMap_stepFoam_comm`: the maps commute.
-/

namespace GlFoam

open Triangulation

set_option maxSynthPendingDepth 3

open Classical in
/-- The surface selected by a condition on pigments in a filled pair. -/
theorem FoamBetween.eulerChar_fillPair {N : ℕ} {Γ Γ₁ Γ' : PlaneWeb} {W : FoamBetween Γ Γ₁}
    {W' : FoamBetween Γ₁ Γ'} (p : FoamBetween.ColouringPair N W W')
    (F : FoamBetween PlaneWeb.empty Γ) (G : FoamBetween Γ' PlaneWeb.empty)
    (x : Colouring N F.toFoam) (z : Colouring N G.toFoam)
    (hx : F.topPigments x = W.bottomPigments p.1.1)
    (hz : W'.topPigments p.1.2 = G.bottomPigments z) (S : Finset (Fin N) → Prop) :
    eulerChar (((F.stack W).stack W').stack G).vertex
        (Finset.univ.filter fun t => S ((FoamBetween.fillPair p F G x z hx hz).pigments t)) =
      eulerChar F.vertex (Finset.univ.filter fun t => S (x.pigments t)) +
        eulerChar W.vertex (Finset.univ.filter fun t => S (p.1.1.pigments t)) +
        eulerChar W'.vertex (Finset.univ.filter fun t => S (p.1.2.pigments t)) +
        eulerChar G.vertex (Finset.univ.filter fun t => S (z.pigments t)) -
        Γ.eulerOf (Finset.univ.filter fun e => S (W.bottomPigments p.1.1 e)) -
        Γ₁.eulerOf (Finset.univ.filter fun e => S (W.topPigments p.1.1 e)) -
        Γ'.eulerOf (Finset.univ.filter fun e => S (W'.topPigments p.1.2 e)) := by
  unfold FoamBetween.fillPair
  rw [FoamBetween.eulerChar_stack, (FoamBetween.restrict_glueColouring _ G _ _ _).1,
    (FoamBetween.restrict_glueColouring _ G _ _ _).2, FoamBetween.eulerChar_stack,
    (FoamBetween.restrict_glueColouring _ W' _ _ _).1,
    (FoamBetween.restrict_glueColouring _ W' _ _ _).2, FoamBetween.eulerChar_stack,
    (FoamBetween.restrict_glueColouring F W _ _ _).1,
    (FoamBetween.restrict_glueColouring F W _ _ _).2]
  simp only [FoamBetween.topPigments_stack, (FoamBetween.restrict_glueColouring F W _ _ _).2,
    (FoamBetween.restrict_glueColouring (F.stack W) W' _ _ _).2, hx]
  ring

namespace DrawnDiagram

variable (D : DrawnDiagram) {N : ℕ} {c d : Fin D.numCrossings} {r r₁ r₂ r' : D.State}
  {P Q P' Q' : Fin 4 → ℝ × ℝ}
  {u₁ : IsSquareStep (D.resolution r) (D.resolution r₁) P}
  {u₂ : IsSquareStep (D.resolution r₁) (D.resolution r') Q}
  {v₁ : IsSquareStep (D.resolution r) (D.resolution r₂) Q'}
  {v₂ : IsSquareStep (D.resolution r₂) (D.resolution r') P'}

/-- Two pairs of coloured steps have the same ends and exchange their membranes. -/
def Exchanged (p : FoamBetween.ColouringPair N (FoamBetween.membrane u₁) (FoamBetween.membrane u₂))
    (q : FoamBetween.ColouringPair N (FoamBetween.membrane v₁) (FoamBetween.membrane v₂)) : Prop :=
  (FoamBetween.membrane v₁).bottomPigments q.1.1 = (FoamBetween.membrane u₁).bottomPigments p.1.1 ∧
    (FoamBetween.membrane v₂).topPigments q.1.2 = (FoamBetween.membrane u₂).topPigments p.1.2 ∧
    Colouring.pigments (F := membraneFoam v₁) q.1.1 (membraneFan _ _ (Sum.inr (Sum.inr ())) 0) =
      Colouring.pigments (F := membraneFoam u₂) p.1.2
        (membraneFan _ _ (Sum.inr (Sum.inr ())) 0) ∧
    Colouring.pigments (F := membraneFoam v₂) q.1.2 (membraneFan _ _ (Sum.inr (Sum.inr ())) 0) =
      Colouring.pigments (F := membraneFoam u₁) p.1.1 (membraneFan _ _ (Sum.inr (Sum.inr ())) 0)

variable {p : FoamBetween.ColouringPair N (FoamBetween.membrane u₁) (FoamBetween.membrane u₂)}
  {q q' : FoamBetween.ColouringPair N (FoamBetween.membrane v₁) (FoamBetween.membrane v₂)}

/-- The correspondence is symmetric. -/
theorem Exchanged.symm {D : DrawnDiagram} {r r₁ r₂ r' : D.State}
    {P Q P' Q' : Fin 4 → ℝ × ℝ} {u₁ : IsSquareStep (D.resolution r) (D.resolution r₁) P}
    {u₂ : IsSquareStep (D.resolution r₁) (D.resolution r') Q}
    {v₁ : IsSquareStep (D.resolution r) (D.resolution r₂) Q'}
    {v₂ : IsSquareStep (D.resolution r₂) (D.resolution r') P'}
    {p : FoamBetween.ColouringPair N (FoamBetween.membrane u₁) (FoamBetween.membrane u₂)}
    {q : FoamBetween.ColouringPair N (FoamBetween.membrane v₁) (FoamBetween.membrane v₂)}
    (h : D.Exchanged p q) : D.Exchanged q p :=
  ⟨h.1.symm, h.2.1.symm, h.2.2.2.symm, h.2.2.1.symm⟩

/-- The first step from given pigments is determined by the pigment of its membrane. -/
theorem topPigments_eq_of_bottom {y y' : Colouring N (membraneFoam v₁)}
    (hb : (FoamBetween.membrane v₁).bottomPigments y =
      (FoamBetween.membrane v₁).bottomPigments y')
    (hm : y.pigments (membraneFan _ _ (Sum.inr (Sum.inr ())) 0) =
      y'.pigments (membraneFan _ _ (Sum.inr (Sum.inr ())) 0)) :
    (FoamBetween.membrane v₁).topPigments y = (FoamBetween.membrane v₁).topPigments y' := by
  classical
  obtain ⟨a, ha⟩ := exists_membranePigment v₁ y
  apply D.pieceColour_injective
  funext x
  ext i
  have h₁ := D.isColourStep_of_membrane y ha x i
  have h₂ := D.isColourStep_of_membrane y' (hm ▸ ha) x i
  rw [hb] at h₁
  rw [← h₂] at h₁
  constructor <;> intro hi
  · by_contra hi'
    rw [if_pos hi, if_neg hi'] at h₁
    exact one_ne_zero h₁
  · by_contra hi'
    rw [if_neg hi', if_pos hi] at h₁
    exact zero_ne_one h₁

/-- A pair corresponds to at most one. -/
theorem Exchanged.unique {D : DrawnDiagram} {r r₁ r₂ r' : D.State}
    {P Q P' Q' : Fin 4 → ℝ × ℝ} {u₁ : IsSquareStep (D.resolution r) (D.resolution r₁) P}
    {u₂ : IsSquareStep (D.resolution r₁) (D.resolution r') Q}
    {v₁ : IsSquareStep (D.resolution r) (D.resolution r₂) Q'}
    {v₂ : IsSquareStep (D.resolution r₂) (D.resolution r') P'}
    {p : FoamBetween.ColouringPair N (FoamBetween.membrane u₁) (FoamBetween.membrane u₂)}
    {q q' : FoamBetween.ColouringPair N (FoamBetween.membrane v₁) (FoamBetween.membrane v₂)}
    (h : D.Exchanged p q) (h' : D.Exchanged p q') : q = q' := by
  have hb := h.1.trans h'.1.symm
  have hm := h.2.2.1.trans h'.2.2.1.symm
  have ht := D.topPigments_eq_of_bottom hb hm
  refine Subtype.ext (Prod.ext (membraneColouring_ext v₁ hb ht hm) (membraneColouring_ext v₂ ?_
    (h.2.1.trans h'.2.1.symm) (h.2.2.2.trans h'.2.2.2.symm)))
  rw [← q.2, ← q'.2, ht]

open Classical in
/-- The pigments of a coloured resolution are conserved on the pieces. -/
theorem sum_pieceColour_eq_zero {r₀ : D.State} {γ : Fin (D.resolution r₀).numEdges → Finset (Fin N)}
    (hγ : (D.resolution r₀).IsColouring γ) (v : ℝ × ℝ) (i : Fin N) :
    ∑ x, (if i ∈ D.pieceColour r₀ γ x then (1 : ℤ) else 0) *
      ((if D.pieceHead x = v then 1 else 0) - if D.pieceTail x = v then 1 else 0) = 0 :=
  (D.isColouring_pieces_iff (D.card_pieceColour hγ.1)).1
    ((congrArg (D.resolution r₀).IsColouring
      (funext fun e => D.pieceColour_pieceAt γ e)).mpr hγ) v i

/-- Every pair corresponds to one in the other order. -/
theorem exists_exchanged (hcd : c ≠ d) (hc : ∀ e, e ≠ c → r₁ e = r e)
    (hd' : ∀ e, e ≠ d → r' e = r₁ e) (hd : ∀ e, e ≠ d → r₂ e = r e) (hr₂ : r₂ d = r' d)
    (p : FoamBetween.ColouringPair N (FoamBetween.membrane u₁) (FoamBetween.membrane u₂)) :
    ∃ q : FoamBetween.ColouringPair N (FoamBetween.membrane v₁) (FoamBetween.membrane v₂),
      D.Exchanged p q := by
  classical
  obtain ⟨a, ha⟩ := exists_membranePigment u₁ p.1.1
  obtain ⟨b, hb⟩ := exists_membranePigment u₂ p.1.2
  have s₁ := D.isColourStep_of_membrane p.1.1 ha
  have s₂ := D.isColourStep_of_membrane p.1.2 hb
  rw [← p.2] at s₂
  set g := D.pieceColour r ((FoamBetween.membrane u₁).bottomPigments p.1.1)
  set g₁ := D.pieceColour r₁ ((FoamBetween.membrane u₁).topPigments p.1.1)
  set g'' := D.pieceColour r' ((FoamBetween.membrane u₂).topPigments p.1.2)
  obtain ⟨t₁, t₂⟩ := D.isColourStep_exchange hcd hc hd' hd hr₂ s₁ s₂
  have k₀ := (FoamBetween.membrane u₁).isColouring_bottomPigments p.1.1
  have k₁ := (FoamBetween.membrane u₁).isColouring_topPigments p.1.1
  have k₂ := (FoamBetween.membrane u₂).isColouring_topPigments p.1.2
  have hcard := t₁.card (D.card_pieceColour k₀.1)
  set γ₂ : Fin (D.resolution r₂).numEdges → Finset (Fin N) :=
    fun e => D.exchangedColour d g g'' (D.pieceAt r₂ e)
  have hcol : (D.resolution r₂).IsColouring γ₂ := by
    refine (D.isColouring_pieces_iff hcard).2 fun v i => ?_
    rw [D.sum_exchangedColour hcd hc hd' s₁ s₂, D.sum_pieceColour_eq_zero k₀,
      D.sum_pieceColour_eq_zero k₁, D.sum_pieceColour_eq_zero k₂]
    rfl
  have hγ₂ : D.pieceColour r₂ γ₂ = D.exchangedColour d g g'' := D.pieceColour_comp hcard
  obtain ⟨y₁, e₁, f₁, m₁⟩ := D.exists_stepColouring (hs := v₁) k₀ hcol
    (show D.IsColourStep b r r₂ g (D.pieceColour r₂ γ₂) by rwa [hγ₂])
  obtain ⟨y₂, e₂, f₂, m₂⟩ := D.exists_stepColouring (hs := v₂) hcol k₂
    (show D.IsColourStep a r₂ r' (D.pieceColour r₂ γ₂) g'' by rwa [hγ₂])
  exact ⟨⟨(y₁, y₂), f₁.trans e₂.symm⟩, e₁, f₂, m₁.trans hb.symm, m₂.trans ha.symm⟩

/-- The selected pieces of the middle planes in the two orders. -/
theorem stepSelection_exchange {a b : Fin N} {g g₁ g₂ g'' : D.Piece → Finset (Fin N)}
    (S : Finset (Fin N) → Prop) (hd' : ∀ e, e ≠ d → r' e = r₁ e) (hd : ∀ e, e ≠ d → r₂ e = r e)
    (s₂ : D.IsColourStep b r₁ r' g₁ g'') (t₁ : D.IsColourStep b r r₂ g g₂) {x : D.Piece}
    (hx : ¬ D.IsSquarePiece d x) :
    (x ∈ D.stepSelection d b g₁ g'' S ↔ S (g₁ x)) ∧ (x ∈ D.stepSelection d b g g₂ S ↔ S (g₂ x)) ∧
      (x ∈ D.stepSelection c a g g₁ S ↔ x ∈ D.stepSelection c a g₂ g'' S) := by
  have e₁ : g'' x = g₁ x :=
    s₂.eq_of_thickness_eq (by_contra fun h => hx (isSquarePiece_of_thickness_ne hd' h))
  have e₂ : g₂ x = g x :=
    t₁.eq_of_thickness_eq (by_contra fun h => hx (isSquarePiece_of_thickness_ne hd h))
  simp only [stepSelection, Finset.mem_filter, Finset.mem_univ, true_and, e₁, e₂, hx, and_false,
    or_false, or_self]

open Classical in
/-- The Euler characteristic of the ends of valid pieces as sums. -/
theorem pairEuler_pieceEnds {U : Finset D.Piece} (hU : ∀ x ∈ U, D.IsValidPiece x) :
    pairEuler (U.image D.pieceEnds) =
      (∑ v ∈ pairEnds (Finset.univ.image D.pieceEnds),
        if ∃ x ∈ U, v ∈ D.pieceEnds x then (1 : ℤ) else 0) -
          ∑ x, if x ∈ U then (1 : ℤ) else 0 := by
  rw [pairEuler, Finset.card_image_of_injOn (f := D.pieceEnds) fun x hx y hy e =>
    D.piece_eq_of_ends (hU x hx) (hU y hy) e, Finset.sum_boole, Finset.sum_boole,
    Finset.filter_univ_mem]
  congr 2
  refine congrArg Finset.card ?_
  ext v
  simp only [mem_pairEnds, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun ⟨_, ⟨x, hx, rfl⟩, hv⟩ => ⟨⟨_, ⟨x, rfl⟩, hv⟩, x, hx, hv⟩,
    fun ⟨_, x, hx, hv⟩ => ⟨_, ⟨x, hx, rfl⟩, hv⟩⟩

open Classical in
/-- The middle planes of the two orders have the same Euler characteristics. -/
theorem pairEuler_exchange {a b : Fin N} {g g₁ g₂ g'' : D.Piece → Finset (Fin N)}
    (S : Finset (Fin N) → Prop) (hcd : c ≠ d) (hc : ∀ e, e ≠ c → r₁ e = r e)
    (hd' : ∀ e, e ≠ d → r' e = r₁ e) (hd : ∀ e, e ≠ d → r₂ e = r e)
    (hc' : ∀ e, e ≠ c → r' e = r₂ e)
    (s₁ : D.IsColourStep a r r₁ g g₁) (s₂ : D.IsColourStep b r₁ r' g₁ g'')
    (t₁ : D.IsColourStep b r r₂ g g₂) (t₂ : D.IsColourStep a r₂ r' g₂ g'')
    (hv : ∀ f ∈ ({g, g₁, g₂, g''} : Set _), ∀ x, S (f x) → D.IsValidPiece x) :
    pairEuler ((D.stepSelection c a g g₁ S).image D.pieceEnds) +
        pairEuler ((D.stepSelection d b g₁ g'' S).image D.pieceEnds) -
        pairEuler ((Finset.univ.filter fun x => S (g₁ x)).image D.pieceEnds) =
      pairEuler ((D.stepSelection d b g g₂ S).image D.pieceEnds) +
        pairEuler ((D.stepSelection c a g₂ g'' S).image D.pieceEnds) -
        pairEuler ((Finset.univ.filter fun x => S (g₂ x)).image D.pieceEnds) := by
  have hsel : ∀ (e : Fin D.numCrossings) (a : Fin N) (f f' : D.Piece → Finset (Fin N)),
      f ∈ ({g, g₁, g₂, g''} : Set _) → f' ∈ ({g, g₁, g₂, g''} : Set _) →
      ∀ x ∈ D.stepSelection e a f f' S, D.IsValidPiece x := by
    intro e a f f' hf hf' x hx
    simp only [stepSelection, Finset.mem_filter, Finset.mem_univ, true_and] at hx
    rcases hx with hx | hx | ⟨-, l, -, rfl⟩
    · exact hv f hf x hx
    · exact hv f' hf' x hx
    · rintro _ ⟨⟩
  rw [D.pairEuler_pieceEnds (hsel _ _ _ _ (by simp) (by simp)),
    D.pairEuler_pieceEnds (hsel _ _ _ _ (by simp) (by simp)),
    D.pairEuler_pieceEnds fun x hx => hv g₁ (by simp) x (Finset.mem_filter.1 hx).2,
    D.pairEuler_pieceEnds (hsel _ _ _ _ (by simp) (by simp)),
    D.pairEuler_pieceEnds (hsel _ _ _ _ (by simp) (by simp)),
    D.pairEuler_pieceEnds fun x hx => hv g₂ (by simp) x (Finset.mem_filter.1 hx).2]
  have near : ∀ x, ¬ D.IsSquarePiece d x →
      (x ∈ D.stepSelection d b g₁ g'' S ↔ S (g₁ x)) ∧
      (x ∈ D.stepSelection d b g g₂ S ↔ S (g₂ x)) ∧
      (x ∈ D.stepSelection c a g g₁ S ↔ x ∈ D.stepSelection c a g₂ g'' S) := fun x hx =>
    D.stepSelection_exchange S hd' hd s₂ t₁ hx
  have far : ∀ x, ¬ D.IsSquarePiece c x →
      (x ∈ D.stepSelection c a g₂ g'' S ↔ S (g₂ x)) ∧
      (x ∈ D.stepSelection c a g g₁ S ↔ S (g₁ x)) ∧
      (x ∈ D.stepSelection d b g g₂ S ↔ x ∈ D.stepSelection d b g₁ g'' S) := fun x hx =>
    D.stepSelection_exchange S hc' hc t₂ s₁ hx
  have piece : ∀ x, ¬ D.IsSquarePiece c x ∨ ¬ D.IsSquarePiece d x := by
    intro x
    by_contra! h
    exact h.1.isInner.1.not_isInner hcd h.2.isInner.1
  have comb : ∀ {s₁ s₂ s₃ s₄ s₅ s₆ t₁ t₂ t₃ t₄ t₅ t₆ : ℤ}, s₁ + s₂ - s₃ = s₄ + s₅ - s₆ →
      t₁ + t₂ - t₃ = t₄ + t₅ - t₆ →
      (s₁ - t₁) + (s₂ - t₂) - (s₃ - t₃) = (s₄ - t₄) + (s₅ - t₅) - (s₆ - t₆) := by
    intros; omega
  refine comb ?_ ?_ <;>
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib,
      ← Finset.sum_sub_distrib]
  · refine Finset.sum_congr rfl fun v _ => ?_
    have atPoint : ∀ {A B : D.Piece → Prop} [Decidable (∃ x, A x ∧ v ∈ D.pieceEnds x)]
        [Decidable (∃ x, B x ∧ v ∈ D.pieceEnds x)],
        (∀ x, v ∈ D.pieceEnds x → (A x ↔ B x)) →
        (if ∃ x, A x ∧ v ∈ D.pieceEnds x then (1 : ℤ) else 0) =
          if ∃ x, B x ∧ v ∈ D.pieceEnds x then 1 else 0 := fun hAB =>
      if_congr (exists_congr fun x => and_congr_left fun hx => hAB x hx) rfl rfl
    have end_inner : ∀ {e : Fin D.numCrossings} {x}, D.IsSquarePiece e x → v ∈ D.pieceEnds x →
        D.IsInner e v := fun hx hvx => by
      rcases Sym2.mem_iff.1 hvx with rfl | rfl
      exacts [hx.isInner.1, hx.isInner.2]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases hin : D.IsInner d v
    · have h := fun x (hx : v ∈ D.pieceEnds x) =>
        far x fun hsq => (end_inner hsq hx).not_isInner hcd hin
      rw [atPoint fun x hx => (h x hx).1, atPoint fun x hx => (h x hx).2.1,
        atPoint fun x hx => (h x hx).2.2]
      ring
    · have h := fun x (hx : v ∈ D.pieceEnds x) => near x fun hsq => hin (end_inner hsq hx)
      rw [atPoint fun x hx => (h x hx).1, atPoint fun x hx => (h x hx).2.1,
        atPoint fun x hx => (h x hx).2.2]
      ring
  · refine Finset.sum_congr rfl fun x _ => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rcases piece x with hx | hx
    · simp only [(far x hx).1, (far x hx).2.1, (far x hx).2.2]
      ring
    · simp only [(near x hx).1, (near x hx).2.1, (near x hx).2.2]
      ring

open Classical in
/-- The surfaces of a filled pair and of an exchanged one have equal Euler characteristics. -/
theorem eulerChar_fillPair_exchange (hcd : c ≠ d) (hc : ∀ e, e ≠ c → r₁ e = r e)
    (hd' : ∀ e, e ≠ d → r' e = r₁ e) (hd : ∀ e, e ≠ d → r₂ e = r e)
    (hc' : ∀ e, e ≠ c → r' e = r₂ e) (hP : D.IsSquareOf c P) (hQ : D.IsSquareOf d Q)
    (hQ' : D.IsSquareOf d Q') (hP' : D.IsSquareOf c P') (h : D.Exchanged p q)
    (F : FoamBetween PlaneWeb.empty (D.resolution r))
    (G : FoamBetween (D.resolution r') PlaneWeb.empty)
    (x : Colouring N F.toFoam) (z : Colouring N G.toFoam) (hx hz hx' hz')
    {S : Finset (Fin N) → Prop} (hS : ¬ S ∅) :
    eulerChar
        (((F.stack (FoamBetween.membrane u₁)).stack (FoamBetween.membrane u₂)).stack G).vertex
        (Finset.univ.filter fun t => S ((FoamBetween.fillPair p F G x z hx hz).pigments t)) =
      eulerChar
        (((F.stack (FoamBetween.membrane v₁)).stack (FoamBetween.membrane v₂)).stack G).vertex
        (Finset.univ.filter fun t => S ((FoamBetween.fillPair q F G x z hx' hz').pigments t)) := by
  obtain ⟨a, ha⟩ := exists_membranePigment u₁ p.1.1
  obtain ⟨b, hb⟩ := exists_membranePigment u₂ p.1.2
  obtain ⟨h₀, h₃, hm₁, hm₂⟩ := h
  rw [FoamBetween.eulerChar_fillPair, FoamBetween.eulerChar_fillPair]
  have e₁ := D.eulerChar_step p.1.1 ha hP hS
  have e₂ := D.eulerChar_step p.1.2 hb hQ hS
  have f₁ := D.eulerChar_step q.1.1 (hm₁.trans hb) hQ' hS
  have f₂ := D.eulerChar_step q.1.2 (hm₂.trans ha) hP' hS
  have s₁ := D.isColourStep_of_membrane p.1.1 ha
  have s₂ := D.isColourStep_of_membrane p.1.2 hb
  have t₁ := D.isColourStep_of_membrane q.1.1 (hm₁.trans hb)
  have t₂ := D.isColourStep_of_membrane q.1.2 (hm₂.trans ha)
  rw [h₀] at f₁ t₁ ⊢
  rw [h₃] at f₂ t₂ ⊢
  rw [← p.2] at e₂ s₂
  rw [← q.2] at f₂ t₂
  have key := D.pairEuler_exchange S hcd hc hd' hd hc' s₁ s₂ t₁ t₂ fun f hf x hxS => by
    have valid : ∀ {r₀ : D.State} {γ : Fin (D.resolution r₀).numEdges → Finset (Fin N)},
        S (D.pieceColour r₀ γ x) → D.IsValidPiece x := fun {r₀ γ} hh =>
      D.isValidPiece_of_present (r := r₀) fun h0 => hS (D.pieceColour_of_absent γ h0 ▸ hh)
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hf
    rcases hf with rfl | rfl | rfl | rfl <;> exact valid hxS
  simp only [PlaneWeb.eulerOf_eq_pairEuler, D.image_ends_select _ hS]
  have lin : ∀ {A B W W' V V' sa sb x x' y y' g g₁ g₂ g'' : ℤ}, W = sa + x → W' = sb + x' →
      V = sb + y → V' = sa + y' → x + x' - g₁ = y + y' - g₂ →
      A + W + W' + B - g - g₁ - g'' = A + V + V' + B - g - g₂ - g'' := by
    intros; omega
  exact lin e₁ e₂ f₁ f₂ key

open Classical in
/-- The middle edges of a filled pair of steps are those of the storeys. -/
theorem middleEdge_iff (hP : D.IsSquareOf c P) (hQ : D.IsSquareOf d Q) {a b : Fin N}
    (ha : Colouring.pigments (F := membraneFoam u₁) p.1.1
      (membraneFan _ _ (Sum.inr (Sum.inr ())) 0) = {a})
    (hb : Colouring.pigments (F := membraneFoam u₂) p.1.2
      (membraneFan _ _ (Sum.inr (Sum.inr ())) 0) = {b})
    (i j : Fin N) (e : Sym2 ((ℝ × ℝ) × ℝ)) :
    FoamBetween.MiddleEdge p i j e ↔ ∃ v w, D.StoreyEdge c d a b
      (D.pieceColour r ((FoamBetween.membrane u₁).bottomPigments p.1.1))
      (D.pieceColour r₁ ((FoamBetween.membrane u₁).topPigments p.1.1))
      (D.pieceColour r' ((FoamBetween.membrane u₂).topPigments p.1.2)) i j v w ∧
      s(v, w) = e := by
  have k₁ : ∀ v : ℝ × ℝ,
      FoamBetween.firstStorey (v, 0) = (v, 1 / 8) ∧
      FoamBetween.firstStorey (v, 1 / 2) = (v, 3 / 16) ∧
      FoamBetween.firstStorey (v, 1) = (v, 1 / 4) ∧
      FoamBetween.secondStorey (v, 0) = (v, 1 / 4) ∧
      FoamBetween.secondStorey (v, 1 / 2) = (v, 3 / 8) ∧
      FoamBetween.secondStorey (v, 1) = (v, 1 / 2) := by
    intro v
    simp only [FoamBetween.firstStorey, FoamBetween.secondStorey, Prod.mk.injEq, true_and]
    norm_num
  constructor
  · rintro (⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩)
    · rcases (D.step_circleEdge_iff p.1.1 ha hP (edge (membraneFoam u₁).vertex u)).1
        ⟨u, hu, rfl⟩ with ⟨v, hv, hPv⟩ | ⟨v, hv, hPv⟩ | ⟨x, hx, hv, hPx⟩ <;>
        rw [show edge (FoamBetween.membrane u₁).vertex u = _ from hv, Sym2.map_mk]
      · exact ⟨_, _, .low₁ v hPv, by rw [(k₁ v).1, (k₁ v).2.1]⟩
      · exact ⟨_, _, .high₁ v hPv, by rw [(k₁ v).2.1, (k₁ v).2.2.1, Sym2.eq_swap]⟩
      · exact ⟨_, _, .side₁ x hx hPx, by rw [(k₁ _).2.1, (k₁ _).2.1]⟩
    · rcases (D.step_circleEdge_iff p.1.2 hb hQ (edge (membraneFoam u₂).vertex u)).1
        ⟨u, hu, rfl⟩ with ⟨v, hv, hPv⟩ | ⟨v, hv, hPv⟩ | ⟨x, hx, hv, hPx⟩ <;>
        rw [show edge (FoamBetween.membrane u₂).vertex u = _ from hv, Sym2.map_mk]
      · rw [← p.2] at hPv
        exact ⟨_, _, .low₂ v hPv, by rw [(k₁ v).2.2.2.1, (k₁ v).2.2.2.2.1]⟩
      · exact ⟨_, _, .high₂ v hPv, by rw [(k₁ v).2.2.2.2.1, (k₁ v).2.2.2.2.2, Sym2.eq_swap]⟩
      · rw [← p.2] at hPx
        exact ⟨_, _, .side₂ x hx hPx, by rw [(k₁ _).2.2.2.2.1, (k₁ _).2.2.2.2.1]⟩
  · rintro ⟨v, w, hvw, rfl⟩
    have first : ∀ e, (∃ u, p.1.1.IsCircleSide i j u ∧
        edge (membraneFoam u₁).vertex u = e) →
        FoamBetween.MiddleEdge p i j (e.map FoamBetween.firstStorey) :=
      fun e ⟨u, hu, he⟩ => Or.inl ⟨u, hu, congrArg (Sym2.map FoamBetween.firstStorey) he⟩
    have second : ∀ e, (∃ u, p.1.2.IsCircleSide i j u ∧
        edge (membraneFoam u₂).vertex u = e) →
        FoamBetween.MiddleEdge p i j (e.map FoamBetween.secondStorey) :=
      fun e ⟨u, hu, he⟩ => Or.inr ⟨u, hu, congrArg (Sym2.map FoamBetween.secondStorey) he⟩
    cases hvw with
    | low₁ v hv =>
      have := first _ ((D.step_circleEdge_iff p.1.1 ha hP _).2 (Or.inl ⟨v, rfl, hv⟩))
      rwa [Sym2.map_mk, (k₁ v).1, (k₁ v).2.1] at this
    | high₁ v hv =>
      have := first _ ((D.step_circleEdge_iff p.1.1 ha hP _).2 (Or.inr (Or.inl ⟨v, rfl, hv⟩)))
      rwa [Sym2.map_mk, (k₁ v).2.2.1, (k₁ v).2.1, Sym2.eq_swap] at this
    | low₂ v hv =>
      rw [p.2] at hv
      have := second _ ((D.step_circleEdge_iff p.1.2 hb hQ _).2 (Or.inl ⟨v, rfl, hv⟩))
      rwa [Sym2.map_mk, (k₁ v).2.2.2.1, (k₁ v).2.2.2.2.1] at this
    | high₂ v hv =>
      have := second _ ((D.step_circleEdge_iff p.1.2 hb hQ _).2 (Or.inr (Or.inl ⟨v, rfl, hv⟩)))
      rwa [Sym2.map_mk, (k₁ v).2.2.2.2.2, (k₁ v).2.2.2.2.1, Sym2.eq_swap] at this
    | side₁ x hx hPx =>
      have := first _ ((D.step_circleEdge_iff p.1.1 ha hP _).2
        (Or.inr (Or.inr ⟨x, hx, rfl, hPx⟩)))
      rwa [Sym2.map_mk, (k₁ _).2.1, (k₁ _).2.1] at this
    | side₂ x hx hPx =>
      rw [p.2] at hPx
      have := second _ ((D.step_circleEdge_iff p.1.2 hb hQ _).2
        (Or.inr (Or.inr ⟨x, hx, rfl, hPx⟩)))
      rwa [Sym2.map_mk, (k₁ _).2.2.2.2.1, (k₁ _).2.2.2.2.1] at this

open Classical in
/-- The storeys of one order: paths lead out, edges outside differ, and the move to the other
order carries them over. -/
theorem middleEdge_laws (hcd : c ≠ d) (hc : ∀ e, e ≠ c → r₁ e = r e)
    (hd' : ∀ e, e ≠ d → r' e = r₁ e) (hd : ∀ e, e ≠ d → r₂ e = r e)
    (hc' : ∀ e, e ≠ c → r' e = r₂ e)
    (hcu : (r₁ c : ℕ) = r c + 1 ∨ (r c : ℕ) = r₁ c + 1)
    (hdu : (r' d : ℕ) = r₁ d + 1 ∨ (r₁ d : ℕ) = r' d + 1)
    (hP : D.IsSquareOf c P) (hQ : D.IsSquareOf d Q)
    (hQ' : D.IsSquareOf d Q') (hP' : D.IsSquareOf c P') (h : D.Exchanged p q) (i j : Fin N) :
    (∀ v : (ℝ × ℝ) × ℝ, (v.2 ≤ 1 / 8 ∨ 1 / 2 ≤ v.2) → ∀ e e', FoamBetween.MiddleEdge p i j e →
      FoamBetween.MiddleEdge p i j e' → v ∈ e → v ∈ e' → e = e') ∧
    (∀ e v, FoamBetween.MiddleEdge p i j e → v ∈ e → ∀ K : SimpleGraph ((ℝ × ℝ) × ℝ),
      (∀ a b, FoamBetween.MiddleEdge p i j s(a, b) → K.Reachable a b) →
      ∃ w : (ℝ × ℝ) × ℝ, (w.2 ≤ 1 / 8 ∨ 1 / 2 ≤ w.2) ∧ K.Reachable v w) ∧
    ∀ v w, FoamBetween.MiddleEdge p i j s(v, w) → ∀ K : SimpleGraph ((ℝ × ℝ) × ℝ),
      (∀ a b, FoamBetween.MiddleEdge q i j s(a, b) → K.Reachable a b) →
      K.Reachable (D.storeyMove c d v) (D.storeyMove c d w) := by
  obtain ⟨a, ha⟩ := exists_membranePigment u₁ p.1.1
  obtain ⟨b, hb⟩ := exists_membranePigment u₂ p.1.2
  obtain ⟨h₀, h₃, hm₁, hm₂⟩ := h
  have edges := D.middleEdge_iff hP hQ ha hb i j
  have edges' := D.middleEdge_iff hQ' hP' (hm₁.trans hb) (hm₂.trans ha) i j
  rw [h₀, h₃] at edges'
  have s₁ := D.isColourStep_of_membrane p.1.1 ha
  have s₂ := D.isColourStep_of_membrane p.1.2 hb
  have t₁ := D.isColourStep_of_membrane q.1.1 (hm₁.trans hb)
  have t₂ := D.isColourStep_of_membrane q.1.2 (hm₂.trans ha)
  rw [← p.2] at s₂
  rw [← q.2, h₃] at t₂
  rw [h₀] at t₁
  refine ⟨fun v hv e e' he he' hve hve' => ?_, fun e v he hve K hK => ?_,
    fun v w hvw K hK => ?_⟩
  · obtain ⟨x, y, hxy, rfl⟩ := (edges e).1 he
    obtain ⟨x', y', hxy', rfl⟩ := (edges e').1 he'
    obtain ⟨rfl, rfl⟩ :=
      hxy.eq_of_outside hxy' hv (Sym2.mem_iff.1 hve) (Sym2.mem_iff.1 hve')
    rfl
  · obtain ⟨x, y, hxy, rfl⟩ := (edges e).1 he
    have hG : ∀ u w, D.StoreyEdge c d a b _ _ _ i j u w → K.Reachable u w := fun u w huw =>
      hK u w ((edges _).2 ⟨u, w, huw, rfl⟩)
    obtain ⟨o, ho, hr⟩ := hxy.exists_outside hG hcd hc hd' hcu hdu (fun f hf => by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hf
      rcases hf with rfl | rfl | rfl
      exacts [D.sum_pieceColour_eq_zero
          ((FoamBetween.membrane u₁).isColouring_bottomPigments p.1.1),
        D.sum_pieceColour_eq_zero ((FoamBetween.membrane u₁).isColouring_topPigments p.1.1),
        D.sum_pieceColour_eq_zero ((FoamBetween.membrane u₂).isColouring_topPigments p.1.2)]) s₁ s₂
    rcases Sym2.mem_iff.1 hve with rfl | rfl
    · exact ⟨o, ho, hr⟩
    · exact ⟨o, ho, (hG _ _ hxy).symm.trans hr⟩
  · obtain ⟨x, y, hxy, he⟩ := (edges _).1 hvw
    have k := hxy.reachable_exchange (G := K)
      (fun u w huw => hK u w ((edges' _).2 ⟨u, w, huw, rfl⟩)) hcd hc hd' hd hc' s₁ s₂ t₁ t₂
    rcases Sym2.eq_iff.1 he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [k, k.symm]

/-- Exchanged pairs have equal weights in all fillings. -/
theorem colourWeight_fillPair_exchange (hcd : c ≠ d) (hc : ∀ e, e ≠ c → r₁ e = r e)
    (hd' : ∀ e, e ≠ d → r' e = r₁ e) (hd : ∀ e, e ≠ d → r₂ e = r e)
    (hc' : ∀ e, e ≠ c → r' e = r₂ e)
    (hcu : (r₁ c : ℕ) = r c + 1 ∨ (r c : ℕ) = r₁ c + 1)
    (hdu : (r' d : ℕ) = r₁ d + 1 ∨ (r₁ d : ℕ) = r' d + 1)
    (hcu' : (r' c : ℕ) = r₂ c + 1 ∨ (r₂ c : ℕ) = r' c + 1)
    (hdu' : (r₂ d : ℕ) = r d + 1 ∨ (r d : ℕ) = r₂ d + 1)
    (hP : D.IsSquareOf c P) (hQ : D.IsSquareOf d Q)
    (hQ' : D.IsSquareOf d Q') (hP' : D.IsSquareOf c P') (h : D.Exchanged p q)
    (F : FoamBetween PlaneWeb.empty (D.resolution r))
    (G : FoamBetween (D.resolution r') PlaneWeb.empty)
    (x : Colouring N F.toFoam) (z : Colouring N G.toFoam) (hx hz hx' hz') :
    (FoamBetween.fillPair p F G x z hx hz).colourWeight =
      (FoamBetween.fillPair q F G x z hx' hz').colourWeight := by
  classical
  have mono : ∀ i : Fin N,
      eulerChar _ ((FoamBetween.fillPair p F G x z hx hz).monochrome i) =
        eulerChar _ ((FoamBetween.fillPair q F G x z hx' hz').monochrome i) := fun i => by
    have := D.eulerChar_fillPair_exchange hcd hc hd' hd hc' hP hQ hQ' hP' h F G x z hx hz hx' hz'
      (S := fun s => i ∈ s) (Finset.notMem_empty i)
    unfold Colouring.monochrome
    convert this using 3
  have bi : ∀ i j : Fin N,
      eulerChar _ ((FoamBetween.fillPair p F G x z hx hz).bichrome i j) =
        eulerChar _ ((FoamBetween.fillPair q F G x z hx' hz').bichrome i j) := fun i j => by
    have := D.eulerChar_fillPair_exchange hcd hc hd' hd hc' hP hQ hQ' hP' h F G x z hx hz hx' hz'
      (S := fun s => ¬ (i ∈ s ↔ j ∈ s)) (by simp)
    unfold Colouring.bichrome
    convert this using 3
  have circ : ∀ i j : Fin N,
      (FoamBetween.fillPair p F G x z hx hz).positiveCircleCount i j =
        (FoamBetween.fillPair q F G x z hx' hz').positiveCircleCount i j := fun i j => by
    obtain ⟨uni, out, carry⟩ :=
      D.middleEdge_laws hcd hc hd' hd hc' hcu hdu hP hQ hQ' hP' h i j
    obtain ⟨uni', out', carry'⟩ :=
      D.middleEdge_laws hcd.symm hd hc' hc hd' hdu' hcu' hQ' hP' hP hQ h.symm i j
    exact FoamBetween.positiveCircleCount_fillPair_eq p q F G x z hx hz hx' hz' i j
      (D.storeyMove c d) (D.storeyMove d c) (fun v hv => storeyMove_of_outside hv)
      (fun v hv => storeyMove_of_outside hv) uni uni' out out' carry carry'
  have hden : (FoamBetween.fillPair p F G x z hx hz).denominator =
      (FoamBetween.fillPair q F G x z hx' hz').denominator :=
    Finset.prod_congr rfl fun t _ => by rw [bi]
  have hsign : (FoamBetween.fillPair p F G x z hx hz).sign =
      (FoamBetween.fillPair q F G x z hx' hz').sign :=
    congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ => by rw [mono i])
      (Finset.sum_congr rfl fun t _ => by rw [circ])
  rw [Colouring.colourWeight, Colouring.colourWeight, hden, hsign]

/-- The colour matrices of two steps in either order have the same product. -/
theorem colourMatrix_exchange (hcd : c ≠ d) (hc : ∀ e, e ≠ c → r₁ e = r e)
    (hd' : ∀ e, e ≠ d → r' e = r₁ e) (hd : ∀ e, e ≠ d → r₂ e = r e)
    (hc' : ∀ e, e ≠ c → r' e = r₂ e)
    (hcu : (r₁ c : ℕ) = r c + 1 ∨ (r c : ℕ) = r₁ c + 1)
    (hdu : (r' d : ℕ) = r₁ d + 1 ∨ (r₁ d : ℕ) = r' d + 1)
    (hcu' : (r' c : ℕ) = r₂ c + 1 ∨ (r₂ c : ℕ) = r' c + 1)
    (hdu' : (r₂ d : ℕ) = r d + 1 ∨ (r d : ℕ) = r₂ d + 1)
    (hr₁ : r₁ c = r' c) (hr₂ : r₂ d = r' d) (hP : D.IsSquareOf c P) (hQ : D.IsSquareOf d Q)
    (hQ' : D.IsSquareOf d Q') (hP' : D.IsSquareOf c P') :
    FoamBetween.colourMatrix N (FoamBetween.membrane u₁) *
        FoamBetween.colourMatrix N (FoamBetween.membrane u₂) =
      FoamBetween.colourMatrix N (FoamBetween.membrane v₁) *
        FoamBetween.colourMatrix N (FoamBetween.membrane v₂) := by
  have forth := fun p => D.exists_exchanged (N := N) (u₁ := u₁) (u₂ := u₂) (v₁ := v₁) (v₂ := v₂)
    hcd hc hd' hd hr₂ p
  have back := fun q => D.exists_exchanged (N := N) (u₁ := v₁) (u₂ := v₂) (v₁ := u₁) (v₂ := u₂)
    hcd.symm hd hc' hc hr₁ q
  choose f hf using forth
  choose g hg using back
  let σ : FoamBetween.ColouringPair N (FoamBetween.membrane u₁) (FoamBetween.membrane u₂) ≃
      FoamBetween.ColouringPair N (FoamBetween.membrane v₁) (FoamBetween.membrane v₂) :=
    ⟨f, g, fun p => (hg (f p)).unique (hf p).symm, fun q => (hf (g q)).unique (hg q).symm⟩
  exact FoamBetween.colourMatrix_mul_eq (numerator_membrane u₁) (numerator_membrane u₂)
    (numerator_membrane v₁) (numerator_membrane v₂) σ (fun p => (hf p).1) (fun p => (hf p).2.1)
    fun p F G x z hx hz hx' hz' => D.colourWeight_fillPair_exchange hcd hc hd' hd hc' hcu hdu
      hcu' hdu' hP hQ hQ' hP' (hf p) F G x z hx hz hx' hz'

/-- **Steps at two different crossings commute.** -/
theorem foamMap_stepFoam_comm {D : DrawnDiagram} (N : ℕ) (k : Type) [CommRing k]
    {c d : Fin D.numCrossings} (hcd : c ≠ d) {r r₁ r₂ r' : D.State}
    (h₁ : D.IsStepAt c r r₁) (h₁' : D.IsStepAt d r₁ r') (h₂ : D.IsStepAt d r r₂)
    (h₂' : D.IsStepAt c r₂ r') :
    (StateSpace.foamMap N k (D.stepFoam h₁')).comp (StateSpace.foamMap N k (D.stepFoam h₁)) =
      (StateSpace.foamMap N k (D.stepFoam h₂')).comp
        (StateSpace.foamMap N k (D.stepFoam h₂)) := by
  classical
  have unit : ∀ {e : Fin D.numCrossings} {s s' : D.State}, D.IsStepAt e s s' →
      (s' e : ℕ) = s e + 1 ∨ (s e : ℕ) = s' e + 1 := fun {e s s'} h => by
    by_cases hp : D.IsPositive e
    · exact Or.inr ((if_pos hp).mp h.2)
    · exact Or.inl ((if_neg hp).mp h.2)
  obtain ⟨P, u₁, e₁, hP⟩ := D.exists_stepFoam_eq h₁
  obtain ⟨Q, u₂, e₂, hQ⟩ := D.exists_stepFoam_eq h₁'
  obtain ⟨Q', v₁, f₁, hQ'⟩ := D.exists_stepFoam_eq h₂
  obtain ⟨P', v₂, f₂, hP'⟩ := D.exists_stepFoam_eq h₂'
  rw [e₁, e₂, f₁, f₂]
  exact StateSpace.foamMap_comp_eq_of_colourMatrix _ _ _ _ (D.colourMatrix_exchange hcd h₁.1 h₁'.1
    h₂.1 h₂'.1 (unit h₁) (unit h₁') (unit h₂') (unit h₂) (h₁'.1 c hcd).symm
    (h₂'.1 d hcd.symm).symm hP hQ hQ' hP')

end DrawnDiagram

end GlFoam
