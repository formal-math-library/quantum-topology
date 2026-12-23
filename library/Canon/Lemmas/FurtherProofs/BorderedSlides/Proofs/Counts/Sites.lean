/-
Slides inside the tip of a finger.
-/
import Canon.Lemmas.FurtherProofs.BorderedSlides.Proofs.Counts.Tips

/-!
# Slides inside the tip of a finger

A finger of an alpha curve crosses a beta curve next to a marked face and then a beta circle, and
ends in a bigon.  Inside the finger the first curve is slid over the circle.

## Main definitions

* `FurtherProofs.BorderedSlides.IsTipSite`: the place of the slide.
* `FurtherProofs.BorderedSlides.slidCurves`: the curves after the slide.
* `FurtherProofs.BorderedSlides.oldDart`, `newDart`: the darts after the slide.
-/

open Function Canon.Floer.Heegaard Canon.Floer.Heegaard.SquareMap

noncomputable section

namespace FurtherProofs.BorderedSlides

variable {M : SquareMap} {t e : M.Dart} {ι κ : Type} {C : Curves M ι κ}

/-- The edge of `t` can be slid over the circle of `e` inside the tip of a finger: the face between
the two edges is a square, the face beyond `t` is marked and that beyond `e` is a bigon. -/
structure IsTipSite (C : Curves M ι κ) (t e : M.Dart) : Prop where
  /-- The map is nice. -/
  nice : IsNiceMap C
  /-- The two edges belong to one square. -/
  eq_sA : e = M.sA (M.sB t)
  /-- The square is unmarked. -/
  not_marked : ¬ M.marked t
  /-- The face beyond the edge that is slid is marked. -/
  marked_beyond : M.marked (M.fB t)
  /-- The face beyond the other edge is a bigon. -/
  tip : M.sA (M.fB e) = M.sB (M.fB e)
  /-- The bigon is unmarked. -/
  not_marked_tip : ¬ M.marked (M.fB e)
  /-- The side of the circle towards the square meets a marked face. -/
  marked_side : ∃ i : ℤ, M.marked ((turn M ^ i) e)
  /-- The side of the circle towards the bigon meets a marked face. -/
  marked_side_tip : ∃ i : ℤ, M.marked ((turn M ^ i) (M.fB e))
  /-- A curve is slid over another one. -/
  beta_ne : C.beta t ≠ C.beta e
  /-- The other curve is a circle with these crossings. -/
  circle : ∀ x, C.beta x = C.beta e → ∃ i : ℤ, x ∈ crossing ((turn M ^ i) e)
  /-- The circle lies in the diagram. -/
  free : ∀ x, C.beta x = C.beta e → x ∈ C.free
  /-- The crossings of the curve that is slid which an alpha edge joins to the circle belong to the
  diagram. -/
  free_sA : ∀ x, C.beta x = C.beta t → C.beta (M.sA x) = C.beta e → x ∈ C.free
  /-- Each generator has a point on the circle. -/
  full : C.beta e ∈ C.fullB

/-- A side of a beta curve stays on the curve. -/
theorem beta_of_mem_side (C : Curves M ι κ) {x : M.Dart} (hx : x ∈ M.side e) :
    C.beta x = C.beta e := by
  induction hx with
  | refl => rfl
  | tail _ h ih =>
    rcases h with rfl | rfl
    · rw [C.beta_sB, ih]
    · rw [C.beta_fA, ih]

/-- The ends of an edge lie on its curve. -/
theorem beta_betaEnd (C : Curves M ι κ) (p : Bool × Bool) : C.beta (betaEnd t p) = C.beta t := by
  obtain ⟨_ | _, _ | _⟩ := p <;> simp [betaEnd, C.beta_sB, C.beta_fB]

/-- The slide is possible. -/
theorem IsTipSite.canSlide (hs : IsTipSite C t e) : (bare M).CanSlide t e where
  parity_eq := by
    have := congrArg M.parity hs.eq_sA
    simpa using this
  sameFace := by
    rw [hs.eq_sA]
    exact (sameFace_sA_right (M := bare M)).2 (sameFace_sB (M := bare M) t)
  not_marked := id
  not_marked_side _ _ := id
  ne_beyond_beta h := hs.not_marked ((SameFace.marked_iff (M := M) h).2 hs.marked_beyond)
  notMem_side p hp := hs.beta_ne ((beta_betaEnd C p).symm.trans (beta_of_mem_side C hp))

/-! ### The slid map -/

variable (h : (bare M).CanSlide t e)

/-- A dart of the map before the slide. -/
def oldDart (x : M.Dart) : (slid h).Dart := .inl x

/-- A dart next to one of the circle: in the strip between the circle and its parallel, or beyond
the parallel. -/
def newDart (x : M.side e) (k : Bool) : (slid h).Dart := .inr (x, k)

/-- Each dart is old or new. -/
theorem oldDart_or_newDart {p : (slid h).Dart → Prop} (h₁ : ∀ x, p (oldDart h x))
    (h₂ : ∀ x k, p (newDart h x k)) (d : (slid h).Dart) : p d :=
  match d with
  | .inl x => h₁ x
  | .inr (x, k) => h₂ x k

/-- The dart next to which a dart lies. -/
def baseDart : (slid h).Dart → M.Dart
  | .inl x => x
  | .inr (x, _) => x

/-- Old darts lie at their places. -/
@[simp]
theorem baseDart_oldDart (x : M.Dart) : baseDart h (oldDart h x) = x := rfl

/-- New darts lie next to those of the circle. -/
@[simp]
theorem baseDart_newDart (x : M.side e) (k : Bool) : baseDart h (newDart h x k) = x := rfl

/-- The dart in the place of an old one. -/
def placeDart (x : M.Dart) : (slid h).Dart := slideOld t e x

/-- The dart in the place of one of the circle. -/
theorem placeDart_of_mem (x : M.side e) : placeDart h x = newDart h x false :=
  slideOld_of_mem x.2

/-- The other darts stay. -/
theorem placeDart_of_notMem {x : M.Dart} (hx : x ∉ M.side e) : placeDart h x = oldDart h x :=
  slideOld_of_notMem hx

/-- A dart in the place of an old one lies next to it. -/
@[simp]
theorem baseDart_placeDart (x : M.Dart) : baseDart h (placeDart h x) = x := by
  by_cases hx : x ∈ M.side e
  · rw [placeDart_of_mem h ⟨x, hx⟩, baseDart_newDart]
  · rw [placeDart_of_notMem h hx, baseDart_oldDart]

/-- Across the alpha axis at an old crossing. -/
@[simp]
theorem fA_oldDart (x : M.Dart) : (slid h).fA (oldDart h x) = oldDart h (M.fA x) := rfl

/-- Across the beta axis at an old crossing. -/
@[simp]
theorem fB_oldDart (x : M.Dart) : (slid h).fB (oldDart h x) = oldDart h (M.fB x) := rfl

/-- Across the alpha axis at a new crossing. -/
@[simp]
theorem fA_newDart (x : M.side e) (k : Bool) :
    (slid h).fA (newDart h x k) = newDart h ⟨M.fA x, (fA_mem_side e).2 x.2⟩ k := rfl

/-- Across the beta axis at a new crossing. -/
@[simp]
theorem fB_newDart (x : M.side e) (k : Bool) :
    (slid h).fB (newDart h x k) = newDart h x (!k) := rfl

/-- The alpha edges outside the strip. -/
@[simp]
theorem sA_placeDart (x : M.Dart) : (slid h).sA (placeDart h x) = placeDart h (M.sA x) :=
  slid_sA_old h x

/-- The alpha edges across the strip. -/
@[simp]
theorem sA_newDart_true (x : M.side e) : (slid h).sA (newDart h x true) = oldDart h x := rfl

/-- The alpha edges across the strip. -/
@[simp]
theorem sA_oldDart (x : M.side e) : (slid h).sA (oldDart h x) = newDart h x true :=
  slide_sA_inl h x.2

/-- The edges that replace the one that is slid. -/
theorem sB_betaEnd (b k : Bool) :
    (slid h).sB (oldDart h (betaEnd t (b, k))) = newDart h (slideEnd e b) k :=
  slide_sB_betaEnd h b k

/-- The other old beta edges. -/
theorem sB_oldDart {x : M.Dart} (hx : ¬ ∃ q, betaEnd t q = x) :
    (slid h).sB (oldDart h x) = oldDart h (M.sB x) :=
  slide_sB_inl h hx

/-- The edges along the parallel. -/
theorem sB_newDart (x : M.side e) (h₁ : (x : M.Dart) ≠ e) (h₂ : (x : M.Dart) ≠ M.sB e)
    (k : Bool) : (slid h).sB (newDart h x k) = newDart h ⟨M.sB x, (sB_mem_side e).2 x.2⟩ k := by
  show slideSB (M := bare M) t e (.inr (x, k)) = _
  simp only [slideSB]
  rw [if_neg h₁, if_neg h₂]
  rfl

/-- A dart is in the place of an old one, or in the strip. -/
theorem placeDart_or_strip {p : (slid h).Dart → Prop} (h₁ : ∀ x, p (placeDart h x))
    (h₂ : ∀ x : M.side e, p (oldDart h x) ∧ p (newDart h x true)) (d : (slid h).Dart) : p d := by
  refine oldDart_or_newDart h (fun x => ?_) (fun x k => ?_) d
  · by_cases hx : x ∈ M.side e
    · exact (h₂ ⟨x, hx⟩).1
    · exact placeDart_of_notMem h hx ▸ h₁ x
  · cases k
    · exact placeDart_of_mem h x ▸ h₁ x
    · exact (h₂ x).2

/-- The edges that replace the one that is slid, from their new ends. -/
theorem sB_slideEnd (b k : Bool) :
    (slid h).sB (newDart h (slideEnd e b) k) = oldDart h (betaEnd t (b, k)) := by
  rw [← sB_betaEnd, (slid h).sB_sB]

/-- A dart of the circle is an end of the edge that the gap replaces, or not. -/
theorem eq_slideEnd_or (x : M.side e) :
    (∃ b, x = slideEnd e b) ∨ (x : M.Dart) ≠ e ∧ (x : M.Dart) ≠ M.sB e := by
  by_cases h₁ : (x : M.Dart) = e
  · exact .inl ⟨false, Subtype.ext h₁⟩
  by_cases h₂ : (x : M.Dart) = M.sB e
  · exact .inl ⟨true, Subtype.ext h₂⟩
  · exact .inr ⟨h₁, h₂⟩

/-- The beta curve at a dart after the slide: the new crossings lie on the curve that is slid. -/
def slidBeta (C : Curves M ι κ) : (slid h).Dart → κ
  | .inl x => C.beta x
  | .inr _ => C.beta t

/-- The beta curve at an old dart. -/
@[simp]
theorem slidBeta_oldDart (x : M.Dart) : slidBeta h C (oldDart h x) = C.beta x := rfl

/-- The beta curve at a new dart. -/
@[simp]
theorem slidBeta_newDart (x : M.side e) (k : Bool) : slidBeta h C (newDart h x k) = C.beta t := rfl

/-- The curves after the slide. -/
def slidCurves (C : Curves M ι κ) : Curves (slid h) ι κ where
  alpha d := C.alpha (baseDart h d)
  beta := slidBeta h C
  free := baseDart h ⁻¹' C.free
  fullA := C.fullA
  fullB := C.fullB
  alpha_sA := placeDart_or_strip h (fun x => by simp [C.alpha_sA]) fun x => by simp
  alpha_fA := oldDart_or_newDart h (fun x => by simp [C.alpha_fA]) fun x k => by simp [C.alpha_fA]
  alpha_fB := oldDart_or_newDart h (fun x => by simp [C.alpha_fB]) fun x k => by simp
  beta_sB := by
    refine oldDart_or_newDart h (fun x => ?_) fun x k => ?_
    · by_cases hx : ∃ q, betaEnd t q = x
      · obtain ⟨⟨b, k⟩, rfl⟩ := hx
        rw [sB_betaEnd, slidBeta_newDart, slidBeta_oldDart, beta_betaEnd]
      · rw [sB_oldDart h hx, slidBeta_oldDart, slidBeta_oldDart, C.beta_sB]
    · obtain ⟨b, rfl⟩ | ⟨h₁, h₂⟩ := eq_slideEnd_or x
      · rw [sB_slideEnd, slidBeta_newDart, slidBeta_oldDart, beta_betaEnd]
      · rw [sB_newDart h x h₁ h₂, slidBeta_newDart, slidBeta_newDart]
  beta_fA := oldDart_or_newDart h (fun x => by simp [C.beta_fA]) fun x k => by simp
  beta_fB := oldDart_or_newDart h (fun x => by simp [C.beta_fB]) fun x k => by simp
  free_fA := oldDart_or_newDart h (fun x => by simp [C.free_fA]) fun x k => by simp [C.free_fA]
  free_fB := oldDart_or_newDart h (fun x => by simp [C.free_fB]) fun x k => by simp

end FurtherProofs.BorderedSlides
