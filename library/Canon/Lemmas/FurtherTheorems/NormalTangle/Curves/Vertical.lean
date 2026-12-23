/-
Framed curves where they are vertical.
-/
import Canon.Lemmas.FurtherTheorems.NormalTangle.Curves.EndPositions
import Canon.Lemmas.FurtherTheorems.NormalTangle.Curves.Strands
import Canon.Lemmas.FurtherTheorems.NormalTangle.Curves.Flat

/-!
# Framed curves where they are vertical

## Main statements

* `FurtherTheorems.FramedCurves.IsStandard.sameRow`: vertical curves are the same at all heights.
* `FurtherTheorems.FramedCurves.IsFamily.raise'`: the heights may be changed by a function that is
  constant where the curves are vertical.
-/

open Set Filter Topology HigherBord
open scoped ContDiff RealInnerProductSpace

noncomputable section

namespace FurtherTheorems.FramedCurves

variable {k : ℕ} {a b c : List Bool} {T : Set (EuclideanSpace ℝ (Fin (k + 2)) × ℝ)}
  {f : EuclideanSpace ℝ (Fin (k + 2)) × ℝ → Fin (k + 1) → EuclideanSpace ℝ (Fin (k + 2))}

/-- At a point with the standard basis the curve is vertical. -/
theorem isTangent_up {y : EuclideanSpace ℝ (Fin (k + 2)) × ℝ} (h : IsFramedAt T f y) {s : Bool}
    (hs : f y = signFrame s) : IsTangent T y (up k, 0) := by
  obtain ⟨x, u⟩ := y
  rw [← h.mem_tangentSpace_iff]
  obtain ⟨c, F, hc, hF, hF', hd⟩ := h.exists_localEquation
  have h1 : tangentSpace {x | (x, u) ∈ T} x = (Submodule.span ℝ (range (f (x, u))))ᗮ := by
    refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
    · rw [Submodule.le_orthogonal_iff_le_orthogonal, Submodule.span_le]
      rintro _ ⟨j, rfl⟩ e he
      rw [real_inner_comm]
      exact h.inner_eq_zero j (h.mem_tangentSpace_iff.1 he)
    · have h2 := hF'.finrank_ker_add
      have h3 := Submodule.finrank_add_finrank_orthogonal (Submodule.span ℝ (range (f (x, u))))
      rw [tangentSpace_eq_ker hF' h.mem]
      rw [finrank_span_eq_card h.linearIndependent] at h3
      simp only [Module.finrank_prod, finrank_euclideanSpace, Fintype.card_fin,
        Module.finrank_self] at hc h2 h3 ⊢
      omega
  rw [h1, Submodule.mem_orthogonal]
  intro v hv
  refine Submodule.span_induction (p := fun v _ => ⟪v, up k⟫ = 0) ?_ (by simp)
    (fun a b _ _ ha hb => by rw [inner_add_left, ha, hb, add_zero])
    (fun r a _ ha => by rw [real_inner_smul_left, ha, mul_zero]) hv
  rintro _ ⟨j, rfl⟩
  rw [hs, up, EuclideanSpace.inner_single_right, signFrame_height]
  simp

/-- Two points differ at most in their heights. -/
def SameRow (x y : EuclideanSpace ℝ (Fin (k + 2))) : Prop :=
  ∀ i : Fin (k + 1), x i.castSucc = y i.castSucc

theorem SameRow.eq_place {x y : EuclideanSpace ℝ (Fin (k + 2))} (h : SameRow x y) {r : ℝ} :
    x = place r (x height) ↔ y = place r (y height) := by
  have key : ∀ {x y : EuclideanSpace ℝ (Fin (k + 2))}, SameRow x y → x = place r (x height) →
      y = place r (y height) := fun {x y} h e => by
    refine ext_coords (by simp) ?_ fun j => ?_
    · rw [place_row]
      exact (h (Fin.last k)).symm.trans
        ((congrArg (fun z : EuclideanSpace ℝ (Fin (k + 2)) => z row) e).trans
        (place_row _ _))
    · rw [place_depth]
      exact (h j.castSucc).symm.trans
        ((congrArg (fun z : EuclideanSpace ℝ (Fin (k + 2)) => z (depth j)) e).trans
        (place_depth _ _ _))
  exact ⟨key h, key fun i => (h i).symm⟩

theorem SameRow.eq {x y : EuclideanSpace ℝ (Fin (k + 2))} (h : SameRow x y)
    (hh : x height = y height) :
    x = y :=
  ext_coords hh (h (Fin.last k)) fun j => h j.castSucc

/-- Standard curves are the same at all heights. -/
theorem IsStandard.sameRow {S : Set (EuclideanSpace ℝ (Fin (k + 2)))}
    {g : EuclideanSpace ℝ (Fin (k + 2)) → Fin (k + 1) → EuclideanSpace ℝ (Fin (k + 2))} {s : Set ℝ}
    (h : IsStandard S g s a) {x y : EuclideanSpace ℝ (Fin (k + 2))} (hxy : SameRow x y)
    (hx : x height ∈ s) (hy : y height ∈ s) :
    (x ∈ S ↔ y ∈ S) ∧ (x ∈ S → g x = g y ∧ ∃ i, g x = signFrame i) := by
  obtain ⟨l, -, -, hl⟩ := h
  refine ⟨(hl x hx).1.trans ((exists_congr fun p => and_congr_right fun _ => hxy.eq_place).trans
    (hl y hy).1.symm), fun hxS => ?_⟩
  obtain ⟨p, hp, e⟩ := (hl x hx).1.1 hxS
  rw [(hl x hx).2 p hp e, (hl y hy).2 p hp (hxy.eq_place.1 e)]
  exact ⟨rfl, _, rfl⟩

theorem raiseFrame_of_signFrame {ψ : ℝ × ℝ → ℝ} {y : EuclideanSpace ℝ (Fin (k + 2)) × ℝ}
    {g : Fin (k + 1) → EuclideanSpace ℝ (Fin (k + 2))} (h : ∃ s, g = signFrame s) :
    raiseFrame ψ y g = g := by
  obtain ⟨s, rfl⟩ := h
  funext j
  simp [raiseFrame, signFrame_height]

theorem sameRow_raise {ψ : ℝ × ℝ → ℝ} (y : EuclideanSpace ℝ (Fin (k + 2)) × ℝ) :
    SameRow (raise ψ y) y.1 := fun i => raise_castSucc y i

/-- Changing the heights where the curves have the standard bases at the points where the change is
constant. -/
theorem IsFamily.raise' (h : IsFamily a b T f) {ψ : ℝ × ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (h0 : ∀ t ≤ 0, ∀ u, ψ (t, u) ≤ 0) (h1 : ∀ t ≥ 1, ∀ u, 1 ≤ ψ (t, u))
    (hv : ∀ y, (FramedCurves.raise ψ y, y.2) ∈ T → fderiv ℝ ψ (y.1 height, y.2) (1, 0) = 0 →
      ∃ s, f (FramedCurves.raise ψ y, y.2) = signFrame s) :
    IsFamily a b {y | (FramedCurves.raise ψ y, y.2) ∈ T}
      fun y => raiseFrame ψ y (f (FramedCurves.raise ψ y, y.2)) :=
  h.raise hψ contDiff_id h0 h1 fun y hy hd => by
    obtain ⟨s, hs⟩ := hv y hy hd
    exact isTangent_up (h.framed _ hy) hs

end FurtherTheorems.FramedCurves
