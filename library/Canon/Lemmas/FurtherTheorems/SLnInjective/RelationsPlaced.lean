/-
Pictures placed in a larger framed tangle.
-/
import Canon.Lemmas.FurtherTheorems.SLnInjective.RelationsEnds

/-!
# Pictures placed in a larger framed tangle

Framed tangles that show pictures are placed beside vertical strands, above one framed tangle and
below another one, and moved to given end points.

## Main results

* `FurtherTheorems.SLnInjective.ShowsPictures.exists_placed`: the framed tangles with the pictures.
-/

open scoped ContDiff
open Set TangleB CategoryTheory MonoidalCategory

noncomputable section

namespace FurtherTheorems.SLnInjective

variable {a c : ℕ} {ι : Type*} {N M : ι → ℕ}
  {ψ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} {T : ∀ i, FramedTangleB (N i) (M i)}
  {P : ι → Picture}

/-- **Pictures placed in a larger framed tangle.**  Framed tangles of height `1` in one box with the
same plain ends, members of the classes `t i`, show given pictures.  Beside the strands on `p`,
above `f` and below `g` the classes have members at the end points of any given framed tangle with
vertical ends, which show the same pictures. -/
theorem ShowsPictures.exists_placed [Nonempty ι] (h : ShowsPictures ψ T P)
    (hh : ∀ i, (T i).height = 1) (hp : ∀ i, IsPlain (T i)) (hs : ∀ i j, SameEnds (T i) (T j))
    {p x y v w : List Bool} {t : ι → (FT.of x ⟶ FT.of y)} (ht : ∀ i, FT.IsMember (t i) (T i))
    (f : FT.of v ⟶ FT.of p ⊗ FT.of x) (g : FT.of p ⊗ FT.of y ⟶ FT.of w) {T₀ : FramedTangleB a c}
    (h₀ : T₀.toTangleB.HasVerticalEnds) (he₀ : T₀.HasEnds v w) :
    ∃ (ψ' : _) (N' M' : ι → ℕ) (T' : ∀ i, FramedTangleB (N' i) (M' i)), ShowsPictures ψ' T' P ∧
      (∀ i, FT.IsMember (f ≫ FT.of p ◁ t i ≫ g) (T' i)) ∧ (∀ i, SameEnds T₀ (T' i)) ∧
      (∀ i, (T' i).toTangleB.HasVerticalEnds) ∧ ∀ i, (T' i).HasBlackboardEnds := by
  obtain ⟨N', M', U, u, A, B, hU, hpU, hsU, hA, hB, hb⟩ :=
    SLnInjective.exists_placed ht hh hp hs f g
  have hd (z v : ℝ × ℝ × ℝ) : fderiv ℝ (fun z : ℝ × ℝ × ℝ => z + u) z v = v := by
    rw [fderiv_add_const, fderiv_fun_id]
    rfl
  have h' : ShowsPictures _ U P := h.push (X := fun z => z + u) (A := A) (B := B)
    (contDiff_id.add contDiff_const) (add_left_injective u)
    (preserves_boxMap (differentiable_id.add_const u) fun z =>
      ⟨1, 0, 1, one_pos, one_pos, fun v => by rw [hd]; simp⟩)
    (fun i => (hA i).trans (congrArg (A ∪ ·) (image_congr fun q _ => by rw [pushed, hd])))
    (fun i => (hB i).trans (congrArg (B ∪ ·) (image_congr fun q _ => by rw [pushed, hd]))) hb
  obtain ⟨ψ', T', h1, h2, h3, h4, h5⟩ := h'.exists_sameEnds hpU hsU (fun i => (hU i).1) h₀ he₀
  exact ⟨ψ', N', M', T', h1, fun i => FramedHom.IsClassOf.of_freeEndIsotopic (hU i) (h2 i), h3, h4,
    h5⟩

end FurtherTheorems.SLnInjective
