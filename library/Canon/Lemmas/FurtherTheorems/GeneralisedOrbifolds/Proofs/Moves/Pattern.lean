/-
The ball of a pattern in a glued system.
-/
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Proofs.Exchange.Weights

/-!
# The ball of a pattern in a glued system

The tetrahedra of one side of a pattern fill a ball, which has a copy in every glued system with
this pattern. The other side of the ball can be put in its place.

## Main results

* `FurtherTheorems.GeneralisedOrbifolds.exists_copies`: the copies and the exchange.
-/

open CategoryTheory MonoidalCategory Function Set
open DefectTQFT DefectTQFT.TetraSystem DefectTQFT.MoveBall FieldTheoryResults.Orbifold
open scoped Manifold ContDiff

universe v u

noncomputable section

namespace FurtherTheorems.GeneralisedOrbifolds

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {W : Type} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace (2 + 1)) W]
  [IsManifold (𝓡∂ (2 + 1)) ∞ W] {o : Manifold.Orientation (𝓡∂ (2 + 1)) W}
  {σ : Bool} {P : Finset (Fin 5)} {Q : PatternBall σ P}

/-- **The second side of a pattern in the place of the first**: in a glued oriented system the ball
of the pattern has copies, and the system with the second side is an exchange of the first. -/
theorem exists_copies (D : Q.ball.Picture C) (hP : P.Nonempty) (hPc : Pᶜ.Nonempty)
    {T : TetraSystem W ((𝓡∂ (2 + 1)).boundary W)} {old : Fin 5 → Fin T.card}
    (hpat : T.IsPattern P old) (hor : T.IsOriented o) (hglue : T.IsGlued)
    (hσ : ∀ p ∈ P, T.positive (old p) = cellSign σ false p) :
    ∃ (T' : TetraSystem W ((𝓡∂ (2 + 1)).boundary W)) (new : Fin 5 → Fin T'.card)
      (outside : Fin T.card → Fin T'.card) (c : Fin 5 → stdSimplex ℝ (Fin 4) → Q.ball.space) (m : ℕ)
      (R : Q.ball.Copies W ((𝓡∂ (2 + 1)).boundary W) m),
      (∀ i, R.system i = bif i then T' else T) ∧
        T.IsReplacement c R.embed T' P old new outside ∧
        (∀ i t y, c (Q.miss i t) y = (Q.ball.system i).cell t y) ∧
        T'.IsOriented o ∧ T'.IsGlued ∧ freeFaces T' = freeFaces T := by
  classical
  have hM := PatternBall.fiveCoordinates D
  obtain ⟨r, hr⟩ := hPc
  rw [Finset.mem_compl] at hr
  have hmem : ∀ t, Q.miss false t ∈ P := fun t => Q.range_false.subset (mem_range_self t)
  obtain ⟨E, hE, hint, hoff⟩ := ModelBall.exists_copy hM Q.range_false hpat hglue
  have : ContractibleSpace Q.ball.space :=
    hM.contractibleSpace false (a := r) (by rw [Q.range_false]; exact hr)
  have hboundary : ∀ x : Q.ball.space, (x : ℝ × ℝ × ℝ) ∈ interior Q.ball.space →
      E x ∉ (𝓡∂ (2 + 1)).boundary W := fun _ hx =>
    notMem_boundary_of_injOn_interior (by simp) E (fun a b ha _ => hint a b ha) hx
  let inner₀ : Fin (Q.ball.system false).card ↪ Fin T.card :=
    ⟨fun t => old (Q.miss false t), fun t t' e => (Q.miss false).injective
      (hpat.injOn (hmem t) (hmem t') e)⟩
  have hrange : range inner₀ = old '' ↑P := by
    rw [← Q.range_false, ← range_comp]
    rfl
  let num := (Fintype.equivFin {t : Fin T.card // t ∉ old '' ↑P}).symm
  let outside₀ : Fin (Fintype.card {t : Fin T.card // t ∉ old '' ↑P}) ↪ Fin T.card :=
    num.toEmbedding.trans (Embedding.subtype _)
  have hout₀ : range outside₀ = (old '' ↑P)ᶜ := by
    ext t
    refine ⟨?_, fun ht => ⟨num.symm ⟨t, ht⟩, by simp [outside₀]⟩⟩
    rintro ⟨o, rfl⟩
    exact (num o).2
  have hpos₀ : ∀ t, T.positive (inner₀ t) = (Q.ball.system false).positive t := fun t =>
    (hσ _ (hmem t)).trans (Q.positive false t).symm
  obtain ⟨T', inner, outside', hr', hci, hpi, hco, hpo⟩ := D.ball.exists_replace T E false true
    inner₀ outside₀ (hout₀.trans (congrArg compl hrange.symm)) hE hpos₀ hint
    (fun x hx o y => hoff x hx _ (num o).2 y) hboundary
  have hor' : T'.IsOriented o := D.ball.isOriented_of_replace hor E
    (hout₀.trans (congrArg compl hrange.symm)) hr' hE hci hpos₀ hpi hco hpo
  obtain ⟨coord, new, outside, hrep, hnew, houtside, hcoord⟩ :=
    ModelBall.exists_isReplacement_of_cells hM Q.range_false Q.range_true hE hout₀ hr' hci hco hP
  refine ⟨T', new, outside, coord, _,
    { system := fun | false => T | true => T'
      embed := E
      embed_injective := hint
      embed_notMem := hboundary
      inner := fun | false => inner₀ | true => inner
      outside := fun | false => outside₀ | true => outside'
      range_outside := fun
        | false => hout₀.trans (congrArg compl hrange.symm)
        | true => hr'
      cell_inner := fun | false => hE | true => hci
      cell_outside := by
        rintro (_ | _) (_ | _) x <;> first | rfl | exact (hco x).symm | exact hco x
      cell_ne := fun x hx => fun
        | false => fun o y => hoff x hx _ (num o).2 y
        | true => fun o y => by rw [hco]; exact hoff x hx _ (num o).2 y
      positive_inner := fun | false => hpos₀ | true => hpi
      positive_outside := by
        rintro (_ | _) (_ | _) x <;> first | rfl | exact (hpo x).symm | exact hpo x },
    fun | false => rfl | true => rfl, hrep, hcoord, hor', hrep.isGlued hpat hglue,
    freeFaces_replacement hrep hpat⟩

end FurtherTheorems.GeneralisedOrbifolds

end
