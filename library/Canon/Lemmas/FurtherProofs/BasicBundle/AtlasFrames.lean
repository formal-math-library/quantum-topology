/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherProofs.BasicBundle.Descent.PieceFrames
import Canon.Lemmas.FurtherProofs.BasicBundle.WordValue

/-!
# Frames of line bundles over an atlas of words

Generators of a line bundle on the stack of bundles over the bundles glued by words which change
like the values of a vacuum give a frame over the atlas.

## Main results

* `HopfAlgebra.CellDatum.exists_isGenerator`
-/

noncomputable section

open CategoryTheory AlgebraicGeometry
open ClassicalLanglands ClassicalLanglands.BunG
open ClassicalLanglands.Picard (TwoChartCover)

namespace HopfAlgebra.CellDatum

variable {H ι X Y : Type} [CommRing H] [HopfAlgebra ℂ H] [Algebra.FinitePresentation ℂ H]
  [AddCommGroup X] [AddCommGroup Y] {D : CellDatum ℂ H ι X Y}
  {Z : Over (Spec (CommRingCat.of ℂ))} [IsSmoothProjectiveCurve Z.hom] {C : TwoChartCover Z.hom}
  {κ : LinearMap.BilinForm ℂ (PointDerivation ℂ H)}
  {hκ : κ.lieInvariant (PointDerivation ℂ H)} {hκs : κ.IsSymm} {E : C.toTwoChartCurve.Disc}

/-- **A frame over the atlas from frames over the bundles glued by words.** -/
theorem exists_isGenerator {a : Bun Z ((Spec (.of H)).asOver (Spec (.of ℂ)))}
    (ha : Functor.IsSchematicAt Bun.toBase (@Smooth ⊓ @Surjective) a) {I : Type}
    (W : I → D.WordBundle C) (m : ∀ i, (W i).M.obj ⟶ a)
    (hm : Functor.IsDisjointCover fun i => (m i).base.left) {ℓ : ℕ} {N : D.VacuumModule hκ hκs ℓ}
    {ψ : Module.Dual ℂ N.V} {f : Γ(a.base.left, ⊤)} (hf : Scheme.IsRegularFunction f)
    (hfW : ∀ i, (m i).base.left.appTop f = (W i).function E N ψ)
    {c : FrameCocycle (Bun.toBase : Bun Z _ ⥤ _) a}
    (hc : ∀ (z) (g g' : z ⟶ a), g.base.left.appTop f =
      (show Γ(z.base.left, ⊤) from (c.unit g g').val) ^ ℓ * g'.base.left.appTop f)
    {L : StackModule (Bun.toBase : Bun Z _ ⥤ _)} (hL : L.IsLineBundle)
    (e : ∀ W : D.WordBundle C, Γ(L.obj W.M.obj, ⊤))
    (he : ∀ W, Scheme.Modules.IsGenerator _ (e W))
    (he' : ∀ (W W' : D.WordBundle C) (z : Bun Z _) [IsAffine z.base.left] (g : z ⟶ W.M.obj)
      (g' : z ⟶ W'.M.obj), ∃ u : Γ(z.base.left, ⊤)ˣ,
        StatementNotions.restrictSection L g (e W) =
          (show Γ((Bun.toBase.obj z).left, ⊤) from u.val) •
            StatementNotions.restrictSection L g' (e W') ∧
        g.base.left.appTop (W.function E N ψ) =
          u.val * g'.base.left.appTop (W'.function E N ψ)) :
    ∃ e₀ : Γ(L.obj a, ⊤), Scheme.Modules.IsGenerator _ e₀ ∧ ∀ (z) (g g' : z ⟶ a),
      StatementNotions.restrictSection L g e₀ =
        (c.unit g g' ^ ℓ).val • StatementNotions.restrictSection L g' e₀ := by
  obtain ⟨e₀, h, h'⟩ := FrameCocycle.exists_isGenerator_of_pieces ha m hm hf (c := c ^ ℓ)
    (c.mem_functions_pow_iff.2 fun g g' => hc _ g g') hL (fun i => he (W i))
    fun i j z hz g g' => by
      obtain ⟨u, hu, hu'⟩ := @he' (W i) (W j) z hz g g'
      rw [← hfW, ← hfW] at hu'
      exact ⟨u, hu, hu'⟩
  exact ⟨e₀, h, fun z g g' => by rw [h' g g', FrameCocycle.pow_unit_apply]⟩

end HopfAlgebra.CellDatum
