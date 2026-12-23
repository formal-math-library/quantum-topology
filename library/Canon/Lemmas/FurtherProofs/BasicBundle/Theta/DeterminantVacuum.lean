/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherProofs.BasicBundle.Descent.Sections
import Canon.Lemmas.FurtherProofs.BasicBundle.Determinants.Frames
import Canon.Lemmas.FurtherProofs.BasicBundle.Theta.DifferentialMatrix
import Canon.Lemmas.FurtherProofs.BasicBundle.Theta.ThetaVacuum
import Canon.Lemmas.FurtherProofs.BasicBundle.Theta.WordResolution

/-!
# Theta vacua and determinant bundles

A representation `V` of a simple group, twisted by a line bundle `L` without cohomology on a curve,
has a determinant of cohomology on every family of bundles. Over the bundles that are glued by words
in root elements it has frames, and these frames change from one word to another as the values of
one vacuum vector do: the vacuum whose value at a word is the determinant of the two-term complex
that computes the cohomology of the twisted bundle.

## Main result

* `HopfAlgebra.CellDatum.exists_theta`: the vacuum and the frames.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry HopfAlgebra ClassicalLanglands StatementNotions
open BasicBundle.Theta
open ClassicalLanglands.Picard (TwoChartCover)

attribute [local instance 100] LieRing.ofAssociativeRing

namespace HopfAlgebra.CellDatum

variable {H ι X Y : Type} [CommRing H] [HopfAlgebra ℂ H] [Algebra.FinitePresentation ℂ H]
  [AddCommGroup X] [AddCommGroup Y] {D : CellDatum ℂ H ι X Y}
  {Z : Over (Spec (CommRingCat.of ℂ))} [IsSmoothProjectiveCurve Z.hom] {C : TwoChartCover Z.hom}
  {κ : LinearMap.BilinForm ℂ (PointDerivation ℂ H)}
  {hκ : κ.lieInvariant (PointDerivation ℂ H)} {hκs : κ.IsSymm}

/-- **The theta vacuum of a representation** is `1` at the vacuum vector. The frames `e` of its
determinant bundle over the bundles glued by words change as the values of the vacuum `ψ`. -/
theorem exists_theta [LieAlgebra.IsSimple ℂ (PointDerivation ℂ H)] (E : C.toTwoChartCurve.Disc)
    {L : Z.left.Modules} (hL : Scheme.Modules.IsLocallyFreeOfRank 1 L) {l : Γ(L, C.U₁)}
    (hl : Scheme.Modules.IsGenerator L l)
    (hLC : ∀ s : Γ(L, C.U₀ ⊓ C.U₁), ∃! c : Γ(L, C.U₀) × Γ(L, C.U₁),
      L.res inf_le_left c.1 + L.res inf_le_right c.2 = s)
    {m : ℕ} (V : FDComod ℂ H) (hV : V.traceForm = m • κ) (N : D.VacuumModule hκ hκs m) :
    ∃ ψ ∈ N.vacua E, ψ N.v₀ = 1 ∧ ∃ e : ∀ W : D.WordBundle C,
        Γ((Bun.detCohomologyModule V L).obj W.M.obj, ⊤),
      (∀ W, Scheme.Modules.IsGenerator _ (e W)) ∧
      ∀ (W W' : D.WordBundle C) (z : Bun Z _) [IsAffine z.base.left] (g : z ⟶ W.M.obj)
        (g' : z ⟶ W'.M.obj), ∃ u : Γ(z.base.left, ⊤)ˣ,
          restrictSection _ g (e W) =
            (show Γ((Bun.toBase.obj z).left, ⊤) from u.val) • restrictSection _ g' (e W') ∧
          g.base.left.appTop (W.function E N ψ) =
            u.val * g'.base.left.appTop (W'.function E N ψ) := by
  obtain ⟨n, b, hb⟩ := D.exists_basis_raises V
  obtain ⟨τ, hτ, htr⟩ := PointDerivation.exists_matrix V b
  have hN := isCompl_firstChartSections hl hLC
  obtain ⟨q, hq⟩ := exists_regularParts E hN
  obtain ⟨ψ, hψ, hψ₀, h⟩ := N.exists_theta E τ (trace_eq_zero_of_isSimple τ)
    (fun x y => by simp [htr, hV, mul_comm]) (fun i => by simpa [hτ] using hb i) fun a m => by
      obtain ⟨c, hc, h⟩ := hq m
      rw [← h, ← map_mul]
      exact regularPart_exp_of_mem E hN hq (i₀_mul_mem_firstChartSections a hc)
  simp only [hτ] at h
  choose p w hw hp hwt hd using fun W : D.WordBundle C => h W.R W.w
  choose ρ hρ using fun W : D.WordBundle C =>
    W.exists_resolution E hL hl hN V b hq (hw W) (hp W) (hwt W) (hd W)
  obtain ⟨e, he, he'⟩ := Bun.exists_frames_detCohomologyModule V hL.isVectorBundle
    (fun W : D.WordBundle C => W.M.obj) (fun W => isAffineOpen_top (Spec (.of W.R))) ρ
  refine ⟨ψ, hψ, hψ₀, e, he, fun W W' z _ g g' => ?_⟩
  obtain ⟨t, ht, ht'⟩ := he' W W' z g g'
  rw [hρ, hρ] at ht'
  exact ⟨t, by simpa only [StackModule.restrictSection_eq_pullbackSec] using ht, ht'⟩

end HopfAlgebra.CellDatum
