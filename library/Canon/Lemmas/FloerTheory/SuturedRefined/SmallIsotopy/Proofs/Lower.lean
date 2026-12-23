/-
Small isotopies of the lower circles keep the Spin^c structures of crossings.
-/
import Canon.Lemmas.FloerTheory.SuturedRefined.SmallIsotopy.Proofs.ReversedClass
import Canon.Lemmas.FloerTheory.SuturedRefined.SmallIsotopy.Upper

/-!
# Small isotopies of the lower circles

The lower circles of a diagram are the upper circles of the reversed one, and reversal carries
the structures of generators along.  So small isotopies of the lower circles keep them as those
of the upper circles do.

## Main results

* `FarFloer.Sutured.exists_nhds_isGeneratorSpinc_lower`: the neighbourhoods.
-/

open scoped Manifold ContDiff Topology
open Set Function Sutured

noncomputable section

namespace FarFloer.Sutured

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o o' : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} {γ' : SuturedManifold o'}

/-- If classes of crossings depend on the curves alone, so they do for the reversal. -/
theorem hasClassAt_congr_reversal (hγ : γ.IsReversal γ')
    (hfield : ∀ {A B : BalancedDiagram γ}, A.SameCurves B → ∀ {P : Set M} {s : γ.Spinc},
      A.HasClassAt P s → B.HasClassAt P s)
    {A B : BalancedDiagram γ'} (h : A.SameCurves B) {P : Set M} {t : γ'.Spinc}
    (ht : A.HasClassAt P t) : B.HasClassAt P t := by
  obtain ⟨x, p, hp, hP, hxt⟩ := ht
  obtain ⟨y, q, hq, hQ, hys⟩ := hfield
    (A := A.reversal hγ.symm) (B := B.reversal hγ.symm) ⟨h.range_inclusion, h.upper, h.lower⟩
    ⟨⟨x.1, x.2.2, x.2.1⟩, p, hp, hP, isGeneratorSpinc_reversal hγ.symm (x := x) rfl hxt⟩
  refine ⟨⟨y.1, y.2.2, y.2.1⟩, q, hq, hQ, ?_⟩
  have h' := isGeneratorSpinc_of_reversal hγ.symm (D := B) (x := ⟨y.1, y.2.2, y.2.1⟩)
    (x' := y) rfl hys
  rwa [spincReversal_spincReversal] at h'

/-- **Small isotopies of the lower circles.**  The crossings `p` have neighbourhoods `W` so that
for every diagram `E` with the surface and upper circles of `D` and the lower circles moved by an
isotopy of compact support, a generator of `E` made of moved points whose tracks stay in `W` has
the structure of `p`, provided classes of crossings depend on surface and circles alone. -/
theorem exists_nhds_isGeneratorSpinc_lower (D : BalancedDiagram γ)
    (hfield : ∀ {A B : BalancedDiagram γ}, A.SameCurves B → ∀ {P : Set M} {s : γ.Spinc},
      A.HasClassAt P s → B.HasClassAt P s)
    (p : Fin D.size → D.Surface) :
    ∃ W : Fin D.size → Set D.Surface, (∀ k, W k ∈ 𝓝 (p k)) ∧
      ∀ (x : D.Generator), SymmetricProductSpace.mk p = (x : D.SymProduct) →
      ∀ ⦃L : Set D.Surface⦄, IsCompact L →
      ∀ (Φ : FloerAnalysis.Isotopy.AmbientIsotopy 𝓘(ℝ, ℂ) Lᶜ) (E : BalancedDiagram γ),
        range E.inclusion = range D.inclusion →
        E.inclusion '' Manifold3.circleSet E.upper =
          D.inclusion '' Manifold3.circleSet D.upper →
        E.inclusion '' Manifold3.circleSet E.lower =
          D.inclusion '' (Φ.map 1 '' Manifold3.circleSet D.lower) →
      ∀ (h : E.size = D.size) (x' : E.Generator) (p' : Fin E.size → E.Surface),
        SymmetricProductSpace.mk p' = (x' : E.SymProduct) →
        (∀ k, ∃ z, E.inclusion (p' k) = D.inclusion (Φ.map 1 z) ∧
          ∀ σ ∈ Icc (0 : ℝ) 1, Φ.map σ z ∈ W (Fin.cast h k)) →
        ∀ s, D.IsGeneratorSpinc x s → E.IsGeneratorSpinc x' s := by
  have hγ := γ.isReversal_reversed
  obtain ⟨W, hW, hkey⟩ := exists_nhds_isGeneratorSpinc_upper (D.reversal hγ)
    (fun h => hasClassAt_congr_reversal hγ hfield h) p
  refine ⟨W, hW, fun x hx L hL Φ E hr hu hl h x' p' hp' hnear s hs => ?_⟩
  have h1 := hkey ⟨x.1, x.2.2, x.2.1⟩ hx hL Φ (E.reversal hγ) hr hu hl h ⟨x'.1, x'.2.2, x'.2.1⟩
    p' hp' hnear _ (isGeneratorSpinc_reversal hγ (x := x) rfl hs)
  have h2 := isGeneratorSpinc_of_reversal hγ (x := x') rfl h1
  rwa [spincReversal_spincReversal] at h2

end FarFloer.Sutured

end
