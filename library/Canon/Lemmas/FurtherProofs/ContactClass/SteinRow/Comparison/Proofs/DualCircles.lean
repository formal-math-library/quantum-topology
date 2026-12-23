/-
The circles of a disc family and the lower circles cross the loops over the tunnels.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.SteinRow.Comparison.Proofs.DiscFamily
import Canon.Lemmas.FurtherProofs.ContactClass.SurfacePage.DualFamily

/-!
# Circles dual to the loops over the tunnels

The loops over the tunnels cross the lower circles and the circles of a disc family in their middles
only.  There these circles are lines in the strips.

## Main results

* `FurtherProofs.ContactClass.BookFrame.IsDiscFamily.isDualFamily_lower`: the lower circles.
* `FurtherProofs.ContactClass.BookFrame.IsDiscFamily.isDualFamily_upper`: the disc family.
-/

open Set Filter Function Topology FloerAnalysis FloerAnalysis.Surgery HeegaardFloer
open scoped Manifold

noncomputable section

namespace FurtherProofs.ContactClass.BookFrame

variable {X : BasedThreeManifold} {K : Knot.Link (𝓡 3) X.carrier 1} {ρ : X.carrier → ℂ}
  {S : BindingSurgery X K ρ} {B : BookFrame S} {F : WindingFrame B.Surface (B.number + 1)}
  {V : Fin (B.number + 1) → Circle → B.Surface} {T : Fin B.number → ℝ × ℝ → B.Surface}
  {h x : Fin B.number → ℝ} {g : Fin B.number → ℝ → B.Surface}

/-- **The lower circles** are dual to the loops. -/
theorem IsDiscFamily.isDualFamily_lower (hV : IsDiscFamily F V T h x)
    (hg : ∀ k, ∀ u ∈ Icc (0 : ℝ) 1, ∀ i, g k u ∈ range (F.lower i) ↔ i = k.castSucc ∧ u = 1 / 2) :
    IsDualFamily g T Fin.castSucc (fun _ => 2) F.lower where
  isSmoothEmbedding := F.lower_isSmoothEmbedding
  disjoint := F.lower_disjoint
  isPreconnected_compl := F.lower_isPreconnected
  injective := Fin.castSucc_injective _
  mem_iff i k u hu := hg k u hu i
  eventually_mem_iff k := (hV.strip_lower_iff k).mono fun p hp => by
    rw [hp]
    ring_nf

/-- **The circles of the disc family** are dual to the loops. -/
theorem IsDiscFamily.isDualFamily_upper (hV : IsDiscFamily F V T h x)
    (hg : ∀ k, ∀ u ∈ Icc (0 : ℝ) 1, ∀ i, g k u ∈ range (V i) ↔ i = k.castSucc ∧ u = 1 / 2) :
    IsDualFamily g T Fin.castSucc 0 V where
  isSmoothEmbedding := hV.isSmoothEmbedding
  disjoint := hV.disjoint
  isPreconnected_compl := hV.isPreconnected
  injective := Fin.castSucc_injective _
  mem_iff i k u hu := hg k u hu i
  eventually_mem_iff k := (hV.strip_iff k).mono fun p hp => by
    rw [hp, Pi.zero_apply, zero_mul]

end FurtherProofs.ContactClass.BookFrame
