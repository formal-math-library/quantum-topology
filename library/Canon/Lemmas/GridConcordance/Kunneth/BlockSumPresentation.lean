/-
Connected sums of knots of the 3-sphere are presented by block sums of grid diagrams.
-/
import Canon.Lemmas.Grid.PresentationExists
import Canon.Lemmas.Grid.Torsion.BlockNormalForm
import Canon.Lemmas.Grid.Torsion.BlockSumKnot
import Canon.Lemmas.GridConcordance.Symmetry.Presentation
import Canon.Lemmas.Knot.SphereConnectedSum.Basic

/-!
# Connected sums presented by block sums

A connected sum of two knots of the 3-sphere is presented by the block sum of any presentations of
the two knots in the normal forms of the block sum, and such presentations exist.

## Main results

* `GridConcordance.presents_blockSum_of_isSphereConnectedSum`: the block sum of any two normalised
  presentations presents every connected sum of the two knots.
* `GridConcordance.exists_blockSum_presents`: every connected sum is presented by such a block sum.
* `GridConcordance.exists_swapMarks_blockSum_presents`: the same for the normal forms with `O`s in
  the corners.
-/

open scoped Manifold

namespace GridConcordance

open Grid Grid.Diagram

variable {K K₁ K₂ : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}

/-- **A block sum presents every connected sum**: if diagrams in the two normal forms of the block
sum present the knots `K₁` and `K₂` of the 3-sphere, their block sum presents every connected sum
of `K₁` and `K₂`. -/
theorem presents_blockSum_of_isSphereConnectedSum {o k : ℕ} {G₁ : Diagram (o + 1)}
    {G₂ : Diagram (k + 1)} (hb₁ : G₁.IsBlockLeft) (hb₂ : G₂.IsBlockRight) (h₁ : G₁.Presents K₁)
    (h₂ : G₂.Presents K₂) (hK : Knot.IsSphereConnectedSum K₁ K₂ K) :
    (blockSum G₁ hb₂).Presents K := by
  obtain ⟨start₁, hs₁⟩ := presents_iff_exists_presentsAt.1 h₁
  obtain ⟨start₂, hs₂⟩ := presents_iff_exists_presentsAt.1 h₂
  have he₁ : start₁ = ![start₁ 0] := funext fun i => by rw [Subsingleton.elim i 0]; rfl
  have he₂ : start₂ = ![start₂ 0] := funext fun i => by rw [Subsingleton.elim i 0]; rfl
  rw [he₁] at hs₁
  rw [he₂] at hs₂
  obtain ⟨k₁, hk₁⟩ := K₁.exists_isotopic_toSphere
  obtain ⟨k₂, hk₂⟩ := K₂.exists_isotopic_toSphere
  obtain ⟨S, c, hS, hG⟩ :=
    PresentsAt.exists_isConnectedSum_blockSum hb₁ hb₂ (hs₁.of_isotopic hk₁) (hs₂.of_isotopic hk₂)
  exact hG.presents.of_isotopic
    ((hS.toSphere.congr hk₁.symm hk₂.symm (Knot.Link.IsotopicB.refl _)).isotopic hK)

/-- **Every connected sum is presented by a block sum**: a connected sum of two knots of the
3-sphere has a grid presentation which is the block sum of grid presentations of the two knots in
the normal forms of the block sum. -/
theorem exists_blockSum_presents (hK : Knot.IsSphereConnectedSum K₁ K₂ K) :
    ∃ (o k : ℕ) (G₁ : Diagram (o + 1)) (G₂ : Diagram (k + 1)) (hb₂ : G₂.IsBlockRight),
      G₁.IsBlockLeft ∧ G₁.Presents K₁ ∧ G₂.Presents K₂ ∧ (blockSum G₁ hb₂).Presents K := by
  obtain ⟨n, G, -, hG⟩ := exists_presents_of_smooth le_rfl K₁
  obtain ⟨start, hs⟩ := presents_iff_exists_presentsAt.1 hG
  rw [show start = ![start 0] from funext fun i => by rw [Subsingleton.elim i 0]; rfl] at hs
  obtain ⟨o, G₁, c₁, hb₁, hG₁⟩ := hs.exists_isBlockLeft
  obtain ⟨n', G', -, hG'⟩ := exists_presents_of_smooth le_rfl K₂
  obtain ⟨start', hs'⟩ := presents_iff_exists_presentsAt.1 hG'
  rw [show start' = ![start' 0] from funext fun i => by rw [Subsingleton.elim i 0]; rfl] at hs'
  obtain ⟨G₂, c₂, hb₂, hG₂⟩ := hs'.exists_isBlockRight
  exact ⟨o, n', G₁, G₂, hb₂, hb₁, hG₁.presents, hG₂.presents,
    presents_blockSum_of_isSphereConnectedSum hb₁ hb₂ hG₁.presents hG₂.presents hK⟩

/-- **Every connected sum is presented by a block sum with `O`s in the corners**: a connected sum
of two knots of the 3-sphere is presented by the exchanged block sum of presentations of the two
knots whose exchanged diagrams are in the normal forms of the block sum. -/
theorem exists_swapMarks_blockSum_presents (hK : Knot.IsSphereConnectedSum K₁ K₂ K) :
    ∃ (o k : ℕ) (G₁ : Diagram (o + 1)) (G₂ : Diagram (k + 1))
      (hb₂ : (swapMarks G₂).IsBlockRight),
      (swapMarks G₁).IsBlockLeft ∧ G₁.Presents K₁ ∧ G₂.Presents K₂ ∧
        (swapMarks (blockSum (swapMarks G₁) hb₂)).Presents K := by
  obtain ⟨k₁, k₂, k', i₁, i₂, i, hs⟩ := hK
  have hK' : Knot.IsSphereConnectedSum K₁.reverse K₂.reverse K.reverse :=
    ⟨k₁.reverse, k₂.reverse, k'.reverse, i₁.reverse, i₂.reverse, i.reverse, hs.reverse⟩
  obtain ⟨o, k, G₁, G₂, hb₂, hb₁, h₁, h₂, h⟩ := exists_blockSum_presents hK'
  refine ⟨o, k, swapMarks G₁, swapMarks G₂, hb₂, hb₁, by simpa using presents_swapMarks h₁,
    by simpa using presents_swapMarks h₂, ?_⟩
  have h' := presents_swapMarks h
  rwa [Knot.Link.reverse_reverse] at h'

end GridConcordance
