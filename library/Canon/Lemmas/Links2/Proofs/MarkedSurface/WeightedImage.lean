/-
The weighted curves of smooth laminations and the official integer laminations.
-/
import Canon.Lemmas.Links.Proofs.MarkedSurface.IntegerLamination.Isotopy
import Canon.Lemmas.Links2.Proofs.MarkedSurface.LaminationIsotopy

/-!
# Integer laminations as weighted sets of points

The integer laminations of the proofs consist of smooth curves with weights.  Officially an integer
lamination is a finitely supported function on the subsets of the surface, whose support is the set
of its curves.  Recording the points of the curves with their weights turns the first kind into the
second, and gives all official laminations whose curves are those of a smooth diagram.

## Main results

* `Published2.Links.MarkedSurface.isIntegerLamination_weightedImage`: the weighted sets of points of
  a lamination are an official lamination.
* `Published2.Links.MarkedSurface.exists_weightedImage_eq`: the official laminations obtained.
* `Published2.Links.MarkedSurface.weightedImage_eq_iff`: what the weighted sets determine.
-/

open Canon.MarkedSurface (CurveDiagram IntegerLamination)
open MarkedSurface (AmbientIsotopic IsIntegerLamination)

namespace Published2.Links.MarkedSurface

variable {S : Canon.MarkedSurface}

/-- The points of the curves of a lamination of the proofs, with their weights, are an official
integer lamination. -/
theorem isIntegerLamination_weightedImage (X : IntegerLamination S) :
    IsIntegerLamination (S.marked : Set S.carrier) X.weightedImage := by
  have hirr := isIrreducible_single X.isIrreducible
  exact X.isIntegerLamination_weightedImage fun i j hij h => X.not_isotopic i j hij
    (Published.Links.IntegerLamination.isIsotopic_of_ambientIsotopic rfl rfl (hirr i) (hirr j)
      (by rwa [X.single_image i, X.single_image j]))

/-- Every official integer lamination whose curves are those of a smooth diagram without crossings
is the weighted set of points of a lamination of the proofs on this diagram. -/
theorem exists_weightedImage_eq {μ : Set S.carrier →₀ ℕ}
    (hμ : IsIntegerLamination (S.marked : Set S.carrier) μ) {D : CurveDiagram S}
    (hD : D.IsCrossingless) (h : Set.range D.component = μ.support) :
    ∃ X : IntegerLamination S, X.toCurveDiagram = D ∧ X.weightedImage = μ := by
  classical
  have hmem : ∀ i, D.component i ∈ μ.support := fun i => by
    rw [← Finset.mem_coe, ← h]
    exact Set.mem_range_self i
  have hinj := CurveDiagram.component_injective_of_isCrossingless hD
  let X : IntegerLamination S :=
    { toCurveDiagram := D
      isIrreducible := ⟨hD, fun i => ((D.single i).isIrreducible_of_image rfl
        (fun a b s hs t ht e => ⟨Subsingleton.elim (α := Fin 1) a b, (hD i i s hs t ht e).2⟩)
        (by rw [D.single_image i]; exact (hμ.1 _ (hmem i)).1)).2 (0 : Fin 1)⟩
      weight := fun i => μ (D.component i)
      weight_pos := fun i => Nat.pos_of_ne_zero (Finsupp.mem_support_iff.1 (hmem i))
      not_isotopic := fun i j hij he => by
        have h1 := CurveDiagram.IsIsotopic.ambientIsotopic he
        rw [D.single_image i, D.single_image j] at h1
        exact (hμ.2 _ (hmem i) _ (hmem j) (hinj.ne hij)).2 h1 }
  refine ⟨X, rfl, Finsupp.ext fun C => ?_⟩
  by_cases hC : C ∈ μ.support
  · obtain ⟨i, rfl⟩ : C ∈ Set.range D.component := h ▸ hC
    exact X.weightedImage_component i
  · rw [Finsupp.notMem_support_iff.1 hC, ← Finsupp.notMem_support_iff, X.support_weightedImage]
    intro hC'
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hC'
    exact hC (hmem i)

/-- The weighted sets of points determine a lamination of the proofs up to the numbering and the
parameters of its curves. -/
theorem weightedImage_eq_iff {X Y : IntegerLamination S} :
    X.weightedImage = Y.weightedImage ↔ ∃ e : Fin X.numCurves ≃ Fin Y.numCurves,
      ∀ i, Y.component (e i) = X.component i ∧ Y.weight (e i) = X.weight i := by
  classical
  constructor
  · intro h
    have hsupp : ∀ {X Y : IntegerLamination S}, X.weightedImage = Y.weightedImage → ∀ i, ∃ j,
        Y.component j = X.component i := fun {X Y} h i => by
      have hi : X.component i ∈ X.weightedImage.support := by
        rw [X.support_weightedImage]
        exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
      rw [h, Y.support_weightedImage] at hi
      obtain ⟨j, -, hj⟩ := Finset.mem_image.1 hi
      exact ⟨j, hj⟩
    choose f hf using hsupp h
    choose g hg using hsupp h.symm
    refine ⟨⟨f, g, fun i => X.component_injective ((hg _).trans (hf i)),
      fun j => Y.component_injective ((hf _).trans (hg j))⟩, fun i => ⟨hf i, ?_⟩⟩
    rw [← X.weightedImage_component, h, ← hf i, Y.weightedImage_component]
    rfl
  · rintro ⟨e, he⟩
    rw [IntegerLamination.weightedImage, IntegerLamination.weightedImage, ← e.sum_comp]
    exact Finset.sum_congr rfl fun i _ => by rw [(he i).1, (he i).2]

end Published2.Links.MarkedSurface
