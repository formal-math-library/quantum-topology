/-
The self-linking number along a transverse isotopy.
-/
import Canon.Knot.Transverse
import Canon.Knot.SelfLinking
import Canon.Lemmas.Knot.ContactPushoff
import Canon.Lemmas.Knot.FamilyThrough

/-!
# The self-linking number along a transverse isotopy

Along a smooth family of transverse links the push-offs along the contact section form an isotopy
of framed links, so the linking numbers of a link with its push-off stay what they are.

## Main results

* `Knot.Link.TransverselyIsotopic.isTransverseSelfLinkingNumber`: a self-linking number of the
  end of a transverse isotopy is one of its beginning.
* `Knot.Link.TransverselyIsotopic.equivalent`: transversely isotopic links are equivalent.
-/

open scoped Manifold ContDiff

namespace Knot.Link

variable {n : ℕ} {L L' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}

/-- Transversely isotopic links are equivalent as oriented links. -/
theorem TransverselyIsotopic.equivalent (h : L.TransverselyIsotopic L') : L.Equivalent L' := by
  obtain ⟨σ, F, hF, h0, h1, -⟩ := h
  exact ⟨σ, F, hF, h0, h1⟩

/-- A self-linking number of the end of a transverse isotopy is one of its beginning. -/
theorem TransverselyIsotopic.isTransverseSelfLinkingNumber (h : L.TransverselyIsotopic L')
    (hL : L.IsTransverse) {z : ℤ} (hz : L'.IsTransverseSelfLinkingNumber z) :
    L.IsTransverseSelfLinkingNumber z := by
  obtain ⟨σ, F, hF, h0, rfl, hP⟩ := h
  have hiso : (hP 0).contactFramed.IsotopicB (hP 1).contactFramed :=
    ⟨fun u => (hP u).contactFramed, fun i => contMDiff_prod_iff_contDiff.1 (hF i),
      fun i => contDiff_contactSection.comp (contMDiff_prod_iff_contDiff.1 (hF i)), rfl, rfl⟩
  obtain ⟨ε₁, hε₁, h1⟩ := hiso.exists_pos_forall_linkingIntegral_pushoff_eq
  obtain ⟨k, ε₂, hε₂, h2⟩ := (hP 0).exists_contactLinking
  obtain ⟨k', ε₃, hε₃, h3⟩ := (hP 1).exists_contactLinking
  obtain ⟨ε₄, hε₄, h4⟩ := (isTransverseSelfLinkingNumber_iff hz.1).1 hz
  refine (isTransverseSelfLinkingNumber_iff hL).2
    ⟨min (min ε₁ ε₂) (min ε₃ ε₄), by positivity, fun ε hε hle => ?_⟩
  simp only [le_min_iff] at hle
  obtain ⟨⟨l1, l2⟩, l3, l4⟩ := hle
  rw [← h4 ε hε l4]
  refine (Fintype.sum_equiv σ _ _ fun i => Fintype.sum_equiv σ _ _ fun j => ?_).symm
  have e0 : (F 0).contactLinking ε i j = L.contactLinking ε (σ i) (σ j) := by rw [h0]; rfl
  rw [← e0]
  by_cases hij : i = j
  · subst hij
    exact congrArg (fun x => round (x / (4 * Real.pi))) (h1 ε hε l1 i).symm
  · rw [h3 ε hε l3, h2 ε hε l2, if_neg hij, if_neg hij,
      IsotopicB.linkingNumber_eq ⟨F, hF, rfl, rfl⟩ i j]

end Knot.Link
