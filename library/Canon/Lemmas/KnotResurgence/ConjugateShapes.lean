/-
The Galois orbit of the shapes of a datum by the embeddings of the field of the shapes.
-/
import Canon.KnotResurgence.GaloisFamily
import Canon.Lemmas.Algebra.ComplexEmbedding
import Mathlib.SetTheory.Cardinal.Subfield

/-!
# The conjugates of the shapes

The Galois orbit of the shapes of a Neumann–Zagier datum is defined by the endomorphisms of the
field of complex numbers.  It consists of the images of the shapes under the embeddings in `ℂ` of
the field that they generate.

## Main results

* `NeumannZagierDatum.mem_galoisOrbit_iff_exists_embedding`
* `NeumannZagierDatum.existsUnique_conjugate`
-/

namespace NeumannZagierDatum

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {D : NeumannZagierDatum ι}

/-- **The conjugates of the shapes** are their images under the embeddings in `ℂ` of the field that
they generate. -/
theorem mem_galoisOrbit_iff_exists_embedding {z : ι → ℂ} :
    z ∈ D.galoisOrbit ↔ ∃ σ : Subfield.closure (Set.range D.z) →+* ℂ,
      ∀ t, z t = σ ⟨D.z t, Subfield.subset_closure (Set.mem_range_self t)⟩ := by
  refine ⟨fun ⟨σ, h⟩ => ⟨σ.comp (Subfield.subtype _), h⟩, fun ⟨σ, h⟩ => ?_⟩
  have : Countable (Subfield.closure (Set.range D.z)) := by
    rw [← Cardinal.mk_le_aleph0_iff]
    exact (Subfield.cardinalMk_closure_le_max _).trans
      (max_le (Cardinal.mk_le_aleph0_iff.2 inferInstance) le_rfl)
  obtain ⟨τ, hτ⟩ := Complex.exists_ringEquiv_apply_eq (Subfield.subtype _) σ
  exact ⟨τ.toRingHom, fun t => (h t).trans (hτ _).symm⟩

/-- **Each embedding of the field of the shapes gives one conjugate**: among the conjugates of the
datum exactly one has as shapes the images of the shapes under the embedding. -/
theorem existsUnique_conjugate (σ : Subfield.closure (Set.range D.z) →+* ℂ) :
    ∃! D' : NeumannZagierDatum ι, D' ∈ Set.range D.conjugate ∧
      ∀ t, D'.z t = σ ⟨D.z t, Subfield.subset_closure (Set.mem_range_self t)⟩ := by
  obtain ⟨τ, h⟩ := mem_galoisOrbit_iff_exists_embedding.2 ⟨σ, fun _ => rfl⟩
  refine ⟨D.conjugate τ, ⟨⟨τ, rfl⟩, fun t => (h t).symm⟩, ?_⟩
  rintro _ ⟨⟨τ', rfl⟩, h'⟩
  have e : (D.conjugate τ').z = (D.conjugate τ).z := funext fun t => (h' t).trans (h t)
  simp only [conjugate] at e ⊢
  simp only [e]

end NeumannZagierDatum
