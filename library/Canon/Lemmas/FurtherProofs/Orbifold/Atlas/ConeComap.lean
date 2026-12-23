/-
Local equations of singular surfaces along submersions.
-/
import Canon.Lemmas.Manifold.EquationSystem.Pull
import Canon.Lemmas.FurtherProofs.Orbifold.Atlas.PrescribedMetric

/-!
# Local equations along submersions

Local equations of a submanifold of codimension two are pulled back along submersions.  So a link in
a 3-manifold gives the local equations of its product with the line.

## Main definition

* `FurtherProofs.Orbifold.ConeStructure.comap`: the local equations of the preimage.

## Main results

* `FurtherProofs.Orbifold.ConeStructure.isConformalAt_of_mem_agreeSet`: where two submanifolds
  have the same equations, all of them agree.
* `FurtherProofs.Orbifold.ConeStructure.stillSet_eq`: equations which do not depend on the time.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter Manifold

noncomputable section

namespace FurtherProofs.Orbifold.ConeStructure

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {K : Type*} [TopologicalSpace K]
  {J : ModelWithCorners ℝ F K} {M : Type*} [TopologicalSpace M] [ChartedSpace K M]
  {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F'] {K' : Type*} [TopologicalSpace K']
  {J' : ModelWithCorners ℝ F' K'} {M' : Type*} [TopologicalSpace M'] [ChartedSpace K' M']
  {C C' C'' : ConeStructure J M} {x : M}

/-- The local equations of the preimage under a submersion. -/
def comap (C : ConeStructure J M) {φ : M' → M} (hφ : ContMDiff J' J ∞ φ)
    (hs : ∀ x, Surjective (mfderiv J' J φ x)) : ConeStructure J' M' where
  zeros := φ ⁻¹' C.zeros
  Index := C.Index
  source k := φ ⁻¹' C.source k
  equation k := C.equation k ∘ φ
  isEquationSystem := C.isEquationSystem.comp_of_surjective hφ hs
  exists_mem_source x := C.exists_mem_source (φ x)

/-- **Where two submanifolds have the same equations**, all of them agree. -/
theorem isConformalAt_of_mem_agreeSet (h : x ∈ C.agreeSet C') {k : C.Index} {l : C'.Index}
    (hk : x ∈ C.source k) (hl : x ∈ C'.source l) :
    IsConformalAt J (C'.equation l) (C.equation k) x := by
  obtain ⟨k', l', hk', hl', h⟩ := h
  exact (C'.isEquationSystem.isConformalAt hl hl').trans
    (h.trans (C.isEquationSystem.isConformalAt hk' hk))

theorem agreeSet_self : C.agreeSet C = univ := eq_univ_of_forall fun x => by
  obtain ⟨k, hk⟩ := C.exists_mem_source x
  exact ⟨k, k, hk, hk, .refl _ x⟩

theorem agreeSet_comm : C.agreeSet C' = C'.agreeSet C :=
  ext fun _ => ⟨fun ⟨k, l, hk, hl, h⟩ => ⟨l, k, hl, hk, h.symm⟩,
    fun ⟨k, l, hk, hl, h⟩ => ⟨l, k, hl, hk, h.symm⟩⟩

theorem mem_agreeSet_trans (h : x ∈ C.agreeSet C') (h' : x ∈ C'.agreeSet C'') :
    x ∈ C.agreeSet C'' := by
  obtain ⟨k, l, hk, hl, h⟩ := h
  obtain ⟨m, hm⟩ := C''.exists_mem_source x
  exact ⟨k, m, hk, hm, (isConformalAt_of_mem_agreeSet h' hl hm).trans h⟩

/-- Where two submanifolds have the same equations they have the same points. -/
theorem mem_zeros_iff_of_mem_agreeSet (h : x ∈ C.agreeSet C') : x ∈ C.zeros ↔ x ∈ C'.zeros := by
  obtain ⟨k, l, hk, hl, a, -, h0, h⟩ := h
  rw [← C.isEquationSystem.eq_zero_iff hk, ← C'.isEquationSystem.eq_zero_iff hl]
  rcases h with h | h <;> rw [h.self_of_nhds] <;> simp [h0]

/-- **Equations which do not depend on the time** are those of a product with the line. -/
theorem stillSet_eq {D : ConeStructure (𝓘(ℝ, ℝ).prod J) (ℝ × M)}
    (hs : ∀ p : ℝ × M, Surjective (mfderiv (𝓘(ℝ, ℝ).prod J) J Prod.snd p)) :
    C.stillSet D = (C.comap contMDiff_snd hs).agreeSet D :=
  rfl

end FurtherProofs.Orbifold.ConeStructure
