import Canon.Lemmas.FurtherProofs.SeidelSmith.GradedImages
import Canon.Lemmas.FurtherProofs.SeidelSmith.Hamiltonian.ExactIsotopy
import Canon.Lemmas.FurtherProofs.SeidelSmith.Hamiltonian.FlowPath
import Canon.Lemmas.FurtherProofs.SeidelSmith.Hamiltonian.Relation

/-!
# Isotopies of exact Lagrangian submanifolds

Two compact exact Lagrangian submanifolds of one regular fibre are isotopic through such
submanifolds if and only if a Hamiltonian isotopy carries the one to the other.  So this is an
equivalence relation.

## Main definitions and results

* `FurtherTheory.SymplecticKhovanov.AreExactIsotopic`
* `FurtherTheory.SymplecticKhovanov.IsExactPath.member`: each member of a path is an exact
  Lagrangian submanifold.
* `FurtherTheory.SymplecticKhovanov.AreExactIsotopic.trans`
-/

open Set Function EmbeddedKahler SeidelSmith
open scoped ContDiff

namespace FurtherTheory.SymplecticKhovanov

section Path

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {d : ℕ} {F : ℝ → Set E}
  {A : Set E} {f : ℝ → E → E}

/-- The Liouville form is exact on a submanifold that starts a path of exact Lagrangians. -/
theorem IsExactPath.exists_primitive (hf : IsExactPath d F A f) : ∃ k : E → ℝ, ContDiff ℝ ∞ k ∧
    ∀ y ∈ A, ∀ v ∈ tangent A y, fderiv ℝ k y v = liouvilleForm y v := by
  obtain ⟨k, hk, h⟩ := hf.exact
  refine ⟨k 0, hk.comp (contDiff_prodMk_right 0), fun y hy v hv => ?_⟩
  have h1 := fderiv_apply_eq_of_eqOn (g := id) (differentiable_of_uncurry hf.contDiff 0 y)
    differentiableAt_id (fun z hz => hf.zero z hz) hy hv
  rw [← h 0 (left_mem_Icc.2 zero_le_one) y hy v hv, hf.zero y hy, h1, fderiv_id]
  rfl

variable [FiniteDimensional ℂ E]

/-- The maps of a path of exact Lagrangians have smooth left inverses. -/
theorem IsExactPath.exists_leftInverse (hf : IsExactPath d F A f) {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) :
    ∃ ρ : E → E, ContDiff ℝ ∞ ρ ∧ ∀ y ∈ A, ρ (f r y) = y := by
  have : FiniteDimensional ℝ E := FiniteDimensional.complexToReal E
  obtain ⟨ρ, hρ, h⟩ := SeidelSmith.exists_leftInverse hf.isCompact hf.isSubmanifold
    (isClosed_Icc (a := (0 : ℝ)) (b := 1)) hf.contDiff hf.injOn fun s hs y hy v hv h => by
      refine hf.injective_fderiv s hs y hy v (Submodule.subset_span hv) ?_
      rwa [← fderiv_section (hf.contDiff.differentiable (by simp) (s, y)) v] at h
  exact ⟨fun z => ρ (r, z), hρ.comp (contDiff_prodMk_right r), h r hr⟩

/-- **The members of a path of exact Lagrangians are exact Lagrangians.** -/
theorem IsExactPath.member (hf : IsExactPath d F A f) {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) :
    IsExactPath d (fun _ => F r) (f r '' A) fun _ => id := by
  obtain ⟨k, hk, h⟩ := hf.exact
  obtain ⟨ρ, hρ, hρf⟩ := hf.exists_leftInverse hr
  have hfr : ContDiff ℝ ∞ (f r) := hf.contDiff.comp (contDiff_prodMk_right r)
  have hkr : ContDiff ℝ ∞ (k r) := hk.comp (contDiff_prodMk_right r)
  obtain ⟨hS, hT⟩ := isSubmanifold_image hf.isCompact hf.isSubmanifold hfr (hf.injOn r hr)
    (hf.injective_fderiv r hr)
  refine ⟨hf.isCompact.image hfr.continuous, hS, contDiff_snd, fun _ _ => rfl,
    fun _ _ => (hf.mapsTo r hr).image_subset, fun _ _ => injOn_id _, fun _ _ y _ v _ hv => ?_,
    fun _ z => k r (ρ z), (hkr.comp hρ).comp contDiff_snd, ?_⟩
  · simpa using hv
  · rintro s - _ ⟨y, hy, rfl⟩ w hw
    rw [hT y hy] at hw
    obtain ⟨v, hv, rfl⟩ := hw
    have h1 : fderiv ℝ (fun z => k r (ρ z)) (f r y) = _ :=
      fderiv_comp (f r y) (hkr.differentiable (by simp) _) (hρ.differentiable (by simp) _)
    rw [h1, hρf y hy, fderiv_id, ContinuousLinearMap.comp_apply]
    change liouvilleForm (f r y) (fderiv ℝ (f r) y v) =
      fderiv ℝ (k r) y (fderiv ℝ ρ (f r y) (fderiv ℝ (f r) y v))
    rw [fderiv_leftInverse hfr hρ hρf hy hv, h r hr y hy v hv]

/-- A path of exact Lagrangians starts with one. -/
theorem IsExactPath.start (hf : IsExactPath d F A f) :
    IsExactPath d (fun _ => F 0) A fun _ => id := by
  have h := hf.member (left_mem_Icc.2 zero_le_one)
  rwa [image_congr hf.zero, image_id'] at h

end Path

/-- A path of exact Lagrangian submanifolds of `Y` leads from `L` to `L'`. -/
def AreExactIsotopic {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (d : ℕ)
    (Y L L' : Set E) : Prop :=
  ∃ f, IsExactPath d (fun _ => Y) L f ∧ f 1 '' L = L'

namespace AreExactIsotopic

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] {d : ℕ}
  {Y L L' L'' : Set E}

/-- The end is an exact Lagrangian submanifold. -/
theorem right (h : AreExactIsotopic d Y L L') : IsExactPath d (fun _ => Y) L' fun _ => id := by
  obtain ⟨f, hf, rfl⟩ := h
  exact hf.member (right_mem_Icc.2 zero_le_one)

theorem right_subset (h : AreExactIsotopic d Y L L') : L' ⊆ Y :=
  h.right.mapsTo 0 (left_mem_Icc.2 zero_le_one)

/-- In a symplectic submanifold of twice the dimension the end is a Lagrangian. -/
theorem isCompactExactLagrangian (h : AreExactIsotopic d Y L L') (hY : IsSymplecticSubmanifold Y)
    (hd : ∀ y ∈ Y, Module.finrank ℝ (tangent Y y) = 2 * d) : IsCompactExactLagrangian Y L' := by
  have hf := h.right
  obtain ⟨k, hk, hθ⟩ := hf.exists_primitive
  refine ⟨hY, h.right_subset, hf.isCompact, ⟨d, hf.isSubmanifold, fun y hy =>
    hd y (h.right_subset hy)⟩, fun y hy v hv w hw => ?_, k, hk, hθ⟩
  have h1 := symplecticForm_eq_zero_of_exact hf.isSubmanifold contDiff_id hk
    (fun y hy v hv => by simpa using (hθ y hy v hv).symm) hy hv hw
  simpa using h1

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W] {G : E → W}
  (hY : IsRegularFibre G Y)
include hY

/-- Isotopies of exact Lagrangians are Hamiltonian. -/
theorem areHamiltonianIsotopic (h : AreExactIsotopic d Y L L') : AreHamiltonianIsotopic Y L L' := by
  obtain ⟨f, hf, rfl⟩ := h
  exact hY.areHamiltonianIsotopic_of_isExactPath hf

/-- **Isotopies of exact Lagrangians can be composed.** -/
theorem trans (h : AreExactIsotopic d Y L L') (h' : AreExactIsotopic d Y L' L'') :
    AreExactIsotopic d Y L L'' := by
  obtain ⟨f, hf, -⟩ := id h
  obtain ⟨k, hk, hθ⟩ := hf.exists_primitive
  exact hY.exists_isExactPath hf.isCompact hf.isSubmanifold hk hθ
    ((h.areHamiltonianIsotopic hY).trans (h'.areHamiltonianIsotopic hY))

/-- Isotopies of exact Lagrangians can be reversed. -/
theorem symm (h : AreExactIsotopic d Y L L') : AreExactIsotopic d Y L' L := by
  have hf := h.right
  obtain ⟨k, hk, hθ⟩ := hf.exists_primitive
  exact hY.exists_isExactPath hf.isCompact hf.isSubmanifold hk hθ (h.areHamiltonianIsotopic hY).symm

end AreExactIsotopic

end FurtherTheory.SymplecticKhovanov
