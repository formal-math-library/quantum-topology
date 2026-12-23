/-
Four-manifolds which are unions of cylinders.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Count.Cobordism

/-!
# Unions of cylinders

A four-manifold may be the union of the cylinders over some data of monopole Floer theory.  The
perturbations of the slices act on it with weights which depend on the time.

## Main definitions

* `FurtherProofs.MonopoleKnot.SpincBundle.Cobordism.IsCylinder W c`: unions of cylinders `c i`.
* `FurtherProofs.MonopoleKnot.SpincBundle.Cobordism.IsCylinder.neck`: the cylinders as necks.
* `FurtherProofs.MonopoleKnot.SpincBundle.Cobordism.IsCylinder.term`: their perturbations.
-/

open scoped Manifold ContDiff
open Set Manifold Function

noncomputable section

namespace FurtherProofs.MonopoleKnot.SpincBundle.Cobordism

open InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {T : MetricFrame I M 4} {S : SpincBundle T} {ι : Type}
  {N : ι → SliceDatum}

/-- The four-manifold is the union of the cylinders `c i` over the data `N i`, whose halves are the
ends. -/
structure IsCylinder (W : S.Cobordism N N) (c : ∀ i, OpenPartialHomeomorph (ℝ × (N i).Slice) M) :
    Prop where
  source_eq (i : ι) : (c i).source = univ
  isIdentification_plus (i : ι) : (N i).spinc.plus.IsIdentification S.plus (c i)
  isIdentification_minus (i : ι) : (N i).spinc.minus.IsIdentification S.minus (c i)
  disjoint : Pairwise (onFun Disjoint fun i => (c i).target)
  iUnion_target : ⋃ i, (c i).target = univ
  exists_shift : ∃ r, ∀ i p, (p.1 < 0 → W.map (.inl i) p = c i (p.1 - r, p.2)) ∧
    (0 < p.1 → W.map (.inr i) p = c i (p.1 + r, p.2))

namespace IsCylinder

variable {W : S.Cobordism N N} {c : ∀ i, OpenPartialHomeomorph (ℝ × (N i).Slice) M}
  (h : W.IsCylinder c)

/-- The cylinders are necks. -/
def neck (i : ι) : S.Neck where
  datum := N i
  times := univ
  map := c i
  source_map := (h.source_eq i).trans univ_prod_univ.symm
  isIdentification_plus := h.isIdentification_plus i
  isIdentification_minus := h.isIdentification_minus i

include h in
/-- Closed parts of the cylinders are closed. -/
theorem isClosed_image (i : ι) {C : Set (ℝ × (N i).Slice)} (hC : IsClosed C) :
    IsClosed (c i '' C) := by
  have h1 : (c i).target = (⋃ j ∈ {j | j ≠ i}, (c j).target)ᶜ := by
    ext x
    refine ⟨fun hx hx' => ?_, fun hx => ?_⟩
    · obtain ⟨j, hj, hx'⟩ := mem_iUnion₂.1 hx'
      exact disjoint_left.1 (h.disjoint hj) hx' hx
    · obtain ⟨j, hj⟩ := mem_iUnion.1 (h.iUnion_target.ge (mem_univ x))
      by_contra hxi
      exact hx (mem_biUnion (fun hji : j = i => hxi (hji ▸ hj)) hj)
  have h2 : IsClosed (c i).target := by
    rw [h1]
    exact (isOpen_biUnion fun j _ => (c j).open_target).isClosed_compl
  have h3 : c i '' C = (c i).target ∩ (c i).symm ⁻¹' C := by
    ext x
    refine ⟨?_, fun hx => ⟨_, hx.2, (c i).right_inv hx.1⟩⟩
    rintro ⟨p, hp, rfl⟩
    have hp' : p ∈ (c i).source := h.source_eq i ▸ mem_univ p
    exact ⟨(c i).map_source hp', by rwa [mem_preimage, (c i).left_inv hp']⟩
  rw [h3]
  exact (c i).continuousOn_symm.preimage_isClosed_of_isClosed h2 hC

/-- The perturbation of a cylinder with a weight. -/
def term (i : ι) {w : ℝ → ℝ} (hw : ContDiff ℝ ∞ w) : S.NeckTerm where
  toNeck := h.neck i
  weight := w
  contDiff_weight := hw
  tsupport_weight_subset := subset_univ _
  isClosed_image := h.isClosed_image i ((isClosed_tsupport w).prod isClosed_univ)

end IsCylinder

end FurtherProofs.MonopoleKnot.SpincBundle.Cobordism
