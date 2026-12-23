/-
Functions on a common part of two manifolds.
-/
import Canon.Lemmas.Manifold.LocalDiffeomorphSymm
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Functions on a common part of two manifolds

An open part of a manifold can be an open part of a second manifold, too.  Near a compact subset of
it a function on the first manifold is one on the second manifold.

## Main result

* `FurtherProofs.SkeinTriangle.exists_contMDiff_of_isLocalDiffeomorph`
-/

open Manifold Set Topology
open scoped ContDiff Manifold

noncomputable section

namespace FurtherProofs.SkeinTriangle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {Z : Type*} [TopologicalSpace Z] [ChartedSpace H Z] [Nonempty Z]
  {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] {H₁ : Type*} [TopologicalSpace H₁]
  {I₁ : ModelWithCorners ℝ E₁ H₁} {Y : Type*} [TopologicalSpace Y] [ChartedSpace H₁ Y]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] {H' : Type*}
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {Y' : Type*} [TopologicalSpace Y']
  [ChartedSpace H' Y'] [IsManifold I' ∞ Y'] [T2Space Y'] [SigmaCompactSpace Y']

/-- **A function on a common part** of the manifolds `Y` and `Y'` is carried from `Y` to `Y'`.  Far
out in the common part it becomes the constant `a`. -/
theorem exists_contMDiff_of_isLocalDiffeomorph {Ψ : Z → Y} {Ψ' : Z → Y'}
    (hΨ : IsLocalDiffeomorph I I₁ ∞ Ψ) (hΨi : Function.Injective Ψ)
    (hΨ' : IsLocalDiffeomorph I I' ∞ Ψ') (hΨi' : Function.Injective Ψ') {O : Set Z} (hO : IsOpen O)
    {P : Set Y} (hP : IsCompact P) (hPO : P ⊆ Ψ '' O) {f : Y → ℝ} (hf : ContMDiff I₁ 𝓘(ℝ, ℝ) ∞ f)
    (a : ℝ) :
    ∃ (κ : OpenPartialHomeomorph Y Y') (g : Y' → ℝ), ContMDiff I' 𝓘(ℝ, ℝ) ∞ g ∧ P ⊆ κ.source ∧
      κ.source ⊆ Ψ '' O ∧ (∀ x, Ψ x ∈ κ.source → κ (Ψ x) = Ψ' x) ∧
      (∀ y ∈ κ.source, g (κ y) = f y) ∧ ∀ x, g (Ψ' x) ∈ uIcc a (f (Ψ x)) := by
  have hop := hΨ.isLocalHomeomorph.isOpenEmbedding_of_injective hΨi
  have hop' := hΨ'.isLocalHomeomorph.isOpenEmbedding_of_injective hΨi'
  let e := hop.toOpenPartialHomeomorph Ψ
  let e' := hop'.toOpenPartialHomeomorph Ψ'
  have he (x : Z) : e.symm (Ψ x) = x := e.left_inv (mem_univ x)
  have he' (x : Z) : e'.symm (Ψ' x) = x := e'.left_inv (mem_univ x)
  have hPO' : Ψ ⁻¹' P ⊆ O := fun x hx => by
    obtain ⟨x', hx', h⟩ := hPO hx
    exact hΨi h ▸ hx'
  have hK : IsCompact (Ψ' '' (Ψ ⁻¹' P)) := ((hop.isInducing.isCompact_preimage_iff
    (hPO.trans (image_subset_range _ _))).2 hP).image hop'.continuous
  have : LocallyCompactSpace Y' := Manifold.locallyCompact_of_finiteDimensional I'
  obtain ⟨L, hL, hKL, hLO⟩ := exists_compact_between hK (hop'.isOpenMap _ hO) (image_mono hPO')
  obtain ⟨χ, h1, h0, hχ⟩ := exists_contMDiffMap_one_nhds_of_subset_interior I' (n := ⊤)
    hK.isClosed hKL
  let W : Set Z := O ∩ Ψ' ⁻¹' interior {y | χ y = 1}
  have hW : IsOpen W := hO.inter (isOpen_interior.preimage hop'.continuous)
  let g (y : Y') : ℝ := a + χ y * (f (Ψ (e'.symm y)) - a)
  have hg (x : Z) : g (Ψ' x) = a + χ (Ψ' x) * (f (Ψ x) - a) := by simp only [g, he']
  have hs : ((e.restrOpen W hW).symm.trans e').source = Ψ '' W := by
    have h2 : ((e.restrOpen W hW).symm.trans e').source = range Ψ ∩ e.symm ⁻¹' W := by
      simp [e, e']
    rw [h2]
    ext y
    constructor
    · rintro ⟨⟨x, rfl⟩, hx⟩
      exact ⟨x, by rwa [mem_preimage, he] at hx, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨⟨x, rfl⟩, by rwa [mem_preimage, he]⟩
  refine ⟨(e.restrOpen W hW).symm.trans e', g, fun y => ?_, ?_, ?_, fun x _ => ?_, ?_, fun x => ?_⟩
  · by_cases hy : y ∈ L
    · obtain ⟨x, -, rfl⟩ := hLO hy
      have h2 : ContMDiffAt I' I ∞ e'.symm (Ψ' x) :=
        (contMDiffOn_symm_of_isLocalDiffeomorphAt (j := e') fun x _ => hΨ' x).contMDiffAt
          (e'.open_target.mem_nhds (e'.map_source (mem_univ x)))
      have h3 : ContMDiffAt I' 𝓘(ℝ, ℝ) ∞ (fun y => f (Ψ (e'.symm y))) (Ψ' x) :=
        hf.contMDiffAt.comp _ (hΨ.contMDiff.contMDiffAt.comp _ h2)
      exact contMDiffAt_const.add (χ.contMDiff.contMDiffAt.mul (h3.sub contMDiffAt_const))
    · refine (contMDiffAt_const (c := a)).congr_of_eventuallyEq ?_
      filter_upwards [hL.isClosed.isOpen_compl.mem_nhds hy] with y hy
      simp [g, h0 y hy]
  · rw [hs]
    intro y hy
    obtain ⟨x, hx, rfl⟩ := hPO hy
    refine ⟨x, ⟨hx, ?_⟩, rfl⟩
    exact mem_interior_iff_mem_nhds.2 (h1.filter_mono (nhds_le_nhdsSet (mem_image_of_mem Ψ' hy)))
  · exact hs.le.trans (image_mono inter_subset_left)
  · exact congrArg Ψ' (he x)
  · rintro _ hy
    obtain ⟨x, hx, rfl⟩ := hs.le hy
    have h2 : Ψ' x ∈ {y | χ y = 1} := interior_subset hx.2
    show g (Ψ' (e.symm (Ψ x))) = _
    rw [he, hg, show χ (Ψ' x) = 1 from h2, one_mul, add_sub_cancel]
  · rw [hg, ← segment_eq_uIcc]
    exact ⟨1 - χ (Ψ' x), χ (Ψ' x), sub_nonneg.2 (hχ _).2, (hχ _).1, sub_add_cancel _ _, by
      simp only [smul_eq_mul]
      ring⟩

end FurtherProofs.SkeinTriangle
