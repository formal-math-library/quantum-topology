/-
Integrals over sets which are covered by parametrised pieces.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Moduli.CommonParts

/-!
# Integrals through parametrised pieces

A set without any structure, such as a moduli space, is covered by countably many parametrised
pieces, and a density on each piece gives an integral over the set.  If the densities of two
families of pieces change by the determinant of the change of parameters, the integrals agree.

## Main definitions

* `FurtherProofs.InstantonKnot.IsPieces S V K φ`: families of pieces.

## Main results

* `FurtherProofs.InstantonKnot.IsPieces.tsum_integral_eq`
-/

open MeasureTheory Set Filter Topology

namespace FurtherProofs.InstantonKnot

/-- Countably many parametrised pieces which cover the set `S` once: `φ n` is injective on the open
set `V n` of `ℝᵏ`, and each point of `S` has exactly one parameter in the measurable parts `K n`. -/
structure IsPieces {k : ℕ} {X : Type*} (S : Set X) (V K : ℕ → Set (EuclideanSpace ℝ (Fin k)))
    (φ : ℕ → EuclideanSpace ℝ (Fin k) → X) : Prop where
  isOpen (n : ℕ) : IsOpen (V n)
  subset (n : ℕ) : K n ⊆ V n
  measurableSet (n : ℕ) : MeasurableSet (K n)
  injOn (n : ℕ) : InjOn (φ n) (V n)
  mapsTo (n : ℕ) : MapsTo (φ n) (V n) S
  existsUnique : ∀ B ∈ S, ∃! p : ℕ × EuclideanSpace ℝ (Fin k), p.2 ∈ K p.1 ∧ φ p.1 p.2 = B

namespace IsPieces

variable {k : ℕ} {X : Type*} {S : Set X} {V K V' K' : ℕ → Set (EuclideanSpace ℝ (Fin k))}
  {φ φ' : ℕ → EuclideanSpace ℝ (Fin k) → X}

/-- Each part is the disjoint union of the parameters of the points in the parts of another family
of pieces. -/
private theorem iUnion_common (h : IsPieces S V K φ) (h' : IsPieces S V' K' φ') (n : ℕ) :
    ⋃ m, commonPart (K n) (K' m) (φ n) (φ' m) = K n ∧
      Pairwise fun m m' => Disjoint (commonPart (K n) (K' m) (φ n) (φ' m))
        (commonPart (K n) (K' m') (φ n) (φ' m')) := by
  refine ⟨subset_antisymm (iUnion_subset fun m s hs => hs.1) fun s hs => ?_, fun m m' hm => ?_⟩
  · obtain ⟨p, hp, -⟩ := h'.existsUnique (φ n s) (h.mapsTo n (h.subset n hs))
    exact mem_iUnion.2 ⟨p.1, hs, p.2, hp.1, hp.2.symm⟩
  · refine Set.disjoint_left.2 ?_
    rintro s ⟨hs, t, ht, hst⟩ ⟨-, t', ht', hst'⟩
    have h1 := (h'.existsUnique (φ n s) (h.mapsTo n (h.subset n hs))).unique
      (y₁ := (m, t)) (y₂ := (m', t')) ⟨ht, hst.symm⟩ ⟨ht', hst'.symm⟩
    exact hm (Prod.ext_iff.1 h1).1

/-- **An integral through pieces does not depend on the pieces.**  Functions which separate the
points of `S` are continuously differentiable along the pieces, and their derivatives along the
second family vanish together in no direction.  Where a point has parameters `s` and `s'` in the two
families, and the derivatives at `s` are those at `s'` after a linear map, the densities differ by
the absolute value of its determinant.  Then the integral of the first densities exists when that of
the second does, and they agree. -/
theorem tsum_integral_eq {ι : Type*} {e : ι → X → ℝ} (h : IsPieces S V K φ)
    (h' : IsPieces S V' K' φ') (he : ∀ x ∈ S, ∀ y ∈ S, (∀ i, e i x = e i y) → x = y)
    (hφ : ∀ n i, ContDiffOn ℝ 1 (fun s => e i (φ n s)) (V n))
    (hφ' : ∀ n i, ContDiffOn ℝ 1 (fun s => e i (φ' n s)) (V' n))
    (h0 : ∀ n, ∀ s ∈ V' n, ∀ c, (∀ i, fderiv ℝ (fun s => e i (φ' n s)) s c = 0) → c = 0)
    {g g' : ℕ → EuclideanSpace ℝ (Fin k) → ℝ}
    (hg : ∀ n m, ∀ s ∈ K n, ∀ s' ∈ K' m, φ n s = φ' m s' →
      ∀ L : EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin k),
        (∀ i, fderiv ℝ (fun s => e i (φ n s)) s = (fderiv ℝ (fun s => e i (φ' m s)) s').comp L) →
          g n s = |L.det| * g' m s')
    (hi' : ∀ n, IntegrableOn (g' n) (K' n)) (hs' : Summable fun n => ∫ s in K' n, |g' n s|) :
    (∀ n, IntegrableOn (g n) (K n)) ∧ (Summable fun n => ∫ s in K n, |g n s|) ∧
      ∑' n, ∫ s in K n, g n s = ∑' n, ∫ s in K' n, g' n s := by
  have h1 (n m : ℕ) := integral_common_eq (e := e) (fun s hs t ht =>
    he _ (h.mapsTo n hs) _ (h'.mapsTo m ht)) (h.isOpen n) (h'.isOpen m) (h.subset n) (h'.subset m)
      (h.measurableSet n) (h'.measurableSet m) (h.injOn n) (h'.injOn m) (hφ n) (hφ' m) (h0 m)
        (hi' m) (hg n m)
  have h2 (m : ℕ) (f : EuclideanSpace ℝ (Fin k) → ℝ) (hf : IntegrableOn f (K' m)) :
      HasSum (fun n => ∫ s in commonPart (K' m) (K n) (φ' m) (φ n), f s) (∫ s in K' m, f s) := by
    have h3 := h'.iUnion_common h m
    have h4 := hasSum_integral_iUnion (f := f) (fun n => (h1 n m).2.1) h3.2 (by rwa [h3.1])
    rwa [h3.1] at h4
  have h3 : Summable fun p : ℕ × ℕ =>
      ∫ s in commonPart (K p.1) (K' p.2) (φ p.1) (φ' p.2), |g p.1 s| := by
    have h4 (m : ℕ) := h2 m _ (hi' m).abs
    have h5 : Summable fun p : ℕ × ℕ =>
        ∫ s in commonPart (K' p.1) (K p.2) (φ' p.1) (φ p.2), |g' p.1 s| :=
      (summable_prod_of_nonneg fun p => integral_nonneg fun s => abs_nonneg (g' p.1 s)).2
        ⟨fun m => (h4 m).summable, hs'.congr fun m => (h4 m).tsum_eq.symm⟩
    exact h5.prod_symm.congr fun p => (h1 p.1 p.2).2.2.2.1.symm
  have h4 (n : ℕ) : IntegrableOn (g n) (K n) := by
    rw [← (h.iUnion_common h' n).1]
    exact integrableOn_iUnion_of_summable_integral_norm (fun m => (h1 n m).2.2.1) (h3.prod_factor n)
  have h5 (n : ℕ) (f : EuclideanSpace ℝ (Fin k) → ℝ) (hf : IntegrableOn f (K n)) :
      HasSum (fun m => ∫ s in commonPart (K n) (K' m) (φ n) (φ' m), f s) (∫ s in K n, f s) := by
    have h3 := h.iUnion_common h' n
    have h4 := hasSum_integral_iUnion (f := f) (fun m => (h1 n m).1) h3.2 (by rwa [h3.1])
    rwa [h3.1] at h4
  have h6 : Summable fun p : ℕ × ℕ =>
      ∫ s in commonPart (K p.1) (K' p.2) (φ p.1) (φ' p.2), g p.1 s :=
    h3.of_norm_bounded fun p => norm_integral_le_integral_norm (g p.1)
  refine ⟨h4, h3.prod.congr fun n => (h5 n _ (h4 n).abs).tsum_eq, ?_⟩
  calc ∑' n, ∫ s in K n, g n s
      = ∑' n, ∑' m, ∫ s in commonPart (K n) (K' m) (φ n) (φ' m), g n s :=
        tsum_congr fun n => (h5 n _ (h4 n)).tsum_eq.symm
    _ = ∑' m, ∑' n, ∫ s in commonPart (K n) (K' m) (φ n) (φ' m), g n s :=
        (h6.tsum_comm (f := fun n m => ∫ s in commonPart (K n) (K' m) (φ n) (φ' m), g n s)).symm
    _ = ∑' m, ∫ s in K' m, g' m s := tsum_congr fun m =>
        (tsum_congr fun n => (h1 n m).2.2.2.2).trans (h2 m _ (hi' m)).tsum_eq

end IsPieces

end FurtherProofs.InstantonKnot
