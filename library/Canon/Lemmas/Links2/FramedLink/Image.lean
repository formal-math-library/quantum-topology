/-
Images of framed links under maps that are local diffeomorphisms away from the boundary.
-/
import Canon.Lemmas.Skein.OpensRestrict
import Canon.Lemmas.Skein.Stack
import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
# Images of framed links

A framed link lies in the interior of its manifold, and its bands can be chosen with all values
in the interior.  So an injective map that is a local diffeomorphism at the interior points, such
as the inclusion of a piece in a glued manifold, carries framed links to framed links.

## Main results

* `Published2.exists_bands_interior`: bands with all values in the interior.
* `Published2.exists_bands_image`: the image of a framed link is swept out by bands.
* `Published2.exists_bands_union_image`: so is the union of two disjoint images.
-/

open Set Function Skein
open scoped Manifold ContDiff

namespace Published2

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace H M']

/-- A framed link is swept out by bands all of whose values are interior points. -/
theorem exists_bands_interior [IsManifold I ∞ M] (L : FramedLink I M) :
    ∃ (n : ℕ) (b : Fin n → ℝ × ℝ → M), IsBandFamily I b ∧ (L : Set M) = bandSet b ∧
      ∀ i p, I.IsInteriorPoint (b i p) := by
  obtain ⟨n, b, hb, hL⟩ := L.exists_bands
  let U : TopologicalSpace.Opens M :=
    ⟨I.interior M, ModelWithCorners.isOpen_interior (n := ∞) (by simp)⟩
  obtain ⟨b', hb', h⟩ := hb.exists_opens (U := U) hb.2.2.2.2
  refine ⟨n, fun i p => (b' i p).1, hb'.subtype_val, ?_, fun i p => (b' i p).2⟩
  rw [bandSet_comp Subtype.val b']
  exact hL.trans (image_val_bandSet (U := (U : Set M)) h).symm

/-- An injective map that is a local diffeomorphism at the interior points carries a framed link
onto a set that is swept out by bands. -/
theorem exists_bands_image [IsManifold I ∞ M] [IsManifold J ∞ N] (L : FramedLink I M) {f : M → N}
    (hinj : Injective f) (hf : ∀ x, I.IsInteriorPoint x → IsLocalDiffeomorphAt I J ∞ f x) :
    ∃ (n : ℕ) (b : Fin n → ℝ × ℝ → N), IsBandFamily J b ∧ f '' (L : Set M) = bandSet b := by
  obtain ⟨n, b, hb, hL, hint⟩ := exists_bands_interior L
  refine ⟨n, fun i p => f (b i p), ⟨fun i p => (hf _ (hint i p)).contMDiffAt.comp p (hb.1 i p),
    fun i s t => congrArg f (hb.2.1 i s t), fun i s t ht => ?_,
    fun i j s t s' t' ht ht' h => hb.2.2.2.1 i j s t s' t' ht ht' (hinj h),
    fun i s t _ => ((hf _ (hint i _)).isInteriorPoint_iff (by simp)).1 (hint i _)⟩, ?_⟩
  · change Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) J (f ∘ b i) (s, t))
    rw [mfderiv_comp _ ((hf _ (hint i _)).mdifferentiableAt (by simp))
      ((hb.1 i).mdifferentiableAt (by simp))]
    exact ((hf _ (hint i _)).mfderivToContinuousLinearEquiv (by simp)).injective.comp
      (hb.2.2.1 i s t ht)
  · rw [hL, ← bandSet_comp]

/-- Two injective maps that are local diffeomorphisms at the interior points and carry two framed
links to disjoint sets: the union of these sets is swept out by bands. -/
theorem exists_bands_union_image [IsManifold I ∞ M] [IsManifold I ∞ M'] [IsManifold J ∞ N]
    (L : FramedLink I M) (L' : FramedLink I M') {f : M → N} {f' : M' → N} (hinj : Injective f)
    (hf : ∀ x, I.IsInteriorPoint x → IsLocalDiffeomorphAt I J ∞ f x) (hinj' : Injective f')
    (hf' : ∀ x, I.IsInteriorPoint x → IsLocalDiffeomorphAt I J ∞ f' x)
    (hd : Disjoint (f '' (L : Set M)) (f' '' (L' : Set M'))) :
    ∃ (n : ℕ) (b : Fin n → ℝ × ℝ → N), IsBandFamily J b ∧
      f '' (L : Set M) ∪ f' '' (L' : Set M') = bandSet b := by
  obtain ⟨n, b, hb, hL⟩ := exists_bands_image L hinj hf
  obtain ⟨n', b', hb', hL'⟩ := exists_bands_image L' hinj' hf'
  exact ⟨n + n', Fin.append b b', hb.append hb' (by rwa [← hL, ← hL']),
    by rw [hL, hL', bandSet_append]⟩

end Published2
