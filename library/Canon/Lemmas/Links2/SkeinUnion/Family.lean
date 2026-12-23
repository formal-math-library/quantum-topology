/-
Unions of framed links in finitely many pieces, and multilinear maps out of skein modules.
-/
import Canon.Lemmas.Links2.LinearAlgebra.MultilinearLift
import Canon.Lemmas.Links2.SkeinUnion

/-!
# Unions of framed links in finitely many pieces

Let `j i : M i → N` be smooth injective orientation-preserving maps of oriented manifolds whose
images meet in boundary points only.  For framed links `L i` of `M i` the union of the sets
`j i '' L i` is a framed link of `N`, whose class satisfies the skein relations in each `L i`.

## Main results

* `Published2.SkeinUnion.liftFamily`: the multilinear map given by a function of one framed link in
  each of finitely many manifolds which satisfies the skein relations in each variable.
* `Published2.SkeinUnion.exists_bands_iUnion`: the union of the images is a framed link.
* `Published2.SkeinUnion.isSkeinFunction_iUnion`: its class satisfies the skein relations.
-/

open Set Function
open scoped Manifold ContDiff

noncomputable section

namespace Published2.SkeinUnion

open Skein

variable {κ : Type*} [Finite κ] {E : κ → Type*} [∀ i, NormedAddCommGroup (E i)]
  [∀ i, NormedSpace ℝ (E i)] {H : κ → Type*} [∀ i, TopologicalSpace (H i)]
  {I : ∀ i, ModelWithCorners ℝ (E i) (H i)} {M : κ → Type*} [∀ i, TopologicalSpace (M i)]
  [∀ i, ChartedSpace (H i) (M i)] [∀ i, IsManifold (I i) ∞ (M i)]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  [IsManifold I' ∞ N] {o : ∀ i, Manifold.Orientation (I i) (M i)} {o' : Manifold.Orientation I' N}
  {R : Type*} [CommRing R] {A : Rˣ} {P : Type*} [AddCommGroup P] [Module R P]

/-! ### Multilinear maps out of skein modules -/

private theorem exists_multilinearMap_mk (f : (∀ i, FramedLink (I i) (M i)) → P)
    (h : ∀ [DecidableEq κ] L i, IsSkeinFunction (o i) A fun K => f (update L i K)) :
    ∃ F : MultilinearMap R (fun i => SkeinModule (o i) R A) P,
      ∀ L, F (fun i => SkeinModule.mk (o i) R A (L i)) = f L :=
  exists_multilinearMap (fun i => SkeinModule.span_range_mk (o i) R A) f fun L i =>
    ⟨SkeinModule.lift (o i) R A _ (h L i).1 (h L i).2.1 (h L i).2.2, fun _ =>
      SkeinModule.lift_mk ..⟩

/-- The multilinear map out of finitely many skein modules whose value at the classes of framed
links `L i` is `f L`, for a function `f` which satisfies the skein relations in each variable. -/
def liftFamily (f : (∀ i, FramedLink (I i) (M i)) → P)
    (h : ∀ [DecidableEq κ] L i, IsSkeinFunction (o i) A fun K => f (update L i K)) :
    MultilinearMap R (fun i => SkeinModule (o i) R A) P :=
  (exists_multilinearMap_mk f h).choose

/-- The value of the multilinear map at the classes of framed links. -/
theorem liftFamily_mk (f : (∀ i, FramedLink (I i) (M i)) → P)
    (h : ∀ [DecidableEq κ] L i, IsSkeinFunction (o i) A fun K => f (update L i K))
    (L : ∀ i, FramedLink (I i) (M i)) :
    liftFamily f h (fun i => SkeinModule.mk (o i) R A (L i)) = f L :=
  (exists_multilinearMap_mk f h).choose_spec L

/-! ### Unions of images -/

variable [T2Space N] {j : ∀ i, M i → N}

/-- The images of framed links in some of the pieces form a framed link. -/
theorem exists_coe_eq_biUnion (hj : ∀ i, ContMDiff (I i) I' ∞ (j i))
    (hinj : ∀ i, Injective (j i)) (ho : ∀ i, (o i).Preserves o' (j i))
    (hd : ∀ i k, i ≠ k → ∀ x y, j i x = j k y → x ∈ (I i).boundary (M i))
    (L : ∀ i, FramedLink (I i) (M i)) (s : Set κ) :
    ∃ K : FramedLink I' N, (K : Set N) = ⋃ i ∈ s, j i '' (L i : Set (M i)) := by
  induction s, s.toFinite using Set.Finite.induction_on with
  | empty => exact ⟨∅, by simp⟩
  | @insert i s hi _ ih =>
    obtain ⟨K, hK⟩ := ih
    refine ⟨⟨_, exists_bands_image_union (hj i) (hinj i) (ho i) (K := K) ?_ (L i)⟩, ?_⟩
    · rw [hK, disjoint_iUnion₂_right]
      exact fun k hk => disjoint_range_image
        (fun x y h => hd k i (fun h => hi (h ▸ hk)) x y h) (L k)
    · rw [biUnion_insert]
      exact congrArg (j i '' (L i : Set (M i)) ∪ ·) hK

/-- The images of framed links in finitely many pieces are swept out by a family of bands. -/
theorem exists_bands_iUnion (hj : ∀ i, ContMDiff (I i) I' ∞ (j i)) (hinj : ∀ i, Injective (j i))
    (ho : ∀ i, (o i).Preserves o' (j i))
    (hd : ∀ i k, i ≠ k → ∀ x y, j i x = j k y → x ∈ (I i).boundary (M i))
    (L : ∀ i, FramedLink (I i) (M i)) :
    ∃ (n : ℕ) (b : Fin n → ℝ × ℝ → N), IsBandFamily I' b ∧
      ⋃ i, j i '' (L i : Set (M i)) = bandSet b := by
  obtain ⟨K, hK⟩ := exists_coe_eq_biUnion hj hinj ho hd L univ
  rw [← biUnion_univ, ← hK]
  exact K.exists_bands

/-- The class of the union of the images satisfies the skein relations in each variable. -/
theorem isSkeinFunction_iUnion (hj : ∀ i, ContMDiff (I i) I' ∞ (j i)) (hinj : ∀ i, Injective (j i))
    (ho : ∀ i, (o i).Preserves o' (j i))
    (hd : ∀ i k, i ≠ k → ∀ x y, j i x = j k y → x ∈ (I i).boundary (M i))
    {u : (∀ i, FramedLink (I i) (M i)) → FramedLink I' N}
    (hu : ∀ L, (u L : Set N) = ⋃ i, j i '' (L i : Set (M i))) [DecidableEq κ]
    (L : ∀ i, FramedLink (I i) (M i)) (i : κ) :
    IsSkeinFunction (o i) A fun K => SkeinModule.mk o' R A (u (update L i K)) := by
  obtain ⟨K, hK⟩ := exists_coe_eq_biUnion hj hinj ho hd L {i}ᶜ
  refine isSkeinFunction_union (K := K) (hj i) (hinj i) (ho i) ?_ fun K' => ?_
  · rw [hK, disjoint_iUnion₂_right]
    exact fun k hk => disjoint_range_image (fun x y h => hd k i hk x y h) (L k)
  · rw [hu, hK, ← biUnion_univ, ← union_compl_self {i}, biUnion_union, biUnion_singleton,
      update_self]
    exact congrArg _ (iUnion₂_congr fun k hk => by rw [update_of_ne hk])

end Published2.SkeinUnion
