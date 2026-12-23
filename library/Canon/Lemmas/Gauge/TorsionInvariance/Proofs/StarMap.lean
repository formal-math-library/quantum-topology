/-
Vertex maps between triangulations and the comparison of forms with cochains.
-/
import Canon.KnotResurgence.OneLoopTorsion.Proofs.Invariance.Tuples
import Canon.Lemmas.Gauge.ReidemeisterTorsion.CechFamilies

/-!
# De Rham cocycles of two triangulations

Let `φ` be a map of the vertices of a triangulation `T'` to those of a triangulation `T` of the
same manifold, such that the open star of each vertex `w` of `T'` lies in the open star of the
vertex `φ w` of `T`.  A family on the sets of vertices of `T` pulls back to one on the sets of
vertices of `T'`, with the signs of the permutations that sort the images, and this commutes with
the alternating sums.  So the cochain of `T` that corresponds to a closed form pulls back to a
cochain of `T'` that corresponds to it.

## Main definitions

* `Gauge.IsReidemeisterTorsion.vertexPullback`: the pullback of a family.

## Main results

* `Gauge.IsReidemeisterTorsion.cechSum_vertexPullback`: it commutes with the alternating sums.
* `Gauge.IsReidemeisterTorsion.IsDeRhamCocycle.vertexPullback`: the pullback of a de Rham cocycle.
-/

noncomputable section

namespace Gauge

open scoped Manifold ContDiff

open Set Finsupp TupleComplex SpineCalculus.Tuples

set_option maxSynthPendingDepth 3

namespace IsReidemeisterTorsion

section Algebra

variable {N N' : ℕ} {W : Type*} [AddCommGroup W] [Module ℝ W]

/-- The value of a family at a chain of tuples of vertices: at a tuple it is the value at the set
of its entries. -/
def tupleValue (θ : Finset (Fin N) → W) (k : ℕ) : Chain (Fin N) k →ₗ[ℤ] W :=
  Finsupp.linearCombination ℤ fun v => θ (Finset.univ.image v)

omit [Module ℝ W] in
/-- The value at a single tuple. -/
theorem tupleValue_single (θ : Finset (Fin N) → W) {k : ℕ} (v : Fin k → Fin N) :
    tupleValue θ k (single v 1) = θ (Finset.univ.image v) := by
  simp [tupleValue]

/-- The **pullback** of a family along a map `φ` of the vertices: at a set `s` on which `φ` is
injective it is the value at the image of `s`, with the sign of the permutation that sorts the
images of the vertices of `s`; at the other sets it vanishes. -/
def vertexPullback (φ : Fin N' → Fin N) (θ : Finset (Fin N) → W) (s : Finset (Fin N')) : W :=
  tupleValue θ s.card (sortChain s.card (single (φ ∘ s.orderEmbOfFin rfl) 1))

omit [Module ℝ W] in
/-- The pullback, with the number of vertices given. -/
theorem vertexPullback_eq (φ : Fin N' → Fin N) (θ : Finset (Fin N) → W) {s : Finset (Fin N')}
    {k : ℕ} (h : s.card = k) :
    vertexPullback φ θ s = tupleValue θ k (sortChain k (single (φ ∘ s.orderEmbOfFin h) 1)) := by
  subst h
  rfl

/-- The alternating sum at the set of the entries of an increasing tuple. -/
theorem cechSum_image (θ : Finset (Fin N) → W) {k : ℕ} {w : Fin (k + 1) → Fin N}
    (hw : StrictMono w) :
    cechSum θ (Finset.univ.image w) = tupleValue θ k (bdry (Fin N) k (single w 1)) := by
  rw [cechSum, Finset.sum_image hw.injective.injOn, bdry_single, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h1 : ((Finset.univ.image w).filter (· < w i)).card = i := by
    rw [Finset.filter_image, Finset.card_image_of_injective _ hw.injective]
    simp [hw.lt_iff_lt, Finset.filter_gt_eq_Iio]
  have h2 : (Finset.univ.image w).erase (w i) = Finset.univ.image (w ∘ i.succAbove) := by
    ext v
    simp only [Finset.mem_erase, Finset.mem_image, Finset.mem_univ, true_and, Function.comp_apply]
    constructor
    · rintro ⟨hne, j, rfl⟩
      obtain ⟨l, hl⟩ := Fin.exists_succAbove_eq (fun h : j = i => hne (congrArg w h))
      exact ⟨l, by rw [hl]⟩
    · rintro ⟨l, rfl⟩
      exact ⟨fun h => Fin.succAbove_ne i l (hw.injective h), _, rfl⟩
  rw [h1, h2, map_zsmul, tupleValue_single, ← Int.cast_smul_eq_zsmul ℝ]
  push_cast
  rfl

/-- **The pullback commutes with the alternating sums.** -/
theorem cechSum_vertexPullback (φ : Fin N' → Fin N) (θ : Finset (Fin N) → W)
    (s : Finset (Fin N')) :
    cechSum (vertexPullback φ θ) s = vertexPullback φ (cechSum θ) s := by
  obtain hs | ⟨k, hs⟩ : s.card = 0 ∨ ∃ k, s.card = k + 1 := by
    rcases s.card with _ | k
    · exact .inl rfl
    · exact .inr ⟨k, rfl⟩
  · obtain rfl := Finset.card_eq_zero.1 hs
    rw [vertexPullback_eq φ _ hs, sortChain_single_of_strictMono fun a => a.elim0,
      tupleValue_single]
    simp [cechSum]
  let S : Set (Chain (Fin N) (k + 1)) := {c | ∃ w, StrictMono w ∧ c = single w 1}
  have hsum : ∀ c ∈ Submodule.span ℤ S,
      tupleValue (cechSum θ) (k + 1) c = tupleValue θ k (bdry (Fin N) k c) := fun c hc => by
    induction hc using Submodule.span_induction with
    | mem c hc =>
      obtain ⟨w, hw, rfl⟩ := hc
      rw [tupleValue_single, cechSum_image θ hw]
    | zero => simp
    | add a b _ _ ha hb => simp only [map_add, ha, hb]
    | smul n a _ ha => simp only [map_smul, ha]
  have hmem : ∀ v : Fin (k + 1) → Fin N,
      sortChain (k + 1) (single v 1) ∈ Submodule.span ℤ S := fun v => by
    by_cases hv : Function.Injective v
    · rw [sortChain_single hv (Tuple.monotone_sort v)]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_,
        (Tuple.monotone_sort v).strictMono_of_injective (hv.comp (Equiv.injective _)), rfl⟩)
    · rw [sortChain_single_of_not_injective hv]
      exact Submodule.zero_mem _
  rw [vertexPullback_eq φ _ hs, hsum _ (hmem _), bdry_sortChain, bdry_single, map_sum, map_sum]
  have himg : Finset.univ.image (s.orderEmbOfFin hs) = s := by
    rw [← Finset.coe_inj, Finset.coe_image, Finset.coe_univ, Set.image_univ,
      Finset.range_orderEmbOfFin]
  conv_lhs => rw [← himg]
  rw [cechSum_image _ (s.orderEmbOfFin hs).strictMono, bdry_single, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_zsmul, map_zsmul, map_zsmul, tupleValue_single]
  have hcard : (Finset.univ.image (s.orderEmbOfFin hs ∘ i.succAbove)).card = k := by
    rw [Finset.card_image_of_injective _
      ((s.orderEmbOfFin hs).injective.comp Fin.succAbove_right_injective), Finset.card_fin]
  rw [vertexPullback_eq φ θ hcard]
  congr 5
  exact (Finset.orderEmbOfFin_unique hcard (fun j => Finset.mem_image_of_mem _ (Finset.mem_univ j))
    ((s.orderEmbOfFin hs).strictMono.comp (Fin.strictMono_succAbove i))).symm

/-- Where the vertex map is injective, the pullback is the value at the image, up to sign. -/
theorem vertexPullback_of_injOn {φ : Fin N' → Fin N} (θ : Finset (Fin N) → W)
    {s : Finset (Fin N')} (h : Set.InjOn φ s) :
    vertexPullback φ θ s =
      (((Equiv.Perm.sign (Tuple.sort (φ ∘ s.orderEmbOfFin rfl)) : ℤˣ) : ℤ) : ℝ) •
        θ (s.image φ) := by
  have hinj : Function.Injective (φ ∘ s.orderEmbOfFin rfl) := fun a b hab =>
    (s.orderEmbOfFin rfl).injective
      (h (s.orderEmbOfFin_mem rfl a) (s.orderEmbOfFin_mem rfl b) hab)
  rw [vertexPullback, sortChain_single hinj (Tuple.monotone_sort _), map_zsmul, tupleValue_single,
    Int.cast_smul_eq_zsmul]
  congr 2
  rw [← Finset.coe_inj, Finset.coe_image, Finset.coe_univ, Set.image_univ, Finset.coe_image,
    (Tuple.sort (φ ∘ s.orderEmbOfFin rfl)).surjective.range_comp, Set.range_comp,
    Finset.range_orderEmbOfFin]

omit [Module ℝ W] in
/-- Where the vertex map is not injective, the pullback vanishes. -/
theorem vertexPullback_of_not_injOn {φ : Fin N' → Fin N} (θ : Finset (Fin N) → W)
    {s : Finset (Fin N')} (h : ¬ Set.InjOn φ s) : vertexPullback φ θ s = 0 := by
  rw [vertexPullback, sortChain_single_of_not_injective, map_zero]
  refine fun hinj => h fun a ha b hb hab => ?_
  obtain ⟨i, rfl⟩ : a ∈ Set.range (s.orderEmbOfFin rfl) := by rwa [Finset.range_orderEmbOfFin]
  obtain ⟨j, rfl⟩ : b ∈ Set.range (s.orderEmbOfFin rfl) := by rwa [Finset.range_orderEmbOfFin]
  rw [hinj hab]

/-- The pullback of a family of functions, at a point. -/
theorem vertexPullback_apply {X : Type*} {W : X → Type*} [∀ x, AddCommGroup (W x)]
    [∀ x, Module ℝ (W x)] (φ : Fin N' → Fin N) (θ : Finset (Fin N) → ∀ x, W x)
    (s : Finset (Fin N')) (x : X) :
    vertexPullback φ θ s x = vertexPullback φ (fun t => θ t x) s := by
  by_cases h : Set.InjOn φ s
  · rw [vertexPullback_of_injOn θ h, vertexPullback_of_injOn _ h, Pi.smul_apply]
  · rw [vertexPullback_of_not_injOn θ h, vertexPullback_of_not_injOn _ h, Pi.zero_apply]

end Algebra

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] {G : Submonoid 𝔸} {r r' : ℕ}
  {A : Connection I M G} {T T' : TriangulationB M}
  {e : Finset (Fin T.numVertices) → Fin r → M → 𝔸}
  {e' : Finset (Fin T'.numVertices) → Fin r' → M → 𝔸}
  {φ : Fin T'.numVertices → Fin T.numVertices}

omit [ChartedSpace H M] [IsManifold I ∞ M] in
/-- The open star of a set of vertices lies in the open star of its image. -/
theorem openStarB_subset_image (hφ : ∀ w, openStarB T' {w} ⊆ openStarB T {φ w})
    (s : Finset (Fin T'.numVertices)) : openStarB T' s ⊆ openStarB T (s.image φ) := by
  induction s using Finset.induction_on with
  | empty => rw [Finset.image_empty, openStarB_empty, openStarB_empty]
  | insert w s _ ih =>
    rw [Finset.image_insert, openStarB_insert, openStarB_insert]
    exact Set.inter_subset_inter (hφ w) ih

/-- **Pullback of de Rham cocycles.**  Let the open star of each vertex `w` of `T'` lie in the open
star of the vertex `φ w` of `T`.  If the cochain `c` of `T` corresponds to the forms `η`, its
pullback, read in the frames of `T'`, corresponds to the pullback of `η`. -/
theorem IsDeRhamCocycle.vertexPullback (hφ : ∀ w, openStarB T' {w} ⊆ openStarB T {φ w})
    {p q : ℕ} {η : Finset (Fin T.numVertices) → (x : M) → TangentSpace I x [⋀^Fin p]→L[ℝ] 𝔸}
    {η' : Finset (Fin T'.numVertices) → (x : M) → TangentSpace I x [⋀^Fin p]→L[ℝ] 𝔸}
    {c : Finset (Fin T.numVertices) → Fin r → ℝ} {c' : Finset (Fin T'.numVertices) → Fin r' → ℝ}
    (h : IsDeRhamCocycle A T e p q η c)
    (hη : ∀ s ∈ faces T', s.card = q + 1 → ∀ x ∈ openStarB T' s,
      η' s x = IsReidemeisterTorsion.vertexPullback φ (fun t => η t x) s)
    (hc : ∀ s ∈ faces T', s.card = p + q + 1 → ∀ x ∈ openStarB T' s,
      ∑ j, c' s j • e' s j x =
        IsReidemeisterTorsion.vertexPullback φ (fun t => ∑ j, c t j • e t j x) s) :
    IsDeRhamCocycle A T' e' p q η' c' := by
  -- the image of a face on which the vertex map is injective
  have himg : ∀ {s : Finset (Fin T'.numVertices)} {n : ℕ}, s.card = n + 1 → Set.InjOn φ s →
      ∀ {x}, x ∈ openStarB T' s → s.image φ ∈ faces T ∧ (s.image φ).card = n + 1 ∧
        x ∈ openStarB T (s.image φ) := fun {s n} hs hinj {x} hx => by
    have hx' := openStarB_subset_image hφ s hx
    exact ⟨mem_faces_of_mem_openStarB ((Finset.card_pos.1 (by omega)).image φ) hx',
      by rw [Finset.card_image_of_injOn hinj, hs], hx'⟩
  induction p generalizing q with
  | zero =>
    intro s hs hcard x hx
    rw [hc s hs (by omega) x hx, hη s hs hcard x hx]
    by_cases hinj : Set.InjOn φ s
    · obtain ⟨h1, h2, h3⟩ := himg hcard hinj hx
      rw [vertexPullback_of_injOn _ hinj, vertexPullback_of_injOn _ hinj,
        ContinuousAlternatingMap.smul_apply, h _ h1 h2 x h3]
    · rw [vertexPullback_of_not_injOn _ hinj, vertexPullback_of_not_injOn _ hinj]
      rfl
  | succ p ih =>
    obtain ⟨θ, hθ, hrest⟩ := h
    refine ⟨IsReidemeisterTorsion.vertexPullback φ θ, fun s hs hcard x hx => ?_,
      ih hrest (fun s _ _ x _ => ?_) fun s hs hcard => hc s hs (by omega)⟩
    · rw [hη s hs hcard x hx]
      by_cases hinj : Set.InjOn φ s
      · obtain ⟨h1, h2, h3⟩ := himg hcard hinj hx
        obtain ⟨k1, k2, k3⟩ := hθ _ h1 h2 x h3
        rw [vertexPullback_of_injOn _ hinj, vertexPullback_of_injOn _ hinj]
        refine ⟨?_, fun v => Submodule.smul_mem _ _ (k2 v), ?_⟩
        · rw [Manifold.formInChart_smul]
          exact k1.const_smul
            (((Equiv.Perm.sign (Tuple.sort (φ ∘ s.orderEmbOfFin rfl)) : ℤˣ) : ℤ) : ℝ)
        · rw [A.covariantExtDeriv_smul_apply, k3]
      · rw [vertexPullback_of_not_injOn _ hinj, vertexPullback_of_not_injOn _ hinj]
        refine ⟨?_, fun v => ?_, ?_⟩
        · rw [Manifold.formInChart_zero]
          exact contDiffWithinAt_const
        · simp
        · have h0 := A.covariantExtDeriv_smul_apply (0 : ℝ)
            (0 : (x : M) → TangentSpace I x [⋀^Fin p]→L[ℝ] 𝔸) x
          rwa [zero_smul, zero_smul] at h0
    · exact (congrFun (cechSum_vertexPullback φ θ s) x).trans (vertexPullback_apply φ _ s x)

end IsReidemeisterTorsion

end Gauge

end
