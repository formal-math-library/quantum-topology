/-
Complements of cells and spheres, by local homology and by the homology of the complement.
-/
import Canon.Lemmas.Links2.Proofs.InvarianceOfDomain.Cells
import Canon.Lemmas.Links2.Proofs.InvarianceOfDomain.ComplementHomology
import Canon.Lemmas.SingularHomology.SphereTopology
import Canon.Published2.InvarianceOfDomain.Complements

/-!
# Complements of cells and spheres

The proofs say where cells and spheres lie in a vector space `E` of dimension `n` by local homology:
`InvarianceOfDomain.IsPointlike K` asks that the restriction `H_i(E, E ∖ K) → H_i(E, E ∖ {x})` is
bijective for every point `x` of `K`, and `InvarianceOfDomain.SphereLH` describes its kernel.  The
official notions are about the homology of the complement, here in the sphere `Sⁿ`, of which `E` is
an open piece by stereographic projection.

## Main results

* `Published2.Links.InvarianceOfDomain.isPointlike_iff`: a nonempty compact subset of `E` is
  pointlike exactly when its complement in `Sⁿ` has the homology of a point.
* `Published2.Links.InvarianceOfDomain.ker_restrict_iff_sphere`: the kernels of the restrictions to
  a point are those of `SphereLH` exactly when the complement in `Sⁿ` has the homology of a sphere.
* `Published2.Links.InvarianceOfDomain.cellsPointlike_iff` and
  `Published2.Links.InvarianceOfDomain.sphereLH_iff`: the statements of the proofs about all cells
  and all spheres say that the cells and spheres in `Sⁿ` have the official properties.
-/

open Set Metric Module AlgebraicTopology LocalHomologyPairs LocalHomologyTransport

noncomputable section

namespace Published2.Links.InvarianceOfDomain

section Chart

variable (R : Type) [CommRing R] {E S : Type} [TopologicalSpace E] [TopologicalSpace S] [T2Space E]
  [T2Space S] (e : OpenPartialHomeomorph E S) {K : Set E} (hK : IsCompact K)
  (hKs : K ⊆ e.source) {x : E} (hx : x ∈ K)

/-- The kernel of the restriction of local homology from a compact set to one of its points can be
read in a chart. -/
def kerRestrictChart (i : ℕ) : LinearMap.ker (restrict R (singleton_subset_iff.2 hx) i) ≃ₗ[R]
    LinearMap.ker (restrict R (singleton_subset_iff.2 (mem_image_of_mem e hx)) i) :=
  PuncturedEuclidean.kerEquivOfSquare _ _ (compactEquiv R hK hKs i)
    (pointEquiv R (hKs hx) i).toLinearMap (pointEquiv R (hKs hx) i).injective
    (LinearMap.ext fun a => (compactEquiv_restrict R hK hKs hx i a).symm)

variable [hc : ContractibleSpace ↥({e x}ᶜ : Set S)]

include hK hKs in
/-- If the complement of `e x` is contractible, the restriction of local homology from `K` to `x` is
surjective. -/
theorem surjective_restrict_chart (i : ℕ) :
    Function.Surjective (restrict R (singleton_subset_iff.2 hx) i) := fun b => by
  obtain ⟨a, ha⟩ := surjective_restrict R (singleton_subset_iff.2 (mem_image_of_mem e hx)) i
    (pointEquiv R (hKs hx) i b)
  obtain ⟨a, rfl⟩ := (compactEquiv R hK hKs i).surjective a
  exact ⟨a, (pointEquiv R (hKs hx) i).injective
    ((compactEquiv_restrict R hK hKs hx i a).trans ha)⟩

/-- If the complement of `e x` is contractible, the kernel of the restriction of local homology from
`K` to `x` in degree `i + 1` is the reduced homology of the complement of the image of `K`. -/
def kerRestrictChartEquiv (i : ℕ) :
    LinearMap.ker (restrict R (singleton_subset_iff.2 hx) (i + 1)) ≃+
      TopCat.reducedSingularHomology R (TopCat.of ↥(e '' K)ᶜ) i :=
  ((kerRestrictChart R e hK hKs hx (i + 1)).trans
    (kerRestrictEquiv R (singleton_subset_iff.2 (mem_image_of_mem e hx)) i)).toAddEquiv

variable (hne : (e '' K)ᶜ.Nonempty)

include hK hKs hne

omit hc in
/-- If moreover the image of `K` is not the whole space, the kernel vanishes in degree zero. -/
theorem subsingleton_ker_restrict_zero (hc : ContractibleSpace ↥({e x}ᶜ : Set S)) :
    Subsingleton (LinearMap.ker (restrict R (singleton_subset_iff.2 hx) 0)) := by
  have := (Submodule.subsingleton_iff_eq_bot).2 (LinearMap.ker_eq_bot.2
    (injective_restrict_zero R (singleton_subset_iff.2 (mem_image_of_mem e hx)) hne))
  exact (kerRestrictChart R e hK hKs hx 0).toEquiv.subsingleton

/-- If the complement of `e x` is contractible and the image of `K` is not the whole space, the
restriction of local homology from `K` to `x` is bijective exactly when the complement of the image
of `K` has the homology of a point. -/
theorem bijective_restrict_iff :
    (∀ i, Function.Bijective (restrict ℤ (singleton_subset_iff.2 hx) i)) ↔
      HasHomologyOfPoint ℤ ↥(e '' K)ᶜ := by
  have : Nonempty ↥(e '' K)ᶜ := hne.to_subtype
  have hi (i : ℕ) : Function.Bijective (restrict ℤ (singleton_subset_iff.2 hx) i) ↔
      Subsingleton (LinearMap.ker (restrict ℤ (singleton_subset_iff.2 hx) i)) := by
    rw [Function.Bijective, and_iff_left (surjective_restrict_chart ℤ e hK hKs hx i),
      ← LinearMap.ker_eq_bot, ← Submodule.subsingleton_iff_eq_bot]
  rw [hasHomologyOfPoint_iff_reduced]
  refine ⟨fun h i => ?_, fun h i => (hi i).2 ?_⟩
  · have := (hi (i + 1)).1 (h (i + 1))
    exact (kerRestrictChartEquiv ℤ e hK hKs hx i).symm.toEquiv.subsingleton
  · cases i with
    | zero => exact subsingleton_ker_restrict_zero ℤ e hK hKs hx hne hc
    | succ i =>
      have := h i
      exact (kerRestrictChartEquiv ℤ e hK hKs hx i).toEquiv.subsingleton

/-- If the complement of `e x` is contractible and the image of `K` is not the whole space, the
kernels of the restrictions of local homology from `K` to `x` are infinite cyclic in degree `d + 1`
and trivial in the other degrees exactly when the complement of the image of `K` has the homology of
a sphere of dimension `d`. -/
theorem ker_restrict_iff (d : ℕ) :
    (∀ i, (i = d + 1 →
        Nonempty (LinearMap.ker (restrict ℤ (singleton_subset_iff.2 hx) i) ≃+ ℤ)) ∧
      (i ≠ d + 1 → Subsingleton (LinearMap.ker (restrict ℤ (singleton_subset_iff.2 hx) i)))) ↔
      HasHomologyOfSphere ℤ d ↥(e '' K)ᶜ := by
  have : Nonempty ↥(e '' K)ᶜ := hne.to_subtype
  rw [hasHomologyOfSphere_iff_reduced]
  refine ⟨fun h i => ⟨fun hi => ?_, fun hi => ?_⟩, fun h i => ⟨fun hi => ?_, fun hi => ?_⟩⟩
  · obtain ⟨a⟩ := (h (i + 1)).1 (congrArg (· + 1) hi)
    exact ⟨((kerRestrictChartEquiv ℤ e hK hKs hx i).symm.trans a).toLinearEquiv
      (map_intCast_smul _ ℤ ℤ)⟩
  · have := (h (i + 1)).2 fun hd => hi (Nat.succ_injective hd)
    exact (kerRestrictChartEquiv ℤ e hK hKs hx i).symm.toEquiv.subsingleton
  · subst hi
    obtain ⟨a⟩ := (h d).1 rfl
    exact ⟨(kerRestrictChartEquiv ℤ e hK hKs hx d).trans a.toAddEquiv⟩
  · cases i with
    | zero => exact subsingleton_ker_restrict_zero ℤ e hK hKs hx hne hc
    | succ i =>
      have := (h i).2 fun hd => hi (congrArg (· + 1) hd)
      exact (kerRestrictChartEquiv ℤ e hK hKs hx i).toEquiv.subsingleton

end Chart

section Sphere

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {n : ℕ}
  (h : finrank ℝ E = n) (v : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)

/-- The inverse of the stereographic projection from the point `v` of the sphere `Sⁿ`, on a vector
space of dimension `n`. -/
def sphereChart : OpenPartialHomeomorph E (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :=
  have := Fact.mk (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := n + 1))
  (ContinuousLinearEquiv.ofFinrankEq
    (h.trans finrank_euclideanSpace_fin.symm)).toHomeomorph.toOpenPartialHomeomorph.trans
      (stereographic' n v).symm

/-- The chart is defined on the whole vector space. -/
theorem sphereChart_source : (sphereChart h v).source = univ := by
  simp [sphereChart]

/-- The image of the chart is the complement of `v`. -/
theorem sphereChart_target : (sphereChart h v).target = {v}ᶜ := by
  simp [sphereChart]

/-- A subset of the vector space is homeomorphic to its image in the sphere. -/
def imageHomeomorph (K : Set E) : K ≃ₜ sphereChart h v '' K :=
  (sphereChart h v).homeomorphOfImageSubsetSource
    ((subset_univ K).trans (sphereChart_source h v).superset) rfl

/-- The image in the sphere of a subset of the vector space misses the point `v`. -/
theorem nonempty_compl_image (K : Set E) : (sphereChart h v '' K)ᶜ.Nonempty := by
  refine ⟨v, ?_⟩
  rintro ⟨x, -, hx⟩
  have := (sphereChart h v).map_source ((sphereChart_source h v).superset (mem_univ x))
  rw [hx, sphereChart_target] at this
  exact this rfl

/-- A subset of the sphere other than the sphere is the image of a subset of `ℝⁿ` under the inverse
of some stereographic projection. -/
theorem exists_image_eq {D : Set (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)}
    (hD : D ≠ univ) : ∃ (v : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)
      (K : Set (EuclideanSpace ℝ (Fin n))), sphereChart finrank_euclideanSpace_fin v '' K = D := by
  obtain ⟨v, hv⟩ := (ne_univ_iff_exists_notMem D).1 hD
  refine ⟨v, (sphereChart finrank_euclideanSpace_fin v).symm '' D,
    (sphereChart finrank_euclideanSpace_fin v).image_symm_image_of_subset_target ?_⟩
  rw [sphereChart_target]
  exact subset_compl_singleton_iff.2 hv

/-- **Pointlike sets**: for a nonempty compact subset `K` of a vector space of dimension `n`, the
restriction of local homology from `K` to each of its points is bijective exactly when the
complement of `K` in the sphere `Sⁿ` has the homology of a point. -/
theorem isPointlike_iff {K : Set E} (hK : IsCompact K) (hne : K.Nonempty) :
    _root_.InvarianceOfDomain.IsPointlike K ↔ HasHomologyOfPoint ℤ ↥(sphereChart h v '' K)ᶜ := by
  have H (x : E) (hx : x ∈ K) := by
    have := contractibleSpace_sphere_compl_singleton (sphereChart h v x)
    exact bijective_restrict_iff (sphereChart h v) hK
      ((subset_univ K).trans (sphereChart_source h v).superset) hx (nonempty_compl_image h v K)
  obtain ⟨x, hx⟩ := hne
  exact ⟨fun hp => (H x hx).1 (hp x hx), fun hp y hy => (H y hy).2 hp⟩

/-- **Spheres**: let `K` be a compact subset of a vector space of dimension `n`, and `k < n`.  For a
point `x` of `K` the kernels of the restrictions of local homology from `K` to `x` are infinite
cyclic in degree `n - k` and trivial in the other degrees exactly when the complement of `K` in the
sphere `Sⁿ` has the homology of the sphere of dimension `n - k - 1`. -/
theorem ker_restrict_iff_sphere {K : Set E} (hK : IsCompact K) {x : E} (hx : x ∈ K) {k : ℕ}
    (hk : k < n) : (∀ i, (i + k = n →
        Nonempty (LinearMap.ker (restrict ℤ (singleton_subset_iff.2 hx) i) ≃+ ℤ)) ∧
      (i + k ≠ n → Subsingleton (LinearMap.ker (restrict ℤ (singleton_subset_iff.2 hx) i)))) ↔
      HasHomologyOfSphere ℤ (n - k - 1) ↥(sphereChart h v '' K)ᶜ := by
  have := contractibleSpace_sphere_compl_singleton (sphereChart h v x)
  rw [← ker_restrict_iff (sphereChart h v) hK
    ((subset_univ K).trans (sphereChart_source h v).superset) hx (nonempty_compl_image h v K)]
  refine forall_congr' fun i => ?_
  rw [show i = n - k - 1 + 1 ↔ i + k = n by omega, Ne, Ne,
    show i = n - k - 1 + 1 ↔ i + k = n by omega]

/-- A subset of `Sⁿ` homeomorphic to a space without reduced homology in degree `n` is not the whole
sphere. -/
theorem ne_univ_of_homeomorph {D : Set (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)} {X : Type}
    [TopologicalSpace X] (e : D ≃ₜ X)
    (hX : Subsingleton (TopCat.reducedSingularHomology ℤ (TopCat.of X) n)) : D ≠ univ := by
  rintro rfl
  obtain ⟨a⟩ := TopCat.nonempty_reducedSingularHomology_sphere_linearEquiv ℤ n
  have := (TopCat.reducedSingularHomologyLinearEquivOfHomeomorph ℤ
    ((Homeomorph.Set.univ _).symm.trans e) n).toEquiv.subsingleton
  exact not_subsingleton ℤ a.symm.toEquiv.subsingleton

end Sphere

/-- **Complements of cells**: the proofs' statement that the cells of all finite-dimensional vector
spaces are pointlike says that in every sphere `Sⁿ` the cells have acyclic complements. -/
theorem cellsPointlike_iff : _root_.InvarianceOfDomain.CellsPointlike ↔
    ∀ n k, ∀ D : Set (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1),
      Published2.InvarianceOfDomain.IsCell k D →
        Published2.InvarianceOfDomain.HasAcyclicComplement D := by
  have hb (k : ℕ) : ContractibleSpace (closedBall (0 : EuclideanSpace ℝ (Fin k)) 1) :=
    (convex_closedBall 0 1).contractibleSpace ⟨0, mem_closedBall_self zero_le_one⟩
  have hK {E : Type} [TopologicalSpace E] {k : ℕ} {K : Set E}
      (e : K ≃ₜ closedBall (0 : EuclideanSpace ℝ (Fin k)) 1) : IsCompact K ∧ K.Nonempty :=
    ⟨isCompact_iff_compactSpace.2 e.symm.compactSpace,
      nonempty_coe_sort.1 ⟨e.symm ⟨0, mem_closedBall_self zero_le_one⟩⟩⟩
  constructor
  · rintro H n k D ⟨e⟩
    obtain ⟨v, K, rfl⟩ := exists_image_eq (ne_univ_of_homeomorph e
      (TopCat.subsingleton_reducedSingularHomology_of_contractibleSpace ℤ _ n))
    have e' := (imageHomeomorph finrank_euclideanSpace_fin v K).trans e
    exact (isPointlike_iff finrank_euclideanSpace_fin v (hK e').1 (hK e').2).1
      (H _ k K (isCell_iff.2 ⟨e'⟩))
  · intro H E _ _ _ k K hc
    obtain ⟨e⟩ := isCell_iff.1 hc
    let v : sphere (0 : EuclideanSpace ℝ (Fin (finrank ℝ E + 1))) 1 :=
      ⟨EuclideanSpace.single 0 1, by simp⟩
    exact (isPointlike_iff rfl v (hK e).1 (hK e).2).2
      (H _ k _ ⟨(imageHomeomorph rfl v K).symm.trans e⟩)

/-- **Complements of spheres**: the proofs' statement about the local homology along the spheres of
all finite-dimensional vector spaces says that in every sphere `Sⁿ` the spheres have spherical
complements. -/
theorem sphereLH_iff : _root_.InvarianceOfDomain.SphereLH ↔
    ∀ n, ∀ k < n, ∀ K : Set (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1),
      Published2.InvarianceOfDomain.IsSphere k K →
        Published2.InvarianceOfDomain.HasSphericalComplement (n - k - 1) K := by
  have hK {E : Type} [TopologicalSpace E] {k : ℕ} {K : Set E}
      (e : K ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) : IsCompact K ∧ K.Nonempty :=
    ⟨isCompact_iff_compactSpace.2 e.symm.compactSpace,
      nonempty_coe_sort.1 ⟨e.symm ⟨EuclideanSpace.single 0 1, by simp⟩⟩⟩
  constructor
  · rintro H n k hk D ⟨e⟩
    obtain ⟨v, K, rfl⟩ := exists_image_eq (ne_univ_of_homeomorph e
      (TopCat.subsingleton_reducedSingularHomology_sphere ℤ hk.ne'))
    have e' := (imageHomeomorph finrank_euclideanSpace_fin v K).trans e
    obtain ⟨x, hx⟩ := (hK e').2
    exact (ker_restrict_iff_sphere finrank_euclideanSpace_fin v (hK e').1 hx hk).1 (by
      simpa only [finrank_euclideanSpace_fin] using
        H _ k K (by rwa [finrank_euclideanSpace_fin]) (isSphere_iff.2 ⟨e'⟩) x hx)
  · intro H E _ _ _ k K hk hs x hx
    obtain ⟨e⟩ := isSphere_iff.1 hs
    let v : sphere (0 : EuclideanSpace ℝ (Fin (finrank ℝ E + 1))) 1 :=
      ⟨EuclideanSpace.single 0 1, by simp⟩
    exact (ker_restrict_iff_sphere rfl v (hK e).1 hx hk).2
      (H _ k hk _ ⟨(imageHomeomorph rfl v K).symm.trans e⟩)

end Published2.Links.InvarianceOfDomain

end
