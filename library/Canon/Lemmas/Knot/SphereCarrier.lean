/-
An unoriented link of the 3-sphere is determined by its image.
-/
import Canon.Lemmas.Knot.SphereEquivalence
import Canon.Lemmas.Knot.OrientedImage

/-!
# Links of the 3-sphere with the same image

A parametrized link carries a numbering and an orientation of its components.  Forgetting both
leaves the image, a finite disjoint union of embedded circles, and nothing is lost:

* `Knot.Link.eq_of_carrier_eq`: two links with the same image in a Hausdorff manifold have the
  same number of components;
* `Knot.Link.exists_rotate_eq_map_of_sphere_of_carrier_subset`: two links of a sphere, the image
  of the second inside the image of the first, are carried off a point by one rotation;
* `Knot.Link.unorientedEquivalent_of_carrier_eq_sphere`: two links of the 3-sphere with the same
  image are equivalent as unoriented links.

The last statement is known in a normed space (`Knot.Link.unorientedEquivalent_of_carrier_eq`);
here it is carried to the sphere through a stereographic projection, after a rotation that moves
both links off the pole at once.
-/

open scoped Manifold ContDiff EuclideanSpace
open Metric Module Set

namespace Knot

namespace Link

section Count

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {n n' : ℕ}

/-- Two links with the same image in a Hausdorff manifold have the same number of components:
each component of one runs inside exactly one component of the other. -/
theorem eq_of_carrier_eq [T2Space M] (L : Link I M n) (L' : Link I M n')
    (h : L.carrier = L'.carrier) : n = n' := by
  have h1 : ∀ i, ∃ j, Set.range (L' i) ⊆ Set.range (L j) := fun i =>
    L.exists_subset_range_of_subset_carrier (isPreconnected_range (L'.contMDiff i).continuous)
      (Set.range_nonempty _) (by
        rw [h]
        rintro x ⟨t, rfl⟩
        exact apply_mem_carrier L' i t)
  have h2 : ∀ j, ∃ i, Set.range (L j) ⊆ Set.range (L' i) := fun j =>
    L'.exists_subset_range_of_subset_carrier (isPreconnected_range (L.contMDiff j).continuous)
      (Set.range_nonempty _) (by
        rw [← h]
        rintro x ⟨t, rfl⟩
        exact apply_mem_carrier L j t)
  choose τ hτ using h1
  choose τ' hτ' using h2
  have hleft : Function.LeftInverse τ' τ := by
    intro i
    obtain ⟨t, ht⟩ := hτ' (τ i) (hτ i ⟨0, rfl⟩)
    exact (L'.injective ht).1
  have hright : Function.RightInverse τ' τ := by
    intro j
    obtain ⟨t, ht⟩ := hτ (τ' j) (hτ' j ⟨0, rfl⟩)
    exact (L.injective ht).1
  have hcard := Fintype.card_congr (Equiv.mk τ τ' hleft hright)
  simpa using hcard.symm

end Count

section Sphere

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}
  [Fact (finrank ℝ E = n + 1)] {m m' : ℕ}
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {ι : V → sphere (0 : E) 1} (hι : ContMDiff 𝓘(ℝ, V) (𝓡 n) ∞ ι)
  (hinj : Function.Injective ι) (hd : ∀ v, Function.Injective (mfderiv 𝓘(ℝ, V) (𝓡 n) ι v))
  {N : sphere (0 : E) 1} {σ : sphere (0 : E) 1 → V}

include hι hinj hd in
/-- **Two links in a sphere, one inside the image of the other, can be rotated off a point
together.**  Let `ι` embed a normed space `V` smoothly into the unit sphere of `E`, of dimension
at least two, with a left inverse `σ` that is smooth away from the point `N` and satisfies
`ι (σ x) = x` for `x ≠ N`.  If the image of the link `L'` lies in the image of the link `L`, one
rotation `A` carries both onto images under `ι` of links in `V`, and each of the two links is
isotopic to its rotated copy. -/
theorem exists_rotate_eq_map_of_sphere_of_carrier_subset
    (hσ : ContMDiffOn (𝓡 n) 𝓘(ℝ, V) ∞ σ {N}ᶜ) (hισ : ∀ x, x ≠ N → ι (σ x) = x) (hn : 2 ≤ n)
    (L : Link (𝓡 n) (sphere (0 : E) 1) m) (L' : Link (𝓡 n) (sphere (0 : E) 1) m')
    (hsub : L'.carrier ⊆ L.carrier) :
    ∃ (k : Link 𝓘(ℝ, V) V m) (k' : Link 𝓘(ℝ, V) V m') (A : E ≃ₗᵢ[ℝ] E),
      L.rotate A = k.map ι hι hinj hd ∧ L'.rotate A = k'.map ι hι hinj hd ∧
        L.IsotopicB (L.rotate A) ∧ L'.IsotopicB (L'.rotate A) := by
  have : FiniteDimensional ℝ E := .of_fact_finrank_eq_succ n
  have hfin : finrank ℝ E = n + 1 := Fact.out
  have hσinj : InjOn σ {N}ᶜ := fun x hx y hy hxy => by
    rw [← hισ x hx, ← hισ y hy, hxy]
  have hσd := injective_mfderiv_of_rightInverse hι hσ hισ
  -- a point `p` of the sphere near `N` off the first link, hence off both
  obtain ⟨p, hp1, hpN, hp⟩ := GeneralPosition.exists_mem_sphere_notMem_range (F := ℝ)
    (G := fun i t => (L i t : E)) (fun i => (L.contDiff_coe_sphere i).of_le (by simp))
    (by rw [Module.finrank_self, hfin]; omega) (x := (N : E)) (by simp) one_pos
  have hpN' : p ≠ -(N : E) := by
    rintro rfl
    rw [dist_eq_norm, ← neg_add', norm_neg, ← two_smul ℝ (N : E), norm_smul] at hpN
    simp at hpN
  -- rotate `p` to `N`
  obtain ⟨R, hR0, hR1, hRs, -, -⟩ :=
    InnerProductGeometry.exists_rotation_path (N := (N : E)) (p := p) (by simp) hp1 hpN'
  have h01 : ∀ {r : ℕ} (K : Link (𝓡 n) (sphere (0 : E) 1) r), K.IsotopicB (K.rotate (R 1)) := by
    intro r K
    have hfam : IsSmoothFamily fun u => K.rotate (R u) := (isSmoothFamily_const K).rotate hRs
    have h := isotopic_of_isSmoothFamily hfam 0 1
    simp only [hR0, rotate_refl] at h
    exact h
  have hmiss : ∀ i t, L.rotate (R 1) i t ≠ N := by
    intro i t h
    apply hp i
    refine ⟨t, ?_⟩
    have h' : (R 1) (L i t : E) = (N : E) := by
      rw [← coe_rotate_apply, h]
    rw [← hR1] at h'
    exact (R 1).injective h'
  have hmiss' : ∀ i t, L'.rotate (R 1) i t ≠ N := by
    intro i t h
    obtain ⟨j, s, hjs⟩ := mem_carrier.1 (hsub (apply_mem_carrier L' i t))
    apply hmiss j s
    rw [← h]
    apply Subtype.ext
    rw [coe_rotate_apply, coe_rotate_apply, hjs]
  obtain ⟨K, -, hKσ⟩ := exists_isSmoothFamily_comp hσ hσinj hσd
    (isSmoothFamily_const (L.rotate (R 1))) fun _ => hmiss
  obtain ⟨K', -, hKσ'⟩ := exists_isSmoothFamily_comp hσ hσinj hσd
    (isSmoothFamily_const (L'.rotate (R 1))) fun _ => hmiss'
  refine ⟨K 0, K' 0, R 1, ?_, ?_, h01 L, h01 L'⟩
  · ext i t
    rw [map_apply, hKσ, hισ _ (hmiss i t)]
  · ext i t
    rw [map_apply, hKσ', hισ _ (hmiss' i t)]

end Sphere

/-- **An unoriented link of the 3-sphere is its image**: two links of the 3-sphere with the same
image are equivalent as unoriented links, that is, isotopic after a relabelling of the components
and a reversal of some of them. -/
theorem unorientedEquivalent_of_carrier_eq_sphere {n : ℕ}
    (L L' : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n)
    (h : L.carrier = L'.carrier) : L.UnorientedEquivalent L' := by
  obtain ⟨k, k', A, hk, hk', hL, hL'⟩ :=
    exists_rotate_eq_map_of_sphere_of_carrier_subset (n := 3) contMDiff_stereoInv
      stereoInv_injective mfderiv_stereoInv_injective contMDiffOn_stereoProj_coe
      (fun _ hx => stereoInv_stereoProj_of_ne_spherePole hx) (by norm_num) L L' h.ge
  have hc : k.carrier = k'.carrier := by
    have h1 : stereoInv '' k.carrier = stereoInv '' k'.carrier := by
      rw [← carrier_map k stereoInv contMDiff_stereoInv stereoInv_injective
        mfderiv_stereoInv_injective, ← carrier_map k' stereoInv contMDiff_stereoInv
        stereoInv_injective mfderiv_stereoInv_injective, ← hk, ← hk', carrier_rotate,
        carrier_rotate, h]
    exact stereoInv_injective.image_injective h1
  have h2 : k.toSphere.UnorientedEquivalent k'.toSphere :=
    unorientedEquivalent_toSphere_iff.2 (unorientedEquivalent_of_carrier_eq k k' hc)
  have h3 : (L.rotate A).UnorientedEquivalent (L'.rotate A) := by
    rw [hk, hk']
    exact h2
  exact (hL.equivalent.unorientedEquivalent.trans h3).trans
    hL'.symm.equivalent.unorientedEquivalent

end Link

end Knot
