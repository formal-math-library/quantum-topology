/-
Transport of tubular neighbourhoods of links along embeddings; tubular neighbourhoods of links in
the 3-sphere; the fundamental group of a complement in Euclidean 3-space and in the 3-sphere.
-/
import Canon.Knot.Tube
import Canon.Lemmas.Knot.SphereEquivalence
import Canon.Lemmas.Knot.TubeExistence
import Canon.Lemmas.Knot.SphereBridge
import Canon.Lemmas.FundamentalGroup.Sphere
import Canon.Lemmas.FundamentalGroup.PathValue

/-!
# Transport of tubes, and tubes of links in the 3-sphere

A tube of a link is carried by a smooth injective immersion `f` of the ambient 3-manifold to a
tube of the image link (`Knot.Tube.map`).  Every link of the 3-sphere is a rotated copy of the
image of a link of `ℝ³` under the inverse stereographic projection, and links of `ℝ³` have tubes.
Hence:

* `Knot.Tube.nonempty_sphere`: every link in the 3-sphere has a tubular neighbourhood;
* `Knot.Tube.exists_closedTube_subset_sphere`: the closed tubular neighbourhood can be taken
  inside any given neighbourhood of the link.

The passage from `ℝ³` to the 3-sphere adds one point, and a point with a Euclidean
neighbourhood of dimension three does not contribute to the fundamental group:

* `Knot.map_bijective_of_coe_eq_stereoInv`: for a closed subset `A` of the 3-sphere that misses
  the pole and has path-connected complement, the inverse stereographic projection induces an
  isomorphism from the fundamental group of the complement in `ℝ³` of the preimage of `A` to
  the fundamental group of the complement of `A`.
-/

open scoped Manifold ContDiff EuclideanSpace
open Metric Set

namespace Knot

namespace Tube

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M'] {n : ℕ}
  {L : Link (𝓡 3) M n}

/-- A tube of a link is a tube of every link with the same components. -/
def copy (T : Tube L) (L' : Link (𝓡 3) M n) (h : ∀ i t, L' i t = L i t) : Tube L' where
  toFun := T.toFun
  contMDiff' := T.contMDiff'
  periodic' := T.periodic'
  mfderiv_injective' := T.mfderiv_injective'
  injective' := T.injective'
  core' i t := (T.core i t).trans (h i t).symm

/-- The parametrizations of a copied tube are those of the tube. -/
@[simp] theorem copy_apply (T : Tube L) (L' : Link (𝓡 3) M n) (h : ∀ i t, L' i t = L i t)
    (i : Fin n) (p : ℝ × ℂ) : T.copy L' h i p = T i p := rfl

/-- A copied tube has the same closed tubular neighbourhood. -/
theorem closedTube_copy (T : Tube L) (L' : Link (𝓡 3) M n) (h : ∀ i t, L' i t = L i t) :
    (T.copy L' h).closedTube = T.closedTube := rfl

/-- The image of a tube under a smooth injective immersion `f : M → M'` of 3-manifolds: each
parametrization is post-composed with `f`.  It is a tube of the image link. -/
def map [IsManifold (𝓡 3) ∞ M'] [T2Space M']
    (T : Tube L) (f : M → M') (hf : ContMDiff (𝓡 3) (𝓡 3) ∞ f) (hinj : Function.Injective f)
    (hd : ∀ x, Function.Injective (mfderiv (𝓡 3) (𝓡 3) f x)) : Tube (L.map f hf hinj hd) where
  toFun i p := f (T i p)
  contMDiff' i := hf.comp (T.contMDiff i)
  periodic' i t w := congrArg f (T.periodic i t w)
  mfderiv_injective' i p := by
    have h1 : MDifferentiableAt (𝓡 3) (𝓡 3) f (T i p) := (hf.mdifferentiable (by simp)) _
    have h2 : MDifferentiableAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (T i) p :=
      ((T.contMDiff i).mdifferentiable (by simp)) _
    have h3 : mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (f ∘ T i) p =
        (mfderiv (𝓡 3) (𝓡 3) f (T i p)).comp (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (T i) p) :=
      mfderiv_comp p h1 h2
    intro v w hvw
    have h4 : mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (f ∘ T i) p v =
        mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (f ∘ T i) p w := hvw
    rw [h3] at h4
    exact T.mfderiv_injective i p (hd (T i p) h4)
  injective' _ _ _ _ _ _ h := T.injective (hinj h)
  core' i t := congrArg f (T.core i t)

/-- The parametrizations of the image of a tube are the composites with the map. -/
@[simp] theorem map_apply [IsManifold (𝓡 3) ∞ M'] [T2Space M']
    (T : Tube L) (f : M → M') (hf : ContMDiff (𝓡 3) (𝓡 3) ∞ f)
    (hinj : Function.Injective f) (hd : ∀ x, Function.Injective (mfderiv (𝓡 3) (𝓡 3) f x))
    (i : Fin n) (p : ℝ × ℂ) : T.map f hf hinj hd i p = f (T i p) := rfl

/-- The open tubular neighbourhood of the image of a tube is the image of the open tubular
neighbourhood. -/
theorem openTube_map [IsManifold (𝓡 3) ∞ M'] [T2Space M']
    (T : Tube L) (f : M → M') (hf : ContMDiff (𝓡 3) (𝓡 3) ∞ f)
    (hinj : Function.Injective f) (hd : ∀ x, Function.Injective (mfderiv (𝓡 3) (𝓡 3) f x)) :
    (T.map f hf hinj hd).openTube = f '' T.openTube := by
  simp only [openTube, image_iUnion, ← image_comp]
  rfl

/-- The closed tubular neighbourhood of the image of a tube is the image of the closed tubular
neighbourhood. -/
theorem closedTube_map [IsManifold (𝓡 3) ∞ M'] [T2Space M']
    (T : Tube L) (f : M → M') (hf : ContMDiff (𝓡 3) (𝓡 3) ∞ f)
    (hinj : Function.Injective f) (hd : ∀ x, Function.Injective (mfderiv (𝓡 3) (𝓡 3) f x)) :
    (T.map f hf hinj hd).closedTube = f '' T.closedTube := by
  simp only [closedTube, image_iUnion, ← image_comp]
  rfl

/-- The boundary tori of the image of a tube are the images of the boundary tori. -/
theorem boundaryTorus_map [IsManifold (𝓡 3) ∞ M'] [T2Space M']
    (T : Tube L) (f : M → M') (hf : ContMDiff (𝓡 3) (𝓡 3) ∞ f)
    (hinj : Function.Injective f) (hd : ∀ x, Function.Injective (mfderiv (𝓡 3) (𝓡 3) f x))
    (i : Fin n) : (T.map f hf hinj hd).boundaryTorus i = f '' T.boundaryTorus i := by
  simp only [boundaryTorus, ← image_comp]
  rfl

/-- The exterior of the image of a tube under a bijective map is the image of the exterior. -/
theorem exterior_map [IsManifold (𝓡 3) ∞ M'] [T2Space M']
    (T : Tube L) (f : M → M') (hf : ContMDiff (𝓡 3) (𝓡 3) ∞ f)
    (hinj : Function.Injective f) (hd : ∀ x, Function.Injective (mfderiv (𝓡 3) (𝓡 3) f x))
    (hsurj : Function.Surjective f) : (T.map f hf hinj hd).exterior = f '' T.exterior := by
  rw [exterior, exterior, openTube_map, image_compl_eq ⟨hinj, hsurj⟩]

end Tube

namespace Tube

variable {n : ℕ}

/-- The image of a tube of a link of `ℝ³` in the 3-sphere, under the inverse stereographic
projection: a tube of the image link. -/
noncomputable def toSphere {k : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} (T : Tube k) :
    Tube k.toSphere :=
  T.map stereoInv contMDiff_stereoInv stereoInv_injective mfderiv_stereoInv_injective

/-- The image of a tube of a link of the 3-sphere under a linear isometry of `ℝ⁴`: a tube of the
rotated link. -/
noncomputable def rotate {L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    (T : Tube L) (A : EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4)) :
    Tube (L.rotate A) :=
  T.map (Manifold.sphereEquiv A) ((Manifold.contMDiff_sphereEquiv A).of_le le_top)
    (Manifold.sphereEquiv A).injective (Link.injective_mfderiv_sphereEquiv A)

/-- **Tubular neighbourhood theorem** for links in the 3-sphere, with control of the size: every
neighbourhood `U` of a link `L` contains the closed tubular neighbourhood of some tube of `L`. -/
theorem exists_closedTube_subset_sphere
    (L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n)
    {U : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)} (hU : IsOpen U) (hLU : L.carrier ⊆ U) :
    ∃ T : Tube L, T.closedTube ⊆ U := by
  obtain ⟨k, A, hk, -⟩ := L.exists_rotate_eq_toSphere
  have hL : L = k.toSphere.rotate A.symm := by rw [← hk, Link.rotate_rotate_symm]
  have hA : Continuous (Manifold.sphereEquiv A.symm) :=
    (Manifold.contMDiff_sphereEquiv (n := 3) A.symm).continuous
  have hkU : k.carrier ⊆ stereoInv ⁻¹' (Manifold.sphereEquiv A.symm ⁻¹' U) := by
    intro x hx
    obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hx
    have h1 : L i t ∈ U := hLU (mem_iUnion.2 ⟨i, t, rfl⟩)
    rw [hL] at h1
    exact h1
  obtain ⟨T, hT⟩ := exists_closedTube_subset k
    ((hU.preimage hA).preimage continuous_stereoInv) hkU
  refine ⟨(T.toSphere.rotate A.symm).copy L fun i t => by rw [hL], ?_⟩
  intro y hy
  obtain ⟨i, hi⟩ := mem_iUnion.1 hy
  obtain ⟨p, hp, rfl⟩ := hi
  have h1 : T i p ∈ T.closedTube := mem_iUnion.2 ⟨i, p, hp, rfl⟩
  exact hT h1

/-- **Tubular neighbourhood theorem** for links in the 3-sphere: every link in the 3-sphere has a
tubular neighbourhood. -/
theorem nonempty_sphere (L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) :
    Nonempty (Tube L) := by
  obtain ⟨T, -⟩ := exists_closedTube_subset_sphere L isOpen_univ (Set.subset_univ _)
  exact ⟨T⟩

end Tube

/-- **The fundamental group of a complement in `ℝ³` and in the 3-sphere.**  Let `A` be a closed
subset of the 3-sphere that misses the pole `(0, 0, 0, 1)` and has path-connected complement,
and let `C` be its preimage in `ℝ³` under the inverse stereographic projection.  Then the
inverse stereographic projection, as a map from the complement of `C` to the complement of `A`,
induces an isomorphism of fundamental groups at every base point. -/
theorem map_bijective_of_coe_eq_stereoInv {C : Set (EuclideanSpace ℝ (Fin 3))}
    {A : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)} (hA : IsClosed A)
    (hpole : spherePole ∉ A) (hAC : ∀ y, stereoInv y ∈ A ↔ y ∈ C) [PathConnectedSpace ↥Aᶜ]
    (ι : C(↥Cᶜ, ↥Aᶜ))
    (hι : ∀ y, (ι y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) = stereoInv y) (y : ↥Cᶜ) :
    Function.Bijective (FundamentalGroup.map ι y) := by
  have := EuclideanSpace.simplyConnectedSpace_sphere (n := 2) le_rfl
  have hj : Topology.IsOpenEmbedding fun y : EuclideanSpace ℝ (Fin 3) => -stereoInv y :=
    (Homeomorph.neg _).isOpenEmbedding.comp isOpenEmbedding_stereoInv
  have h0 : -stereoInv 0 = spherePole := by
    apply Subtype.ext
    rw [coe_neg_sphere, stereoInv_zero]
    ext i
    fin_cases i <;> simp [spherePole]
  refine FundamentalGroup.map_bijective_of_range_eq_compl_singleton isEmbedding_stereoInv hj
    ?_ hA ?_ hAC ι hι y
  · change range stereoInv = {-stereoInv 0}ᶜ
    rw [h0]
    exact range_stereoInv_eq_compl_pole
  · change -stereoInv 0 ∉ A
    rw [h0]
    exact hpole

end Knot
