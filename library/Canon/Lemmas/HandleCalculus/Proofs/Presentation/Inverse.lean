/-
The inverse near a compact set of a map smooth at each of its points.
-/
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.Manifold.Orientation.Transport
import Canon.Other.Proofs.Manifold.Orientation
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Topology.Separation.Hausdorff

/-!
# Inverses near compact sets

A map that is smooth at every point of a compact set, with bijective differential there, and
injective on the set need not be smooth on any neighbourhood, as the neighbourhoods of the finite
orders may shrink.  It is still a diffeomorphism of class `C¹` on an open neighbourhood, its
inverse is smooth at every point of the image of the set, and inside the set it is a smooth local
diffeomorphism.

## Main definitions

* `HandleCalculus.IsInverseNhds n f K U e`: `e` inverts `f` on the neighbourhood `U` of `K`.

## Main results

* `HandleCalculus.exists_inverse_nhds`.
-/

noncomputable section

open Set Filter Function
open scoped Manifold ContDiff Topology

namespace HandleCalculus

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {n : ℕ} {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M] {f : E → M} {K : Set E}

omit [T2Space M] in
/-- A map smooth at a point with bijective differential there is, for every finite order, a local
diffeomorphism of that order there. -/
theorem isLocalDiffeomorphAt_nat {p : E} (hf : ContMDiffAt 𝓘(ℝ, E) (𝓡 n) ∞ f p)
    (hb : Bijective (mfderiv 𝓘(ℝ, E) (𝓡 n) f p)) (l : ℕ) :
    IsLocalDiffeomorphAt 𝓘(ℝ, E) (𝓡 n) ((l + 1 : ℕ) : ℕ∞) f p := by
  have : IsManifold (𝓡 n) ((l + 1 : ℕ) : ℕ∞) M :=
    IsManifold.of_le (n := ∞) (by exact_mod_cast le_top)
  exact Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
    BoundarylessManifold.isInteriorPoint
    ((contMDiffAt_iff_contMDiffAt_nhds (by simp)).1 (hf.of_le (by exact_mod_cast le_top))) hb

/-- The map `e` inverts `f` on the open neighbourhood `U` of `K`, both of class `C¹`, with `e`
smooth at the points of the image of `K` and `f` a smooth local diffeomorphism inside `K`. -/
structure IsInverseNhds (n : ℕ) {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] (f : E → M) (K U : Set E) (e : M → E) : Prop where
  isOpen : IsOpen U
  subset : K ⊆ U
  isOpen_image : IsOpen (f '' U)
  leftInvOn : LeftInvOn e f U
  contMDiffOn : ContMDiffOn 𝓘(ℝ, E) (𝓡 n) 1 f U
  contMDiffOn_inv : ContMDiffOn (𝓡 n) 𝓘(ℝ, E) 1 e (f '' U)
  bijective_mfderiv : ∀ p ∈ U, Bijective (mfderiv 𝓘(ℝ, E) (𝓡 n) f p)
  contMDiffAt : ∀ p ∈ K, ContMDiffAt 𝓘(ℝ, E) (𝓡 n) ∞ f p
  contMDiffAt_inv : ∀ p ∈ K, ContMDiffAt (𝓡 n) 𝓘(ℝ, E) ∞ e (f p)
  isLocalDiffeomorphAt : ∀ p ∈ interior K, IsLocalDiffeomorphAt 𝓘(ℝ, E) (𝓡 n) ∞ f p

/-- The inverse near a compact set. -/
theorem exists_inverse_nhds (hK : IsCompact K)
    (hf : ∀ p ∈ K, ContMDiffAt 𝓘(ℝ, E) (𝓡 n) ∞ f p)
    (hb : ∀ p ∈ K, Bijective (mfderiv 𝓘(ℝ, E) (𝓡 n) f p)) (hinj : InjOn f K) :
    ∃ (U : Set E) (e : M → E), IsInverseNhds n f K U e := by
  classical
  -- near every point of the set the map is a `C¹` diffeomorphism
  set D : Set E := {p | IsLocalDiffeomorphAt 𝓘(ℝ, E) (𝓡 n) 1 f p}
  have hKD : K ⊆ D := fun p hp => by
    simpa [D] using isLocalDiffeomorphAt_nat (hf p hp) (hb p hp) 0
  have hD : IsOpen D := isOpen_iff_mem_nhds.2 fun p ⟨Φ, hp, he⟩ =>
    mem_of_superset (Φ.open_source.mem_nhds hp) fun q hq => ⟨Φ, hq, he⟩
  have hinjnear : ∀ p ∈ D, ∃ u ∈ 𝓝 p, InjOn f u := fun p ⟨Φ, hp, he⟩ =>
    ⟨Φ.source, Φ.open_source.mem_nhds hp, Φ.injOn.congr he.symm⟩
  obtain ⟨U₀, hU₀, hKU₀, hinjU₀⟩ := hinj.exists_isOpen_superset hK
    (fun p hp => (hf p hp).continuousAt) fun p hp => hinjnear p (hKD hp)
  set U := U₀ ∩ D
  have hU : IsOpen U := hU₀.inter hD
  have hinjU : InjOn f U := hinjU₀.mono inter_subset_left
  set e : M → E := invFunOn f U
  have hleft : LeftInvOn e f U := hinjU.leftInvOn_invFunOn
  have hmap : ∀ p ∈ U, map f (𝓝 p) = 𝓝 (f p) := by
    rintro p ⟨-, Φ, hp, he⟩
    rw [Filter.map_congr (eventuallyEq_of_mem (Φ.open_source.mem_nhds hp) he), he hp]
    exact Φ.toOpenPartialHomeomorph.map_nhds_eq hp
  have himage : IsOpen (f '' U) := isOpen_iff_mem_nhds.2 <| by
    rintro _ ⟨p, hp, rfl⟩
    rw [← hmap p hp]
    exact image_mem_map (hU.mem_nhds hp)
  -- the inverse agrees near every image with each local inverse
  have hlocal : ∀ p ∈ U, ∀ {l : WithTop ℕ∞} (h : IsLocalDiffeomorphAt 𝓘(ℝ, E) (𝓡 n) l f p),
      e =ᶠ[𝓝 (f p)] h.localInverse := by
    intro p hp l h
    have h0 : h.localInverse (f p) = p := h.localInverse_left_inv h.localInverse_mem_target
    have hc : ∀ᶠ y in 𝓝 (f p), h.localInverse y ∈ U :=
      (h.localInverse.toOpenPartialHomeomorph.continuousAt h.localInverse_mem_source).eventually_mem
        (hU.mem_nhds (by rwa [show h.localInverse.toOpenPartialHomeomorph (f p) = p from h0]))
    filter_upwards [hc, h.localInverse_open_source.mem_nhds h.localInverse_mem_source] with y hy hy'
    have h1 := hleft hy
    rwa [h.localInverse_right_inv hy'] at h1
  refine ⟨U, e, hU, subset_inter hKU₀ hKD, himage, hleft, fun p hp => ?_, ?_,
    fun p hp => ?_, hf, fun p hp => ?_, fun p hp => ?_⟩
  · obtain ⟨Φ, hpΦ, he⟩ := hp.2
    exact (((Φ.contMDiffOn).contMDiffAt (Φ.open_source.mem_nhds hpΦ)).congr_of_eventuallyEq
      (eventuallyEq_of_mem (Φ.open_source.mem_nhds hpΦ) he)).contMDiffWithinAt
  · rintro _ ⟨p, hp, rfl⟩
    exact (hp.2.localInverse_contMDiffAt.congr_of_eventuallyEq (hlocal p hp hp.2)).contMDiffWithinAt
  · exact hp.2.bijective_mfderiv (by simp)
  · refine contMDiffAt_infty.2 fun l => ?_
    have h := isLocalDiffeomorphAt_nat (hf p hp) (hb p hp) l
    exact (h.localInverse_contMDiffAt.congr_of_eventuallyEq
      (hlocal p ⟨hKU₀ hp, hKD hp⟩ h)).of_le (by exact_mod_cast Nat.le_succ l)
  · exact Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      BoundarylessManifold.isInteriorPoint
      (eventually_of_mem (isOpen_interior.mem_nhds hp) fun q hq => hf q (interior_subset hq))
      (hb p (interior_subset hp))

namespace IsInverseNhds

variable {U : Set E} {e : M → E}

omit [FiniteDimensional ℝ E] [T2Space M] [IsManifold (𝓡 n) ∞ M] in
/-- The map is injective on the neighbourhood. -/
theorem injOn (h : IsInverseNhds n f K U e) : InjOn f U := h.leftInvOn.injOn

omit [FiniteDimensional ℝ E] [T2Space M] [IsManifold (𝓡 n) ∞ M] in
/-- The differential of the inverse inverts that of the map. -/
theorem mfderiv_inv_apply (h : IsInverseNhds n f K U e) {p : E} (hp : p ∈ U) (v : E) :
    mfderiv (𝓡 n) 𝓘(ℝ, E) e (f p) (mfderiv 𝓘(ℝ, E) (𝓡 n) f p v) = v := by
  have hf : MDifferentiableAt 𝓘(ℝ, E) (𝓡 n) f p :=
    ((h.contMDiffOn p hp).contMDiffAt (h.isOpen.mem_nhds hp)).mdifferentiableAt (by simp)
  have he : MDifferentiableAt (𝓡 n) 𝓘(ℝ, E) e (f p) :=
    ((h.contMDiffOn_inv _ (mem_image_of_mem f hp)).contMDiffAt
      (h.isOpen_image.mem_nhds (mem_image_of_mem f hp))).mdifferentiableAt (by simp)
  have h1 : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (e ∘ f) p = mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) id p :=
    (eventuallyEq_of_mem (h.isOpen.mem_nhds hp) h.leftInvOn).mfderiv_eq
  rw [mfderiv_comp p he hf, mfderiv_id] at h1
  exact DFunLike.congr_fun h1 v

omit [FiniteDimensional ℝ E] [T2Space M] [IsManifold (𝓡 n) ∞ M] in
/-- The map is differentiable on the neighbourhood. -/
theorem mdifferentiableAt (h : IsInverseNhds n f K U e) {p : E} (hp : p ∈ U) :
    MDifferentiableAt 𝓘(ℝ, E) (𝓡 n) f p :=
  ((h.contMDiffOn p hp).contMDiffAt (h.isOpen.mem_nhds hp)).mdifferentiableAt one_ne_zero

omit [FiniteDimensional ℝ E] [T2Space M] [IsManifold (𝓡 n) ∞ M] in
/-- The inverse is differentiable on the image of the neighbourhood. -/
theorem mdifferentiableAt_inv (h : IsInverseNhds n f K U e) {p : E} (hp : p ∈ U) :
    MDifferentiableAt (𝓡 n) 𝓘(ℝ, E) e (f p) :=
  ((h.contMDiffOn_inv _ (mem_image_of_mem f hp)).contMDiffAt
    (h.isOpen_image.mem_nhds (mem_image_of_mem f hp))).mdifferentiableAt one_ne_zero

omit [FiniteDimensional ℝ E] [T2Space M] [IsManifold (𝓡 n) ∞ M] in
/-- The differential of a function of the coordinates. -/
theorem differential_comp (h : IsInverseNhds n f K U e) {G : E → ℝ} {p : E} (hp : p ∈ U)
    (hG : DifferentiableAt ℝ G p) (v : EuclideanSpace ℝ (Fin n)) :
    Canon.differential (𝓡 n) 𝓘(ℝ, ℝ) (G ∘ e) (f p) v =
      fderiv ℝ G p (Canon.differential (𝓡 n) 𝓘(ℝ, E) e (f p) v) := by
  have h0 : e (f p) = p := h.leftInvOn hp
  have h1 := mfderiv_comp (I' := 𝓘(ℝ, E)) (f p) (g := G) (h0.symm ▸ hG.mdifferentiableAt)
    (h.mdifferentiableAt_inv hp)
  show mfderiv (𝓡 n) 𝓘(ℝ, ℝ) (G ∘ e) (f p) v = _
  rw [h1, h0, mfderiv_eq_fderiv]
  rfl

omit [FiniteDimensional ℝ E] [T2Space M] [IsManifold (𝓡 n) ∞ M] in
/-- The differential of a function at an image, on an image vector. -/
theorem differential_apply (h : IsInverseNhds n f K U e) {F : M → ℝ} {p : E} (hp : p ∈ U)
    (hF : MDifferentiableAt (𝓡 n) 𝓘(ℝ, ℝ) F (f p)) (v : E) :
    Canon.differential (𝓡 n) 𝓘(ℝ, ℝ) F (f p) (mfderiv 𝓘(ℝ, E) (𝓡 n) f p v) =
      fderiv ℝ (F ∘ f) p v := by
  rw [← mfderiv_eq_fderiv, mfderiv_comp p hF (h.mdifferentiableAt hp)]
  rfl

end IsInverseNhds

end HandleCalculus

end
