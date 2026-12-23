/-
Surgery on a framed link of Euclidean 3-space, seen from the resulting manifold.
-/
import Canon.Lemmas.Knot.SphereBridge
import Canon.Lemmas.Knot.StereographicOrientation
import Canon.Lemmas.Knot.TubeFlip
import Canon.Lemmas.Knot.TubeTransfer
import Canon.Lemmas.Knot.TubeTwist
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.Manifold.Orientation.OpensExtend
import Canon.Lemmas.Manifold.PartialDiffeomorphInjOn
import Canon.Lemmas.Manifold3.OrientedSurgeryDual
import Canon.Lemmas.Manifold3.OrientedSurgeryLink
import Canon.Manifold3.OrientedSurgery

/-!
# Surgery on a framed link of Euclidean 3-space

The 3-sphere is Euclidean 3-space with one more point.  If an oriented 3-manifold `N` is obtained
from the 3-sphere by surgery on a link of Euclidean 3-space, framed by the parallels of a tube, then
`N` contains disjoint solid tori, and outside of their cores and of one point `N` is diffeomorphic
to the complement of the link in Euclidean 3-space.  The diffeomorphism exchanges the two angles of
the solid tori.

* `Published2.SurgeryTori.exists_tube_of_isOrientedDehnSurgery`
-/

open scoped Manifold ContDiff Topology
open Set

noncomputable section

namespace Published2.SurgeryTori

variable {n : ℕ} {K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} {N : Type*} [TopologicalSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]

/-- The solid tori and the diffeomorphism of the complements that a surgery on a link of Euclidean
3-space along the parallels of a tube produces in the resulting manifold. -/
theorem exists_tube_of_isOrientedDehnSurgery (S : Knot.Tube K) {oN : Manifold.Orientation (𝓡 3) N}
    (h : Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3) S.toSphere 0 1 oN) :
    ∃ (K' : Knot.Link (𝓡 3) N n) (T : Knot.Tube K') (x : N)
      (f : PartialDiffeomorph (𝓡 3) (𝓡 3) N (EuclideanSpace ℝ (Fin 3)) ∞),
      (∀ i p, T i p ≠ x) ∧ f.source = (K'.carrier ∪ {x})ᶜ ∧ f.target = K.carrierᶜ ∧
      (∀ y ∈ f.source, oN.PreservesAt (Manifold.Orientation.euclidean 3) f y) ∧
      ∀ (i : Fin n) (t θ r : ℝ), 0 < r →
        f (T i (t, r * Complex.exp (θ * Complex.I))) =
          S i (θ, r * Complex.exp (t * Complex.I)) := by
  obtain ⟨hN, -, e, h, r, s, he, hes, ⟨oU, hoU, hoe⟩, hhs, hho, hcov, hdet, hglue⟩ := h
  obtain ⟨K₀, T₀, hT₀⟩ := Manifold3.SurgeryData.exists_tube he.isEmbedding hhs
    (fun i x => Manifold3.SurgeryData.bijective_mfderiv_of_preservesAt (hho i x)) hdet hglue
  have hK₀ : ∀ i t, K₀ i t = h i (t, 0) := fun i t => by rw [← T₀.core, hT₀]
  have hrange : range e = (K₀.complement : Set N) :=
    Manifold3.SurgeryData.range_eq_complement he.isInducing (fun i => (hhs i).continuous) hcov
      hglue hK₀
  -- the complement of the link in the 3-sphere and the point at infinity
  have hmem : ∀ x, Knot.stereoInv x ∈ K.toSphere.complement ↔ x ∈ K.carrierᶜ := fun x => by
    rw [Knot.Link.mem_complement]
    simp only [Knot.Link.carrier, mem_compl_iff, mem_iUnion, mem_range, not_exists]
    exact forall_congr' fun i => forall_congr' fun t =>
      not_congr Knot.stereoInv_injective.eq_iff
  have hpole : Knot.spherePole ∈ K.toSphere.complement := by
    rw [Knot.Link.mem_complement]
    intro i t ht
    have h1 : Knot.spherePole ∈ range Knot.stereoInv := ⟨_, ht⟩
    rw [Knot.range_stereoInv_eq_compl_pole] at h1
    exact h1 rfl
  set x₀ : N := e ⟨Knot.spherePole, hpole⟩ with hx₀
  -- the map from space to the new manifold
  classical
  let F : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → N := fun y =>
    if hy : y ∈ K.toSphere.complement then e ⟨y, hy⟩ else x₀
  have hF : ∀ y : K.toSphere.complement, F y = e y := fun y => dif_pos y.2
  let g : EuclideanSpace ℝ (Fin 3) → N := F ∘ Knot.stereoInv
  have hg : ∀ x (hx : Knot.stereoInv x ∈ K.toSphere.complement), g x = e ⟨_, hx⟩ := fun x hx =>
    dif_pos hx
  have hU : IsOpen K.carrierᶜ := by
    have h1 : K.carrierᶜ = (K.complement : Set _) := rfl
    rw [h1]
    exact K.complement.isOpen
  have hFs : ∀ x ∈ K.carrierᶜ, ContMDiffAt (𝓡 3) (𝓡 3) ∞ F (Knot.stereoInv x) := fun x hx =>
    Manifold.contMDiffAt_of_eq_on_opens hes hF ⟨_, (hmem x).2 hx⟩
  have hgs : ∀ x ∈ K.carrierᶜ, ContMDiffAt (𝓡 3) (𝓡 3) ∞ g x := fun x hx =>
    (hFs x hx).comp x (Knot.contMDiff_stereoInv x)
  have hgo : ∀ x ∈ K.carrierᶜ, (Manifold.Orientation.euclidean 3).PreservesAt oN g x := by
    intro x hx
    have h1 : (Manifold.sphereOrientation 3).PreservesAt oN F (Knot.stereoInv x) :=
      Manifold.Orientation.preservesAt_of_eq_on_opens hoU hoe (hes.of_le (by simp)) hF
        ⟨_, (hmem x).2 hx⟩
    exact h1.comp (Knot.preserves_stereoInv x) ((hFs x hx).mdifferentiableAt (by simp))
      ((Knot.contMDiff_stereoInv x).mdifferentiableAt (by simp))
  have hgi : InjOn g K.carrierᶜ := fun x hx y hy hxy => by
    rw [hg x ((hmem x).2 hx), hg y ((hmem y).2 hy)] at hxy
    exact Knot.stereoInv_injective (congrArg Subtype.val (he.injective hxy))
  obtain ⟨Φ, hΦs, hΦt, hΦ⟩ := Manifold.exists_partialDiffeomorph_of_injOn (I := 𝓡 3) (J := 𝓡 3)
    (n := ∞) (fun x hx => Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      BoundarylessManifold.isInteriorPoint
      (Filter.eventually_of_mem (hU.mem_nhds hx) hgs)
      (Manifold3.SurgeryData.bijective_mfderiv_of_preservesAt (hgo x hx))) hgi hU
  -- its image
  have himage : g '' K.carrierᶜ = (K₀.carrier ∪ {x₀})ᶜ := by
    have h1 : ∀ y : N, y ∈ range e ↔ y ∉ K₀.carrier := fun y => by
      rw [hrange]
      rfl
    ext y
    rw [compl_union, mem_inter_iff, mem_compl_iff, ← h1]
    constructor
    · rintro ⟨x, hx, rfl⟩
      rw [hg x ((hmem x).2 hx)]
      refine ⟨⟨_, rfl⟩, fun h2 => ?_⟩
      have h3 : Knot.stereoInv x = Knot.spherePole := congrArg Subtype.val (he.injective h2)
      have h4 : Knot.spherePole ∈ range Knot.stereoInv := ⟨x, h3⟩
      rw [Knot.range_stereoInv_eq_compl_pole] at h4
      exact h4 rfl
    · rintro ⟨⟨⟨z, hz⟩, rfl⟩, h2⟩
      have h3 : z ∈ range Knot.stereoInv := by
        rw [Knot.range_stereoInv_eq_compl_pole]
        rintro rfl
        exact h2 rfl
      obtain ⟨x, rfl⟩ := h3
      exact ⟨x, (hmem x).1 hz, hg x hz⟩
  -- the solid tori
  have hr : ∀ i, r i = -1 := fun i => by
    have h1 := hdet i
    simp at h1
    linarith
  let T := (T₀.twist fun i => -s i).rev.conj
  have hT : ∀ i t w, T i (t, w) = h i (-t, Complex.exp (s i * t * Complex.I) * w) := by
    intro i t w
    rw [← hT₀]
    simp [T, Knot.Tube.twist_apply]
  have hgT : ∀ (i : Fin n) (t θ ρ : ℝ), 0 < ρ →
      S i (θ, ρ * Complex.exp (t * Complex.I)) ∈ K.carrierᶜ ∧
      g (S i (θ, ρ * Complex.exp (t * Complex.I))) =
        T i (t, ρ * Complex.exp (θ * Complex.I)) := by
    intro i t θ ρ hρ
    have hmemS : S i (θ, ρ * Complex.exp (t * Complex.I)) ∈ K.carrierᶜ :=
      S.mem_complement i θ (mul_ne_zero (by exact_mod_cast hρ.ne') (Complex.exp_ne_zero _))
    have hlog : ∀ a : ℂ, Complex.exp (Real.log ρ + a) = ρ * Complex.exp a := fun a => by
      rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hρ]
    refine ⟨hmemS, ?_⟩
    rw [hg _ ((hmem _).2 hmemS), hglue i _ (-t) (Real.log ρ) (θ + s i * t) ?_, hT, hlog]
    · congr 2
      rw [mul_left_comm, ← Complex.exp_add]
      congr 2
      push_cast
      ring
    · show Knot.stereoInv (S i _) = Knot.stereoInv (S i _)
      rw [hlog, hr]
      congr 3
      · simp
      · simp
  have hsymm : ∀ x ∈ K.carrierᶜ, Φ.symm (g x) = x := fun x hx => by
    rw [← hΦ]
    exact Φ.left_inv' (hΦs ▸ hx)
  refine ⟨_, T, x₀, Φ.symm, ?_, ?_, hΦs, ?_, ?_⟩
  · rintro i ⟨t, w⟩ h1
    rcases eq_or_ne w 0 with rfl | hw
    · have h2 : x₀ ∈ (K₀.complement : Set N) := hrange ▸ ⟨_, rfl⟩
      rw [SetLike.mem_coe, Knot.Link.mem_complement] at h2
      refine h2 i (-t) ?_
      rw [hK₀, ← h1, hT, mul_zero]
    · have h2 := hgT i t (Complex.arg w) ‖w‖ (norm_pos_iff.2 hw)
      rw [Complex.norm_mul_exp_arg_mul_I, h1] at h2
      have h3 : x₀ ∈ g '' K.carrierᶜ := ⟨_, h2⟩
      rw [himage] at h3
      exact h3 (Or.inr rfl)
  · show Φ.target = _
    rw [hΦt, himage, Knot.Link.carrier_reverse]
  · intro y hy
    obtain ⟨x, hx, rfl⟩ : y ∈ g '' K.carrierᶜ := hΦt ▸ hy
    have hd : ContMDiffAt (𝓡 3) (𝓡 3) ∞ Φ.symm (g x) :=
      Φ.symm.contMDiffOn.contMDiffAt (Φ.symm.open_source.mem_nhds hy)
    refine (hgo x hx).of_comp_right ?_ (hd.mdifferentiableAt (by simp))
      ((hgs x hx).mdifferentiableAt (by simp))
    refine Manifold.Orientation.PreservesAt.congr_of_eventuallyEq
      (Manifold.Orientation.preservesAt_id _ x) ?_
    filter_upwards [hU.mem_nhds hx] with z hz using (hsymm z hz).symm
  · intro i t θ ρ hρ
    rw [← (hgT i t θ ρ hρ).2, hsymm _ (hgT i t θ ρ hρ).1]

end Published2.SurgeryTori
