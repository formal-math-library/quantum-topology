/-
Isotopies of Euclidean 3-space, carried to the 3-sphere.
-/
import Canon.Lemmas.Knot.StereoIsotopy

/-!
# Ambient isotopies of 3-space extend to the 3-sphere

The 3-sphere is the one-point compactification of Euclidean 3-space, through the inverse
stereographic projection `Knot.stereoInv`.  A continuous family of homeomorphisms of `ℝ³` that
starts at the identity extends, by the identity at the pole, to a continuous family of
homeomorphisms of the sphere: no bound on the support of the family is needed, since such a
family is proper, locally uniformly in its parameter.

* `Knot.exists_forall_lt_norm_apply`: a jointly continuous family of homeomorphisms of a proper
  normed space sends the points of large norm to points of large norm, locally uniformly in the
  parameter.
* `Knot.continuous_of_forall_stereoInv_eq_of_proper`: the extensions to the 3-sphere of a jointly
  continuous family of maps of `ℝ³` with this property are jointly continuous.
* `Knot.AmbientIsotopic.image_stereoInv`: two ambient isotopic subsets of `ℝ³` have ambient
  isotopic images in the 3-sphere.
-/

namespace Knot

open Metric Topology

/-- A jointly continuous family `h t` of homeomorphisms of a proper normed space is proper,
locally uniformly in the parameter: for every parameter `t₀` and every bound `M` there are a
neighbourhood `U` of `t₀` and a radius `R` such that `h t` maps the points of norm greater than
`R` to points of norm greater than `M`, for every `t` in `U`. -/
theorem exists_forall_lt_norm_apply {T E : Type*} [TopologicalSpace T] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [ProperSpace E] (h : T → E ≃ₜ E)
    (hc : Continuous fun q : T × E => h q.1 q.2) (t₀ : T) (M : ℝ) :
    ∃ U ∈ 𝓝 t₀, ∃ R : ℝ, ∀ t ∈ U, ∀ x : E, R < ‖x‖ → M < ‖h t x‖ := by
  set m : ℝ := max M 0 + 1 with hm
  have hm0 : 0 < m := by positivity
  have hMm : M < m := by
    have := le_max_left M 0
    linarith
  -- the points that `h t₀` maps into the ball of radius `m + 1` lie in a ball of radius `R`
  obtain ⟨R, hR⟩ := (((isCompact_closedBall (0 : E) (m + 1)).image
    (h t₀).symm.continuous).isBounded).subset_ball (0 : E)
  have hx₀ : (h t₀).symm 0 ∈ ball (0 : E) R :=
    hR ⟨0, mem_closedBall_self (by linarith), rfl⟩
  have hfar : ∀ x, R ≤ ‖x‖ → m + 1 < ‖h t₀ x‖ := by
    intro x hx
    by_contra hle
    have hmem : x ∈ ball (0 : E) R :=
      hR ⟨h t₀ x, mem_closedBall_zero_iff.2 (not_lt.1 hle), by simp⟩
    rw [mem_ball_zero_iff] at hmem
    linarith
  -- near `t₀` the sphere of radius `R` is mapped outside the ball of radius `m`
  have hW : IsOpen {q : T × E | m < ‖h q.1 q.2‖} := isOpen_lt continuous_const hc.norm
  have hsub : ({t₀} : Set T) ×ˢ sphere (0 : E) R ⊆ {q : T × E | m < ‖h q.1 q.2‖} := by
    rintro ⟨t, x⟩ ⟨ht, hx⟩
    obtain rfl : t = t₀ := ht
    have := hfar x (mem_sphere_zero_iff_norm.1 hx).ge
    show m < ‖h t x‖
    linarith
  obtain ⟨U, V, hU, -, htU, hSV, hUV⟩ :=
    generalized_tube_lemma isCompact_singleton (isCompact_sphere (0 : E) R) hW hsub
  -- near `t₀` a point inside that sphere is mapped into the ball of radius `m`
  have hin : ∀ᶠ t in 𝓝 t₀, ‖h t ((h t₀).symm 0)‖ < m := by
    have hcont : Continuous fun t => ‖h t ((h t₀).symm 0)‖ :=
      (hc.comp (Continuous.prodMk_left ((h t₀).symm 0))).norm
    have h0 : ‖h t₀ ((h t₀).symm 0)‖ < m := by simpa using hm0
    exact hcont.continuousAt.eventually_lt continuousAt_const h0
  refine ⟨U ∩ {t | ‖h t ((h t₀).symm 0)‖ < m},
    Filter.inter_mem (hU.mem_nhds (htU rfl)) hin, R, ?_⟩
  rintro t ⟨htU', htin⟩ x hx
  by_contra hle
  -- the segment from the image of the inner point to `h t x` stays in the ball of radius `m`,
  -- and its preimage under `h t` crosses the sphere of radius `R`
  have hy₀ : h t ((h t₀).symm 0) ∈ closedBall (0 : E) m := mem_closedBall_zero_iff.2 htin.le
  have hy : h t x ∈ closedBall (0 : E) m :=
    mem_closedBall_zero_iff.2 ((not_lt.1 hle).trans hMm.le)
  have hγ : ContinuousOn (fun s : ℝ => ‖(h t).symm
      (AffineMap.lineMap (h t ((h t₀).symm 0)) (h t x) s)‖) (Set.Icc 0 1) :=
    (((h t).symm.continuous.comp AffineMap.lineMap_continuous).norm).continuousOn
  have h0 : ‖(h t).symm (AffineMap.lineMap (h t ((h t₀).symm 0)) (h t x) (0 : ℝ))‖ ≤ R := by
    simpa using (mem_ball_zero_iff.1 hx₀).le
  have h1 : R ≤ ‖(h t).symm (AffineMap.lineMap (h t ((h t₀).symm 0)) (h t x) (1 : ℝ))‖ := by
    simpa using hx.le
  obtain ⟨s, hs, hsR⟩ := intermediate_value_Icc zero_le_one hγ ⟨h0, h1⟩
  have hmem : (h t).symm (AffineMap.lineMap (h t ((h t₀).symm 0)) (h t x) s) ∈
      sphere (0 : E) R := mem_sphere_zero_iff_norm.2 hsR
  have hlt : m < ‖h t ((h t).symm (AffineMap.lineMap (h t ((h t₀).symm 0)) (h t x) s))‖ :=
    hUV (Set.mk_mem_prod htU' (hSV hmem))
  rw [Homeomorph.apply_symm_apply] at hlt
  have hseg : AffineMap.lineMap (h t ((h t₀).symm 0)) (h t x) s ∈ closedBall (0 : E) m :=
    (convex_closedBall (0 : E) m).lineMap_mem hy₀ hy hs
  exact absurd (mem_closedBall_zero_iff.1 hseg) (not_le.2 hlt)

/-- Every neighbourhood of the pole of the 3-sphere contains the complement of the image of a
closed ball of `ℝ³` under the inverse stereographic projection. -/
theorem exists_compl_image_closedBall_subset {V : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    (hV : V ∈ 𝓝 spherePole) :
    ∃ M : ℝ, (stereoInv '' closedBall (0 : EuclideanSpace ℝ (Fin 3)) M)ᶜ ⊆ V := by
  have hcover : (interior V)ᶜ ⊆ ⋃ n : ℕ, stereoInv '' ball (0 : EuclideanSpace ℝ (Fin 3)) n := by
    intro y hy
    have hne : y ∈ ({spherePole}ᶜ : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) := by
      rintro rfl
      exact hy (mem_interior_iff_mem_nhds.2 hV)
    rw [← range_stereoInv_eq_compl_pole] at hne
    obtain ⟨x, rfl⟩ := hne
    obtain ⟨n, hn⟩ := exists_nat_gt ‖x‖
    exact Set.mem_iUnion.2 ⟨n, x, mem_ball_zero_iff.2 hn, rfl⟩
  obtain ⟨n, hn⟩ := (isOpen_interior.isClosed_compl.isCompact).elim_directed_cover
    (fun n : ℕ => stereoInv '' ball (0 : EuclideanSpace ℝ (Fin 3)) n)
    (fun n => isOpenEmbedding_stereoInv.isOpenMap _ isOpen_ball) hcover
    (directed_of_isDirected_le fun i j hij =>
      Set.image_mono (ball_subset_ball (Nat.cast_le.2 hij)))
  refine ⟨n, fun y hy => interior_subset (a := y) ?_⟩
  by_contra hyV
  exact hy (Set.image_mono ball_subset_closedBall (hn hyV))

/-- Let `f t` be a jointly continuous family of maps of `ℝ³` that is proper, locally uniformly in
the parameter `t`, and let the maps `ψ t` of the 3-sphere fix the pole and act as `f t` on the
image of the inverse stereographic projection.  Then the family `ψ t` is jointly continuous. -/
theorem continuous_of_forall_stereoInv_eq_of_proper {T : Type*} [TopologicalSpace T]
    {f : T → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hc : Continuous fun q : T × EuclideanSpace ℝ (Fin 3) => f q.1 q.2)
    (hf : ∀ (t₀ : T) (M : ℝ), ∃ U ∈ 𝓝 t₀, ∃ R : ℝ, ∀ t ∈ U, ∀ x, R < ‖x‖ → M < ‖f t x‖)
    {ψ : T → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hψ : ∀ t x, ψ t (stereoInv x) = stereoInv (f t x))
    (hpole : ∀ t, ψ t spherePole = spherePole) :
    Continuous fun p : T × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => ψ p.1 p.2 := by
  rw [continuous_iff_continuousAt]
  rintro ⟨t₀, y₀⟩
  rcases eq_spherePole_or_exists_stereoInv y₀ with rfl | ⟨x₀, rfl⟩
  · -- near the pole, the points of large norm go to points of large norm
    intro V hV
    replace hV : V ∈ 𝓝 spherePole := by
      rw [← hpole t₀]
      exact hV
    obtain ⟨M, hM⟩ := exists_compl_image_closedBall_subset hV
    obtain ⟨U, hU, R, hR⟩ := hf t₀ M
    have hW : IsOpen (stereoInv '' closedBall (0 : EuclideanSpace ℝ (Fin 3)) R)ᶜ :=
      ((isCompact_closedBall _ _).image continuous_stereoInv).isClosed.isOpen_compl
    have hpoleW : spherePole ∈ (stereoInv '' closedBall (0 : EuclideanSpace ℝ (Fin 3)) R)ᶜ := by
      rintro ⟨x, -, hx⟩
      have h1 : spherePole ∈ Set.range stereoInv := ⟨x, hx⟩
      rw [range_stereoInv_eq_compl_pole] at h1
      exact h1 rfl
    rw [Filter.mem_map]
    refine Filter.mem_of_superset (prod_mem_nhds hU (hW.mem_nhds hpoleW)) ?_
    rintro ⟨t, y⟩ ⟨ht, hy⟩
    rcases eq_spherePole_or_exists_stereoInv y with rfl | ⟨x, rfl⟩
    · show ψ t spherePole ∈ V
      rw [hpole]
      exact mem_of_mem_nhds hV
    · have hx : R < ‖x‖ := by
        by_contra hle
        exact hy ⟨x, mem_closedBall_zero_iff.2 (not_lt.1 hle), rfl⟩
      show ψ t (stereoInv x) ∈ V
      rw [hψ]
      refine hM ?_
      rintro ⟨z, hz, hzx⟩
      rw [isOpenEmbedding_stereoInv.injective hzx] at hz
      exact absurd (mem_closedBall_zero_iff.1 hz) (not_le.2 (hR t ht x hx))
  · -- away from the pole the family is read in `ℝ³`
    have he : IsOpenEmbedding fun q : T × EuclideanSpace ℝ (Fin 3) => (q.1, stereoInv q.2) :=
      IsOpenEmbedding.id.prodMap isOpenEmbedding_stereoInv
    have hcomp : Continuous ((fun p : T × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => ψ p.1 p.2) ∘
        fun q : T × EuclideanSpace ℝ (Fin 3) => (q.1, stereoInv q.2)) := by
      have h1 : ((fun p : T × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => ψ p.1 p.2) ∘
          fun q : T × EuclideanSpace ℝ (Fin 3) => (q.1, stereoInv q.2)) =
          fun q : T × EuclideanSpace ℝ (Fin 3) => stereoInv (f q.1 q.2) := by
        funext q
        exact hψ q.1 q.2
      rw [h1]
      exact continuous_stereoInv.comp hc
    exact (he.continuousAt_iff (x := (t₀, x₀))).1 hcomp.continuousAt

/-- Two subsets of `ℝ³` that are ambient isotopic in `ℝ³` have ambient isotopic images in the
3-sphere under the inverse stereographic projection: the isotopy of `ℝ³` extends to the sphere,
every homeomorphism of the family fixing the pole. -/
theorem AmbientIsotopic.image_stereoInv {K K' : Set (EuclideanSpace ℝ (Fin 3))}
    (h : AmbientIsotopic K K') : AmbientIsotopic (stereoInv '' K) (stereoInv '' K') := by
  obtain ⟨h, hc, h0, rfl⟩ := h
  choose ψ hψ hpole using fun t => exists_homeomorph_sphere_stereoInv (h t)
  have hψ0 : ψ 0 = Homeomorph.refl _ := by
    ext1 y
    rcases eq_spherePole_or_exists_stereoInv y with rfl | ⟨x, rfl⟩
    · exact hpole 0
    · rw [hψ, h0]
      rfl
  refine ⟨ψ, continuous_of_forall_stereoInv_eq_of_proper (f := fun t => h t) hc
    (exists_forall_lt_norm_apply h hc) (ψ := fun t => ψ t) hψ hpole, hψ0, ?_⟩
  rw [Set.image_image, Set.image_image]
  exact Set.image_congr fun x _ => hψ 1 x

end Knot
