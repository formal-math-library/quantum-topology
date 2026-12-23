/-
The exchange of tubes between the levels below and above a saddle.
-/
import Canon.Lemmas.FurtherTheorems.StableTheory.Proofs.Morse.CrossingMap
import Canon.Lemmas.FurtherTheorems.StableTheory.Proofs.Morse.OfClosed

/-!
# The exchange of tubes at a saddle

The level of a function on a five-manifold below a saddle and the one above it differ by the
exchange of a tube about a sphere for a tube about another one, over any space to which the
five-manifold is mapped.

## Main results

* `FurtherTheorems.StableTheory.IsSaddle.isTubeStep`: the exchange.
-/

open Set Function Metric Filter BordismB
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherTheorems.StableTheory

variable {p q : ℕ}

/-- An exchange of tubes between manifolds charted over Euclidean space. -/
theorem isTubeExchange_overHalf {L L' : ClosedOrientedManifold 4} {T : TubeModel p q → L.carrier}
    {F : TubeModel q p → L'.carrier} {u : L.carrier → L'.carrier}
    (hT : IsLocalDiffeomorph ((𝓡 p).prod (𝓡 (q + 1))) (𝓡 4) ∞ T) (hTi : Injective T)
    (hF : IsLocalDiffeomorph ((𝓡 q).prod (𝓡 (p + 1))) (𝓡 4) ∞ F) (hFi : Injective F)
    (hu : ∀ z ∉ T '' {x | x.2 = 0}, IsLocalDiffeomorphAt (𝓡 4) (𝓡 4) ∞ u z)
    (huo : ∀ z ∉ T '' {x | x.2 = 0}, L.orientation.PreservesAt L'.orientation u z)
    (hi : InjOn u (T '' {x | x.2 = 0})ᶜ) (him : u '' (T '' {x | x.2 = 0})ᶜ = (F '' {x | x.2 = 0})ᶜ)
    (ht : ∀ (a : sphere (0 : EuclideanSpace ℝ (Fin (p + 1))) 1)
      (b : sphere (0 : EuclideanSpace ℝ (Fin (q + 1))) 1) (r : ℝ), 0 < r →
        u (T (a, r • (b : EuclideanSpace ℝ (Fin (q + 1))))) =
          F (b, r • (a : EuclideanSpace ℝ (Fin (p + 1))))) :
    IsTubeExchange p q (overHalf L) (overHalf L') (overHalfDiffeomorph L ∘ T)
      (overHalfDiffeomorph L' ∘ F)
      (overHalfDiffeomorph L' ∘ u ∘ (overHalfDiffeomorph L).symm) where
  isLocalDiffeomorph_source := fun w => isLocalDiffeomorphAt_overHalf (hT w)
  injective_source := hTi
  isLocalDiffeomorph_target := fun w => isLocalDiffeomorphAt_overHalf (hF w)
  injective_target := hFi
  isLocalDiffeomorphAt := fun z hz => isLocalDiffeomorphAt_overHalf_overHalf (hu z hz)
  preservesAt := fun z hz => preservesAt_overHalf (hu z hz) (huo z hz)
  injOn := hi
  image_eq := him
  map_tube := ht

namespace IsSaddle

variable {m : ℕ} {X : Type} [TopologicalSpace X]
  [ChartedSpace (EuclideanHalfSpace (m + 1)) X] [IsManifold (𝓡∂ (m + 1)) ∞ X]
  {o : Manifold.Orientation (𝓡∂ (m + 1)) X} {f : X → ℝ} {φ : OpenPartialHomeomorph X
    (EuclideanSpace ℝ (Fin (p + 1)) × EuclideanSpace ℝ (Fin (q + 1)))} {e R r : ℝ}
  {L : ClosedOrientedManifold m} {β : ℝ × L.carrier → X} {η : ℝ}

/-- The core of the tube is the part of the level on the axis. -/
theorem image_core (h : IsSaddle m f φ R) (hL : IsLevel o (fun x => f x + dent φ e R x) L β η)
    (he : 0 < e) (hr : 0 < r) (hR : 3 * (e + 2 * r ^ 2) ≤ R) {T : TubeModel p q → L.carrier}
    (hT : ∀ w, β (0, T w) = φ.symm (tubePoint e r (0, w))) :
    T '' {x | x.2 = 0} = axisPoints φ R β := by
  have h0 : squeeze r (0 : EuclideanSpace ℝ (Fin (q + 1))) = 0 := (squeeze_eq_zero hr).2 rfl
  ext z
  constructor
  · rintro ⟨w, hw, rfl⟩
    obtain ⟨h1, h2⟩ := h.tubePoint_mem he hr hR w
    have h3 : φ (β (0, T w)) = tubePoint e r (0, w) := by rw [hT, φ.right_inv h2]
    refine ⟨hT w ▸ φ.map_target h2, ?_, ?_⟩
    · rw [h3]
      linarith [h.pos]
    · rw [h3]
      show squeeze r w.2 = 0
      rw [show w.2 = 0 from hw, h0]
  · rintro ⟨h1, h2, h3⟩
    have h4 : f (β (0, z)) + dent φ e R (β (0, z)) = 0 := hL.range_incl.subset ⟨z, rfl⟩
    have h5 : ‖(φ (β (0, z))).1‖ ^ 2 = e := by
      have h6 := profile_le (R := R) (s := sizeSq (φ (β (0, z)))) he.le
      have h7 : sizeSq (φ (β (0, z))) = ‖(φ (β (0, z))).1‖ ^ 2 := by
        rw [sizeSq, h3, norm_zero]
        ring
      rw [h.apply_eq _ h1, dent, indicator_of_mem h1, h3, norm_zero] at h4
      rw [profile_eq h.pos (by nlinarith [sq_nonneg r])] at h4
      linarith
    have h6 : ‖(√e)⁻¹ • (φ (β (0, z))).1‖ = 1 := by
      rw [norm_smul, norm_inv, Real.norm_of_nonneg (Real.sqrt_nonneg _), ← h5,
        Real.sqrt_sq (norm_nonneg _), inv_mul_cancel₀]
      intro h7
      rw [h7] at h5
      linarith [h5, zero_pow (M₀ := ℝ) two_ne_zero]
    refine ⟨(⟨(√e)⁻¹ • (φ (β (0, z))).1, mem_sphere_zero_iff_norm.2 h6⟩, 0), rfl,
      hL.injective_incl ?_⟩
    show β (0, T _) = β (0, z)
    rw [hT]
    refine (congrArg φ.symm (Prod.ext ?_ (h0.trans h3.symm))).trans (φ.left_inv h1)
    show √(e + 0 + ‖squeeze r (0 : EuclideanSpace ℝ (Fin (q + 1)))‖ ^ 2) •
      ((√e)⁻¹ • (φ (β (0, z))).1) = (φ (β (0, z))).1
    rw [h0, norm_zero, zero_pow two_ne_zero, add_zero, add_zero, smul_smul,
      mul_inv_cancel₀ (Real.sqrt_pos.2 he).ne', one_smul]

end IsSaddle

variable {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace (EuclideanHalfSpace (4 + 1)) X]
  [IsManifold (𝓡∂ (4 + 1)) ∞ X] {o : Manifold.Orientation (𝓡∂ (4 + 1)) X} {f : X → ℝ}
  {φ : OpenPartialHomeomorph X
    (EuclideanSpace ℝ (Fin (p + 1)) × EuclideanSpace ℝ (Fin (q + 1)))} {e R r : ℝ}
  {L L' : ClosedOrientedManifold 4} {β : ℝ × L.carrier → X} {β' : ℝ × L'.carrier → X} {η η' : ℝ}

/-- **Crossing a saddle.**  The levels of a function on a five-manifold below and above a saddle
differ by an exchange of tubes, over any space to which the five-manifold is mapped. -/
theorem IsSaddle.isTubeStep (h : IsSaddle 4 f φ R)
    (hL : IsLevel o (fun x => f x + dent φ e R x) L β η)
    (hL' : IsLevel o (fun x => f x - dent φ e R x) L' β' η') (he : 0 < e) (hr : 0 < r)
    (hR : 3 * (e + 2 * r ^ 2) ≤ R) {K : Type*} [TopologicalSpace K] (G : C(X, K)) :
    IsTubeStep p q (FourOver.ofClosed L (G.comp hL.incl))
      (FourOver.ofClosed L' (G.comp hL'.incl)) := by
  have hn : IsLevel (-o) (fun x => -f x + dent (flipChart φ) e R x) L'
      (fun p => β' (-p.1, p.2)) η' := by
    have h1 := hL'.neg
    rwa [show (fun x => -(f x - dent φ e R x)) = fun x => -f x + dent (flipChart φ) e R x from
      funext fun x => by rw [dent_flipChart]; ring] at h1
  obtain ⟨T, hTd, hTi, hT⟩ := h.exists_tube hL he hr hR
  obtain ⟨F, hFd, hFi, hF⟩ := h.flip.exists_tube hn he hr hR
  have hcT := h.image_core hL he hr hR hT
  have hcF := h.flip.image_core hn he hr hR hF
  have hF' : ∀ w, β' (0, F w) = φ.symm (tubePoint e r (0, w)).swap := fun w => by
    have h1 := hF w
    rwa [neg_zero] at h1
  -- the points of the upper level on the other axis
  have hax : ∀ z, z ∈ axisPoints (flipChart φ) R (fun p => β' (-p.1, p.2)) ↔
      β' (0, z) ∈ φ.source ∧ sizeSq (φ (β' (0, z))) < R ∧ (φ (β' (0, z))).1 = 0 := fun z => by
    show β' (-0, z) ∈ φ.source ∧ sizeSq (flipChart φ (β' (-0, z))) < R ∧ (φ (β' (-0, z))).1 = 0 ↔ _
    rw [neg_zero, sizeSq_flipChart]
  have hC : IsClosed (axisPoints φ R β) := by
    rw [← hcT]
    refine (IsCompact.image ?_ hTd.contMDiff.continuous).isClosed
    rw [show {x : TubeModel p q | x.2 = 0} = univ ×ˢ {0} by ext; simp]
    exact isCompact_univ.prod isCompact_singleton
  -- the map
  let b₀ : sphere (0 : EuclideanSpace ℝ (Fin (q + 1))) 1 := ⟨EuclideanSpace.single 0 1, by simp⟩
  have hu : ∀ z, ∃ z', z ∉ axisPoints φ R β → β' (0, z') = cross φ R (β (0, z)) := fun z => by
    by_cases hz : z ∈ axisPoints φ R β
    · exact ⟨F (b₀, 0), fun h1 => absurd hz h1⟩
    · obtain ⟨z', hz'⟩ := hL'.range_incl.superset
        (h.cross_spec he (hL.range_incl.subset ⟨z, rfl⟩) hz).1
      exact ⟨z', fun _ => hz'⟩
  choose u hu using hu
  have hspec := fun z (hz : z ∉ axisPoints φ R β) =>
    h.cross_spec he (x := β (0, z)) (hL.range_incl.subset ⟨z, rfl⟩) hz
  refine ⟨overHalfDiffeomorph L ∘ T, overHalfDiffeomorph L' ∘ F,
    overHalfDiffeomorph L' ∘ u ∘ (overHalfDiffeomorph L).symm,
    isTubeExchange_overHalf hTd hTi hFd hFi ?_ ?_ ?_ ?_ ?_, ?_⟩
  · rw [hcT]
    exact fun z hz => h.isLocalDiffeomorphAt_of_notMem_axisPoints he hL hL' hC hu hz
  · rw [hcT]
    exact fun z hz => h.preservesAt_of_notMem_axisPoints he (by nlinarith [sq_pos_of_pos hr]) hL hL'
      hC hu hz
  · rw [hcT]
    intro z hz z' hz' h1
    refine hL.injective_incl ?_
    show β (0, z) = β (0, z')
    rw [← (hspec z hz).2.2, ← (hspec z' hz').2.2, ← hu z hz, ← hu z' hz', h1]
  · rw [hcT, hcF]
    ext z'
    refine ⟨?_, fun hz' => ?_⟩
    · rintro ⟨z, hz, rfl⟩ h1
      rw [hax, hu z hz] at h1
      exact (hspec z hz).2.1 h1
    · obtain ⟨h1, h2, h3⟩ := h.cross_spec' he (x := β' (0, z')) (hL'.range_incl.subset ⟨z', rfl⟩)
        fun h1 => hz' ((hax z').2 h1)
      obtain ⟨z, hz⟩ := hL.range_incl.superset h1
      have hz : β (0, z) = cross φ R (β' (0, z')) := hz
      have hzC : z ∉ axisPoints φ R β := fun h4 => h2 (by rw [← hz]; exact h4)
      refine ⟨z, hzC, hL'.injective_incl ?_⟩
      show β' (0, u z) = β' (0, z')
      rw [hu z hzC, hz, h3]
  · intro a b t ht
    have hw : T (a, t • (b : EuclideanSpace ℝ (Fin (q + 1)))) ∉ axisPoints φ R β := fun h1 => by
      rw [← hcT] at h1
      obtain ⟨w, hw, h2⟩ := h1
      have h3 : t • (b : EuclideanSpace ℝ (Fin (q + 1))) = 0 :=
        (congrArg Prod.snd (hTi h2)).symm.trans hw
      exact smul_ne_zero ht.ne' (ne_zero_of_mem_unit_sphere b) h3
    obtain ⟨h1, h2⟩ := h.tubePoint_mem he hr hR (a, t • (b : EuclideanSpace ℝ (Fin (q + 1))))
    refine hL'.injective_incl ?_
    show β' (0, u _) = β' (0, F _)
    rw [hu _ hw, hT, hF', ← swapRadii_tubePoint he hr ht, cross, φ.right_inv h2,
      if_pos ⟨φ.map_target h2, by linarith [h.pos]⟩]
  · obtain ⟨H, hH, h0, h1⟩ := h.exists_homotopy_of_notMem_axisPoints he hL hu G
    rw [← hcT] at hH h0 h1
    exact ⟨H, hH, fun z hz => (h0 z hz).symm ▸ rfl, fun z hz => (h1 z hz).symm ▸ rfl⟩

end FurtherTheorems.StableTheory
