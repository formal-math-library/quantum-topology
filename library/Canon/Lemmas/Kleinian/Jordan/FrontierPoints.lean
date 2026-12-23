/-
The frontier points of a univalent image of the half-plane seen by a group preserving it.
-/
import Mathlib.Analysis.Complex.OpenMapping
import Canon.Lemmas.Kleinian.Jordan.CuspStep
import Canon.Lemmas.Kleinian.Jordan.FrontierConnected
import Canon.Lemmas.Kleinian.SubgroupTranslates.Inherit

/-!
# Frontier points inherited by the stabiliser of a component

Let a finitely generated subgroup `H` of a discrete group `G` preserve an open image of the
half-plane, covered by translates of a compact set and of half-planes at parabolic points of `H`.
The frontier is then a connected set of accumulation points of loxodromic fixed points of `H`, of
which only finitely many translates are large.  So a frontier point that is radial or bounded
parabolic for `G` is so for `H`.

## Main results

* `Kleinian.Jordan.continuousOn_injOn_isOpen_image_of_chart`: maps univalent in a chart.
* `Kleinian.Jordan.infinite_of_cover`: such a group is infinite.
* `Kleinian.Jordan.isRadialPoint_or_isBoundedParabolicPoint_of_cover_of_le`: the frontier points.
-/

open Filter Topology Set
open Hyperbolic Kleinian.Uniformisation Kleinian.SubgroupTranslates
open scoped MatrixGroups OnePoint

noncomputable section

namespace Kleinian.Jordan

variable {G H : Subgroup SL(2, ℂ)} {U K : Set (OnePoint ℂ)} {κ : Type*}
  {M τ : κ → SL(2, ℂ)} {Y : ℝ}

/-- A map of the half-plane that is univalent in some coordinates is continuous, injective and
open. -/
theorem continuousOn_injOn_isOpen_image_of_chart {φ : OnePoint ℂ → OnePoint ℂ} {f : ℂ → ℂ}
    {m : SL(2, ℂ)} (hd : DifferentiableOn ℂ f {z : ℂ | 0 < z.im})
    (hi : InjOn f {z : ℂ | 0 < z.im})
    (hφ : ∀ z : ℂ, 0 < z.im → moebiusAtInfinity m (φ z) = f z) :
    ContinuousOn φ upperSphere ∧ InjOn φ upperSphere ∧
      ∀ V ⊆ upperSphere, IsOpen V → IsOpen (φ '' V) := by
  set e := (Deformation.moebiusHomeomorph m).symm
  have he : ∀ z : ℂ, 0 < z.im → φ z = e (f z) := fun z hz =>
    ((Deformation.moebiusHomeomorph m).eq_symm_apply).2 (hφ z hz)
  have hH : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const Complex.continuous_im
  refine ⟨?_, ?_, fun V hV hVo => ?_⟩
  · rintro _ ⟨z, hz, rfl⟩
    refine (OnePoint.continuousAt_coe.2
      (ContinuousAt.congr (f := fun w : ℂ => e (f w)) ?_ ?_)).continuousWithinAt
    · exact (e.continuous.comp OnePoint.continuous_coe).continuousAt.comp
        (hd.continuousOn.continuousAt (hH.mem_nhds hz))
    · filter_upwards [hH.mem_nhds hz] with w hw
      exact (he w hw).symm
  · rintro _ ⟨z, hz, rfl⟩ _ ⟨w, hw, rfl⟩ h
    rw [he z hz, he w hw] at h
    exact congrArg _ (hi hz hw (OnePoint.coe_injective (e.injective h)))
  · have hsub : ((↑) ⁻¹' V : Set ℂ) ⊆ {z : ℂ | 0 < z.im} := fun z hz =>
      coe_mem_upperSphere.1 (hV hz)
    have himg : φ '' V = e '' ((↑) '' (f '' ((↑) ⁻¹' V))) := by
      ext y
      simp only [mem_image, mem_preimage]
      constructor
      · rintro ⟨x, hx, rfl⟩
        obtain ⟨z, hz, rfl⟩ := hV hx
        exact ⟨_, ⟨_, ⟨z, hx, rfl⟩, rfl⟩, (he z hz).symm⟩
      · rintro ⟨_, ⟨_, ⟨z, hx, rfl⟩, rfl⟩, rfl⟩
        exact ⟨_, hx, he z (hsub hx)⟩
    rw [himg]
    refine e.isOpenMap _ (OnePoint.isOpenMap_coe _ ?_)
    rcases (hd.analyticOnNhd hH).is_constant_or_isOpen
      (convex_halfSpace_im_gt 0).isPreconnected with ⟨c, hc⟩ | h
    · exfalso
      have h1 : (0 : ℝ) < (Complex.I).im := by simp
      have h2 : (0 : ℝ) < (2 * Complex.I).im := by simp
      have := congrArg Complex.im (hi h1 h2 ((hc _ h1).trans (hc _ h2).symm))
      norm_num at this
    · exact h _ hsub (hVo.preimage OnePoint.continuous_coe)

/-- A group whose translates of a compact set and cusps cover an open set with frontier is
infinite. -/
theorem infinite_of_cover (hU : IsOpen U) (hfront : (frontier U).Nonempty)
    (hinv : ∀ h ∈ H, ∀ x, moebiusAtInfinity h x ∈ U ↔ x ∈ U) (hK : IsCompact K) (hKU : K ⊆ U)
    (hτ : ∀ j, τ j ∈ H ∧ ∀ z : ℂ, moebiusAtInfinity (τ j) (moebiusAtInfinity (M j) z) =
      moebiusAtInfinity (M j) ((z + 1 : ℂ) : OnePoint ℂ))
    (hcover : ∀ w ∈ U, ∃ h ∈ H, moebiusAtInfinity h w ∈ K ∨
      ∃ j, ∃ z : ℂ, Y ≤ z.im ∧ moebiusAtInfinity h w = moebiusAtInfinity (M j) z) :
    (H : Set SL(2, ℂ)).Infinite := fun hfin => by
  by_cases hκ : IsEmpty κ
  · set C := ⋃ h ∈ (H : Set SL(2, ℂ)), moebiusAtInfinity h '' K
    have hC : IsCompact C :=
      hfin.isCompact_biUnion fun h _ => hK.image (Deformation.moebiusHomeomorph h).continuous
    have e : U = C := by
      refine Subset.antisymm (fun w hw => ?_) (iUnion₂_subset fun h hh => ?_)
      · obtain ⟨h, hh, hc | ⟨j, -⟩⟩ := hcover w hw
        · exact mem_biUnion (inv_mem hh : h⁻¹ ∈ H) ⟨_, hc, moebiusAtInfinity_inv_apply h w⟩
        · exact isEmptyElim j
      · rintro _ ⟨k, hk, rfl⟩
        exact (hinv h hh k).2 (hKU hk)
    obtain ⟨x, hx, hx'⟩ := hfront
    exact hx' (hU.interior_eq.symm ▸ (e ▸ hC.isClosed).closure_eq ▸ hx)
  · obtain ⟨j⟩ := not_isEmpty_iff.1 hκ
    have hpow : ∀ (k : ℕ) (z : ℂ), moebiusAtInfinity (τ j ^ k) (moebiusAtInfinity (M j) z) =
        moebiusAtInfinity (M j) ((z + k : ℂ) : OnePoint ℂ) := by
      intro k
      induction k with
      | zero => simp [moebiusAtInfinity_one]
      | succ k ih =>
        intro z
        rw [pow_succ, moebiusAtInfinity_mul, (hτ j).2, ih]
        push_cast
        ring_nf
    refine ((infinite_range_of_injective (f := fun k : ℕ => τ j ^ k) fun k l e => ?_).mono ?_) hfin
    · have := congrArg (moebiusAtInfinity · (moebiusAtInfinity (M j) ((0 : ℂ) : OnePoint ℂ))) e
      simp only [hpow, zero_add] at this
      exact Nat.cast_injective
        (OnePoint.coe_injective ((Deformation.moebiusHomeomorph (M j)).injective this))
    · rintro _ ⟨k, rfl⟩
      exact pow_mem (hτ j).1 k

variable [DiscreteTopology G] {Λ : Set (OnePoint ℂ)}

/-- **The frontier of a component, for its stabiliser**: frontier points that are radial or
bounded parabolic for the group are so for the stabiliser. -/
theorem isRadialPoint_or_isBoundedParabolicPoint_of_cover_of_le (hHG : H ≤ G) (hFG : H.FG)
    (hneg : -1 ∈ H) (hΛ : IsClosed Λ) (hΛinv : ∀ g ∈ G, ∀ x ∈ Λ, moebiusAtInfinity g x ∈ Λ)
    (hΛ2 : Λ.Nontrivial) (hΛuniv : Λ ≠ univ)
    (hH : ∀ u v, ∃ h ∈ H, moebiusAtInfinity h u ∉ ({u, v} : Set (OnePoint ℂ)) ∨
      moebiusAtInfinity h v ∉ ({u, v} : Set (OnePoint ℂ)))
    {φ : OnePoint ℂ → OnePoint ℂ} {f : ℂ → ℂ} {m : SL(2, ℂ)}
    (hd : DifferentiableOn ℂ f {z : ℂ | 0 < z.im}) (hi : InjOn f {z : ℂ | 0 < z.im})
    (hφ : ∀ z : ℂ, 0 < z.im → moebiusAtInfinity m (φ z) = f z) (hUφ : φ '' upperSphere = U)
    (hout : Uᶜ.Nontrivial) (hfront : (frontier U).Nontrivial)
    (hinv : ∀ h ∈ H, ∀ x, moebiusAtInfinity h x ∈ U ↔ x ∈ U) (hK : IsCompact K) (hKU : K ⊆ U)
    (hY : 0 < Y)
    (hτ : ∀ j, τ j ∈ H ∧ ∀ z : ℂ, moebiusAtInfinity (τ j) (moebiusAtInfinity (M j) z) =
      moebiusAtInfinity (M j) ((z + 1 : ℂ) : OnePoint ℂ))
    (hMU : ∀ j (z : ℂ), 0 < z.im → moebiusAtInfinity (M j) z ∈ U)
    (hcover : ∀ w ∈ U, ∃ h ∈ H, moebiusAtInfinity h w ∈ K ∨
      ∃ j, ∃ z : ℂ, Y ≤ z.im ∧ moebiusAtInfinity h w = moebiusAtInfinity (M j) z)
    (h : ∀ x ∈ frontier U, IsRadialPoint G x ∨ IsBoundedParabolicPoint G Λ x) {x : OnePoint ℂ}
    (hx : x ∈ frontier U) : IsRadialPoint H x ∨ IsBoundedParabolicPoint H (frontier U) x := by
  have : DiscreteTopology H :=
    DiscreteTopology.of_subset (s := (G : Set SL(2, ℂ))) ‹_› (SetLike.coe_subset_coe.2 hHG)
  obtain ⟨hφc, hφi, hφo⟩ := continuousOn_injOn_isOpen_image_of_chart hd hi hφ
  have hU : IsOpen U := hUφ ▸ hφo _ Subset.rfl isOpen_upperSphere
  have hL : IsPreconnected (frontier U) := hUφ ▸ isPreconnected_frontier_image hφc hφi hφo
  have hne : (loxodromicPoints H).Nonempty := by
    have hinf := infinite_of_cover hU hfront.nonempty hinv hK hKU hτ hcover
    set e := hinf.natEmbedding _
    have hesc : Tendsto (fun n => (e n : SL(2, ℂ))) atTop (cocompact SL(2, ℂ)) := by
      refine (exists_mem_forall_eq_or_tendsto (Γ := H) fun n => (e n).2).resolve_left ?_
      rintro ⟨γ, -, ψ, hψ, hc⟩
      exact (hψ Nat.zero_lt_one).ne (e.injective (Subtype.ext ((hc 0).trans (hc 1).symm)))
    obtain ⟨ψ, -, a, b, hcol, -⟩ := exists_collapsesTo hesc
    obtain ⟨y, hy, -⟩ := accPt_iff_nhds.1
      (accPt_loxodromicPoints_of_collapsesTo hH (fun n => (e (ψ n)).2) hcol) univ univ_mem
    exact ⟨y, hy.2⟩
  have hacc : ∀ y ∈ frontier U, AccPt y (𝓟 (loxodromicPoints H)) := fun y hy =>
    accPt_of_mem_frontier_of_cover hH hne hU hout hinv hK hKU M τ hY hτ hMU hcover hy
  have hsub : frontier U ⊆ Λ := fun y hy => hΛ.closure_subset (closure_mono
    (loxodromicPoints_subset hΛ hΛinv hΛ2 hHG) (mem_closure_iff_clusterPt.2 (hacc y hy).clusterPt))
  rcases h x hx with hr | ⟨hp, C, hC, hxC, hcov⟩
  · exact Or.inl (isRadialPoint_of_isRadialPoint hΛ hΛinv hΛ2 hΛuniv hHG hFG hneg hL hfront hacc
      hx hr)
  · exact Or.inr (isBoundedParabolicPoint_of_isBoundedParabolicPoint hΛ hΛinv hΛ2 hΛuniv hHG hFG
      hneg hL hfront hacc hx ⟨hp, C, hC, hxC, fun y hy => hcov y (hsub hy)⟩)

end Kleinian.Jordan

end
