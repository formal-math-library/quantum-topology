/-
Closures of different genus as regluings of one manifold.
-/
import Canon.Lemmas.Manifold.HalfSpaceLocalInverse
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.Proofs.HomeomorphRegluing
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.Proofs.Multiple
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.Proofs.OneGenus
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.Proofs.SplitCollar
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.Proofs.StairsRims

/-!
# Closures whose surface is a multiple

Let the surface of a closure be of genus `g`, and that of another closure of the same sutured
manifold of genus `k (g - 1) + 1`.  One closed oriented 3-manifold is made from each of them by
cutting along the surface and gluing again after a homeomorphism that preserves orientation.  In it
the second surface has the class of `k` copies of the first one and a torus.

## Main results

* `InstantonKnot.KeepsSignAt.of_mem_connectedComponent`: signs inside the sutured manifold.
* `InstantonKnot.exists_reglued_multiple`: the common manifold.
-/

open scoped Manifold ContDiff
open Set Topology Filter Function Sutured

noncomputable section

namespace FurtherProofs.InstantonKnot

section Signs

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} {Y Y' Z : Type} [TopologicalSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {oY : Manifold.Orientation (𝓡 3) Y} [TopologicalSpace Y']
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y'] [IsManifold (𝓡 3) ∞ Y']
  {oY' : Manifold.Orientation (𝓡 3) Y'} [TopologicalSpace Z]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Z] [IsManifold (𝓡 3) ∞ Z]
  {oZ : Manifold.Orientation (𝓡 3) Z}

/-- A bijection that keeps the signs at an interior point of the sutured manifold keeps them in the
whole component. -/
theorem KeepsSignAt.of_mem_connectedComponent (C : γ.Closure oY) {Ψ : Y → Z} (hΨ : Injective Ψ)
    (hc : ∀ y, C.dual y ≠ 1 → ContinuousAt Ψ y) {x x' : M} (hx : (𝓡∂ 3).IsInteriorPoint x)
    (hx' : (𝓡∂ 3).IsInteriorPoint x') (h : x' ∈ connectedComponent x)
    (hk : KeepsSignAt oY oZ Ψ (C.inclM x)) : KeepsSignAt oY oZ Ψ (C.inclM x') := by
  have hint : IsOpen ((𝓡∂ 3).interior M) := (𝓡∂ 3).isOpen_interior (n := ∞) (by simp)
  let P : Set M := {z | ∃ B, IsOpen B ∧ z ∈ B ∧
    ∀ a ∈ B ∩ (𝓡∂ 3).interior M, KeepsSignAt oY oZ Ψ (C.inclM a)}
  have key : ∀ z : M, ∃ B, IsOpen B ∧ z ∈ B ∧ ∀ a ∈ B ∩ (𝓡∂ 3).interior M,
      KeepsSignAt oY oZ Ψ (C.inclM a) → z ∈ P := fun z => by
    obtain ⟨B, hB, hz, -, hB'⟩ :=
      Manifold.HalfSpace.exists_isOpen_isPreconnected_inter_interior (n := 3) z univ_mem
    refine ⟨B, hB, hz, fun a ha hka => ⟨B, hB, hz, fun b hb => ?_⟩⟩
    refine hka.of_isPreconnected (by norm_num)
      (isOpen_image_inclM C (hB.inter hint) inter_subset_right)
      (hB'.image _ C.inclM.continuous.continuousOn) ?_ hΨ.injOn (mem_image_of_mem _ ha)
      (mem_image_of_mem _ hb)
    rintro _ ⟨c, hc', rfl⟩
    exact (hc _ (dual_inclM_ne_one C hc'.2)).continuousWithinAt
  have hP : IsClopen P := by
    refine ⟨isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 fun z hz => ?_),
      isOpen_iff_mem_nhds.2 fun z ⟨B, hB, hzB, h⟩ => mem_of_superset (hB.mem_nhds hzB)
        fun z' hz' => ⟨B, hB, hz', h⟩⟩
    obtain ⟨B, hB, hzB, h⟩ := key z
    refine mem_of_superset (hB.mem_nhds hzB) fun z' hz' ⟨B', hB', hzB', h'⟩ => hz ?_
    obtain ⟨a, ⟨ha, ha'⟩, hai⟩ := ((𝓡∂ 3).dense_interior (M := M)).inter_open_nonempty _
      (hB.inter hB') ⟨z', hz', hzB'⟩
    exact h a ⟨ha, hai⟩ (h' a ⟨ha', hai⟩)
  have hxP : x ∈ P := by
    obtain ⟨B, hB, hxB, h⟩ := key x
    exact h x ⟨hxB, hx⟩ hk
  obtain ⟨B, hB, hxB, h⟩ := hP.connectedComponent_subset hxP h
  exact h x' ⟨hxB, hx'⟩

/-- A map that agrees on the sutured manifold with a smooth map that keeps the orientation does so
as well. -/
theorem contMDiffAt_and_preservesAt_of_eventuallyEq (C : γ.Closure oY) (C' : γ.Closure oY')
    {Ψ : Y → Z} {Ψ' : Y' → Z} {x : M} (hx : (𝓡∂ 3).IsInteriorPoint x)
    (h : Ψ' ∘ C'.inclM =ᶠ[𝓝 x] Ψ ∘ C.inclM) (h1 : ContMDiffAt (𝓡 3) (𝓡 3) ∞ Ψ (C.inclM x))
    (h2 : oY.PreservesAt oZ Ψ (C.inclM x)) :
    ContMDiffAt (𝓡 3) (𝓡 3) ∞ Ψ' (C'.inclM x) ∧ oY'.PreservesAt oZ Ψ' (C'.inclM x) := by
  have h3 := isLocalDiffeomorphAt_inclM C' hx
  have h4 := (isLocalDiffeomorphAt_inclM C hx).contMDiffAt
  have h5 : ContMDiffAt (𝓡 3) (𝓡 3) ∞ Ψ' (C'.inclM x) := h3.contMDiffAt_comp_iff.1
    ((h1.comp x h4).congr_of_eventuallyEq h)
  exact ⟨h5, .of_comp_right (preservesAt_inclM C' (notMem_corners hx))
    ((h2.comp (preservesAt_inclM C (notMem_corners hx)) (h1.mdifferentiableAt (by simp))
      (h4.mdifferentiableAt (by simp))).congr_of_eventuallyEq h.symm)
    (h5.mdifferentiableAt (by simp)) (h3.contMDiffAt.mdifferentiableAt (by simp))⟩

/-- The interior of the upper half of the sutured manifold does not meet the upper side of a thin
collar. -/
theorem IsSplit.inclM_notMem {S : Type} [TopologicalSpace S] {f : M → ℝ} {g : ℝ → ℝ}
    {C : γ.Closure oY} {u : S × ℝ → Y} (hu : IsSplit (piecesHeight f g) (pieces C (.refl C.T)) u)
    (hd : IsDual C.dual u) {x : M} (hx : (𝓡∂ 3).IsInteriorPoint x) (h : 0 < f x) :
    C.inclM x ∉ u '' (univ ×ˢ Icc 0 1) := by
  rintro ⟨⟨p, t⟩, ⟨-, ht, -⟩, hpt⟩
  rcases ht.eq_or_lt with rfl | ht
  · exact dual_inclM_ne_one C hx ((hd.eq_one_iff _).2 ⟨p, hpt⟩)
  · exact h.not_gt (hu.neg_of_pos (.inl x) p t hpt.symm ht)

end Signs

variable {M Y Y' S S' : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y] {oY : Manifold.Orientation (𝓡 3) Y}
  [TopologicalSpace Y'] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y'] [IsManifold (𝓡 3) ∞ Y']
  [T2Space Y'] [CompactSpace Y'] {oY' : Manifold.Orientation (𝓡 3) Y'}
  [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S]
  [CompactSpace S] [T2Space S] [ConnectedSpace S]
  [TopologicalSpace S'] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S'] [IsManifold (𝓡 2) ∞ S']
  [CompactSpace S'] [T2Space S'] [ConnectedSpace S'] {f : M → ℝ} {g : ℝ → ℝ}

omit [CompactSpace Y'] [ConnectedSpace S] [T2Space S'] in
/-- **A common manifold.** -/
theorem exists_reglued_multiple (hγ : γ.IsBalanced) (i : Fin γ.numAnnuli) (h : IsHeight γ f g)
    (hg : ∀ t ∈ Icc (-1 : ℝ) 1, g t = t) (hf : ∀ x, f x ≤ 1) (C : γ.Closure oY)
    (hC : C.HasNonseparatingCurve) {a : ℕ} (s : Surface.ClosedOriented S a)
    (ha : (a : ℤ) = C.genus) {u : S × ℝ → Y}
    (hs : IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) ∞ u)
    (hu : IsSplit (piecesHeight f g) (pieces C (.refl C.T)) u) (hd : IsDual C.dual u)
    (ho : (s.orientation.prod Manifold.lineOrientation).Preserves oY u) {m : ℕ} (hm : 0 < m)
    (C' : γ.Closure oY') (hC' : (C'.genusT : ℤ) = C.genusT + m * (C.genus - 1))
    (oS' : Manifold.Orientation (𝓡 2) S') {u' : S' × ℝ → Y'}
    (hs' : IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) ∞ u')
    (hu' : IsSplit (piecesHeight f g) (pieces C' (.refl C'.T)) u') (hd' : IsDual C'.dual u')
    (ho' : (oS'.prod Manifold.lineOrientation).Preserves oY' u') :
    ∃ (Z : Type) (_ : TopologicalSpace Z) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) Z)
      (_ : IsManifold (𝓡 3) ∞ Z) (oZ : Manifold.Orientation (𝓡 3) Z) (v : S × ℝ → Z) (φ : S ≃ₜ S)
      (Ψ : Y ≃ Z) (v' : S' × ℝ → Z) (φ' : S' ≃ₜ S') (Ψ' : Y' ≃ Z)
      (b : Circle × ℝ → S) (w : (Circle × Circle) × ℝ → Z) (θ θ' : C(Z, Circle)), T2Space Z ∧
        CompactSpace Z ∧
        IsReglued u v φ Ψ ∧ s.orientation.HomeomorphPreserves s.orientation φ ∧
        (∀ y ∉ u '' (univ ×ˢ Icc 0 1), IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ Ψ y ∧
          oY.PreservesAt oZ Ψ y) ∧
        IsReglued u' v' φ' Ψ' ∧ oS'.HomeomorphPreserves oS' φ' ∧
        (∀ x, (𝓡∂ 3).IsInteriorPoint x → (0 < f x ∨ ∀ᶠ x' in 𝓝 x, C.inclM x' ∉ range u) →
          Ψ' ∘ C'.inclM =ᶠ[𝓝 x] Ψ ∘ C.inclM) ∧
        IsOpenEmbedding w ∧ IsDual (fun z => (θ z : ℂ)) v ∧ IsDual (fun z => (θ' z : ℂ)) v' ∧
        (∀ z, θ z ^ (m + 1) = wind w z * θ' z) ∧ IsOpenEmbedding b ∧
        IsConnected (range fun z => b (z, 0))ᶜ ∧ ∀ p, wind w (v (p, 0)) = wind b p := by
  have hT := GaugeAnalysis.Closure.tori_eq_empty_of_meets_annuli hγ.2.2
  obtain ⟨j, j', κ, κ', hF⟩ := exists_hasFaces C hu.isOpenEmbedding hd
  obtain ⟨b, φ, hb, hbj, hbc, hφ, hφj⟩ :=
    hF.exists_band s.isOfType hT i.pos hu.isOpenEmbedding hs ho hd hC
  obtain ⟨Z, _, _, _, oZ, v, Ψ, _, _, hr, hΨ⟩ := exists_isReglued s oY hu.isOpenEmbedding hs ho hφ
  obtain ⟨j₁, κ₁, hr₁⟩ := exists_hasRims C' hu'.isOpenEmbedding hs' ho' hd'
  obtain ⟨τ, hτ⟩ := (hasRims_top C hu.isOpenEmbedding hs ho hd hF.apply_top
    hF.apply_collar_top).exists_stairsHomeomorph s.isOfType C.isOfType C.edge_isEmbedding
    C.edge_disjoint C.boundary_eq hF.isEmbedding_top hb hbj hbc m.succ_pos C'.isOfType
    (by push_cast; rw [hC', ha]; ring) C'.edge_isEmbedding C'.edge_disjoint C'.boundary_eq hr₁
  obtain ⟨w, v', φ', Ψ', θ, θ', hw, hr', hθ, hθ', hθθ', hwb, hΨΨ'⟩ := exists_isReglued_multiple h hg
    hf i C hu hF hb hbj hr hφj hm C' hu'.isOpenEmbedding hd' τ hτ
  have hint : IsOpen ((𝓡∂ 3).interior M) := (𝓡∂ 3).isOpen_interior (n := ∞) (by simp)
  have hfi : ∀ x, (𝓡∂ 3).IsInteriorPoint x → f x ≠ -1 := fun x hx h1 =>
    ((𝓡∂ 3).isBoundaryPoint_iff_not_isInteriorPoint x).1
      (γ.boundary_eq.superset (.inl (.inl (.inr ((h.eq_neg_one_iff x).1 h1))))) hx
  -- on the sutured manifold the two bijections agree away from the lower side of the collar
  have hagree : ∀ x, (𝓡∂ 3).IsInteriorPoint x → (0 < f x ∨ ∀ᶠ x' in 𝓝 x, C.inclM x' ∉ range u) →
      Ψ' ∘ C'.inclM =ᶠ[𝓝 x] Ψ ∘ C.inclM := fun x hx h1 => by
    rcases h1 with h1 | h1
    · filter_upwards [h.continuous.continuousAt.eventually_const_lt h1] with x' hx'
      exact (hΨΨ' x' (by linarith)).trans (if_neg (show ¬f x' ≤ 0 from not_le.2 hx'))
    · filter_upwards [h1, hint.mem_nhds hx] with x' h2 h3
      exact (hΨΨ' x' (hfi x' h3)).trans (IsSplit.copies_of_notMem h2)
  -- interior points on either side
  have hside : ∀ x₀, C'.inclM x₀ ∈ C'.surface → ∀ P : M → Prop, (∀ᶠ x in 𝓝 x₀, P x) →
      ∃ x, (𝓡∂ 3).IsInteriorPoint x ∧ P x ∧ ∃ p t, t ≠ 0 ∧ C'.inclM x = u' (p, t) :=
    fun x₀ hx₀ P hP => by
      obtain ⟨p₀, hp₀⟩ := (hd'.eq_one_iff _).1 ((C'.dual_eq_one _).2 hx₀)
      obtain ⟨x, hx, h1, ⟨p, t⟩, h2⟩ := (mem_closure_iff_frequently.1
        ((𝓡∂ 3).dense_interior x₀)).and_eventually (hP.and
          (C'.inclM.continuous.continuousAt.eventually
            (hu'.isOpenEmbedding.isOpen_range.mem_nhds ⟨(p₀, 0), hp₀⟩))) |>.exists
      refine ⟨x, hx, h1, p, t, fun ht => dual_inclM_ne_one C' hx ?_, h2.symm⟩
      exact (hd'.eq_one_iff _).2 ⟨p, ht ▸ h2⟩
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanHalfSpace 3) M
  have hcol : ∀ t : ℝ, γ.collar i (1, t) ∈ connectedComponent (γ.collar i (1, 2)) := fun t =>
    (isPreconnected_range ((γ.collar i).contMDiff.continuous.comp
      (Continuous.prodMk_right (1 : Circle)))).subset_connectedComponent ⟨2, rfl⟩ ⟨t, rfl⟩
  have hcomp : ∀ t : ℝ, ∀ᶠ x in 𝓝 (γ.collar i (1, t)),
      x ∈ connectedComponent (γ.collar i (1, 2)) := fun t =>
    isOpen_connectedComponent.mem_nhds (hcol t)
  have hp : γ.collar i (1, 2) ∈ γ.rPlus := (γ.mem_rPlus_iff i _).2 (by norm_num)
  have hm' : γ.collar i (1, -2) ∈ γ.rMinus := (γ.mem_rMinus_iff i _).2 (by norm_num)
  obtain ⟨x₁, hx₁, ⟨h1, h1c⟩, p₁, t₁, ht₁, h1u⟩ := hside _ (.inl ⟨_, hp, rfl⟩) _
    ((h.continuous.continuousAt.eventually_const_lt (show 0 < f (γ.collar i (1, 2)) by
      rw [(h.eq_one_iff _).2 hp]; exact one_pos)).and (hcomp 2))
  obtain ⟨x₂, hx₂, ⟨h2, h2c⟩, p₂, t₂, ht₂, h2u⟩ := hside _
    (C'.top_eq_bottom.superset (.inl ⟨_, hm', rfl⟩)) _
    ((h.continuous.continuousAt.eventually_lt_const (show f (γ.collar i (1, -2)) < 0 by
      rw [(h.eq_neg_one_iff _).2 hm']; norm_num)).and (hcomp (-2)))
  have h3 := hu.inclM_notMem hd hx₁ h1
  obtain ⟨h4, h5⟩ := contMDiffAt_and_preservesAt_of_eventuallyEq C C' hx₁
    (hagree x₁ hx₁ (.inl h1)) (hΨ _ h3).1.contMDiffAt (hΨ _ h3).2
  have hcont : ∀ y, C'.dual y ≠ 1 → ContinuousAt Ψ' y := fun y hy =>
    hr'.continuousAt y fun hy' => hy ((hd'.eq_one_iff _).2 hy')
  have hk : KeepsSignAt oY' oZ Ψ' (C'.inclM x₁) :=
    keepsSignAt_of_preservesAt BoundarylessManifold.isInteriorPoint
      (mem_of_superset ((isOpen_ne.preimage C'.contMDiff_dual.continuous).mem_nhds
        (dual_inclM_ne_one C' hx₁)) hcont) (h4.mdifferentiableAt (by simp)) h5
  refine ⟨Z, inferInstance, inferInstance, inferInstance, oZ, v, φ, Ψ, v', φ', Ψ', b, w, θ, θ',
    inferInstance, inferInstance, hr, hφ, hΨ, hr', hr'.homeomorphPreserves oS'
      ⟨p₁, t₁, ht₁.lt_of_le (not_lt.1 fun ht => ?_), h1u ▸ hk⟩
      ⟨p₂, t₂, ht₂.symm.lt_of_le (not_lt.1 fun ht => ?_), h2u ▸ hk.of_mem_connectedComponent C'
        Ψ'.injective hcont hx₁ hx₂ ?_⟩, hagree, hw, hθ, hθ', hθθ', hb, hbc, hwb⟩
  · exact h1.not_gt (hu'.neg_of_pos (.inl x₁) p₁ t₁ h1u ht)
  · exact h2.not_gt (hu'.pos_of_neg (.inl x₂) p₂ t₂ h2u ht)
  · rwa [← connectedComponent_eq h1c]

end FurtherProofs.InstantonKnot
