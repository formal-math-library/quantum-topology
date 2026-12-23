/-
A closed simply connected 3-manifold cut along an embedded surface.
-/
import Canon.Bordism.Extended
import Canon.Lemmas.Bordism.BicollarRegion
import Canon.Lemmas.Bordism.CutBoth
import Canon.Lemmas.Covering.Separation
import Canon.Lemmas.Manifold.ModelTopology
import Canon.Skein.Algebra

/-!
# Cutting along an embedded surface

An embedding of the thickened surface `Σ × ℝ` into a closed simply connected 3-manifold cuts it
into two bordisms, from the empty surface to `Σ` and from `Σ` to the empty surface, which meet in
the level `0` of the thickened surface.

## Main results

* `FurtherNotions.QuantumAction.exists_isGluing_of_embedding`: the two parts.
-/

open scoped Manifold ContDiff Topology
open BordismB Function Set Filter Topology

noncomputable section

namespace FurtherNotions.QuantumAction

variable {X : BordismB (ClosedOrientedManifold.empty 2) (ClosedOrientedManifold.empty 2)}
  {S : ClosedOrientedManifold 2} {c : S.carrier × ℝ → X.carrier}

/-- A smooth orientation-preserving map of the thickened surface into a 3-manifold is a local
diffeomorphism. -/
theorem isLocalDiffeomorph_of_preserves
    (hc : ContMDiff ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡∂ (2 + 1)) ∞ c)
    (ho : (Skein.thickenedOrientation S.orientation).Preserves X.orientation c) :
    IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡∂ (2 + 1)) ∞ c := fun q => by
  obtain ⟨A, hA, -⟩ := ho q
  refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
    BoundarylessManifold.isInteriorPoint (Eventually.of_forall fun y => hc.contMDiffAt) ?_
  rw [show ⇑(mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡∂ (2 + 1)) c q) = ⇑A from funext fun v => (hA v).symm]
  exact A.bijective

/-- **The side of a thickened surface.**  A closed simply connected 3-manifold that contains the
thickened surface has a closed subset with the level `0` as its frontier, which contains the points
of the thickened surface of nonnegative height and no others. -/
theorem exists_side [SimplyConnectedSpace X.carrier] [ConnectedSpace S.carrier]
    (hc : IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡∂ (2 + 1)) ∞ c) (hinj : Injective c) :
    ∃ P : Set X.carrier, IsClosed P ∧ (∀ y t, c (y, t) ∈ P ↔ 0 ≤ t) ∧
      frontier P ⊆ c '' {q | q.2 = 0} := by
  have := ChartedSpace.locallyPathConnectedSpace_of_modelWithCorners (𝓡∂ (2 + 1)) X.carrier
  have := ChartedSpace.locallyPathConnectedSpace_of_modelWithCorners (𝓡 2) S.carrier
  have : PathConnectedSpace S.carrier := PathConnectedSpace.of_locallyPathConnectedSpace
  have he : IsOpenEmbedding c := hc.isLocalHomeomorph.isOpenEmbedding_of_injective hinj
  let e := he.toOpenPartialHomeomorph c
  have hL : IsClosed (c '' {q | q.2 = 0}) := by
    have : {q : S.carrier × ℝ | q.2 = 0} = univ ×ˢ {0} := by ext; simp
    rw [this]
    exact ((isCompact_univ.prod isCompact_singleton).image he.continuous).isClosed
  have hes : ∀ q, e.symm (c q) = q := fun q => e.left_inv (mem_univ q)
  obtain ⟨f, hf, hpos, hneg⟩ := Separation.exists_side_function (c := fun x => (e.symm x).2) hL
    he.isOpen_range (image_subset_range _ _) (isPathConnected_range he.continuous)
    (continuous_snd.comp_continuousOn (by simpa [e] using e.continuousOn_symm)) (by
      rintro _ ⟨q, rfl⟩
      rw [hes, hinj.mem_set_image]
      rfl)
  have hopen : ∀ s : ℤˣ, IsOpen {x | x ∉ c '' {q | q.2 = 0} ∧ f x = s} := fun s =>
    isOpen_iff_mem_nhds.2 fun x hx => by
      filter_upwards [hL.isOpen_compl.mem_nhds hx.1, hf x hx.1] with y hy hfy
      exact ⟨hy, hfy.trans hx.2⟩
  have hval : ∀ y t, (c (y, t) ∈ c '' {q | q.2 = 0} ∨ f (c (y, t)) = 1) ↔ 0 ≤ t := by
    intro y t
    rcases lt_trichotomy t 0 with ht | rfl | ht
    · refine iff_of_false ?_ ht.not_ge
      rw [hinj.mem_set_image, hneg _ (mem_range_self _) (by rw [hes]; exact ht)]
      rintro (h | h)
      · exact ht.ne h
      · exact absurd h (by decide)
    · exact iff_of_true (Or.inl ⟨(y, 0), rfl, rfl⟩) le_rfl
    · exact iff_of_true (Or.inr (hpos _ (mem_range_self _) (by rw [hes]; exact ht))) ht.le
  have hcl : IsClosed {x | x ∈ c '' {q | q.2 = 0} ∨ f x = 1} := by
    have he1 : {x | x ∈ c '' {q | q.2 = 0} ∨ f x = 1}ᶜ = {x | x ∉ c '' {q | q.2 = 0} ∧ f x = -1} :=
      Set.ext fun x => not_or.trans (and_congr_right fun _ => by
        rcases Int.units_eq_one_or (f x) with h | h <;> simp [h])
    exact isOpen_compl_iff.1 (he1 ▸ hopen (-1))
  refine ⟨_, hcl, hval, fun x hx => ?_⟩
  by_contra hxL
  exact hx.2 (interior_maximal (fun y hy => Or.inr hy.2) (hopen 1)
    ⟨hxL, (hcl.closure_eq.subset hx.1).resolve_left hxL⟩)

/-- **Cutting along an embedded surface.**  An orientation-preserving embedding of the thickened
surface into a closed simply connected 3-manifold cuts it into two extended bordisms, of which it is
the gluing with a suitable weight; near its end the incoming collar of the second is the upper half
of the thickened surface. -/
theorem exists_isGluing_of_embedding [SimplyConnectedSpace X.carrier] (T : ExtendedSurface)
    [ConnectedSpace T.surface.carrier] {c : T.surface.carrier × ℝ → X.carrier}
    (hc : ContMDiff ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡∂ (2 + 1)) ∞ c) (hinj : Injective c)
    (ho : (Skein.thickenedOrientation T.surface.orientation).Preserves X.orientation c) :
    ∃ (n : ℤ) (W₁ : ExtendedBordismB ExtendedSurface.empty T)
      (W₂ : ExtendedBordismB T ExtendedSurface.empty) (j₁ : W₁.toBordismB.carrier → X.carrier)
      (j₂ : W₂.toBordismB.carrier → X.carrier), W₁.IsGluing W₂ ⟨X, n⟩ j₁ j₂ ∧
      ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × T.surface.carrier,
        Manifold.halfLineCoord p.1 < ε →
          j₂ (W₂.toBordismB.inCollar p) = c (p.2, Manifold.halfLineCoord p.1) := by
  have hloc := isLocalDiffeomorph_of_preserves hc ho
  obtain ⟨P, hP, hcP, hfr⟩ := exists_side hloc hinj
  let β : ℝ × T.surface.carrier → X.carrier := c ∘ Prod.swap
  have hβ : IsLocalDiffeomorph (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡∂ (2 + 1)) ∞ β := fun p =>
    ((Diffeomorph.prodComm 𝓘(ℝ, ℝ) (𝓡 2) ℝ T.surface.carrier ∞).isLocalDiffeomorph p).comp _ _
      (hloc p.swap)
  have hβi : Injective β := hinj.comp Prod.swap_injective
  have hβo : (Manifold.lineOrientation.prod T.surface.orientation).Preserves X.orientation β :=
    fun p => Manifold.Orientation.PreservesAt.comp (g := c) (f := Prod.swap) (ho _)
      (Manifold.lineOrientation.preserves_prod_swap_of_even T.surface.orientation (by simp) p)
      (hc.mdifferentiableAt (by simp))
      ((contMDiff_snd.prodMk contMDiff_fst).mdifferentiableAt (n := ∞) (by simp))
  obtain ⟨g, hg, -, hgβ, hcov⟩ := exists_continuous_height T.surface β P two_pos hP
    (fun p _ => hβ p) hβi.injOn (fun p _ => hcP p.2 p.1) (hfr.trans (by
      rintro _ ⟨q, hq, rfl⟩
      exact ⟨q.swap, hq, rfl⟩))
  obtain ⟨V₁, V₂, j₁, j₂, hglue, -, -, -, -, -, ε, hε, hin⟩ :=
    exists_isGluing_both_of_bicollar X β g (δ := 2 / 2) (by norm_num) hg (fun p _ => hβ p)
      hβi.injOn (fun p _ => hβo p) hgβ hcov ⟨1, one_pos, fun p => isEmptyElim p.2⟩
      ⟨1, one_pos, fun p => isEmptyElim p.2⟩
  obtain ⟨B, hB, -⟩ := T.isLagrangian
  exact ⟨_, ⟨V₁, 0⟩, ⟨V₂, 0⟩, j₁, j₂, ⟨hglue, B, hB, rfl⟩, ε, hε, hin⟩

end FurtherNotions.QuantumAction
