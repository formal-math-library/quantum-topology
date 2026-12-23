/-
Visible webs are carried along diffeomorphisms.
-/
import Canon.Lemmas.Manifold.ComplementCurves
import Canon.Lemmas.Manifold.DiscTheoremLarge
import Canon.Lemmas.Manifold.LocalDiffeomorphChart
import Canon.Lemmas.Manifold.OpensDiffeomorph
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Comap
import Canon.Lemmas.FurtherProofs.TightWeb.Assembly
import Canon.Lemmas.FurtherProofs.WebHomology.Visible

/-!
# The ball of the Hopf link

Visible webs are carried along diffeomorphisms.  By the disc theorem the ball of the Hopf link may
be chosen.

## Main results

* `FurtherProofs.WebHomology.IsVisibleAt.of_diffeomorph`: **visible webs are carried along
  diffeomorphisms**.
* `FurtherProofs.WebHomology.IsVisibleAt.isVisible`: **the ball of the Hopf link may be chosen**.
-/

open scoped Manifold ContDiff Topology
open Set Metric TopologicalSpace

noncomputable section

namespace FurtherProofs.WebHomology

open TightWeb Orbifold Orbifold.OrbifoldSpace
open InstantonWeb (hopfLink)

section

variable {N N' : Type*} [TopologicalSpace N] [ChartedSpace Space N] [TopologicalSpace N']
  [ChartedSpace Space N']

/-- The orbifolds of a web are carried along diffeomorphisms. -/
theorem IsBifold.map [OrbifoldSpace (𝓡 3) N] (g : N ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ N') {K V : Set N'}
    (h : IsBifold (g ⁻¹' K) (g ⁻¹' V)) :
    letI := OrbifoldSpace.map (𝓡 3) g.toHomeomorph; IsBifold K V :=
  letI := OrbifoldSpace.map (𝓡 3) g.toHomeomorph
  { mem_regular_iff := h.mem_regular_iff
    isLocalDiffeomorphAt := fun hy => .comp _ _ (h.isLocalDiffeomorphAt hy) (g.isLocalDiffeomorph _)
    exists_edge := fun hy => by
      obtain ⟨f, b, h1, h2, h3, h4⟩ := h.exists_edge hy
      exact ⟨f, g ∘ b, h1, h2, .comp _ _ h3 (g.isLocalDiffeomorph _),
        h4.mono fun v hv => congrArg g hv⟩
    exists_vertex := fun hy => by
      obtain ⟨f, b, h1, h2, h3, h4⟩ := h.exists_vertex hy
      exact ⟨f, g ∘ b, h1, h2, ⟨g.toHomeomorph.isOpenEmbedding.comp h3.isOpenEmbedding,
        fun x => .comp _ _ (h3.isLocalDiffeomorphOn x) (g.isLocalDiffeomorph _), h3.preimage_web,
        h3.preimage_vertices⟩, h4.mono fun v hv => congrArg g hv⟩ }

variable [IsManifold (𝓡 3) ∞ N]

/-- A web does not disconnect open sets. -/
theorem isPreconnected_sdiff [CompactSpace N] {K V : Set N} (hw : IsWeb K V) {U : Set N}
    (hU : IsOpen U) (hU' : IsPreconnected U) : IsPreconnected (U \ K) := by
  have : SecondCountableTopology N := ChartedSpace.secondCountable_of_sigmaCompact Space N
  have h1 (x : N) : ∃ (c : ℝ → N) (D : Set ℝ), IsOpen D ∧ ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 3) 1 c D ∧
      x ∈ c '' D ∧ (x ∈ K \ V → c '' D ∈ 𝓝[K \ V] x) := by
    by_cases hx : x ∈ K \ V
    · obtain ⟨φ, hxφ, hx0, -, hφ, hφK⟩ := hw.exists_lineChart x hx
      let e (t : ℝ) : Space := t • EuclideanSpace.single 0 1
      have he : ContDiff ℝ 1 e := contDiff_id.smul contDiff_const
      have h2 (y) (hy : y ∈ φ.source) (hyK : y ∈ K) : y ∈ (φ.symm ∘ e) '' (e ⁻¹' φ.target) := by
        have h3 : e (φ y 0) = φ y := by
          ext i
          fin_cases i <;> simp [e, (hφK y hy).1 hyK]
        refine ⟨φ y 0, ?_, ?_⟩
        · rw [mem_preimage, h3]
          exact φ.map_source hy
        · rw [Function.comp_apply, h3, φ.left_inv hy]
      refine ⟨φ.symm ∘ e, e ⁻¹' φ.target, φ.open_target.preimage he.continuous,
        (hφ.of_le (by simp)).comp he.contMDiff.contMDiffOn fun _ h => h, h2 x hxφ hx.1, fun _ => ?_⟩
      exact Filter.mem_of_superset (inter_mem_nhdsWithin _ (φ.open_source.mem_nhds hxφ))
        fun y hy => h2 y hy.2 hy.1.1
    · exact ⟨fun _ => x, univ, isOpen_univ, contMDiffOn_const, ⟨0, trivial, rfl⟩,
        fun h => (hx h).elim⟩
  choose c D hD hc hx hn using h1
  obtain ⟨t, -, ht, htK⟩ := countable_cover_nhdsWithin fun x hx => hn x hx
  have : Countable ↥(t ∪ V) := (ht.union hw.finite_vertices.countable).to_subtype
  exact Manifold.isPreconnected_sdiff_of_curves (I := 𝓡 3) (G := K) (by simp) hU hU'
    (fun _ _ => BoundarylessManifold.isInteriorPoint)
    (c := fun x : ↥(t ∪ V) => c x) (fun x => hD x) (fun x => hc x) fun x hxK => by
      by_cases hxV : x ∈ V
      · exact mem_iUnion.2 ⟨⟨x, .inr hxV⟩, hx x⟩
      · obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.1 (htK ⟨hxK.1, hxV⟩)
        exact mem_iUnion.2 ⟨⟨y, .inl hy⟩, hxy⟩

/-- A web does not disconnect the manifold. -/
theorem isPreconnected_compl [CompactSpace N] [ConnectedSpace N] {K V : Set N} (hw : IsWeb K V) :
    IsPreconnected Kᶜ :=
  compl_eq_univ_sdiff K ▸ isPreconnected_sdiff hw isOpen_univ isPreconnected_univ

/-- By the disc theorem two balls for a Hopf link differ by a diffeomorphism which is the identity
on the web. -/
theorem IsHopfBall.exists_diffeomorph [T2Space N] {o : Manifold.Orientation (𝓡 3) N} {K : Set N}
    (hK : IsClosed K) (hK' : IsPreconnected Kᶜ) {φ φ' : OpenPartialHomeomorph N Space}
    (h : IsHopfBall o K φ) (h' : IsHopfBall o K φ') :
    ∃ g : N ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ N, o.Preserves o g ∧ (∀ S ⊆ K, g ⁻¹' S = S) ∧
      ∀ x ∈ closedBall (0 : Space) 1, g (φ.symm x) = φ'.symm x := by
  have h1 {φ : OpenPartialHomeomorph N Space} (h : IsHopfBall o K φ) :
      ∃ i : Space → N, IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ i ∧ Function.Injective i ∧
        (Manifold.Orientation.euclidean 3).Preserves o i ∧ (∀ v, i v ∈ Kᶜ) ∧
          ∀ v ∈ closedBall (0 : Space) 1, i v = φ.symm v := by
    have h2 : IsOpen (φ.target ∩ φ.symm ⁻¹' Kᶜ) := φ.isOpen_inter_preimage_symm hK.isOpen_compl
    have h3 : closedBall (0 : Space) 1 ⊆ φ.target ∩ φ.symm ⁻¹' Kᶜ := fun x hx =>
      ⟨h.closedBall_subset hx, disjoint_left.1 h.disjoint (mem_image_of_mem _ hx)⟩
    obtain ⟨δ, hδ, h4⟩ := (isCompact_closedBall (0 : Space) 1).exists_thickening_subset_open h2 h3
    rw [thickening_closedBall hδ zero_le_one] at h4
    obtain ⟨s, hs, hsi, hso, hsb, hs1⟩ :=
      Manifold.exists_isLocalDiffeomorph_smul (n := 3) one_pos (lt_add_of_pos_left 1 hδ)
    have h5 (v : Space) : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ φ.symm (s v) :=
      Manifold.isLocalDiffeomorphAt_of_symm_contMDiffOn φ.symm h.contMDiffOn_symm
        (by simpa using h.contMDiffOn) (h4 (hsb v)).1
    refine ⟨φ.symm ∘ s, fun v => .comp _ _ (hs v) (h5 v), ?_, fun v => ?_,
      fun v => (h4 (hsb v)).2, fun v hv => ?_⟩
    · exact fun u v huv => hsi (φ.symm.injOn (h4 (hsb u)).1 (h4 (hsb v)).1 huv)
    · exact (h.preservesAt (h4 (hsb v)).1).comp (hso v) ((h5 v).mdifferentiableAt (by simp))
        (hs.mdifferentiable (by simp) v)
    · rw [Function.comp_apply, hs1 v hv, one_smul]
  obtain ⟨i, hi, hii, hio, hiK, hi1⟩ := h1 h
  obtain ⟨i', hi', hii', hio', hiK', hi1'⟩ := h1 h'
  obtain ⟨g, hg, ⟨C, -, hC, hgC⟩, hgi⟩ := Manifold.exists_diffeomorph_eqOn_ball_of_isPreconnected o
    hK.isOpen_compl hK' (fun _ _ => BoundarylessManifold.isInteriorPoint) hi hii hio hiK hi' hii'
    hio' hiK'
  refine ⟨g, hg o, fun S hS => ?_, fun x hx => ?_⟩
  · have h2 {x : N} (hx : x ∈ K) : g x = x := hgC x fun h => hC h hx
    refine Subset.antisymm (fun x hx => ?_) fun x hx => ?_
    · have h3 : g (g x) = g x := h2 (hS hx)
      rwa [← g.injective h3]
    · rwa [mem_preimage, h2 (hS hx)]
  · rw [← hi1 x hx, ← hi1' x hx, hgi x hx]

end

variable {N N' : Type} [TopologicalSpace N] [ChartedSpace Space N] [IsManifold (𝓡 3) ∞ N]
  [TopologicalSpace N'] [ChartedSpace Space N'] [IsManifold (𝓡 3) ∞ N']
  {o : Manifold.Orientation (𝓡 3) N} {o' : Manifold.Orientation (𝓡 3) N'}

private theorem hopfLink_subset : hopfLink 1 ⊆ closedBall (0 : Space) 1 := fun x hx => by
  rw [mem_closedBall_zero_iff, ← sq_le_one_iff₀ (norm_nonneg x), EuclideanSpace.norm_sq_eq,
    Fin.sum_univ_three]
  simp only [Real.norm_eq_abs, sq_abs]
  rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · nlinarith [sq_nonneg (x 0 + 1 / 4), sq_nonneg (x 1)]
  · nlinarith [sq_nonneg (x 0 - 1 / 4), sq_nonneg (x 2)]

/-- **Visible webs are carried along diffeomorphisms.** -/
theorem IsVisibleAt.of_diffeomorph {K V : Set N'} {φ : OpenPartialHomeomorph N Space}
    {φ' : OpenPartialHomeomorph N' Space} (h : IsVisibleAt o' K V φ')
    (g : N ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ N') (hg : o.Preserves o' g) (hφ : closedBall 0 1 ⊆ φ.target)
    (hφ' : closedBall 0 1 ⊆ φ'.target)
    (hgφ : ∀ x ∈ closedBall (0 : Space) 1, g (φ.symm x) = φ'.symm x) :
    IsVisibleAt o (g ⁻¹' K) (g ⁻¹' V) φ := by
  intro _ hX
  have h1 : φ.symm '' hopfLink 1 = g ⁻¹' (φ'.symm '' hopfLink 1) := by
    ext x
    constructor
    · rintro ⟨v, hv, rfl⟩
      exact ⟨v, hv, (hgφ v (hopfLink_subset hv)).symm⟩
    · rintro ⟨v, hv, hvx⟩
      exact ⟨v, hv, g.injective ((hgφ v (hopfLink_subset hv)).trans hvx)⟩
  rw [h1, ← preimage_union] at hX
  let := OrbifoldSpace.map (𝓡 3) g.toHomeomorph
  obtain ⟨T, F, hT, htw, ⟨ψ, hψ, hψ', U, hU⟩, Y, j, hj, hj', hjF, hY⟩ := h (hX.map g)
  have h2 {x : N} (hx : x ∈ φ.source) (hx' : φ x ∈ ball 0 1) :
      g x ∈ φ'.source ∧ φ' (g x) = φ x := by
    have h3 := hgφ _ (ball_subset_closedBall hx')
    rw [φ.left_inv hx] at h3
    have h4 := hφ' (ball_subset_closedBall hx')
    rw [h3]
    exact ⟨φ'.map_target h4, φ'.right_inv h4⟩
  have h3 : unitPart φ = (unitPart φ').comap ⟨g, g.continuous⟩ := by
    ext x
    refine ⟨fun hx => ⟨(h2 hx.1 hx.2).1, ?_⟩, fun hx => ?_⟩
    · show φ' (g x) ∈ ball (0 : Space) 1
      rw [(h2 hx.1 hx.2).2]
      exact hx.2
    · have h4 : φ' (g x) ∈ ball 0 1 := hx.2
      have h5 := (hgφ _ (ball_subset_closedBall h4)).trans (φ'.left_inv hx.1)
      rw [← g.injective h5]
      have h6 := hφ (ball_subset_closedBall h4)
      exact ⟨φ.map_target h6, by rwa [mem_preimage, φ.right_inv h6]⟩
  refine ⟨T.comap g.toHomeomorph, F.comap g.toHomeomorph, MetricFrame.isOver_comap g hg (fun y hy =>
    (hX.isLocalDiffeomorphAt ((hX.mem_regular_iff y).1 hy)).mdifferentiableAt (by simp)) hT,
    fun x hx => F.isTwistedAt_comap _ (htw _ hx), ⟨_, ?_, ?_, _, F.isHopfBy_comap _ h3 hU⟩, Y,
    j.trans g.toHomeomorph.symm.toOpenPartialHomeomorph, by simp [hj], by simp [hj'],
    hjF.trans (F.agreesAlong_comap _), hY⟩
  · obtain ⟨Φ, hΦ⟩ := Manifold.exists_diffeomorph_opens (n := ∞) (j := g) (V := unitPart φ)
      (U := unitPart φ') (fun x _ => g.isLocalDiffeomorph x) g.injective.injOn (by
        rw [h3]
        exact image_preimage_eq (f := g) (unitPart φ' : Set N') g.surjective)
    have h4 : ψ ∘ Φ = fun x : unitPart φ => ψ ⟨g x, h3.le x.2⟩ :=
      funext fun x => congrArg ψ (Subtype.ext (hΦ x))
    exact h4 ▸ hψ.comp_diffeomorph Φ
  · have h4 (x : unitPart φ) := (h2 x.2.1 x.2.2).2
    exact ⟨fun x => h4 x ▸ hψ'.1 ⟨g x, h3.le x.2⟩, fun x => h4 x ▸ hψ'.2 ⟨g x, h3.le x.2⟩⟩

/-- **The ball of the Hopf link may be chosen.** -/
theorem IsVisibleAt.isVisible [T2Space N] [CompactSpace N] [ConnectedSpace N] {K V : Set N}
    (hw : IsWeb K V) {φ : OpenPartialHomeomorph N Space} (hφ : IsHopfBall o K φ)
    (h : IsVisibleAt o K V φ) : IsVisible o K V := fun φ' hφ' => by
  obtain ⟨g, hg, hgK, hgφ⟩ := hφ'.exists_diffeomorph hw.isClosed (isPreconnected_compl hw) hφ
  have h1 : IsVisibleAt o (g ⁻¹' K) (g ⁻¹' V) φ' :=
    h.of_diffeomorph g hg hφ'.closedBall_subset hφ.closedBall_subset hgφ
  rwa [hgK K Subset.rfl, hgK V hw.vertices_subset] at h1

end FurtherProofs.WebHomology
