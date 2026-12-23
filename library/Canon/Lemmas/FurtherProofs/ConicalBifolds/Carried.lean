/-
Bifolds which are given near their singular points.
-/
import Canon.Lemmas.FurtherProofs.BifoldPart.Atlas
import Canon.Lemmas.FurtherProofs.ConicalBifolds.Germs

/-!
# Bifolds which are given near their singular points

An open set of a bifold is embedded in a manifold, and its singular points go to the singular points
of a bifold there.  Then the manifold is a second bifold, with the same singular points, so that the
embedding is an isomorphism near each point.

## Main result

* `FoamBifolds.exists_isIsoAt_of_injOn`
-/

open scoped Manifold ContDiff Topology
open Set Filter InstantonWeb FurtherProofs.FoamMaps

noncomputable section

namespace FoamBifolds

variable {n : ℕ} {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E']
  [NormedSpace ℝ E'] {H H' : Type*} [TopologicalSpace H] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} {I' : ModelWithCorners ℝ E' H'} {M : Type} {M' : Type*}
  [TopologicalSpace M] [ChartedSpace H M] [TopologicalSpace M'] [ChartedSpace H' M'] {S : Set M}
  {S' : Set M'} [CompleteSpace E] [IsManifold I ∞ M]

/-- **Bifolds which are given near their singular points** by an embedding of another bifold. -/
theorem exists_isIsoAt_of_injOn (A : BifoldAtlas n I M S) (A' : BifoldAtlas n I' M' S')
    {f : M' → M} {W : Set M'} (hW : IsOpen W) (hf : InjOn f W)
    (hf' : ∀ p ∈ W, IsLocalDiffeomorphAt I' I ∞ f p) (hS : ∀ p ∈ W, f p ∈ S ↔ p ∈ S')
    (hSW : S ⊆ f '' W) : ∃ B : BifoldAtlas n I M S, ∀ p ∈ W, A'.IsIsoAt B f p := by
  have hSc : IsClosed S := isOpen_compl_iff.1 (FurtherProofs.BifoldPart.regularPart A).isOpen
  let T : A'.Index ⊕ A.Index → Finset (Fin n) := Sum.elim A'.axes A.axes
  let D : A'.Index ⊕ A.Index → Set (Coord n) :=
    Sum.elim (fun i => A'.domain i ∩ A'.chart i ⁻¹' W) fun i => A.domain i ∩ A.chart i ⁻¹' Sᶜ
  let c : A'.Index ⊕ A.Index → Coord n → M := Sum.elim (fun i => f ∘ A'.chart i) A.chart
  have h (k) : IsBifoldChart I S (T k) (D k) (c k) := by
    obtain i | i := k
    · refine isBifoldChart_of_injOn A' i ((A'.continuousOn_chart i).isOpen_inter_preimage
        (A'.isOpen_domain i) hW) inter_subset_left (fun s hs x hx => ?_) (hf.mono ?_)
          (fun x hx => hf' _ hx.2) fun x hx => hS _ hx.2
      · have h1 := A'.stable_domain i s hs hx.1
        exact ⟨h1, mem_preimage.2 ((A'.chart_eq_iff i x hx.1 _ h1).2 ⟨s, hs, rfl⟩ ▸ hx.2)⟩
      · exact image_subset_iff.2 inter_subset_right
    · refine (isBifoldChart_chart A i).mono ((A.continuousOn_chart i).isOpen_inter_preimage
        (A.isOpen_domain i) hSc.isOpen_compl) (fun s hs x hx => ?_) inter_subset_left
      have h1 := A.stable_domain i s hs hx.1
      exact ⟨h1, mem_preimage.2 ((A.chart_eq_iff i x hx.1 _ h1).2 ⟨s, hs, rfl⟩ ▸ hx.2)⟩
  have hl (k l x y) (hx : x ∈ D k) (hy : y ∈ D l) (e : c k x = c l y) :
      IsGermEquiv (c k) x (c l) y := by
    by_cases hxS : c k x ∈ S
    · obtain i | i := k
      · obtain j | j := l
        · obtain ⟨ψ, rfl, hψ, hc⟩ := BifoldAtlas.exists_isLocalDiffeomorphAt hx.1 hy.1
            (hf hx.2 hy.2 e)
          exact ⟨ψ, rfl, hψ, hc.mono fun r hr => congrArg f hr⟩
        · exact (hy.2 (mem_of_eq_of_mem e.symm hxS)).elim
      · exact (hx.2 hxS).elim
    · exact isGermEquiv_of_isLocalDiffeomorphAt ((h k).isLocalDiffeomorphAt hSc hx hxS)
        ((h l).isLocalDiffeomorphAt hSc hy (e ▸ hxS)) e
  refine ⟨{
    Index := A'.Index ⊕ A.Index
    axes := T
    card_axes := fun k => (h k).card_axes
    domain := D
    isOpen_domain := fun k => (h k).isOpen_domain
    stable_domain := fun k => (h k).stable_domain
    chart := c
    continuousOn_chart := fun k => (h k).continuousOn
    isOpen_image := fun k => (h k).isOpen_image
    chart_eq_iff := fun k => (h k).eq_iff
    chart_mem_iff := fun k => (h k).mem_iff
    exists_chart := fun p => ?_
    contMDiffAt_chart := fun k => (h k).contMDiffAt
    bijective_mfderiv := fun k => (h k).bijective_mfderiv
    exists_lift := fun k l x hx y hy e => ?_ }, fun p hp => ?_⟩
  · by_cases hp : p ∈ S
    · obtain ⟨q, hq, rfl⟩ := hSW hp
      obtain ⟨i, x, hx, rfl⟩ := A'.exists_chart q
      exact ⟨.inl i, x, ⟨hx, hq⟩, rfl⟩
    · obtain ⟨i, x, hx, rfl⟩ := A.exists_chart p
      exact ⟨.inr i, x, ⟨hx, hp⟩, rfl⟩
  · obtain ⟨ψ, rfl, hψ, hc⟩ := hl k l x y hx hy e
    obtain ⟨U, hU, hxU, hUD, hm, hs, he⟩ := IsChangeAt.exists_isOpen ⟨hy, hψ, hc⟩
      (h k).isOpen_domain (h l).isOpen_domain hx
    exact ⟨U, ψ, hU, hxU, hUD, rfl, hm, hs, he⟩
  · obtain ⟨i, x, hx, rfl⟩ := A'.exists_chart p
    exact ⟨i, .inl i, id, x, hx, rfl, ⟨hx, hp⟩, (Diffeomorph.refl _ _ _).isLocalDiffeomorph x,
      .of_forall fun _ => rfl⟩

end FoamBifolds
