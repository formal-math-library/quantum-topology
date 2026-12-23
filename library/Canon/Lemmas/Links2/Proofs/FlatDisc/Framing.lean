import Canon.Lemmas.DiscEmbedding.Framing.Unique
import Canon.Lemmas.Links2.Proofs.FlatDisc.Thickening
import Canon.Lemmas.TopManifold.FlatDiscFraming

/-!
# The two versions of the framed boundary of an immersed disc

One version asks that the tube of a flat disc and a normal framing of the immersed disc are isotopic
over the boundary circle, the other that their pushoffs are homotopic off the circle.  The first
implies the second.

## Main results

* `Published2.Links.FlatDisc.hasFramedBoundaryOf`
-/

open Metric Topology TopologicalFour Filter Set
open scoped Manifold ContDiff unitInterval

noncomputable section

namespace Published2.Links.FlatDisc

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 4) M]

/-- The point of the boundary of the closed disc over a point of the circle. -/
def rim (s : sphere (0 : Plane) 1) : {x : ClosedDisc // (𝓡∂ 2).IsBoundaryPoint x} :=
  ⟨disc ⟨s, sphere_subset_closedBall s.2⟩, (ClosedDisc.isBoundaryPoint_iff _).2
    ((norm_val_disc _).trans (mem_sphere_zero_iff_norm.1 s.2))⟩

theorem continuous_rim : Continuous rim :=
  (disc.continuous.comp (continuous_subtype_val.subtype_mk _)).subtype_mk _

/-- Tubes that are isotopic along their core have homotopic pushoffs. -/
theorem induceSameFramingIn {f : ClosedDisc → M} {e F : ClosedDisc × Plane → M} {δ : ℝ}
    (hδ : 0 < δ) (h : C(I × ({x : ClosedDisc // (𝓡∂ 2).IsBoundaryPoint x} ×
      closedBall (0 : Plane) δ), M)) (hemb : ∀ t, IsEmbedding fun p => h (t, p))
    (hbd : ∀ t p, h (t, p) ∈ (𝓡∂ 4).boundary M)
    (hcore : ∀ t p, (p.2 : Plane) = 0 → h (t, p) = f p.1.1) (h0 : ∀ p, h (0, p) = e (p.1.1, p.2))
    (h1 : ∀ p, h (1, p) = F (p.1.1, p.2)) :
    TopManifold.InduceSameFramingIn ((𝓡∂ 4).boundary M) (fun s v => e ((rim s).1, v))
      (fun s v => F ((rim s).1, v)) := by
  have hc t s : h (t, (rim s, ⟨0, mem_closedBall_self hδ.le⟩)) = f (rim s).1 := hcore t _ rfl
  have he s : e ((rim s).1, 0) = f (rim s).1 := (h0 (rim s, ⟨0, _⟩)).symm.trans (hc 0 s)
  have hF s : F ((rim s).1, 0) = f (rim s).1 := (h1 (rim s, ⟨0, _⟩)).symm.trans (hc 1 s)
  refine ⟨fun s => (he s).trans (hF s).symm, fun U hU hK => ?_⟩
  have hg : ∀ᶠ v in 𝓝 (0 : Plane), ∀ q ∈ (univ : Set (sphere (0 : Plane) 1 × I)),
      h (q.2, (rim q.1, clamp hδ v)) ∈ U := by
    refine isCompact_univ.eventually_forall_of_forall_eventually fun q _ => ?_
    have hcont : Continuous fun p : Plane × (sphere (0 : Plane) 1 × I) =>
        h (p.2.2, (rim p.2.1, clamp hδ p.1)) :=
      h.continuous.comp ((continuous_snd.comp continuous_snd).prodMk
        ((continuous_rim.comp (continuous_fst.comp continuous_snd)).prodMk
          ((continuous_clamp hδ).comp continuous_fst)))
    refine hcont.continuousAt.eventually (hU.mem_nhds ?_)
    change h (q.2, (rim q.1, clamp hδ 0)) ∈ U
    rw [clamp_of_mem hδ (mem_closedBall_self hδ.le), hc, ← he]
    exact hK ⟨q.1, rfl⟩
  filter_upwards [nhdsWithin_le_nhds hg, self_mem_nhdsWithin,
    nhdsWithin_le_nhds (closedBall_mem_nhds (0 : Plane) hδ)] with v hv hv0 hvδ
  rw [clamp_of_mem hδ hvδ] at hv
  refine ⟨⟨fun q => h (q.2, (rim q.1, ⟨v, hvδ⟩)), h.continuous.comp (continuous_snd.prodMk
    ((continuous_rim.comp continuous_fst).prodMk continuous_const))⟩,
    fun s => ⟨h0 _, h1 _⟩, fun q => ⟨⟨hv q trivial, hbd _ _⟩, ?_⟩⟩
  rintro ⟨s, hs⟩
  have h' := (hemb q.2).injective (((hc q.2 s).trans (he s).symm).trans hs)
  exact hv0 (congrArg (fun p : _ × closedBall (0 : Plane) δ => (p.2 : Plane)) h').symm

variable [IsManifold (𝓡∂ 4) ∞ M] [T2Space M]

/-- If the tube `e` of a flat disc and a normal framing of the immersed disc `f` in a smooth
4-manifold are isotopic over the boundary circle, then the flat disc has the framed boundary of the
immersed disc: the pushoffs of `e` and of any normal thickening of the disc are homotopic. -/
theorem hasFramedBoundaryOf {f : ClosedDisc → M} {e : ClosedDisc × Plane → M}
    (h : InducesSameFraming f e) {g : Plane → M}
    (hg : ∀ x : closedBall (0 : Plane) 1, g x = f (disc x)) :
    TopManifold.HasFramedBoundaryOf (e ∘ disc.prodCongr (.refl Plane)) g := by
  obtain ⟨F, hF, δ, hδ, h, hemb, hbd, hcore, h0, h1⟩ := h
  have hT := isNormalThickening hF hg
  have hr (s : sphere (0 : Plane) 1) : h (0, (rim s, ⟨0, mem_closedBall_self hδ.le⟩)) = g s :=
    (hcore 0 _ rfl).trans (hg ⟨s, sphere_subset_closedBall s.2⟩).symm
  have hinj : InjOn g (sphere 0 1) := fun x hx y hy hxy => by
    have h' := (hemb 0).injective (((hr ⟨x, hx⟩).trans hxy).trans (hr ⟨y, hy⟩).symm)
    have hd := disc.injective (congrArg (fun p : _ × closedBall (0 : Plane) δ => p.1.1) h')
    exact congrArg Subtype.val hd
  have hF' : (fun (s : sphere (0 : Plane) 1) v => F (toDisc s, v)) = fun s v => F ((rim s).1, v) :=
    funext fun s => congrArg (fun y v => F (y, v)) (toDisc_coe ⟨s, sphere_subset_closedBall s.2⟩)
  refine ⟨fun s => (h0 (rim s, ⟨0, _⟩)).symm.trans (hr s), ⟨_, hT⟩, fun G hG =>
    (DiscEmbedding.induceSameFramingIn_of_isNormalThickening hinj hG hT).trans ?_⟩
  rw [hF']
  exact (induceSameFramingIn hδ h hemb hbd hcore h0 h1).symm

end Published2.Links.FlatDisc
