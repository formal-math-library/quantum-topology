/-
Homeomorphisms of hyperbolic space over an orientable manifold.
-/
import Canon.Lemmas.Hyperbolic.Orientation.Local

/-!
# Lifts of the identity of an orientable manifold

A homeomorphism of hyperbolic space that commutes with a local homeomorphism to an orientable
3-manifold without boundary, such as a deck transformation of a covering, preserves the standard
orientation: the local homeomorphism carries the standard class to one of the two orientations
everywhere, and a degree `-1` would exchange them.

## Main results

* `Hyperbolic.preservesStandardOrientation_of_comp_eq`
-/

noncomputable section

open Set Filter Topology TopManifold FiniteTypeFoundations.LocalDegree

namespace Hyperbolic

variable {W : Type} [TopologicalSpace W]

/-- **Deck transformations over an orientable manifold preserve orientation.** -/
theorem preservesStandardOrientation_of_comp_eq (hW : IsTopologicalManifold 3 W)
    (o : TopManifold.Orientation 3 W) (hint : manifoldInterior 3 W = univ)
    {q : UpperHalfSpace → W} (hq : IsLocalHomeomorph q) (F : UpperHalfSpace ≃ₜ UpperHalfSpace)
    (h : ∀ x, q (F x) = q x) :
    PreservesStandardOrientation (coordMap F) (range UpperHalfSpace.coordinates) := by
  have := hW.t2Space
  have := regularSpace_of_manifold hW
  have hν : IsFamilyOn (localClass o) univ := hint ▸ isFamilyOn_localClass o hW
  have hc := isOpenEmbedding_coordinates
  set R : Set E3 := range UpperHalfSpace.coordinates
  let e := hc.toOpenPartialHomeomorph UpperHalfSpace.coordinates
  have : Nonempty UpperHalfSpace := ⟨UpperHalfSpace.mk 0 1 one_pos⟩
  set Q : E3 → W := fun v => q (e.symm v) with hQ
  have hQc : ∀ p : UpperHalfSpace, Q p.coordinates = q p := fun p =>
    congrArg q (hc.toOpenPartialHomeomorph_left_inv _)
  -- near every point one of the two orientations is carried
  have hloc : ∀ v ∈ R, ∃ U ⊆ R, IsOpen U ∧ v ∈ U ∧
      ((∀ u ∈ U, Carries stdClass (localClass o) Q u) ∨
        ∀ u ∈ U, Carries stdClass (-localClass o) Q u) := by
    rintro _ ⟨p, rfl⟩
    obtain ⟨f, hpf, hfq⟩ := hq p
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 (hc.isOpenMap _ f.open_source) p.coordinates
      (mem_image_of_mem _ hpf)
    have hsub : Metric.ball p.coordinates r ⊆ R := hball.trans (image_subset_range _ _)
    refine ⟨_, hsub, Metric.isOpen_ball, Metric.mem_ball_self hr,
      carries_or_carries_neg (isFamilyOn_stdClass.mono Metric.isOpen_ball (subset_univ _)) hν
        (convex_ball _ _).isPreconnected ?_ (mapsTo_univ _ _)⟩
    have hmem : ∀ u ∈ Metric.ball p.coordinates r, e.symm u ∈ f.source := fun u hu => by
      obtain ⟨x, hx, rfl⟩ := hball hu
      rwa [hc.toOpenPartialHomeomorph_left_inv]
    let g : ↥(Metric.ball p.coordinates r) → f.source := fun u => ⟨e.symm u, hmem u u.2⟩
    have hgi : IsOpenEmbedding (fun u => UpperHalfSpace.coordinates (g u : UpperHalfSpace)) := by
      rw [show (fun u => UpperHalfSpace.coordinates (g u : UpperHalfSpace)) = Subtype.val from
        funext fun u => hc.toOpenPartialHomeomorph_right_inv _ (hsub u.2)]
      exact Metric.isOpen_ball.isOpenEmbedding_subtypeVal
    rw [show (Metric.ball p.coordinates r).domRestrict Q = (f.source.domRestrict f) ∘ g from
      funext fun u => congrFun hfq _]
    exact f.isOpenEmbedding_restrict.comp (IsOpenEmbedding.of_comp _
      f.open_source.isOpenEmbedding_subtypeVal (IsOpenEmbedding.of_comp _ hc hgi))
  -- hence one of them everywhere
  have hglob : ∃ s : ClassFamily 3 W, (∀ w, s w ≠ -s w) ∧ ∀ v ∈ R, Carries stdClass s Q v := by
    let P : Set UpperHalfSpace := {p | Carries stdClass (localClass o) Q p.coordinates}
    have hopen : ∀ (s : ClassFamily 3 W), (s = localClass o ∨ s = -localClass o) →
        IsOpen {p : UpperHalfSpace | Carries stdClass s Q p.coordinates} := by
      intro s hs
      refine isOpen_iff_mem_nhds.2 fun p hp => ?_
      obtain ⟨U, -, hU, hpU, hor⟩ := hloc _ ⟨p, rfl⟩
      refine mem_of_superset ((hU.preimage hc.continuous).mem_nhds hpU) fun p' hp' => ?_
      have key : ∀ s', (∀ u ∈ U, Carries stdClass s' Q u) →
          (s' = localClass o ∨ s' = -localClass o) → Carries stdClass s Q p'.coordinates := by
        intro s' hs' hs''
        have e1 := (hs' _ hpU).unique hp
        have hne := hν.ne_neg (mem_univ (Q p.coordinates))
        have : s' = s := by
          rcases hs with rfl | rfl <;> rcases hs'' with rfl | rfl <;> first
            | rfl
            | exact absurd e1 hne
            | exact absurd e1.symm hne
        exact this ▸ hs' _ hp'
      rcases hor with h' | h'
      · exact key _ h' (.inl rfl)
      · exact key _ h' (.inr rfl)
    have hclosed : IsClosed P := by
      rw [← isOpen_compl_iff]
      rw [show Pᶜ = {p : UpperHalfSpace | Carries stdClass (-localClass o) Q p.coordinates} from ?_]
      · exact hopen _ (.inr rfl)
      ext p
      refine ⟨fun hp => ?_, fun hp hp' => hν.ne_neg (mem_univ _) (hp'.unique hp)⟩
      obtain ⟨U, -, -, hpU, h' | h'⟩ := hloc _ ⟨p, rfl⟩
      · exact absurd (h' _ hpU) hp
      · exact h' _ hpU
    rcases isClopen_iff.1 ⟨hclosed, hopen _ (.inl rfl)⟩ with hP | hP
    · refine ⟨-localClass o, fun w hw => hν.ne_neg (mem_univ w) ?_, ?_⟩
      · have := congrArg Neg.neg hw
        simpa using this
      rintro _ ⟨p, rfl⟩
      obtain ⟨U, -, -, hpU, h' | h'⟩ := hloc _ ⟨p, rfl⟩
      · exact absurd (show p ∈ P from h' _ hpU) (by rw [hP]; exact notMem_empty p)
      · exact h' _ hpU
    · exact ⟨localClass o, fun w => hν.ne_neg (mem_univ w), by
        rintro _ ⟨p, rfl⟩; exact hP.ge (mem_univ p)⟩
  obtain ⟨s, hs, hsQ⟩ := hglob
  -- the degree
  obtain ⟨hFc, hFi⟩ := continuousOn_injOn_coordMap F.continuous F.injective
  refine (preservesStandardOrientation_iff hc.isOpen_range hFc hFi).2 ?_
  obtain ⟨d, hd | hd, hdeg⟩ := exists_mapDegree hc.isOpen_range
    (isPreconnected_range hc.continuous) hFc hFi <;> subst hd
  · intro u hu
    simpa using hdeg u hu
  exfalso
  set p : UpperHalfSpace := UpperHalfSpace.mk 0 1 one_pos
  have h1 := hdeg _ ⟨p, rfl⟩
  rw [neg_one_smul] at h1
  have h2 : Carries stdClass (-s) (Q ∘ coordMap F) p.coordinates :=
    h1.comp (by rw [coordMap_apply]; exact (hsQ _ ⟨F p, rfl⟩).neg)
  have h3 : Carries stdClass (-s) Q p.coordinates := h2.congr (by
    filter_upwards [hc.isOpen_range.mem_nhds ⟨p, rfl⟩] with v hv
    obtain ⟨x, rfl⟩ := hv
    rw [Function.comp_apply, coordMap_apply, hQc, hQc, h])
  exact hs _ ((hsQ _ ⟨p, rfl⟩).unique h3)

end Hyperbolic

end
