import Canon.Lemmas.GordonLitherland.Branched.Cover
import Canon.Lemmas.Links3.Topology.BranchedDoubleCover

/-!
# Branched double covers of the ball

The proofs about the signature of a link use the properties `Knot.GordonLitherland.IsBranchedCover`
of a map `π` from a compact space to the closed ball.  A map is a double cover of the ball branched
along a closed subset `B`, in the sense of `Published3.IsBranchedDoubleCover`, exactly when it has
these properties, among them that it has no section near any point of `B`, and is proper, as every
map from a compact space.  The smooth double covers of the ball branched along surfaces, to which
the proofs apply the properties, are branched double covers in both senses.

## Main results

* `Published3.Links.BranchedCover.isBranchedDoubleCover_iff`: the two notions compared.
* `Published3.Links.BranchedCover.of_isBranchedDoubleCoverOfBall`: smooth double covers of the ball.
-/

open Set Metric Topology

namespace Published3.Links.BranchedCover

section Restrict

variable {M Y : Type*} [TopologicalSpace M] [TopologicalSpace Y] {S A : Set Y}

/-- A subset of `S`, seen in the subspace `S`. -/
private def preimageHomeomorph (h : A ⊆ S) : ((Subtype.val : S → Y) ⁻¹' A) ≃ₜ A where
  toFun x := ⟨x.1.1, x.2⟩
  invFun y := ⟨⟨y, h y.2⟩, y.2⟩
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- The restrictions over `A` of a map to `Y` with values in `S` and of the map to `S` are coverings
at the same time. -/
private theorem isCoveringMap_iff (h : A ⊆ S) (f : M → Y) (hf : ∀ q, f q ∈ S) :
    IsCoveringMap (((Subtype.val : S → Y) ⁻¹' A).restrictPreimage fun q => (⟨f q, hf q⟩ : S)) ↔
      IsCoveringMap (A.restrictPreimage f) :=
  (IsCoveringMap.homeomorph_comp_iff (preimageHomeomorph h)).symm

/-- A section over a subset of `S` is the same for the two maps. -/
private theorem exists_section_iff (h : A ⊆ S) (f : M → Y) (hf : ∀ q, f q ∈ S) [Nonempty M] :
    (∃ s : S → M, ContinuousOn s (Subtype.val ⁻¹' A) ∧
      ∀ x ∈ (Subtype.val : S → Y) ⁻¹' A, (⟨f (s x), hf _⟩ : S) = x) ↔
      ∃ s : Y → M, ContinuousOn s A ∧ ∀ y ∈ A, f (s y) = y := by
  constructor
  · rintro ⟨s, hs, h1⟩
    classical
    let t : Y → M := fun y => if h : y ∈ S then s ⟨y, h⟩ else Classical.arbitrary M
    have ht : ∀ y (hy : y ∈ S), t y = s ⟨y, hy⟩ := fun y hy => dif_pos hy
    have h2 : Continuous fun a : A => s ⟨a, h a.2⟩ :=
      hs.comp_continuous (by fun_prop) fun a => a.2
    exact ⟨t, continuousOn_iff_continuous_domRestrict.2 (h2.congr fun a => (ht a (h a.2)).symm),
      fun y hy => (congrArg f (ht y (h hy))).trans (congrArg Subtype.val (h1 ⟨y, h hy⟩ hy))⟩
  · rintro ⟨s, hs, h1⟩
    exact ⟨fun x => s x, hs.comp continuous_subtype_val.continuousOn fun _ hx => hx,
      fun x hx => Subtype.ext (h1 x hx)⟩

end Restrict

variable {M : Type*} [TopologicalSpace M] {π : M → EuclideanSpace ℝ (Fin 4)}
  {B : Set (EuclideanSpace ℝ (Fin 4))}

/-- **Branched double covers of the ball.** A map to the ball is a double cover branched along `B`
exactly when it has the properties that the proofs use, is proper and has no section near any point
of `B`. -/
theorem isBranchedDoubleCover_iff (hB : IsClosed B) (hB' : B ⊆ closedBall 0 1)
    (hπ : ∀ q, π q ∈ closedBall 0 1) :
    IsBranchedDoubleCover (fun q => (⟨π q, hπ q⟩ : closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1))
        (Subtype.val ⁻¹' B) ↔
      Knot.GordonLitherland.IsBranchedCover B π ∧ IsProperMap π ∧ ∀ b ∈ B, ∀ U ∈ 𝓝 b,
        ¬ ∃ s : EuclideanSpace ℝ (Fin 4) → M, ContinuousOn s (U ∩ (closedBall 0 1 \ B)) ∧
          ∀ y ∈ U ∩ (closedBall 0 1 \ B), π (s y) = y := by
  set p : M → closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 := fun q => ⟨π q, hπ q⟩ with hp
  have hA : (Subtype.val : closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 → _) ⁻¹'
      (closedBall 0 1 \ B) = (Subtype.val ⁻¹' B)ᶜ := by
    ext x
    simp
  have hfib : ∀ x, p ⁻¹' {x} = π ⁻¹' {(x : EuclideanSpace ℝ (Fin 4))} := fun x => by
    ext q
    simp [hp, Subtype.ext_iff]
  constructor
  · intro h
    have hloc : ∀ b ∈ B, ∀ U ∈ 𝓝 b,
        ¬ ∃ s : EuclideanSpace ℝ (Fin 4) → M, ContinuousOn s (U ∩ (closedBall 0 1 \ B)) ∧
          ∀ y ∈ U ∩ (closedBall 0 1 \ B), π (s y) = y := by
      intro b hb U hU hs
      have : Nonempty M := ⟨(h.2.2 ⟨b, hB' hb⟩ hb).1.exists.choose⟩
      refine (h.2.2 ⟨b, hB' hb⟩ hb).2 (Subtype.val ⁻¹' U)
        (continuous_subtype_val.continuousAt.preimage_mem_nhds hU) ?_
      have h1 := (exists_section_iff (A := U ∩ (closedBall 0 1 \ B))
        (inter_subset_right.trans sdiff_subset) π hπ).2 hs
      rwa [preimage_inter, hA, ← sdiff_eq] at h1
    refine ⟨⟨continuous_subtype_val.comp h.1.continuous, Subset.antisymm ?_ fun y hy => ?_, ?_,
      fun y hy => ?_, fun q q' hq hqq => ?_, hloc⟩, ?_, hloc⟩
    · rintro _ ⟨q, rfl⟩
      exact hπ q
    · obtain ⟨q, hq⟩ := BranchedDoubleCover.surjective h ⟨y, hy⟩
      exact ⟨q, congrArg Subtype.val hq⟩
    · refine (isCoveringMap_iff sdiff_subset π hπ).1
        (IsCoveringMapOn.isCoveringMap_restrictPreimage _ ?_)
      rw [hA]
      exact fun x hx => (h.2.1 x hx).to_isEvenlyCovered_preimage
    · have h1 := (h.2.1 ⟨y, hy.1⟩ hy.2).natCard_fiber
      rw [hfib] at h1
      simpa using h1
    · exact (h.2.2 (p q) hq).1.unique (Subtype.ext hqq) rfl
    · exact isClosed_closedBall.isClosedEmbedding_subtypeVal.isProperMap.comp h.1
  · rintro ⟨h, hpr, hloc⟩
    refine ⟨isProperMap_of_comp_of_inj (by fun_prop) continuous_subtype_val hpr
      Subtype.val_injective, fun x hx => ?_, fun b hb => ⟨?_, fun U hU => ?_⟩⟩
    · have h1 : IsCoveringMapOn p (Subtype.val ⁻¹' (closedBall 0 1 \ B)) := by
        have ho : IsOpen ((Subtype.val : closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 → _) ⁻¹'
            (closedBall 0 1 \ B)) := by
          rw [hA]
          exact (hB.preimage continuous_subtype_val).isOpen_compl
        exact .of_isCoveringMap_restrictPreimage _ ho (ho.preimage (by fun_prop))
          ((isCoveringMap_iff sdiff_subset π hπ).2 h.isCoveringMap)
      have h2 := h1 x (hA ▸ hx)
      have h3 : Nat.card (p ⁻¹' {x}) = 2 := by
        rw [hfib]
        exact h.natCard_fiber x ⟨x.2, hx⟩
      have := h2.1
      have e : p ⁻¹' {x} ≃ Fin 2 := (Nat.equivFinOfCardPos (by omega)).trans (finCongr h3)
      exact h2.of_fiber_homeomorph
        ⟨e, continuous_of_discreteTopology, continuous_of_discreteTopology⟩
    · obtain ⟨q, hq⟩ : (b : EuclideanSpace ℝ (Fin 4)) ∈ range π := by
        rw [h.range_eq]
        exact b.2
      exact ⟨q, Subtype.ext hq, fun q' hq' =>
        h.eq_of_mem q q' (hq ▸ hb) ((congrArg Subtype.val hq').trans hq.symm)⟩
    · rintro ⟨s, hs, h1⟩
      obtain ⟨V, hV, hVU⟩ := (mem_nhds_subtype _ _ _).1 hU
      have : Nonempty M := ⟨s b⟩
      have hsub : (Subtype.val : closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 → _) ⁻¹'
          (V ∩ (closedBall 0 1 \ B)) ⊆ U \ Subtype.val ⁻¹' B := fun x hx => ⟨hVU hx.1, hx.2.2⟩
      exact hloc b hb V hV ((exists_section_iff (inter_subset_right.trans sdiff_subset) π hπ).1
        ⟨s, hs.mono hsub, fun x hx => h1 x (hsub hx)⟩)

open scoped Manifold in
/-- The smooth double covers of the ball branched along surfaces satisfy both notions. -/
theorem of_isBranchedDoubleCoverOfBall [ChartedSpace (EuclideanHalfSpace 4) M]
    [IsManifold (𝓡∂ 4) 1 M] {o : Manifold.Orientation (𝓡∂ 4) M}
    (h : Manifold.IsBranchedDoubleCoverOfBall o π B) :
    Knot.GordonLitherland.IsBranchedCover B π ∧
      IsBranchedDoubleCover ((closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1).restrictPreimage π)
        {x | (x : EuclideanSpace ℝ (Fin 4)) ∈ B} :=
  ⟨h.isBranchedCover, BranchedDoubleCover.of_isBranchedDoubleCoverOfBall h⟩

end Published3.Links.BranchedCover
