import Canon.Lemmas.Links2.Punctures.Filled
import Canon.Other.Proofs.Lemmas.Manifold.EndDiscs.CapHomeomorph

/-!
# Capping the ends of a surface fills in its punctures

An end of a surface is cut off by a band round it, and a disc is glued onto the band. The result is
the surface with its punctures filled in: the discs contract the part that was cut off.

## Main definitions

* `Published2.Links.CappedEnds.punctures`: the punctures of a surface at its ends.

## Main results

* `Published2.Links.CappedEnds.exists_homeomorph_inner`: the capped surface is the outer part with
  the bands, with its punctures filled in.
* `Published2.Links.CappedEnds.exists_homeomorph_filled`: the capped surface is homeomorphic to the
  surface with its punctures filled in, by a map that is the identity outside discs round them.
-/

open Set Metric Function Topology TopologicalSpace Canon EndSystem
open scoped Manifold ContDiff

noncomputable section

namespace Published2.Links.CappedEnds

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  {ι κ : Type} (D : EndSystem F ι)

/-- The punctures of the surface, with the given coordinates at its ends. -/
def punctures : Punctures ℂ F ι where
  chart i v := D.coord i ⟨v.1, v.2.1⟩
  isOpenEmbedding_chart i := (D.isEndCoordinate i).isOpenEmbedding.comp <|
    (IsOpenEmbedding.of_comp_iff _ isOpen_ne.isOpenEmbedding_subtypeVal).1
      (puncturedBall ℂ).2.isOpenEmbedding_subtypeVal
  disjoint_range_chart i j h := (D.disjoint h).mono
    (range_subset_iff.2 fun _ => mem_range_self _) (range_subset_iff.2 fun _ => mem_range_self _)
  isClosed_image_chart i r hr := by
    have : (fun v : puncturedBall ℂ => D.coord i ⟨v.1, v.2.1⟩) '' {v | ‖v.1‖ ≤ r} =
        D.coord i '' {z | ‖(z : ℂ)‖ ≤ r} := by
      ext x
      constructor
      · rintro ⟨v, hv, rfl⟩
        exact ⟨_, hv, rfl⟩
      · rintro ⟨z, hz, rfl⟩
        exact ⟨⟨z, z.2, lt_of_le_of_lt hz hr⟩, hz, rfl⟩
    rw [this]
    exact (D.isEndCoordinate i).isClosed_image r

/-- The ends listed by another index set. -/
def reindex (e : κ ≃ ι) : EndSystem F κ where
  coord k := D.coord (e k)
  band k := D.band (e k)
  param k := D.param (e k)
  isEndCoordinate k := D.isEndCoordinate (e k)
  isEndBand k := D.isEndBand (e k)
  disjoint := D.disjoint.comp_of_injective e.injective
  isCompact_core := by
    rw [e.surjective.iUnion_comp fun i => endSet (D.coord i) (D.param i) (ball 0 1)]
    exact D.isCompact_core

variable [Fintype ι] [Fintype κ]

/-- The outer part with the bands does not depend on the order of the ends. -/
theorem inner_reindex (e : κ ≃ ι) : (reindex D e).inner = D.inner := by
  refine Opens.ext (congrArg₂ (· ∪ ·) (congrArg compl ?_) ?_)
  · exact e.surjective.iUnion_comp fun i => endSet (D.coord i) (D.param i) (closedBall 0 1)
  · exact e.surjective.iUnion_comp fun i => range (D.band i)

/-- The point of the band at an end with a given coordinate in the plane. -/
def bandPoint (i : ι) (z : ℂ) : D.inner :=
  ⟨D.band i (planeBandCoord z), D.range_band_subset_inner i (mem_range_self _)⟩

/-- Inside the disc at an end the outer part with the bands is the band. -/
theorem mem_range_band {i : ι} {a : D.inner}
    (ha : (a : F) ∈ endSet (D.coord i) (D.param i) (closedBall 0 1)) :
    (a : F) ∈ range (D.band i) := by
  rcases a.2 with h | h
  · exact absurd (mem_iUnion_of_mem i ha) h
  · obtain ⟨j, hj⟩ := mem_iUnion.1 h
    rwa [D.eq_of_mem_range (D.endSet_subset_range i _ ha) ((D.isEndBand j).range_subset hj)]

/-- The disc glued onto an end is an open subset of the plane. -/
theorem isOpenEmbedding_discPoint (i : ι) :
    IsOpenEmbedding fun v : ball (0 : ℂ) 1 => discPoint i (mem_ball_zero_iff.1 v.2) :=
  (IsOpenEmbedding.of_comp_iff _ (discs ι).2.isOpenEmbedding_subtypeVal).1 <|
    ((Homeomorph.addRight (3 * ((Fintype.equivFin ι i : ℕ) : ℂ))).trans
      planeCoord.symm.toHomeomorph).isOpenEmbedding.comp isOpen_ball.isOpenEmbedding_subtypeVal

variable [Nonempty ι] [Nonempty κ]

/-- The disc glued onto an end, in the capped surface. -/
def capDisc (i : ι) (v : ball (0 : ℂ) 1) : D.Capped :=
  OpenGluing.right (gluingMap D) (discPoint i (mem_ball_zero_iff.1 v.2))

/-- The disc is an open subset of the capped surface. -/
theorem isOpenEmbedding_capDisc (i : ι) : IsOpenEmbedding (capDisc D i) :=
  OpenGluing.isOpenEmbedding_right.comp (isOpenEmbedding_discPoint i)

/-- Without its centre the disc is the upper half of the band. -/
theorem capDisc_coe (i : ι) (v : puncturedBall ℂ) :
    capDisc D i ⟨v.1, mem_ball_zero_iff.2 v.2.2⟩ = D.outer (bandPoint D i v) := by
  have hs : discPoint i v.2.2 ∈ (gluingMap D).source := by
    simpa [gluingMap_source, discCoord_discPoint] using v.2.1
  refine (OpenGluing.left_eq_right_iff.2 ⟨hs, Subtype.ext ?_⟩).symm
  show D.band (index (discPoint i v.2.2)) (planeBandCoord (discCoord _)) = _
  rw [index_discPoint, discCoord_discPoint]
  rfl

/-- The punctures of the outer part of the surface with the bands. -/
def innerPunctures : Punctures ℂ D.inner ι where
  chart i v := bandPoint D i v
  isOpenEmbedding_chart i := by
    refine (IsOpenEmbedding.of_comp_iff _ (OpenGluing.isOpenEmbedding_left
      (Φ := gluingMap D))).1 ?_
    have : IsOpenEmbedding fun v : puncturedBall ℂ =>
        (⟨v.1, mem_ball_zero_iff.2 v.2.2⟩ : ball (0 : ℂ) 1) :=
      (IsOpenEmbedding.of_comp_iff _ isOpen_ball.isOpenEmbedding_subtypeVal).1
        (puncturedBall ℂ).2.isOpenEmbedding_subtypeVal
    exact (funext fun v => (capDisc_coe D i v) :
      capDisc D i ∘ _ = OpenGluing.left (gluingMap D) ∘ _) ▸ (isOpenEmbedding_capDisc D i).comp this
  disjoint_range_chart i j h := disjoint_left.2 <| by
    rintro _ ⟨v, rfl⟩ ⟨w, hw⟩
    have hw' : D.band j (planeBandCoord w) = D.band i (planeBandCoord v) := congrArg Subtype.val hw
    exact disjoint_left.1 (D.disjoint h) ((D.isEndBand i).range_subset (mem_range_self _))
      (hw' ▸ (D.isEndBand j).range_subset (mem_range_self _))
  isClosed_image_chart i r hr := by
    have hband := (D.isEndBand i).isAnnularBand
    have heq : ((fun v : puncturedBall ℂ => bandPoint D i v) '' {v | ‖v.1‖ ≤ r})ᶜ =
        Subtype.val ⁻¹' ((endSet (D.coord i) (D.param i) (closedBall 0 1))ᶜ ∪
          D.band i '' {x | r < ‖planeBandPoint x‖}) := by
      ext a
      constructor
      · intro ha
        by_cases h : (a : F) ∈ endSet (D.coord i) (D.param i) (closedBall 0 1)
        · obtain ⟨x, hx⟩ := mem_range_band D h
          refine Or.inr ⟨x, not_le.1 fun hxr => ha ⟨⟨planeBandPoint x, planeBandPoint_ne_zero x,
            hxr.trans_lt hr⟩, hxr, Subtype.ext ?_⟩, hx⟩
          exact (hband.comp_planeBandCoord_planeBandPoint x).trans hx
        · exact Or.inl h
      · rintro h ⟨v, hv, rfl⟩
        rcases h with h | ⟨x, hx, hxv⟩
        · exact h ((D.isEndBand i).upper_subset ⟨_, (planeBandCoord_pos v.2.1 v.2.2).le, rfl⟩)
        · have h1 := (hband.injective_mod _ _ hxv).1
          rw [mem_ofPred_eq, norm_planeBandPoint, h1, ← norm_planeBandPoint,
            planeBandPoint_bandCoord v.2.1] at hx
          exact hx.not_ge hv
    rw [← isOpen_compl_iff, heq]
    refine IsOpen.preimage continuous_subtype_val
      (((D.isEndBand i).isClosed_endSet (D.isEndCoordinate i)).isOpen_compl.union ?_)
    refine (isLocalDiffeomorph_of_bijective_mfderiv hband.contMDiff
      hband.bijective_mfderiv).isOpenMap _ (isOpen_lt continuous_const ?_)
    simp only [norm_planeBandPoint]
    fun_prop

/-- The surface capped in another order of the ends is the outer part with its punctures filled
in. -/
theorem exists_homeomorph_reindex (e : κ ≃ ι) :
    ∃ h : (innerPunctures D).Filled ≃ₜ (reindex D e).Capped,
      (∀ a, h ((innerPunctures D).inclusion a) =
          (reindex D e).outer ⟨a, (inner_reindex D e).ge a.2⟩) ∧
        ∀ k, h ((innerPunctures D).point (e k)) = (reindex D e).centre k := by
  have hin : IsOpenEmbedding fun a : D.inner =>
      (⟨a, (inner_reindex D e).ge a.2⟩ : (reindex D e).inner) :=
    (IsOpenEmbedding.of_comp_iff _ (reindex D e).inner.2.isOpenEmbedding_subtypeVal).1
      D.inner.2.isOpenEmbedding_subtypeVal
  have hr : range (fun a : D.inner => (reindex D e).outer ⟨a, (inner_reindex D e).ge a.2⟩) =
      range (reindex D e).outer :=
    Surjective.range_comp (g := (reindex D e).outer)
      fun a => ⟨⟨a, (inner_reindex D e).le a.2⟩, rfl⟩
  obtain ⟨h, h1, h2⟩ := (innerPunctures D).exists_homeomorph
    (OpenGluing.isOpenEmbedding_left.comp hin)
    (fun i => isOpenEmbedding_capDisc (reindex D e) (e.symm i))
    (fun i v => (capDisc_coe (reindex D e) (e.symm i) v).trans (congrArg _ (Subtype.ext (by
      show D.band (e (e.symm i)) _ = _
      rw [e.apply_symm_apply]
      rfl))))
    (fun i j hij => e.symm.injective ((reindex D e).centre_injective hij))
    ((congrArg compl hr).trans (by
      rw [range_outer, compl_compl]
      exact (e.symm.surjective.range_comp (reindex D e).centre).symm))
  refine ⟨h, h1, fun k => (h2 _ _).trans ?_⟩
  rw [e.symm_apply_apply]
  rfl

/-- The capped surface is the outer part with its punctures filled in. -/
theorem exists_homeomorph_inner : ∃ h : (innerPunctures D).Filled ≃ₜ D.Capped,
    (∀ a, h ((innerPunctures D).inclusion a) = D.outer a) ∧
      ∀ i, h ((innerPunctures D).point i) = D.centre i :=
  exists_homeomorph_reindex D (Equiv.refl ι)

section Filled

variable {F : Type} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  {ι : Type} (D : EndSystem F ι)

open Classical in
/-- The coordinate at an end, extended over the added point. -/
def endChart (i : ι) (z : ℂ) : (punctures D).Filled :=
  if hz : z = 0 then (punctures D).point i else (punctures D).inclusion (D.coord i ⟨z, hz⟩)

/-- Away from the centre it is the coordinate at the end. -/
theorem endChart_of_ne (i : ι) (z : {z : ℂ // z ≠ 0}) :
    endChart D i z = (punctures D).inclusion (D.coord i z) :=
  dif_neg z.2

/-- Near the centre it is the glued disc. -/
theorem endChart_of_norm_lt (i : ι) (v : ball (0 : ℂ) 1) :
    endChart D i v = (punctures D).disc i v := by
  by_cases hv : (v : ℂ) = 0
  · rw [(punctures D).disc_zero i hv]
    exact dif_pos hv
  · rw [(punctures D).disc_of_ne_zero i hv]
    exact dif_neg hv

/-- The extended coordinate is an open embedding of the plane. -/
theorem isOpenEmbedding_endChart (i : ι) : IsOpenEmbedding (endChart D i) := by
  refine IsLocalHomeomorph.isOpenEmbedding_of_injective
    (isLocalHomeomorph_iff_isOpenEmbedding_restrict.2 fun z => ?_) fun z w h => ?_
  · by_cases hz : z = 0
    · exact ⟨ball 0 1, isOpen_ball.mem_nhds (by simp [hz]),
        (funext fun v => (endChart_of_norm_lt D i v).symm :
          (punctures D).disc i = (ball 0 1).domRestrict (endChart D i)) ▸
          (punctures D).isOpenEmbedding_disc i⟩
    · exact ⟨{z | z ≠ 0}, isOpen_ne.mem_nhds hz,
        (funext fun v => (endChart_of_ne D i v).symm :
          (punctures D).inclusion ∘ D.coord i = {z | z ≠ 0}.domRestrict (endChart D i)) ▸
          (punctures D).isOpenEmbedding_inclusion.comp (D.isEndCoordinate i).isOpenEmbedding⟩
  · by_cases hz : z = 0 <;> by_cases hw : w = 0
    · rw [hz, hw]
    · rw [endChart, endChart, dif_pos hz, dif_neg hw] at h
      exact absurd h.symm ((punctures D).inclusion_ne_point _ _)
    · rw [endChart, endChart, dif_neg hz, dif_pos hw] at h
      exact absurd h ((punctures D).inclusion_ne_point _ _)
    · rw [endChart, endChart, dif_neg hz, dif_neg hw] at h
      exact congrArg Subtype.val ((D.isEndCoordinate i).isOpenEmbedding.injective
        ((punctures D).inclusion_injective h))

/-- The coordinates at different ends are disjoint. -/
theorem eq_of_endChart_eq {i j : ι} {z w : ℂ} (h : endChart D i z = endChart D j w) : i = j := by
  by_cases hz : z = 0 <;> by_cases hw : w = 0
  · rw [endChart, endChart, dif_pos hz, dif_pos hw] at h
    exact (punctures D).point_injective h
  · rw [endChart, endChart, dif_pos hz, dif_neg hw] at h
    exact absurd h.symm ((punctures D).inclusion_ne_point _ _)
  · rw [endChart, endChart, dif_neg hz, dif_pos hw] at h
    exact absurd h ((punctures D).inclusion_ne_point _ _)
  · rw [endChart, endChart, dif_neg hz, dif_neg hw] at h
    have h' := (punctures D).inclusion_injective h
    exact D.eq_of_mem_range ⟨_, h'⟩ (mem_range_self _)

/-- **Capping the ends is filling in the punctures.** The surface with a disc glued onto each of its
ends is homeomorphic to the surface with its punctures filled in, by a homeomorphism that is the
identity outside discs round the punctures and carries the centres of the discs to the added
points. -/
theorem exists_homeomorph_filled [Fintype ι] [Nonempty ι] [T2Space F] [IsManifold (𝓡 2) ∞ F] :
    ∃ h : D.Capped ≃ₜ (punctures D).Filled,
      (∀ a : D.inner, (a : F) ∉ ⋃ i, endSet (D.coord i) (D.param i) (ball 0 1) →
        h (D.outer a) = (punctures D).inclusion a) ∧
      ∀ i, h (D.centre i) = (punctures D).point i := by
  classical
  set P := punctures D
  have : T2Space P.Filled := P.t2Space
  let V : Finset P.Filled := Finset.univ.image P.point
  let e : ι ≃ ↥V := Equiv.ofBijective
    (fun i => ⟨P.point i, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩)
    ⟨fun i j h => P.point_injective (congrArg Subtype.val h), fun ⟨v, hv⟩ => by
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hv
      exact ⟨i, rfl⟩⟩
  have he : ∀ v, P.point (e.symm v) = v := fun v => congrArg Subtype.val (e.apply_symm_apply v)
  have hV : range P.inclusion = ((V : Set P.Filled)ᶜ : Set P.Filled) := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩ hy
      obtain ⟨i, -, hi⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hy)
      exact P.inclusion_ne_point x i hi.symm
    · intro hy
      exact (P.exists_inclusion_or_point y).resolve_right fun ⟨i, hi⟩ =>
        hy (Finset.mem_coe.2 (Finset.mem_image.2 ⟨i, Finset.mem_univ i, hi⟩))
  let h : F ≃ₜ ((V : Set P.Filled)ᶜ : Set P.Filled) :=
    P.isOpenEmbedding_inclusion.toHomeomorph.trans (Homeomorph.setCongr hV)
  have : Nonempty ↥V := e.nonempty_congr.1 ‹_›
  obtain ⟨Θ, h1, h2⟩ := (reindex D e.symm).exists_capped_homeomorph (h := h)
    (c := fun v => endChart D (e.symm v))
    ⟨fun v => isOpenEmbedding_endChart D _, fun v => (dif_pos rfl).trans (he v),
      fun v w hvw => disjoint_left.2 fun _ ⟨z, hz⟩ ⟨z', hz'⟩ =>
        hvw (e.symm.injective (eq_of_endChart_eq D (hz.trans hz'.symm))),
      fun v z => (endChart_of_ne D _ z).symm⟩
  obtain ⟨Ψ, h3, h4⟩ := exists_homeomorph_reindex D e.symm
  obtain ⟨Ψ', h3', h4'⟩ := exists_homeomorph_inner D
  refine ⟨Ψ'.symm.trans (Ψ.trans Θ), fun a ha => ?_, fun i => ?_⟩
  · have : Ψ'.symm (D.outer a) = (innerPunctures D).inclusion a :=
      Ψ'.symm_apply_eq.2 (h3' a).symm
    rw [Homeomorph.trans_apply, Homeomorph.trans_apply, this, h3]
    refine h1 _ fun h => ha ?_
    rwa [← e.symm.surjective.iUnion_comp fun i => endSet (D.coord i) (D.param i) (ball 0 1)]
  · have : Ψ'.symm (D.centre i) = (innerPunctures D).point i := Ψ'.symm_apply_eq.2 (h4' i).symm
    have h5 := h4 (e i)
    rw [e.symm_apply_apply] at h5
    rw [Homeomorph.trans_apply, Homeomorph.trans_apply, this, h5, h2]
    rfl

end Filled

end Published2.Links.CappedEnds

end
