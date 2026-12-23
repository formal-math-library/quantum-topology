/-
The 4-manifold of a boundary connected sum of relative 2-handlebodies.
-/
import Canon.Lemmas.FurtherNotions.HandlebodyManifold.BesideBody
import Canon.Lemmas.FurtherNotions.HandlebodyManifold.Union
import Mathlib.Analysis.SpecialFunctions.Sigmoid

/-!
# The total space of a boundary connected sum

The total space of `W.beside W'` is the boundary connected sum of total spaces `X` of `W` and `X'`
of `W'`: it consists of `X` and `X'`, as disjoint open subsets, and of a wall between them, which
lies in it as the half-space of dimension three lies in that of dimension four.

## Main results

* `FurtherNotions.RelativeHandlebody.Handlebody.isUnion_beside`: the two parts.
* `FurtherNotions.RelativeHandlebody.Handlebody.IsTotalSpace.exists_maps_beside`: this description.
* `FurtherNotions.RelativeHandlebody.Handlebody.IsTotalSpace.exists_beside`: given total spaces of the
  parts, the sum has a total space of this kind.
-/

open Set Function Metric Topology TopologicalSpace
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.RelativeHandlebody

open KirbySum

variable {s t s' t' : ℕ}

/-- Space is put into the slab of height `1`, the plane of the last two coordinates onto the surface
of the wall. -/
def flatten (s t : ℕ) : Space → Space :=
  warp (fun z x => x + KirbySum.wall s t z) Real.sigmoid

/-- The embedding of space in the slab preserves the orientation. -/
theorem isPositiveEmbedding_flatten (s t : ℕ) : IsPositiveEmbedding (flatten s t) :=
  isPositiveEmbedding_warp (contDiff_snd.add ((contDiff_wall s t).comp contDiff_fst))
    (fun z x => by simp) (contDiff_sigmoid.of_le (by simp)) fun z => by
      rw [Real.deriv_sigmoid]
      exact mul_pos (Real.sigmoid_pos z) (sub_pos.2 (Real.sigmoid_lt_one z))

/-- The distance from the wall, along the first axis, is the first coordinate before the embedding.
-/
theorem rightOfWall_flatten (p : Space) : rightOfWall s t (flatten s t p) = p 0 :=
  add_sub_cancel_right _ _

/-- Every point of the slab is in the image of space. -/
theorem exists_flatten_eq {p : Space} (hp : p 2 ∈ Ioo 0 1) : ∃ q, flatten s t q = p := by
  obtain ⟨z, hz⟩ := Real.range_sigmoid.ge hp
  refine ⟨!₂[rightOfWall s t p, p 1, z], ?_⟩
  ext i
  fin_cases i <;> simp [flatten, warp, hz, rightOfWall]

/-- Near a wall that meets no feet the 4-manifold of the 1-handles of a slab looks like the
half-space of dimension four near that of dimension three.  A closed set that does not meet the wall
can be avoided. -/
theorem Region.exists_wallChart {S : Region} (hS : ∀ p, p ∈ S.carrier ↔ p 2 ∈ Ioo 0 1)
    (hf : ∀ φ ∈ S.feet, ∀ b, ∀ v ∈ closedBall (0 : Space) 2, rightOfWall s t (φ b v) ≠ 0)
    {A : Set S.Body} (hA : IsClosed A) (hd : Disjoint (S.part (rightOfWall s t) 0) A) :
    ∃ (O : Opens (EuclideanHalfSpace 4)) (J : O → S.Body),
      {x | face x 0 = 0} ⊆ (O : Set (EuclideanHalfSpace 4)) ∧
      IsLocalDiffeomorph (𝓡∂ 4) (𝓡∂ 4) ∞ J ∧ Injective J ∧ (∀ x, J x ∉ A) ∧
      (∀ x : O, J x ∈ S.part (rightOfWall s t) (SignType.sign (face x.1 0))) ∧
      S.part (rightOfWall s t) 0 ⊆ range J := by
  have : T2Space (EuclideanHalfSpace 4) := IsEmbedding.subtypeVal.t2Space
  have hψ := isPositiveEmbedding_flatten s t
  have hc := continuous_thicken hψ.contDiff.continuous
  have hinj : Injective (thicken (flatten s t)) := fun x y e => by
    refine ext_face (hψ.injective ?_) ?_
    · rw [← face_thicken (flatten s t), e, face_thicken]
    · rw [← thicken_apply_zero (flatten s t), e, thicken_apply_zero]
  let N : Set (EuclideanHalfSpace 4) := ⋃ φ ∈ S.feet, ⋃ b, thicken (φ b) '' {v | ‖v.1‖ ≤ 2}
  have hN : IsClosed N := S.isFeet.finite.isClosed_biUnion fun φ hφ =>
    isClosed_iUnion_of_finite fun b => ((isCompact_halfBall 2).image
      (continuous_thicken (S.isFeet.contDiff φ hφ b).continuous)).isClosed
  have hU : IsOpen (Subtype.val '' (S.toBody ⁻¹' Aᶜ) : Set (EuclideanHalfSpace 4)) :=
    S.back.isOpen.isOpenMap_subtype_val _
      (hA.isOpen_compl.preimage Region.isOpenQuotientMap_toBody.continuous)
  let O : Opens (EuclideanHalfSpace 4) :=
    ⟨thicken (flatten s t) ⁻¹' (Nᶜ ∩ Subtype.val '' (S.toBody ⁻¹' Aᶜ)),
      (hN.isOpen_compl.inter hU).preimage hc⟩
  have hO : ∀ x : O, thicken (flatten s t) x ∈ S.back := fun x => by
    obtain ⟨y, -, e⟩ := x.2.2
    exact e ▸ y.2
  have hsign : ∀ x : EuclideanHalfSpace 4,
      rightOfWall s t (face (thicken (flatten s t) x)) = face x 0 := fun x => by
    rw [face_thicken, rightOfWall_flatten]
  have hwall : ∀ x : EuclideanHalfSpace 4, face x 0 = 0 → x ∈ O := fun x hx => by
    have hxN : thicken (flatten s t) x ∉ N := fun h => by
      simp only [N, mem_iUnion] at h
      obtain ⟨φ, hφ, b, v, hv, e⟩ := h
      refine hf φ hφ b _ (face_mem_closedBall hv) ?_
      rw [← face_thicken (φ b), e, hsign, hx]
    have hxb : thicken (flatten s t) x ∈ S.back := by
      refine ⟨?_, fun h => hxN ?_⟩
      · change face (thicken (flatten s t) x) ∈ S.carrier
        rw [face_thicken, hS]
        exact ⟨Real.sigmoid_pos _, Real.sigmoid_lt_one _⟩
      · simp only [N, mem_iUnion] at h ⊢
        obtain ⟨φ, hφ, b, v, hv, e⟩ := h
        exact ⟨φ, hφ, b, v, le_trans (b := (1 / 2 : ℝ)) hv (by norm_num), e⟩
    refine ⟨hxN, ⟨_, hxb⟩, fun h => disjoint_left.1 hd ?_ h, rfl⟩
    exact ⟨⟨_, hxb⟩, sign_eq_zero_iff.2 ((hsign x).trans hx), rfl⟩
  refine ⟨O, fun x => S.toBody ⟨thicken (flatten s t) x, hO x⟩, hwall, fun x => ?_,
    fun x y e => ?_, fun x => ?_, fun x => ?_, ?_⟩
  · have h1 : IsLocalDiffeomorphAt (𝓡∂ 4) (𝓡∂ 4) ∞
        (fun x : O => (⟨thicken (flatten s t) x, hO x⟩ : S.back)) x := by
      refine .of_comp_left ((hc.comp continuous_subtype_val).subtype_mk _).continuousAt
        (Manifold.isLocalDiffeomorph_subtype_val S.back _)
        ((Manifold.isLocalDiffeomorph_subtype_val O x).comp _ _ (isLocalDiffeomorphAt_thicken
          (Manifold.isLocalDiffeomorphAt_of_hasFDerivAt_bijective
            (.of_forall fun _ => hψ.contDiff.contDiffAt)
            (hψ.contDiff.differentiable (by simp) _).hasFDerivAt
            ((fderiv ℝ (flatten s t) _).toContinuousLinearEquivOfDetNeZero
              (hψ.det_pos _).ne').bijective)))
    exact h1.comp _ _ (Region.isLocalDiffeomorph_toBody _)
  · obtain e | ⟨φ, hφ, b, v, hv, e, -⟩ := Region.toBody_eq_toBody_iff.1 e
    · exact Subtype.ext (hinj e)
    · refine absurd ?_ x.2.1
      exact mem_biUnion hφ (mem_iUnion.2 ⟨b, v, hv.2.le, e.symm⟩)
  · obtain ⟨y, hy, e⟩ := x.2.2
    rwa [mem_preimage, show y = ⟨thicken (flatten s t) x, hO x⟩ from Subtype.ext e] at hy
  · exact ⟨_, congrArg SignType.sign (hsign x), rfl⟩
  · rintro _ ⟨y, hy, rfl⟩
    obtain ⟨q, hq⟩ := exists_flatten_eq (s := s) (t := t) ((hS _).1 y.2.1)
    have e : thicken (flatten s t) (behind q (y.1.1 0)) = y.1 :=
      ext_face (by rw [face_thicken, face_behind, hq])
        (by rw [thicken_apply_zero, behind_apply_zero, abs_of_nonneg y.1.2])
    have h0 : face (behind q (y.1.1 0)) 0 = 0 := by
      rw [← hsign, e]
      exact sign_eq_zero_iff.1 hy
    exact ⟨⟨_, hwall _ h0⟩, congrArg S.toBody (Subtype.ext e)⟩

namespace Handlebody

/-- A boundary connected sum consists of its two parts, on the two sides of the wall. -/
theorem isUnion_beside (W : Handlebody s t) (W' : Handlebody s' t') :
    IsUnion W W' (W.beside W') (putLeft s t W.height) (putRight s t W'.height) where
  body := W.isBodyEmbedding_putLeft W'.toOneHandlebody
  body' := W.isBodyEmbedding_putRight W'.toOneHandlebody
  front := W.isEmbedding_putLeft W'.toOneHandlebody
  front' := W.isEmbedding_putRight W'.toOneHandlebody
  disjoint := W.disjoint_range_bodyMap_beside _
  link_eq := rfl

variable {W : Handlebody s t} {W' : Handlebody s' t'}
  {X X' Y : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]
  [IsManifold (𝓡∂ 4) 1 X] [TopologicalSpace X'] [ChartedSpace (EuclideanHalfSpace 4) X']
  [IsManifold (𝓡∂ 4) 1 X'] [TopologicalSpace Y] [ChartedSpace (EuclideanHalfSpace 4) Y]
  [IsManifold (𝓡∂ 4) 1 Y] {o : Manifold.Orientation (𝓡∂ 4) X}
  {o' : Manifold.Orientation (𝓡∂ 4) X'} {oY : Manifold.Orientation (𝓡∂ 4) Y} {n n' : ℕ}
  {T : Fin n → Circle × EuclideanHalfSpace 3 → W.region.Body} {f : W.region.Body → X}
  {h : Fin n → ℂ × Kirby.UnknotZeroTrace.Disc → X}
  {T' : Fin n' → Circle × EuclideanHalfSpace 3 → W'.region.Body} {f' : W'.region.Body → X'}
  {h' : Fin n' → ℂ × Kirby.UnknotZeroTrace.Disc → X'} {k : (W.beside W').region.Body → Y}
  {l : Fin (n + n') → ℂ × Kirby.UnknotZeroTrace.Disc → Y}

/-- **The total space of a boundary connected sum** contains the total spaces of its parts as
disjoint open subsets.  The rest is a wall between them, near which the total space looks like the
half-space of dimension four near that of dimension three. -/
theorem IsTotalSpace.exists_maps_beside (hW : W.IsTotalSpace o T f h)
    (hW' : W'.IsTotalSpace o' T' f' h')
    (hY : (W.beside W').IsTotalSpace oY ((W.isUnion_beside W').tubes T T') k l) :
    ∃ (g : X → Y) (g' : X' → Y) (O : Opens (EuclideanHalfSpace 4)) (J : O → Y),
      IsLocalDiffeomorph (𝓡∂ 4) (𝓡∂ 4) ∞ g ∧ Injective g ∧ o.Preserves oY g ∧
      IsLocalDiffeomorph (𝓡∂ 4) (𝓡∂ 4) ∞ g' ∧ Injective g' ∧ o'.Preserves oY g' ∧
      Disjoint (range g) (range g') ∧
      {x | face x 0 = 0} ⊆ (O : Set (EuclideanHalfSpace 4)) ∧
      IsLocalDiffeomorph (𝓡∂ 4) (𝓡∂ 4) ∞ J ∧ Injective J ∧
      (∀ x : O, face x.1 0 < 0 → J x ∈ range g) ∧ (∀ x : O, 0 < face x.1 0 → J x ∈ range g') ∧
      J '' {x | face x.1 0 = 0} = (range g ∪ range g')ᶜ := by
  have hl := W.range_map_putLeft W'.toOneHandlebody
  have hr := W.range_map_putRight W'.toOneHandlebody
  have hrest := W.compl_range_union_range_beside W'.toOneHandlebody
  have hcut := W.isCut_rightOfWall W'.toOneHandlebody
  have hT := (W.isUnion_beside W').isHalfTubeFamily_tubes hW.isHalfTubeFamily hW'.isHalfTubeFamily
  obtain ⟨g, g', h1, h2, h3, h4, h5, h6, hg, hg', h7, h8, -, -⟩ :=
    (W.isUnion_beside W').exists_maps hW hW' hY
      ((hrest.le.trans (Region.part_zero_subset_closure rightOfWall_add (by decide))).trans
        (closure_mono hl.ge))
      ((hrest.le.trans (Region.part_zero_subset_closure rightOfWall_add (by decide))).trans
        (closure_mono hr.ge))
  have hd : Disjoint ((W.beside W').region.part (rightOfWall s t) 0)
      (attachingCircles ((W.isUnion_beside W').tubes T T')) := by
    rw [disjoint_left]
    intro x hx hx'
    refine hrest.ge hx ((attachingCircles_append.le hx').imp ?_ ?_) <;>
      exact fun h => image_subset_range _ _ h
  obtain ⟨O, J, h9, h10, h11, h12, h13, h14⟩ := Region.exists_wallChart (fun _ => Iff.rfl)
    (fun φ hφ b v hv => W.rightOfWall_foot_ne_zero W'.toOneHandlebody hφ b hv)
    hT.isClosed_attachingCircles hd
  refine ⟨g, g', O, k ∘ J, h1, h2, h3, h4, h5, h6, h7, h9,
    fun x => (h10 x).comp _ _ (hY.isTwoHandleAttachment.isLocalDiffeomorphAt _ (h12 x)),
    fun x y e => h11 (hY.isTwoHandleAttachment.injOn (h12 x) (h12 y) e), fun x hx => ?_,
    fun x hx => ?_, ?_⟩
  · obtain ⟨b, hb⟩ := hl.ge (sign_neg hx ▸ h13 x)
    refine ⟨f b, (hg b fun h => h12 x (attachingCircles_append.ge (Or.inl ⟨b, h, hb⟩))).trans ?_⟩
    exact congrArg k hb
  · obtain ⟨b, hb⟩ := hr.ge (sign_pos hx ▸ h13 x)
    refine ⟨f' b, (hg' b fun h => h12 x (attachingCircles_append.ge (Or.inr ⟨b, h, hb⟩))).trans ?_⟩
    exact congrArg k hb
  · refine (image_comp k J _).trans ((congrArg (k '' ·) ?_).trans h8.symm)
    refine Subset.antisymm ?_ fun y hy => ?_
    · rintro _ ⟨x, hx, rfl⟩
      exact hrest.ge (sign_eq_zero_iff.2 hx ▸ h13 x)
    · obtain ⟨x, rfl⟩ := h14 (hrest.le hy)
      refine ⟨x, sign_eq_zero_iff.1 (not_not.1 fun h => ?_), rfl⟩
      exact disjoint_left.1 (hcut.disjoint_part h) (h13 x) (hrest.le hy)

/-- The boundary connected sum has a total space with the half tubes of its parts. -/
theorem IsTotalSpace.exists_beside (hW : W.IsTotalSpace o T f h)
    (hW' : W'.IsTotalSpace o' T' f' h') :
    ∃ (Y : Type) (_ : TopologicalSpace Y) (_ : ChartedSpace (EuclideanHalfSpace 4) Y)
      (_ : IsManifold (𝓡∂ 4) ∞ Y) (_ : IsManifold (𝓡∂ 4) 1 Y) (_ : T2Space Y)
      (oY : Manifold.Orientation (𝓡∂ 4) Y) (k : (W.beside W').region.Body → Y)
      (l : Fin (n + n') → ℂ × Kirby.UnknotZeroTrace.Disc → Y),
      (W.beside W').IsTotalSpace oY ((W.isUnion_beside W').tubes T T') k l :=
  (W.isUnion_beside W').exists_isTotalSpace hW hW'

end Handlebody

end FurtherNotions.RelativeHandlebody

end
