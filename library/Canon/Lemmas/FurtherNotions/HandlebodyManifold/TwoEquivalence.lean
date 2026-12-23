/-
2-equivalent relative 2-handlebodies have diffeomorphic total spaces.
-/
import Canon.Lemmas.FurtherNotions.HandlebodyManifold.CancellingPair
import Canon.Lemmas.FurtherNotions.HandlebodyManifold.Existence
import Canon.Lemmas.FurtherNotions.HandlebodyManifold.Invariance
import Canon.Lemmas.FurtherNotions.HandlebodyManifold.Slide
import Canon.Lemmas.FurtherNotions.HandlebodyManifold.Uniqueness

/-!
# The total spaces of a relative 2-handlebody

The total space of a relative 2-handlebody is unique up to diffeomorphisms that preserve
orientation, so handlebodies with one common total space have the same total spaces.  Isotopies of
the handlebody, slides of one handle over another and cancelling pairs keep a common total space:
2-equivalent relative 2-handlebodies have the same total spaces.

## Main results

* `FurtherNotions.RelativeHandlebody.Handlebody.IsTotalSpace.exists_diffeomorph`: uniqueness.
* `FurtherNotions.RelativeHandlebody.Handlebody.TwoEquivalent.exists_isTotalSpace_iff`,
  `FurtherNotions.RelativeHandlebody.Handlebody.TwoEquivalent.exists_diffeomorph`: invariance under
  2-equivalence.
-/

open Set Function
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.RelativeHandlebody.Handlebody

variable {s t : ℕ} {W W' : Handlebody s t}
  {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold (𝓡∂ 4) 1 X]
  {X' : Type*} [TopologicalSpace X'] [ChartedSpace (EuclideanHalfSpace 4) X']
  [IsManifold (𝓡∂ 4) 1 X'] {o : Manifold.Orientation (𝓡∂ 4) X}
  {o' : Manifold.Orientation (𝓡∂ 4) X'} {n n' : ℕ}
  {T : Fin n → Circle × EuclideanHalfSpace 3 → W.region.Body} {f : W.region.Body → X}
  {k : Fin n → ℂ × Kirby.UnknotZeroTrace.Disc → X}

/-- **The total space is unique** up to diffeomorphisms that preserve orientation. -/
theorem IsTotalSpace.exists_diffeomorph (hX : W.IsTotalSpace o T f k)
    {T' : Fin n' → Circle × EuclideanHalfSpace 3 → W.region.Body} {f' : W.region.Body → X'}
    {k' : Fin n' → ℂ × Kirby.UnknotZeroTrace.Disc → X'} (hX' : W.IsTotalSpace o' T' f' k') :
    ∃ F : X ≃ₘ⟮𝓡∂ 4, 𝓡∂ 4⟯ X', o.Preserves o' F := by
  obtain ⟨F, -, hF⟩ := hX.isTwoHandleAttachment.exists_diffeomorph_of_bands hX.isHalfTubeFamily
    hX'.isHalfTubeFamily hX'.isTwoHandleAttachment (hX.link_eq.symm.trans hX'.link_eq) isOpen_univ
    (subset_univ _)
  exact ⟨F, hF _ _ _ hX.preservesAt hX'.preservesAt⟩

/-- An oriented 4-manifold that is diffeomorphic to a total space is a total space. -/
theorem IsTotalSpace.comp_diffeomorph (hX : W.IsTotalSpace o T f k) (F : X ≃ₘ⟮𝓡∂ 4, 𝓡∂ 4⟯ X')
    (hF : o.Preserves o' F) : W.IsTotalSpace o' T (F ∘ f) fun i => F ∘ k i where
  isHalfTubeFamily := hX.isHalfTubeFamily
  link_eq := hX.link_eq
  isTwoHandleAttachment := by
    have h := hX.isTwoHandleAttachment
    refine ⟨fun x hx => (h.isLocalDiffeomorphAt x hx).comp _ _ (F.isLocalDiffeomorph _),
      F.injective.comp_injOn h.injOn,
      fun i p => (h.handle_isLocalDiffeomorph i p).comp _ _ (F.isLocalDiffeomorph _),
      fun i u r v hr => congrArg F (h.handle_eq i u r v hr),
      fun i j v w e => h.cocore_injective i j v w (F.injective e), ?_⟩
    rw [image_comp, ← image_compl_eq (f := F) F.bijective, h.compl_image]
    ext x
    constructor
    · rintro ⟨_, ⟨i, v, rfl⟩, rfl⟩
      exact ⟨i, v, rfl⟩
    · rintro ⟨i, v, rfl⟩
      exact ⟨_, ⟨i, v, rfl⟩, rfl⟩
  preservesAt x hx := (hF (f x)).comp (hX.preservesAt x hx) (F.mdifferentiable (by simp) _)
    ((hX.isTwoHandleAttachment.isLocalDiffeomorphAt x hx).mdifferentiableAt (by simp))

/-- Relative 2-handlebodies with one common total space have the same total spaces. -/
theorem exists_isTotalSpace_iff_of_common
    (h : ∃ (Y : Type) (_ : TopologicalSpace Y) (_ : ChartedSpace (EuclideanHalfSpace 4) Y)
      (_ : IsManifold (𝓡∂ 4) 1 Y) (o : Manifold.Orientation (𝓡∂ 4) Y),
      (∃ n T f k, W.IsTotalSpace (n := n) o T f k) ∧ ∃ n T f k, W'.IsTotalSpace (n := n) o T f k) :
    (∃ n T f k, W.IsTotalSpace (n := n) o T f k) ↔ ∃ n T f k, W'.IsTotalSpace (n := n) o T f k := by
  obtain ⟨Y, _, _, _, oY, ⟨_, _, _, _, hY⟩, _, _, _, _, hY'⟩ := h
  constructor
  · rintro ⟨_, _, _, _, hX⟩
    obtain ⟨F, hF⟩ := hY.exists_diffeomorph hX
    exact ⟨_, _, _, _, hY'.comp_diffeomorph F hF⟩
  · rintro ⟨_, _, _, _, hX⟩
    obtain ⟨F, hF⟩ := hY'.exists_diffeomorph hX
    exact ⟨_, _, _, _, hY.comp_diffeomorph F hF⟩

/-- **2-equivalent relative 2-handlebodies have the same total spaces.** -/
theorem TwoEquivalent.exists_isTotalSpace_iff (h : W.TwoEquivalent W') :
    (∃ n T f k, W.IsTotalSpace (n := n) o T f k) ↔ ∃ n T f k, W'.IsTotalSpace (n := n) o T f k := by
  induction h with
  | rel W W' h =>
    obtain ⟨Y, _, _, _, _, _, oY, _, _, _, _, hY⟩ := W.exists_isTotalSpace
    refine exists_isTotalSpace_iff_of_common ⟨Y, _, _, ‹_›, oY, ⟨_, _, _, _, hY⟩, ?_⟩
    obtain h | h | h := h
    · obtain ⟨_, _, hY'⟩ := h.exists_isTotalSpace hY
      exact ⟨_, _, _, _, hY'⟩
    · obtain ⟨_, _, _, hY'⟩ := h.exists_isTotalSpace hY
      exact ⟨_, _, _, _, hY'⟩
    · obtain ⟨Z, _, _, _, _, _, oZ, _, _, _, _, hZ⟩ := W'.exists_isTotalSpace
      obtain ⟨F, hF⟩ := h.exists_diffeomorph hY hZ
      exact ⟨_, _, _, _, hZ.comp_diffeomorph F.symm hF.diffeomorph_symm⟩
  | refl W => exact Iff.rfl
  | symm W W' _ ih => exact ih.symm
  | trans W W' W'' _ _ ih ih' => exact ih.trans ih'

/-- **Invariance.**  The total spaces of 2-equivalent relative 2-handlebodies are diffeomorphic, by
diffeomorphisms that preserve orientation. -/
theorem TwoEquivalent.exists_diffeomorph (h : W.TwoEquivalent W') (hX : W.IsTotalSpace o T f k)
    {T' : Fin n' → Circle × EuclideanHalfSpace 3 → W'.region.Body} {f' : W'.region.Body → X'}
    {k' : Fin n' → ℂ × Kirby.UnknotZeroTrace.Disc → X'} (hX' : W'.IsTotalSpace o' T' f' k') :
    ∃ F : X ≃ₘ⟮𝓡∂ 4, 𝓡∂ 4⟯ X', o.Preserves o' F := by
  obtain ⟨_, _, _, _, hX⟩ := h.exists_isTotalSpace_iff.1 ⟨_, _, _, _, hX⟩
  exact hX.exists_diffeomorph hX'

end FurtherNotions.RelativeHandlebody.Handlebody

end
