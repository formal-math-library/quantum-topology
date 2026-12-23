/-
2-handles attached in two stages.
-/
import Canon.Lemmas.FurtherNotions.HandlebodyManifold.AttachmentMap

/-!
# Attaching 2-handles in two stages

Let 2-handles be attached to a 4-manifold `B` along half tubes `T`, and let `S` be half tubes in `B`
off `T`.  They are half tubes in the new 4-manifold as well, and attaching 2-handles along them
there is the same as attaching all the handles at once.

## Main results

* `FurtherNotions.RelativeHandlebody.IsTwoHandleAttachment.isHalfTubeFamily_comp`: the half tubes `S`.
* `FurtherNotions.RelativeHandlebody.IsTwoHandleAttachment.append`: two stages are one.
-/

open Set Function Metric Topology
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.RelativeHandlebody

variable {B : Type*} [TopologicalSpace B] [ChartedSpace (EuclideanHalfSpace 4) B]
  {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]
  {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanHalfSpace 4) Y] {n m : ℕ}
  {T : Fin n → Circle × EuclideanHalfSpace 3 → B} {S : Fin m → Circle × EuclideanHalfSpace 3 → B}

omit [TopologicalSpace B] [ChartedSpace (EuclideanHalfSpace 4) B] in
/-- The attaching circles of two families of half tubes together are those of both. -/
theorem attachingCircles_fin_append :
    attachingCircles (Fin.append T S) = attachingCircles T ∪ attachingCircles S := by
  ext x
  constructor
  · rintro ⟨i, u, h⟩
    induction i using Fin.addCases with
    | left i => exact Or.inl ⟨i, u, by rwa [Fin.append_left] at h⟩
    | right j => exact Or.inr ⟨j, u, by rwa [Fin.append_right] at h⟩
  · rintro (⟨i, u, h⟩ | ⟨j, u, h⟩)
    · exact ⟨Fin.castAdd m i, u, by rwa [Fin.append_left]⟩
    · exact ⟨Fin.natAdd n j, u, by rwa [Fin.append_right]⟩

namespace IsHalfTubeFamily

/-- The first part of a family of half tubes is a family of half tubes. -/
theorem left (h : IsHalfTubeFamily (Fin.append T S)) : IsHalfTubeFamily T where
  isLocalDiffeomorph i := by simpa using h.isLocalDiffeomorph (Fin.castAdd m i)
  injective i j p q e := by
    have := h.injective (Fin.castAdd m i) (Fin.castAdd m j) p q (by simpa using e)
    exact ⟨Fin.castAdd_injective _ _ this.1, this.2⟩

/-- The second part of a family of half tubes is a family of half tubes. -/
theorem right (h : IsHalfTubeFamily (Fin.append T S)) : IsHalfTubeFamily S where
  isLocalDiffeomorph i := by simpa using h.isLocalDiffeomorph (Fin.natAdd n i)
  injective i j p q e := by
    have := h.injective (Fin.natAdd n i) (Fin.natAdd n j) p q (by simpa using e)
    exact ⟨Fin.natAdd_injective _ _ this.1, this.2⟩

/-- The two parts of a family of half tubes are disjoint. -/
theorem left_ne_right (h : IsHalfTubeFamily (Fin.append T S)) (i : Fin n) (j : Fin m)
    (p q : Circle × EuclideanHalfSpace 3) : T i p ≠ S j q := fun e => by
  have h1 := congrArg Fin.val
    (h.injective (Fin.castAdd m i) (Fin.natAdd n j) p q (by simpa using e)).1
  rw [Fin.val_castAdd, Fin.val_natAdd] at h1
  omega

/-- The second part of a family of half tubes avoids the attaching circles of the first one. -/
theorem notMem_attachingCircles (h : IsHalfTubeFamily (Fin.append T S)) (j : Fin m)
    (q : Circle × EuclideanHalfSpace 3) : S j q ∉ attachingCircles T := by
  rintro ⟨i, u, e⟩
  exact h.left_ne_right i j _ q e

end IsHalfTubeFamily

namespace IsTwoHandleAttachment

variable {f : B → X} {h : Fin n → ℂ × Kirby.UnknotZeroTrace.Disc → X}

/-- Half tubes off the handles are half tubes in the new manifold. -/
theorem isHalfTubeFamily_comp (hX : IsTwoHandleAttachment T f h)
    (hTS : IsHalfTubeFamily (Fin.append T S)) : IsHalfTubeFamily fun j => f ∘ S j where
  isLocalDiffeomorph j q := (hTS.right.isLocalDiffeomorph j q).comp _ _
    (hX.isLocalDiffeomorphAt _ (hTS.notMem_attachingCircles j q))
  injective i j p q e := hTS.right.injective i j p q
    (hX.injOn (hTS.notMem_attachingCircles i p) (hTS.notMem_attachingCircles j q) e)

variable {g : X → Y} {k : Fin m → ℂ × Kirby.UnknotZeroTrace.Disc → Y}

/-- **Two stages are one.** -/
theorem append (hX : IsTwoHandleAttachment T f h) (hTS : IsHalfTubeFamily (Fin.append T S))
    (hY : IsTwoHandleAttachment (fun j => f ∘ S j) g k) :
    IsTwoHandleAttachment (Fin.append T S) (g ∘ f) (Fin.append (fun i => g ∘ h i) k) := by
  have hmem : ∀ b ∉ attachingCircles T,
      (f b ∈ attachingCircles fun j => f ∘ S j) → b ∈ attachingCircles S := by
    rintro b hb ⟨j, u, e⟩
    exact ⟨j, u, hX.injOn (hTS.notMem_attachingCircles j _) hb e⟩
  have hhandle : ∀ i q, h i q ∉ attachingCircles fun j => f ∘ S j := by
    rintro i ⟨a, v⟩ ⟨j, u, e⟩
    by_cases ha : a = 0
    · rw [ha] at e
      exact hX.handle_zero_ne (hTS.notMem_attachingCircles j _) i v e.symm
    · rw [hX.handle_eq_of_ne_zero ha] at e
      refine hTS.left_ne_right i j _ _ (hX.injOn ?_ (hTS.notMem_attachingCircles j _) e.symm)
      rwa [mem_compl_iff, hTS.left.apply_mem_attachingCircles_iff, ← norm_eq_zero, norm_bowl,
        abs_norm, norm_eq_zero]
  refine ⟨fun x hx => ?_, fun x hx y hy e => ?_, fun i => ?_, fun i u r v hr => ?_,
    fun i j v w e => ?_, ?_⟩
  · rw [attachingCircles_fin_append, mem_union, not_or] at hx
    exact (hX.isLocalDiffeomorphAt x hx.1).comp _ _
      (hY.isLocalDiffeomorphAt _ fun h' => hx.2 (hmem x hx.1 h'))
  · rw [attachingCircles_fin_append, mem_compl_iff, mem_union, not_or] at hx hy
    exact hX.injOn hx.1 hy.1 (hY.injOn (fun h' => hx.2 (hmem x hx.1 h'))
      (fun h' => hy.2 (hmem y hy.1 h')) e)
  · induction i using Fin.addCases with
    | left i =>
      rw [Fin.append_left]
      exact fun q => (hX.handle_isLocalDiffeomorph i q).comp _ _
        (hY.isLocalDiffeomorphAt _ (hhandle i q))
    | right j =>
      rw [Fin.append_right]
      exact hY.handle_isLocalDiffeomorph j
  · induction i using Fin.addCases with
    | left i =>
      rw [Fin.append_left, Fin.append_left]
      exact congrArg g (hX.handle_eq i u r v hr)
    | right j =>
      rw [Fin.append_right, Fin.append_right]
      exact hY.handle_eq j u r v hr
  · induction i using Fin.addCases with
    | left i =>
      induction j using Fin.addCases with
      | left j =>
        rw [Fin.append_left, Fin.append_left] at e
        obtain ⟨rfl, rfl⟩ := hX.cocore_injective i j v w
          (hY.injOn (hhandle i _) (hhandle j _) e)
        exact ⟨rfl, rfl⟩
      | right j =>
        rw [Fin.append_left, Fin.append_right] at e
        exact absurd e.symm (hY.handle_zero_ne (hhandle i _) j w)
    | right i =>
      induction j using Fin.addCases with
      | left j =>
        rw [Fin.append_left, Fin.append_right] at e
        exact absurd e (hY.handle_zero_ne (hhandle j _) i v)
      | right j =>
        rw [Fin.append_right, Fin.append_right] at e
        obtain ⟨rfl, rfl⟩ := hY.cocore_injective i j v w e
        exact ⟨rfl, rfl⟩
  · ext y
    rw [attachingCircles_fin_append]
    constructor
    · intro hy
      obtain ⟨x, hx, rfl⟩ | ⟨j, v, rfl⟩ := hY.exists_eq y
      · obtain ⟨b, hb, rfl⟩ | ⟨i, v, rfl⟩ := hX.exists_eq x
        · refine absurd ⟨b, ?_, rfl⟩ hy
          rintro (hb' | ⟨j, u, rfl⟩)
          · exact hb hb'
          · exact hx ⟨j, u, rfl⟩
        · exact ⟨Fin.castAdd m i, v, by rw [Fin.append_left]; rfl⟩
      · exact ⟨Fin.natAdd n j, v, by rw [Fin.append_right]⟩
    · rintro ⟨i, v, rfl⟩ ⟨b, hb, e⟩
      rw [mem_compl_iff, mem_union, not_or] at hb
      have hb' : f b ∉ attachingCircles fun j => f ∘ S j := fun h' => hb.2 (hmem b hb.1 h')
      induction i using Fin.addCases with
      | left i =>
        rw [Fin.append_left] at e
        exact hX.handle_zero_ne hb.1 i v (hY.injOn hb' (hhandle i _) e).symm
      | right j =>
        rw [Fin.append_right] at e
        exact hY.handle_zero_ne hb' j v e.symm

end IsTwoHandleAttachment

end FurtherNotions.RelativeHandlebody

end
