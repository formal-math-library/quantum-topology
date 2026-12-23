/-
2-handles attached to two disjoint open parts of a 4-manifold with boundary.
-/
import Canon.Lemmas.FurtherNotions.HandlebodyManifold.AttachmentMap

/-!
# Attaching 2-handles to two parts of a 4-manifold

Let `C` contain two disjoint open parts `B` and `B'`, and let `Y` arise from `C` by attaching
2-handles along half tubes in these parts.  Then the 4-manifolds `X` and `X'` that arise from the
parts are disjoint open parts of `Y`, and what is left of `Y` is what is left of `C`.

## Main results

* `FurtherNotions.RelativeHandlebody.IsHalfTubeFamily.append`: the half tubes in the two parts.
* `FurtherNotions.RelativeHandlebody.IsTwoHandleAttachment.exists_maps_append`: the two parts of `Y`.
-/

open Set Function Metric Topology
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.RelativeHandlebody

variable {B : Type*} [TopologicalSpace B] [ChartedSpace (EuclideanHalfSpace 4) B]
  {B' : Type*} [TopologicalSpace B'] [ChartedSpace (EuclideanHalfSpace 4) B']
  {C : Type*} [TopologicalSpace C] [ChartedSpace (EuclideanHalfSpace 4) C]
  {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]
  {X' : Type*} [TopologicalSpace X'] [ChartedSpace (EuclideanHalfSpace 4) X']
  {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanHalfSpace 4) Y] {n n' : ℕ}
  {T : Fin n → Circle × EuclideanHalfSpace 3 → B} {f : B → X}
  {h : Fin n → ℂ × Kirby.UnknotZeroTrace.Disc → X}
  {T' : Fin n' → Circle × EuclideanHalfSpace 3 → B'} {f' : B' → X'}
  {h' : Fin n' → ℂ × Kirby.UnknotZeroTrace.Disc → X'} {ι : B → C} {ι' : B' → C}

/-- The half tubes in two disjoint open parts of a 4-manifold. -/
theorem IsHalfTubeFamily.append (hT : IsHalfTubeFamily T) (hT' : IsHalfTubeFamily T')
    (hι : IsLocalDiffeomorph (𝓡∂ 4) (𝓡∂ 4) ∞ ι) (hinj : Injective ι)
    (hι' : IsLocalDiffeomorph (𝓡∂ 4) (𝓡∂ 4) ∞ ι') (hinj' : Injective ι')
    (hd : Disjoint (range ι) (range ι')) :
    IsHalfTubeFamily (Fin.append (fun i => ι ∘ T i) fun i => ι' ∘ T' i) where
  isLocalDiffeomorph i := by
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · rw [Fin.append_left]
      exact fun p => (hT.isLocalDiffeomorph i p).comp _ _ (hι _)
    · rw [Fin.append_right]
      exact fun p => (hT'.isLocalDiffeomorph i p).comp _ _ (hι' _)
  injective i j p q := by
    have hne : ∀ b b', ι b ≠ ι' b' := fun b b' e => disjoint_left.1 hd ⟨b, rfl⟩ ⟨b', e.symm⟩
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;>
      refine Fin.addCases (fun j => ?_) (fun j => ?_) j <;> intro e
    · simp only [Fin.append_left, comp_apply] at e
      obtain ⟨rfl, rfl⟩ := hT.injective _ _ _ _ (hinj e)
      exact ⟨rfl, rfl⟩
    · simp only [Fin.append_left, Fin.append_right, comp_apply] at e
      exact absurd e (hne _ _)
    · simp only [Fin.append_left, Fin.append_right, comp_apply] at e
      exact absurd e.symm (hne _ _)
    · simp only [Fin.append_right, comp_apply] at e
      obtain ⟨rfl, rfl⟩ := hT'.injective _ _ _ _ (hinj' e)
      exact ⟨rfl, rfl⟩

omit [TopologicalSpace B] [ChartedSpace (EuclideanHalfSpace 4) B] [TopologicalSpace B']
  [ChartedSpace (EuclideanHalfSpace 4) B'] [TopologicalSpace C]
  [ChartedSpace (EuclideanHalfSpace 4) C] in
/-- The attaching circles of the half tubes in two parts are those in the first part and those in
the second. -/
theorem attachingCircles_append :
    attachingCircles (Fin.append (fun i => ι ∘ T i) fun i => ι' ∘ T' i) =
      ι '' attachingCircles T ∪ ι' '' attachingCircles T' := by
  ext x
  constructor
  · rintro ⟨i, u, rfl⟩
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · rw [Fin.append_left]
      exact Or.inl ⟨_, ⟨i, u, rfl⟩, rfl⟩
    · rw [Fin.append_right]
      exact Or.inr ⟨_, ⟨i, u, rfl⟩, rfl⟩
  · rintro (⟨_, ⟨i, u, rfl⟩, rfl⟩ | ⟨_, ⟨i, u, rfl⟩, rfl⟩)
    · exact ⟨Fin.castAdd n' i, u, by rw [Fin.append_left]; rfl⟩
    · exact ⟨Fin.natAdd n i, u, by rw [Fin.append_right]; rfl⟩

omit [TopologicalSpace B'] [ChartedSpace (EuclideanHalfSpace 4) B'] [TopologicalSpace X']
  [ChartedSpace (EuclideanHalfSpace 4) X'] in
/-- The points of `C` in the image of an extension over the handles are those in the image of the
map that is extended. -/
theorem IsTwoHandleAttachment.mem_range_iff (hX : IsTwoHandleAttachment T f h)
    {S : Fin n' → Circle × EuclideanHalfSpace 3 → C} {f₂ : C → Y}
    {h₂ : Fin n' → ℂ × Kirby.UnknotZeroTrace.Disc → Y} (hY : IsTwoHandleAttachment S f₂ h₂)
    (hoff : ∀ b, ι b ∈ attachingCircles S ↔ b ∈ attachingCircles T) {e : Fin n → Fin n'} {g : X → Y}
    (hgf : ∀ b ∉ attachingCircles T, g (f b) = f₂ (ι b))
    (hgh : ∀ i v, g (h i (0, v)) = h₂ (e i) (0, v)) {c : C} (hc : c ∉ attachingCircles S) :
    f₂ c ∈ range g ↔ c ∈ range ι := by
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨b, hb, rfl⟩ | ⟨i, v, rfl⟩ := hX.exists_eq x
    · rw [hgf b hb] at hx
      exact ⟨b, hY.injOn (fun h => hb ((hoff b).1 h)) hc hx⟩
    · exact absurd ((hgh i v).symm.trans hx) (hY.handle_zero_ne hc _ _)
  · rintro ⟨b, rfl⟩
    exact ⟨f b, hgf b fun h => hc ((hoff b).2 h)⟩

/-- **2-handles attached to two disjoint open parts.** -/
theorem IsTwoHandleAttachment.exists_maps_append [T2Space B] [T2Space B'] [T2Space C]
    (hT : IsHalfTubeFamily T) (hX : IsTwoHandleAttachment T f h) (hT' : IsHalfTubeFamily T')
    (hX' : IsTwoHandleAttachment T' f' h') (hι : IsLocalDiffeomorph (𝓡∂ 4) (𝓡∂ 4) ∞ ι)
    (hinj : Injective ι) (hι' : IsLocalDiffeomorph (𝓡∂ 4) (𝓡∂ 4) ∞ ι') (hinj' : Injective ι')
    (hd : Disjoint (range ι) (range ι')) {f₂ : C → Y}
    {h₂ : Fin (n + n') → ℂ × Kirby.UnknotZeroTrace.Disc → Y} (hY : IsTwoHandleAttachment
      (Fin.append (fun i => ι ∘ T i) fun i => ι' ∘ T' i) f₂ h₂) :
    ∃ (g : X → Y) (g' : X' → Y), IsLocalDiffeomorph (𝓡∂ 4) (𝓡∂ 4) ∞ g ∧ Injective g ∧
      IsLocalDiffeomorph (𝓡∂ 4) (𝓡∂ 4) ∞ g' ∧ Injective g' ∧
      (∀ b ∉ attachingCircles T, g (f b) = f₂ (ι b)) ∧
      (∀ b ∉ attachingCircles T', g' (f' b) = f₂ (ι' b)) ∧ Disjoint (range g) (range g') ∧
      (range g ∪ range g')ᶜ = f₂ '' (range ι ∪ range ι')ᶜ ∧
      ((range ι ∪ range ι')ᶜ ⊆ closure (range ι) →
        frontier (range g) = f₂ '' (range ι ∪ range ι')ᶜ) ∧
      ((range ι ∪ range ι')ᶜ ⊆ closure (range ι') →
        frontier (range g') = f₂ '' (range ι ∪ range ι')ᶜ) := by
  have hne : ∀ b b', ι b ≠ ι' b' := fun b b' e => disjoint_left.1 hd ⟨b, rfl⟩ ⟨b', e.symm⟩
  set S := Fin.append (fun i => ι ∘ T i) fun i => ι' ∘ T' i with hS
  have hSc : attachingCircles S = ι '' attachingCircles T ∪ ι' '' attachingCircles T' :=
    attachingCircles_append
  have hoff : ∀ b, ι b ∈ attachingCircles S ↔ b ∈ attachingCircles T := fun b => by
    rw [hSc]
    refine ⟨?_, fun hb => Or.inl ⟨b, hb, rfl⟩⟩
    rintro (⟨b', hb', e⟩ | ⟨b', hb', e⟩)
    · exact hinj e ▸ hb'
    · exact absurd e.symm (hne _ _)
  have hoff' : ∀ b, ι' b ∈ attachingCircles S ↔ b ∈ attachingCircles T' := fun b => by
    rw [hSc]
    refine ⟨?_, fun hb => Or.inr ⟨b, hb, rfl⟩⟩
    rintro (⟨b', hb', e⟩ | ⟨b', hb', e⟩)
    · exact absurd e (hne _ _)
    · exact hinj' e ▸ hb'
  obtain ⟨g, hg, hgi, hgf, hgh⟩ := hX.exists_map hT hY hι hinj (e := Fin.castAdd n')
    (Fin.castAdd_injective n n') one_pos (fun i u w _ => by rw [hS, Fin.append_left]; rfl)
    fun b => (hoff b).1
  obtain ⟨g', hg', hgi', hgf', hgh'⟩ := hX'.exists_map hT' hY hι' hinj' (e := Fin.natAdd n)
    (Fin.natAdd_injective n' n) one_pos (fun i u w _ => by rw [hS, Fin.append_right]; rfl)
    fun b => (hoff' b).1
  have hgh0 : ∀ i v, g (h i (0, v)) = h₂ (Fin.castAdd n' i) (0, v) := fun i v => hgh i 0 v (by simp)
  have hgh0' : ∀ i v, g' (h' i (0, v)) = h₂ (Fin.natAdd n i) (0, v) :=
    fun i v => hgh' i 0 v (by simp)
  have hr : ∀ c ∉ attachingCircles S, (f₂ c ∈ range g ↔ c ∈ range ι) := fun c =>
    hX.mem_range_iff hY hoff hgf hgh0
  have hr' : ∀ c ∉ attachingCircles S, (f₂ c ∈ range g' ↔ c ∈ range ι') := fun c =>
    hX'.mem_range_iff hY hoff' hgf' hgh0'
  have hgg : Disjoint (range g) (range g') := by
    rw [disjoint_left]
    rintro _ ⟨x, rfl⟩ hx
    obtain ⟨b, hb, rfl⟩ | ⟨i, v, rfl⟩ := hX.exists_eq x
    · rw [hgf b hb, hr' _ fun h => hb ((hoff b).1 h)] at hx
      exact disjoint_left.1 hd ⟨b, rfl⟩ hx
    obtain ⟨x', hx⟩ := hx
    rw [hgh0] at hx
    obtain ⟨b, hb, rfl⟩ | ⟨j, w, rfl⟩ := hX'.exists_eq x'
    · rw [hgf' b hb] at hx
      exact hY.handle_zero_ne (fun h => hb ((hoff' b).1 h)) _ _ hx.symm
    · rw [hgh0'] at hx
      have := congrArg Fin.val (hY.cocore_injective _ _ _ _ hx).1
      rw [Fin.val_natAdd, Fin.val_castAdd] at this
      omega
  have hS0 : ∀ c ∉ range ι ∪ range ι', c ∉ attachingCircles S := fun c hc h => by
    rw [hSc] at h
    exact hc (h.imp (fun h => image_subset_range _ _ h) fun h => image_subset_range _ _ h)
  have hcompl : (range g ∪ range g')ᶜ = f₂ '' (range ι ∪ range ι')ᶜ := by
    ext y
    constructor
    · intro hy
      obtain ⟨c, hc, rfl⟩ | ⟨i, v, rfl⟩ := hY.exists_eq y
      · exact ⟨c, fun h => hy (h.imp (hr c hc).2 (hr' c hc).2), rfl⟩
      · refine absurd ?_ hy
        refine Fin.addCases (fun i => ?_) (fun i => ?_) i
        · exact Or.inl ⟨_, hgh0 i v⟩
        · exact Or.inr ⟨_, hgh0' i v⟩
    · rintro ⟨c, hc, rfl⟩ h
      exact hc (h.imp (hr c (hS0 c hc)).1 (hr' c (hS0 c hc)).1)
  -- the rest of `Y` lies in the closure of a part when this is so in `C`
  have hclos : ∀ {O : Set C}, (range ι ∪ range ι')ᶜ ⊆ closure O →
      f₂ '' (range ι ∪ range ι')ᶜ ⊆ closure (f₂ '' ((attachingCircles S)ᶜ ∩ O)) := by
    rintro O hO _ ⟨c, hc, rfl⟩
    refine mem_closure_image (hY.isLocalDiffeomorphAt c (hS0 c hc)).contMDiffAt.continuousAt ?_
    exact (hT.append hT' hι hinj hι' hinj' hd).isClosed_attachingCircles.isOpen_compl.inter_closure
      ⟨hS0 c hc, hO hc⟩
  have hfr : ∀ {U U' : Set Y}, IsOpen U → IsOpen U' → Disjoint U U' → (U ∪ U')ᶜ ⊆ closure U →
      frontier U = (U ∪ U')ᶜ := fun hU hU' hUU h => by
    rw [hU.frontier_eq]
    refine Subset.antisymm (fun y hy hy' => hy'.elim hy.2 fun hy' => ?_)
      fun y hy => ⟨h hy, fun hy' => hy (Or.inl hy')⟩
    exact disjoint_left.1 (hUU.closure_left hU') hy.1 hy'
  refine ⟨g, g', hg, hgi, hg', hgi', hgf, hgf', hgg, hcompl, fun hO => ?_, fun hO => ?_⟩
  · rw [← hcompl]
    refine hfr hg.isOpen_range hg'.isOpen_range hgg (hcompl ▸ (hclos hO).trans (closure_mono ?_))
    rintro _ ⟨c, ⟨hc, hc'⟩, rfl⟩
    exact (hr c hc).2 hc'
  · rw [← hcompl, union_comm]
    refine hfr hg'.isOpen_range hg.isOpen_range hgg.symm ?_
    rw [union_comm, hcompl]
    refine (hclos hO).trans (closure_mono ?_)
    rintro _ ⟨c, ⟨hc, hc'⟩, rfl⟩
    exact (hr' c hc).2 hc'

end FurtherNotions.RelativeHandlebody

end
