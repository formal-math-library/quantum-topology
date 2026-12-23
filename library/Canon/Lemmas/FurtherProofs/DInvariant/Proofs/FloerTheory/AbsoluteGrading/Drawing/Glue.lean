import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.AbsoluteGrading.Drawing.DrawnFunction

/-!
# Gluing the rims

A drawing of the cut surface extends inversely to the plane less the open discs: every point of a
rim goes to the point of the circle that is drawn there from that side.  This is a continuous map
to the surface less the basepoint, and paths in the holed plane are carried by it to paths there.

## Main definitions

* `FloerTheory.AbsoluteGrading.CutDrawing.glue C`: the map of the plane.
* `FloerTheory.AbsoluteGrading.CutDrawing.glueMap C ha hz`: the map to the surface less the point.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.CutDrawing.continuousOn_glue`: it is
  continuous. -/

noncomputable section

open Set Filter FloerAnalysis HeegaardFloer HeegaardFloer.CurveFamily

open scoped Manifold ContDiff Topology

namespace FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.CutDrawing

open _root_.FloerTheory.AbsoluteGrading

open FurtherProofs.DInvariant

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {σ : S → ℂ} {n : ℕ} {z : S}
  {D : Set S} {a : Fin n → Circle → S} {stem : Fin n → ℝ → S} {β : Fin n → ℝ}
  (C : CutDrawing z D a σ stem β) {x : S} {q : Fin (n * 2)} {w : ℂ}

open Classical in
/-- The inverse of the drawing, on the rims that of the extensions. -/
def glue (w : ℂ) : S :=
  if h : ∃ x ∈ cutDomain z a, C.draw x = w then h.choose
  else if h : ∃ q, ∃ x ∈ C.sideSet q,
      ‖w - C.centre q‖ = C.radius q ∧ C.sideMap q x = w then
    h.choose_spec.choose
  else z

/-- At a drawn point. -/
theorem glue_draw (hx : x ∈ cutDomain z a) : C.glue (C.draw x) = x := by
  have h : ∃ y ∈ cutDomain z a, C.draw y = C.draw x := ⟨x, hx, rfl⟩
  rw [glue, dif_pos h]
  exact C.injOn h.choose_spec.1 hx h.choose_spec.2

/-- Near a circle. -/
theorem glue_sideMap (hx : x ∈ C.sideSet q)
    (hr : C.radius q ≤ ‖C.sideMap q x - C.centre q‖) : C.glue (C.sideMap q x) = x := by
  rcases hr.lt_or_eq with hlt | he
  · obtain ⟨hd, e⟩ := C.sideMap_eq q x hx hlt
    rw [← e, C.glue_draw hd]
  · have h1 : ¬∃ y ∈ cutDomain z a, C.draw y = C.sideMap q x := fun ⟨y, hy, e⟩ => by
      have h := C.radius_lt_draw hy q
      rw [e, ← he] at h
      exact lt_irrefl _ h
    have h2 : ∃ p, ∃ y ∈ C.sideSet p,
        ‖C.sideMap q x - C.centre p‖ = C.radius p ∧ C.sideMap p y = C.sideMap q x :=
      ⟨q, x, hx, he.symm, rfl⟩
    obtain ⟨hy, hnorm, hmap⟩ := h2.choose_spec.choose_spec
    have hq : h2.choose = q := by
      by_contra hne
      exact (C.radius_lt_of_rim hne he.symm).ne' hnorm
    have key : ∀ p y, q = p → y ∈ C.sideSet p → C.sideMap p y = C.sideMap q x → y = x := by
      rintro p y rfl hy e
      exact C.sideMap_injOn _ hy hx e
    rw [glue, dif_neg h1, dif_pos h2]
    exact key _ _ hq.symm hy hmap

/-- Along a path to the circle `i` from its left side it inverts the drawing. -/
theorem glue_sideDrawn {i : Fin n} (hx : x ∈ cutDomain z a ∨ x ∈ range (a i)) :
    C.glue (C.sideDrawn i x) = x := by
  rcases hx with hx | ⟨t, rfl⟩
  · rw [C.sideDrawn_of_mem hx, C.glue_draw hx]
  · rw [C.sideDrawn_circle,
      C.glue_sideMap (C.range_subset i (mem_range_self t)).1 (C.norm_rim i t).ge]

variable [RiemannSurface S]

/-- **The map is continuous** up to the rims. -/
theorem continuousOn_glue (ha : ∀ i, Continuous (a i)) :
    ContinuousOn C.glue (holedPlane C.centre C.radius) := fun w hw => by
  set K := holedPlane C.centre C.radius
  have key : ∀ {O : Set S} {F : S → ℂ}, IsOpen O → ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 F O →
      IsOrientationPreservingOn F O → ∀ x ∈ O, F x ∈ K →
      (∀ y ∈ O, F y ∈ K → C.glue (F y) = y) →
      ContinuousWithinAt C.glue K (F x) := fun {O F} hO hF hpos x hx hxK he => by
    rw [ContinuousWithinAt, nhdsWithin, ← map_nhds_eq_of_preserves hO hF hpos hx,
      ← Filter.push_pull, Filter.comap_principal, Filter.tendsto_map'_iff, he x hx hxK]
    refine Tendsto.congr' ?_ (tendsto_id.mono_left inf_le_left)
    filter_upwards [mem_inf_of_left (hO.mem_nhds hx), mem_inf_of_right (mem_principal_self _)]
      with y hy hyK
    exact (he y hy hyK).symm
  by_cases hs : ∀ q, C.radius q < ‖w - C.centre q‖
  · obtain ⟨x, hx, rfl⟩ : w ∈ C.draw '' cutDomain z a := C.image_eq ▸ hs
    exact key (isOpen_cutDomain ha) C.smooth C.preserves x hx hw fun y hy _ => C.glue_draw hy
  · push Not at hs
    obtain ⟨q, hq⟩ := hs
    obtain ⟨i, t, ht, rfl⟩ := C.exists_rim_eq ha (le_antisymm hq (hw q))
    exact key (C.isOpen_sideSet q) (C.sideMap_smooth q) (C.sideMap_preserves q) _ ht hw
      fun y hy hyK => C.glue_sideMap hy (hyK q)

omit [RiemannSurface S] in
/-- No point goes to the basepoint. -/
theorem glue_ne (ha : ∀ i, Continuous (a i)) (hz : ∀ i, z ∉ range (a i))
    (hw : w ∈ holedPlane C.centre C.radius) : C.glue w ≠ z := by
  by_cases hs : ∀ q, C.radius q < ‖w - C.centre q‖
  · obtain ⟨x, hx, rfl⟩ : w ∈ C.draw '' cutDomain z a := C.image_eq ▸ hs
    rw [C.glue_draw hx]
    exact fun e => hx (Or.inl e)
  · push Not at hs
    obtain ⟨q, hq⟩ := hs
    obtain ⟨i, t, ht, rfl⟩ := C.exists_rim_eq ha (le_antisymm hq (hw q))
    rw [C.glue_sideMap ht (hw q)]
    exact fun e => hz i ⟨t, e⟩

/-- **The map to the surface less the basepoint.** -/
def glueMap (ha : ∀ i, Continuous (a i)) (hz : ∀ i, z ∉ range (a i)) :
    C(↥(holedPlane C.centre C.radius), ↥({z}ᶜ : Set S)) :=
  ⟨fun w => ⟨C.glue w, C.glue_ne ha hz w.2⟩,
    ((C.continuousOn_glue ha).domRestrict).subtype_mk _⟩

end FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.CutDrawing
