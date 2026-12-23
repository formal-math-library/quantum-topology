/-
Isotopies over the disc as a region of the plane.
-/
import Canon.Lemmas.ComparisonTheorems.WehrliEmbedded.RecordsIsotopy
import Canon.Lemmas.Khovanov.MarkedRegion.DiscCobordism

/-!
# Isotopies over the disc

An isotopy of the solid cylinder that fixes its boundary extends to an isotopy over the disc as a
region of the plane.  An isotopy over the disc may move the points of the side wall vertically, but
it keeps the vertical lines over the marked points and so the components of a surface with their
boundaries.

## Main results

* `Supplements.MarkedRegion.IsDisc.isotopic_ofEmbedded`
* `Supplements.MarkedRegion.IsDisc.records_of_isotopic`
-/

open Set Filter Topology Metric BarNatan BarNatan.CylinderCobordism ComparisonTheorems
open ComparisonTheorems.WehrliEmbedded (Records exists_homeomorph_eqOn isCompact_solidCylinder
  mem_boundary_of_notMem)
open scoped unitInterval

noncomputable section

namespace Supplements.MarkedRegion

variable {R : MarkedRegion}

namespace IsIsotopy

variable {H : I → ℂ × ℝ ≃ₜ ℂ × ℝ} (hH : R.IsIsotopy H) (s : I)
include hH

/-- An isotopy moves the points that are not inside the region only vertically. -/
theorem fst_eq : ∀ q, q.1 ∉ interior R.carrier → (H s q).1 = q.1 :=
  hH.2.2.2 s

/-- An isotopy keeps the levels between the bottom and the top. -/
theorem snd_mem_iff (q : ℂ × ℝ) : (H s q).2 ∈ Ioo (0 : ℝ) 1 ↔ q.2 ∈ Ioo (0 : ℝ) 1 := by
  constructor <;> contrapose!
  · intro h
    rwa [hH.eq_self s q h]
  · intro h
    rwa [← (H s).injective (hH.eq_self s _ h)]

/-- An isotopy keeps the vertical lines over the points that are not inside the region. -/
theorem exists_eq {q : ℂ × ℝ} (hq : q.1 ∉ interior R.carrier) : ∃ t, H s (q.1, t) = q := by
  have hc : Continuous fun t : ℝ => (H s (q.1, t)).2 := by fun_prop
  have he : ∀ t ∉ Ioo (0 : ℝ) 1, (H s (q.1, t)).2 = t := fun t ht => by
    rw [hH.eq_self s _ ht]
  by_cases h : q.2 ∈ Ioo (0 : ℝ) 1
  · obtain ⟨t, -, ht⟩ := intermediate_value_Icc (zero_le_one (α := ℝ)) hc.continuousOn
      (show q.2 ∈ Icc (H s (q.1, 0)).2 (H s (q.1, 1)).2 by
        rw [he 0 (by simp), he 1 (by simp)]
        exact Ioo_subset_Icc_self h)
    exact ⟨t, Prod.ext (hH.fst_eq s _ hq) ht⟩
  · exact ⟨q.2, hH.eq_self s q h⟩

/-- An isotopy keeps the inside of the region. -/
theorem fst_mem_iff (q : ℂ × ℝ) : (H s q).1 ∈ interior R.carrier ↔ q.1 ∈ interior R.carrier := by
  constructor <;> contrapose!
  · intro h
    rwa [hH.fst_eq s q h]
  · intro h
    obtain ⟨t, ht⟩ := hH.exists_eq s h
    rwa [← (H s).injective ht]

/-- An isotopy keeps the inside of the cylinder over the region. -/
theorem image_inside :
    H s '' (interior R.carrier ×ˢ Ioo 0 1) = interior R.carrier ×ˢ Ioo (0 : ℝ) 1 := by
  ext q
  obtain ⟨q, rfl⟩ := (H s).surjective q
  rw [(H s).injective.mem_set_image, mem_prod, mem_prod, hH.fst_mem_iff, hH.snd_mem_iff]

/-- An isotopy keeps the vertical segments over the points that are not inside the region. -/
theorem image_segment {z : ℂ} (hz : z ∉ interior R.carrier) :
    H s '' ({z} ×ˢ Icc 0 1) = {z} ×ˢ Icc (0 : ℝ) 1 := by
  ext q
  obtain ⟨q, rfl⟩ := (H s).surjective q
  rw [(H s).injective.mem_set_image, mem_prod, mem_prod]
  refine and_congr ⟨fun h => ?_, fun h => ?_⟩ ?_
  · rwa [mem_singleton_iff, hH.fst_eq s q (h ▸ hz)]
  · obtain ⟨t, ht⟩ := hH.exists_eq s (q := H s q) (h ▸ hz)
    rwa [← (H s).injective ht]
  · by_cases h : q.2 ∈ Ioo (0 : ℝ) 1
    · exact iff_of_true (Ioo_subset_Icc_self h) (Ioo_subset_Icc_self ((hH.snd_mem_iff s q).2 h))
    · rw [hH.eq_self s q h]

end IsIsotopy

namespace IsDisc

variable {P : Set ℂ} {O O' : R.Curve}

/-- Isotopic decorated cobordisms in the solid cylinder are isotopic over the disc. -/
theorem isotopic_ofEmbedded (h : R.IsDisc P)
    {A B : WehrliEmbedded.DecoratedCobordism P O.carrier O'.carrier} (hAB : A.Isotopic B) :
    (h.ofEmbedded A).Isotopic (h.ofEmbedded B) := by
  obtain ⟨H, hH, hs, h0, hS, hD⟩ := hAB
  have hext : ∀ s : I, ∃ Φ : ℂ × ℝ ≃ₜ ℂ × ℝ, EqOn Φ (H s) solidCylinder ∧
      EqOn Φ id solidCylinderᶜ := fun s => exists_homeomorph_eqOn
    (hH.comp (f := fun q : ℂ × ℝ => ((s : ℝ), q)) (by fun_prop) fun q hq => ⟨s.2, hq⟩)
    (hs s s.2).1 (hs s s.2).2
  choose Φ hΦ hΦ' using hext
  have hfix : ∀ s, ∀ q ∉ ball (0 : ℂ) 1 ×ˢ Ioo (0 : ℝ) 1, Φ s q = q := fun s q hq => by
    by_cases hq' : q ∈ solidCylinder
    · exact (hΦ s hq').trans ((hs s s.2).2 q hq' (mem_boundary_of_notMem hq' hq))
    · exact hΦ' s hq'
  refine ⟨Φ, ⟨?_, ?_, fun s q hq => hfix s q fun h' => hq h'.2, fun s q hq => ?_⟩,
    ((hΦ 1).mono A.surface_subset).image_eq.trans hS,
    ((hΦ 1).mono (A.dots_subset_surface.trans A.surface_subset)).image_eq.trans hD⟩
  · rw [← continuousOn_univ]
    refine (ContinuousOn.union_of_isClosed (s := (Prod.snd : I × ℂ × ℝ → ℂ × ℝ) ⁻¹' solidCylinder)
      (t := Prod.snd ⁻¹' (ball 0 1 ×ˢ Ioo 0 1)ᶜ) ?_ ?_
      (isCompact_solidCylinder.isClosed.preimage continuous_snd)
      ((isOpen_ball.prod isOpen_Ioo).isClosed_compl.preimage continuous_snd)).mono fun x _ => ?_
    · exact (hH.comp (f := fun x : I × ℂ × ℝ => ((x.1 : ℝ), x.2)) (by fun_prop) fun x hx =>
        ⟨x.1.2, hx⟩).congr fun x hx => hΦ x.1 hx
    · exact continuousOn_snd.congr fun x hx => hfix x.1 x.2 hx
    · exact (em (x.2 ∈ solidCylinder)).imp_right fun h' h'' => h' ⟨ball_subset_closedBall h''.1,
        Ioo_subset_Icc_self h''.2⟩
  · ext1 q
    by_cases hq : q ∈ solidCylinder
    exacts [(hΦ 0 hq).trans (h0 q hq), hΦ' 0 hq]
  · rw [hfix s q fun h' => hq (by rw [h.carrier_eq, interior_closedBall _ one_ne_zero]; exact h'.1)]

variable {k : ℕ} {p : Fin k → ℂ} {X Y : Smoothing k} {γ : X.Loop → Set ℂ} {γ' : Y.Loop → Set ℂ}

/-- Isotopic decorated cobordisms over the disc have the same record. -/
theorem records_of_isotopic (h : R.IsDisc (range p)) {A B : R.DecoratedCobordism O O'}
    {C : DottedCobordism X Y} (hAB : A.Isotopic B) (hA : Records p γ γ' A.surface A.dots C) :
    Records p γ γ' B.surface B.dots C := by
  obtain ⟨H, hH, hS, hD⟩ := hAB
  rw [← hS, ← hD]
  refine hA.image (H 1) (fun x => ?_) ?_
  · rcases x with i | l | l
    · have hi : p i ∈ R.marked := h.marked_eq.superset (mem_range_self i)
      exact hH.image_segment 1 fun h' => disjoint_interior_frontier.notMem_of_mem_left h'
        (R.2.2 hi)
    · exact (image_congr fun q hq => hH.eq_self 1 q fun h' => h'.1.ne' hq.2).trans (image_id' _)
    · exact (image_congr fun q hq => hH.eq_self 1 q fun h' => h'.2.ne hq.2).trans (image_id' _)
  · have h1 := hH.image_inside 1
    rwa [h.carrier_eq, interior_closedBall _ one_ne_zero] at h1

end IsDisc

end Supplements.MarkedRegion

end
