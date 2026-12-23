/-
The topology of spaces of maps of the half plane up to symmetries.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Counts.MapSpace
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-!
# The topology of spaces of maps

A space of maps of the half plane up to symmetries is second countable, and it is Hausdorff where
limits are unique up to symmetries.  Maps converge when they are eventually near the limit on each
part of the half plane away from the real line and infinity.

## Main results

* `KnotContact.isOpenQuotientMap_mk`: the map to the classes is open.
* `KnotContact.secondCountableTopology_mapModuli`, `KnotContact.t2Space_mapModuli`.
* `KnotContact.tendsto_iff_isNearMap`: convergence.
-/

open Set Filter Topology UpperHalfPlane
open scoped MatrixGroups

noncomputable section

namespace KnotContact

variable {S : Subgroup ℝˣ} {A : Set HalfMap}

/-- Symmetries act by continuous maps. -/
theorem HalfMap.continuous_move (g : SL(2, ℝ)) (c : ℝ) : Continuous (HalfMap.move g c) :=
  (ContinuousMap.continuous_postcomp (⟨fun p : Phase => (p.1, c • p.2), by fun_prop⟩ :
    C(Phase, Phase))).comp
      (ContinuousMap.continuous_precomp (⟨fun z : ℍ => g • z, continuous_const_smul g⟩ : C(ℍ, ℍ)))

/-- Two maps have one class when they agree up to a symmetry. -/
theorem MapModuli.mk_eq_mk {u v : A} :
    MapModuli.mk S u = MapModuli.mk S v ↔ HalfMap.IsMoved S u.1 v.1 :=
  Quotient.eq

/-- The map to the classes is open. -/
theorem isOpenQuotientMap_mk (hA : ∀ u ∈ A, ∀ v, HalfMap.IsMoved S u v → v ∈ A) :
    IsOpenQuotientMap (MapModuli.mk S : A → MapModuli S A) := by
  refine ⟨Quotient.mk_surjective, continuous_quotient_mk', fun U hU => ?_⟩
  have h : MapModuli.mk S ⁻¹' (MapModuli.mk S '' U) = ⋃ (g : SL(2, ℝ)) (c : ℝˣ) (hc : c ∈ S),
      (fun v : A => (⟨HalfMap.move g c v, hA v v.2 _ ⟨g, c, hc, rfl⟩⟩ : A)) ⁻¹' U := by
    ext v
    simp only [mem_preimage, mem_image, mem_iUnion]
    constructor
    · rintro ⟨u, hu, huv⟩
      obtain ⟨g, c, hc, h⟩ := MapModuli.mk_eq_mk.1 huv.symm
      exact ⟨g, c, hc, by simpa only [h] using hu⟩
    · rintro ⟨g, c, hc, hu⟩
      exact ⟨_, hu, (MapModuli.mk_eq_mk.2 ⟨g, c, hc, rfl⟩).symm⟩
  refine isOpen_coinduced.2 ?_
  change IsOpen (MapModuli.mk S ⁻¹' (MapModuli.mk S '' U))
  rw [h]
  exact isOpen_iUnion fun g => isOpen_iUnion fun c => isOpen_iUnion fun hc => hU.preimage
    (((HalfMap.continuous_move g c).comp continuous_subtype_val).subtype_mk _)

/-- A space of maps up to symmetries is second countable. -/
theorem secondCountableTopology_mapModuli (hA : ∀ u ∈ A, ∀ v, HalfMap.IsMoved S u v → v ∈ A) :
    SecondCountableTopology (MapModuli S A) := by
  have h := isOpenQuotientMap_mk hA
  exact h.isQuotientMap.secondCountableTopology h.isOpenMap

/-- Where limits are unique up to symmetries the space is Hausdorff. -/
theorem t2Space_mapModuli (hA : ∀ u ∈ A, ∀ v, HalfMap.IsMoved S u v → v ∈ A)
    (hlim : ∀ (u v : ℕ → HalfMap), ∀ u₀ ∈ A, ∀ v₀ ∈ A, (∀ n, u n ∈ A) →
      (∀ n, HalfMap.IsMoved S (u n) (v n)) → Tendsto u atTop (𝓝 u₀) → Tendsto v atTop (𝓝 v₀) →
        HalfMap.IsMoved S u₀ v₀) : T2Space (MapModuli S A) := by
  rw [t2Space_iff_of_isOpenQuotientMap (isOpenQuotientMap_mk hA)]
  refine IsSeqClosed.isClosed fun x q hx hq => ?_
  have h1 := (continuous_subtype_val.comp continuous_fst).tendsto q |>.comp hq
  have h2 := (continuous_subtype_val.comp continuous_snd).tendsto q |>.comp hq
  exact MapModuli.mk_eq_mk.2 (hlim _ _ _ q.1.2 _ q.2.2 (fun n => (x n).1.2)
    (fun n => MapModuli.mk_eq_mk.1 (hx n)) h1 h2)

/-- Near maps are near for larger bounds. -/
theorem IsNearMap.mono {ε ε' : ℝ} {u v : HalfMap} (hε : 0 < ε) (h : ε ≤ ε')
    (hu : IsNearMap ε u v) : IsNearMap ε' u v := fun z hz hz' =>
  (hu z (hz.trans (inv_anti₀ hε h)) (h.trans hz')).trans_le h

/-- Points near a point of the boundary are near for larger bounds. -/
theorem IsNearBoundary.mono {ε ε' : ℝ} {z : ℍ} (hε : 0 < ε) (h : ε ≤ ε') :
    ∀ {x : OnePoint ℝ}, IsNearBoundary ε z x → IsNearBoundary ε' z x
  | none, hz => (inv_anti₀ hε h).trans_lt hz
  | some _, hz => lt_of_lt_of_le hz h

/-- The neighbourhoods of a building shrink. -/
theorem buildingNhd_mono {S₀ : Subgroup ℝˣ} {S₁ S₂ S₁' S₂' : Set ℝˣ} {ι : Type*} {D : HalfMap}
    {E : ι → HalfMap} {x y : ι → OnePoint ℝ} {ε ε' : ℝ} (hS : S₁ ⊆ S₂) (hS' : S₁' ⊆ S₂')
    (hε : 0 < ε) (h : ε ≤ ε') :
    (buildingNhd S₁ S₁' A D E x y ε : Set (MapModuli S₀ A)) ⊆ buildingNhd S₂ S₂' A D E x y ε' := by
  refine image_mono fun u ⟨g, c, hc, hD, hE⟩ => ⟨g, c, hS hc, hD.mono hε h, fun i => ?_⟩
  obtain ⟨k, c', hc', h1, h2, h3⟩ := hE i
  exact ⟨k, c', hS' hc', h1.mono hε h, h2.mono hε h, h3.mono hε h⟩

/-- The points of the half plane away from the real line and infinity form a compact set. -/
theorem isCompact_setOf_norm_le_inv {ε : ℝ} (hε : 0 < ε) :
    IsCompact {z : ℍ | ‖(z : ℂ)‖ ≤ ε⁻¹ ∧ ε ≤ z.im} := by
  have h : IsCompact (Metric.closedBall (0 : ℂ) ε⁻¹ ∩ {z | ε ≤ z.im}) :=
    (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const Complex.continuous_im)
  have h1 := (isEmbedding_coe.isInducing.isCompact_preimage_iff fun z hz => by
    rw [range_coe]
    exact hε.trans_le hz.2).2 h
  have h2 : {z : ℍ | ‖(z : ℂ)‖ ≤ ε⁻¹ ∧ ε ≤ z.im} =
      UpperHalfPlane.coe ⁻¹' (Metric.closedBall (0 : ℂ) ε⁻¹ ∩ {z | ε ≤ z.im}) := by
    ext z
    simp
  rwa [h2]

/-- Maps converge when they are eventually near the limit. -/
theorem tendsto_iff_isNearMap {u : ℕ → HalfMap} {v : HalfMap} :
    Tendsto u atTop (𝓝 v) ↔ ∀ ε > 0, ∀ᶠ n in atTop, IsNearMap ε (u n) v := by
  rw [ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn]
  constructor
  · intro h ε hε
    filter_upwards [Metric.tendstoUniformlyOn_iff.1 (h _ (isCompact_setOf_norm_le_inv hε)) ε hε]
      with n hn z hz hz'
    rw [← dist_eq_norm, dist_comm]
    exact hn z ⟨hz, hz'⟩
  · intro h K hK
    refine Metric.tendstoUniformlyOn_iff.2 fun δ hδ => ?_
    obtain ⟨C, hC⟩ := (hK.image (f := fun z : ℍ => max ‖(z : ℂ)‖ z.im⁻¹)
      (continuous_coe.norm.max (continuous_im.inv₀ fun z => z.im_pos.ne'))).bddAbove
    have hC1 : 0 < max C 1 := lt_max_of_lt_right one_pos
    have hε : 0 < min δ (max C 1)⁻¹ := lt_min hδ (inv_pos.2 hC1)
    filter_upwards [h _ hε] with n hn z hz
    obtain ⟨h1, h2⟩ := max_le_iff.1 ((hC (mem_image_of_mem _ hz)).trans (le_max_left C 1))
    rw [dist_comm, dist_eq_norm]
    exact (hn z (h1.trans ((le_inv_comm₀ hε hC1).1 (min_le_right _ _)))
      ((min_le_right _ _).trans ((inv_le_comm₀ hC1 z.im_pos).2 h2))).trans_le (min_le_left _ _)

end KnotContact

end
