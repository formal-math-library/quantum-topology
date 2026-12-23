/-
Relative homeomorphisms of compact spaces.
-/
import Canon.Lemmas.FurtherNotions.WeightFiltration.Realisation.Attach
import Canon.Lemmas.SkeinStructure.PlaneCurve.EulerUnion

/-!
# Relative homeomorphisms

A map of compact spaces that is bijective outside closed subsets induces bijections on the relative
cohomology, if the subset of its source is cofibred.  This holds for compact neighbourhood retracts.

## Main results

* `FurtherNotions.WeightFiltration.relativeCohomology_map_bijective`
* `FurtherNotions.WeightFiltration.cofibred_of_isNbhdRetract`
-/

open AlgebraicTopology RealAlgebraic Set Topology unitInterval

universe u v w

namespace FurtherNotions.WeightFiltration

/-- **Relative homeomorphisms.**  A map of a compact space that is bijective outside a cofibred
subset, the preimage of a closed one, induces bijections on the relative cohomology. -/
theorem relativeCohomology_map_bijective (R : Type w) [CommRing R] (G : Type v) [AddCommGroup G]
    [Module R G] {X X' : Type u} [TopologicalSpace X] [T2Space X] [TopologicalSpace X']
    [CompactSpace X'] (f : C(X', X)) {B : Set X} {B' : Set X'} (hB : IsClosed B)
    (hB' : Cofibred B') (hpre : f ⁻¹' B = B') (hbij : BijOn f B'ᶜ Bᶜ) (n : ℕ) (hm : MapsTo f B' B) :
    Function.Bijective (relativeCohomology.map R G n f hm) := by
  have hd d : f d ∈ B ↔ d ∈ B' := by rw [← hpre, mem_preimage]
  refine bijective_map_of_attach R G hB' f ?_ hd (fun d d' h => ?_) n hm
  · refine (hB.isClosedMap_subtype_val.sumElim f.continuous.isClosedMap).isQuotientMap
      (continuous_subtype_val.sumElim f.continuous) fun x => ?_
    by_cases hx : x ∈ B
    · exact ⟨.inl ⟨x, hx⟩, rfl⟩
    · obtain ⟨d, -, rfl⟩ := hbij.surjOn hx
      exact ⟨.inr d, rfl⟩
  · by_cases h' : d ∈ B'
    · exact .inr ⟨h', (hd d').1 (h ▸ (hd d).2 h')⟩
    · exact .inl (hbij.injOn h' (fun h'' => h' ((hd d).1 (h ▸ (hd d').2 h''))) h)

/-- A closed set that is homeomorphic to a neighbourhood retract is one. -/
theorem isNbhdRetract_of_homeomorph {E F : Type} [MetricSpace E] [MetricSpace F]
    [TietzeExtension.{0, 0} E] {A : Set E} {B : Set F} (hA : IsNbhdRetract A) (hB : IsClosed B)
    (e : B ≃ₜ A) : IsNbhdRetract B := by
  classical
  obtain ⟨V, hV, hAV, r, hr, hrm, hrid⟩ := hA
  obtain ⟨g, hg⟩ := ContinuousMap.exists_restrict_eq hB ⟨fun x => (e x : E), by fun_prop⟩
  have hg' (x : B) : g x = e x := DFunLike.congr_fun hg x
  let ρ : F → F := fun x => if h : r (g x) ∈ A then e.symm ⟨r (g x), h⟩ else x
  have hρ x (hx : r (g x) ∈ A) : ρ x = e.symm ⟨r (g x), hx⟩ := dif_pos hx
  refine ⟨g ⁻¹' V, hV.preimage g.continuous, fun x hx => ?_, ρ, ?_, fun x hx => ?_, fun x hx => ?_⟩
  · rw [mem_preimage, hg' ⟨x, hx⟩]
    exact hAV (e ⟨x, hx⟩).2
  · rw [continuousOn_iff_continuous_domRestrict]
    exact (continuous_subtype_val.comp (e.symm.continuous.comp
      ((hr.comp g.continuous.continuousOn fun x hx => hx).domRestrict.subtype_mk
        fun x => hrm x.2))).congr fun x => (hρ x (hrm x.2)).symm
  · rw [hρ x (hrm hx)]
    exact (e.symm _).2
  · have h : r (g x) = e ⟨x, hx⟩ := by
      rw [hg' ⟨x, hx⟩]
      exact hrid (e ⟨x, hx⟩).2
    rw [hρ x (h ▸ (e ⟨x, hx⟩).2)]
    simp only [h, Subtype.coe_eta, e.symm_apply_apply, id]

/-- A compact neighbourhood retract is cofibred in every other one that contains it. -/
theorem cofibred_of_isNbhdRetract {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {A C : Set E} (hA : IsCompact A) (hC : IsClosed C) (hCA : C ⊆ A)
    (hrA : IsNbhdRetract A) (hrC : IsNbhdRetract C) : Cofibred {x : A | x.1 ∈ C} := by
  obtain ⟨R, hR, hRm, hRid⟩ :=
    SkeinStructure.PlaneCurve.exists_retraction_cylinder hA hC hCA hrA hrC
  have hp (p : A × I) : (p.1.1, p.2.1) ∈ A ×ˢ Icc (0 : ℝ) 1 := ⟨p.1.2, p.2.2⟩
  have hRA (p : A × I) : R (p.1.1, p.2.1) ∈ A ×ˢ Icc (0 : ℝ) 1 := by
    rcases hRm (hp p) with h | h
    · exact ⟨h.1, Icc_subset_Icc le_rfl zero_le_one h.2⟩
    · exact ⟨hCA h.1, h.2⟩
  have hcont : Continuous fun p : A × I => R (p.1.1, p.2.1) :=
    hR.comp_continuous (by fun_prop) hp
  refine cofibred_of_retraction (hC.preimage continuous_subtype_val)
    ⟨fun p => (⟨(R (p.1.1, p.2.1)).1, (hRA p).1⟩, ⟨(R (p.1.1, p.2.1)).2, (hRA p).2⟩),
      (hcont.fst.subtype_mk _).prodMk (hcont.snd.subtype_mk _)⟩ (fun p => ?_) (fun x => ?_)
    fun x hx t => ?_
  · rcases hRm (hp p) with h | h
    · exact .inl (Subtype.ext (le_antisymm h.2.2 h.2.1))
    · exact .inr h.1
  · have h : R (x.1, 0) = (x.1, 0) := hRid (.inl ⟨x.2, left_mem_Icc.2 le_rfl⟩)
    exact Prod.ext (Subtype.ext (congrArg Prod.fst h)) (Subtype.ext (congrArg Prod.snd h))
  · have h : R (x.1, t.1) = (x.1, t.1) := hRid (.inr ⟨hx, t.2⟩)
    exact Prod.ext (Subtype.ext (congrArg Prod.fst h)) (Subtype.ext (congrArg Prod.snd h))

end FurtherNotions.WeightFiltration
