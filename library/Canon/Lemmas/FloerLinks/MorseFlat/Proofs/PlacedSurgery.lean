/-
Flat events moved to another disc and height.
-/
import Canon.Lemmas.FloerLinks.MorseFlat.PlacedDrawing
import Canon.Lemmas.FloerLinks.MorseFlat.PlacedMaps
import Canon.Lemmas.FloerLinks.MorseFlat.Proofs.SaddleEvent
import Canon.Lemmas.FloerLinks.MorseFlat.TranslatedCobordism
import Canon.Lemmas.FloerLinks.MoveStep.Placement.MovedModels

/-!
# Placed flat events

A flat event over a disc about the origin, at height nought, of a translated cobordism gives one
of the cobordism over any disc and at any height: the diagrams go back by a similarity of the
plane, and the placements by that similarity and the translation.

## Main results

* `FloerLinks.MorseFlat.IsFlatSurgery.placed`: the placed flat event.
* `FloerLinks.MorseFlat.exists_placedSaddle`: a saddle window at any place is a flat saddle
  over any disc of a drawing that a rim splits.
-/

open Set GlFoam FoamCat Knot
open FloerLinks.MovePlacement (dilation)
open scoped Manifold ContDiff

noncomputable section

namespace FloerLinks.MorseFlat

private abbrev R3 := EuclideanSpace ℝ (Fin 3)

/-- The translation that takes the point over `c` at height `z₀` to the origin. -/
def centring (c : ℝ × ℝ) (z₀ : ℝ) : R3 := !₂[-c.1, -c.2, -z₀]

/-- Its shadow. -/
theorem planeProj_centring (c : ℝ × ℝ) (z₀ : ℝ) :
    planeProj (centring c z₀) = -c ∧ planeProj (-centring c z₀) = c := by
  constructor <;> ext <;> simp [planeProj, centring]

variable {o c : ℝ × ℝ} {ρ r : ℝ}

/-- A point is in a disc about `c` exactly when, moved back, it is in the one about the origin. -/
theorem sub_mem_roundDisc_zero_iff {p : ℝ × ℝ} (hr : r ≠ 0) :
    (p - c ∈ roundDisc 0 r ↔ p ∈ roundDisc c r) ∧
      (p - c ∈ interior (roundDisc 0 r) ↔ p ∈ interior (roundDisc c r)) := by
  simp [mem_roundDisc_iff_discFun, mem_interior_iff_discFun hr, discFun]

/-- The similarity of two discs, with the one centre at the origin. -/
theorem dilation_zero_apply (hρ : 0 < ρ) (hr : 0 < r) (q : ℝ × ℝ) :
    (dilation o 0 hρ hr).map q = (r / ρ) • (q - o) := by
  show (0 : ℝ × ℝ) + (r / ρ) • (-o + q) = _
  rw [zero_add, neg_add_eq_sub]

/-- The similarity takes disc, interior and rim to those about the origin. -/
theorem dilation_mem_iff (hρ : 0 < ρ) (hr : 0 < r) (q : ℝ × ℝ) :
    ((dilation o 0 hρ hr).map q ∈ roundDisc 0 r ↔ q ∈ roundDisc o ρ) ∧
      ((dilation o 0 hρ hr).map q ∈ interior (roundDisc 0 r) ↔ q ∈ interior (roundDisc o ρ)) ∧
      ((dilation o 0 hρ hr).map q ∈ frontier (roundDisc 0 r) ↔ q ∈ frontier (roundDisc o ρ)) := by
  have h : discFun 0 r ((dilation o 0 hρ hr).map q) = (r / ρ) ^ 2 * discFun o ρ q := by
    rw [dilation_zero_apply]
    simp only [discFun, Prod.smul_fst, Prod.smul_snd, Prod.fst_sub, Prod.snd_sub, smul_eq_mul,
      Prod.fst_zero, Prod.snd_zero, sub_zero]
    field_simp
  have hk : 0 < (r / ρ) ^ 2 := pow_pos (div_pos hr hρ) 2
  simp only [mem_roundDisc_iff_discFun, mem_interior_iff_discFun hr.ne',
    mem_interior_iff_discFun hρ.ne', mem_frontier_iff_discFun hr.ne',
    mem_frontier_iff_discFun hρ.ne', h]
  exact ⟨⟨fun h => nonpos_of_mul_nonpos_right h hk, fun h => mul_nonpos_of_nonneg_of_nonpos hk.le h⟩,
    by rw [← smul_eq_mul, smul_neg_iff_of_pos_left hk],
    by simp [hk.ne']⟩

/-- The similarity back takes the disc about the origin onto the disc. -/
theorem symm_image_roundDisc (hρ : 0 < ρ) (hr : 0 < r) :
    (dilation o 0 hρ hr).symm.map '' roundDisc 0 r = roundDisc o ρ := by
  rw [← MovePlacement.image_dilation (c := o) (c' := 0) hρ hr, image_image]
  simp [OrientedAffine.symm]

variable {n₀ n₁ : ℕ} {K₀ : Link 𝓘(ℝ, R3) R3 n₀} {K₁ : Link 𝓘(ℝ, R3) R3 n₁}
  {D : DrawnDiagram} {hc : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)} {z₀ : ℝ}

/-- The placement moved to the origin. -/
def centred (hc : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)) (A : OrientedAffine) (c : ℝ × ℝ) : (ℝ × ℝ) ≃ₜ (ℝ × ℝ) :=
  (A.planeHomeo.symm.trans hc).trans (Homeomorph.addRight (-c))

/-- The moved placement of a moved point. -/
theorem centred_apply (A : OrientedAffine) (q : ℝ × ℝ) : centred hc A c (A.map q) = hc q - c := by
  show hc (A.planeHomeo.symm (A.planeHomeo q)) + -c = _
  rw [Homeomorph.symm_apply_apply, sub_eq_add_neg]

variable {N : ℕ} {d : ℤ} {E : LinkCobordism K₀ K₁} {T : LocalTerm N}

/-- **Flat events are placed.**  A flat event about the origin of the translated cobordism, from
the moved drawing, gives one over the disc about `o`. -/
theorem IsFlatSurgery.placed (hρ : 0 < ρ) (hr : 0 < r) {D₀ D₁ : DrawnDiagram}
    {F : GradedChainMap N D₀ D₁ d} {G : ℝ → (ℝ × ℝ) ≃ₜ (ℝ × ℝ)}
    (h : IsFlatSurgery (translated E (centring c z₀)) ((dilation o 0 hρ hr).diagram D) D₀ D₁
      (centred hc (dilation o 0 hρ hr) c) (roundDisc 0 r) (roundDisc 0 r) 0 T F G) :
    IsFlatSurgery E D ((dilation o 0 hρ hr).symm.diagram D₀)
      ((dilation o 0 hρ hr).symm.diagram D₁) hc (roundDisc o ρ) (roundDisc c r) z₀
      ((dilation o 0 hρ hr).symm.term T) ((dilation o 0 hρ hr).symm.chainMap F)
      fun z => ((dilation o 0 hρ hr).planeHomeo.trans (G z)).trans (Homeomorph.addRight c) := by
  have hmem := dilation_mem_iff (o := o) hρ hr
  set A := dilation o 0 hρ hr with hA
  set v := centring c z₀ with hv
  obtain ⟨hpv, hpv'⟩ := planeProj_centring c z₀
  rw [← hv] at hpv hpv'
  have himg : A.symm.map '' roundDisc 0 r = roundDisc o ρ := symm_image_roundDisc hρ hr
  have hback : ∀ {m : ℕ} (L : Link 𝓘(ℝ, R3) R3 m), (L.translate v).translate (-v) = L :=
    fun L => Link.ext fun i s => by simp
  have hiso : ∃ ψ : PlaneIsotopy, ∀ p, ψ.toFun 1 p = A.symm.map.symm p := by
    obtain ⟨ψ, hψ⟩ := exists_planeIsotopy_similarity (div_pos hr hρ) (-((r / ρ) • o))
    refine ⟨ψ, fun p => (hψ p).trans ?_⟩
    rw [show A.symm.map.symm p = A.map p from rfl, dilation_zero_apply, smul_sub, neg_add_eq_sub]
  have hg : ∀ z p, ((A.planeHomeo.trans (G z)).trans (Homeomorph.addRight c)) (A.symm.map p) =
      G z p + planeProj (-v) := fun z p => by
    show G z (A.map (A.map.symm p)) + c = _
    rw [AffineEquiv.apply_symm_apply, hpv']
  have hcar : ∀ x z, (x, z) ∈ E.carrier ↔ (x + v, z) ∈ (translated E v).carrier := fun x z => by
    rw [mem_carrier_translated, add_sub_cancel_right]
  have hproj : ∀ x, planeProj (x + v) = planeProj x - c := fun x => by
    rw [planeProj_add, hpv, sub_eq_add_neg]
  refine ⟨(A.symm.isUncoloured_diagram _).2 h.uncoloured₀,
    (A.symm.isUncoloured_diagram _).2 h.uncoloured₁,
    MovePlacement.crossingsApart_diagram _ h.apart₀,
    MovePlacement.crossingsApart_diagram _ h.apart₁,
    hback K₀ ▸ draws_moved h.draws₀ A.symm (-v) hiso (hg 0),
    hback K₁ ▸ draws_moved h.draws₁ A.symm (-v) hiso (hg 1), ?_, ?_,
    himg ▸ MovePlacement.touchesRimAtEnds_diagram _ h.touches₀,
    himg ▸ MovePlacement.touchesRimAtEnds_diagram _ h.touches₁,
    himg ▸ isFlatMap_chainMap A.symm h.isMap, ?_, fun z q hq => ?_, ?_,
    fun z hz x hx => ?_, fun z hz x hx => ?_⟩
  · have := A.symm.agreeOutside_diagram h.agree₀
    rwa [A.diagram_symm_diagram, himg] at this
  · have := A.symm.agreeOutside_diagram h.agree₁
    rwa [A.diagram_symm_diagram, himg] at this
  · exact (h.continuous.comp (continuous_fst.prodMk
      (A.planeHomeo.continuous.comp continuous_snd))).add continuous_const
  · show G z (A.map q) + c = hc q
    rw [h.eqOn z (fun hi => hq ((hmem q).2.1.1 hi)), centred_apply, sub_add_cancel]
  · ext p
    constructor
    · rintro ⟨q, hq, rfl⟩
      refine (sub_mem_roundDisc_zero_iff hr.ne').1.1 ?_
      show G 0 (A.map q) + c - c ∈ _
      rw [add_sub_cancel_right, ← h.image]
      exact mem_image_of_mem _ ((hmem q).1.2 hq)
    · intro hp
      obtain ⟨q, hq, e⟩ := h.image.ge ((sub_mem_roundDisc_zero_iff hr.ne').1.2 hp)
      refine ⟨A.map.symm q, (hmem _).1.1 (by rwa [AffineEquiv.apply_symm_apply]), ?_⟩
      show G 0 (A.map (A.map.symm q)) + c = p
      rw [AffineEquiv.apply_symm_apply, e, sub_add_cancel]
  · rw [hcar, h.rest z hz _ (fun hp => hx ((sub_mem_roundDisc_zero_iff hr.ne').1.1 (hproj x ▸ hp))),
      Link.mem_carrier_translate, add_sub_cancel_right]
  · rw [hcar, h.levels z hz _ (by rw [hproj]; exact (sub_mem_roundDisc_zero_iff hr.ne').1.2 hx)]
    refine and_congr ?_ ⟨?_, ?_⟩
    · simp [hv, centring, ← sub_eq_add_neg, sub_eq_zero]
    · rintro ⟨q, hq, e, hT⟩
      refine ⟨A.map.symm q, (hmem _).1.1 (by rwa [AffineEquiv.apply_symm_apply]), ?_, ?_⟩
      · show G z (A.map (A.map.symm q)) + c = _
        rw [AffineEquiv.apply_symm_apply, e, hproj, sub_add_cancel]
      · rw [A.symm.support_term]
        exact ⟨(q, z), hT, rfl⟩
    · rintro ⟨q, hq, e, hT⟩
      refine ⟨A.map q, (hmem q).1.2 hq, ?_, ?_⟩
      · rw [hproj]
        exact eq_sub_of_add_eq e
      · rw [A.symm.support_term] at hT
        obtain ⟨⟨q', z'⟩, hT', e'⟩ := hT
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj e'
        show (A.map (A.map.symm q'), z') ∈ T.support
        rwa [AffineEquiv.apply_symm_apply]

variable {P : LinkCobordism K₀ K₁} {t ε : ℝ} {w θ : ℝ → ℝ}

/-- **A saddle window at any place.**  If the cobordism, moved so that the point over `c` at height
`z₀` is the origin, is a saddle window of radius `r`, and a drawing of its first end is split by
the rim of the disc of radius `ρ` about `o`, which its placement takes onto that about `c`, by the
similarity on the rim, then it is isotopic to a flat saddle over that disc. -/
theorem exists_placedSaddle (h : IsSaddleSlab (translated P (centring c z₀)).toSlab t ε r w θ)
    (hρ : 0 < ρ) (hdraw : Draws D K₀ hc) (hu : D.IsUncoloured) (ha : CrossingsApart D)
    (hfit : ∀ e, InDisc D (roundDisc o ρ) e ∨
      segment ℝ (D.tail e) (D.head e) ∩ interior (roundDisc o ρ) = ∅)
    (hquad : ∀ x, Disjoint (convexHull ℝ (corners D x)) (roundDisc o ρ))
    (hkeep : ∀ p, (hc p ∈ roundDisc c r ↔ p ∈ roundDisc o ρ) ∧
      (hc p ∈ interior (roundDisc c r) ↔ p ∈ interior (roundDisc o ρ)))
    (hfix : ∀ p ∈ frontier (roundDisc o ρ), hc p = c + (r / ρ) • (p - o)) :
    ∃ (E : LinkCobordism K₀ K₁) (D₀ D₁ : DrawnDiagram) (T : LocalTerm N)
      (F : GradedChainMap N D₀ D₁ ((N : ℤ) - 1)) (G : ℝ → (ℝ × ℝ) ≃ₜ (ℝ × ℝ)), P.IsotopicB E ∧
        IsFlatSurgery E D ((dilation o 0 hρ h.radius_pos).symm.diagram D₀)
          ((dilation o 0 hρ h.radius_pos).symm.diagram D₁) hc (roundDisc o ρ) (roundDisc c r) z₀
          ((dilation o 0 hρ h.radius_pos).symm.term T)
          ((dilation o 0 hρ h.radius_pos).symm.chainMap F) G ∧
        HasLevelStep 4 (roundDisc o ρ) ((dilation o 0 hρ h.radius_pos).symm.term T)
          ((dilation o 0 hρ h.radius_pos).symm.chainMap F) := by
  have hr := h.radius_pos
  have hmem := dilation_mem_iff (o := o) hρ hr
  obtain ⟨hpv, -⟩ := planeProj_centring c z₀
  set A := dilation o 0 hρ hr with hA
  obtain ⟨E, ρ', hiso, hρc, hρm, hρ₀, hρ₁, hρt, hE'⟩ :=
    exists_retimed P (a := 5 / 8) (by norm_num) h.time_mem
  have hseg : ∀ q, A.map (A.map.symm q) = q := A.map.apply_symm_apply
  have himg : A.map '' roundDisc o ρ = roundDisc 0 r := MovePlacement.image_dilation hρ hr
  have hR : IsRimDrawing (A.diagram D) (K₀.translate (centring c z₀)) (centred hc A c) r := by
    refine ⟨draws_moved hdraw A _ ?_ fun p => ?_, (A.isUncoloured_diagram _).2 hu,
      MovePlacement.crossingsApart_diagram A ha, fun e => ?_, fun x => ?_, fun p => ?_, ?_,
      fun i θ e => h.transversal i θ ((mem_roundDisc_zero_iff.2 hr.ne').2.1 e)⟩
    · obtain ⟨ψ, hψ⟩ := exists_planeIsotopy_similarity (div_pos hρ hr) o
      refine ⟨ψ, fun p => (hψ p).trans (A.map.injective ?_)⟩
      rw [hseg, dilation_zero_apply, add_sub_cancel_left, smul_smul]
      field_simp
      simp
    · rw [centred_apply, hpv, sub_eq_add_neg]
    · rw [← himg, A.interior_image]
      refine (hfit e).imp (A.inDisc_diagram (D := D) e).2 fun he => ?_
      show segment ℝ (A.map (D.tail e)) (A.map (D.head e)) ∩ _ = ∅
      rw [← A.image_segment, ← image_inter A.map.injective, he, image_empty]
    · have hcorn : corners (A.diagram D) x = A.map '' corners D x := by
        simp [corners, image_insert_eq]
      rw [← himg, hcorn, ← A.image_convexHull]
      exact (hquad x).image (fun a _ b _ e => A.map.injective e) (subset_univ _) (subset_univ _)
    · obtain ⟨q, rfl⟩ := A.map.surjective p
      rw [centred_apply, (sub_mem_roundDisc_zero_iff hr.ne').1, (sub_mem_roundDisc_zero_iff hr.ne').2,
        (hkeep q).1, (hkeep q).2]
      exact ⟨(hmem q).1.symm, (hmem q).2.1.symm⟩
    · intro p hp
      obtain ⟨q, rfl⟩ := A.map.surjective p
      rw [centred_apply, hfix q ((hmem q).2.2.1 hp), dilation_zero_apply, add_sub_cancel_left, id]
  obtain ⟨D₀, D₁, T, F, G, hlev, hf⟩ := h.exists_flatSaddle_of_retimed (N := N) hR hρc hρm hρ₀ hρ₁ hρt
    (E' := translated E (centring c z₀)) fun z x => by
      rw [mem_carrier_translated, hE', mem_carrier_translated]
  exact ⟨E, D₀, D₁, T, F, _, hiso, hf.placed hρ hr, symm_image_roundDisc hρ hr ▸ hlev.chainMap A.symm⟩

end FloerLinks.MorseFlat

end
