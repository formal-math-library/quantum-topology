/-
Two disjoint circles of a surface, cut one after the other in both orders.
-/
import Canon.Lemmas.Analysis.SmoothClamp
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.CutInduces
import Canon.Bridge.Proofs.Surface.DehnLickorish.CappedCurves

/-!
# Squares of cuts

Two disjoint circles that do not separate a surface together can be cut one after the other in both
orders. The two surfaces are diffeomorphic by the identity of the surface without the circles.

## Main results

* `FurtherProofs.FloerNaturality.Cut.exists_isSquare`.
-/

noncomputable section

open Set Filter Function Canon Canon.SimpleClosedCurve
open scoped Manifold ContDiff Topology

namespace FurtherProofs.FloerNaturality.Cut

open BasedSurface

variable {F : BasedSurface}

/-- The map to the capped surface is a local diffeomorphism off the circle. -/
theorem isLocalDiffeomorphAt_toFun (K : Cut F) {x : F} (hx : x ∉ K.curve.range) :
    IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ (K.cap.toFun : F → K.base) x :=
  ⟨{ toFun := K.cap.toFun
     invFun := K.cap.invFun
     source := K.curve.rangeᶜ
     target := K.cap.centresᶜ
     map_source' := K.cap.mapsTo_toFun
     map_target' := K.cap.mapsTo_invFun
     left_inv' := K.cap.leftInvOn
     right_inv' := K.cap.rightInvOn
     open_source := K.curve.isCompact_range.isClosed.isOpen_compl
     open_target := CutAndCap.isOpen_compl_centres
     contMDiffOn_toFun := K.cap.contMDiffOn_toFun
     contMDiffOn_invFun := K.cap.contMDiffOn_invFun }, hx, eqOn_refl _ _⟩

/-- The surface that is cut along the circle of `K` is cut along the circle of `K'`, with the band
of `K'` near that circle. -/
structure IsAlong (K K' : Cut F) (L' : Cut K.base) (r : ℝ) : Prop where
  pos : 0 < r
  disjoint : Disjoint K.curve.range K'.curve.range
  range_curve : L'.curve.range = K.cap.toFun '' K'.curve.range
  notMem (q : ℝ × ℝ) (hq : |q.2| < r) : K'.cap.band q ∉ K.curve.range
  band_eq (q : ℝ × ℝ) (hq : |q.2| < r) : L'.cap.band q = K.cap.toFun (K'.cap.band q)

/-- Of two disjoint circles that do not separate the surface together the second one can be cut
after the first one, with the same band. -/
theorem exists_isAlong {K K' : Cut F} (hd : Disjoint K.curve.range K'.curve.range)
    (hc : IsConnected (K.curve.range ∪ K'.curve.range)ᶜ) :
    ∃ (L' : Cut K.base) (r : ℝ), K.IsAlong K' L' r := by
  have hoff : K'.curve.range ⊆ K.curve.rangeᶜ := fun x hx hx' => Set.disjoint_left.1 hd hx' hx
  obtain ⟨γ, hγ, hγr⟩ := K.cap.exists_curve_toFun K'.curve hoff
  obtain ⟨r, hr, hrm⟩ := K'.cap.isAnnularBand_band.exists_pos_forall_strip_mem
    K.curve.isCompact_range.isClosed.isOpen_compl fun t => by
      rw [K'.cap.band_core]
      exact hoff ⟨t, rfl⟩
  obtain ⟨σ, hσ, hσ', hσi, hσr⟩ := SmoothReparam.exists_clamp (half_pos hr) (half_lt_self hr)
  have hb := Band.isAnnularBand_comp_prod K'.cap.isAnnularBand_band (u := id) contDiff_id
    (fun _ => rfl) (fun x => by simp) hσ hσ'
  have hbr : Set.range (K'.cap.band ∘ Prod.map id σ) ⊆ K.curve.rangeᶜ := by
    rintro _ ⟨q, rfl⟩
    exact hrm _ _ (hσr q.2).le
  have hσ0 : σ 0 = 0 := hσi 0 (by rw [abs_zero]; exact (half_pos hr).le)
  obtain ⟨c, hcb⟩ := γ.exists_cutAndCap_band
    (CutAndCap.isAnnularBand_toFun_comp (c := K.cap) hb hbr) fun t => by
      simp only [comp_apply, Prod.map_apply, id, hσ0, K'.cap.band_core]
      exact (hγ t).symm
  have hmem : ∀ x, K.cap.toFun x ∈ γ.range → x ∉ K.curve.range → x ∈ K'.curve.range := by
    rintro x hx hxK
    rw [hγr] at hx
    obtain ⟨y, hy, hyx⟩ := hx
    exact K.cap.leftInvOn.injOn (hoff hy) hxK hyx ▸ hy
  refine ⟨⟨γ, fun h => K'.notMem (hmem _ h K.notMem), ?_, c⟩, r / 2, half_pos hr, hd, hγr,
    fun q hq => hrm _ _ (hq.le.trans (half_le_self hr.le)), fun q hq => ?_⟩
  · have hA : K.cap.toFun '' (K.curve.range ∪ K'.curve.range)ᶜ = γ.rangeᶜ ∩ K.cap.centresᶜ := by
      refine Subset.antisymm ?_ ?_
      · rintro _ ⟨x, hx, rfl⟩
        exact ⟨fun h => hx (.inr (hmem x h fun h => hx (.inl h))),
          K.cap.mapsTo_toFun fun h => hx (.inl h)⟩
      · rintro y ⟨hy, hy'⟩
        refine ⟨K.cap.invFun y, fun h => h.elim (K.cap.mapsTo_invFun hy') fun h => hy ?_,
          K.cap.rightInvOn hy'⟩
        rw [hγr]
        exact ⟨_, h, K.cap.rightInvOn hy'⟩
    have hAc : IsConnected (γ.rangeᶜ ∩ K.cap.centresᶜ) := hA ▸ hc.image _
      (K.cap.contMDiffOn_toFun.continuousOn.mono (compl_subset_compl.2 subset_union_left))
    exact hAc.subset_closure inter_subset_left
      ((dense_compl_of_finite (EuclideanSpace ℝ (Fin 2))
        CutAndCap.finite_centres).open_subset_closure_inter γ.isCompact_range.isClosed.isOpen_compl)
  · obtain ⟨t, s⟩ := q
    show c.band (t, s) = _
    rw [hcb]
    simp only [comp_apply, Prod.map_apply, id]
    rw [hσi s hq.le]

namespace IsAlong

variable {K K' : Cut F} {L' : Cut K.base} {r : ℝ}

variable (K L') in
/-- The four caps of the surface that is cut twice. -/
def discs : Bool ⊕ Bool → EuclideanSpace ℝ (Fin 2) → L'.base :=
  Sum.elim (fun b v => L'.cap.toFun (K.disc b v)) L'.disc

variable (K L') in
/-- The map to the surface that is cut twice. -/
def map (x : F) : L'.base := L'.cap.toFun (K.cap.toFun x)

variable (K L') in
/-- The map back. -/
def inv (y : L'.base) : F := K.cap.invFun (L'.cap.invFun y)

/-- The images of the points off the first circle that lie on the second circle. -/
theorem toFun_mem_iff (h : K.IsAlong K' L' r) {x : F} (hx : x ∉ K.curve.range) :
    K.cap.toFun x ∈ L'.curve.range ↔ x ∈ K'.curve.range := by
  rw [h.range_curve]
  refine ⟨fun ⟨y, hy, hyx⟩ => ?_, mem_image_of_mem _⟩
  exact K.cap.leftInvOn.injOn (fun hy' => Set.disjoint_left.1 h.disjoint hy' hy) hx hyx ▸ hy

/-- The centres of the first caps do not lie on the second circle. -/
theorem centres_notMem (h : K.IsAlong K' L' r) {z : K.base} (hz : z ∈ K.cap.centres) :
    z ∉ L'.curve.range := by
  rw [h.range_curve]
  rintro ⟨y, hy, rfl⟩
  exact K.cap.mapsTo_toFun (fun hy' => Set.disjoint_left.1 h.disjoint hy' hy) hz

/-- The centres of the four caps. -/
theorem mem_range_discs {y : L'.base} : (y ∈ Set.range fun i => discs K L' i 0) ↔
    y ∈ L'.cap.toFun '' K.cap.centres ∪ L'.cap.centres := by
  rw [← K.range_disc_zero, ← L'.range_disc_zero]
  constructor
  · rintro ⟨b | b, rfl⟩
    · exact .inl ⟨_, ⟨b, rfl⟩, rfl⟩
    · exact .inr ⟨b, rfl⟩
  · rintro (⟨_, ⟨b, rfl⟩, rfl⟩ | ⟨b, rfl⟩)
    · exact ⟨.inl b, rfl⟩
    · exact ⟨.inr b, rfl⟩

/-- The four caps are smooth discs. -/
theorem isLocalDiffeomorphAt_discs (h : K.IsAlong K' L' r) (i : Bool ⊕ Bool) :
    IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ (discs K L' i) 0 := by
  obtain b | b := i
  · exact (K.isLocalDiffeomorph_disc b 0).comp (K := 𝓡 2) (P := L'.base)
      (L'.isLocalDiffeomorphAt_toFun (h.centres_notMem (K.range_disc_zero ▸ ⟨b, rfl⟩)))
  · exact L'.isLocalDiffeomorph_disc b 0

/-- Off the two circles the surface is mapped to the complement of the four centres. -/
theorem mapsTo_map (h : K.IsAlong K' L' r) : MapsTo (map K L') (K.curve.range ∪ K'.curve.range)ᶜ
    (Set.range fun i => discs K L' i 0)ᶜ := fun x hx hy => by
  have hxK : x ∉ K.curve.range := fun h => hx (.inl h)
  have hxL : K.cap.toFun x ∉ L'.curve.range := fun h' => hx (.inr ((h.toFun_mem_iff hxK).1 h'))
  rcases mem_range_discs.1 hy with ⟨z, hz, hzx⟩ | hy
  · exact K.cap.mapsTo_toFun hxK (L'.cap.leftInvOn.injOn (h.centres_notMem hz) hxL hzx ▸ hz)
  · exact L'.cap.mapsTo_toFun hxL hy

/-- The map back is off the two circles. -/
theorem mapsTo_inv (h : K.IsAlong K' L' r) : MapsTo (inv K L') (Set.range fun i => discs K L' i 0)ᶜ
    (K.curve.range ∪ K'.curve.range)ᶜ := fun y hy hx => by
  have hyL : y ∉ L'.cap.centres := fun h' => hy (mem_range_discs.2 (.inr h'))
  have hyK : L'.cap.invFun y ∉ K.cap.centres := fun h' => hy (mem_range_discs.2
    (.inl ⟨_, h', L'.cap.rightInvOn hyL⟩))
  rcases hx with hx | hx
  · exact K.cap.mapsTo_invFun hyK hx
  · refine L'.cap.mapsTo_invFun hyL ?_
    rw [h.range_curve]
    exact ⟨_, hx, K.cap.rightInvOn hyK⟩

/-- The map back is a left inverse. -/
theorem leftInvOn_inv (h : K.IsAlong K' L' r) :
    LeftInvOn (inv K L') (map K L') (K.curve.range ∪ K'.curve.range)ᶜ := fun x hx => by
  have hxK : x ∉ K.curve.range := fun h => hx (.inl h)
  have hxL : K.cap.toFun x ∉ L'.curve.range := fun h' => hx (.inr ((h.toFun_mem_iff hxK).1 h'))
  rw [inv, map, L'.cap.leftInvOn hxL, K.cap.leftInvOn hxK]

/-- The map back is a right inverse. -/
theorem leftInvOn_map : LeftInvOn (map K L') (inv K L') (Set.range fun i => discs K L' i 0)ᶜ :=
    fun y hy => by
  have hyL : y ∉ L'.cap.centres := fun h' => hy (mem_range_discs.2 (.inr h'))
  have hyK : L'.cap.invFun y ∉ K.cap.centres := fun h' => hy (mem_range_discs.2
    (.inl ⟨_, h', L'.cap.rightInvOn hyL⟩))
  rw [inv, map, K.cap.rightInvOn hyK, L'.cap.rightInvOn hyL]

/-- The map to the surface that is cut twice is smooth off the two circles. -/
theorem contMDiffAt_map (h : K.IsAlong K' L' r) {x : F} (hx : x ∉ K.curve.range ∪ K'.curve.range) :
    ContMDiffAt (𝓡 2) (𝓡 2) ∞ (map K L') x :=
  have hxK : x ∉ K.curve.range := fun h => hx (.inl h)
  (CutAndCap.contMDiffAt_toFun fun h' => hx (.inr ((h.toFun_mem_iff hxK).1 h'))).comp x
    (CutAndCap.contMDiffAt_toFun hxK)

/-- The map back is smooth off the four centres. -/
theorem contMDiffAt_inv {y : L'.base} (hy : y ∉ Set.range fun i => discs K L' i 0) :
    ContMDiffAt (𝓡 2) (𝓡 2) ∞ (inv K L') y :=
  have hyL : y ∉ L'.cap.centres := fun h' => hy (mem_range_discs.2 (.inr h'))
  (CutAndCap.contMDiffAt_invFun fun h' => hy (mem_range_discs.2
    (.inl ⟨_, h', L'.cap.rightInvOn hyL⟩))).comp y (CutAndCap.contMDiffAt_invFun hyL)

/-- The map to the surface that is cut twice preserves orientations. -/
theorem preservesOrientationAt_map (h : K.IsAlong K' L' r) {x : F}
    (hx : x ∉ K.curve.range ∪ K'.curve.range) :
    PreservesOrientationAt F.surface.orientation L'.base.surface.orientation (map K L') x :=
  have hxK : x ∉ K.curve.range := fun h => hx (.inl h)
  have hxL : K.cap.toFun x ∉ L'.curve.range := fun h' => hx (.inr ((h.toFun_mem_iff hxK).1 h'))
  PreservesOrientationAt.comp (o' := K.base.surface.orientation)
    (L'.cap.preservesOrientationAt _ hxL) (K.cap.preservesOrientationAt _ hxK)
    ((CutAndCap.contMDiffAt_toFun hxL).mdifferentiableAt (by simp))
    ((CutAndCap.contMDiffAt_toFun hxK).mdifferentiableAt (by simp))

/-- The map back preserves orientations. -/
theorem preservesOrientationAt_inv {y : L'.base} (hy : y ∉ Set.range fun i => discs K L' i 0) :
    PreservesOrientationAt L'.base.surface.orientation F.surface.orientation (inv K L') y :=
  have hyL : y ∉ L'.cap.centres := fun h' => hy (mem_range_discs.2 (.inr h'))
  have hyK : L'.cap.invFun y ∉ K.cap.centres := fun h' => hy (mem_range_discs.2
    (.inl ⟨_, h', L'.cap.rightInvOn hyL⟩))
  PreservesOrientationAt.comp (o' := K.base.surface.orientation)
    (CutAndCap.preservesOrientationAt_invFun hyK) (CutAndCap.preservesOrientationAt_invFun hyL)
    ((CutAndCap.contMDiffAt_invFun hyK).mdifferentiableAt (by simp))
    ((CutAndCap.contMDiffAt_invFun hyL).mdifferentiableAt (by simp))

/-- Near the centres of the caps of one circle both surfaces are read by the same points. -/
theorem eventually_exists_map_eq {L : Cut K'.base} {s : ℝ} (h : K'.IsAlong K L s) (b : Bool) :
    ∀ᶠ v in 𝓝[≠] 0, ∃ x ∉ K.curve.range ∪ K'.curve.range,
      map K L' x = discs K L' (.inl b) v ∧ map K' L x = discs K' L (.inr b) v := by
  filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds _ h.pos), self_mem_nhdsWithin] with v hv
    hv0
  obtain ⟨q, hq, hqb, hqv, hqv', hqd⟩ := K.exists_band_eq b hv0
  have h1 : |q.2| < s := hqv ▸ mem_ball_zero_iff.1 hv
  refine ⟨K.cap.band q, fun hx => hx.elim (K.band_notMem hq) (h.notMem q h1),
    congrArg L'.cap.toFun hqd, ?_⟩
  rw [map, ← h.band_eq q h1, L.toFun_band hq, hqb, hqv']
  rfl

/-- **Two disjoint circles are cut in both orders.** -/
theorem exists_isSquare (h : K.IsAlong K' L' r) {L : Cut K'.base} {s : ℝ} (h' : K'.IsAlong K L s) :
    ∃ g : Diffeo L'.base L.base, K.IsSquare K' L' L g := by
  have hU : (K'.curve.range ∪ K.curve.range)ᶜ = (K.curve.range ∪ K'.curve.range)ᶜ := by
    rw [union_comm]
  have hr : (Set.range fun i : Bool ⊕ Bool => discs K' L i.swap 0) =
      Set.range fun i => discs K' L i 0 :=
    (Equiv.sumComm Bool Bool).surjective.range_comp fun i => discs K' L i 0
  have hm := h'.mapsTo_map
  have hi := h'.mapsTo_inv
  have hl := h'.leftInvOn_inv
  rw [hU] at hm hi hl
  obtain ⟨Φ, hΦ, -⟩ := exists_diffeomorph_of_discs (d := discs K L')
    (d' := fun i => discs K' L i.swap) h.isLocalDiffeomorphAt_discs
    (fun i => h'.isLocalDiffeomorphAt_discs i.swap) (f := map K' L ∘ inv K L')
    (g := map K L' ∘ inv K' L)
    (fun y hy => (h'.contMDiffAt_map (union_comm _ _ ▸ h.mapsTo_inv hy)).comp y
      (contMDiffAt_inv hy))
    (hr ▸ fun y hy => (h.contMDiffAt_map (hi hy)).comp y (contMDiffAt_inv hy))
    (hr ▸ hm.comp h.mapsTo_inv) (hr ▸ h.mapsTo_map.comp hi)
    (fun y hy => by
      rw [comp_apply, comp_apply, hl (h.mapsTo_inv hy), leftInvOn_map hy])
    (hr ▸ fun y hy => by
      rw [comp_apply, comp_apply, h.leftInvOn_inv (hi hy), leftInvOn_map hy])
    (by
      rintro (b | b)
      · filter_upwards [h'.eventually_exists_map_eq (L' := L') b] with v ⟨x, hx, h1, h2⟩
        rw [comp_apply, ← h1, h.leftInvOn_inv hx, h2]
        rfl
      · filter_upwards [h.eventually_exists_map_eq (L' := L) b] with v ⟨x, hx, h1, h2⟩
        rw [comp_apply, ← h2, h.leftInvOn_inv (union_comm _ _ ▸ hx), h1]
        rfl)
  have hx : ∀ x ∉ K.curve.range ∪ K'.curve.range, Φ (map K L' x) = map K' L x := fun x hx => by
    rw [hΦ _ (h.mapsTo_map hx), comp_apply, h.leftInvOn_inv hx]
  have hp : F.point ∉ K.curve.range ∪ K'.curve.range := fun h => h.elim K.notMem K'.notMem
  have hy := h.mapsTo_map hp
  have hpi : inv K L' (map K L' F.point) ∉ K'.curve.range ∪ K.curve.range := by
    rw [h.leftInvOn_inv hp, union_comm]
    exact hp
  have ho : PreservesOrientationAt L'.base.surface.orientation L.base.surface.orientation
      (map K' L ∘ inv K L') (map K L' F.point) :=
    PreservesOrientationAt.comp (h'.preservesOrientationAt_map hpi) (preservesOrientationAt_inv hy)
      ((h'.contMDiffAt_map hpi).mdifferentiableAt (by simp))
      ((contMDiffAt_inv hy).mdifferentiableAt (by simp))
  obtain ⟨g, rfl⟩ := BasedSurface.exists_diffeo Φ (hx _ hp) (ho.congr (eventually_of_mem
    ((finite_range fun i => discs K L' i 0).isClosed.isOpen_compl.mem_nhds hy) fun y hy => hΦ y hy))
  exact ⟨g, h.disjoint, h'.range_curve.symm, h.range_curve.symm, hx⟩

end IsAlong

/-- **Two disjoint circles that do not separate the surface together** are cut in both orders. -/
theorem exists_isSquare {K K' : Cut F} (hd : Disjoint K.curve.range K'.curve.range)
    (hc : IsConnected (K.curve.range ∪ K'.curve.range)ᶜ) :
    ∃ (L' : Cut K.base) (L : Cut K'.base) (h : Diffeo L'.base L.base), K.IsSquare K' L' L h := by
  obtain ⟨L', r, h⟩ := exists_isAlong hd hc
  obtain ⟨L, s, h'⟩ := exists_isAlong hd.symm (by rwa [union_comm])
  exact ⟨L', L, h.exists_isSquare h'⟩

end FurtherProofs.FloerNaturality.Cut

end
