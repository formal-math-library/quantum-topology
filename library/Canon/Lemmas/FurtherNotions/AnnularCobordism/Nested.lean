/-
Dotted surfaces of the annulus inside each other.
-/
import Canon.Lemmas.FurtherNotions.AnnularCobordism.Stretching

/-!
# One annulus inside the other

The annulus is moved into the unit disc, by `r ↦ r / (1 + r)`, and out of it, by `r ↦ 1 + r`.  So
two curves, or two dotted surfaces, of the annulus are put inside each other.  This is bilinear on
morphisms and respects composition.

## Main definitions

* `FurtherNotions.AnnularCobordism.Curve.nest`, `FurtherNotions.AnnularCobordism.DottedSurface.nest`: one
  curve, or one dotted surface, inside the other.
* `FurtherNotions.AnnularCobordism.nestMor`: one morphism inside the other.
* `FurtherNotions.AnnularCobordism.copair φ ψ`: the change of the radii of nested curves which is `φ`
  inside and `ψ` outside.

## Main results

* `FurtherNotions.AnnularCobordism.nestMor_comp`: composition.
* `FurtherNotions.AnnularCobordism.DottedSurface.isStretch_copair`: changes of the radii of nested
  surfaces.
-/

open Set TopologicalSpace Function
open scoped ContDiff Topology

noncomputable section

namespace FurtherNotions.AnnularCobordism

open DottedSurface

/-- The change of the radii that moves the annulus into the unit disc. -/
def inward (r : ℝ) : ℝ := r / (1 + r)

/-- The change of the radii that moves the annulus out of the unit disc. -/
def outward (r : ℝ) : ℝ := 1 + r

/-- All levels with all radii. -/
def allRadii : Set (ℝ × ℝ) := univ ×ˢ Ioi 0

/-- The levels and radii form an open set. -/
theorem isOpen_allRadii : IsOpen allRadii := isOpen_univ.prod isOpen_Ioi

/-- All points off the axis. -/
theorem mem_space_allRadii {q : ℂ × ℝ} : q ∈ space allRadii ↔ q.1 ≠ 0 := by
  rw [← norm_pos_iff]
  exact and_iff_right (mem_univ _)

/-- The new radii inside are positive. -/
theorem inward_pos {r : ℝ} (hr : 0 < r) : 0 < inward r := div_pos hr (by linarith)

/-- The new radii outside are positive. -/
theorem outward_pos {r : ℝ} (hr : 0 < r) : 0 < outward r := add_pos one_pos hr

/-- The new radii inside are less than `1`. -/
theorem inward_lt_one {r : ℝ} (hr : 0 < r) : inward r < 1 := by
  rw [inward, div_lt_one (by linarith)]
  linarith

/-- Moving into the unit disc is smooth and increasing. -/
theorem isLevelMap_inward : IsLevelMap allRadii fun _ => inward where
  isOpen := isOpen_allRadii
  contDiffOn := contDiff_snd.contDiffOn.div (contDiff_const.add contDiff_snd).contDiffOn
    fun p hp => by
      have : 0 < p.2 := hp.2
      show 1 + p.2 ≠ 0
      positivity
  radius_pos t r h := h.2
  pos t r h := inward_pos h.2
  lt t r s hr hs hrs := by
    have hr : 0 < r := hr.2
    have hs : 0 < s := hs.2
    rw [inward, inward, div_lt_div_iff₀ (by positivity) (by positivity)]
    linarith
  deriv_pos t r h := by
    have hr : 0 < r := h.2
    have h1 : HasDerivAt inward ((1 * (1 + r) - r * 1) / (1 + r) ^ 2) r :=
      (hasDerivAt_id r).div ((hasDerivAt_id r).const_add 1) (by positivity)
    rw [h1.deriv]
    have : 1 * (1 + r) - r * 1 = 1 := by ring
    rw [this]
    positivity

/-- Moving out of the unit disc is smooth and increasing. -/
theorem isLevelMap_outward : IsLevelMap allRadii fun _ => outward where
  isOpen := isOpen_allRadii
  contDiffOn := (contDiff_const.add contDiff_snd).contDiffOn
  radius_pos t r h := h.2
  pos t r h := outward_pos h.2
  lt t r s hr hs hrs := add_lt_add_right hrs 1
  deriv_pos t r h := by
    have h1 : HasDerivAt outward 1 r := (hasDerivAt_id r).const_add 1
    rw [h1.deriv]
    exact one_pos

/-- The set `X` inside the set `Y`. -/
def nestSet (X Y : Set (ℂ × ℝ)) : Set (ℂ × ℝ) :=
  stretch (fun _ => inward) '' X ∪ stretch (fun _ => outward) '' Y

variable {A B C D : Curve annulus} {k : Type*} [CommRing k]

/-- A dotted surface of the annulus lies off the axis. -/
theorem DottedSurface.subset_allRadii (W : DottedSurface A B) : W.carrier ⊆ space allRadii := by
  obtain ⟨K, -, hKM, hK⟩ := W.exists_isCompact
  exact fun q hq => mem_space_allRadii.2 (hKM (hK hq).1)

/-- The points inside lie over the unit disc. -/
theorem norm_stretch_inward_lt {q : ℂ × ℝ} (hq : q ∈ space allRadii) :
    ‖(stretch (fun _ => inward) q).1‖ < 1 := by
  rw [isLevelMap_inward.norm_stretch hq]
  exact inward_lt_one (isLevelMap_inward.radius_pos _ _ hq)

/-- The points outside do not lie over the unit disc. -/
theorem lt_norm_stretch_outward {q : ℂ × ℝ} (hq : q ∈ space allRadii) :
    1 < ‖(stretch (fun _ => outward) q).1‖ := by
  rw [isLevelMap_outward.norm_stretch hq]
  exact lt_add_of_pos_right 1 (isLevelMap_outward.radius_pos _ _ hq)

/-- A curve moved into the unit disc. -/
theorem Curve.exists_inward (A : Curve annulus) :
    ∃ A' : Curve annulus, A.IsStretch inward A' ∧ ∀ z ∈ A'.carrier, ‖z‖ < 1 := by
  obtain ⟨A', hA⟩ := A.exists_isStretch ⟨_, isLevelMap_inward, (cylinder A).subset_allRadii⟩
  refine ⟨A', hA, fun z hz => ?_⟩
  have h : (z, (0 : ℝ)) ∈ (cylinder A').carrier := ⟨hz, mem_univ _⟩
  rw [← hA.carrier_eq] at h
  obtain ⟨q, hq, hqz⟩ := h
  rw [← show (stretch (fun _ => inward) q).1 = z from congrArg Prod.fst hqz]
  exact norm_stretch_inward_lt ((cylinder A).subset_allRadii hq)

/-- A curve moved out of the unit disc. -/
theorem Curve.exists_outward (A : Curve annulus) :
    ∃ A' : Curve annulus, A.IsStretch outward A' ∧ ∀ z ∈ A'.carrier, 1 < ‖z‖ := by
  obtain ⟨A', hA⟩ := A.exists_isStretch ⟨_, isLevelMap_outward, (cylinder A).subset_allRadii⟩
  refine ⟨A', hA, fun z hz => ?_⟩
  have h : (z, (0 : ℝ)) ∈ (cylinder A').carrier := ⟨hz, mem_univ _⟩
  rw [← hA.carrier_eq] at h
  obtain ⟨q, hq, hqz⟩ := h
  rw [← show (stretch (fun _ => outward) q).1 = z from congrArg Prod.fst hqz]
  exact lt_norm_stretch_outward ((cylinder A).subset_allRadii hq)

/-- The level `0` of two cylinders inside each other. -/
theorem nestSet_cylinder {A' B' : Curve annulus} (hA : A.IsStretch inward A')
    (hB : B.IsStretch outward B') :
    {z | (z, (0 : ℝ)) ∈ nestSet (cylinder A).carrier (cylinder B).carrier} =
      A'.carrier ∪ B'.carrier := by
  rw [nestSet, hA.carrier_eq, hB.carrier_eq]
  ext z
  simp [cylinder]

/-- **The curve `A` inside the curve `B`.** -/
def Curve.nest (A B : Curve annulus) : Curve annulus where
  carrier := {z | (z, (0 : ℝ)) ∈ nestSet (cylinder A).carrier (cylinder B).carrier}
  isCompact := by
    obtain ⟨A', hA, -⟩ := A.exists_inward
    obtain ⟨B', hB, -⟩ := B.exists_outward
    rw [nestSet_cylinder hA hB]
    exact A'.isCompact.union B'.isCompact
  subset := by
    obtain ⟨A', hA, -⟩ := A.exists_inward
    obtain ⟨B', hB, -⟩ := B.exists_outward
    rw [nestSet_cylinder hA hB]
    exact union_subset A'.subset B'.subset
  isCurveAt := by
    obtain ⟨A', hA, hA'⟩ := A.exists_inward
    obtain ⟨B', hB, hB'⟩ := B.exists_outward
    rw [nestSet_cylinder hA hB]
    rintro p (hp | hp)
    · refine (A'.isCurveAt p hp).of_inter_eq (V := {z | ‖z‖ < 1})
        (isOpen_lt continuous_norm continuous_const) (hA' p hp) ?_
      ext z
      simp only [mem_inter_iff, mem_union, mem_ofPred_eq, and_congr_left_iff]
      exact fun hz => (or_iff_left fun h => (hB' z h).not_gt hz).symm
    · refine (B'.isCurveAt p hp).of_inter_eq (V := {z | 1 < ‖z‖})
        (isOpen_lt continuous_const continuous_norm) (hB' p hp) ?_
      ext z
      simp only [mem_inter_iff, mem_union, mem_ofPred_eq, and_congr_left_iff]
      exact fun hz => (or_iff_right fun h => (hA' z h).not_gt hz).symm

/-- The points of nested curves. -/
theorem Curve.carrier_nest {A' B' : Curve annulus} (hA : A.IsStretch inward A')
    (hB : B.IsStretch outward B') : (A.nest B).carrier = A'.carrier ∪ B'.carrier :=
  nestSet_cylinder hA hB

/-- **The dotted surface `W` inside the dotted surface `V`.** -/
def DottedSurface.nest (W : DottedSurface A B) (V : DottedSurface C D) :
    DottedSurface (A.nest C) (B.nest D) :=
  have key : ∃ (A' B' C' D' : Curve annulus) (W' : DottedSurface A' B') (V' : DottedSurface C' D'),
      nestSet W.carrier V.carrier = W'.carrier ∪ V'.carrier ∧
      nestSet W.dots V.dots = W'.dots ∪ V'.dots ∧ (∀ q ∈ W'.carrier, ‖q.1‖ < 1) ∧
      (∀ q ∈ V'.carrier, 1 < ‖q.1‖) ∧ (A.nest C).carrier = A'.carrier ∪ C'.carrier ∧
      (B.nest D).carrier = B'.carrier ∪ D'.carrier := by
    obtain ⟨A', hA, -⟩ := A.exists_inward
    obtain ⟨B', hB, -⟩ := B.exists_inward
    obtain ⟨C', hC, -⟩ := C.exists_outward
    obtain ⟨D', hD, -⟩ := D.exists_outward
    obtain ⟨W', hW⟩ := exists_isStretch hA hB ⟨_, isLevelMap_inward, W.subset_allRadii⟩ one_pos
      (fun _ _ _ => rfl) fun _ _ _ => rfl
    obtain ⟨V', hV⟩ := exists_isStretch hC hD ⟨_, isLevelMap_outward, V.subset_allRadii⟩ one_pos
      (fun _ _ _ => rfl) fun _ _ _ => rfl
    refine ⟨A', B', C', D', W', V', by rw [nestSet, hW.carrier_eq, hV.carrier_eq],
      by rw [nestSet, hW.dots_eq, hV.dots_eq], ?_, ?_, Curve.carrier_nest hA hC,
      Curve.carrier_nest hB hD⟩
    · rw [← hW.carrier_eq]
      rintro _ ⟨q, hq, rfl⟩
      exact norm_stretch_inward_lt (W.subset_allRadii hq)
    · rw [← hV.carrier_eq]
      rintro _ ⟨q, hq, rfl⟩
      exact lt_norm_stretch_outward (V.subset_allRadii hq)
  { carrier := nestSet W.carrier V.carrier
    dots := nestSet W.dots V.dots
    isClosed := by
      obtain ⟨A', B', C', D', W', V', h, -⟩ := key
      rw [h]
      exact W'.isClosed.union V'.isClosed
    isSurfaceAt := by
      obtain ⟨A', B', C', D', W', V', h, -, hW, hV, -⟩ := key
      rw [h]
      rintro p (hp | hp)
      · exact (W'.isSurfaceAt p hp).congr (isOpen_lt (f := fun q : ℂ × ℝ => ‖q.1‖) (by fun_prop)
          continuous_const) (hW p hp) fun q hq => or_iff_left fun h => (hV q h).not_gt hq
      · exact (V'.isSurfaceAt p hp).congr (isOpen_lt (g := fun q : ℂ × ℝ => ‖q.1‖)
          continuous_const (by fun_prop)) (hV p hp) fun q hq =>
            or_iff_right fun h => (hW q h).not_gt hq
    exists_isCompact := by
      obtain ⟨A', B', C', D', W', V', h, -⟩ := key
      obtain ⟨K, hK, hKM, hWK⟩ := W'.exists_isCompact
      obtain ⟨L, hL, hLM, hVL⟩ := V'.exists_isCompact
      rw [h]
      exact ⟨K ∪ L, hK.union hL, union_subset hKM hLM, union_subset
        (fun q hq => ⟨Or.inl (hWK hq).1, mem_univ _⟩) fun q hq => ⟨Or.inr (hVL hq).1, mem_univ _⟩⟩
    exists_collar := by
      obtain ⟨A', B', C', D', W', V', h, -, -, -, hAC, hBD⟩ := key
      obtain ⟨ε, hε, hW⟩ := W'.exists_collar
      obtain ⟨δ, hδ, hV⟩ := V'.exists_collar
      rw [h, hAC, hBD]
      exact ⟨min ε δ, lt_min hε hδ, fun z t =>
        ⟨fun ht => or_congr ((hW z t).1 (ht.trans_le (min_le_left _ _)))
          ((hV z t).1 (ht.trans_le (min_le_right _ _))),
          fun ht => or_congr ((hW z t).2 (by linarith [min_le_left ε δ]))
            ((hV z t).2 (by linarith [min_le_right ε δ]))⟩⟩
    finite_dots := (W.finite_dots.image _).union (V.finite_dots.image _)
    dots_subset := by
      obtain ⟨A', B', C', D', W', V', h, h', -⟩ := key
      rw [h, h']
      exact union_subset (fun q hq => ⟨Or.inl (W'.dots_subset hq).1, (W'.dots_subset hq).2⟩)
        fun q hq => ⟨Or.inr (V'.dots_subset hq).1, (V'.dots_subset hq).2⟩ }

variable {A' B' : Curve annulus} {f g : ℝ → ℝ → ℝ} {U U' : Set (ℝ × ℝ)}

/-! ### Changes of the radii of nested surfaces -/

/-- The change of the radii which is `φ` on what lies inside and `ψ` on what lies outside. -/
def copair (φ ψ : ℝ → ℝ) (r : ℝ) : ℝ := if r < 1 then φ (r / (1 - r)) else ψ (r - 1)

/-- The change of the radii inside. -/
theorem copair_inward (φ ψ : ℝ → ℝ) {r : ℝ} (hr : 0 < r) : copair φ ψ (inward r) = φ r := by
  rw [copair, if_pos (inward_lt_one hr), inward]
  congr 1
  field_simp
  ring

/-- The change of the radii outside. -/
theorem copair_outward (φ ψ : ℝ → ℝ) {r : ℝ} (hr : 0 < r) : copair φ ψ (outward r) = ψ r := by
  rw [copair, outward, if_neg (by linarith), add_sub_cancel_left]

/-- Two level maps, one for the radii below `1` and one for those above. -/
theorem IsLevelMap.ite (hf : IsLevelMap U f) (hg : IsLevelMap U' g)
    (hU : ∀ t r, (t, r) ∈ U → r < 1) (hU' : ∀ t r, (t, r) ∈ U' → 1 < r)
    (h : ∀ t r s, (t, r) ∈ U → (t, s) ∈ U' → f t r < g t s) :
    IsLevelMap (U ∪ U') fun t r => if r < 1 then f t r else g t r := by
  have e : ∀ t r, (t, r) ∈ U → (if r < 1 then f t r else g t r) = f t r := fun t r hr =>
    if_pos (hU t r hr)
  have e' : ∀ t r, (t, r) ∈ U' → (if r < 1 then f t r else g t r) = g t r := fun t r hr =>
    if_neg (hU' t r hr).not_gt
  refine ⟨hf.isOpen.union hg.isOpen, ?_, fun t r hr => hr.elim (hf.radius_pos t r)
    (hg.radius_pos t r), fun t r hr => ?_, fun t r s hr hs hrs => ?_, fun t r hr => ?_⟩
  · rintro ⟨t, r⟩ (hp | hp)
    · refine ((hf.contDiffOn.contDiffAt (hf.isOpen.mem_nhds hp)).congr_of_eventuallyEq
        ?_).contDiffWithinAt
      filter_upwards [hf.isOpen.mem_nhds hp] with q hq using e q.1 q.2 hq
    · refine ((hg.contDiffOn.contDiffAt (hg.isOpen.mem_nhds hp)).congr_of_eventuallyEq
        ?_).contDiffWithinAt
      filter_upwards [hg.isOpen.mem_nhds hp] with q hq using e' q.1 q.2 hq
  · rcases hr with hr | hr
    · rw [e t r hr]
      exact hf.pos t r hr
    · rw [e' t r hr]
      exact hg.pos t r hr
  · rcases hr with hr | hr <;> rcases hs with hs | hs
    · rw [e t r hr, e t s hs]
      exact hf.lt t r s hr hs hrs
    · rw [e t r hr, e' t s hs]
      exact h t r s hr hs
    · linarith [hU' t r hr, hU t s hs]
    · rw [e' t r hr, e' t s hs]
      exact hg.lt t r s hr hs hrs
  · have hc : Continuous fun r : ℝ => (t, r) := by fun_prop
    rcases hr with hr | hr
    · have : (fun r => if r < 1 then f t r else g t r) =ᶠ[𝓝 r] f t := by
        filter_upwards [(hf.isOpen.preimage hc).mem_nhds hr] with s hs using e t s hs
      rw [this.deriv_eq]
      exact hf.deriv_pos t r hr
    · have : (fun r => if r < 1 then f t r else g t r) =ᶠ[𝓝 r] g t := by
        filter_upwards [(hg.isOpen.preimage hc).mem_nhds hr] with s hs using e' t s hs
      rw [this.deriv_eq]
      exact hg.deriv_pos t r hr

/-- The levels and radii of surfaces inside each other, from those of the two surfaces. -/
def nestRadii (U U' : Set (ℝ × ℝ)) : Set (ℝ × ℝ) :=
  {p | p.2 < 1 ∧ (p.1, p.2 / (1 - p.2)) ∈ U} ∪ {p | 1 < p.2 ∧ (p.1, p.2 - 1) ∈ U'}

/-- Changes of the radii inside and outside make up one of the nested surfaces. -/
theorem IsLevelMap.copair (hf : IsLevelMap U f) (hg : IsLevelMap U' g)
    (h : ∀ t r s, (t, r) ∈ U → (t, s) ∈ U' → f t r < g t s) :
    IsLevelMap (nestRadii U U') fun t => copair (f t) (g t) := by
  have h1 : IsLevelMap (univ ×ˢ Ioo 0 1) fun _ r => r / (1 - r) := by
    refine ⟨isOpen_univ.prod isOpen_Ioo, contDiff_snd.contDiffOn.div
      (contDiff_const.sub contDiff_snd).contDiffOn fun p hp => (sub_pos.2 hp.2.2).ne',
      fun t r hr => hr.2.1, fun t r hr => div_pos hr.2.1 (sub_pos.2 hr.2.2),
      fun t r s hr hs hrs => ?_, fun t r hr => ?_⟩
    · rw [div_lt_div_iff₀ (sub_pos.2 hr.2.2) (sub_pos.2 hs.2.2)]
      linarith
    · have h1 : HasDerivAt (fun r : ℝ => r / (1 - r)) ((1 * (1 - r) - r * -1) / (1 - r) ^ 2) r :=
        (hasDerivAt_id r).div ((hasDerivAt_id r).const_sub 1) (sub_pos.2 hr.2.2).ne'
      have h2 := sub_pos.2 hr.2.2
      rw [h1.deriv]
      have : 1 * (1 - r) - r * -1 = 1 := by ring
      rw [this]
      positivity
  have h2 : IsLevelMap (univ ×ˢ Ioi 1) fun _ r => r - 1 :=
    ⟨isOpen_univ.prod isOpen_Ioi, (contDiff_snd.sub contDiff_const).contDiffOn,
      fun t r hr => one_pos.trans hr.2, fun t r hr => sub_pos.2 hr.2,
      fun t r s _ _ hrs => sub_lt_sub_right hrs 1, fun t r _ => by simp⟩
  have hc1 : ContinuousOn (fun p : ℝ × ℝ => (p.1, p.2 / (1 - p.2))) (univ ×ˢ Ioo 0 1) :=
    continuous_fst.continuousOn.prodMk h1.contDiffOn.continuousOn
  have ho1 := hc1.isOpen_inter_preimage h1.isOpen hf.isOpen
  have ho2 := (continuous_fst.prodMk (continuous_snd.sub continuous_const)
    : Continuous fun p : ℝ × ℝ => (p.1, p.2 - 1)).continuousOn.isOpen_inter_preimage h2.isOpen
    hg.isOpen
  have h3 := (hf.comp (h1.mono ho1 inter_subset_left) fun t r hr => hr.2).ite
    (hg.comp (h2.mono ho2 inter_subset_left) fun t r hr => hr.2) (fun t r hr => hr.1.2.2)
    (fun t r hr => hr.1.2) fun t r s hr hs => h t _ _ hr.2 hs.2
  refine Eq.subst (motive := fun V => IsLevelMap V _) (ext fun p => ?_) h3
  refine or_congr ⟨fun hp => ⟨hp.1.2.2, hp.2⟩, fun hp => ⟨⟨mem_univ _, ?_, hp.1⟩, hp.2⟩⟩
    ⟨fun hp => ⟨hp.1.2, hp.2⟩, fun hp => ⟨⟨mem_univ _, hp.1⟩, hp.2⟩⟩
  have := mul_pos (hf.radius_pos _ _ hp.2) (sub_pos.2 hp.1)
  rwa [div_mul_cancel₀ _ (sub_pos.2 hp.1).ne'] at this

/-- The levels and radii of nested sets. -/
theorem nestSet_subset_space {X Y : Set (ℂ × ℝ)} (hX : X ⊆ space U) (hY : Y ⊆ space U')
    (hX' : X ⊆ space allRadii) (hY' : Y ⊆ space allRadii) :
    nestSet X Y ⊆ space (nestRadii U U') := by
  rintro _ (⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩)
  · have h1 : 0 < ‖q.1‖ := (hX' hq).2
    refine Or.inl ⟨norm_stretch_inward_lt (hX' hq), ?_⟩
    rw [isLevelMap_inward.norm_stretch (hX' hq)]
    have : inward ‖q.1‖ / (1 - inward ‖q.1‖) = ‖q.1‖ := by
      rw [inward]
      field_simp
      ring
    rw [this]
    exact hX hq
  · refine Or.inr ⟨lt_norm_stretch_outward (hY' hq), ?_⟩
    rw [isLevelMap_outward.norm_stretch (hY' hq), outward, add_sub_cancel_left]
    exact hY hq

/-- The images of nested sets. -/
theorem image_nestSet {X Y : Set (ℂ × ℝ)} (hX : X ⊆ space allRadii) (hY : Y ⊆ space allRadii) :
    stretch (fun t => copair (f t) (g t)) '' nestSet X Y = stretch f '' X ∪ stretch g '' Y := by
  rw [nestSet, image_union, image_image, image_image]
  congr 1
  · refine image_congr fun q hq => ?_
    rw [stretch_stretch (mem_space_allRadii.1 (hX hq)) (inward_pos (hX hq).2)]
    exact stretch_congr (copair_inward _ _ (hX hq).2)
  · refine image_congr fun q hq => ?_
    rw [stretch_stretch (mem_space_allRadii.1 (hY hq)) (outward_pos (hY hq).2)]
    exact stretch_congr (copair_outward _ _ (hY hq).2)

/-- **Changes of the radii of nested surfaces.** -/
theorem DottedSurface.isStretch_copair {W : DottedSurface A B} {V : DottedSurface C D}
    {X : DottedSurface A' B'} (hf : IsLevelMap U f) (hW : W.carrier ⊆ space U)
    (hg : IsLevelMap U' g) (hV : V.carrier ⊆ space U')
    (h : ∀ t r s, (t, r) ∈ U → (t, s) ∈ U' → f t r < g t s)
    (hX : stretch f '' W.carrier ∪ stretch g '' V.carrier = X.carrier)
    (hX' : stretch f '' W.dots ∪ stretch g '' V.dots = X.dots) :
    (W.nest V).IsStretch (fun t => copair (f t) (g t)) X :=
  ⟨⟨_, hf.copair hg h, nestSet_subset_space hW hV W.subset_allRadii V.subset_allRadii⟩,
    (image_nestSet W.subset_allRadii V.subset_allRadii).trans hX,
    (image_nestSet (fun _ hq => W.subset_allRadii (W.dots_subset hq).1)
      fun _ hq => V.subset_allRadii (V.dots_subset hq).1).trans hX'⟩

/-! ### Morphisms -/

/-- A map of dotted surfaces that changes the radii and adds a fixed surface is a placement. -/
theorem isPlacement_of_union {φ : ℝ → ℝ} (hφ : IsLevelMap allRadii fun _ => φ)
    {F : DottedSurface A B → DottedSurface C D} {S P : Set (ℂ × ℝ)}
    (hS : ∀ q ∈ space allRadii, stretch (fun _ => φ) q ∉ S) (hPS : P ⊆ S)
    (hF : ∀ W, (F W).carrier = stretch (fun _ => φ) '' W.carrier ∪ S)
    (hP : ∀ W, (F W).dots = stretch (fun _ => φ) '' W.dots ∪ P) :
    IsPlacement (stretch fun _ => φ) F := by
  have hslab : slab annulus ⊆ space allRadii := fun q hq => mem_space_allRadii.2 hq.1
  refine ⟨hφ.contDiffOn_stretch.mono hslab, hφ.injOn_stretch.mono hslab,
    fun q hq => hφ.bijective_fderiv_stretch (hslab hq), fun q hq => ⟨norm_pos_iff.1 ?_, hq.2⟩,
    fun W q hq => ?_, fun W q hq => ?_, fun W W' q hq h => ?_, fun W W' q hq h => ?_⟩
  · rw [hφ.norm_stretch (hslab hq)]
    exact hφ.pos _ _ (hslab hq)
  · rw [hF, mem_union, or_iff_left (hS q (hslab hq)),
      hφ.injOn_stretch.mem_image_iff W.subset_allRadii (hslab hq)]
  · rw [hP, mem_union, or_iff_left fun h => hS q (hslab hq) (hPS h),
      hφ.injOn_stretch.mem_image_iff (W.dots_subset_slab.trans hslab) (hslab hq)]
  · rw [hF] at h ⊢
    rcases h with ⟨p, hp, rfl⟩ | h
    · exact Or.inl ⟨p, mem_of_notMem_slab (fun hs => hq ⟨p, hs, rfl⟩) hp, rfl⟩
    · exact Or.inr h
  · rw [hP] at h ⊢
    rcases h with ⟨p, hp, rfl⟩ | h
    · exact absurd ⟨p, W.dots_subset_slab hp, rfl⟩ hq
    · exact Or.inr h

/-- The surfaces inside a fixed one. -/
theorem isPlacement_nest_left (A B : Curve annulus) (V : DottedSurface C D) :
    IsPlacement (stretch fun _ => inward) fun W : DottedSurface A B => W.nest V :=
  isPlacement_of_union isLevelMap_inward (S := stretch (fun _ => outward) '' V.carrier)
    (P := stretch (fun _ => outward) '' V.dots) (by
      rintro q hq ⟨p, hp, h⟩
      exact (norm_stretch_inward_lt hq).not_gt (h ▸ lt_norm_stretch_outward (V.subset_allRadii hp)))
    (image_mono fun q hq => (V.dots_subset hq).1) (fun _ => rfl) fun _ => rfl

/-- The surfaces outside a fixed one. -/
theorem isPlacement_nest_right (C D : Curve annulus) (W : DottedSurface A B) :
    IsPlacement (stretch fun _ => outward) fun V : DottedSurface C D => W.nest V :=
  isPlacement_of_union isLevelMap_outward (S := stretch (fun _ => inward) '' W.carrier)
    (P := stretch (fun _ => inward) '' W.dots) (by
      rintro q hq ⟨p, hp, h⟩
      exact (norm_stretch_inward_lt (W.subset_allRadii hp)).not_gt (h ▸ lt_norm_stretch_outward hq))
    (image_mono fun q hq => (W.dots_subset hq).1) (fun _ => union_comm _ _) fun _ => union_comm _ _

/-- **One morphism inside the other.** -/
def nestMor (A B C D : Curve annulus) :
    Mor k A B →ₗ[k] Mor k C D →ₗ[k] Mor k (A.nest C) (B.nest D) :=
  lift (fun W => (isPlacement_nest_right C D W).map) fun x hx => mor_ext fun V => by
    have e : LinearMap.applyₗ (cls k V) ∘ (fun W => (isPlacement_nest_right C D W).map) =
        fun W : DottedSurface A B => cls k (W.nest V) :=
      funext fun W => (isPlacement_nest_right C D W).map_cls V
    rw [LinearMap.zero_apply, ← LinearMap.applyₗ_apply_apply (cls k V),
      Finsupp.apply_linearCombination, e]
    exact (isPlacement_nest_left A B V).linearCombination_eq_zero hx

/-- On the classes of two dotted surfaces, one morphism inside the other is the class of one surface
inside the other. -/
@[simp]
theorem nestMor_cls (W : DottedSurface A B) (V : DottedSurface C D) :
    nestMor A B C D (cls k W) (cls k V) = cls k (W.nest V) := by
  rw [nestMor, lift_cls, IsPlacement.map_cls]

/-- A change of the radii passes through a stack. -/
theorem image_stackCarrier (φ : ℝ → ℝ) (X Y : Set (ℂ × ℝ)) :
    stretch (fun _ => φ) '' stackCarrier X Y =
      stackCarrier (stretch (fun _ => φ) '' X) (stretch (fun _ => φ) '' Y) := by
  have h : ∀ a b (q : ℂ × ℝ), squeeze a b (stretch (fun _ => φ) q) =
      stretch (fun _ => φ) (squeeze a b q) := fun a b q => rfl
  have h1 : ∀ q : ℂ × ℝ, squeeze (1 / 2) 0 (squeeze 2 0 q) = q := fun q =>
    Prod.ext rfl (by simp [squeeze])
  have h2 : ∀ q : ℂ × ℝ, squeeze (1 / 2) (1 / 2) (squeeze 2 (-1) q) = q := fun q =>
    Prod.ext rfl (by simp only [squeeze]; ring)
  have h3 : ∀ q : ℂ × ℝ, squeeze 2 0 (squeeze (1 / 2) 0 q) = q := fun q =>
    Prod.ext rfl (by simp [squeeze])
  have h4 : ∀ q : ℂ × ℝ, squeeze 2 (-1) (squeeze (1 / 2) (1 / 2) q) = q := fun q =>
    Prod.ext rfl (by simp only [squeeze]; ring)
  ext q
  constructor
  · rintro ⟨p, ⟨hp, hpX⟩ | ⟨hp, hpY⟩, rfl⟩
    · exact Or.inl ⟨hp, _, hpX, (h _ _ _).symm⟩
    · exact Or.inr ⟨hp, _, hpY, (h _ _ _).symm⟩
  · rintro (⟨hq, p, hp, hpq⟩ | ⟨hq, p, hp, hpq⟩)
    · refine ⟨squeeze (1 / 2) 0 p, Or.inl ⟨?_, by rwa [h3]⟩, ?_⟩
      · have : p.2 = 2 * q.2 + 0 := congrArg Prod.snd hpq
        show 1 / 2 * p.2 + 0 ≤ 1 / 2
        linarith
      · rw [← h, hpq, h1]
    · refine ⟨squeeze (1 / 2) (1 / 2) p, Or.inr ⟨?_, by rwa [h4]⟩, ?_⟩
      · have : p.2 = 2 * q.2 + -1 := congrArg Prod.snd hpq
        show 1 / 2 ≤ 1 / 2 * p.2 + 1 / 2
        linarith
      · rw [← h, hpq, h2]

variable {E F : Curve annulus}

/-- Stacks of nested surfaces are nested stacks. -/
theorem DottedSurface.stack_nest_stack (W : DottedSurface A B) (W' : DottedSurface B C)
    (V : DottedSurface D E) (V' : DottedSurface E F) :
    (W.stack W').nest (V.stack V') = (W.nest V).stack (W'.nest V') := by
  refine DottedSurface.ext ?_ ?_
  · show stretch _ '' stackCarrier _ _ ∪ stretch _ '' stackCarrier _ _ =
      stackCarrier (_ ∪ _) (_ ∪ _)
    rw [image_stackCarrier, image_stackCarrier]
    ext q
    simp only [stackCarrier, mem_union, mem_ofPred_eq]
    tauto
  · show stretch _ '' (squeeze _ _ '' _ ∪ squeeze _ _ '' _) ∪
        stretch _ '' (squeeze _ _ '' _ ∪ squeeze _ _ '' _) =
      squeeze _ _ '' (stretch _ '' _ ∪ stretch _ '' _) ∪
        squeeze _ _ '' (stretch _ '' _ ∪ stretch _ '' _)
    simp only [image_union, image_image]
    rw [union_union_union_comm]
    rfl

/-- **One inside the other** respects composition. -/
theorem nestMor_comp (f : Mor k A B) (f' : Mor k B C) (g : Mor k D E) (g' : Mor k E F) :
    nestMor _ _ _ _ (comp _ _ _ f f') (comp _ _ _ g g') =
      comp _ _ _ (nestMor _ _ _ _ f g) (nestMor _ _ _ _ f' g') := by
  induction f using mor_induction with
  | zero => simp
  | add f₁ f₂ h₁ h₂ => simp [h₁, h₂]
  | smul a f h => simp [h]
  | cls W =>
  induction f' using mor_induction with
  | zero => simp
  | add f₁ f₂ h₁ h₂ => simp [h₁, h₂]
  | smul a f h => simp [h]
  | cls W' =>
  induction g using mor_induction with
  | zero => simp
  | add f₁ f₂ h₁ h₂ => simp [h₁, h₂]
  | smul a f h => simp [h]
  | cls V =>
  induction g' using mor_induction with
  | zero => simp
  | add f₁ f₂ h₁ h₂ => simp [h₁, h₂]
  | smul a f h => simp [h]
  | cls V' =>
  simp only [comp_cls, nestMor_cls, stack_nest_stack]

/-- The cylinders over nested curves. -/
theorem DottedSurface.cylinder_nest (A B : Curve annulus) :
    (cylinder A).nest (cylinder B) = cylinder (A.nest B) := by
  obtain ⟨A', hA, -⟩ := A.exists_inward
  obtain ⟨B', hB, -⟩ := B.exists_outward
  refine DottedSurface.ext ?_ ?_
  · show nestSet _ _ = (A.nest B).carrier ×ˢ univ
    rw [Curve.carrier_nest hA hB, nestSet, hA.carrier_eq, hB.carrier_eq, union_prod]
    rfl
  · show _ '' ∅ ∪ _ '' ∅ = ∅
    simp

end FurtherNotions.AnnularCobordism
