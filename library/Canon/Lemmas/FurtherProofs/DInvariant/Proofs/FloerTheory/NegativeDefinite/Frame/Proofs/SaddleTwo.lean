import Canon.Bridge.Proofs.TuraevViro.CoreOrientation
import Canon.Lemmas.HandleCalculus.Proofs.Crossing.Transversal
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.BordismPresentation.Signature.Proofs.FourBound.BandGluing
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.BordismPresentation.Signature.Proofs.FourBound.BandOrbits
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.HandleCalculus.Proofs.Morse.FieldNodes.Box

/-!
# A saddle of index two between two sections

A narrow box with two contracting directions sits at a fixed point of a flow, and two sections
are crossed by all the orbits but those leaving, respectively entering, this point.  The feet of
the side of the box are then a tube in the lower section about the points whose orbits end at the
fixed point, those of the other side a tube in the upper section, and following the orbits between
the sections is the gluing of the surgery on the first tube.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.exists_box_isOrientedTube`: a box with
  positively oriented feet.
* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.crossing_foot`: the crossing exchanges the
  feet of the two sides.
* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.isFramedSurgeryGluing_of_saddle`: the
  surgery on these feet. -/

open Set Filter Function Canon

open Canon.FlowHandle (boxFlow boxDomain boxFlow_apply IsFlowBox)

open Canon.Link (discFlip)

open BordismPresentation.Signature FurtherProofs.DInvariant.BordismPresentation.Signature
  HandleCalculus FurtherProofs.DInvariant.HandleCalculus

open scoped Manifold ContDiff Topology

noncomputable section

attribute [local instance] finrank_real_complex_fact'

namespace FurtherProofs.DInvariant.HandleCalculus.IsNarrowBox

open _root_.HandleCalculus.IsNarrowBox

open FurtherProofs.DInvariant

variable {U : Type} [TopologicalSpace U] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) U]
  [IsManifold (𝓡 4) ∞ U] {φ : ℝ → U → U} {c : ℂ × ℂ → U} {p : U}

omit [IsManifold (𝓡 4) ∞ U] in
/-- A narrow box read in the reversed flow with its planes exchanged is narrow. -/
theorem swap (h : IsNarrowBox φ c p) : IsNarrowBox (fun t => φ (-t)) (c ∘ Prod.swap) p where
  isFlowBox := h.isFlowBox.swap
  center := h.center
  eq_boxFlow q hq q' hq' t e := by
    have hs := h.eq_boxFlow q.swap ⟨hq.2, hq.1⟩ q'.swap ⟨hq'.2, hq'.1⟩ (-t) e
    have hs' := congrArg Prod.swap hs
    simpa [boxFlow_apply] using hs'

omit [IsManifold (𝓡 4) ∞ U] in
/-- A narrow box in coordinates changed by a linear map that commutes with the flow of boxes and
keeps the box is narrow. -/
theorem precomp (h : IsNarrowBox φ c p) (L : (ℂ × ℂ) ≃L[ℝ] (ℂ × ℂ))
    (hm : ∀ q ∈ boxDomain, L q ∈ (boxDomain : Set (ℂ × ℂ)))
    (hL : ∀ t q, boxFlow t (L q) = L (boxFlow t q)) : IsNarrowBox φ (fun q => c (L q)) p where
  isFlowBox := Cerf.isFlowBox_precomp h.isFlowBox L hm hL
  center := by rw [map_zero, h.center]
  eq_boxFlow q hq q' hq' t e := by
    have hs := h.eq_boxFlow _ (hm q hq) _ (hm q' hq') t e
    rw [hL] at hs
    exact L.injective hs

end FurtherProofs.DInvariant.HandleCalculus.IsNarrowBox

namespace FurtherProofs.DInvariant.FloerTheory.NegativeDefinite

open FurtherProofs.DInvariant

variable {U : Type} [TopologicalSpace U] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) U]
  [IsManifold (𝓡 4) ∞ U] {X : U → EuclideanSpace ℝ (Fin 4)} {φ : ℝ → U → U}
  {c : ℂ × ℂ → U} {p : U}
  {Y : BordismB.ClosedOrientedManifold 3} [Nonempty Y.carrier] {κ : Y.carrier → U}

omit [TopologicalSpace U] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) U] [IsManifold (𝓡 4) ∞ U] in
/-- The limits of the reversed flow are those of the flow at the other end of time. -/
theorem tendsto_reverse_iff {x : U} {l : Filter U} :
    (Tendsto (fun t => φ (-t) x) atBot l ↔ Tendsto (fun t => φ t x) atTop l) ∧
      (Tendsto (fun t => φ (-t) x) atTop l ↔ Tendsto (fun t => φ t x) atBot l) := by
  refine ⟨⟨fun h => ?_, fun h => h.comp tendsto_neg_atBot_atTop⟩,
    ⟨fun h => ?_, fun h => h.comp tendsto_neg_atTop_atBot⟩⟩
  · simpa [comp_def] using h.comp tendsto_neg_atTop_atBot
  · simpa [comp_def] using h.comp tendsto_neg_atBot_atTop

section Feet

variable (hφ : IsFlowOf φ X) (hc : IsNarrowBox φ c p)
  (hE : IsLocalDiffeomorph (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 4) ∞ (orbitPoint φ κ))
  (hi : Injective (orbitPoint φ κ))
  (hlow : ∀ x, x ∈ range (orbitPoint φ κ) ↔ ¬Tendsto (fun t => φ t x) atBot (𝓝 p))

omit [Nonempty Y.carrier] in
include hφ hc hlow in
/-- The orbits through the side of the box cross the lower section. -/
theorem sidePoint_mem_range (q : Circle × ℂ) : c (sidePoint q) ∈ range (orbitPoint φ κ) := by
  rw [hlow, hc.tendsto_atBot_iff hφ]
  rintro ⟨t, q', hq', h0, e⟩
  have hb := congrArg Prod.fst (hc.eq_boxFlow _ (sidePoint_mem q) q' hq' t e)
  rw [h0, boxFlow_apply] at hb
  simpa [sidePoint, Circle.coe_ne_zero] using hb.symm

include hφ hc hlow in
/-- A foot, moved for its time, is at its side point. -/
theorem orbitPoint_foot (q : Circle × ℂ) :
    orbitPoint φ κ (sideCoord φ κ c q) = c (sidePoint q) :=
  orbitPoint_sideCoord (sidePoint_mem_range hφ hc hlow q)

include hφ hc hlow in
/-- The feet are different for different points of the side. -/
theorem foot_injective : Injective fun q => (sideCoord φ κ c q).2 := by
  intro q q' (e : (sideCoord φ κ c q).2 = (sideCoord φ κ c q').2)
  have e' : φ ((sideCoord φ κ c q').1 + -(sideCoord φ κ c q).1) (c (sidePoint q)) =
      c (sidePoint q') := by
    rw [← orbitPoint_foot hφ hc hlow q, ← orbitPoint_foot hφ hc hlow q', hφ.map_add]
    simp only [orbitPoint, hφ.neg_apply, e]
  have hb := hc.eq_boxFlow _ (sidePoint_mem q) _ (sidePoint_mem q') _ e'
  have hn := congrArg (fun z : ℂ × ℂ => ‖z.1‖) hb
  simp only [boxFlow_apply, norm_smul, Real.norm_eq_abs, Real.abs_exp, (norm_sidePoint _).1,
    mul_one] at hn
  have ht := (Real.exp_eq_one_iff _).1 hn.symm
  rw [show (sideCoord φ κ c q').1 + -(sideCoord φ κ c q).1 = 0 by linarith] at hb
  exact injective_sidePoint (by simpa [boxFlow_apply] using hb.symm)

include hφ hc hE hi hlow in
/-- The feet are an open tube. -/
theorem isOpenEmbedding_foot :
    IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ (fun q => (sideCoord φ κ c q).2) ∧
      Topology.IsOpenEmbedding fun q => (sideCoord φ κ c q).2 := by
  have hl := isLocalDiffeomorph_sideCoord_snd hφ hE hi hc.isFlowBox
    (sidePoint_mem_range hφ hc hlow)
  exact ⟨hl, .of_continuous_injective_isOpenMap hl.isLocalHomeomorph.continuous
    (foot_injective hφ hc hlow) hl.isLocalHomeomorph.isOpenMap⟩

include hφ hc hi hlow in
/-- The core consists of the points of the section whose orbits end at the fixed point. -/
theorem mem_coreCircle_iff (y : Y.carrier) :
    y ∈ coreCircle (fun q => (sideCoord φ κ c q).2) ↔
      Tendsto (fun t => φ t (κ y)) atTop (𝓝 p) := by
  have hside : ∀ z : Circle, sidePoint (z, 0) = ((z : ℂ), (0 : ℂ)) := fun z =>
    Prod.ext rfl (Canon.BorromeanTubes.squeeze_zero 1)
  rw [hc.tendsto_atTop_iff hφ]
  constructor
  · rintro ⟨z, rfl⟩
    exact ⟨(sideCoord φ κ c (z, 0)).1, _, sidePoint_mem (z, 0), by rw [hside],
      orbitPoint_foot hφ hc hlow (z, 0)⟩
  · rintro ⟨t, ⟨a, b⟩, hq, rfl : b = 0, e⟩
    have ha : a ≠ 0 := by
      rintro rfl
      exact (hlow (κ y)).1 ⟨(0, y), hφ.map_zero _⟩
        ((hc.tendsto_atBot_iff hφ).2 ⟨t, _, hq, rfl, e⟩)
    have hn : ‖Real.exp (-Real.log ‖a‖) • a‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_neg,
        Real.exp_log (norm_pos_iff.2 ha), inv_mul_cancel₀ (norm_pos_iff.2 ha).ne']
    let z : Circle := ⟨Real.exp (-Real.log ‖a‖) • a, mem_sphere_zero_iff_norm.2 hn⟩
    have e' : orbitPoint φ κ (Real.log ‖a‖ + t, y) = orbitPoint φ κ (sideCoord φ κ c (z, 0)) := by
      rw [orbitPoint_foot hφ hc hlow, hside, orbitPoint, hφ.map_add, e,
        hc.isFlowBox.flow_eq _ hq _ ⟨hn.trans_lt one_lt_two, by simp [boxFlow_apply]⟩]
      simp [boxFlow_apply, z]
    exact ⟨z, (Prod.ext_iff.1 (hi e')).2.symm⟩

end Feet

variable {Y' : BordismB.ClosedOrientedManifold 3} {κ' : Y'.carrier → U}
  {oU : Manifold.Orientation (𝓡 4) U}

section Crossing

variable (hφ : IsFlowOf φ X) (hc : IsNarrowBox φ c p) (hi : Injective (orbitPoint φ κ))
  (hlow : ∀ x, x ∈ range (orbitPoint φ κ) ↔ ¬Tendsto (fun t => φ t x) atBot (𝓝 p))
  (hi' : Injective (orbitPoint φ κ'))
  (hhigh : ∀ x, x ∈ range (orbitPoint φ κ') ↔ ¬Tendsto (fun t => φ t x) atTop (𝓝 p))

omit [TopologicalSpace U] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) U] [IsManifold (𝓡 4) ∞ U]
  [Nonempty Y.carrier] in
include hi' in
/-- The orbit map of a section in the reversed flow is injective. -/
theorem injective_orbitPoint_reverse : Injective (orbitPoint (fun t => φ (-t)) κ') := by
  rintro ⟨s, y⟩ ⟨t, y₁⟩ e
  simpa using hi' (a₁ := (-s, y)) (a₂ := (-t, y₁)) e

omit [ChartedSpace (EuclideanSpace ℝ (Fin 4)) U] [IsManifold (𝓡 4) ∞ U] [Nonempty Y.carrier] in
include hhigh in
/-- The high section is a low one for the reversed flow. -/
theorem mem_range_reverse_iff (x : U) : x ∈ range (orbitPoint (fun t => φ (-t)) κ') ↔
    ¬Tendsto (fun t => φ (-t) x) atBot (𝓝 p) := by
  rw [range_orbitPoint_reverse, hhigh, tendsto_reverse_iff.1]

include hφ hc hi hlow hhigh in
/-- Off the core of the feet the orbits reach the high section. -/
theorem notMem_coreCircle_iff (y : Y.carrier) :
    y ∉ coreCircle (fun q => (sideCoord φ κ c q).2) ↔ κ y ∈ range (orbitPoint φ κ') := by
  rw [hhigh, mem_coreCircle_iff hφ hc hi hlow]

variable [Nonempty Y'.carrier]

include hφ hc hlow hhigh in
/-- Off the core the orbit of a foot passes the foot of the other side at the exchanged point. -/
theorem orbitPoint_crossTime {q : Circle × ℂ} (hq : q.2 ≠ 0) :
    orbitPoint φ κ (crossTime q + (sideCoord φ κ c q).1, (sideCoord φ κ c q).2) =
      orbitPoint φ κ' (-(sideCoord (fun t => φ (-t)) κ' (c ∘ Prod.swap) (exchangeCircles q)).1,
        (sideCoord (fun t => φ (-t)) κ' (c ∘ Prod.swap) (exchangeCircles q)).2) := by
  have h₂ : orbitPoint φ κ' (-(sideCoord (fun t => φ (-t)) κ' (c ∘ Prod.swap)
      (exchangeCircles q)).1, (sideCoord (fun t => φ (-t)) κ' (c ∘ Prod.swap)
        (exchangeCircles q)).2) = c (sidePoint (exchangeCircles q)).swap :=
    orbitPoint_foot hφ.reverse hc.swap (mem_range_reverse_iff hhigh) (exchangeCircles q)
  rw [h₂, ← flow_sidePoint hc.isFlowBox hq, ← orbitPoint_foot hφ hc hlow q]
  exact hφ.map_add _ _ _

include hφ hc hlow hi' hhigh in
/-- Off the core the crossing carries a foot to the foot of the other side at the exchanged
point. -/
theorem crossing_foot {q : Circle × ℂ} (hq : q.2 ≠ 0) :
    crossing (orbitPoint φ κ') (κ (sideCoord φ κ c q).2) =
      (sideCoord (fun t => φ (-t)) κ' (c ∘ Prod.swap) (exchangeCircles q)).2 := by
  have hflow : ∀ t s y, φ t (orbitPoint φ κ' (s, y)) = orbitPoint φ κ' (t + s, y) := fun t s y =>
    (hφ.map_add t s (κ' y)).symm
  have h := orbitPoint_crossTime hφ hc hlow hhigh hq
  have hmem : κ (sideCoord φ κ c q).2 ∈ range (orbitPoint φ κ') :=
    (flow_mem_range_iff hflow hφ.map_add hφ.map_zero _).1 ⟨_, h.symm⟩
  rw [← crossing_flow hi' hflow hmem (crossTime q + (sideCoord φ κ c q).1)]
  exact (congrArg (crossing (orbitPoint φ κ')) h).trans (crossing_apply hi' _ _)

end Crossing

section Gluing

variable (hφ : IsFlowOf φ X) (hc : IsNarrowBox φ c p)
  (hE : IsLocalDiffeomorph (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 4) ∞ (orbitPoint φ κ))
  (hi : Injective (orbitPoint φ κ))
  (ho : (Manifold.lineOrientation.prod Y.orientation).Preserves oU (orbitPoint φ κ))
  (hlow : ∀ x, x ∈ range (orbitPoint φ κ) ↔ ¬Tendsto (fun t => φ t x) atBot (𝓝 p))

omit [Nonempty Y.carrier] [IsManifold (𝓡 4) ∞ U] in
include hc in
/-- A narrow box with its second plane conjugated or not is a narrow box. -/
theorem isNarrowBox_discFlip (b : Bool) :
    IsNarrowBox φ (fun z => c (z.1, discFlip b z.2)) p :=
  hc.precomp ((ContinuousLinearEquiv.refl ℝ ℂ).prodCongr (discFlip b))
    (fun q hq => ⟨hq.1, lt_of_eq_of_lt (by cases b <;> simp [discFlip]) hq.2⟩)
    fun t q => Prod.ext rfl (map_smul (discFlip b) (Real.exp t) q.2).symm

include hφ hc hE hi hlow in
/-- With the second plane conjugated if need be, the feet are positively oriented. -/
theorem exists_box_isOrientedTube : ∃ c₁ : ℂ × ℂ → U, IsNarrowBox φ c₁ p ∧
    IsOrientedTube Y.orientation.toOther (coreCircle fun q => (sideCoord φ κ c₁ q).2)
      fun q => (sideCoord φ κ c₁ q).2 := by
  obtain ⟨hl, he⟩ := isOpenEmbedding_foot hφ hc hE hi hlow
  suffices h : ∃ b : Bool, IsOrientedTube Y.orientation.toOther
      (coreCircle fun q => (sideCoord φ κ (fun z => c (z.1, discFlip b z.2)) q).2)
      fun q => (sideCoord φ κ (fun z => c (z.1, discFlip b z.2)) q).2 by
    obtain ⟨b, hb⟩ := h
    exact ⟨_, isNarrowBox_discFlip hc b, hb⟩
  simp only [sideCoord_discFlip]
  rcases isOrientedTube_or_discConj he hl rfl with ht | ht
  · refine ⟨false, ?_⟩
    simpa [discFlip, coreCircle] using ht
  · refine ⟨true, ?_⟩
    rw [show coreCircle (fun q : Circle × ℂ => (sideCoord φ κ c (q.1, discFlip true q.2)).2) =
      range fun z : Circle => (sideCoord φ κ c (z, 0)).2 from
        congrArg range (funext fun z => by simp)]
    exact ht

variable [Nonempty Y'.carrier]
  (hE' : IsLocalDiffeomorph (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 4) ∞ (orbitPoint φ κ'))
  (hi' : Injective (orbitPoint φ κ'))
  (ho' : (Manifold.lineOrientation.prod Y'.orientation).Preserves oU (orbitPoint φ κ'))
  (hhigh : ∀ x, x ∈ range (orbitPoint φ κ') ↔ ¬Tendsto (fun t => φ t x) atTop (𝓝 p))

include hφ hc hE hi ho hlow hE' hi' ho' hhigh in
/-- **The surgery at a saddle of index two.**  Two sections crossed by all orbits but those
leaving, respectively entering, the centre of a narrow box with positively oriented feet are
related by the surgery on these feet, the second oriented as result of the first: its new tube is
made of the feet of the other side, and the identification is the crossing of the orbits. -/
theorem isFramedSurgeryGluing_of_saddle
    (hb : IsOrientedTube Y.orientation.toOther (coreCircle fun q => (sideCoord φ κ c q).2)
      fun q => (sideCoord φ κ c q).2) :
    IsFramedSurgeryGluing Y.orientation.toOther Y'.orientation.toOther
      (fun _ : Fin 1 => fun q => (sideCoord φ κ c q).2)
      (fun _ => fun q => (sideCoord (fun t => φ (-t)) κ' (c ∘ Prod.swap) q).2)
      (fun y => crossing (orbitPoint φ κ') (κ y)) := by
  have hrev := mem_range_reverse_iff hhigh
  have hi'' := injective_orbitPoint_reverse hi'
  obtain ⟨hσl, hσe⟩ := isOpenEmbedding_foot hφ.reverse hc.swap
    (isLocalDiffeomorph_orbitPoint_reverse hE') hi'' hrev
  have hflow : ∀ t s y, φ t (orbitPoint φ κ' (s, y)) = orbitPoint φ κ' (t + s, y) := fun t s y =>
    (hφ.map_add t s (κ' y)).symm
  have hκ : ContMDiff (𝓡 3) (𝓡 4) ∞ κ := by
    have h0 := hE.contMDiff.comp ((contMDiff_const (c := (0 : ℝ))).prodMk
      (contMDiff_id (I := 𝓡 3) (M := Y.carrier)))
    exact h0.congr fun y => (hφ.map_zero (κ y)).symm
  -- off the core the orbit reaches the upper section
  have hoff := notMem_coreCircle_iff hφ hc hi hlow hhigh
  have hoff' : ∀ y', y' ∉ coreCircle (fun q => (sideCoord (fun t => φ (-t)) κ' (c ∘ Prod.swap) q).2)
      ↔ κ' y' ∈ range (orbitPoint φ κ) := fun y' => by
    rw [hlow, mem_coreCircle_iff hφ.reverse hc.swap hi'' hrev, tendsto_reverse_iff.2]
  have hiU : ∀ (f : Circle × ℂ → Y.carrier) y, y ∈ (⋃ _ : Fin 1, coreCircle f) ↔ y ∈ coreCircle f :=
    fun f y => by rw [iUnion_const]
  refine ⟨⟨fun _ => hb, fun i j hij => absurd (Subsingleton.elim i j) hij, inferInstance⟩,
    fun _ => hσe, fun _ => hσl, fun i j hij => absurd (Subsingleton.elim i j) hij,
    ?_, ?_, ?_, fun y hy => ?_, fun _ z x hx => ?_,
    fun y _ h => absurd h (not_isBoundaryPoint y)⟩
  · intro y hy
    rw [mem_compl_iff, hiU, hoff] at hy
    exact (contMDiffAt_crossing_comp hE' hi' (hκ y) hy).contMDiffWithinAt
  · intro y hy y₁ hy₁ (e : crossing _ _ = crossing _ _)
    rw [mem_compl_iff, hiU, hoff] at hy hy₁
    obtain ⟨s, hs⟩ := exists_eq_crossing hy
    obtain ⟨s₁, hs₁⟩ := exists_eq_crossing hy₁
    have e' : orbitPoint φ κ (s₁ + -s, y) = orbitPoint φ κ (0, y₁) := by
      show φ _ (κ y) = φ 0 (κ y₁)
      rw [hφ.map_zero, ← hs, ← hs₁, hflow, e]
      congr 2
      ring
    exact (Prod.ext_iff.1 (hi e')).2
  · ext y'
    simp only [iUnion_const, mem_compl_iff, mem_image, hoff, hoff']
    constructor
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨s, hs⟩ := exists_eq_crossing hy
      refine ⟨(-s, y), ?_⟩
      exact (congrArg (φ (-s)) hs.symm).trans (hφ.neg_apply s _)
    · rintro ⟨⟨t, y⟩, e⟩
      have hy : orbitPoint φ κ' (-t, y') = κ y := by
        show φ (-t) (κ' y') = κ y
        rw [← e]
        exact hφ.neg_apply t _
      refine ⟨y, ⟨_, hy⟩, ?_⟩
      show crossing (orbitPoint φ κ') (κ y) = y'
      rw [← hy, crossing_apply hi']
  · have hy' : κ y ∈ range (orbitPoint φ κ') := (hoff y).1 (hy 0)
    exact (Y.orientation.preservesAt_iff_other Y'.orientation _ y).1
      (preservesAt_crossing_comp hE' hi' hflow (hκ y) hy'
      ((hE (0, y)).mdifferentiableAt (by simp))
      ((hE (0, y)).mfderivToContinuousLinearEquiv (by simp)).bijective ho' (ho (0, y)))
  · exact crossing_foot hφ hc hlow hi' hhigh (q := (z, x)) hx

end Gluing

end FurtherProofs.DInvariant.FloerTheory.NegativeDefinite

end
