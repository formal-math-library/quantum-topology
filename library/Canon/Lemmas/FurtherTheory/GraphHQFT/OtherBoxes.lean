/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.GraphHQFT.Columns
import Canon.Lemmas.FurtherTheory.GraphHQFT.IsoGroupoid

/-!
# Ribbon graphs with other boxes round their strata

The strata of a ribbon graph are given by boxes.  The same strata, with the same directions and the
same framing, can be given by flatter boxes in which the arcs are run through at another speed.

## Main definitions

* `FurtherTheory.GraphHQFT.RibbonGraph.rebox`: the graph with the other boxes.

## Main results

* `FurtherTheory.GraphHQFT.GGraph.exists_iso_rebox`: it is isomorphic to the given one.
-/

open Set Filter Topology RibbonGraphB HQFT
open scoped Manifold ContDiff

universe v'

noncomputable section

namespace FurtherTheory.GraphHQFT

open FieldTheoryResults.SurgeryHQFT (box)

/-- The map `(s, t, z) ↦ (s, g t, z / 2)`. -/
def flatten (g : ℝ → ℝ) (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (p.1, g p.2.1, p.2.2 / 2)

/-- The function `g` is a smooth change of the coordinate along an arc: it is increasing, and near
the levels `0` and `1` it is the identity. -/
structure IsSpeed (g : ℝ → ℝ) : Prop where
  contDiff : ContDiff ℝ ∞ g
  deriv_pos : ∀ t, 0 < deriv g t
  eventually_eq : ∀ e, ∀ᶠ t in 𝓝 (level e), g t = t

theorem isSpeed_id : IsSpeed id where
  contDiff := contDiff_id
  deriv_pos t := by simp
  eventually_eq e := .of_forall fun _ => rfl

namespace IsSpeed

variable {g : ℝ → ℝ} (hg : IsSpeed g)
include hg

theorem strictMono : StrictMono g :=
  strictMono_of_deriv_pos hg.deriv_pos

theorem map_level (e : Bool) : g (level e) = level e :=
  (hg.eventually_eq e).self_of_nhds

theorem eq_level_iff {t : ℝ} {e : Bool} : g t = level e ↔ t = level e :=
  (Iff.of_eq (congrArg (g t = ·) (hg.map_level e).symm)).trans hg.strictMono.injective.eq_iff

theorem map_zero : g 0 = 0 := by
  simpa [level] using hg.map_level false

theorem map_one : g 1 = 1 := by
  simpa [level] using hg.map_level true

theorem nonneg_iff {t : ℝ} : 0 ≤ g t ↔ 0 ≤ t := by
  simpa only [hg.map_zero] using hg.strictMono.le_iff_le (a := 0) (b := t)

theorem le_one_iff {t : ℝ} : g t ≤ 1 ↔ t ≤ 1 := by
  simpa only [hg.map_one] using hg.strictMono.le_iff_le (a := t) (b := 1)

theorem image_Icc : g '' Icc 0 1 = Icc 0 1 := by
  refine subset_antisymm ?_ ?_
  · rintro _ ⟨t, ht, rfl⟩
    exact ⟨hg.nonneg_iff.2 ht.1, hg.le_one_iff.2 ht.2⟩
  · have h := intermediate_value_Icc zero_le_one hg.contDiff.continuous.continuousOn
    rwa [hg.map_zero, hg.map_one] at h

theorem mapsTo_flatten : MapsTo (flatten g) box box := fun p ⟨h₁, h₂, h₃, h₄⟩ =>
  ⟨h₁, ⟨hg.nonneg_iff.2 h₂.1, hg.le_one_iff.2 h₂.2⟩, by simp only [flatten]; linarith,
    by simp only [flatten]; linarith⟩

theorem contDiff_flatten : ContDiff ℝ ∞ (flatten g) := by
  have := hg.contDiff
  unfold flatten
  fun_prop

theorem injective_flatten : Function.Injective (flatten g) := by
  intro p q h
  obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 h
  obtain ⟨h₂, h₃⟩ := Prod.ext_iff.1 h₂
  have h₃ : p.2.2 / 2 = q.2.2 / 2 := h₃
  exact Prod.ext h₁ (Prod.ext (hg.strictMono.injective h₂) (by linarith))

theorem det_fderiv_flatten (p : ℝ × ℝ × ℝ) : 0 < (fderiv ℝ (flatten g) p).det := by
  have h : HasFDerivAt (flatten g) ((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
      ((deriv g p.2.1 • (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (.snd ℝ ℝ (ℝ × ℝ))).prod
        ((2⁻¹ : ℝ) • (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (.snd ℝ ℝ (ℝ × ℝ))))) p := by
    refine hasFDerivAt_fst.prodMk (HasFDerivAt.prodMk ?_ ?_)
    · exact ((hg.contDiff.differentiable (by simp) _).hasDerivAt.comp_hasFDerivAt p
        (hasFDerivAt_fst.comp p hasFDerivAt_snd))
    · simp only [div_eq_inv_mul]
      exact (hasFDerivAt_snd.comp p hasFDerivAt_snd).const_mul (2⁻¹ : ℝ)
  rw [h.fderiv, ContinuousLinearMap.det,
    ← LinearMap.det_toMatrix (Module.Basis.ofEquivFun spaceCoord), Matrix.det_fin_three]
  simpa [LinearMap.toMatrix_apply, spaceCoord] using hg.deriv_pos p.2.1

end IsSpeed

variable {W : Cobordism.{0} 2}

/-- A thick stratum in a flatter box. -/
theorem IsThick.comp_flatten {F : Set Bool} {f : ℝ × ℝ × ℝ → W.W} (h : IsThick W F f) {g : ℝ → ℝ}
    (hg : IsSpeed g) : IsThick W F (f ∘ flatten g) :=
  h.comp_of_det_pos hg.contDiff_flatten hg.injective_flatten hg.det_fderiv_flatten
    hg.mapsTo_flatten isOpen_univ (subset_univ _) fun _ ⟨_, h₀, h₁⟩ =>
      ⟨⟨fun h => hg.nonneg_iff.2 (h₀ h), fun h => hg.le_one_iff.2 (h₁ h)⟩,
        exists_congr fun _ => and_congr_right fun _ => hg.eq_level_iff⟩

theorem flatten_joint (n i : ℕ) (e top : Bool) (s t z : ℝ) :
    flatten id (joint n i e top s t z) = joint n i e top s t (z / 2) := by
  unfold joint
  split_ifs <;> rfl

/-- The graph with flatter boxes round its strata, in which the arcs are run through at the speed
`g`. -/
def RibbonGraph.rebox (Γ : RibbonGraph W) {g : ℝ → ℝ} (hg : IsSpeed g) : RibbonGraph W where
  arcs := Γ.arcs
  coupons := Γ.coupons
  legs := Γ.legs
  arc r := Γ.arc r ∘ flatten g
  coupon c := Γ.coupon c ∘ flatten id
  isThick_arc r := (Γ.isThick_arc r).comp_flatten hg
  isThick_coupon c := (Γ.isThick_coupon c).comp_flatten isSpeed_id
  arc_eq_coupon c top i := by
    obtain ⟨δ, hδ, H⟩ := Γ.arc_eq_coupon c top i
    obtain ⟨δ', hδ', H'⟩ := Metric.eventually_nhds_iff.1
      (hg.eventually_eq ((Γ.legs c top).get i).2)
    refine ⟨min δ δ', lt_min hδ hδ', fun s hs z hz t ht => ?_⟩
    have hz : z / 2 ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [hz.1], by linarith [hz.2]⟩
    have ht' : g (level ((Γ.legs c top).get i).2 + t) = level ((Γ.legs c top).get i).2 + t :=
      H' (by simpa [Real.dist_eq] using ht.trans_le (min_le_right _ _))
    simp only [Function.comp_apply, flatten_joint]
    rw [← H s hs _ hz t (ht.trans_le (min_le_left _ _)), flatten, ht']
  coupon_disjoint c c' h := by
    rw [image_comp, image_comp]
    exact (Γ.coupon_disjoint c c' h).mono (image_mono isSpeed_id.mapsTo_flatten.image_subset)
      (image_mono isSpeed_id.mapsTo_flatten.image_subset)
  arc_disjoint r r' h := by
    rw [image_comp, image_comp]
    exact (Γ.arc_disjoint r r' h).mono (image_mono hg.mapsTo_flatten.image_subset)
      (image_mono hg.mapsTo_flatten.image_subset)
  arc_coupon r c p hp q hq h := by
    obtain ⟨e, top, he, h'⟩ := Γ.arc_coupon r c _ (hg.mapsTo_flatten hp) _
      (isSpeed_id.mapsTo_flatten hq) h
    exact ⟨e, top, he, hg.eq_level_iff.1 h'⟩
  end_notMem r e h := by
    simpa [flatten, hg.map_level] using Γ.end_notMem r e h

/-- A stratum of the graph with the other boxes, as a stratum of the given graph. -/
def RibbonGraph.place {Γ : RibbonGraph W} (g : ℝ → ℝ) (e : Γ.Stratum) (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.1, Sum.elim (fun _ => g) (fun _ => id) e p.2)

theorem RibbonGraph.rise_rebox (Γ : RibbonGraph W) {g : ℝ → ℝ} (hg : IsSpeed g) (e : Γ.Stratum)
    (p : ℝ × ℝ) (z : ℝ) : (Γ.rebox hg).rise e p z = Γ.rise e (place g e p) (z / 2) := by
  cases e <;> rfl

theorem RibbonGraph.image_place (Γ : RibbonGraph W) {g : ℝ → ℝ} (hg : IsSpeed g)
    (e : Γ.Stratum) : place g e '' Γ.face e = Γ.face e := by
  rcases e with r | c
  · refine subset_antisymm ?_ ?_
    · rintro _ ⟨⟨s, t⟩, ⟨hs, ht⟩, rfl⟩
      exact ⟨hs, hg.image_Icc.subset (mem_image_of_mem g ht)⟩
    · rintro ⟨s, t⟩ ⟨hs, ht⟩
      obtain ⟨u, hu, rfl⟩ := hg.image_Icc.superset ht
      exact ⟨(s, u), ⟨hs, hu⟩, rfl⟩
  · exact image_id _

theorem RibbonGraph.image_face_rebox (Γ : RibbonGraph W) {g : ℝ → ℝ} (hg : IsSpeed g)
    (e : Γ.Stratum) : (fun p => (Γ.rebox hg).rise e p 0) '' Γ.face e =
      (fun p => Γ.rise e p 0) '' Γ.face e := by
  conv_rhs => rw [← Γ.image_place hg e, image_image]
  exact image_congr fun p _ => (Γ.rise_rebox hg e p 0).trans (congrArg _ (zero_div 2))

theorem RibbonGraph.support_rebox (Γ : RibbonGraph W) {g : ℝ → ℝ} (hg : IsSpeed g) :
    (Γ.rebox hg).support = Γ.support := by
  ext w
  rw [RibbonGraph.mem_support_iff, RibbonGraph.mem_support_iff]
  refine exists_congr fun e => Iff.trans ?_ (Set.ext_iff.1 (Γ.image_face_rebox hg e) w)
  cases e <;> rfl

/-- The velocity of a curve that is run through at half the speed. -/
theorem velocity_comp_half {c : ℝ → W.W} (hc : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) c 0) :
    velocity (fun z => c (z / 2)) = (2⁻¹ : ℝ) • velocity c := by
  have h₀ : (0 : ℝ) / 2 = 0 := zero_div 2
  have hm : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun z : ℝ => z / 2) 0
      (ContinuousLinearMap.toSpanSingleton ℝ (2⁻¹ : ℝ)) := by
    have h := ((hasDerivAt_id (0 : ℝ)).div_const 2).hasFDerivAt
    rw [one_div] at h
    exact h.hasMFDerivAt
  have hc' : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) c (0 / 2) := by rwa [h₀]
  have h := (hc'.hasMFDerivAt.comp (0 : ℝ) hm).mfderiv
  refine (DFunLike.congr_fun h (1 : ℝ)).trans ?_
  refine Eq.trans ?_ (congrArg (fun t => (2⁻¹ : ℝ) • (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) c t (1 : ℝ) :
    EuclideanSpace ℝ (Fin (2 + 1)))) h₀)
  refine Eq.trans ?_ (map_smul (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) c (0 / 2)) (2⁻¹ : ℝ) (1 : ℝ))
  exact congrArg (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) c (0 / 2)) (one_smul ℝ (2⁻¹ : ℝ) |>.trans
    (mul_one (2⁻¹ : ℝ)).symm)

/-- Where a stratum passes the same point in both boxes, it has the same direction and framing. -/
theorem RibbonGraph.framing_rebox (Γ : RibbonGraph W) {g : ℝ → ℝ} (hg : IsSpeed g)
    (e : Γ.Stratum) {p q : ℝ × ℝ} (hp : p ∈ Γ.face e) (hq : q ∈ Γ.face e)
    (h : Γ.rise e p 0 = (Γ.rebox hg).rise e q 0) : (∀ b, p.2 = level b ↔ q.2 = level b) ∧
      SameRay ℝ (velocity (Γ.rise e p)) (velocity ((Γ.rebox hg).rise e q)) := by
  have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := by norm_num
  have hq' : place g e q ∈ Γ.face e := (Γ.image_place hg e).subset (mem_image_of_mem _ hq)
  rw [rise_rebox, zero_div] at h
  have h := Γ.injOn_thick e (Γ.face_subset e hp h0) (Γ.face_subset e hq' h0) h
  obtain rfl : p = place g e q := Prod.ext (congrArg (·.1) h) (congrArg (·.2.1) h)
  refine ⟨fun b => ?_, ?_⟩
  · cases e
    exacts [hg.eq_level_iff, Iff.rfl]
  · rw [funext (Γ.rise_rebox hg e q), velocity_comp_half (Γ.mdifferentiableAt_rise e hq')]
    exact SameRay.sameRay_pos_smul_right _ (by norm_num)

variable {X : Type v'} [TopologicalSpace X] {x : X}

/-- The `G`-graph with other boxes round its strata. -/
def GGraph.rebox (P : GGraph X x) {g : ℝ → ℝ} (hg : IsSpeed g) : GGraph X x where
  space := P.space
  graph := P.graph.rebox hg
  points := P.points
  point_mem := P.graph.support_rebox hg ▸ P.point_mem
  existsUnique_point := P.graph.support_rebox hg ▸ P.existsUnique_point
  mapClass := P.mapClass.comap ⟨fun w => ⟨w, P.graph.support_rebox hg ▸ w.2⟩, by fun_prop⟩
    fun _ hp => hp

/-- Other boxes round the strata give an isomorphic `G`-graph. -/
theorem GGraph.exists_iso_rebox (P : GGraph X x) {g : ℝ → ℝ} (hg : IsSpeed g) :
    ∃ f : P.Iso (P.rebox hg), (∀ w, f.toDiffeomorph w = w) ∧ ∀ r, f.arc r = r := by
  refine ⟨{
    toDiffeomorph := Diffeomorph.refl _ _ _
    isPreserving := ManifoldOrientation.isPreserving_id _
    image_boundaryPoints := image_id _
    image_points := image_id _
    arc := .refl _
    coupon := .refl _
    legs_eq c top := (List.map_id (P.graph.legs c top)).symm
    image_face := ?_
    framing_eq := ?_
    mapClass_eq := ?_ }, fun _ => rfl, fun _ => rfl⟩
  · rintro (r | c)
    exacts [(image_id _).trans (P.graph.image_face_rebox hg (.inl r)).symm,
      (image_id _).trans (P.graph.image_face_rebox hg (.inr c)).symm]
  · rintro (r | c) p hp q hq h
    exacts [P.graph.framing_rebox hg (.inl r) hp hq h, P.graph.framing_rebox hg (.inr c) hp hq h]
  · obtain ⟨m, h⟩ := Quotient.exists_rep P.mapClass
    refine ⟨⟨m, h⟩, ⟨m.comap ⟨fun w : ↥(P.graph.rebox hg).supportᶜ =>
      (⟨w, P.graph.support_rebox hg ▸ w.2⟩ : ↥P.graph.supportᶜ), by fun_prop⟩
      fun _ hp => hp, ?_⟩, fun w w' h => congrArg m.1 (Subtype.ext h)⟩
    change _ = P.mapClass.comap _ _
    rw [← h]
    rfl

end FurtherTheory.GraphHQFT
