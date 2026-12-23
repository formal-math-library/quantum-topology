/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.TangleCobordism.Exterior.Carrier
import Canon.Lemmas.FurtherTheorems.TangleCobordism.Gluing.Diagram
import Canon.Lemmas.FurtherTheorems.TangleCobordism.Patching.Cylinder

/-!
# The surroundings of the box of a closed tangle

A tangle `T` that is closed by the mirror image of `T₀` is, in the surroundings of the box, the
tangle `T` with the half-lines that prolong it.  Outside the box it does not depend on `T`.

## Main definitions

* `FurtherTheorems.TangleCobordism.surroundings T₀`: the surroundings of the box.

## Main results

* `FurtherTheorems.TangleCobordism.exists_curve_of_closeLink`,
  `FurtherTheorems.TangleCobordism.mem_carrier_closeLink_iff`: the closed tangle in the surroundings.
* `FurtherTheorems.TangleCobordism.agreeOn_closeLink`: the cylinders over two closed tangles agree
  outside the box.
-/

open Set Filter
open scoped ContDiff Topology Manifold

namespace FurtherTheorems.TangleCobordism

open Knot (wedge)
open TangleB (toDiagramSpace toDiagramSpaceL toDiagramSpace_injective)

variable {k l k' l' k₀ l₀ : ℕ} {T₀ : TangleB k₀ l₀} {T : TangleB k l} {T' : TangleB k' l'}
  {a b : Fin k ≃ Fin k₀} {a' b' : Fin k' ≃ Fin k₀}

theorem EndsAgree.refl (T₀ : TangleB k₀ l₀) :
    EndsAgree T₀ T₀ (Equiv.refl (Fin k₀)) (Equiv.refl (Fin k₀)) :=
  ⟨rfl, fun _ => rfl, fun _ => rfl⟩

/-- The mirror image of a tangle outside its box. -/
def mirrorImage (T₀ : TangleB k₀ l₀) : Set (ℝ × ℝ × ℝ) :=
  ⋃ x, boxPiece T₀ T₀ (Sum.inr x) '' Icc 0 1

/-- The surroundings of the box of a tangle: what lies less than `1` below or above the box, without
the mirror image of the tangle. -/
def surroundings (T₀ : TangleB k₀ l₀) : Set (ℝ × ℝ × ℝ) :=
  {p | -1 < p.2.2 ∧ p.2.2 < T₀.height + 1} \ mirrorImage T₀

theorem isOpen_surroundings (T₀ : TangleB k₀ l₀) : IsOpen (surroundings T₀) := by
  have h : IsCompact (mirrorImage T₀) := isCompact_iUnion fun x =>
    isCompact_Icc.image (contDiff_boxPiece T₀ T₀ _).continuous
  have h1 : Continuous fun p : ℝ × ℝ × ℝ => p.2.2 := by fun_prop
  exact ((isOpen_lt continuous_const h1).inter (isOpen_lt h1 continuous_const)).sdiff h.isClosed

/-- The mirror image passes at least `1` below or above the box. -/
theorem boxPiece_inr_height (h₀ : HasRays T₀) (x : Fin k₀ ⊕ Fin l₀) {u : ℝ}
    (hu : u ∈ Icc (0 : ℝ) 1) (hx : 0 ≤ (boxPiece T₀ T₀ (Sum.inr x) u).1) :
    (boxPiece T₀ T₀ (Sum.inr x) u).2.2 ≤ -1 ∨
      T₀.height + 1 ≤ (boxPiece T₀ T₀ (Sum.inr x) u).2.2 := by
  have hr : ∀ i, ∀ t ∈ ({0, 1} : Set ℝ), (rayPoint (T₀.arc i t) 1).2.2 ≤ -1 ∨
      T₀.height + 1 ≤ (rayPoint (T₀.arc i t) 1).2.2 := fun i t ht =>
    (rayPoint_height T₀.height_pos (height_of_mem T₀ i ht) 1).imp le_of_eq ge_of_eq
  have key : ∀ x, ∀ u ∈ Ico (0 : ℝ) 1, 0 ≤ (boxPiece T₀ T₀ (Sum.inr x) u).1 →
      (boxPiece T₀ T₀ (Sum.inr x) u).2.2 ≤ -1 ∨
        T₀.height + 1 ≤ (boxPiece T₀ T₀ (Sum.inr x) u).2.2 := fun x u hu hx => by
    by_cases h2 : (∃ j, x = Sum.inr j) ∨ 0 < u
    · exact (boxPiece_inr_notMem h₀ x hu h2 hx).imp le_of_lt le_of_lt
    · obtain ⟨h3, h4⟩ := not_or.1 h2
      obtain rfl : u = 0 := le_antisymm (not_lt.1 h4) hu.1
      rcases x with i | j
      · rw [show boxPiece T₀ T₀ (Sum.inr (Sum.inl i)) 0 = rayPoint (T₀.arc i 1) 1 from
          outerSpace_arc_backPar_zero h₀ i]
        exact hr i 1 (by simp)
      · exact absurd ⟨j, rfl⟩ h3
  rcases hu.2.lt_or_eq with h1 | rfl
  · exact key x u ⟨hu.1, h1⟩ hx
  have h1 := boxPiece_one_add h₀ h₀ (.refl T₀) (Sum.inr x) (s := 0) ⟨by norm_num, by norm_num⟩
  rw [add_zero] at h1
  rw [h1] at hx ⊢
  rcases x with i | j
  · show (T₀.arc i (3 * 0 - 1)).2.2 ≤ -1 ∨ T₀.height + 1 ≤ (T₀.arc i (3 * 0 - 1)).2.2
    rw [show (3 * 0 - 1 : ℝ) = -1 by norm_num, h₀.start i 1 zero_le_one]
    exact hr i 0 (by simp)
  · exact key (Sum.inr j) 0 ⟨le_rfl, one_pos⟩ hx

theorem of_mem_closure_openBox {w h : ℝ} {p : ℝ × ℝ × ℝ} (hp : p ∈ closure (TangleB.openBox w h)) :
    0 ≤ p.1 ∧ 0 ≤ p.2.2 ∧ p.2.2 ≤ h := by
  have h1 : Continuous fun p : ℝ × ℝ × ℝ => p.2.2 := by fun_prop
  have h2 : closure (TangleB.openBox w h) ⊆ {p | 0 ≤ p.1} ∩ ({p | 0 ≤ p.2.2} ∩ {p | p.2.2 ≤ h}) :=
    closure_minimal (fun p hp => ⟨hp.1.le, hp.2.2.2.2.1.le, hp.2.2.2.2.2.le⟩)
      ((isClosed_le continuous_const continuous_fst).inter
        ((isClosed_le continuous_const h1).inter (isClosed_le h1 continuous_const)))
  exact h2 hp

/-- The surroundings of the box contain the closed box. -/
theorem closure_openBox_subset (h₀ : HasRays T₀) :
    closure (TangleB.openBox T₀.width T₀.height) ⊆ surroundings T₀ := by
  intro p hp
  obtain ⟨h3, h4, h5⟩ := of_mem_closure_openBox hp
  refine ⟨⟨by linarith, by linarith⟩, fun hm => ?_⟩
  obtain ⟨x, u, hu, rfl⟩ := mem_iUnion.1 hm
  rcases boxPiece_inr_height h₀ x hu h3 with h6 | h6 <;> linarith

/-- The passage from the coordinates of the box to Euclidean space. -/
noncomputable def diagramEquiv : (ℝ × ℝ × ℝ) ≃L[ℝ] R3 :=
  (LinearEquiv.ofBijective (toDiagramSpaceL : (ℝ × ℝ × ℝ) →ₗ[ℝ] R3)
    ⟨toDiagramSpace_injective, fun x => ⟨(x 0, -x 2, x 1), by
      ext i
      fin_cases i <;> simp [toDiagramSpaceL]⟩⟩).toContinuousLinearEquiv

theorem toDiagramSpace_diagramEquiv_symm (x : R3) :
    toDiagramSpace (diagramEquiv.symm x) = x := diagramEquiv.apply_symm_apply x

/-- The velocity of a piece of a closed tangle. -/
theorem deriv_closePiece (T₀ : TangleB k₀ l₀) (T : TangleB k l)
    (x : (Fin k ⊕ Fin l) ⊕ (Fin k₀ ⊕ Fin l₀)) (u : ℝ) :
    deriv (closePiece T₀ T x) u = toDiagramSpace (deriv (boxPiece T₀ T x) u) :=
  (toDiagramSpaceL.hasFDerivAt.comp_hasDerivAt u
    ((contDiff_boxPiece T₀ T x).differentiable (by simp)).differentiableAt.hasDerivAt).deriv

/-- In the surroundings of the box, a closed tangle runs along the tangle. -/
theorem exists_curve_of_closeLink (h₀ : HasRays T₀) (h : HasRays T) (he : EndsAgree T₀ T a b)
    {i : Fin (numCyc (closePerm l l₀ a b))} {θ : ℝ} {p : ℝ × ℝ × ℝ} (hp : p ∈ surroundings T₀)
    (e : closeLink h₀ h he i θ = toDiagramSpace p) :
    ∃ x s, T.curve x s = p ∧ ∃ r : ℝ, 0 < r ∧
      deriv (closeLink h₀ h he i) θ = r • toDiagramSpace (deriv (T.curve x) s) := by
  obtain ⟨j, u, hu, -, h1, r, hr, h2⟩ := exists_piece (isWeave_closePiece h₀ h he) i θ
  obtain rfl : p = boxPiece T₀ T j u := toDiagramSpace_injective (e.symm.trans h1)
  rcases j with x | x
  · refine ⟨x, _, (boxPiece_inl T₀ T x u).symm, r * deriv (innerPar x) u,
      mul_pos hr (deriv_innerPar_pos x u), h2.trans ?_⟩
    rw [deriv_closePiece, deriv_boxPiece_inl T₀ h, mul_smul]
    exact congrArg (r • ·) (map_smul toDiagramSpaceL _ _)
  · exact (hp.2 (mem_iUnion.2 ⟨x, u, ⟨hu.1, hu.2.le⟩,
      (boxPiece_inr T₀ T₀ x u).trans (boxPiece_inr T₀ T x u).symm⟩)).elim

/-- In the surroundings of the box, the points of a closed tangle are those of the tangle and of its
half-lines. -/
theorem mem_carrier_closeLink_iff (h₀ : HasRays T₀) (h : HasRays T) (he : EndsAgree T₀ T a b)
    {p : ℝ × ℝ × ℝ} (hp : p ∈ surroundings T₀) :
    toDiagramSpace p ∈ (closeLink h₀ h he).carrier ↔ ∃ x s, T.curve x s = p := by
  refine ⟨fun h1 => ?_, ?_⟩
  · obtain ⟨i, θ, e⟩ := mem_iUnion.1 h1
    obtain ⟨x, s, hx, -⟩ := exists_curve_of_closeLink h₀ h he hp e
    exact ⟨x, s, hx⟩
  · rintro ⟨i | j, s, rfl⟩ <;> rw [carrier_closeLink]
    · by_cases hs : s ∈ Icc (0 : ℝ) 1
      · exact mem_image_of_mem _ (Or.inl (Or.inl (mem_iUnion.2 ⟨i, s, hs, rfl⟩)))
      obtain ⟨t, ht, d, hd, -, e⟩ := h.exists_rayPoint i hs
      have e' : T.curve (Sum.inl i) s = rayPoint (T.arc i t) d := e
      have hd1 : d ≤ 1 := by
        have h1 := hp.1
        rw [e'] at h1
        obtain ⟨h2, h3⟩ := h1
        rcases rayPoint_height T.height_pos (height_of_mem T i ht) d with h4 | h4 <;>
          rw [h4] at h2 h3
        · linarith
        · linarith [he.height]
      obtain ⟨i', hi'⟩ : ∃ i', T.arc i t = T₀.arc i' t := by
        rcases ht with rfl | rfl
        · exact ⟨a i, he.start i⟩
        · exact ⟨b i, he.stop i⟩
      exact mem_image_of_mem _ (Or.inr (Or.inl ⟨i', t, ht, d, ⟨hd.le, hd1⟩, by rw [e', hi']⟩))
    · exact mem_image_of_mem _ (Or.inl (Or.inr (mem_iUnion.2 ⟨j, s, rfl⟩)))

/-- A tangle lies in its closed box. -/
theorem arc_mem_closure_openBox (T : TangleB k l) (i : Fin k) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    T.arc i s ∈ closure (TangleB.openBox T.width T.height) := by
  rw [← closure_Ioo zero_ne_one] at hs
  have h1 : T.arc i '' Ioo 0 1 ⊆ TangleB.openBox T.width T.height := by
    rintro _ ⟨t, ht, rfl⟩
    exact T.arc_mem_openBox i t ht
  exact closure_mono h1
    (image_closure_subset_closure_image (T.arc_contDiff i).continuous ⟨s, hs, rfl⟩)

/-- Outside the box, the pieces of a closed tangle do not depend on the tangle. -/
theorem exists_boxPiece_eventuallyEq (h : HasRays T) (he : EndsAgree T₀ T a b) (h' : HasRays T')
    (he' : EndsAgree T₀ T' a' b') (j : (Fin k ⊕ Fin l) ⊕ (Fin k₀ ⊕ Fin l₀)) {u : ℝ}
    (hp : boxPiece T₀ T j u ∉ closure (TangleB.openBox T.width T.height)) :
    ∃ j', boxPiece T₀ T j =ᶠ[𝓝 u] boxPiece T₀ T' j' := by
  have hc : Continuous fun u : ℝ => 3 * u - 1 := by fun_prop
  rcases j with (i | j) | x
  · have hs : 3 * u - 1 ∉ Icc (0 : ℝ) 1 := fun hs => hp (arc_mem_closure_openBox T i hs)
    rcases lt_or_ge (3 * u - 1) 0 with h1 | h1
    · refine ⟨Sum.inl (Sum.inl (a'.symm (a i))), ?_⟩
      filter_upwards [(hc.tendsto u).eventually (gt_mem_nhds h1)] with u hu
      show T.arc i (3 * u - 1) = T'.arc _ (3 * u - 1)
      rw [← neg_neg (3 * u - 1), h.start i _ (neg_nonneg.2 hu.le),
        h'.start _ _ (neg_nonneg.2 hu.le), he.start, he'.start, Equiv.apply_symm_apply]
    · have h2 : 1 < 3 * u - 1 := not_le.1 fun h2 => hs ⟨h1, h2⟩
      refine ⟨Sum.inl (Sum.inl (b'.symm (b i))), ?_⟩
      filter_upwards [(hc.tendsto u).eventually (lt_mem_nhds h2)] with u hu
      show T.arc i (3 * u - 1) = T'.arc _ (3 * u - 1)
      rw [← add_sub_cancel 1 (3 * u - 1), h.stop i _ (sub_nonneg.2 hu.le),
        h'.stop _ _ (sub_nonneg.2 hu.le), he.stop, he'.stop, Equiv.apply_symm_apply]
  · exact (hp (subset_closure (T.circle_mem_openBox j u))).elim
  · exact ⟨Sum.inr x, .of_forall fun u => (boxPiece_inr T₀ T x u).trans
      (boxPiece_inr T₀ T' x u).symm⟩

/-- Outside the box, two closed tangles run along the same curves. -/
theorem exists_closeLink_eq (h₀ : HasRays T₀) (h : HasRays T) (he : EndsAgree T₀ T a b)
    (h' : HasRays T') (he' : EndsAgree T₀ T' a' b') {i : Fin (numCyc (closePerm l l₀ a b))} {θ : ℝ}
    {p : ℝ × ℝ × ℝ} (hp : p ∉ closure (TangleB.openBox T.width T.height))
    (e : closeLink h₀ h he i θ = toDiagramSpace p) :
    ∃ i' θ', closeLink h₀ h' he' i' θ' = toDiagramSpace p ∧ ∃ r : ℝ, 0 < r ∧
      deriv (closeLink h₀ h he i) θ = r • deriv (closeLink h₀ h' he' i') θ' := by
  obtain ⟨j, u, hu, -, h1, r, hr, h2⟩ := exists_piece (isWeave_closePiece h₀ h he) i θ
  obtain rfl : p = boxPiece T₀ T j u := toDiagramSpace_injective (e.symm.trans h1)
  obtain ⟨j', hj⟩ := exists_boxPiece_eventuallyEq h he h' he' j hp
  have hw := isWeave_closePiece h₀ h' he'
  have hr' : 0 < len (closePerm l' l₀ a' b') (cyc _ j') / (2 * Real.pi) :=
    div_pos (Nat.cast_pos.2 (len_pos _ _)) Real.two_pi_pos
  refine ⟨cyc _ j', par _ j' u, (glueLink_par_of_mem hw j' hu).trans
    (congrArg toDiagramSpace hj.self_of_nhds.symm), _, div_pos hr hr', h2.trans ?_⟩
  rw [deriv_closePiece, hj.deriv_eq, ← deriv_closePiece]
  exact (congrArg _ (deriv_glueLink_par_of_mem hw j' hu)).trans
    ((smul_smul _ _ _).trans (by rw [div_mul_cancel₀ _ hr'.ne'])) |>.symm

/-- A pair of forms on a pair whose first vector is multiplied by a number. -/
theorem wedge_smul_prodMk {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ab : ((E × ℝ) →L[ℝ] ℝ) × ((E × ℝ) →L[ℝ] ℝ)) (r : ℝ) (v : E) (w : E × ℝ) :
    wedge ab (r • v, 0) w = r * wedge ab (v, 0) w := by
  rw [show ((r • v, 0) : E × ℝ) = r • (v, 0) by simp, wedge, wedge, map_smul, map_smul, smul_eq_mul,
    smul_eq_mul]
  ring

/-- What lies over the surroundings of the box. -/
abbrev insideRegion (T₀ : TangleB k₀ l₀) : Set (R3 × ℝ) :=
  {q | diagramEquiv.symm q.1 ∈ surroundings T₀}

/-- What lies over the complement of the closed box. -/
abbrev outsideRegion (T₀ : TangleB k₀ l₀) : Set (R3 × ℝ) :=
  {q | diagramEquiv.symm q.1 ∉ closure (TangleB.openBox T₀.width T₀.height)}

theorem isOpen_insideRegion (T₀ : TangleB k₀ l₀) : IsOpen (insideRegion T₀) :=
  (isOpen_surroundings T₀).preimage (diagramEquiv.symm.continuous.comp continuous_fst)

theorem isOpen_outsideRegion (T₀ : TangleB k₀ l₀) : IsOpen (outsideRegion T₀) :=
  isClosed_closure.isOpen_compl.preimage (diagramEquiv.symm.continuous.comp continuous_fst)

/-- The two regions cover everything. -/
theorem mem_insideRegion_or (h₀ : HasRays T₀) (q : R3 × ℝ) :
    q ∈ insideRegion T₀ ∨ q ∈ outsideRegion T₀ :=
  or_iff_not_imp_right.2 fun h => closure_openBox_subset h₀ (not_not.1 h)

/-- Two surfaces agree if they do so over the surroundings of the box and outside the box. -/
theorem AgreeOn.of_regions (h₀ : HasRays T₀) {U : Set (R3 × ℝ)} (hU : IsOpen U)
    {B B' : Surface (R3 × ℝ)} (h : AgreeOn (insideRegion T₀ ∩ U) B B')
    (h' : AgreeOn (outsideRegion T₀ ∩ U) B B') : AgreeOn U B B' :=
  .of_forall_exists hU fun q hq => (mem_insideRegion_or h₀ q).elim
    (fun h1 => ⟨_, (isOpen_insideRegion T₀).inter hU, ⟨h1, hq⟩, h⟩)
    fun h1 => ⟨_, (isOpen_outsideRegion T₀).inter hU, ⟨h1, hq⟩, h'⟩

/-- The cylinders over two closed tangles agree outside the box. -/
theorem agreeOn_closeLink (h₀ : HasRays T₀) (h : HasRays T) (he : EndsAgree T₀ T a b)
    (h' : HasRays T') (he' : EndsAgree T₀ T' a' b') (hw : T.width = T₀.width)
    (hw' : T'.width = T₀.width) :
    AgreeOn (outsideRegion T₀) (cylinderOver (closeLink h₀ h he))
      (cylinderOver (closeLink h₀ h' he')) := by
  refine agreeOn_cylinder (isOpen_outsideRegion T₀) (fun q hq => ⟨fun h1 => ?_, fun h1 => ?_⟩)
    fun i s t hq => ?_
  · obtain ⟨i, θ, e⟩ := mem_iUnion.1 h1
    obtain ⟨i', θ', e', -⟩ := exists_closeLink_eq h₀ h he h' he' (hw ▸ he.height ▸ hq)
      (e.trans (toDiagramSpace_diagramEquiv_symm q.1).symm)
    exact mem_iUnion.2 ⟨i', θ', e'.trans (toDiagramSpace_diagramEquiv_symm q.1)⟩
  · obtain ⟨i, θ, e⟩ := mem_iUnion.1 h1
    obtain ⟨i', θ', e', -⟩ := exists_closeLink_eq h₀ h' he' h he (hw' ▸ he'.height ▸ hq)
      (e.trans (toDiagramSpace_diagramEquiv_symm q.1).symm)
    exact mem_iUnion.2 ⟨i', θ', e'.trans (toDiagramSpace_diagramEquiv_symm q.1)⟩
  · obtain ⟨i', θ', e', r, hr, h1⟩ := exists_closeLink_eq h₀ h' he' h he (hw' ▸ he'.height ▸ hq)
      (toDiagramSpace_diagramEquiv_symm (closeLink h₀ h' he' i s)).symm
    have h2 := (AgreeOn.refl univ (cylinderOver (closeLink h₀ h he))).wedge_pos isOpen_univ i' θ' t
      (mem_univ _)
    have h3 : closeLink h₀ h he i' θ' = closeLink h₀ h' he' i s :=
      e'.trans (toDiagramSpace_diagramEquiv_symm _)
    rw [h1, wedge_smul_prodMk]
    exact mul_pos hr (h3 ▸ h2)

/-- The passage from the coordinates of the box to Euclidean space, at all times. -/
noncomputable def timeEquiv :
    ((ℝ × ℝ × ℝ) × ℝ) ≃ₘ⟮𝓘(ℝ, (ℝ × ℝ × ℝ) × ℝ), 𝓘(ℝ, R3 × ℝ)⟯ (R3 × ℝ) :=
  (diagramEquiv.prodCongr (ContinuousLinearEquiv.refl ℝ ℝ)).toDiffeomorph

/-- Where the surface `A` shows a tangle, its closed surface is oriented as the closed tangle. -/
theorem wedge_push_timeEquiv (A : Surface ((ℝ × ℝ × ℝ) × ℝ)) (p v : ℝ × ℝ × ℝ) (t : ℝ) :
    wedge ((push timeEquiv A).2 (toDiagramSpace p, t)) (toDiagramSpace v, 0) (0, 1) =
      wedge (A.2 (p, t)) (v, 0) (0, 1) := by
  have h := wedge_push timeEquiv A (p, t) (v, 0) (0, 1)
  have h1 : fderiv ℝ timeEquiv (p, t) =
      (diagramEquiv.prodCongr (ContinuousLinearEquiv.refl ℝ ℝ) :
        ((ℝ × ℝ × ℝ) × ℝ) →L[ℝ] (R3 × ℝ)) :=
    (diagramEquiv.prodCongr (ContinuousLinearEquiv.refl ℝ ℝ)).fderiv
  have h2 : toDiagramSpace 0 = 0 := map_zero diagramEquiv
  rw [h1] at h
  rw [← h]
  exact congrArg (fun x => wedge _ _ (x, (1 : ℝ))) h2.symm

end FurtherTheorems.TangleCobordism
