import Canon.Topology.Knot.Khovanov.Diagram
import Canon.Lemmas.Knot.KinkPlaneDiagram
import Canon.Lemmas.Khovanov.RaisedCircle
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Topology.Connected.Clopen

/-!
# A kink next to a far circle

The positive kink of the figure-eight curve, with a round circle far from it, is a plane diagram
of two components and one crossing.  In the disc of radius `√369 / 25` about the crossing it has
both smoothings, by chords: three circles at the `0`-smoothing and two at the `1`-smoothing, the
far circle being one of them both times.  This is the smallest diagram on which a merge has a
choice of targets.

* `Khovanov.KinkFarCircle.exists_smoothings`: the smoothings and their circles.
-/

noncomputable section

namespace Khovanov.KinkFarCircle

open Set Real PlaneDiagram

/-- Disjoint open sets that cover a set and meet it in connected pieces count its components, and
two points in one component lie in the same open set. -/
theorem components_of_open_cover {X ι : Type*} [TopologicalSpace X] [Fintype ι] {S : Set X}
    (U : ι → Set X) (hU : ∀ k, IsOpen (U k)) (hd : Pairwise (Function.onFun Disjoint U))
    (hS : S ⊆ ⋃ k, U k) (hc : ∀ k, IsConnected (S ∩ U k)) :
    Nat.card (ConnectedComponents S) = Fintype.card ι ∧
      ∀ p q : S, ∀ k, ConnectedComponents.mk p = ConnectedComponents.mk q →
        (p : X) ∈ U k → (q : X) ∈ U k := by
  have hclopen : ∀ k, IsClopen (Subtype.val ⁻¹' U k : Set S) := fun k => by
    refine ⟨⟨?_⟩, (hU k).preimage continuous_subtype_val⟩
    have e : (Subtype.val ⁻¹' U k : Set S)ᶜ = ⋃ l ∈ {l | l ≠ k}, Subtype.val ⁻¹' U l := by
      ext p
      simp only [mem_compl_iff, mem_preimage, mem_iUnion, mem_ofPred_eq, exists_prop]
      refine ⟨fun h => ?_, fun ⟨l, hl, h⟩ h' => Set.disjoint_left.1 (hd hl) h h'⟩
      obtain ⟨l, hl⟩ := mem_iUnion.1 (hS p.2)
      exact ⟨l, fun e => h (e ▸ hl), hl⟩
    rw [e]
    exact isOpen_biUnion fun l _ => (hU l).preimage continuous_subtype_val
  have hsame : ∀ p q : S, ∀ k, ConnectedComponents.mk p = ConnectedComponents.mk q →
      (p : X) ∈ U k → (q : X) ∈ U k := fun p q k h hp => by
    rw [ConnectedComponents.coe_eq_coe'] at h
    have hq := (hclopen k).connectedComponent_subset (x := p) hp
    exact hq (connectedComponent_eq h ▸ mem_connectedComponent)
  refine ⟨?_, hsame⟩
  choose pt hpt using fun k => (hc k).nonempty
  rw [← Nat.card_eq_fintype_card]
  refine (Nat.card_congr (Equiv.ofBijective
    (fun k => ConnectedComponents.mk (⟨pt k, (hpt k).1⟩ : S)) ⟨fun k l h => ?_, fun c => ?_⟩)).symm
  · by_contra hne
    exact Set.disjoint_left.1 (hd hne) (hsame _ _ k h (hpt k).2) (hpt l).2
  · obtain ⟨p, rfl⟩ := ConnectedComponents.surjective_coe c
    obtain ⟨k, hk⟩ := mem_iUnion.1 (hS p.2)
    refine ⟨k, ConnectedComponents.coe_eq_coe'.2 ?_⟩
    have h : IsPreconnected (Subtype.val ⁻¹' U k : Set S) := by
      rw [← Topology.IsInducing.subtypeVal.isPreconnected_image, Subtype.image_preimage_coe]
      exact (hc k).isPreconnected
    exact h.subset_connectedComponent hk (hpt k).2

/-- The round circle of radius `1` about `(4, 0)`, at height `0`. -/
def farMap (t : ℝ) : (ℝ × ℝ) × ℝ := ((4 + cos (2 * π * t), sin (2 * π * t)), 0)

/-- The picture of the kink, by the angle. -/
def curve (u : ℝ) : ℝ × ℝ := (sin u * cos u, sin u)

theorem kinkMap_fst (c t : ℝ) : (kinkMap c t).1 = curve (2 * π * t) := rfl

/-- The picture of the kink stays left of the far circle. -/
theorem sin_mul_cos_lt (u : ℝ) : sin u * cos u < 2 := by
  nlinarith [sq_nonneg (sin u - cos u), sin_sq_add_cos_sq u]

/-- The two pictures are disjoint. -/
theorem curve_ne_farMap (u t : ℝ) : curve u ≠ (farMap t).1 := fun h => by
  have h1 : sin u * cos u = 4 + cos (2 * π * t) := congrArg Prod.fst h
  linarith [sin_mul_cos_lt u, neg_one_le_cos (2 * π * t)]

/-- The far circle is embedded. -/
theorem farMap_eq {s t : ℝ} (h : (farMap s).1 = (farMap t).1) :
    farMap s = farMap t ∧ ∃ k : ℤ, t = s + k :=
  ⟨Prod.ext h rfl, exists_int_of_cos_sin_two_pi
    (by simpa [farMap] using congrArg Prod.fst h) (by simpa [farMap] using congrArg Prod.snd h)⟩

/-- The far circle is immersed. -/
theorem deriv_farMap (t : ℝ) : deriv (fun t => (farMap t).1) t ≠ 0 := by
  have h : HasDerivAt (fun t => (farMap t).1)
      (-sin (2 * π * t) * (2 * π), cos (2 * π * t) * (2 * π)) t :=
    ((hasDerivAt_two_pi_mul t).cos.const_add 4).prodMk (hasDerivAt_two_pi_mul t).sin
  rw [h.deriv]
  intro e
  have h1 := congrArg Prod.fst e
  have h2 := congrArg Prod.snd e
  simp only [Prod.fst_zero, Prod.snd_zero, mul_eq_zero, neg_eq_zero, pi_ne_zero, OfNat.ofNat_ne_zero,
    or_false] at h1 h2
  simpa [h1, h2] using sin_sq_add_cos_sq (2 * π * t)

/-- The diagram: the positive kink and a far circle. -/
def diagram : PlaneDiagram where
  n := 2
  toFun := ![kinkMap (-1), farMap]
  smooth := Fin.forall_fin_two.2 ⟨by show ContDiff ℝ _ (kinkMap (-1)); unfold kinkMap; fun_prop,
    by show ContDiff ℝ _ farMap; unfold farMap; fun_prop⟩
  periodic := Fin.forall_fin_two.2
    ⟨fun t => by show kinkMap (-1) (t + 1) = _; simp [kinkMap, mul_add, cos_add_two_pi, sin_add_two_pi],
    fun t => by simp [farMap, mul_add, cos_add_two_pi, sin_add_two_pi]⟩
  eq i j s t h := by
    have hk := (kink (-1) (by norm_num)).eq (0 : Fin 1) (0 : Fin 1)
    fin_cases i <;> fin_cases j
    · exact ⟨rfl, (hk s t h).2⟩
    · exact absurd (congrArg Prod.fst h) (curve_ne_farMap _ _)
    · exact absurd (congrArg Prod.fst h.symm) (curve_ne_farMap _ _)
    · exact ⟨rfl, (farMap_eq (congrArg Prod.fst h)).2⟩
  deriv_ne_zero := Fin.forall_fin_two.2
    ⟨fun t => (kink (-1) (by norm_num)).deriv_ne_zero (0 : Fin 1) t, deriv_farMap⟩
  no_triple i j k s t u h h' := by
    have hk := (kink (-1) (by norm_num)).no_triple (0 : Fin 1) (0 : Fin 1) (0 : Fin 1)
    fin_cases i <;> fin_cases j <;> fin_cases k <;>
      first
        | exact hk s t u h h'
        | exact absurd h (curve_ne_farMap _ _)
        | exact absurd h.symm (curve_ne_farMap _ _)
        | exact absurd h' (curve_ne_farMap _ _)
        | exact absurd h'.symm (curve_ne_farMap _ _)
        | exact Or.inl (farMap_eq h).1
  transverse i j s t h hne := by
    fin_cases i <;> fin_cases j
    · exact (kink (-1) (by norm_num)).transverse (0 : Fin 1) (0 : Fin 1) s t h hne
    · exact absurd h (curve_ne_farMap _ _)
    · exact absurd h.symm (curve_ne_farMap _ _)
    · exact absurd (farMap_eq h).1 hne
  finite := (Set.finite_singleton ((0 : ℝ), (0 : ℝ))).subset fun x ⟨i, j, s, t, hs, ht, hne⟩ => by
    have h := hs.trans ht.symm
    fin_cases i <;> fin_cases j
    · exact hs ▸ kinkMap_fst_eq_zero h hne
    · exact absurd h (curve_ne_farMap _ _)
    · exact absurd h.symm (curve_ne_farMap _ _)
    · exact absurd (farMap_eq h).1 hne

/-- The number of the kink. -/
def kinkIdx : Fin diagram.n := (0 : Fin 2)

theorem diagram_toFun_zero (t : ℝ) : diagram.toFun kinkIdx t = kinkMap (-1) t := rfl

/-- The picture of the far circle. -/
def far : Set (ℝ × ℝ) := range fun t => (farMap t).1

theorem two_lt_of_mem_far {p : ℝ × ℝ} (hp : p ∈ far) : 3 ≤ p.1 := by
  obtain ⟨t, rfl⟩ := hp
  simp only [farMap]
  linarith [neg_one_le_cos (2 * π * t)]

/-- The picture of the diagram. -/
theorem diagram_image : diagram.image = range curve ∪ far := by
  ext p
  simp only [PlaneDiagram.image, mem_iUnion, mem_union, mem_range]
  constructor
  · rintro ⟨i, t, rfl⟩
    fin_cases i
    · exact Or.inl ⟨_, rfl⟩
    · exact Or.inr ⟨t, rfl⟩
  · rintro (⟨u, rfl⟩ | ⟨t, rfl⟩)
    · refine ⟨kinkIdx, u / (2 * π), ?_⟩
      show curve (2 * π * (u / (2 * π))) = curve u
      rw [mul_div_cancel₀ _ (by positivity)]
    · exact ⟨(1 : Fin 2), t, rfl⟩

/-- The kink has the only crossing. -/
theorem diagram_crossings : diagram.crossings = {((0 : ℝ), (0 : ℝ))} := by
  refine Subset.antisymm (fun x ⟨i, j, s, t, hs, ht, hne⟩ => ?_) ?_
  · have h := hs.trans ht.symm
    fin_cases i <;> fin_cases j
    · exact hs ▸ kinkMap_fst_eq_zero h hne
    · exact absurd h (curve_ne_farMap _ _)
    · exact absurd h.symm (curve_ne_farMap _ _)
    · exact absurd (farMap_eq h).1 hne
  · rintro x rfl
    obtain ⟨h0, h1⟩ := kinkMap_zero_half (-1)
    refine ⟨kinkIdx, kinkIdx, 0, 1 / 2, congrArg Prod.fst h0, congrArg Prod.fst h1, fun e => ?_⟩
    rw [diagram_toFun_zero, diagram_toFun_zero, h0, h1] at e
    norm_num at e

/-- The closed disc about the crossing. -/
def disc : Set (ℝ × ℝ) := {p | p.1 ^ 2 + p.2 ^ 2 ≤ 369 / 625}

theorem isClosed_disc : IsClosed disc := isClosed_le (by fun_prop) continuous_const

theorem disc_eq : disc = Complex.equivRealProdCLM.toHomeomorph.symm ⁻¹'
    Metric.closedBall 0 √(369 / 625) := by
  ext p
  simp only [disc, mem_ofPred_eq, mem_preimage, Metric.mem_closedBall, dist_zero_right]
  rw [show (Complex.equivRealProdCLM.toHomeomorph.symm p) = (p.1 : ℂ) + p.2 * Complex.I from
    Complex.equivRealProdCLM_symm_apply p, Real.le_sqrt (norm_nonneg _) (by norm_num),
    Complex.sq_norm, Complex.normSq_add_mul_I]

theorem mem_interior_disc {p : ℝ × ℝ} : p ∈ interior disc ↔ p.1 ^ 2 + p.2 ^ 2 < 369 / 625 := by
  rw [disc_eq, ← Homeomorph.preimage_interior, interior_closedBall _ (by positivity)]
  simp only [mem_preimage, Metric.mem_ball, dist_zero_right]
  rw [show (Complex.equivRealProdCLM.toHomeomorph.symm p) = (p.1 : ℂ) + p.2 * Complex.I from
    Complex.equivRealProdCLM_symm_apply p, Real.lt_sqrt (norm_nonneg _),
    Complex.sq_norm, Complex.normSq_add_mul_I]

theorem mem_frontier_disc {p : ℝ × ℝ} : p ∈ frontier disc ↔ p.1 ^ 2 + p.2 ^ 2 = 369 / 625 := by
  rw [isClosed_disc.frontier_eq, mem_sdiff, mem_interior_disc]
  simp only [disc, mem_ofPred_eq]
  constructor
  · intro h; linarith [h.1, not_lt.1 h.2]
  · intro h; exact ⟨h.le, h.not_lt⟩

theorem isClosedDisc_disc : CurveDiagram.IsClosedDisc (ℝ × ℝ) disc := by
  set ρ := √(369 / 625 : ℝ)
  have hρ : 0 < ρ := by positivity
  let E : ℂ ≃ₜ ℝ × ℝ := (Homeomorph.smulOfNeZero ρ hρ.ne').trans
    Complex.equivRealProdCLM.toHomeomorph
  refine ⟨fun z => E z, E.isEmbedding.comp Topology.IsEmbedding.subtypeVal, ?_⟩
  ext p
  rw [disc_eq]
  simp only [mem_range, Subtype.exists, Metric.mem_closedBall, dist_zero_right, mem_preimage]
  constructor
  · rintro ⟨z, hz, rfl⟩
    simp only [E, Homeomorph.trans_apply, Homeomorph.symm_apply_apply,
      Homeomorph.smulOfNeZero_apply, norm_smul, Real.norm_eq_abs, abs_of_pos hρ]
    nlinarith [norm_nonneg z]
  · intro hp
    refine ⟨ρ⁻¹ • Complex.equivRealProdCLM.toHomeomorph.symm p, ?_, ?_⟩
    · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hρ), inv_mul_le_iff₀ hρ, mul_one]
      exact hp
    · simp only [E, Homeomorph.trans_apply, Homeomorph.smulOfNeZero_apply, smul_smul,
        mul_inv_cancel₀ hρ.ne', one_smul, Homeomorph.apply_symm_apply]

theorem curve_sq (u : ℝ) :
    (curve u).1 ^ 2 + (curve u).2 ^ 2 = sin u ^ 2 * (2 - sin u ^ 2) := by
  simp only [curve, mul_pow, cos_sq']
  ring

theorem curve_mem_disc (u : ℝ) : curve u ∈ disc ↔ sin u ^ 2 ≤ 9 / 25 := by
  show (curve u).1 ^ 2 + (curve u).2 ^ 2 ≤ 369 / 625 ↔ _
  have := sin_sq_le_one u
  rw [curve_sq]
  constructor <;> intro h <;> nlinarith

theorem curve_mem_interior (u : ℝ) : curve u ∈ interior disc ↔ sin u ^ 2 < 9 / 25 := by
  rw [mem_interior_disc, curve_sq]
  have := sin_sq_le_one u
  constructor <;> intro h <;> nlinarith

theorem far_disjoint_disc {p : ℝ × ℝ} (hp : p ∈ far) : p ∉ disc := fun h => by
  have h1 := two_lt_of_mem_far hp
  simp only [disc, mem_ofPred_eq] at h
  nlinarith [sq_nonneg p.2]

/-- A sign as a real number. -/
def pm (b : Bool) : ℝ := if b then 1 else -1

theorem pm_sq (b : Bool) : pm b ^ 2 = 1 := by cases b <;> norm_num [pm]

theorem exists_pm_mul_abs (x : ℝ) : ∃ b, x = pm b * |x| := by
  rcases le_or_gt 0 x with h | h
  · exact ⟨true, by simp [pm, abs_of_nonneg h]⟩
  · exact ⟨false, by simp [pm, abs_of_neg h]⟩

/-- The point of the kink with coordinates of signs `b`, `d` at distance `r` from the axis. -/
def point (b d : Bool) (r : ℝ) : ℝ × ℝ := (pm b * (r * √(1 - r ^ 2)), pm d * r)

theorem curve_arcsin {s : ℝ} (h1 : -1 ≤ s) (h2 : s ≤ 1) :
    curve (arcsin s) = (s * √(1 - s ^ 2), s) ∧
      curve (arcsin s + π) = (s * √(1 - s ^ 2), -s) := by
  simp [curve, sin_arcsin h1 h2, cos_arcsin, sin_add_pi, cos_add_pi]

/-- Every such point is on the kink, at an angle near `0` or near `π`. -/
theorem exists_angle_point (b d : Bool) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    ∃ s, |s| = r ∧ (point b d r = curve (arcsin s) ∨ point b d r = curve (arcsin s + π)) := by
  have hs : |pm b * r| = r := by
    rw [abs_mul, abs_of_nonneg hr0]; cases b <;> simp [pm]
  have hb := abs_le.1 (hs.le.trans hr1)
  refine ⟨pm b * r, hs, ?_⟩
  rw [(curve_arcsin hb.1 hb.2).1, (curve_arcsin hb.1 hb.2).2, mul_pow, pm_sq, one_mul]
  cases b <;> cases d <;> simp [point, pm]

theorem point_mem_range (b d : Bool) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    point b d r ∈ range curve := by
  obtain ⟨s, -, h | h⟩ := exists_angle_point b d hr0 hr1 <;> exact ⟨_, h.symm⟩

theorem exists_point (u : ℝ) : ∃ b d, curve u = point b d |sin u| := by
  obtain ⟨b, hb⟩ := exists_pm_mul_abs (sin u * cos u)
  obtain ⟨d, hd⟩ := exists_pm_mul_abs (sin u)
  refine ⟨b, d, Prod.ext ?_ hd⟩
  show sin u * cos u = pm b * (|sin u| * √(1 - |sin u| ^ 2))
  rw [sq_abs, ← abs_cos_eq_sqrt_one_sub_sin_sq, ← abs_mul]
  exact hb

theorem point_sq (b d : Bool) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    (point b d r).1 ^ 2 + (point b d r).2 ^ 2 = r ^ 2 * (2 - r ^ 2) := by
  simp only [point, mul_pow, pm_sq, one_mul, sq_sqrt (by nlinarith : (0 : ℝ) ≤ 1 - r ^ 2)]
  ring

/-- The four points where the kink meets the rim. -/
def corner (β δ : Bool) : ℝ × ℝ := (pm β * (12 / 25), pm δ * (3 / 5))

theorem point_three_fifths (β δ : Bool) : point β δ (3 / 5) = corner β δ := by
  have h : √(1 - (3 / 5 : ℝ) ^ 2) = 4 / 5 := by
    rw [show (1 : ℝ) - (3 / 5) ^ 2 = (4 / 5) ^ 2 by norm_num, sqrt_sq (by norm_num)]
  simp only [point, corner, h]
  norm_num

theorem corner_mem (β δ : Bool) : corner β δ ∈ range curve \ interior disc := by
  refine ⟨point_three_fifths β δ ▸ point_mem_range β δ (by norm_num) (by norm_num), ?_⟩
  rw [mem_interior_disc]
  cases β <;> cases δ <;> norm_num [corner, pm]

/-- A point of the kink on the rim is one of the corners. -/
theorem exists_corner {p : ℝ × ℝ} (hp : p ∈ range curve) (hK : p ∈ disc)
    (hi : p ∉ interior disc) : ∃ β δ, p = corner β δ := by
  obtain ⟨u, rfl⟩ := hp
  rw [curve_mem_disc] at hK
  rw [curve_mem_interior] at hi
  obtain ⟨b, d, h⟩ := exists_point u
  have hr : |sin u| = 3 / 5 := by nlinarith [abs_nonneg (sin u), sq_abs (sin u)]
  exact ⟨b, d, by rw [h, hr, point_three_fifths]⟩

/-- The chords of the smoothing `b`: horizontal for `0`, vertical for `1`. -/
def chord (b β : Bool) : Set (ℝ × ℝ) :=
  if b then segment ℝ (corner β false) (corner β true) else
    segment ℝ (corner false β) (corner true β)

theorem chord_bounds {b β : Bool} {p : ℝ × ℝ} (hp : p ∈ chord b β) :
    if b then p.1 = pm β * (12 / 25) ∧ p.2 ^ 2 ≤ 9 / 25 else
      p.2 = pm β * (3 / 5) ∧ p.1 ^ 2 ≤ 144 / 625 := by
  cases b <;> simp only [chord, Bool.false_eq_true, ↓reduceIte] at hp ⊢ <;>
    obtain ⟨a, a', ha, ha', haa, rfl⟩ := hp <;>
    simp only [corner, pm, Bool.false_eq_true, ↓reduceIte, Prod.smul_mk, Prod.mk_add_mk,
      smul_eq_mul] <;>
    obtain rfl : a = 1 - a' := by linarith
  all_goals exact ⟨by ring, by nlinarith⟩

theorem chord_subset_disc (b β : Bool) : chord b β ⊆ disc := fun p hp => by
  have h := chord_bounds hp
  show p.1 ^ 2 + p.2 ^ 2 ≤ 369 / 625
  cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] at h <;> rw [h.1, mul_pow, pm_sq] <;>
    linarith [h.2]

theorem corner_mem_chord (b β δ : Bool) :
    corner β δ ∈ chord b (if b then β else δ) := by
  cases b
  · cases β <;> simp [chord, left_mem_segment, right_mem_segment]
  · cases δ <;> simp [chord, left_mem_segment, right_mem_segment]

theorem chord_notMem_interior {b β : Bool} {p : ℝ × ℝ} (hp : p ∈ chord b β)
    (hi : p ∉ interior disc) : p ∈ range curve := by
  have h := chord_bounds hp
  rw [mem_interior_disc, not_lt] at hi
  cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] at h
  · rw [h.1, mul_pow, pm_sq] at hi
    obtain ⟨δ, hδ⟩ := exists_pm_mul_abs p.1
    have ha : |p.1| = 12 / 25 := by nlinarith [abs_nonneg p.1, sq_abs p.1, h.2]
    rw [show p = corner δ β from Prod.ext (by rw [hδ, ha]; rfl) h.1]
    exact (corner_mem δ β).1
  · rw [h.1, mul_pow, pm_sq] at hi
    obtain ⟨δ, hδ⟩ := exists_pm_mul_abs p.2
    have ha : |p.2| = 3 / 5 := by nlinarith [abs_nonneg p.2, sq_abs p.2, h.2]
    rw [show p = corner β δ from Prod.ext h.1 (by rw [hδ, ha]; rfl)]
    exact (corner_mem β δ).1

/-- The smoothing `b` of the diagram. -/
def res (b : Bool) : Set (ℝ × ℝ) :=
  (range curve \ interior disc) ∪ (chord b false ∪ chord b true) ∪ far

theorem chord_subset_res (b β : Bool) : chord b β ⊆ res b := fun _ hp => by
  cases β
  · exact Or.inl (Or.inr (Or.inl hp))
  · exact Or.inl (Or.inr (Or.inr hp))

theorem point_mem_res (b β δ : Bool) {r : ℝ} (h0 : 3 / 5 ≤ r) (h1 : r ≤ 1) :
    point β δ r ∈ res b := by
  refine Or.inl (Or.inl ⟨point_mem_range β δ (by linarith) h1, ?_⟩)
  rw [mem_interior_disc, point_sq β δ (by linarith) h1]
  have h9 : 9 / 25 ≤ r ^ 2 := by nlinarith
  have h2 : r ^ 2 ≤ 1 := by nlinarith
  nlinarith

theorem res_inter_disc (b : Bool) : res b ∩ disc = chord b false ∪ chord b true := by
  ext p
  refine ⟨?_, fun hp => ⟨Or.inl (Or.inr hp), hp.elim (fun h => chord_subset_disc _ _ h)
    fun h => chord_subset_disc _ _ h⟩⟩
  rintro ⟨(⟨hp, hi⟩ | hp) | hp, hK⟩
  · obtain ⟨β, δ, rfl⟩ := exists_corner hp hK hi
    have h := corner_mem_chord b β δ
    generalize (if b then β else δ) = γ at h
    cases γ
    · exact Or.inl h
    · exact Or.inr h
  · exact hp
  · exact absurd hK (far_disjoint_disc hp)

theorem res_off (b : Bool) : res b \ interior disc = diagram.image \ interior disc := by
  rw [diagram_image]
  ext p
  refine ⟨?_, ?_⟩
  · rintro ⟨(⟨hp, -⟩ | hp | hp) | hp, hi⟩
    · exact ⟨Or.inl hp, hi⟩
    · exact ⟨Or.inl (chord_notMem_interior hp hi), hi⟩
    · exact ⟨Or.inl (chord_notMem_interior hp hi), hi⟩
    · exact ⟨Or.inr hp, hi⟩
  · rintro ⟨hp | hp, hi⟩
    · exact ⟨Or.inl (Or.inl ⟨hp, hi⟩), hi⟩
    · exact ⟨Or.inr hp, hi⟩

/-- The pieces near the crossing of the picture, by the angle. -/
theorem image_inter_disc : diagram.image ∩ disc =
    curve '' Icc (π - arcsin (3 / 5)) (π + arcsin (3 / 5)) ∪
      curve '' Icc (-arcsin (3 / 5)) (arcsin (3 / 5)) := by
  have key : ∀ v ∈ Icc (-arcsin (3 / 5)) (arcsin (3 / 5)), sin v ^ 2 ≤ 9 / 25 := fun v hv => by
    have hpi := arcsin_le_pi_div_two (3 / 5)
    have h1 := sin_le_sin_of_le_of_le_pi_div_two (by linarith [hv.1] : -(π / 2) ≤ v) hpi hv.2
    have h2 := sin_le_sin_of_le_of_le_pi_div_two (by linarith : -(π / 2) ≤ -arcsin (3 / 5))
      (by linarith [hv.2] : v ≤ π / 2) hv.1
    rw [sin_arcsin (by norm_num) (by norm_num)] at h1
    rw [sin_neg, sin_arcsin (by norm_num) (by norm_num)] at h2
    nlinarith
  rw [diagram_image]
  ext p
  constructor
  · rintro ⟨⟨u, rfl⟩ | hp, hK⟩
    · obtain ⟨b, d, h⟩ := exists_point u
      rw [curve_mem_disc] at hK
      have hr : |sin u| ≤ 3 / 5 := by nlinarith [abs_nonneg (sin u), sq_abs (sin u)]
      obtain ⟨s, hs, h' | h'⟩ := exists_angle_point b d (abs_nonneg (sin u)) (abs_sin_le_one u)
      all_goals
        have hs' := abs_le.1 (hs.le.trans hr)
        have l1 : -arcsin (3 / 5) ≤ arcsin s := by
          rw [← arcsin_neg]; exact monotone_arcsin hs'.1
        have l2 : arcsin s ≤ arcsin (3 / 5) := monotone_arcsin hs'.2
      · exact Or.inr ⟨arcsin s, ⟨l1, l2⟩, (h.trans h').symm⟩
      · exact Or.inl ⟨arcsin s + π, ⟨by linarith, by linarith⟩, (h.trans h').symm⟩
    · exact absurd hK (far_disjoint_disc hp)
  · rintro (⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩) <;> refine ⟨Or.inl ⟨v, rfl⟩, ?_⟩ <;>
      rw [curve_mem_disc]
    · have := key (v - π) ⟨by linarith [hv.1], by linarith [hv.2]⟩
      rwa [sin_sub_pi, neg_sq] at this
    · exact key v hv

/-- Strictly inside the two intervals of angles the kink is inside the disc. -/
theorem curve_mem_interior_of_mem {h v : ℝ} (hh : sin h = 0)
    (hv : v ∈ Ioo (h - arcsin (3 / 5)) (h + arcsin (3 / 5))) : curve v ∈ interior disc := by
  have hpi := arcsin_le_pi_div_two (3 / 5)
  rw [curve_mem_interior]
  have hc : cos h ^ 2 = 1 := by nlinarith [sin_sq_add_cos_sq h]
  have e : sin v ^ 2 = sin (v - h) ^ 2 := by
    rw [sin_sub, hh, mul_zero, sub_zero, mul_pow, hc, mul_one]
  have h1 := sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [hv.1] : -(π / 2) ≤ v - h) hpi
    (by linarith [hv.2] : v - h < arcsin (3 / 5))
  have h2 := sin_lt_sin_of_lt_of_le_pi_div_two (by linarith : -(π / 2) ≤ -arcsin (3 / 5))
    (by linarith [hv.2] : v - h ≤ π / 2) (by linarith [hv.1])
  rw [sin_arcsin (by norm_num) (by norm_num)] at h1
  rw [sin_neg, sin_arcsin (by norm_num) (by norm_num)] at h2
  nlinarith

theorem injOn_curve {h : ℝ} (hh : sin h = 0) :
    InjOn curve (Icc (h - arcsin (3 / 5)) (h + arcsin (3 / 5))) := fun v hv w hw e => by
  have hpi := arcsin_le_pi_div_two (3 / 5)
  have e2 : sin v = sin w := congrArg Prod.snd e
  have hc : cos h ≠ 0 := fun hc => by simpa [hh, hc] using sin_sq_add_cos_sq h
  have : sin (v - h) = sin (w - h) := by rw [sin_sub, sin_sub, hh, e2]; simp
  have := injOn_sin ⟨by linarith [hv.1], by linarith [hv.2]⟩
    ⟨by linarith [hw.1], by linarith [hw.2]⟩ this
  linarith

/-- The four exits. -/
theorem curve_exits :
    curve (arcsin (3 / 5)) = corner true true ∧ curve (-arcsin (3 / 5)) = corner false false ∧
      curve (π + arcsin (3 / 5)) = corner true false ∧
        curve (π - arcsin (3 / 5)) = corner false true := by
  have hs : sin (arcsin (3 / 5)) = 3 / 5 := sin_arcsin (by norm_num) (by norm_num)
  have hc : cos (arcsin (3 / 5)) = 4 / 5 := by
    rw [cos_arcsin, show (1 : ℝ) - (3 / 5) ^ 2 = (4 / 5) ^ 2 by norm_num, sqrt_sq (by norm_num)]
  simp only [curve, corner, pm, sin_neg, cos_neg, sin_add, cos_add, sin_pi_sub, cos_pi_sub,
    sin_pi, cos_pi, hs, hc, Bool.false_eq_true, ↓reduceIte]
  norm_num

/-- The time a branch needs to leave the disc. -/
def exitTime : ℝ := arcsin (3 / 5) / (2 * π)

theorem exitTime_pos : 0 < exitTime := div_pos (arcsin_pos.2 (by norm_num)) (by positivity)

theorem two_pi_mul_exit (p : ℝ) :
    2 * π * (p - exitTime) = 2 * π * p - arcsin (3 / 5) ∧
      2 * π * (p + exitTime) = 2 * π * p + arcsin (3 / 5) := by
  rw [mul_sub, mul_add, exitTime, mul_div_cancel₀ _ (by positivity : 2 * π ≠ 0)]
  exact ⟨rfl, rfl⟩

theorem legExit {p : ℝ} (hp : sin (2 * π * p) = 0) {e : SignType} (he : e = 1 ∨ e = -1) :
    diagram.LegExit disc kinkIdx p e (curve (2 * π * p + e * arcsin (3 / 5))) := by
  refine ⟨exitTime, exitTime_pos, ?_, ?_, fun δ hδ => ?_⟩
  · show curve (2 * π * (p + e * exitTime)) = _
    rcases he with rfl | rfl <;> simp only [SignType.coe_one, SignType.coe_neg_one, one_mul,
      neg_mul, ← sub_eq_add_neg, (two_pi_mul_exit p).1, (two_pi_mul_exit p).2]
  · rw [curve_mem_interior]
    have hc : cos (2 * π * p) ^ 2 = 1 := by nlinarith [sin_sq_add_cos_sq (2 * π * p)]
    rcases he with rfl | rfl <;>
      simp only [SignType.coe_one, SignType.coe_neg_one, one_mul, neg_mul, sin_add, sin_neg,
        cos_neg, hp, zero_mul, zero_add, mul_pow, hc, neg_sq,
        sin_arcsin (by norm_num : (-1 : ℝ) ≤ 3 / 5) (by norm_num)] <;> norm_num
  · show curve (2 * π * (p + e * δ)) ∈ interior disc
    refine curve_mem_interior_of_mem hp ?_
    have h2 : 2 * π * δ < arcsin (3 / 5) := by
      have := (two_pi_mul_exit 0).2
      nlinarith [mul_lt_mul_of_pos_left hδ.2 two_pi_pos]
    have h1 : 0 < 2 * π * δ := mul_pos two_pi_pos hδ.1
    rcases he with rfl | rfl <;> simp only [SignType.coe_one, SignType.coe_neg_one, one_mul,
      neg_mul, mem_Ioo, mul_add, mul_neg] <;> constructor <;> linarith

theorem image_kink_Icc (p : ℝ) :
    (fun t => (diagram.toFun kinkIdx t).1) '' Icc (p - exitTime) (p + exitTime) =
      curve '' Icc (2 * π * p - arcsin (3 / 5)) (2 * π * p + arcsin (3 / 5)) := by
  rw [← (two_pi_mul_exit p).1, ← (two_pi_mul_exit p).2,
    ← image_mul_left_Icc two_pi_pos.le (by linarith [exitTime_pos]), image_image]
  rfl

/-- Four quadrants. -/
def quadrant (bd : Bool × Bool) : Set (ℝ × ℝ) := {p | 0 < pm bd.1 * p.1 ∧ 0 < pm bd.2 * p.2}

theorem card_punctured :
    Nat.card (ConnectedComponents
      ((diagram.image ∩ disc) \ {((0 : ℝ), (0 : ℝ))} : Set (ℝ × ℝ))) = 4 := by
  have hmem : ∀ b d, ∀ r ∈ Ioc (0 : ℝ) (3 / 5),
      point b d r ∈ ((diagram.image ∩ disc) \ {((0 : ℝ), (0 : ℝ))}) ∩ quadrant (b, d) := by
    intro b d r hr
    have hq : 0 < √(1 - r ^ 2) := sqrt_pos.2 (by nlinarith [hr.1, hr.2])
    refine ⟨⟨⟨?_, ?_⟩, fun h => ?_⟩, ?_, ?_⟩
    · rw [diagram_image]; exact Or.inl (point_mem_range b d hr.1.le (by linarith [hr.2]))
    · show (point b d r).1 ^ 2 + (point b d r).2 ^ 2 ≤ 369 / 625
      rw [point_sq b d hr.1.le (by linarith [hr.2])]
      have h9 : r ^ 2 ≤ 9 / 25 := by nlinarith [hr.1, hr.2]
      nlinarith
    · have h2 : pm d * r = 0 := congrArg Prod.snd (mem_singleton_iff.1 h)
      cases d <;> simp [pm] at h2 <;> linarith [hr.1]
    · show 0 < pm b * (pm b * (r * √(1 - r ^ 2)))
      rw [← mul_assoc, ← sq, pm_sq, one_mul]
      exact mul_pos hr.1 hq
    · show 0 < pm d * (pm d * r)
      rw [← mul_assoc, ← sq, pm_sq, one_mul]
      exact hr.1
  have hex : ∀ p ∈ (diagram.image ∩ disc) \ {((0 : ℝ), (0 : ℝ))},
      ∃ b d, ∃ r ∈ Ioc (0 : ℝ) (3 / 5), p = point b d r := by
    rintro p ⟨⟨hp, hK⟩, h0⟩
    rw [diagram_image] at hp
    rcases hp with ⟨u, rfl⟩ | hp
    · obtain ⟨b, d, h⟩ := exists_point u
      rw [curve_mem_disc] at hK
      refine ⟨b, d, |sin u|, ⟨abs_pos.2 fun h' => h0 ?_, ?_⟩, h⟩
      · simp [curve, h']
      · nlinarith [abs_nonneg (sin u), sq_abs (sin u)]
    · exact absurd hK (far_disjoint_disc hp)
  refine (components_of_open_cover quadrant (fun _ => ?_) ?_ ?_ ?_).1.trans rfl
  · exact (isOpen_lt continuous_const (continuous_const.mul continuous_fst)).inter
      (isOpen_lt continuous_const (continuous_const.mul continuous_snd))
  · rintro ⟨b, d⟩ ⟨b', d'⟩ hne
    rw [Function.onFun, Set.disjoint_left]
    rintro p ⟨h1, h2⟩ ⟨h3, h4⟩
    cases b <;> cases b' <;> cases d <;> cases d' <;>
      simp [pm] at h1 h2 h3 h4 hne <;> linarith
  · intro p hp
    obtain ⟨b, d, r, hr, rfl⟩ := hex p hp
    exact mem_iUnion.2 ⟨(b, d), (hmem b d r hr).2⟩
  · rintro ⟨b, d⟩
    have h : ((diagram.image ∩ disc) \ {((0 : ℝ), (0 : ℝ))}) ∩ quadrant (b, d) =
        point b d '' Ioc 0 (3 / 5) := by
      refine Subset.antisymm ?_ (image_subset_iff.2 fun r hr => hmem b d r hr)
      rintro p ⟨hp, hq1, hq2⟩
      obtain ⟨b', d', r, hr, rfl⟩ := hex p hp
      obtain ⟨h1, h2⟩ := (hmem b' d' r hr).2
      refine ⟨r, hr, ?_⟩
      cases b <;> cases b' <;> cases d <;> cases d' <;>
        simp [pm] at h1 h2 hq1 hq2 <;> first | rfl | linarith
    rw [h]
    exact (isConnected_Ioc (by norm_num)).image _ (by unfold point; fun_prop)

theorem ncard_rim : (diagram.image ∩ frontier disc).ncard = 4 ∧
    diagram.image ∩ frontier disc =
      range fun bd : Bool × Bool => corner bd.1 bd.2 := by
  have h : diagram.image ∩ frontier disc = range fun bd : Bool × Bool => corner bd.1 bd.2 := by
    rw [diagram_image, isClosed_disc.frontier_eq]
    ext p
    constructor
    · rintro ⟨hp | hp, hK, hi⟩
      · obtain ⟨β, δ, rfl⟩ := exists_corner hp hK hi
        exact ⟨(β, δ), rfl⟩
      · exact absurd hK (far_disjoint_disc hp)
    · rintro ⟨⟨β, δ⟩, rfl⟩
      refine ⟨Or.inl (corner_mem β δ).1, ?_, (corner_mem β δ).2⟩
      show (corner β δ).1 ^ 2 + (corner β δ).2 ^ 2 ≤ 369 / 625
      cases β <;> cases δ <;> norm_num [corner, pm]
  refine ⟨?_, h⟩
  rw [h, ncard_range_of_injective]
  · simp
  · rintro ⟨b, d⟩ ⟨b', d'⟩ e
    cases b <;> cases b' <;> cases d <;> cases d' <;> first | rfl | (norm_num [corner, pm] at e)

/-- Both smoothings are smoothings in the disc. -/
theorem isSmoothingAt (b : Bool) : diagram.IsSmoothingAt (0, 0) b disc (res b) := by
  let y : SignType → ℝ × ℝ := fun e => ((e : ℝ) * (12 / 25), -(e : ℝ) * (3 / 5))
  let z : SignType → ℝ × ℝ := fun e => if b then ((e : ℝ) * (12 / 25), (e : ℝ) * (3 / 5))
    else (-(e : ℝ) * (12 / 25), -(e : ℝ) * (3 / 5))
  obtain ⟨x1, x2, x3, x4⟩ := curve_exits
  have hπ : 2 * π * (1 / 2 : ℝ) = π := by ring
  have hγ : range (Path.segment (y 1) (z 1)) = chord b b ∧
      range (Path.segment (y (-1)) (z (-1))) = chord b (!b) := by
    rw [Path.range_segment, Path.range_segment]
    cases b <;> refine ⟨?_, ?_⟩ <;>
      simp only [chord, corner, pm, y, z, SignType.coe_one, SignType.coe_neg_one,
        Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.not_true, one_mul, neg_mul, neg_neg]
    all_goals first | rfl | exact segment_symm _ _ _
  refine ⟨isClosedDisc_disc, mem_interior_disc.2 (by norm_num), ?_, ncard_rim.1, card_punctured,
    kinkIdx, 1 / 2, kinkIdx, 0, ⟨?_, ?_, ?_⟩, y, z, fun e => Path.segment (y e) (z e), ?_, ?_, ?_,
    1 / 2 - exitTime, 1 / 2 + exitTime, 0 - exitTime, 0 + exitTime,
    ⟨by linarith [exitTime_pos], by linarith [exitTime_pos]⟩,
    ⟨by linarith [exitTime_pos], by linarith [exitTime_pos]⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [diagram_crossings]
    exact inter_eq_left.2 (singleton_subset_iff.2
      (show (0 : ℝ) ^ 2 + 0 ^ 2 ≤ 369 / 625 by norm_num))
  · exact congrArg Prod.fst (kinkMap_zero_half (-1)).2
  · exact congrArg Prod.fst (kinkMap_zero_half (-1)).1
  · rw [diagram_toFun_zero, diagram_toFun_zero, (kinkMap_zero_half (-1)).1,
      (kinkMap_zero_half (-1)).2]
    norm_num
  · intro e he
    have hsign : diagram.crossingSign kinkIdx (1 / 2) kinkIdx 0 = 1 := by
      show SignType.sign ((deriv (fun t => (kinkMap (-1) t).1) (1 / 2)).1 *
        (deriv (fun t => (kinkMap (-1) t).1) 0).2 - (deriv (fun t => (kinkMap (-1) t).1) (1 / 2)).2 *
        (deriv (fun t => (kinkMap (-1) t).1) 0).1) = 1
      rw [deriv_kinkMap_fst, deriv_kinkMap_fst, hπ]
      apply sign_pos
      simp only [mul_zero, sin_zero, cos_zero, sin_pi, cos_pi]
      nlinarith [pi_pos]
    rw [hsign]
    simp only [mem_insert_iff, mem_singleton_iff] at he
    refine ⟨?_, ?_, Path.segment_injective_of_ne ?_⟩
    · have h := legExit (p := 1 / 2) (by rw [hπ, sin_pi]) he
      rw [hπ] at h
      rcases he with rfl | rfl <;>
        simp only [SignType.coe_one, SignType.coe_neg_one, one_mul, neg_mul, ← sub_eq_add_neg,
          x3, x4] at h <;>
        simpa [y, corner, pm] using h
    · rcases he with rfl | rfl <;> cases b
      · simpa [z, corner, pm, x2] using legExit (p := 0) (by simp) (Or.inr rfl : (-1 : SignType) = 1 ∨ _)
      · simpa [z, corner, pm, x1] using legExit (p := 0) (by simp) (Or.inl rfl : (1 : SignType) = 1 ∨ _)
      · simpa [z, corner, pm, x1] using legExit (p := 0) (by simp) (Or.inl rfl : (1 : SignType) = 1 ∨ _)
      · simpa [z, corner, pm, x2] using legExit (p := 0) (by simp) (Or.inr rfl : (-1 : SignType) = 1 ∨ _)
    · rcases he with rfl | rfl <;> cases b <;> norm_num [y, z, Prod.ext_iff]
  · show Disjoint (range (Path.segment (y 1) (z 1))) (range (Path.segment (y (-1)) (z (-1))))
    rw [hγ.1, hγ.2, Set.disjoint_left]
    intro p h1 h2
    have h1' := chord_bounds h1
    have h2' := chord_bounds h2
    cases b <;> simp [pm] at h1' h2' <;> linarith [h1'.1, h2'.1]
  · show res b ∩ disc = range (Path.segment (y 1) (z 1)) ∪ range (Path.segment (y (-1)) (z (-1)))
    rw [res_inter_disc, hγ.1, hγ.2]
    cases b
    · rfl
    · exact union_comm _ _
  · rw [image_kink_Icc, image_kink_Icc, image_inter_disc, hπ, mul_zero, zero_sub, zero_add]
  · intro v hv w hw e
    have := injOn_curve (h := π) sin_pi
      (show 2 * π * v ∈ Icc _ _ from ⟨by nlinarith [hv.1, two_pi_mul_exit (1 / 2), pi_pos],
        by nlinarith [hv.2, two_pi_mul_exit (1 / 2), pi_pos]⟩)
      (show 2 * π * w ∈ Icc _ _ from ⟨by nlinarith [hw.1, two_pi_mul_exit (1 / 2), pi_pos],
        by nlinarith [hw.2, two_pi_mul_exit (1 / 2), pi_pos]⟩) e
    exact mul_left_cancel₀ (by positivity : 2 * π ≠ 0) this
  · intro v hv w hw e
    have := injOn_curve (h := 0) sin_zero
      (show 2 * π * v ∈ Icc _ _ from ⟨by nlinarith [hv.1, two_pi_mul_exit 0, pi_pos],
        by nlinarith [hv.2, two_pi_mul_exit 0, pi_pos]⟩)
      (show 2 * π * w ∈ Icc _ _ from ⟨by nlinarith [hw.1, two_pi_mul_exit 0, pi_pos],
        by nlinarith [hw.2, two_pi_mul_exit 0, pi_pos]⟩) e
    exact mul_left_cancel₀ (by positivity : 2 * π ≠ 0) this
  · exact fun t ht => curve_mem_interior_of_mem sin_pi
      ⟨by nlinarith [ht.1, two_pi_mul_exit (1 / 2), pi_pos],
        by nlinarith [ht.2, two_pi_mul_exit (1 / 2), pi_pos]⟩
  · exact fun t ht => curve_mem_interior_of_mem sin_zero
      ⟨by nlinarith [ht.1, two_pi_mul_exit 0, pi_pos],
        by nlinarith [ht.2, two_pi_mul_exit 0, pi_pos]⟩
  · rw [image_kink_Icc, image_kink_Icc, hπ, mul_zero, zero_sub, zero_add]
    refine Subset.antisymm ?_ (singleton_subset_iff.2 ⟨⟨π, ?_, ?_⟩, ⟨0, ?_, ?_⟩⟩)
    · rintro p ⟨⟨v, hv, rfl⟩, w, hw, e⟩
      have hpi := arcsin_le_pi_div_two (3 / 5)
      have hv' : 0 ≤ cos (v - π) := cos_nonneg_of_mem_Icc ⟨by linarith [hv.1], by linarith [hv.2]⟩
      have hw' : 0 ≤ cos w := cos_nonneg_of_mem_Icc ⟨by linarith [hw.1], by linarith [hw.2]⟩
      rw [cos_sub_pi] at hv'
      have e1 : sin w * cos w = sin v * cos v := congrArg Prod.fst e
      have e2 : sin w = sin v := congrArg Prod.snd e
      by_contra h0
      have hs : sin v ≠ 0 := fun h => h0 (by simp [curve, h])
      have hcv : cos w = cos v := mul_left_cancel₀ hs (by rw [← e1, e2])
      have hK := curve_mem_disc v
      have hle : sin v ^ 2 ≤ 9 / 25 := hK.1
        ((image_inter_disc ▸ Or.inl ⟨v, hv, rfl⟩ : curve v ∈ diagram.image ∩ disc)).2
      nlinarith [sin_sq_add_cos_sq v]
    · exact ⟨by linarith [arcsin_nonneg.2 (by norm_num : (0 : ℝ) ≤ 3 / 5)],
        by linarith [arcsin_nonneg.2 (by norm_num : (0 : ℝ) ≤ 3 / 5)]⟩
    · simp [curve]
    · exact ⟨by linarith [arcsin_nonneg.2 (by norm_num : (0 : ℝ) ≤ 3 / 5)],
        arcsin_nonneg.2 (by norm_num)⟩
    · simp [curve]
  · show diagram.image ∩ frontier disc = {curve (2 * π * (1 / 2 - exitTime)),
      curve (2 * π * (1 / 2 + exitTime)), curve (2 * π * (0 - exitTime)),
      curve (2 * π * (0 + exitTime))}
    rw [ncard_rim.2, (two_pi_mul_exit (1 / 2)).1, (two_pi_mul_exit (1 / 2)).2,
      (two_pi_mul_exit 0).1, (two_pi_mul_exit 0).2, hπ, mul_zero, zero_sub, zero_add, x1, x2, x3,
      x4]
    ext p
    simp only [mem_range, Prod.exists, Bool.exists_bool, mem_insert_iff, mem_singleton_iff]
    tauto

theorem point_image_preconnected (β δ : Bool) :
    IsPreconnected (point β δ '' Icc (3 / 5) 1) :=
  isPreconnected_Icc.image _ (by unfold point; fun_prop)

theorem chord_preconnected (b β : Bool) : IsPreconnected (chord b β) := by
  cases b <;> exact (convex_segment _ _).isPreconnected

theorem point_one (β β' δ : Bool) : point β δ 1 = point β' δ 1 := by simp [point]

/-- The points of a smoothing off the far circle. -/
theorem mem_res_cases {b : Bool} {p : ℝ × ℝ} (hp : p ∈ res b) :
    (∃ β δ, ∃ r ∈ Icc (3 / 5 : ℝ) 1, p = point β δ r) ∨ (∃ β, p ∈ chord b β) ∨ p ∈ far := by
  rcases hp with (⟨⟨u, rfl⟩, hi⟩ | hp | hp) | hp
  · obtain ⟨β, δ, h⟩ := exists_point u
    rw [curve_mem_interior, not_lt] at hi
    exact Or.inl ⟨β, δ, |sin u|,
      ⟨by nlinarith [abs_nonneg (sin u), sq_abs (sin u)], abs_sin_le_one u⟩, h⟩
  · exact Or.inr (Or.inl ⟨false, hp⟩)
  · exact Or.inr (Or.inl ⟨true, hp⟩)
  · exact Or.inr (Or.inr hp)

theorem point_fst_lt (β δ : Bool) {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 1) : (point β δ r).1 < 2 := by
  have hs : √(1 - r ^ 2) ≤ 1 := by rw [sqrt_le_one]; nlinarith
  have h : r * √(1 - r ^ 2) ≤ 1 := by nlinarith [sqrt_nonneg (1 - r ^ 2)]
  have h' : 0 ≤ r * √(1 - r ^ 2) := mul_nonneg h0 (sqrt_nonneg _)
  cases β <;> simp only [point, pm, Bool.false_eq_true, ↓reduceIte] <;> linarith

theorem chord_fst_lt {b β : Bool} {p : ℝ × ℝ} (hp : p ∈ chord b β) : p.1 < 2 := by
  have h := chord_subset_disc b β hp
  have h' : p.1 ^ 2 + p.2 ^ 2 ≤ 369 / 625 := h
  nlinarith [sq_nonneg p.2]

theorem isConnected_far_piece (b : Bool) :
    res b ∩ {p | 2 < p.1} = far ∧ IsConnected (res b ∩ {p | 2 < p.1}) := by
  have h : res b ∩ {p | 2 < p.1} = far := by
    refine Subset.antisymm ?_ fun p hp => ⟨Or.inr hp, by
      show 2 < p.1; linarith [two_lt_of_mem_far hp]⟩
    rintro p ⟨hp, hx : 2 < p.1⟩
    rcases mem_res_cases hp with ⟨β, δ, r, hr, rfl⟩ | ⟨β, hp⟩ | hp
    · linarith [point_fst_lt β δ (by linarith [hr.1] : 0 ≤ r) hr.2]
    · linarith [chord_fst_lt hp]
    · exact hp
  exact ⟨h, h.symm ▸ isConnected_range (by unfold farMap; fun_prop)⟩

/-- The open sets that separate the three circles of the `0`-smoothing. -/
def cut₀ : Option Bool → Set (ℝ × ℝ)
  | some β => {p | 1 / 5 < pm β * p.2 ∧ p.1 < 2}
  | none => {p | 2 < p.1}

/-- The open sets that separate the two circles of the `1`-smoothing. -/
def cut₁ : Option Unit → Set (ℝ × ℝ)
  | some _ => {p | p.1 < 2}
  | none => {p | 2 < p.1}

theorem components_false :
    Nat.card (ConnectedComponents (res false)) = 3 ∧
      ∀ p q : res false, ∀ k, ConnectedComponents.mk p = ConnectedComponents.mk q →
        (p : ℝ × ℝ) ∈ cut₀ k → (q : ℝ × ℝ) ∈ cut₀ k := by
  have hp1 : ∀ β δ, ∀ r ∈ Icc (3 / 5 : ℝ) 1, point β δ r ∈ res false ∩ cut₀ (some δ) := by
    intro β δ r hr
    refine ⟨point_mem_res _ β δ hr.1 hr.2, ?_, point_fst_lt β δ (by linarith [hr.1]) hr.2⟩
    show 1 / 5 < pm δ * (pm δ * r)
    rw [← mul_assoc, ← sq, pm_sq, one_mul]
    linarith [hr.1]
  have hp2 : ∀ β, ∀ p ∈ chord false β, p ∈ res false ∩ cut₀ (some β) := by
    intro β p hp
    refine ⟨chord_subset_res _ _ hp, ?_, chord_fst_lt hp⟩
    have h := (chord_bounds hp).1
    rw [h, ← mul_assoc, ← sq, pm_sq]
    norm_num
  refine components_of_open_cover cut₀ ?_ ?_ ?_ ?_
  · rintro (_ | β)
    · exact isOpen_lt continuous_const continuous_fst
    · exact (isOpen_lt continuous_const (continuous_const.mul continuous_snd)).inter
        (isOpen_lt continuous_fst continuous_const)
  · rintro (_ | β) (_ | β') hne <;> rw [Function.onFun, Set.disjoint_left]
    · exact absurd rfl hne
    · rintro p (h : 2 < p.1) ⟨-, h'⟩; linarith
    · rintro p ⟨-, h'⟩ (h : 2 < p.1); linarith
    · rintro p ⟨h, -⟩ ⟨h', -⟩
      cases β <;> cases β' <;> first | exact absurd rfl hne | (simp [pm] at h h'; linarith)
  · intro p hp
    rw [mem_iUnion]
    rcases mem_res_cases hp with ⟨β, δ, r, hr, rfl⟩ | ⟨β, hp⟩ | hp
    · exact ⟨some δ, (hp1 β δ r hr).2⟩
    · exact ⟨some β, (hp2 β p hp).2⟩
    · exact ⟨none, show 2 < p.1 by linarith [two_lt_of_mem_far hp]⟩
  · rintro (_ | γ)
    · exact (isConnected_far_piece false).2
    refine ⟨⟨_, hp1 true γ 1 ⟨by norm_num, le_rfl⟩⟩, isPreconnected_of_forall (point true γ 1) ?_⟩
    rintro p ⟨hp, hy, hx⟩
    rcases mem_res_cases hp with ⟨β, δ, r, hr, rfl⟩ | ⟨β, hc⟩ | hp
    · obtain rfl : δ = γ := by
        have h := (hp1 β δ r hr).2.1
        cases δ <;> cases γ <;> first | rfl | (simp [pm] at h hy; linarith)
      exact ⟨point β δ '' Icc (3 / 5) 1, image_subset_iff.2 (hp1 β δ),
        ⟨1, ⟨by norm_num, le_rfl⟩, point_one _ _ _⟩, mem_image_of_mem _ hr,
        point_image_preconnected β δ⟩
    · obtain rfl : β = γ := by
        have h := (hp2 β p hc).2.1
        cases β <;> cases γ <;> first | rfl | (simp [pm] at h hy; linarith)
      exact ⟨point true β '' Icc (3 / 5) 1 ∪ chord false β,
        union_subset (image_subset_iff.2 (hp1 true β)) (hp2 β),
        Or.inl ⟨1, ⟨by norm_num, le_rfl⟩, rfl⟩, Or.inr hc,
        (point_image_preconnected true β).union (corner true β)
          ⟨3 / 5, ⟨le_rfl, by norm_num⟩, point_three_fifths _ _⟩ (corner_mem_chord false true β)
          (chord_preconnected _ _)⟩
    · linarith [two_lt_of_mem_far hp]

theorem components_true : Nat.card (ConnectedComponents (res true)) = 2 := by
  have hp1 : ∀ β δ, ∀ r ∈ Icc (3 / 5 : ℝ) 1, point β δ r ∈ res true ∩ cut₁ (some ()) :=
    fun β δ r hr => ⟨point_mem_res _ β δ hr.1 hr.2, point_fst_lt β δ (by linarith [hr.1]) hr.2⟩
  have hp2 : ∀ β, ∀ p ∈ chord true β, p ∈ res true ∩ cut₁ (some ()) :=
    fun β p hp => ⟨chord_subset_res _ _ hp, chord_fst_lt hp⟩
  have hpath : ∀ β, IsPreconnected (point β true '' Icc (3 / 5) 1 ∪ chord true β) := fun β =>
    (point_image_preconnected β true).union (corner β true)
      ⟨3 / 5, ⟨le_rfl, by norm_num⟩, point_three_fifths _ _⟩ (corner_mem_chord true β true)
      (chord_preconnected _ _)
  refine (components_of_open_cover cut₁ ?_ ?_ ?_ ?_).1.trans rfl
  · rintro (_ | _)
    · exact isOpen_lt continuous_const continuous_fst
    · exact isOpen_lt continuous_fst continuous_const
  · rintro (_ | _) (_ | _) hne <;> rw [Function.onFun, Set.disjoint_left]
    · exact absurd rfl hne
    · rintro p (h : 2 < p.1) (h' : p.1 < 2); linarith
    · rintro p (h : p.1 < 2) (h' : 2 < p.1); linarith
    · exact absurd rfl hne
  · intro p hp
    rw [mem_iUnion]
    rcases mem_res_cases hp with ⟨β, δ, r, hr, rfl⟩ | ⟨β, hp⟩ | hp
    · exact ⟨some (), (hp1 β δ r hr).2⟩
    · exact ⟨some (), (hp2 β p hp).2⟩
    · exact ⟨none, show 2 < p.1 by linarith [two_lt_of_mem_far hp]⟩
  · rintro (_ | ⟨⟩)
    · exact (isConnected_far_piece true).2
    refine ⟨⟨_, hp1 true true 1 ⟨by norm_num, le_rfl⟩⟩,
      isPreconnected_of_forall (point true true 1) ?_⟩
    rintro p ⟨hp, hx : p.1 < 2⟩
    rcases mem_res_cases hp with ⟨β, δ, r, hr, rfl⟩ | ⟨β, hc⟩ | hp
    · cases δ
      · exact ⟨point β true '' Icc (3 / 5) 1 ∪ chord true β ∪ point β false '' Icc (3 / 5) 1,
          union_subset (union_subset (image_subset_iff.2 (hp1 β true)) (hp2 β))
            (image_subset_iff.2 (hp1 β false)),
          Or.inl (Or.inl ⟨1, ⟨by norm_num, le_rfl⟩, point_one _ _ _⟩),
          Or.inr (mem_image_of_mem _ hr),
          (hpath β).union (corner β false) (Or.inr (corner_mem_chord true β false))
            ⟨3 / 5, ⟨le_rfl, by norm_num⟩, point_three_fifths _ _⟩
            (point_image_preconnected β false)⟩
      · exact ⟨point β true '' Icc (3 / 5) 1, image_subset_iff.2 (hp1 β true),
          ⟨1, ⟨by norm_num, le_rfl⟩, point_one _ _ _⟩, mem_image_of_mem _ hr,
          point_image_preconnected β true⟩
    · exact ⟨point β true '' Icc (3 / 5) 1 ∪ chord true β,
        union_subset (image_subset_iff.2 (hp1 β true)) (hp2 β),
        Or.inl ⟨1, ⟨by norm_num, le_rfl⟩, point_one _ _ _⟩, Or.inr hc, hpath β⟩
    · linarith [two_lt_of_mem_far hp]

/-- **A merge with a choice.**  A diagram with one crossing whose `0`-smoothing in a disc about
the crossing has three circles and whose `1`-smoothing has two; both equal the picture off the
disc, and the far circle `i` of the first meets only the circle `k` of the second. -/
theorem exists_smoothings : ∃ (D : PlaneDiagram) (x₀ : D.crossingFinset) (K : Set (ℝ × ℝ))
    (C : Bool → Set (ℝ × ℝ)), Subsingleton D.crossingFinset ∧
      (∀ b, D.IsSmoothingAt x₀.1 b K (C b)) ∧
      (∀ b, C b \ interior K = D.image \ interior K) ∧
      Nat.card (ConnectedComponents (C false)) = 3 ∧
      Nat.card (ConnectedComponents (C true)) = 2 ∧
      ∃ (i : ConnectedComponents (C false)) (k : ConnectedComponents (C true)),
        ∀ (p : ℝ × ℝ) (hp : p ∈ C false) (hp' : p ∈ C true),
          ConnectedComponents.mk (⟨p, hp⟩ : C false) = i →
            ConnectedComponents.mk (⟨p, hp'⟩ : C true) = k := by
  have hfar : ∀ b, (farMap 0).1 ∈ res b := fun b => Or.inr ⟨0, rfl⟩
  refine ⟨diagram, ⟨(0, 0), (Set.Finite.mem_toFinset _).2 (by rw [diagram_crossings]; rfl)⟩,
    disc, res, ⟨fun a b => Subtype.ext ?_⟩, isSmoothingAt, res_off, components_false.1,
    components_true, ConnectedComponents.mk ⟨_, hfar false⟩,
    ConnectedComponents.mk ⟨_, hfar true⟩, fun p hp hp' h => ?_⟩
  · have ha : a.1 ∈ diagram.crossings := (Set.Finite.mem_toFinset _).1 a.2
    have hb : b.1 ∈ diagram.crossings := (Set.Finite.mem_toFinset _).1 b.2
    rw [diagram_crossings, mem_singleton_iff] at ha hb
    rw [ha, hb]
  · have hx : p ∈ res false ∩ {q | 2 < q.1} := ⟨hp, components_false.2 _ ⟨p, hp⟩ none h.symm
      (show 2 < (farMap 0).1.1 by linarith [two_lt_of_mem_far ⟨0, rfl⟩])⟩
    rw [(isConnected_far_piece false).1] at hx
    rw [ConnectedComponents.coe_eq_coe']
    have hc : IsPreconnected (Subtype.val ⁻¹' far : Set (res true)) := by
      rw [← Topology.IsInducing.subtypeVal.isPreconnected_image, Subtype.image_preimage_coe,
        Set.inter_eq_right.2 (show far ⊆ res true from subset_union_right)]
      exact (isConnected_range (by unfold farMap; fun_prop)).isPreconnected
    exact hc.subset_connectedComponent ⟨0, rfl⟩ hx

end Khovanov.KinkFarCircle
