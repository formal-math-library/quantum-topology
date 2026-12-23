/-
The value of a planar coupon with one of its two legs bent down.
-/
import Canon.Lemmas.DefectTQFT.FRS.Slicing.Straight
import Canon.Lemmas.FurtherNotions.KirbyValue.AffineCoupon
import Canon.Lemmas.FurtherNotions.KirbyValue.HookFlat

/-!
# A coupon with one leg bent down, drawn in the plane

A coupon with two upper legs is drawn in the plane of the centres.  One leg rises, turns beside the
coupon and ends at the bottom, the other one rises to the top.  Just above the coupon a level meets
the first leg twice and the second one once; after a move to the sides all three parts are vertical
there, and the drawing is cut at that level.

## Main definitions

* `FurtherNotions.KirbyValue.IsBent`: such a drawing.

## Main results

* `FurtherNotions.KirbyValue.arrow_presentedVal_of_isBent_left`: the value, when the first leg is bent
  down on the left.
* `FurtherNotions.KirbyValue.arrow_presentedVal_of_isBent_right`: the value, when the second leg is bent
  down on the right.
-/

open CategoryTheory MonoidalCategory Set Filter Topology RibbonGraphB TangleB.RibbonCat
  Autonomous Autonomous.WordCat DefectTQFT.FrobeniusNetwork
open scoped ContDiff

universe v u

noncomputable section

namespace FurtherNotions.KirbyValue

/-- The points of a compact set at a level near a given one lie where those at that level do. -/
theorem eventually_forall_of_level {K : Set ℝ} (hK : IsCompact K) {φ ψ : ℝ → ℝ}
    (hφ : Continuous φ) (hψ : Continuous ψ) {U : Set ℝ} (hU : IsOpen U) {h : ℝ}
    (H : ∀ s ∈ K, φ s = h → ψ s ∈ U) : ∀ᶠ t in 𝓝 h, ∀ s ∈ K, φ s = t → ψ s ∈ U := by
  have h1 : IsClosed (φ '' (K \ ψ ⁻¹' U)) :=
    ((hK.diff (hU.preimage hψ)).image hφ).isClosed
  filter_upwards [h1.isOpen_compl.mem_nhds (show h ∈ _ by
    rintro ⟨s, hs, rfl⟩
    exact hs.2 (H s hs.1 rfl))] with t ht s hs hst
  by_contra hU
  exact ht ⟨s, ⟨hs, hU⟩, hst⟩

/-- **A level over a coupon with one leg bent down.** The height `f` of the bent leg increases up
to the parameter `μ` and then falls below the coupon, the height `g` of the other leg increases, and
both legs start at one height, at which the falling part of the first leg lies beside both.  Then a
level slightly above meets the falling part, the rising part and the other leg in this order. -/
theorem exists_bentLevel {f g x y : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hx : Continuous x) (hy : Continuous y) {μ e : ℝ} (hμ : μ ∈ Ioo (0 : ℝ) 1)
    (hup : StrictMonoOn f (Icc 0 μ)) (hg' : StrictMonoOn g (Icc 0 1)) (hfg : f 0 = g 0)
    (h1 : f 1 < f 0) (hfall : ∀ s ∈ Icc μ 1, f s = f 0 → x s < e) (he : e < x 0)
    (hxy : x 0 < y 0) :
    ∃ t ∈ Ioo (f 0) (g 1), t < f μ ∧ ∃ u ∈ Ioo μ 1, ∃ v ∈ Ioo 0 μ, ∃ w ∈ Ioo (0 : ℝ) 1,
      f u = t ∧ f v = t ∧ g w = t ∧ x u < x v ∧ x v < y w := by
  obtain ⟨m, hm1, hm2⟩ := exists_between hxy
  have h01 : (0 : ℝ) ∈ Icc 0 μ := left_mem_Icc.2 hμ.1.le
  have hμ1 : f 0 < f μ := hup h01 (right_mem_Icc.2 hμ.1.le) hμ.1
  have hg1 : g 0 < g 1 := hg' (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one) one_pos
  have e1 := eventually_forall_of_level (K := Icc μ 1) isCompact_Icc hf hx isOpen_Iio
    (h := f 0) hfall
  have e2 := eventually_forall_of_level (K := Icc 0 μ) isCompact_Icc hf hx isOpen_Ioo
    (h := f 0) (U := Ioo e m) fun s hs h => by
      rw [hup.injOn hs h01 h]
      exact ⟨he, hm1⟩
  have e3 := eventually_forall_of_level (K := Icc 0 1) isCompact_Icc hg hy isOpen_Ioi
    (h := f 0) (U := Ioi m) fun s hs h => by
      rw [hg'.injOn hs (left_mem_Icc.2 zero_le_one) (h.trans hfg)]
      exact hm2
  have hmin : f 0 < min (f μ) (g 1) := lt_min hμ1 (hfg ▸ hg1)
  obtain ⟨t, ⟨⟨h1t, h2t, h3t⟩, ht2⟩, ht⟩ := (((e1.and (e2.and e3)).and
    (eventually_lt_nhds hmin)).filter_mono nhdsWithin_le_nhds |>.and
      (self_mem_nhdsWithin (s := Ioi (f 0)))).exists
  have ht2 := lt_min_iff.1 ht2
  obtain ⟨u, hu, hut⟩ := intermediate_value_Ioo' hμ.2.le hf.continuousOn ⟨h1.trans ht, ht2.1⟩
  obtain ⟨v, hv, hvt⟩ := intermediate_value_Ioo hμ.1.le hf.continuousOn ⟨ht, ht2.1⟩
  obtain ⟨w, hw, hwt⟩ := intermediate_value_Ioo zero_le_one hg.continuousOn
    ⟨hfg.symm.trans_lt ht, ht2.2⟩
  have h3 := h2t v (Ioo_subset_Icc_self hv) hvt
  exact ⟨t, ⟨ht, ht2.2⟩, ht2.1, u, hu, v, hv, w, hw, hut, hvt, hwt,
    (h1t u (Ioo_subset_Icc_self hu) hut).trans h3.1,
    h3.2.trans (h3t w (Ioo_subset_Icc_self hw) hwt)⟩

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {A B : Boundary C}

section Straight

variable [Preadditive C] [MonoidalPreadditive C] [BraidedCategory C] {θ : 𝟭 C ≅ 𝟭 C}
  {G : RibbonGraphB} {P : PlanarCurves G} {col : G.Colouring C}

/-- A drawing of a diagram is a redrawing of it. -/
theorem isRedrawing_of_shape (hθ : TensorCat.IsRibbon θ) (hA : A.IsCentred) (hB : B.IsCentred)
    {D : Diagram A B} {P : PlanarCurves D.graph} (hP : P.IsGood D.colouring A B)
    (hacross : ∀ c, ∃ l r : ℝ, l < r ∧ ∀ q, P.across c q = l + (r - l) * q.1)
    (hD : D.shape = P.shape D.colouring) (hpts : P.points = planarTrace D) :
    IsRedrawing hθ hA hB D P where
  isGood := hP
  across := hacross
  value E hE := by rw [Diagram.shape_injective (hE.trans hD.symm)]
  count g := by rw [hpts]

/-- **A drawing that is vertical at a level.** -/
theorem exists_straight_drawing (hθ : TensorCat.IsRibbon θ) (hA : A.IsCentred) (hB : B.IsCentred)
    (hP : P.IsGood col A B)
    (hacross : ∀ c, ∃ l r : ℝ, l < r ∧ ∀ q, P.across c q = l + (r - l) * q.1)
    (hsep : P.IsSeparated) {D : Diagram A B} (hD : D.shape = P.shape col) {t : ℝ}
    (ht : t ∈ Ioo (0 : ℝ) 1) (hhor : ∀ x ∈ P.horizontals, P.height x.1 x.2 ≠ t)
    (hspan : ∀ c, t ∉ P.span c) :
    ∃ P' : PlanarCurves G, P'.IsGood col A B ∧
      (∀ E : Diagram A B, E.shape = P'.shape col →
        E.presentedVal hθ hA hB = D.presentedVal hθ hA hB) ∧
      P'.IsStraightAt t ∧ (∀ r, P'.height r = P.height r) ∧ P'.across = P.across ∧
      (∀ c q, (P'.square c q).2 = (P.square c q).2) ∧
      ∀ r s r' s', P.height r s = P.height r' s' → (P.curve r s).1 < (P.curve r' s').1 →
        (P'.curve r s).1 < (P'.curve r' s').1 := by
  have h : IsRedrawing hθ hA hB (D.ofShape _ hD) P :=
    isRedrawing_of_shape hθ hA hB hP hacross rfl rfl
  obtain ⟨P', hP', -, h1, -, h2, S, hS, h3, -, h4, h5, -⟩ := exists_isStraightAt h hsep
    (L := {t}) (finite_singleton t) (singleton_subset_iff.2 ht)
    (fun x hx => hhor x hx) (fun c z hz => by rw [mem_singleton_iff.1 hz]; exact hspan c)
  refine ⟨P', hP'.isGood, fun E hE => (hP'.value E hE).trans (by rw [Diagram.ofShape_eq]),
    h1 t rfl, h2, h4, h5, fun r s r' s' hh hlt => ?_⟩
  have e : P.curve r s = ((P.curve r s).1, P.height r s) := rfl
  have e' : P.curve r' s' = ((P.curve r' s').1, P.height r s) := by rw [hh]; rfl
  refine (h3 r s).trans_lt (((congrArg S e).trans_lt (hS _ hlt)).trans_eq
    ((congrArg S e').symm.trans (h3 r' s').symm))

end Straight

section Bent

variable {d : Fin 2 → Bool} {P P' : PlanarCurves (crownGraph d)}
  {col : (crownGraph d).Colouring C} {i j : Fin 2} {μ : ℝ}

/-- The two legs of a coupon start at its upper base; the leg `i` rises up to the parameter `μ`
and falls then, the leg `j` rises. -/
structure IsBent (P : PlanarCurves (crownGraph d)) (i j : Fin 2) (μ : ℝ) : Prop where
  ne : i ≠ j
  mem : μ ∈ Ioo (0 : ℝ) 1
  rises : ∀ s ∈ Icc (0 : ℝ) 1, 0 < deriv (P.height j) s
  turns : ∀ s ∈ Icc (0 : ℝ) 1, s ≠ μ → 0 < (μ - s) * deriv (P.height i) s
  nondegenerate : iteratedDeriv 2 (P.height i) μ < 0

/-- The legs start at the upper base, in their order. -/
theorem exists_base (hP : P.IsGood col A B) : ∃ x : Fin 2 → ℝ, x 0 < x 1 ∧
    ∀ k, x k ∈ Ioo (0 : ℝ) 1 ∧ P.curve k 0 = P.square (0 : Fin 1) (x k, 1) := by
  obtain ⟨xs, hs, hmem, hF⟩ := hP.attached (0 : Fin 1) true
  have hl : (crownGraph d).legs (0 : Fin 1) true = [((0 : Fin 2), false), ((1 : Fin 2), false)] :=
    rfl
  rw [hl] at hF
  obtain ⟨x₀, xs₀, ⟨h0, -⟩, hF', rfl⟩ := List.forall₂_cons_left_iff.1 hF
  obtain ⟨x₁, xs₁, ⟨h1, -⟩, -, rfl⟩ := List.forall₂_cons_left_iff.1 hF'
  refine ⟨![x₀, x₁], ?_, fun k => ?_⟩
  · have := List.sortedLT_iff_pairwise.1 hs
    simp only [List.pairwise_cons] at this
    exact this.1 x₁ (by simp)
  · fin_cases k
    · exact ⟨hmem x₀ (by simp), by simpa [level] using h0⟩
    · exact ⟨hmem x₁ (by simp), by simpa [level] using h1⟩

/-- The places of the starts of the legs. -/
theorem place_zero_lt {a : Fin 1 → ℝ → ℝ} (hP : P.IsGood col A B)
    (ha : ∀ c q, P.across c q = a c q.1) : (P.curve (0 : Fin 2) 0).1 < (P.curve (1 : Fin 2) 0).1 ∧
      ∀ k : Fin 2, (P.curve k 0).1 ∈ Ioo (a 0 0) (a 0 1) := by
  obtain ⟨x, hx01, hx⟩ := exists_base hP
  have hmono : StrictMonoOn (a 0) (Icc 0 1) := strictMonoOn_of_deriv_pos (convex_Icc (0 : ℝ) 1)
    (contDiff_place hP ha (0 : Fin 1)).continuous.continuousOn
    fun x hx => deriv_place_pos hP ha (0 : Fin 1) (interior_subset hx)
  have hbase (k : Fin 2) : (P.curve k 0).1 = a 0 (x k) :=
    (congrArg Prod.fst (hx k).2).trans (ha _ _)
  refine ⟨?_, fun k => ?_⟩
  · rw [hbase, hbase]
    exact hmono (Ioo_subset_Icc_self (hx 0).1) (Ioo_subset_Icc_self (hx 1).1) hx01
  · rw [hbase]
    exact ⟨hmono (left_mem_Icc.2 zero_le_one) (Ioo_subset_Icc_self (hx k).1) (hx k).1.1,
      hmono (Ioo_subset_Icc_self (hx k).1) (right_mem_Icc.2 zero_le_one) (hx k).1.2⟩

/-- The heights of the starts of the legs. -/
theorem height_zero_mem (hP : P.IsGood col A B) (k : Fin 2) :
    P.height k 0 = P.low (0 : Fin 1) + P.high (0 : Fin 1) ∧ P.height k 0 ∈ Ioo (0 : ℝ) 1 := by
  obtain ⟨x, -, hx⟩ := exists_base hP
  have h1 := hP.square_mem (0 : Fin 1) (x k, 1) ⟨Ioo_subset_Icc_self (hx k).1, by simp⟩
  rw [← (hx k).2] at h1
  refine ⟨(congrArg Prod.snd (hx k).2).trans ?_, h1.2⟩
  simp [PlanarCurves.square]

namespace IsBent

variable (h : IsBent P i j μ)

include h

/-- A leg is the bent leg or the rising one. -/
theorem eq_or (k : Fin 2) : k = i ∨ k = j := by
  have := h.ne
  omega

/-- A drawing whose legs have the same heights is bent in the same way. -/
theorem of_height_eq (hh : ∀ k : Fin 2, P'.height k = P.height k) : IsBent P' i j μ :=
  ⟨h.ne, h.mem, by rw [hh]; exact h.rises, by rw [hh]; exact h.turns,
    by rw [hh]; exact h.nondegenerate⟩

/-- The only horizontal point is the turn. -/
theorem eq_of_deriv_eq_zero {k : Fin 2} {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (h0 : deriv (P.height k) s = 0) : k = i ∧ s = μ := by
  obtain rfl | rfl := h.eq_or k
  · refine ⟨rfl, by_contra fun hne => ?_⟩
    have := h.turns s hs hne
    rw [h0, mul_zero] at this
    exact this.false
  · exact absurd h0 (h.rises s hs).ne'

variable (hP : P.IsGood col A B)

include hP

/-- The bent leg rises up to its turn. -/
theorem strictMonoOn_left : StrictMonoOn (P.height i) (Icc 0 μ) :=
  strictMonoOn_of_deriv_pos (convex_Icc _ _) (hP.contDiff_height i).continuous.continuousOn
    fun s hs => by
      rw [interior_Icc] at hs
      exact pos_of_mul_pos_right (h.turns s ⟨hs.1.le, hs.2.le.trans h.mem.2.le⟩ hs.2.ne)
        (sub_pos.2 hs.2).le

/-- The bent leg falls after its turn. -/
theorem strictAntiOn_right : StrictAntiOn (P.height i) (Icc μ 1) :=
  strictAntiOn_of_deriv_neg (convex_Icc _ _) (hP.contDiff_height i).continuous.continuousOn
    fun s hs => by
      rw [interior_Icc] at hs
      exact neg_of_mul_pos_right (h.turns s ⟨h.mem.1.le.trans hs.1.le, hs.2.le⟩ hs.1.ne')
        (sub_neg.2 hs.1).le

/-- The other leg rises all the way. -/
theorem strictMonoOn : StrictMonoOn (P.height j) (Icc 0 1) :=
  strictMonoOn_of_deriv_pos (convex_Icc _ _) (hP.contDiff_height j).continuous.continuousOn
    fun s hs => h.rises s (interior_subset hs)

/-- The turn lies in the open square. -/
theorem height_turn_lt_one : P.height i μ < 1 :=
  (hP.mem i μ (Ioo_subset_Icc_self h.mem) fun e _ he => by
    cases e <;> simp only [level, if_true, if_false, Bool.false_eq_true] at he <;>
      linarith [h.mem.1, h.mem.2]).2.2

/-- The leg `i` ends at the bottom, the leg `j` at the top. -/
theorem height_one : P.height i 1 = 0 ∧ P.height j 1 = 1 := by
  have hend (k : Fin 2) : ∃ top, P.height k 1 = level top := by
    obtain ⟨top, a, -, -, -, h1, -⟩ := hP.free (k, true) ((crownGraph_isFree_iff d _).2 rfl)
    exact ⟨top, congrArg Prod.snd h1⟩
  constructor
  · obtain ⟨top, ht⟩ := hend i
    cases top
    · exact ht
    · have h1 := h.strictAntiOn_right hP (left_mem_Icc.2 h.mem.2.le) (right_mem_Icc.2 h.mem.2.le)
        h.mem.2
      have h3 : P.height i 1 = 1 := ht
      exact absurd (h3 ▸ h1) (h.height_turn_lt_one hP).le.not_gt
  · obtain ⟨top, ht⟩ := hend j
    cases top
    · have h1 := h.strictMonoOn hP (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one)
        one_pos
      have h3 : P.height j 1 = 0 := ht
      exact absurd (h3 ▸ h1) (height_zero_mem hP j).2.1.le.not_gt
    · exact ht

/-- The words of the two ends. -/
theorem colWord_eq (hA : A.IsCentred) (hB : B.IsCentred) :
    A.colWord = [(col.ribbon i, !d i)] ∧ B.colWord = [(col.ribbon j, d j)] := by
  obtain ⟨e0, e1⟩ := h.height_one hP
  have key (top : Bool) (k : Fin 2) (hk : ∀ k', P.height k' 1 = level top ↔ k' = k)
      (hc : (if top then B else A).IsCentred) : (if top then B else A).colWord =
        [(col.ribbon k, (crownGraph d).upward (k, true) top)] := by
    obtain ⟨top', a, ha, h1, h2, h3, -⟩ := hP.free (k, true) ((crownGraph_isFree_iff d _).2 rfl)
    obtain rfl : top' = top := by
      have h4 : level top' = level top := (congrArg Prod.snd h3).symm.trans ((hk k).2 rfl)
      cases top <;> cases top' <;> simp [level] at h4 ⊢
    have hpts : (if top' then B else A).pts = {a} := by
      refine Set.eq_singleton_iff_unique_mem.2 ⟨ha, fun a' ha' => ?_⟩
      obtain ⟨⟨k', e⟩, hb, hpt⟩ := hP.covered top' a' ha'
      obtain rfl : e = true := (crownGraph_isFree_iff d _).1 hb
      obtain rfl := (hk k').1 (congrArg Prod.snd hpt)
      exact Boundary.position_injective _ a' ha' a ha (Prod.ext
        ((hc a' ha').1.trans (hc a ha).1.symm) (congrArg Prod.fst (hpt.symm.trans h3)))
    rw [Boundary.colWord, Boundary.pointList_of_pts_eq_singleton hpts, ← h2]
    simp [h1]
  have hi (k' : Fin 2) : P.height k' 1 = level false ↔ k' = i := by
    obtain rfl | rfl := h.eq_or k'
    · simpa [level] using e0
    · simp [level, e1, h.ne.symm]
  have hj (k' : Fin 2) : P.height k' 1 = level true ↔ k' = j := by
    obtain rfl | rfl := h.eq_or k'
    · simp [level, e0, h.ne]
    · simpa [level] using e1
  refine ⟨(key false i hi hA).trans ?_, (key true j hj hB).trans ?_⟩
  · cases hd : d i <;> simp [RibbonGraphB.upward, crownGraph, hd]
  · cases hd : d j <;> simp [RibbonGraphB.upward, crownGraph, hd]

/-- A bent drawing is in general position: its turn is nondegenerate and lies above the coupon. -/
theorem isSeparated : P.IsSeparated := by
  have hz : ∀ x ∈ P.horizontals, x = (i, μ) := fun x hx =>
    Prod.ext (h.eq_of_deriv_eq_zero hx.1 hx.2).1 (h.eq_of_deriv_eq_zero hx.1 hx.2).2
  have hup := h.strictMonoOn_left hP (left_mem_Icc.2 h.mem.1.le) (right_mem_Icc.2 h.mem.1.le)
    h.mem.1
  refine ⟨fun x hx => ?_, fun x hx y hy _ => (hz x hx).trans (hz y hy).symm, fun x hx c hc => ?_,
    fun c c' hne => absurd (Subsingleton.elim (α := Fin 1) c c') hne⟩
  · obtain rfl := hz x hx
    have := h.nondegenerate
    rw [iteratedDeriv_succ, iteratedDeriv_one] at this
    exact this.ne
  · obtain rfl := hz x hx
    obtain rfl : c = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    exact hc.2.not_gt ((height_zero_mem hP i).1 ▸ hup)

end IsBent

end Bent

section Directed

variable {d : Fin 2 → Bool} {P : PlanarCurves (crownGraph d)}
  {col : (crownGraph d).Colouring C} {i j : Fin 2} {μ t : ℝ} {E : Diagram A B}

/-- The diagram of a drawing, with all its ribbons run in their directions. -/
def directed (E : Diagram A B) (hE : E.shape = P.shape col) : Diagram A B :=
  (E.ofShape _ hE).relabel (Diagram.directedRelabelling _)

/-- The diagram lies flat in the plane of the centres. -/
theorem isFlat_directed (hE : E.shape = P.shape col) : (directed E hE).IsFlat where
  strand_fst _ _ := rfl
  framing _ _ := rfl
  dir _ := rfl
  annular _ := rfl
  plaque_fst _ _ _ := rfl

/-- The rate at which a ribbon changes its height, when it is run in its direction. -/
theorem deriv_strand_directed (hP : P.IsGood col A B) (hE : E.shape = P.shape col) (k : Fin 2)
    (s : ℝ) : (deriv ((directed E hE).strand k) s).2.2 =
      outward (d k) * deriv (P.height k) (flipParam (!d k) s) := by
  have h1 : deriv ((directed E hE).strand k) s = outward (!!d k) •
      deriv (fun s => ((1 / 2 : ℝ), P.curve k s)) (flipParam (!d k) s) :=
    deriv_comp_flipParam (fun s => ((1 / 2 : ℝ), P.curve k s)) (!d k) s
  have h2 : deriv (P.height k) (flipParam (!d k) s) = (deriv (P.curve k) (flipParam (!d k) s)).2 :=
    hP.deriv_height k _
  have h3 : deriv (fun s => ((1 / 2 : ℝ), P.curve k s)) (flipParam (!d k) s) =
      (0, deriv (P.curve k) (flipParam (!d k) s)) := PlanarCurves.deriv_inPlane (hP.contDiff k) _
  rw [h1, h2, h3, Bool.not_not]
  rfl

/-- The value does not depend on the directions in which the ribbons are run. -/
theorem presentedVal_directed [Preadditive C] [MonoidalPreadditive C] [BraidedCategory C]
    {θ : 𝟭 C ≅ 𝟭 C} (hθ : TensorCat.IsRibbon θ) (hA : A.IsCentred) (hB : B.IsCentred)
    (hE : E.shape = P.shape col) :
    (directed E hE).presentedVal hθ hA hB = E.presentedVal hθ hA hB := by
  rw [directed, Diagram.presentedVal_eq_of_figure_eq hθ hA hB (Diagram.figure_relabel _),
    Diagram.ofShape_eq]

/-- The second derivative of a function run the other way. -/
theorem iteratedDeriv_two_comp_flipParam (γ : ℝ → ℝ) (f : Bool) (s : ℝ) :
    iteratedDeriv 2 (fun s => γ (flipParam f s)) s = iteratedDeriv 2 γ (flipParam f s) := by
  have h1 : deriv (fun s => γ (flipParam f s)) = fun s => outward (!f) • deriv γ (flipParam f s) :=
    funext (deriv_comp_flipParam γ f)
  rw [iteratedDeriv_succ, iteratedDeriv_one, iteratedDeriv_succ, iteratedDeriv_one, h1,
    deriv_fun_const_smul_field, deriv_comp_flipParam (deriv γ) f s]
  cases f <;> simp [outward]

section Level

variable (hP : P.IsGood col A B) (hE : E.shape = P.shape col) (h : IsBent P i j μ)

include hP h

/-- Up to a level below the turn no ribbon has a horizontal point. -/
theorem deriv_strand_flat_ne_zero (hμ : t < P.height i μ) (r : Fin 2) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (hst : ((directed E hE).strand r s).2.2 ≤ t) :
    (deriv ((directed E hE).strand r) s).2.2 ≠ 0 := by
  rw [deriv_strand_directed hP hE]
  refine mul_ne_zero (by cases d r <;> simp [outward]) fun h0 => ?_
  obtain ⟨rfl, e⟩ := h.eq_of_deriv_eq_zero (flipParam_mem_Icc hs) h0
  exact hst.not_gt (hμ.trans_eq (congrArg (P.height r) e.symm))

/-- Above a level that lies below the turn, the turn is the only horizontal point of the ribbons. -/
theorem hasOneHorizontalBetween_directed (hμ : t < P.height i μ) :
    HasOneHorizontalBetween (directed E hE) t 1 := by
  have key (r : Fin 2) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
      (h0 : (deriv ((directed E hE).strand r) s).2.2 = 0) : r = i ∧ flipParam (!d r) s = μ := by
    rw [deriv_strand_directed hP hE] at h0
    exact h.eq_of_deriv_eq_zero (flipParam_mem_Icc hs) ((mul_eq_zero.1 h0).resolve_left
      (by cases d r <;> simp [outward]))
  intro r s hs _ h0
  obtain ⟨e1, e2⟩ := key r hs h0
  have e3 : ((directed E hE).strand r s).2.2 = P.height i μ := by
    show P.height r (flipParam (!d r) s) = _
    rw [e2, e1]
  refine ⟨e3 ▸ ⟨hμ, h.height_turn_lt_one hP⟩, ?_, fun r' s' hs' _ h0' => ?_⟩
  · have e4 := iteratedDeriv_two_comp_flipParam (P.height r) (!d r) s
    rw [e2, e1] at e4
    rw [e1]
    exact e4.trans_ne h.nondegenerate.ne
  · obtain ⟨e1', e2'⟩ := key r' hs' h0'
    obtain rfl : r' = r := e1'.trans e1.symm
    refine ⟨rfl, ?_⟩
    rw [← flipParam_flipParam (!d r') s', e2', ← e2, flipParam_flipParam]

omit h

/-- The coupon lies below every level above its upper base. -/
theorem plaque_flat_mem (ht : P.low (0 : Fin 1) + P.high (0 : Fin 1) < t) (c : Fin 1) {q : ℝ × ℝ}
    (hq : q ∈ unitSquare) : ((directed E hE).plaque c q).2.2 ∈ Ioo 0 t := by
  obtain rfl : c = 0 := Subsingleton.elim _ _
  have h1 : P.high (0 : Fin 1) * q.2 ≤ P.high (0 : Fin 1) :=
    mul_le_of_le_one_right (hP.high_pos (0 : Fin 1)).le hq.2.2
  have h2 : (P.square (0 : Fin 1) q).2 = P.low (0 : Fin 1) + P.high (0 : Fin 1) * q.2 := rfl
  exact ⟨(hP.square_mem (0 : Fin 1) q hq).2.1, (by linarith : (P.square (0 : Fin 1) q).2 < t)⟩

/-- **The crossings of a level**, with all ribbons run in their directions. -/
theorem isCrossingList_directed (hst : P.IsStraightAt t)
    (ht : P.low (0 : Fin 1) + P.high (0 : Fin 1) < t) {ys : List (Fin 2 × ℝ)}
    (hys : ∀ p ∈ ys, p.2 ∈ Icc (0 : ℝ) 1 ∧ P.height p.1 p.2 = t)
    (hall : ∀ k : Fin 2, ∀ s ∈ Icc (0 : ℝ) 1, P.height k s = t → (k, s) ∈ ys)
    (hsort : ys.Pairwise fun p p' => (P.curve p.1 p.2).1 < (P.curve p'.1 p'.2).1) :
    (directed E hE).IsCrossingList t (ys.map fun p => (p.1, flipParam (!d p.1) p.2)) where
  mem x hx := by
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx
    obtain ⟨h1, h2⟩ := hys p hp
    obtain ⟨h3, h4⟩ := hst.2 p.1 p.2 h1 h2
    have e := flipParam_flipParam (!d p.1) p.2
    refine ⟨flipParam_mem_Icc h1, (congrArg (P.height p.1) e).trans h2, ?_, ?_⟩
    · rw [deriv_strand_directed hP hE, e]
      exact mul_ne_zero (by cases d p.1 <;> simp [outward]) h3
    · have h5 := (contDiff_flipParam (!d p.1)).continuous.continuousWithinAt
        (s := Icc 0 1) (x := flipParam (!d p.1) p.2) |>.tendsto_nhdsWithin
          fun s hs => flipParam_mem_Icc (f := !d p.1) hs
      rw [e] at h5
      filter_upwards [h5.eventually h4] with s hs
      exact hs.trans (congrArg (fun u => (P.curve p.1 u).1) e.symm)
  complete r s hs e := List.mem_map.2
    ⟨(r, flipParam (!d r) s), hall r _ (flipParam_mem_Icc hs) e, by simp⟩
  sorted := List.pairwise_map.2 (hsort.imp fun {p p'} hpp => by
    have e := congrArg (fun u => (P.curve p.1 u).1) (flipParam_flipParam (!d p.1) p.2)
    have e' := congrArg (fun u => (P.curve p'.1 u).1) (flipParam_flipParam (!d p'.1) p'.2)
    exact e.trans_lt (hpp.trans_eq e'.symm))
  avoid c q hq := (plaque_flat_mem hP hE ht c hq).2.ne

/-- Where the leg `k` of the drawing rises, its ribbon rises if `d k` is true and falls
otherwise. -/
theorem crossEnd_flat_of_pos (k : Fin 2) {s : ℝ} (hs : 0 < deriv (P.height k) s) :
    (directed E hE).crossEnd (k, flipParam (!d k) s) = (col.ribbon k, d k) := by
  refine Prod.ext rfl ?_
  show decide (0 < (deriv ((directed E hE).strand k) (flipParam (!d k) s)).2.2) = d k
  rw [deriv_strand_directed hP hE, flipParam_flipParam]
  cases hd : d k <;> simp [outward, hs, hs.le]

/-- Where the leg `k` of the drawing falls, its ribbon falls if `d k` is true and rises
otherwise. -/
theorem crossEnd_flat_of_neg (k : Fin 2) {s : ℝ} (hs : deriv (P.height k) s < 0) :
    (directed E hE).crossEnd (k, flipParam (!d k) s) = (col.ribbon k, !d k) := by
  refine Prod.ext rfl ?_
  show decide (0 < (deriv ((directed E hE).strand k) (flipParam (!d k) s)).2.2) = !d k
  rw [deriv_strand_directed hP hE, flipParam_flipParam]
  cases hd : d k <;> simp [outward, hs, hs.le]

end Level

end Directed

section Value

variable [Preadditive C] [MonoidalPreadditive C] [BraidedCategory C] {θ : 𝟭 C ≅ 𝟭 C}
  {d : Fin 2 → Bool} {P : PlanarCurves (crownGraph d)} {col : (crownGraph d).Colouring C}
  {i j : Fin 2} {μ t : ℝ} {a : Fin 1 → ℝ → ℝ} {D : Diagram A B}

/-- **A bent drawing that is vertical at a level** between the coupon and the turn. -/
theorem IsBent.exists_straight (hθ : TensorCat.IsRibbon θ) (hA : A.IsCentred) (hB : B.IsCentred)
    (hP : P.IsGood col A B) (ha : ∀ c q, P.across c q = a c q.1) (hD : D.shape = P.shape col)
    (h : IsBent P i j μ) (ht : P.height i 0 < t) (htμ : t < P.height i μ) :
    ∃ (P' : PlanarCurves (crownGraph d)) (E : Diagram A B) (hE : E.shape = P'.shape col),
      P'.IsGood col A B ∧ P'.IsStraightAt t ∧ (∀ k : Fin 2, P'.height k = P.height k) ∧
      (directed E hE).presentedVal hθ hA hB = D.presentedVal hθ hA hB ∧
      (∃ l r lo hi : ℝ, l < r ∧ lo < hi ∧ ∀ q ∈ unitSquare,
        (directed E hE).plaque (0 : Fin 1) q = (1 / 2, l + (r - l) * q.1, lo + (hi - lo) * q.2)) ∧
      ∀ (k : Fin 2) s (k' : Fin 2) s', P.height k s = P.height k' s' →
        (P.curve k s).1 < (P.curve k' s').1 → (P'.curve k s).1 < (P'.curve k' s').1 := by
  obtain ⟨D₁, hD₁, hP₁, hlt, hval⟩ := exists_affine hP ha hθ hA hB hD
  have h₁ := h.of_height_eq (P' := withAcross P fun c x => a c 0 + (a c 1 - a c 0) * x)
    fun _ => rfl
  obtain ⟨P', hP', hE', hst, hhe, hac, -, hord⟩ := exists_straight_drawing hθ hA hB hP₁
    (fun c => ⟨a c 0, a c 1, hlt c, fun q => rfl⟩) (h₁.isSeparated hP₁) hD₁ (t := t)
    ⟨(height_zero_mem hP i).2.1.trans ht, htμ.trans (h.height_turn_lt_one hP)⟩
    (fun x hx => by
      obtain ⟨e1, e2⟩ := h₁.eq_of_deriv_eq_zero hx.1 hx.2
      obtain rfl : x = (i, μ) := Prod.ext e1 e2
      exact htμ.ne')
    (fun c hc => by
      obtain rfl : c = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
      exact hc.2.not_gt (((height_zero_mem hP₁ i).1).symm.trans_lt ht))
  obtain ⟨E, hE⟩ := hP'.exists_diagram hA hB
  refine ⟨P', E, hE, hP', hst, hhe,
    (presentedVal_directed hθ hA hB hE).trans ((hE' E hE).trans hval),
    ⟨a 0 0, a 0 1, P'.low (0 : Fin 1), P'.low (0 : Fin 1) + P'.high (0 : Fin 1), hlt (0 : Fin 1),
      lt_add_of_pos_right _ (hP'.high_pos (0 : Fin 1)), fun q _ => ?_⟩, hord⟩
  have e : P'.across (0 : Fin 1) q = a 0 0 + (a 0 1 - a 0 0) * q.1 := by
    rw [hac]
    rfl
  rw [← e, add_sub_cancel_left]
  rfl

/-- The crossings of a bent drawing with a level: the falling part, the rising part and the
rising leg. -/
structure IsBentLevel (P : PlanarCurves (crownGraph d)) (i j : Fin 2) (μ t u v w : ℝ) : Prop where
  lt : P.height i 0 < t
  lt_turn : t < P.height i μ
  fall : u ∈ Ioo μ 1
  rise : v ∈ Ioo 0 μ
  leg : w ∈ Ioo (0 : ℝ) 1
  height_fall : P.height i u = t
  height_rise : P.height i v = t
  height_leg : P.height j w = t

/-- **A bent drawing as a flat diagram** with the crossings of a level. -/
theorem IsBentLevel.exists_flat {u v w : ℝ} (hl : IsBentLevel P i j μ t u v w)
    (hθ : TensorCat.IsRibbon θ) (hA : A.IsCentred) (hB : B.IsCentred)
    (hP : P.IsGood col A B) (ha : ∀ c q, P.across c q = a c q.1) (hD : D.shape = P.shape col)
    (h : IsBent P i j μ) {ys : List (Fin 2 × ℝ)} (hys : ys.Perm [(i, u), (i, v), (j, w)])
    (hsort : ys.Pairwise fun p p' => (P.curve p.1 p.2).1 < (P.curve p'.1 p'.2).1) :
    ∃ (P' : PlanarCurves (crownGraph d)) (E : Diagram A B) (hE : E.shape = P'.shape col),
      (directed E hE).presentedVal hθ hA hB = D.presentedVal hθ hA hB ∧
      (∃ l r lo hi : ℝ, l < r ∧ lo < hi ∧ ∀ q ∈ unitSquare,
        (directed E hE).plaque (0 : Fin 1) q = (1 / 2, l + (r - l) * q.1, lo + (hi - lo) * q.2)) ∧
      (∀ q ∈ unitSquare, ((directed E hE).plaque (0 : Fin 1) q).2.2 ∈ Ioo 0 t) ∧
      (directed E hE).IsCrossingList t (ys.map fun p => (p.1, flipParam (!d p.1) p.2)) ∧
      (∀ r, ∀ s ∈ Icc (0 : ℝ) 1, ((directed E hE).strand r s).2.2 ≤ t →
        (deriv ((directed E hE).strand r) s).2.2 ≠ 0) ∧
      HasOneHorizontalBetween (directed E hE) t 1 ∧
      (directed E hE).crossEnd (i, flipParam (!d i) u) = (col.ribbon i, !d i) ∧
      (directed E hE).crossEnd (i, flipParam (!d i) v) = (col.ribbon i, d i) ∧
      (directed E hE).crossEnd (j, flipParam (!d j) w) = (col.ribbon j, d j) := by
  obtain ⟨P', E, hE, hP', hst, hhe, hval, hrect, hord⟩ := h.exists_straight hθ hA hB hP ha hD
    hl.lt hl.lt_turn
  have h' := h.of_height_eq hhe
  have hu1 : u ∈ Icc (0 : ℝ) 1 := ⟨h.mem.1.le.trans hl.fall.1.le, hl.fall.2.le⟩
  have hv1 : v ∈ Icc (0 : ℝ) 1 := ⟨hl.rise.1.le, hl.rise.2.le.trans h.mem.2.le⟩
  have hw1 : w ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hl.leg
  have htop : P'.low (0 : Fin 1) + P'.high (0 : Fin 1) < t := by
    rw [← (height_zero_mem hP' i).1, hhe]
    exact hl.lt
  have hμ' : t < P'.height i μ := by rw [hhe]; exact hl.lt_turn
  have hht : ∀ p ∈ ys, p.2 ∈ Icc (0 : ℝ) 1 ∧ P.height p.1 p.2 = t := fun p hp => by
    have hp := hys.subset hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl
    exacts [⟨hu1, hl.height_fall⟩, ⟨hv1, hl.height_rise⟩, ⟨hw1, hl.height_leg⟩]
  refine ⟨P', E, hE, hval, hrect, fun q hq => plaque_flat_mem hP' hE htop 0 hq,
    isCrossingList_directed hP' hE hst htop (fun p hp => ⟨(hht p hp).1, by
      rw [hhe]; exact (hht p hp).2⟩) (fun k s hs e => hys.mem_iff.2 ?_)
      (hsort.imp_of_mem fun {p p'} hp hp' hpp =>
        hord p.1 p.2 p'.1 p'.2 ((hht p hp).2.trans (hht p' hp').2.symm) hpp),
    fun r s hs hst => deriv_strand_flat_ne_zero hP' hE h' hμ' r hs hst,
    hasOneHorizontalBetween_directed hP' hE h' hμ',
    crossEnd_flat_of_neg hP' hE i (neg_of_mul_pos_right (h'.turns u hu1 hl.fall.1.ne')
      (sub_neg.2 hl.fall.1).le),
    crossEnd_flat_of_pos hP' hE i (pos_of_mul_pos_right (h'.turns v hv1 hl.rise.2.ne)
      (sub_pos.2 hl.rise.2).le),
    crossEnd_flat_of_pos hP' hE j (h'.rises w hw1)⟩
  rw [hhe] at e
  obtain rfl | rfl := h.eq_or k
  · rcases le_total s μ with hsμ | hsμ
    · rw [(h.strictMonoOn_left hP).injOn ⟨hs.1, hsμ⟩ ⟨hl.rise.1.le, hl.rise.2.le⟩
        (e.trans hl.height_rise.symm)]
      simp
    · rw [(h.strictAntiOn_right hP).injOn ⟨hsμ, hs.2⟩ ⟨hl.fall.1.le, hl.fall.2.le⟩
        (e.trans hl.height_fall.symm)]
      simp
  · rw [(h.strictMonoOn hP).injOn hs hw1 (e.trans hl.height_leg.symm)]
    simp

/-- **The value of a coupon whose first leg is bent down on the left.** -/
theorem arrow_presentedVal_of_isBent_left (hθ : TensorCat.IsRibbon θ) (hA : A.IsCentred)
    (hB : B.IsCentred) (hP : P.IsGood col A B) (ha : ∀ c q, P.across c q = a c q.1)
    (hD : D.shape = P.shape col) (h : IsBent P 0 1 μ)
    (hfall : ∀ s ∈ Icc μ 1, P.height (0 : Fin 2) s = P.low (0 : Fin 1) + P.high (0 : Fin 1) →
      (P.curve (0 : Fin 2) s).1 < a 0 0)
    {X Y : C} (hX : col.ribbon (0 : Fin 2) = X) (hY : col.ribbon (1 : Fin 2) = Y)
    (g : 𝟙_ C ⟶ signedObj (X, d 0) ⊗ signedObj (Y, d 1))
    (hg : Arrow.mk g = Arrow.mk (col.coupon (0 : Fin 1))) :
    Arrow.mk (D.presentedVal hθ hA hB) =
      Arrow.mk ((ρ_ (signedObj (X, !d 0))).inv ≫ signedObj (X, !d 0) ◁ g ≫ (α_ _ _ _).inv ≫
        ((valuation θ X).pairing (d 0)).evaluation' ▷ signedObj (Y, d 1) ≫ (λ_ _).hom) := by
  subst hX hY
  obtain ⟨h01, hbase⟩ := place_zero_lt hP ha
  obtain ⟨t, ht, htμ, u, hu, v, hv, w, hw, hut, hvt, hwt, huv, hvw⟩ := exists_bentLevel
    (hP.contDiff_height (0 : Fin 2)).continuous (hP.contDiff_height (1 : Fin 2)).continuous
    (x := fun s => (P.curve (0 : Fin 2) s).1) (y := fun s => (P.curve (1 : Fin 2) s).1)
    (hP.contDiff (0 : Fin 2)).continuous.fst (hP.contDiff (1 : Fin 2)).continuous.fst
    h.mem (h.strictMonoOn_left hP) (h.strictMonoOn hP)
    ((height_zero_mem hP 0).1.trans (height_zero_mem hP 1).1.symm)
    ((h.height_one hP).1.trans_lt (height_zero_mem hP 0).2.1)
    (fun s hs e => hfall s hs (e.trans (height_zero_mem hP 0).1)) (hbase 0).1 h01
  obtain ⟨eA, eB⟩ := h.colWord_eq hP hA hB
  obtain ⟨P', E, hE, hval, hrect, hlow, hxs, hmono, hone, eu, ev, ew⟩ :=
    IsBentLevel.exists_flat ⟨ht.1, htμ, hu, hv, hw, hut, hvt, hwt⟩ hθ hA hB hP ha hD h
      (.refl _) (by simpa using ⟨⟨huv, huv.trans hvw⟩, hvw⟩)
  rw [← hval]
  exact arrow_presentedVal_hook_left hθ (isFlat_directed hE) hA hB (c₀ := (0 : Fin 1))
    (fun c => Subsingleton.elim (α := Fin 1) c 0) hrect (b := ((0 : Fin 2), xor false !(d 0)))
    (b' := ((1 : Fin 2), xor false !(d 1))) rfl rfl (zero_ne_one (α := Fin 2))
    ⟨(height_zero_mem hP 0).2.1.trans ht.1, htμ.trans (h.height_turn_lt_one hP)⟩ hlow hxs hmono
    hone eu ev ew eA eB g
    (hg.trans ((Diagram.directedRelabelling (E.ofShape _ hE)).colour_coupon (0 : Fin 1)).symm)

/-- **The value of a coupon whose second leg is bent down on the right.** -/
theorem arrow_presentedVal_of_isBent_right (hθ : TensorCat.IsRibbon θ) (hA : A.IsCentred)
    (hB : B.IsCentred) (hP : P.IsGood col A B) (ha : ∀ c q, P.across c q = a c q.1)
    (hD : D.shape = P.shape col) (h : IsBent P 1 0 μ)
    (hfall : ∀ s ∈ Icc μ 1, P.height (1 : Fin 2) s = P.low (0 : Fin 1) + P.high (0 : Fin 1) →
      a 0 1 < (P.curve (1 : Fin 2) s).1)
    {X Y : C} (hX : col.ribbon (1 : Fin 2) = X) (hY : col.ribbon (0 : Fin 2) = Y)
    (g : 𝟙_ C ⟶ signedObj (Y, d 0) ⊗ signedObj (X, !!d 1))
    (hg : Arrow.mk g = Arrow.mk (col.coupon (0 : Fin 1))) :
    Arrow.mk (D.presentedVal hθ hA hB) =
      Arrow.mk ((λ_ (signedObj (X, !d 1))).inv ≫ g ▷ signedObj (X, !d 1) ≫ (α_ _ _ _).hom ≫
        signedObj (Y, d 0) ◁ ((valuation θ X).pairing (!d 1)).evaluation' ≫ (ρ_ _).hom) := by
  subst hX hY
  obtain ⟨h01, hbase⟩ := place_zero_lt hP ha
  obtain ⟨t, ht, htμ, u, hu, v, hv, w, hw, hut, hvt, hwt, huv, hvw⟩ := exists_bentLevel
    (hP.contDiff_height (1 : Fin 2)).continuous (hP.contDiff_height (0 : Fin 2)).continuous
    (x := fun s => -(P.curve (1 : Fin 2) s).1) (y := fun s => -(P.curve (0 : Fin 2) s).1)
    (hP.contDiff (1 : Fin 2)).continuous.fst.neg (hP.contDiff (0 : Fin 2)).continuous.fst.neg
    h.mem (h.strictMonoOn_left hP) (h.strictMonoOn hP)
    ((height_zero_mem hP 1).1.trans (height_zero_mem hP 0).1.symm)
    ((h.height_one hP).1.trans_lt (height_zero_mem hP 1).2.1)
    (fun s hs e => neg_lt_neg (hfall s hs (e.trans (height_zero_mem hP 1).1)))
    (neg_lt_neg (hbase 1).2) (neg_lt_neg h01)
  have huv := neg_lt_neg_iff.1 huv
  have hvw := neg_lt_neg_iff.1 hvw
  obtain ⟨eA, eB⟩ := h.colWord_eq hP hA hB
  obtain ⟨P', E, hE, hval, hrect, hlow, hxs, hmono, hone, eu, ev, ew⟩ :=
    IsBentLevel.exists_flat ⟨ht.1, htμ, hu, hv, hw, hut, hvt, hwt⟩ hθ hA hB hP ha hD h
      (List.reverse_perm _) (by simpa using ⟨⟨hvw, hvw.trans huv⟩, huv⟩)
  rw [← hval]
  exact arrow_presentedVal_hook_right hθ (isFlat_directed hE) hA hB (c₀ := (0 : Fin 1))
    (fun c => Subsingleton.elim (α := Fin 1) c 0) hrect (b := ((1 : Fin 2), xor false !(d 1)))
    (b' := ((0 : Fin 2), xor false !(d 0))) rfl rfl (one_ne_zero (α := Fin 2))
    ⟨(height_zero_mem hP 1).2.1.trans ht.1, htμ.trans (h.height_turn_lt_one hP)⟩ hlow hxs hmono
    hone eu (ev.trans (by rw [Bool.not_not])) ew eA eB g
    (hg.trans ((Diagram.directedRelabelling (E.ofShape _ hE)).colour_coupon (0 : Fin 1)).symm)

end Value

end FurtherNotions.KirbyValue

end
