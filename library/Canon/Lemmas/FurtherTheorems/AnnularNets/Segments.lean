import Canon.Lemmas.BordismPresentation.StringNet.Surgery.StarShrink
import Canon.Lemmas.FurtherTheorems.AnnularNets.Basic

/-!
# Disjoint segments on the cylinder

## Main results

* `FurtherTheorems.AnnularNets.segments_occursOutside`: graphs of segments that agree outside a set.
* `FurtherTheorems.AnnularNets.exists_segments`: disjoint straight segments are a coloured graph.
-/

namespace FurtherTheorems.AnnularNets

open CategoryTheory MonoidalCategory Set Topology Filter
open BordismPresentation.StringNet BordismPresentation.StringNets
open scoped Manifold

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The similarity of the plane that carries the centre of the square to `z` and the middle of its
bottom side to `z + d`. -/
noncomputable def endMap (z d : ℂ) : ℂ →ᵃ[ℝ] ℂ :=
  (LinearMap.mulLeft ℝ (2 * Complex.I * d)).toAffineMap +
    AffineMap.const ℝ ℂ (z - 2 * Complex.I * d * squareCentre)

theorem endMap_apply (z d w : ℂ) : endMap z d w = z + 2 * Complex.I * d * (w - squareCentre) := by
  simp only [endMap, AffineMap.coe_add, Pi.add_apply, LinearMap.coe_toAffineMap,
    LinearMap.mulLeft_apply, AffineMap.const_apply]
  ring

theorem det_endMap {z d : ℂ} (hd : d ≠ 0) : 0 < LinearMap.det (endMap z d).linear := by
  have h : (endMap z d).linear = LinearMap.mulLeft ℝ (2 * Complex.I * d) := by
    simp [endMap]
  rw [det_eq_cross, h, LinearMap.mulLeft_apply, LinearMap.mulLeft_apply, cross_mul_mul]
  refine mul_pos (Complex.normSq_pos.2 (by simpa using hd)) (by simp [cross])

/-- **The disc at a one-valent vertex** from which a straight edge starts in the direction `d`. -/
theorem exists_endStar {G : GraphData C Cylinder} {v : Fin G.numVertices}
    {a : Fin G.numEdges × Bool} (hv : G.halfEdges v = [a]) {z d : ℂ} (hd : d ≠ 0)
    (hre : |d.re| < 1) (hvz : G.vertex v = proj z)
    (hg : ∀ t ∈ Icc (0 : ℝ) 1, G.germ a t = proj (z + t • d)) {K : Set Cylinder} (hK : IsClosed K)
    (hzK : proj z ∉ K) (hvK : ∀ w ≠ v, G.vertex w ∈ K)
    (heK : ∀ e ≠ a.1, ∀ t ∈ Icc (0 : ℝ) 1, G.edge e t ∈ K) :
    ∃ h : ℂ → Cylinder, IsEmbeddedDisc orientation univ h ∧ G.IsStar h unitSquare v squareCentre
      ((List.range (G.halfEdges v).length).map fun i => bottomPoint (G.halfEdges v).length i) := by
  obtain ⟨ρ, hρ, hball⟩ := Metric.mem_nhds_iff.1
    (continuous_proj.continuousAt.preimage_mem_nhds (hK.isOpen_compl.mem_nhds hzK))
  have hd' : 0 < ‖d‖ := norm_pos_iff.2 hd
  obtain ⟨r, hr0, hr⟩ : ∃ r : ℝ, 0 < r ∧ r < 1 ∧ 2 * r * ‖d‖ < ρ ∧
      |d.re| + 2 * (2 * r * ‖d‖) < 1 := by
    set m := min (min 1 ρ) (1 - |d.re|)
    have hm : 0 < m := lt_min (lt_min one_pos hρ) (by linarith)
    have h1 : m ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
    have h2 : m ≤ ρ := (min_le_left _ _).trans (min_le_right _ _)
    have h3 : m ≤ 1 - |d.re| := min_le_right _ _
    refine ⟨m / (8 * (‖d‖ + 1)), by positivity, ?_, ?_, ?_⟩
    · rw [div_lt_one (by positivity)]
      nlinarith
    · have : 2 * (m / (8 * (‖d‖ + 1))) * ‖d‖ < m := by
        rw [mul_div_assoc', div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
        nlinarith
      linarith
    · have : 2 * (2 * (m / (8 * (‖d‖ + 1))) * ‖d‖) < m := by
        rw [mul_div_assoc', div_mul_eq_mul_div, mul_div_assoc', div_lt_iff₀ (by positivity)]
        nlinarith
      linarith
  obtain ⟨hr1, hrρ, hrd⟩ := hr
  set A := endMap z (r • d) with hAdef
  have hA : ∀ w, A w = z + 2 * Complex.I * (r • d) * (w - squareCentre) := endMap_apply _ _
  have hcentre : ∀ w ∈ unitSquare, ‖w - squareCentre‖ ≤ 1 := by
    rintro w ⟨⟨h1, h2⟩, h3, h4⟩
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    have e1 : |(w - squareCentre).re| ≤ 1 / 2 := by
      rw [abs_le]
      constructor <;> simp <;> linarith
    have e2 : |(w - squareCentre).im| ≤ 1 / 2 := by
      rw [abs_le]
      constructor <;> simp <;> linarith
    linarith
  have hdist : ∀ w ∈ unitSquare, ‖A w - z‖ ≤ 2 * r * ‖d‖ := fun w hw => by
    rw [hA, add_sub_cancel_left, norm_mul, norm_mul, norm_mul, norm_smul]
    have := hcentre w hw
    simp only [Complex.norm_ofNat, Complex.norm_I, Real.norm_eq_abs, abs_of_pos hr0]
    have h0 : 0 ≤ r * ‖d‖ := by positivity
    nlinarith
  have hdistre : ∀ w ∈ unitSquare, |(A w).re - z.re| ≤ 2 * r * ‖d‖ := fun w hw =>
    (Complex.abs_re_le_norm (A w - z)).trans (hdist w hw)
  -- points of the edge in the disc are on the leg
  have hleg : ∀ t ∈ Icc (0 : ℝ) 1, ∀ w ∈ unitSquare, proj (z + t • d) = proj (A w) →
      w = squareCentre + (t / r) • (bottomPoint 1 0 - squareCentre) := by
    intro t ht w hw he
    have hin : z + t • d = A w := by
      refine injOn_proj (K := {z + t • d, A w}) ?_ (by simp) (by simp) he
      have h1 := abs_le.1 (hdistre w hw)
      have h2 : |t * d.re| ≤ |d.re| := by
        rw [abs_mul, abs_of_nonneg ht.1]
        exact mul_le_of_le_one_left (abs_nonneg _) ht.2
      have h3 := abs_le.1 h2
      have h4 : 0 ≤ 2 * r * ‖d‖ := by positivity
      have h5 := abs_nonneg d.re
      rintro p (rfl | rfl) q (rfl | rfl) <;> simp <;> linarith
    rw [hA] at hin
    have h1 : (t : ℂ) * d = 2 * Complex.I * (r * d) * (w - squareCentre) := by
      simpa [Complex.real_smul] using hin
    have h2 : (t : ℂ) = 2 * Complex.I * r * (w - squareCentre) :=
      mul_right_cancel₀ hd (by linear_combination h1)
    have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr0.ne'
    have h3 : bottomPoint 1 0 - squareCentre = -(Complex.I / 2) := by
      apply Complex.ext <;> norm_num [bottomPoint]
    rw [h3, Complex.real_smul]
    push_cast
    have h4 : (t / r : ℂ) = 2 * Complex.I * (w - squareCentre) := by
      rw [h2]
      field_simp
    rw [h4]
    linear_combination (w - squareCentre) * Complex.I_mul_I
  have hvertex : ∀ w ∈ unitSquare, proj (A w) ∉ K := fun w hw => hball (by
    rw [Metric.mem_ball, dist_eq_norm]
    exact (hdist w hw).trans_lt hrρ)
  have hbottom : ∀ t : ℝ, A ((1 - t : ℝ) * squareCentre + (t : ℝ) * bottomPoint 1 0) =
      z + (r * t) • d := fun t => by
    rw [hA]
    apply Complex.ext <;> simp [bottomPoint] <;> ring
  refine ⟨proj ∘ A, isEmbeddedDisc_proj (det_endMap (by simpa using ⟨hr0.ne', hd⟩))
    (fun w hw w' hw' => ?_) (mapsTo_univ _ _), squareCentre_mem_interior, ?_, by simp, ?_, ?_, ?_,
    ?_⟩
  · have h1 := abs_le.1 (hdistre w hw)
    have h2 := abs_le.1 (hdistre w' hw')
    have := abs_nonneg d.re
    linarith
  · intro q hq
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hq
    exact bottomPoint_mem_frontier (List.mem_range.1 hi)
  · rw [hvz, Function.comp_apply, hA, sub_self, mul_zero, add_zero]
  · intro i b q hb hq
    simp only [hv, List.length_singleton] at hb hq
    obtain rfl : i = 0 := by
      by_contra h
      rw [List.getElem?_singleton, if_neg h] at hb
      exact absurd hb (by simp)
    obtain rfl : a = b := by simpa using hb
    obtain rfl : bottomPoint 1 0 = q := by simpa using hq
    refine ⟨fun t => r * t, mul_zero r, fun x _ y _ h => mul_lt_mul_of_pos_left h hr0,
      (continuous_const.mul continuous_id).continuousOn, fun t ht => ?_, fun t ht => ?_⟩
    · exact ⟨mul_nonneg hr0.le ht.1, mul_le_one₀ hr1.le ht.1 ht.2⟩
    · rw [hg _ ⟨mul_nonneg hr0.le ht.1, mul_le_one₀ hr1.le ht.1 ht.2⟩, Function.comp_apply,
        hbottom]
  · rintro w ⟨q, hq, hw⟩
    by_contra hne
    exact hvertex q hq ((show proj (A q) = _ from hw) ▸ hvK w hne)
  · rintro e t ht ⟨q, hq, he⟩
    by_cases hea : e = a.1
    · subst hea
      obtain ⟨s, hs, hgs⟩ : ∃ s ∈ Icc (0 : ℝ) 1, G.edge a.1 t = G.germ a s := by
        obtain ⟨a₁, b⟩ := a
        cases b
        · exact ⟨1 - t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, by simp [GraphData.germ]⟩
        · exact ⟨t, ht, rfl⟩
      rw [hgs, hg s hs] at he ⊢
      have hq' := hleg s hs q hq he.symm
      refine ⟨bottomPoint 1 0, by simp [hv], q, ?_, he⟩
      exact mem_segment_bottom (by simp) hq (div_nonneg hs.1 hr0.le) hq'
    · exact absurd ((show proj (A q) = _ from he) ▸ heK e hea t ht) (hvertex q hq)

/-- Along a segment of width less than one the quotient map is injective. -/
theorem eq_of_proj_lineMap {a b : ℂ} (hab : a ≠ b) (hw : |(b - a).re| < 1) {s t : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1)
    (h : proj (AffineMap.lineMap a b s) = proj (AffineMap.lineMap a b t)) : s = t := by
  refine AffineMap.lineMap_injective ℝ hab
    (injOn_proj (K := AffineMap.lineMap a b '' Icc (0 : ℝ) 1) ?_ ⟨s, hs, rfl⟩ ⟨t, ht, rfl⟩ h)
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
  have h1 := abs_lt.1 hw
  simp only [AffineMap.lineMap_apply_module', Complex.add_re, Complex.real_smul, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  have h2 : |(x - y) * (b - a).re| ≤ |(b - a).re| := by
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (abs_le.2 ⟨by linarith [hx.1, hy.2],
      by linarith [hx.2, hy.1]⟩)
  have h3 := abs_le.1 h2
  nlinarith

variable [Preadditive C]

/-- The ends of a segment as vertices, the start for `true`. -/
def segmentEnd (L : List (ℂ × ℂ × C)) (i : Fin L.length) : Bool → Fin (segments L).numVertices
  | true => Fin.castAdd L.length i
  | false => Fin.natAdd L.length i

theorem vertex_segmentEnd (L : List (ℂ × ℂ × C)) (i : Fin L.length) (b : Bool) :
    (segments L).vertex (segmentEnd L i b) = (segments L).edge i (cond b 0 1) := by
  cases b
  · change Fin.addCases (fun i => proj L[i].1) (fun i => proj L[i].2.1) (Fin.natAdd L.length i) =
      proj (AffineMap.lineMap L[i].1 L[i].2.1 (1 : ℝ))
    rw [Fin.addCases_right, AffineMap.lineMap_apply_one]
  · change Fin.addCases (fun i => proj L[i].1) (fun i => proj L[i].2.1) (Fin.castAdd L.length i) =
      proj (AffineMap.lineMap L[i].1 L[i].2.1 (0 : ℝ))
    rw [Fin.addCases_left, AffineMap.lineMap_apply_zero]

theorem halfEdges_segmentEnd (L : List (ℂ × ℂ × C)) (i : Fin L.length) (b : Bool) :
    (segments L).halfEdges (segmentEnd L i b) = [(i, b)] := by
  cases b
  · change (Fin.addCases (fun i => [(i, true)]) (fun i => [(i, false)]) (Fin.natAdd L.length i) :
      List (Fin L.length × Bool)) = _
    rw [Fin.addCases_right]
  · change (Fin.addCases (fun i => [(i, true)]) (fun i => [(i, false)]) (Fin.castAdd L.length i) :
      List (Fin L.length × Bool)) = _
    rw [Fin.addCases_left]

/-- Every vertex is an end of one segment. -/
theorem exists_segmentEnd (L : List (ℂ × ℂ × C)) (v : Fin (segments L).numVertices) :
    ∃ i b, v = segmentEnd L i b := by
  induction v using Fin.addCases with
  | left i => exact ⟨i, true, rfl⟩
  | right i => exact ⟨i, false, rfl⟩

theorem segmentEnd_inj {L : List (ℂ × ℂ × C)} {i j : Fin L.length} {b b' : Bool}
    (h : segmentEnd L i b = segmentEnd L j b') : i = j ∧ b = b' := by
  have h' := (halfEdges_segmentEnd L i b).symm.trans
    ((congrArg _ h).trans (halfEdges_segmentEnd L j b'))
  simpa using h'

/-- Segments occur outside a set in a list if every part of them outside the set is a part of a
segment of the list, with the same ends if it has ends. -/
theorem segments_occursOutside_of_affine {L L' : List (ℂ × ℂ × C)} {K : Set Cylinder}
    (h : ∀ p ∈ L, ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ 1 →
      (∀ t ∈ Icc a b, proj (AffineMap.lineMap p.1 p.2.1 t) ∉ K) →
      ∃ p' ∈ L', p'.2.2 = p.2.2 ∧ ∃ α β : ℝ, 0 < β ∧
        (∀ t, (AffineMap.lineMap p'.1 p'.2.1 (α + β * t) : ℂ) = AffineMap.lineMap p.1 p.2.1 t) ∧
        0 ≤ α + β * a ∧ α + β * b ≤ 1 ∧ (a = 0 → α = 0) ∧ (b = 1 → α + β = 1)) :
    (segments L).OccursOutside (segments L') K := by
  constructor
  · intro i a ha b hb hab hn
    obtain ⟨p', hp', hc, α, β, hβ, he, h0, h1, -⟩ :=
      h L[i] (List.getElem_mem i.2) a b ha.1 hab.le hb.2 hn
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hp'
    exact ⟨⟨j, hj⟩, fun t => α + β * t, hc, fun t _ t' _ htt => by nlinarith, by fun_prop,
      fun t ht => ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩, fun t _ => congrArg proj (he t)⟩
  · intro v hv
    obtain ⟨i, b, rfl⟩ := exists_segmentEnd L v
    rw [vertex_segmentEnd] at hv
    have hb : (cond b 0 1 : ℝ) ∈ Icc (0 : ℝ) 1 := by cases b <;> simp
    obtain ⟨p', hp', hc, α, β, hβ, he, -, -, h0, h1⟩ :=
      h L[i] (List.getElem_mem i.2) (cond b 0 1) (cond b 0 1) hb.1 le_rfl hb.2
        fun t ht => by rwa [le_antisymm ht.2 ht.1]
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hp'
    have hend : α + β * cond b 0 1 = cond b 0 1 := by
      cases b
      · simpa using h1 rfl
      · simpa using h0 rfl
    have hends : (segments L).ends (segmentEnd L i b) =
        (segments L').ends (segmentEnd L' ⟨j, hj⟩ b) := by
      rw [GraphData.ends, GraphData.ends, halfEdges_segmentEnd, halfEdges_segmentEnd]
      exact congrArg (fun X => [(X, b)]) hc.symm
    refine ⟨segmentEnd L' ⟨j, hj⟩ b, ?_, hends, Limits.zero_comp, fun n a ha => ?_⟩
    · rw [vertex_segmentEnd, vertex_segmentEnd]
      have := he (cond b 0 1)
      rw [hend] at this
      exact congrArg proj this
    · rw [halfEdges_segmentEnd] at ha
      obtain ⟨rfl, rfl⟩ : n = 0 ∧ a = (i, b) := by
        rw [List.getElem?_singleton] at ha
        split_ifs at ha with hn
        exact ⟨hn, (Option.some.inj ha).symm⟩
      refine ⟨(⟨j, hj⟩, b), by rw [halfEdges_segmentEnd]; rfl, min 1 β⁻¹,
        ⟨lt_min one_pos (inv_pos.2 hβ), min_le_left _ _⟩, fun t => β * t, mul_zero β,
        fun t _ t' _ htt => by nlinarith, by fun_prop, fun t ht => ⟨mul_nonneg hβ.le ht.1, ?_⟩,
        fun t _ => ?_⟩
      · have := mul_le_mul_of_nonneg_left (ht.2.trans (min_le_right _ _)) hβ.le
        rwa [mul_inv_cancel₀ hβ.ne'] at this
      · cases b
        · have := he (1 - t)
          rw [show α + β * (1 - t) = 1 - β * t by linarith [h1 rfl]] at this
          exact congrArg proj this
        · have := he t
          rw [h0 rfl, zero_add] at this
          exact congrArg proj this

/-- Segments occur outside a set in a list that has all those which leave the set. -/
theorem segments_occursOutside {L L' : List (ℂ × ℂ × C)} {K : Set Cylinder}
    (h : ∀ p ∈ L, p ∈ L' ∨ ∀ t ∈ Icc (0 : ℝ) 1, proj (AffineMap.lineMap p.1 p.2.1 t) ∈ K) :
    (segments L).OccursOutside (segments L') K :=
  segments_occursOutside_of_affine fun p hp a b ha hab hb hn => by
    rcases h p hp with hp | h
    · exact ⟨p, hp, rfl, 0, 1, one_pos, by simp, by simpa, by simpa, fun _ => rfl, by simp⟩
    · exact (hn a (left_mem_Icc.2 hab) (h a ⟨ha, hab.trans hb⟩)).elim

/-- **Disjoint segments are a coloured graph.** -/
theorem exists_segments (L : List (ℂ × ℂ × C)) (hne : ∀ p ∈ L, p.1 ≠ p.2.1)
    (hw : ∀ p ∈ L, |(p.2.1 - p.1).re| < 1)
    (hdisj : L.Pairwise fun p q => ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      proj (AffineMap.lineMap p.1 p.2.1 s) ≠ proj (AffineMap.lineMap q.1 q.2.1 t)) :
    ∃ G : ColouredGraph C orientation (univ : Set Cylinder), G.toGraphData = segments L := by
  replace hne : ∀ i : Fin L.length, L[i].1 ≠ L[i].2.1 := fun i => hne _ (List.getElem_mem i.2)
  replace hw : ∀ i : Fin L.length, |(L[i].2.1 - L[i].1).re| < 1 := fun i =>
    hw _ (List.getElem_mem i.2)
  replace hdisj : ∀ i j : Fin L.length, i ≠ j → ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      proj (AffineMap.lineMap L[i].1 L[i].2.1 s) ≠
        proj (AffineMap.lineMap L[j].1 L[j].2.1 t) := fun i j hij s hs t ht => by
    rcases hij.lt_or_gt with h | h
    · exact List.pairwise_iff_getElem.1 hdisj i j i.2 j.2 h s hs t ht
    · exact (List.pairwise_iff_getElem.1 hdisj j i j.2 i.2 h t ht s hs).symm
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hedge : ∀ i j, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      (segments L).edge i s = (segments L).edge j t → i = j ∧ s = t := by
    intro i j s hs t ht h
    by_cases hij : i = j
    · subst hij
      exact ⟨rfl, eq_of_proj_lineMap (hne i) (hw i) hs ht h⟩
    · exact absurd h (hdisj i j hij s hs t ht)
  have hcond : ∀ b : Bool, (cond b 0 1 : ℝ) ∈ Icc (0 : ℝ) 1 := by
    rintro (_ | _)
    exacts [h1, h0]
  have hcond' : ∀ b b' : Bool, (cond b 0 1 : ℝ) = cond b' 0 1 → b = b' := by
    rintro (_ | _) (_ | _) h <;> simp at h ⊢
  refine ⟨{ segments L with
    vertex_injective := fun v v' h => ?_
    vertex_mem := fun _ => mem_univ _
    isPLPath := fun i => isPLPath_proj (AffineMap.lineMap L[i].1 L[i].2.1)
    edge_zero := fun i => (vertex_segmentEnd L i true).symm
    edge_one := fun i => (vertex_segmentEnd L i false).symm
    edge_injOn := fun i s hs t ht h =>
      (hedge i i s (Ioo_subset_Icc_self hs) t (Ioo_subset_Icc_self ht) h).2
    edge_mem := fun i t ht => ⟨mem_univ _, ?_⟩
    edge_disjoint := fun i j hij s hs t ht h =>
      hij (hedge i j s (Ioo_subset_Icc_self hs) t (Ioo_subset_Icc_self ht) h).1
    nodup_halfEdges := fun v => ?_
    mem_halfEdges := fun v a => ?_
    star := fun v => ?_ }, rfl⟩
  · obtain ⟨i, b, rfl⟩ := exists_segmentEnd L v
    obtain ⟨j, b', rfl⟩ := exists_segmentEnd L v'
    rw [vertex_segmentEnd, vertex_segmentEnd] at h
    obtain ⟨rfl, hb⟩ := hedge i j _ (hcond b) _ (hcond b') h
    rw [hcond' b b' hb]
  · rintro ⟨v, hv⟩
    obtain ⟨j, b, rfl⟩ := exists_segmentEnd L v
    have := (hedge j i _ (hcond b) t (Ioo_subset_Icc_self ht)
      ((vertex_segmentEnd L j b).symm.trans hv)).2
    cases b
    · exact ht.2.ne this.symm
    · exact ht.1.ne this
  · obtain ⟨i, b, rfl⟩ := exists_segmentEnd L v
    exact (halfEdges_segmentEnd L i b).symm ▸ List.nodup_singleton _
  · obtain ⟨i, b, rfl⟩ := exists_segmentEnd L v
    obtain ⟨j, b'⟩ := a
    have hmem : (j, b') ∈ (segments L).halfEdges (segmentEnd L i b) ↔ j = i ∧ b' = b := by
      rw [halfEdges_segmentEnd, List.mem_singleton, Prod.mk.injEq]
    refine hmem.trans (Iff.trans ⟨?_, segmentEnd_inj⟩
      (show segmentEnd L j b' = segmentEnd L i b ↔ _ by cases b' <;> rfl))
    rintro ⟨rfl, rfl⟩
    rfl
  · obtain ⟨i, b, rfl⟩ := exists_segmentEnd L v
    -- the other segments and the other end
    set K : Set Cylinder := (⋃ j ∈ {j | j ≠ i}, (segments L).edge j '' Icc 0 1) ∪
      {(segments L).edge i (cond b 1 0)} with hKdef
    have hcont : ∀ j, Continuous ((segments L).edge j) := fun j =>
      continuous_proj.comp AffineMap.lineMap_continuous
    simp only [List.pure_def, List.bind_eq_flatMap, ← List.map_eq_flatMap, List.map_map,
      Function.comp_def]
    refine exists_endStar (G := segments L) (a := (i, b)) (halfEdges_segmentEnd L i b)
      (z := cond b L[i].1 L[i].2.1) (d := cond b (L[i].2.1 - L[i].1) (L[i].1 - L[i].2.1))
      ?_ ?_ ?_ (fun t ht => ?_) (K := K) ?_ ?_ (fun w hw' => ?_) fun j hj t ht =>
        .inl (mem_iUnion₂.2 ⟨j, hj, mem_image_of_mem _ ht⟩)
    · cases b
      exacts [sub_ne_zero.2 (hne i), sub_ne_zero.2 (hne i).symm]
    · cases b
      · rw [cond_false, ← neg_sub, Complex.neg_re, abs_neg]
        exact hw i
      · exact hw i
    · rw [vertex_segmentEnd]
      cases b
      · exact congrArg proj (AffineMap.lineMap_apply_one _ _)
      · exact congrArg proj (AffineMap.lineMap_apply_zero _ _)
    · cases b
      · change proj (AffineMap.lineMap L[i].1 L[i].2.1 (1 - t)) = _
        rw [AffineMap.lineMap_apply_one_sub, AffineMap.lineMap_apply_module']
        simp [add_comm]
      · change proj (AffineMap.lineMap L[i].1 L[i].2.1 t) = _
        rw [AffineMap.lineMap_apply_module']
        simp [add_comm]
    · exact ((toFinite _).isClosed_biUnion fun j _ =>
        (isCompact_Icc.image (hcont j)).isClosed).union isClosed_singleton
    · have hz : proj (cond b L[i].1 L[i].2.1) = (segments L).edge i (cond b 0 1) := by
        cases b
        · exact congrArg proj (AffineMap.lineMap_apply_one _ _).symm
        · exact congrArg proj (AffineMap.lineMap_apply_zero _ _).symm
      rw [hz]
      rintro (h | h)
      · obtain ⟨j, hj, t, ht, h⟩ := mem_iUnion₂.1 h
        exact hj (hedge j i t ht _ (hcond b) h).1
      · have := (hedge i i _ (hcond b) (cond b 1 0) (by cases b; exacts [h0, h1]) h).2
        cases b <;> simp at this
    · obtain ⟨j, b', rfl⟩ := exists_segmentEnd L w
      rw [vertex_segmentEnd]
      by_cases hj : j = i
      · subst hj
        obtain rfl : b' = !b := Bool.eq_not.2 fun h => hw' (by rw [h])
        right
        cases b <;> rfl
      · exact .inl (mem_iUnion₂.2 ⟨j, hj, mem_image_of_mem _ (hcond b')⟩)

end FurtherTheorems.AnnularNets
