/-
Homotopies of the framings of ribbon graphs.
-/
import Canon.Lemmas.Links2.GraphsIn.Framing
import Canon.Lemmas.Manifold.TangentSection
import Canon.Published2.GraphsIn.Carried

/-!
# Homotopies of framings as families of vector fields

Two ribbon graphs of an oriented manifold differ by a homotopy of the framing when they have the
same cores and coupons and a continuous family of vector fields leads from framing vectors of the
one to framing vectors of the other, all members being framings of ribbon graphs.

## Main definitions and results

* `Published2.Links.RibbonGraph.cores`: the points of the ribbons with directions and colours.
* `Published2.Links.RibbonGraph.IsFramedBy`: fields of framing vectors.
* `Published2.Links.RibbonGraph.isFramingHomotopic_iff`: homotopies by families of fields.
* `Published2.Links.RibbonGraph.isFramingHomotopic_trans`: the relation is transitive.
-/

namespace Published2.Links.RibbonGraph

open CategoryTheory MonoidalCategory Set
open RibbonGraphB (InManifold)
open GraphsIn (IsFramingHomotopic framing_eq_of_mem_strands)
open scoped ContDiff Manifold Topology

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {o : Manifold.Orientation I M} {T T' T'' : InManifold C o}

/-- The cores of the ribbons and annuli of a ribbon graph: their points, each with the tangent
vectors in the direction of the ribbon and with its colour. -/
def cores (T : InManifold C o) : Set (Σ x : M, TangentSpace I x × C) :=
  {c | ∃ ν, (⟨c.1, c.2.1, ν, c.2.2⟩ : Σ x : M, TangentSpace I x × TangentSpace I x × C) ∈ T.strands}

/-- The vector field `n` **frames** the ribbon graph `T`: at the points of the cores its values are
framing vectors of `T`. -/
def IsFramedBy (T : InManifold C o) (n : ∀ x : M, TangentSpace I x) : Prop :=
  ∀ c ∈ cores T,
    (⟨c.1, c.2.1, n c.1, c.2.2⟩ : Σ x : M, TangentSpace I x × TangentSpace I x × C) ∈ T.strands

theorem image_fst_cores (T : InManifold C o) :
    Sigma.fst '' cores T = Sigma.fst '' T.strands := by
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨c, ⟨ν, hν⟩, rfl⟩
    exact ⟨_, hν, rfl⟩
  · rintro _ ⟨z, hz, rfl⟩
    exact ⟨⟨z.1, z.2.1, z.2.2.2⟩, ⟨_, hz⟩, rfl⟩

/-- A field of framing vectors determines the framing. -/
theorem IsFramedBy.mem_strands_iff {n : ∀ x : M, TangentSpace I x} (h : IsFramedBy T n)
    {z : Σ x : M, TangentSpace I x × TangentSpace I x × C} :
    z ∈ T.strands ↔ ⟨z.1, z.2.1, z.2.2.2⟩ ∈ cores T ∧
      ∃ a > (0 : ℝ), ∃ b : ℝ, z.2.2.1 = a • n z.1 + b • z.2.1 := by
  obtain ⟨x, τ, m, X⟩ := z
  constructor
  · intro hz
    exact ⟨⟨m, hz⟩, framing_eq_of_mem_strands T (h ⟨x, τ, X⟩ ⟨m, hz⟩) hz⟩
  · rintro ⟨hc, a, ha, b, hm⟩
    obtain rfl : m = a • n x + b • τ := hm
    exact T.add_framing_mem_strands (h _ hc) ha b

/-- Positive combinations of fields of framing vectors are fields of framing vectors. -/
theorem IsFramedBy.combination {n n' : ∀ x : M, TangentSpace I x} (h : IsFramedBy T n)
    (h' : IsFramedBy T n') {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : 0 < a + b) :
    IsFramedBy T fun x => a • n x + b • n' x := by
  rintro ⟨x, τ, X⟩ hc
  obtain ⟨r, hr, s, hs⟩ := framing_eq_of_mem_strands T (h _ hc) (h' _ hc)
  refine h.mem_strands_iff.2 ⟨hc, a + b * r, ?_, b * s, ?_⟩
  · rcases ha.eq_or_lt with rfl | ha
    · rw [zero_add] at hab ⊢
      exact mul_pos hab hr
    · exact add_pos_of_pos_of_nonneg ha (mul_nonneg hb hr.le)
  · show a • n x + b • n' x = (a + b * r) • n x + (b * s) • τ
    rw [show n' x = r • n x + s • τ from hs]
    module

/-- A ribbon graph is determined by its coupons, its cores and a field of framing vectors. -/
theorem IsFramedBy.ext {n : ∀ x : M, TangentSpace I x} (h : IsFramedBy T n) (h' : IsFramedBy T' n)
    (hc : T.coupons = T'.coupons) (hs : cores T = cores T') : T = T' :=
  InManifold.ext_figure (Prod.ext (Set.ext fun z => by
    show z ∈ T.strands ↔ z ∈ T'.strands
    rw [h.mem_strands_iff, h'.mem_strands_iff, hs]) hc)

/-- **Homotopies of the framing by families of vector fields.** -/
theorem isFramingHomotopic_iff : IsFramingHomotopic T T' ↔
    T'.coupons = T.coupons ∧ cores T' = cores T ∧ ∃ n : ℝ → ∀ x : M, TangentSpace I x,
      ContinuousOn (fun p : ℝ × M => (⟨p.2, n p.1 p.2⟩ : TangentBundle I M))
        (Icc 0 1 ×ˢ (Sigma.fst '' T.strands)) ∧ IsFramedBy T (n 0) ∧ IsFramedBy T' (n 1) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, ∃ G : InManifold C o, G.coupons = T.coupons ∧ cores G = cores T ∧
        IsFramedBy G (n t) := by
  constructor
  · rintro ⟨G, n, h0, h1, hn, h⟩
    have hG : ∀ t ∈ Icc (0 : ℝ) 1, cores (G t) = cores T ∧ IsFramedBy (G t) (n t) := by
      intro t ht
      have hc : cores (G t) = cores T := by
        ext c
        simp only [cores, mem_ofPred_eq, (h t ht).2]
        exact ⟨fun ⟨ν, hν⟩ => hν.1, fun hν => ⟨n t c.1, hν, 1, one_pos, 0, by simp⟩⟩
      refine ⟨hc, fun c hcG => ?_⟩
      rw [(h t ht).2]
      exact ⟨hc.subset hcG, 1, one_pos, 0, by simp⟩
    have h0' := hG 0 (left_mem_Icc.2 zero_le_one)
    have h1' := hG 1 (right_mem_Icc.2 zero_le_one)
    rw [h0] at h0'
    rw [h1] at h1'
    exact ⟨h1 ▸ (h 1 (right_mem_Icc.2 zero_le_one)).1, h1'.1, n, hn, h0'.2, h1'.2,
      fun t ht => ⟨G t, (h t ht).1, hG t ht⟩⟩
  · rintro ⟨hcT, hT, n, hn, h0, h1, h⟩
    classical
    have : Nonempty (InManifold C o) := ⟨T⟩
    choose! G hG using h
    refine ⟨fun t => if t = 0 then T else if t = 1 then T' else G t, n, if_pos rfl, by simp, hn,
      fun t ht => ?_⟩
    obtain ⟨e1, e2, e3⟩ : (if t = 0 then T else if t = 1 then T' else G t).coupons = T.coupons ∧
        cores (if t = 0 then T else if t = 1 then T' else G t) = cores T ∧
          IsFramedBy (if t = 0 then T else if t = 1 then T' else G t) (n t) := by
      split_ifs with ht0 ht1
      · exact ⟨rfl, rfl, ht0 ▸ h0⟩
      · exact ⟨hcT, hT, ht1 ▸ h1⟩
      · exact hG t ht
    refine ⟨e1, Set.ext fun z => e3.mem_strands_iff.trans ?_⟩
    rw [e2]
    rfl

/-- **Homotopies of the framing one after the other.** -/
theorem isFramingHomotopic_trans (h : IsFramingHomotopic T T') (h' : IsFramingHomotopic T' T'') :
    IsFramingHomotopic T T'' := by
  obtain ⟨hc, hs, n, hn, h0, h1, hG⟩ := isFramingHomotopic_iff.1 h
  obtain ⟨hc', hs', n', hn', h0', h1', hG'⟩ := isFramingHomotopic_iff.1 h'
  rw [← image_fst_cores, hs, image_fst_cores] at hn'
  -- the first homotopy runs for a third of the time, and so does the second
  let c : ℝ → ℝ := fun t => max 0 (min t 1)
  have hcc : Continuous c := by fun_prop
  have hcI : ∀ t, c t ∈ Icc (0 : ℝ) 1 := fun t =>
    ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩
  have hc0 : ∀ t ≤ 0, c t = 0 := fun t ht => max_eq_left ((min_le_left _ _).trans ht)
  have hc1 : ∀ t, 1 ≤ t → c t = 1 := fun t ht => by
    rw [show c t = max 0 (min t 1) from rfl, min_eq_right ht, max_eq_right zero_le_one]
  refine isFramingHomotopic_iff.2 ⟨hc'.trans hc, hs'.trans hs,
    fun t x => c (2 - 3 * t) • n (c (3 * t)) x + c (3 * t - 1) • n' (c (3 * t - 2)) x, ?_, ?_, ?_,
    fun t ht => ?_⟩
  · refine Manifold.continuousOn_tangent_smul_add_smul (p := fun p : ℝ × M => p.2)
      (hn.comp (f := fun p : ℝ × M => (c (3 * p.1), p.2)) (by fun_prop) fun p hp => ⟨hcI _, hp.2⟩)
      (hn'.comp (f := fun p : ℝ × M => (c (3 * p.1 - 2), p.2)) (by fun_prop)
        fun p hp => ⟨hcI _, hp.2⟩) (by fun_prop) (by fun_prop)
  · have e1 : c (2 - 3 * 0) = 1 := hc1 _ (by norm_num)
    have e2 : c (3 * 0 - 1) = 0 := hc0 _ (by norm_num)
    have e3 : c (3 * 0) = 0 := hc0 _ (by norm_num)
    simp only [e1, e2, e3, one_smul, zero_smul, add_zero]
    exact h0
  · have e1 : c (2 - 3 * 1) = 0 := hc0 _ (by norm_num)
    have e2 : c (3 * 1 - 1) = 1 := hc1 _ (by norm_num)
    have e3 : c (3 * 1 - 2) = 1 := hc1 _ (by norm_num)
    simp only [e1, e2, e3, one_smul, zero_smul, zero_add]
    exact h1'
  · rcases le_total (3 * t) 1 with h3 | h3
    · obtain ⟨G, hGc, hGs, hGn⟩ := hG (c (3 * t)) (hcI _)
      refine ⟨G, hGc, hGs, ?_⟩
      simp only [hc1 (2 - 3 * t) (by linarith), hc0 (3 * t - 1) (by linarith), one_smul, zero_smul,
        add_zero]
      exact hGn
    rcases le_total 2 (3 * t) with h2 | h2
    · obtain ⟨G, hGc, hGs, hGn⟩ := hG' (c (3 * t - 2)) (hcI _)
      refine ⟨G, hGc.trans hc, hGs.trans hs, ?_⟩
      simp only [hc0 (2 - 3 * t) (by linarith), hc1 (3 * t - 1) (by linarith), one_smul, zero_smul,
        zero_add]
      exact hGn
    · refine ⟨T', hc, hs, ?_⟩
      simp only [hc1 (3 * t) h3, hc0 (3 * t - 2) (by linarith)]
      refine h1.combination h0' (hcI _).1 (hcI _).1 ?_
      rcases h2.eq_or_lt with h2 | h2
      · rw [hc1 (3 * t - 1) (by linarith)]
        exact add_pos_of_nonneg_of_pos (hcI _).1 one_pos
      · refine add_pos_of_pos_of_nonneg (lt_max_of_lt_right (lt_min ?_ one_pos)) (hcI _).1
        linarith

end Published2.Links.RibbonGraph
