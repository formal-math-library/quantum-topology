/-
Crossing numbers with a cut, and the official crossings with a hypersurface.
-/
import Canon.Lemmas.FloerAnalysis.ISO.CutFunction
import Canon.Lemmas.Links2.Winding.Basic
import Canon.Published2.CutCrossing

/-!
# Crossings with a cut

In the proofs the crossings of a path with a closed set are counted with a cut function, which jumps
by one across the set (`FloerAnalysis.Isotopy.crossing`). The official number of crossings with a
hypersurface (`Published2.CutCrossing.crossing`) is read from the circle map dual to a bicollar. The
principal argument of this map, in turns, is a cut function of the hypersurface, and any other cut
function that jumps in the same direction gives the same number.

## Main results

* `Published2.Links.CutCrossing.isCutFunction_arg`: the cut function of a bicollar.
* `Published2.Links.CutCrossing.crossing_eq`: the two numbers of crossings agree.
-/

open Set Topology Real Published2.CollapseMap

namespace Published2.Links.CutCrossing

variable {F M : Type*} [TopologicalSpace F] [TopologicalSpace M] {f : C(F, M)} (B : f.Bicollar)

/-- **Crossings of a path.** Let `c` be a cut function that differs by a continuous function from
the principal argument, in full turns, of the map dual to the bicollar `B`, so that both jump at the
same points in the same direction. Then every path has as many crossings in the sense of `c` as it
has official crossings with the hypersurface. -/
theorem crossing_eq (hB : Continuous (dual B)) {C : Set M} {c : M → ℝ}
    (h : FloerAnalysis.Isotopy.IsCutFunction C c)
    (hc : Continuous fun p => c p - Complex.arg (dual B p) / (2 * π)) {x y : M} (γ : Path x y) :
    FloerAnalysis.Isotopy.crossing h γ = Published2.CutCrossing.crossing B hB γ := by
  have hπ : 2 * π ≠ 0 := two_pi_pos.ne'
  obtain ⟨θ, hθ⟩ := Winding.exists_angle (γ.map hB : C(unitInterval, Circle))
  have e (t : unitInterval) : ∃ m : ℤ, θ t = Complex.arg (dual B (γ t)) + m * (2 * π) :=
    Circle.exp_eq_exp.1 ((hθ t).trans (Circle.exp_arg _).symm)
  obtain ⟨m₀, e₀⟩ := e 0
  obtain ⟨m₁, e₁⟩ := e 1
  rw [γ.source] at e₀
  rw [γ.target] at e₁
  have h1 : Published2.CutCrossing.crossing B hB γ = m₁ - m₀ := by
    rw [Published2.CutCrossing.crossing, Winding.angleChange_eq_sub θ.continuous hθ, e₀, e₁,
      toIocDiv_eq_iff]
    have := Complex.arg_mem_Ioc (dual B y)
    simp only [zsmul_eq_mul, Int.cast_sub]
    constructor <;> linarith [this.1, this.2]
  rw [h1, FloerAnalysis.Isotopy.crossing, FloerAnalysis.Isotopy.change_eq_sub h.circleMap γ
    ⟨fun t => θ t / (2 * π) + (c (γ t) - Complex.arg (dual B (γ t)) / (2 * π)),
      (θ.continuous.div_const _).add (hc.comp γ.continuous)⟩ fun t => ?_]
  · simp only [ContinuousMap.coe_mk, γ.source, γ.target, e₀, e₁]
    field_simp
    push_cast
    ring
  · obtain ⟨m, hm⟩ := e t
    rw [ContinuousMap.coe_mk, FloerAnalysis.Isotopy.IsCutFunction.circleMap_apply, hm, add_div,
      mul_div_cancel_right₀ _ hπ, ← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff]
    exact ⟨m, by rw [zsmul_one]; ring⟩

/-- The principal argument of the map dual to a bicollar, in full turns, is a cut function of the
hypersurface. -/
theorem isCutFunction_arg [LocallyConnectedSpace F] (hB : Continuous (dual B)) :
    FloerAnalysis.Isotopy.IsCutFunction (range f) fun p => Complex.arg (dual B p) / (2 * π) := by
  have hπ := pi_pos
  have hexp : Circle.exp π = -1 := Circle.ext (by simp)
  -- the values of the dual map on the band
  have hd (q : F) {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1) :
      dual B (B.toFun (q, t)) = -Circle.exp (π * t) := by
    rw [dual, B.isOpenEmbedding.injective.extend_apply, min_eq_left ht.2.le, max_eq_right ht.1.le]
  have hC (p : M) : p ∈ range f ↔ dual B p = -1 := by
    refine ⟨?_, fun h => ?_⟩
    · rintro ⟨q, rfl⟩
      rw [← B.zero, hd q (by simp), mul_zero, Circle.exp_zero]
    · by_cases hp : p ∈ range B.toFun
      · obtain ⟨⟨q, t⟩, rfl⟩ := hp
        rw [dual, B.isOpenEmbedding.injective.extend_apply, neg_inj] at h
        have h1 : -1 ≤ max (-1) (min t 1) := le_max_left _ _
        have h2 : max (-1) (min t 1) ≤ 1 := max_le (by norm_num) (min_le_right _ _)
        have h3 := congrArg (fun z : Circle => (z : ℂ).re) h
        simp only [Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Circle.coe_one,
          Complex.one_re] at h3
        rw [Real.cos_eq_one_iff_of_lt_of_lt (by nlinarith) (by nlinarith), mul_eq_zero,
          or_iff_right hπ.ne'] at h3
        exact ⟨q, by rw [show t = 0 by grind, B.zero]⟩
      · rw [dual, Function.extend_apply' _ _ _ hp] at h
        exact absurd (congrArg ((↑) : Circle → ℂ) h) (by norm_num)
  have hs {z : Circle} (hz : z ≠ -1) : (z : ℂ) ∈ Complex.slitPlane := by
    refine Complex.mem_slitPlane_iff_arg.2 ⟨fun h => hz ?_, z.coe_ne_zero⟩
    rw [← Circle.exp_arg z, h, hexp]
  refine ⟨?_, ?_, ?_⟩
  · rw [show range f = dual B ⁻¹' {-1} from Set.ext hC]
    exact isClosed_singleton.preimage hB
  · refine ContinuousOn.div_const (fun p hp => ?_) _
    exact ((Complex.continuousAt_arg (hs fun h => hp ((hC p).2 h))).comp
      (f := fun p => (dual B p : ℂ))
      (continuous_subtype_val.comp hB).continuousAt).continuousWithinAt
  rintro _ ⟨a, rfl⟩ N hN
  have hN' : B.toFun ⁻¹' N ∈ 𝓝 (a, (0 : ℝ)) :=
    B.toFun.continuous.continuousAt.preimage_mem_nhds (by rwa [B.zero])
  rw [nhds_prod_eq, Filter.mem_prod_iff] at hN'
  obtain ⟨V', hV', J, hJ, hVJ⟩ := hN'
  obtain ⟨V, hVV', hV, haV, hVc⟩ := locallyConnectedSpace_iff_subsets_isOpen_isConnected.1
    ‹_› a V' hV'
  obtain ⟨ε, hε, hεJ⟩ := Metric.mem_nhds_iff.1 (Filter.inter_mem hJ
    (Ioo_mem_nhds (neg_lt_zero.2 one_pos) one_pos))
  rw [Real.ball_eq_Ioo, zero_sub, zero_add] at hεJ
  -- the part of the collar over the neighbourhood `V` and over a set `A` of heights
  let W (A : Set ℝ) : Set M := B.toFun '' (V ×ˢ A)
  have hW {A : Set ℝ} (hA : IsOpen A) : IsOpen (W A) :=
    B.isOpenEmbedding.isOpenMap _ (hV.prod hA)
  have hWc {A : Set ℝ} (hA : IsPreconnected A) : IsPreconnected (W A) :=
    (hVc.isPreconnected.prod hA).image _ B.toFun.continuous.continuousOn
  have hcl {A : Set ℝ} (hA : 0 ∈ closure A) : f a ∈ closure (W A) := by
    rw [← B.zero]
    refine image_closure_subset_closure_image B.toFun.continuous ⟨(a, 0), ?_, rfl⟩
    rw [closure_prod_eq]
    exact ⟨subset_closure haV, hA⟩
  -- the arguments of the dual map on the two sides
  have hpos (q : F) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
      Complex.arg (dual B (B.toFun (q, t))) = π * t - π := by
    rw [hd q ⟨by linarith [ht.1], ht.2⟩, ← div_one (-_), ← div_neg_eq_neg_div', ← hexp,
      ← Circle.exp_sub, Circle.arg_exp] <;> nlinarith [ht.1, ht.2]
  have hneg (q : F) {t : ℝ} (ht : t ∈ Ioc (-1 : ℝ) 0) :
      Complex.arg (dual B (B.toFun (q, t))) = π * t + π := by
    rw [hd q ⟨ht.1, by linarith [ht.2]⟩, ← mul_neg_one, ← hexp, ← Circle.exp_add,
      Circle.arg_exp] <;> nlinarith [ht.1, ht.2]
  refine ⟨W (Ioo (-ε) ε), W (Ioo 0 ε), W (Ioo (-ε) 0),
    fun p => 1 / 2 + Complex.arg (-dual B p : Circle) / (2 * π), hW isOpen_Ioo, ?_, ?_,
    hW isOpen_Ioo, hW isOpen_Ioo, hWc isPreconnected_Ioo, hWc isPreconnected_Ioo, ?_, ?_, hcl ?_,
    hcl ?_, ?_, ?_, ?_⟩
  · exact ⟨(a, 0), ⟨haV, neg_lt_zero.2 hε, hε⟩, B.zero a⟩
  · rintro _ ⟨⟨q, t⟩, ⟨hq, ht⟩, rfl⟩
    exact hVJ ⟨hVV' hq, (hεJ ht).1⟩
  · refine (disjoint_image_iff B.isOpenEmbedding.injective).2 (disjoint_prod.2 (Or.inr ?_))
    exact disjoint_left.2 fun t h h' => h.1.not_gt h'.2
  · have hf (q : F) (t : ℝ) : B.toFun (q, t) ∈ range f ↔ t = 0 := by
      constructor
      · rintro ⟨b, hb⟩
        rw [← B.zero] at hb
        exact (congrArg Prod.snd (B.isOpenEmbedding.injective hb)).symm
      · rintro rfl
        exact ⟨q, (B.zero q).symm⟩
    ext p
    constructor
    · rintro (⟨⟨q, t⟩, ⟨hq, ht⟩, rfl⟩ | ⟨⟨q, t⟩, ⟨hq, ht⟩, rfl⟩)
      · exact ⟨⟨_, ⟨hq, (neg_lt_zero.2 hε).trans ht.1, ht.2⟩, rfl⟩,
          fun h => ht.1.ne' ((hf q t).1 h)⟩
      · exact ⟨⟨_, ⟨hq, ht.1, ht.2.trans hε⟩, rfl⟩, fun h => ht.2.ne ((hf q t).1 h)⟩
    · rintro ⟨⟨⟨q, t⟩, ⟨hq, ht⟩, rfl⟩, h⟩
      rcases lt_trichotomy t 0 with h' | h' | h'
      · exact Or.inr ⟨_, ⟨hq, ht.1, h'⟩, rfl⟩
      · exact absurd ((hf q t).2 h') h
      · exact Or.inl ⟨_, ⟨hq, h', ht.2⟩, rfl⟩
  · rw [closure_Ioo hε.ne]
    exact ⟨le_rfl, hε.le⟩
  · rw [closure_Ioo (neg_lt_zero.2 hε).ne]
    exact ⟨(neg_lt_zero.2 hε).le, le_rfl⟩
  · refine continuousOn_const.add (ContinuousOn.div_const ?_ _)
    rintro _ ⟨⟨q, t⟩, ⟨hq, ht⟩, rfl⟩
    have ht := (hεJ ht).2
    refine ((Complex.continuousAt_arg (hs fun h => ?_)).comp
      (f := fun p => ((-dual B p : Circle) : ℂ))
      (continuous_subtype_val.comp hB.neg).continuousAt).continuousWithinAt
    rw [hd q ht, neg_neg] at h
    have h := congrArg (fun z : Circle => Complex.arg z) h
    rw [← hexp, Circle.arg_exp, Circle.arg_exp] at h <;> nlinarith [ht.1, ht.2]
  · rintro _ ⟨⟨q, t⟩, ⟨hq, ht⟩, rfl⟩
    have h1 := (hεJ ⟨(neg_lt_zero.2 hε).trans ht.1, ht.2⟩).2
    simp only
    rw [hpos q ⟨ht.1, h1.2⟩, hd q h1, neg_neg, Circle.arg_exp]
    · field_simp
      ring
    all_goals nlinarith [h1.1, h1.2]
  · rintro _ ⟨⟨⟨q, t⟩, ⟨hq, ht⟩, rfl⟩, h⟩
    have h1 := (hεJ ht).2
    have h2 : t ≤ 0 := le_of_not_gt fun h' => h ⟨_, ⟨hq, h', ht.2⟩, rfl⟩
    simp only
    rw [hneg q ⟨h1.1, h2⟩, hd q h1, neg_neg, Circle.arg_exp]
    · field_simp
      ring
    all_goals nlinarith [h1.1, h1.2]

end Published2.Links.CutCrossing
