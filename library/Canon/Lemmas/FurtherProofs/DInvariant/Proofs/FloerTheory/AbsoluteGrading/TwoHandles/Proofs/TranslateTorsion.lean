import Canon.Lemmas.FloerTheory.AbsoluteGrading.Invariant.Laws
import Canon.Lemmas.FloerTheory.AbsoluteGrading.Periodic.DegreeBoundary
import Canon.Lemmas.FloerTheory.AbsoluteGrading.TwoHandles.TranslateRegions
import Canon.Lemmas.FloerAnalysis.CLS.IndexShift
import Canon.Lemmas.FloerAnalysis.CONT.DiagramPushforward
import Canon.Lemmas.FloerAnalysis.HS.SlideCrossings
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.AbsoluteGrading.TwoHandles.EulerTurns
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerAnalysis.BP.FingerMeasures

/-!
# Torsion excludes the finger

Let an isotopy carry a lower circle of a pointed diagram onto an upper one, and let an integer
function be constant off the two circles, zero near the other circles and on an open set about the
basepoint that the carried circle does not enter, with opposite jumps across the two.  Against a
section with zeros in that set the two circles turn equally, so the function has no Euler measure.
It is the domain of a class from any generator to itself, so at a generator with torsion its point
measure is zero: of the four values at the crossing in the generator two opposite ones are one
and minus one.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.exists_class_of_jumps`: classes with given
  jumps in every genus.
* `FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.mem_closure_of_pointMeasureAt_eq_zero`: the
  values at a crossing.
* `FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.eulerMeasure_eq_zero_of_translate`: no Euler
  measure.
* `FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.exists_crossing_values_of_isTorsionAt`: both
  values next to one crossing. -/

open scoped Manifold ContDiff Topology Real

open Set Function Filter Metric FloerAnalysis FurtherProofs.DInvariant.FloerAnalysis HeegaardFloer
  HeegaardFloer.CurveFamily

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading

open _root_.FloerTheory.AbsoluteGrading

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {d : ℕ}
  {a b : Fin d → Circle → S}

omit [RiemannSurface S] in
/-- A function with one value near a point of a curve does not jump there. -/
theorem hasJump_zero_of_eventually {f : S → ℤ} {c : Circle → S} {θ : ℝ} {v : ℤ}
    (h : ∀ᶠ y in 𝓝 (c (Circle.exp θ)), f y = v) : HasJump f c θ 0 := by
  filter_upwards [((tendsto_sidePoint c θ).eventually h).filter_mono nhdsWithin_le_nhds,
    (((tendsto_sidePoint c θ).comp (continuous_neg.tendsto' (0 : ℝ) 0 neg_zero)).eventually
      h).filter_mono nhdsWithin_le_nhds] with r h₁ h₂
  simp only [Function.comp_apply] at h₂
  rw [h₁, h₂, sub_self]

/-- **Classes with given jumps** up to a constant, in every genus. -/
theorem exists_class_of_jumps {g : ℕ} (hS : Surface.IsOfType S g 0 0)
    (hd : 2 ≤ d ∨ (d = 1 ∧ g ≤ 1)) (ha : IsCurveFamily a) (hb : IsCurveFamily b)
    (hab : Crosses a b) {x y : SymmetricProductSpace S d} {s t s' t' : Fin d → ℝ}
    (hs : SymmetricProductSpace.mk (fun k => a k (Circle.exp (s k))) = x)
    (ht : SymmetricProductSpace.mk (fun k => a k (Circle.exp (t k))) = y)
    (hs' : SymmetricProductSpace.mk (fun k => b k (Circle.exp (s' k))) = y)
    (ht' : SymmetricProductSpace.mk (fun k => b k (Circle.exp (t' k))) = x)
    {f : S → ℤ} (hf : ∀ p ∈ offCurves (range ∘ a) (range ∘ b), ∀ᶠ z in 𝓝 p, f z = f p)
    (hja : ∀ k θ, (∀ j, a k (Circle.exp θ) ∉ range (b j)) →
      HasJump f (a k) θ (crossCount θ (s k) (t k)))
    (hjb : ∀ k θ, (∀ j, b k (Circle.exp θ) ∉ range (a j)) →
      HasJump f (b k) θ (crossCount θ (s' k) (t' k))) :
    ∃ (φ : WhitneyClass (torus (range ∘ a)) (torus (range ∘ b)) x y) (c : ℤ),
      IsDomain (range ∘ a) (range ∘ b) φ fun p => f p + c := by
  rcases hd with hd | ⟨rfl, hg⟩
  · have := hS.compactSpace
    have := hS.connectedSpace
    have : Nonempty S := ⟨a ⟨0, by omega⟩ 1⟩
    obtain ⟨φ, hφ⟩ := exists_isDomain_of_jumps ha hb hab hd hs ht hs' ht' hf hja hjb
    exact ⟨φ, 0, hφ.congr fun p _ => (add_zero (f p)).symm⟩
  · have : Nonempty S := ⟨a 0 1⟩
    exact exists_isDomain_add_of_smallGenus hS hg ha hb hab hs ht hs' ht' hf hja hjb

/-- **The values at a crossing of point measure zero.**  When the jumps across the two circles are
one or minus one, two opposite quarters have the values one and minus one. -/
theorem mem_closure_of_pointMeasureAt_eq_zero (ha : IsCurveFamily a) (hb : IsCurveFamily b)
    (hab : Crosses a b) {f : S → ℤ}
    (hf : ∀ z ∉ (⋃ k, range (a k)) ∪ ⋃ k, range (b k),
      ∀ w ∈ connectedComponentIn ((⋃ k, range (a k)) ∪ ⋃ k, range (b k))ᶜ z, f w = f z)
    {i j : Fin d} {p : S} (hpa : p ∈ range (a i)) (hpb : p ∈ range (b j)) {ε k : ℤ}
    (hε : ε.natAbs = 1) (hk : k.natAbs = 1)
    (hja : ∀ θ, (∀ l, a i (Circle.exp θ) ∉ range (b l)) → HasJump f (a i) θ ε)
    (hjb : ∀ θ, (∀ l, b j (Circle.exp θ) ∉ range (a l)) → HasJump f (b j) θ k)
    (h0 : pointMeasureAt (range ∘ a) (range ∘ b) f p = 0) :
    p ∈ closure (offCurves (range ∘ a) (range ∘ b) ∩ {y | f y = 1}) ∧
      p ∈ closure (offCurves (range ∘ a) (range ∘ b) ∩ {y | f y = -1}) := by
  obtain ⟨u, rfl⟩ := hpa
  obtain ⟨θ, rfl⟩ := Circle.exp_surjective u
  obtain ⟨w, hw⟩ := hpb
  obtain ⟨φ, rfl⟩ := Circle.exp_surjective w
  obtain ⟨r, σ, Ψ, hr, -, -, -, hΨ, -, hpar, hparb, hax⟩ := exists_straightening_crossing
    (n := 1) one_ne_zero ha hb hab ha.contMDiff hb.contMDiff hw.symm (U := univ) Filter.univ_mem
  have hc := CornerChart.isCrossingChart_onUniv hΨ.target_eq hΨ.mem_source hΨ.map_self hax
  set q : ZMod 4 → ℤ := fun l => f (quadrantPoint (CornerChart.onUniv Ψ) l) with hq
  have hsum : q 0 + q 1 + q 2 + q 3 = 0 := by
    rw [BP.pointMeasureAt_eq_of_chart (a := range ∘ a) (b := range ∘ b) hf hc,
      div_eq_zero_iff, or_iff_left (by norm_num)] at h0
    rw [show (Finset.univ : Finset (ZMod 4)) = {0, 1, 2, 3} from rfl,
      Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton, ← add_assoc, ← add_assoc] at h0
    exact_mod_cast h0
  -- the jumps along the first circle
  have hoff : ∀ t : ℝ, |t - θ| < r → t ≠ θ → ∀ l, a i (Circle.exp t) ∉ range (b l) := by
    intro t ht hne l hl
    have hu : |(t - θ) / r| < 1 := by rwa [abs_div, abs_of_pos hr, div_lt_one hr]
    have ht' : (((t - θ) / r : ℝ) : ℂ) ∈ Ψ.target := by
      rw [hΨ.target_eq]
      simpa only [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs] using hu
    have he : Ψ.symm (((t - θ) / r : ℝ) : ℂ) = a i (Circle.exp t) := by
      rw [hpar _ hu, mul_div_cancel₀ _ hr.ne', add_sub_cancel]
    have hre := (hax _ (Ψ.map_target ht')).2.1 (he ▸ mem_iUnion.2 ⟨l, hl⟩)
    rw [Ψ.right_inv ht', Complex.ofReal_re] at hre
    rcases div_eq_zero_iff.1 hre with h | h
    exacts [hne (sub_eq_zero.1 h), hr.ne' h]
  obtain ⟨hright, hleft⟩ := DomainBoundary.eventually_hasJump_crossing ha hb hf hΨ hr hpar hax
  have hnear : ∀ᶠ t in 𝓝 θ, |t - θ| < r := by
    filter_upwards [Metric.ball_mem_nhds θ hr] with t ht
    rwa [Metric.mem_ball, Real.dist_eq] at ht
  have h03 : q 0 - q 3 = ε := by
    obtain ⟨t, ⟨h1, h2⟩, ht⟩ :=
      ((hright.and (hnear.filter_mono nhdsWithin_le_nhds)).and self_mem_nhdsWithin).exists
    exact h1.unique (hja t (hoff t h2 (ne_of_gt ht)))
  have h12 : q 1 - q 2 = ε := by
    obtain ⟨t, ⟨h1, h2⟩, ht⟩ :=
      ((hleft.and (hnear.filter_mono nhdsWithin_le_nhds)).and self_mem_nhdsWithin).exists
    exact h1.unique (hja t (hoff t h2 (ne_of_lt ht)))
  -- the values on either side of the second circle
  have h01 : (q 0 - q 1).natAbs = 1 := by
    have hhalf : |(1 / 2 : ℝ)| < 1 := by norm_num
    have hI : (((1 / 2 : ℝ) : ℂ) * Complex.I) ∈ Ψ.target := by
      rw [hΨ.target_eq, mem_ball_zero_iff, norm_mul, Complex.norm_I, mul_one, Complex.norm_real]
      exact hhalf
    set y := Ψ.symm (((1 / 2 : ℝ) : ℂ) * Complex.I) with hy
    have hyb : y = b j (Circle.exp (φ + σ * (1 / 2))) := hparb _ hhalf
    have hyΨ : Ψ y = ((1 / 2 : ℝ) : ℂ) * Complex.I := Ψ.right_inv hI
    have hys : y ∈ Ψ.source := Ψ.map_target hI
    have hya : y ∉ ⋃ l, range (a l) := fun h => by
      have := (hax y hys).1.1 h
      rw [hyΨ] at this
      simp at this
    set N : Set S := Ψ.source ∩ Ψ ⁻¹' {z | 0 < z.im} ∩ ⋂ l ∈ {l | l ≠ j}, (range (b l))ᶜ
    have hNopen : IsOpen N := (Ψ.isOpen_inter_preimage
      (isOpen_lt continuous_const Complex.continuous_im)).inter
      ((Set.toFinite _).isOpen_biInter fun l _ => (hb.isClosed_range l).isOpen_compl)
    have hyN : y ∈ N := by
      refine ⟨⟨hys, by simp [hyΨ]⟩, mem_iInter₂.2 fun l hl h => ?_⟩
      exact disjoint_left.1 (hb.disjoint hl) h ⟨_, hyb.symm⟩
    have hval : ∀ x ∈ N, ∀ l : ZMod 4, Ψ x ∈ HeegaardFloer.sector l → f x = q l := by
      intro x hx l hl
      have h := CornerChart.apply_eq_quadrantPoint hf hc hl
      rwa [CornerChart.onUniv_symm_apply, Ψ.left_inv hx.1.1] at h
    have hball : ∀ x ∈ N, ‖Ψ x‖ < 1 := fun x hx => by
      have := Ψ.map_source hx.1.1
      rwa [hΨ.target_eq, mem_ball_zero_iff] at this
    rw [natAbs_sub_of_hasCircleJump (hb.injective j) (hb.contMDiff j) (hb.velocity_ne_zero j)
      (isClosed_iUnion_of_finite ha.isClosed_range)
      (hasCircleJump_of_forall_hasJump fun t ht => hjb t fun l hl => ht (mem_iUnion.2 ⟨l, hl⟩))
      (by omega) (hyb ▸ hya) (g := fun x => (Ψ x).re) (hNopen.mem_nhds (hyb ▸ hyN))
      (fun x hx hx0 => ?_) (fun x hx hx0 => hval x hx 0 ?_) fun x hx hx0 => hval x hx 1 ?_]
    · exact hk
    · obtain ⟨l, hl⟩ := mem_iUnion.1 ((hax x hx.1.1).2.2 hx0)
      by_contra hne
      exact mem_iInter₂.1 hx.2 l (fun e => hne (e ▸ hl)) hl
    · exact (Manifold3.mem_sector_iff 0 _).2
        ⟨hball x hx, by simpa using hx0, by simpa using (show 0 < (Ψ x).im from hx.1.2)⟩
    · refine (Manifold3.mem_sector_iff 1 _).2 ⟨hball x hx, ?_, ?_⟩
      · simpa [show (1 : ZMod 4).val = 1 from rfl] using hx0
      · simpa [show (1 : ZMod 4).val = 1 from rfl] using (show 0 < (Ψ x).im from hx.1.2)
  -- every value of a quarter is next to the crossing
  have hcl : ∀ l v, q l = v →
      a i (Circle.exp θ) ∈ closure (offCurves (range ∘ a) (range ∘ b) ∩ {y | f y = v}) := by
    intro l v hv
    refine mem_closure_iff_nhds.2 fun O hO => ?_
    have hcont : ContinuousAt Ψ.symm (0 : ℂ) :=
      Ψ.continuousAt_symm (hΨ.target_eq ▸ mem_ball_self one_pos)
    have h0 : Ψ.symm 0 = a i (Circle.exp θ) := by
      rw [← hΨ.map_self, Ψ.left_inv hΨ.mem_source]
    obtain ⟨ρ, hρ, hρO⟩ := Metric.mem_nhds_iff.1 (hcont.preimage_mem_nhds (h0.symm ▸ hO))
    obtain ⟨z, hz, hzρ⟩ := Isotopy.exists_sector_point l hρ
    have hval := CornerChart.apply_eq_quadrantPoint hf hc hz
    rw [CornerChart.onUniv_symm_apply] at hval
    have hzc := hc.cornerSet_subset l ⟨z, hz, rfl⟩
    rw [← compl_eq_univ_sdiff] at hzc
    exact ⟨Ψ.symm z, hρO hzρ, hzc, hval.trans hv⟩
  obtain ⟨⟨l, hl⟩, l', hl'⟩ : (∃ l, q l = 1) ∧ ∃ l, q l = -1 := by
    have h : (q 0 = 1 ∧ q 2 = -1) ∨ (q 0 = -1 ∧ q 2 = 1) ∨ (q 1 = 1 ∧ q 3 = -1) ∨
        (q 1 = -1 ∧ q 3 = 1) := by omega
    rcases h with ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩
    exacts [⟨⟨0, h⟩, 2, h'⟩, ⟨⟨2, h'⟩, 0, h⟩, ⟨⟨1, h⟩, 3, h'⟩, ⟨⟨3, h'⟩, 1, h⟩]
  exact ⟨hcl l 1 hl, hcl l' (-1) hl'⟩

/-- **No Euler measure between a circle and its translate.**  A function on the regions that
jumps only across one circle of each family, oppositely, and vanishes on an open set that the
isotopy carrying one to the other leaves alone has Euler measure zero. -/
theorem eulerMeasure_eq_zero_of_translate [CompactSpace S] [ConnectedSpace S]
    (ha : ∀ k, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (a k))
    (hb : ∀ k, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (b k))
    (hfa : IsCurveFamily a) (hfb : IsCurveFamily b) (hab : Crosses a b) {f : S → ℤ}
    (hf : ∀ R ∈ regions (range ∘ a) (range ∘ b), ∀ s ∈ R, f s = regionValue f R)
    {i j : Fin d} {K : Set S} (A : Isotopy.AmbientIsotopy 𝓘(ℝ, ℂ) K) (hA : A.map 1 ∘ a i = b j)
    {U : Set S} (hU : IsOpen U) {z : S} (hzU : z ∈ U)
    (hz : z ∈ offCurves (range ∘ a) (range ∘ b)) (hU0 : ∀ y ∈ U, f y = 0)
    (htrack : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t, A.map s (a i t) ∉ U) {ε : ℤ}
    (hja : ∀ k θ, (∀ l, a k (Circle.exp θ) ∉ range (b l)) →
      HasJump f (a k) θ (if k = i then ε else 0))
    (hjb : ∀ k θ, (∀ l, b k (Circle.exp θ) ∉ range (a l)) →
      HasJump f (b k) θ (if k = j then -ε else 0)) :
    eulerMeasure (range ∘ a) (range ∘ b) f = 0 := by
  obtain ⟨σ, Z, hσ, hσ0, hZ⟩ := exists_section_zeros_subset
    (hU.inter (isOpen_offCurves hfa.isClosed_range hfb.isClosed_range)) ⟨z, hzU, hz⟩
  have h := four_mul_eulerMeasure_eq hfa hfb hab
    (fun k => (ha k).contMDiff.comp contMDiff_circleExp)
    (fun k => (hb k).contMDiff.comp contMDiff_circleExp) hf hσ hσ0
    (hZ.trans inter_subset_right) (fun q hq => hU0 q (hZ hq).1) hja hjb
  have ht : circleTurning σ (a i) = circleTurning σ (b j) := by
    rw [← hA]
    exact circleTurning_ambientIsotopy hσ A (ha i).contMDiff (hfa.velocity_ne_zero i)
      fun s hs t => hσ0 _ fun e => htrack s hs t (hZ e).1
  simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true, ht, neg_mul,
    add_neg_cancel, Int.cast_zero] at h
  linarith

/-- **Torsion excludes the finger.**  A function that is constant off a lower circle and the upper
one to which an isotopy carries it, with opposite unit jumps, and zero near the other circles and
on an open set about the basepoints off the track, takes the values one and minus one next to one
crossing, as soon as some generator has torsion. -/
theorem exists_crossing_values_of_isTorsionAt {B : PointedDiagram} (hk : B.k = 1)
    {θ : B.Generator} (ht : IsTorsionAt B θ) {i j : Fin B.d}
    (hbc : ∀ l, l ≠ j → Disjoint (range (B.lower i)) (range (B.upper l)))
    (hcb : ∀ l, l ≠ i → Disjoint (range (B.lower l)) (range (B.upper j)))
    {K : Set B.Surface} (A : Isotopy.AmbientIsotopy 𝓘(ℝ, ℂ) K)
    (hA : A.map 1 '' range (B.lower i) = range (B.upper j))
    {U : Set B.Surface} (hU : IsOpen U) (hwU : ∀ m, B.w m ∈ U)
    (htrack : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t, A.map s (B.lower i t) ∉ U) {P : B.Surface → ℤ}
    (hP : ∀ p ∉ range (B.lower i) ∪ range (B.upper j), ∀ᶠ y in 𝓝 p, P y = P p)
    (hPU : ∀ y ∈ U, P y = 0) (hPb : ∀ l, l ≠ i → ∀ t, P (B.lower l t) = 0) {ε : ℤ}
    (hε : ε.natAbs = 1)
    (hjb : ∀ s, B.lower i (Circle.exp s) ∉ range (B.upper j) → HasJump P (B.lower i) s ε)
    (hjc : ∀ s, A.map 1 (B.lower i (Circle.exp s)) ∉ range (B.lower i) →
      HasJump P (A.map 1 ∘ B.lower i) s (-ε)) :
    ∃ x ∈ range (B.lower i) ∩ range (B.upper j),
      x ∈ closure ((range (B.lower i) ∪ range (B.upper j))ᶜ ∩ {y | P y = 1}) ∧
        x ∈ closure ((range (B.lower i) ∪ range (B.upper j))ᶜ ∩ {y | P y = -1}) := by
  classical
  have := SmoothEmbedding.isManifold_real B.Surface
  have : Subsingleton (Fin B.k) := by rw [hk]; infer_instance
  have : CompactSpace B.Surface := B.isOfType.compactSpace
  have : ConnectedSpace B.Surface := B.isOfType.connectedSpace
  set c : Circle → B.Surface := A.map 1 ∘ B.lower i with hcdef
  set b' : Fin B.d → Circle → B.Surface := Function.update B.upper j c with hb'def
  have hbj : b' j = c := Function.update_self ..
  have hrc : range c = range (B.upper j) := by rw [hcdef, range_comp, hA]
  have hr : range ∘ b' = range ∘ B.upper := funext fun k => by
    rcases eq_or_ne k j with rfl | hkj
    · simp [hb'def, hrc]
    · simp [hb'def, hkj]
  have hr' : ∀ k, range (b' k) = range (B.upper k) := congrFun hr
  have hdis : Pairwise fun k l => Disjoint (range (b' k)) (range (b' l)) := fun k l hkl => by
    show Disjoint (range (b' k)) (range (b' l))
    rw [hr', hr']
    exact B.upper_disjoint hkl
  have hemb : ∀ k, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (b' k) := fun k => by
    rcases eq_or_ne k j with rfl | hkj
    · rw [hbj, hcdef]
      exact isSmoothEmbedding_comp_surfaceDiffeomorph (A.map 1) (B.lower_isSmoothEmbedding i)
    · rw [hb'def, Function.update_of_ne hkj]
      exact B.upper_isSmoothEmbedding k
  have ha := B.isCurveFamily_lower
  have hb : IsCurveFamily b' := Diag.isCurveFamily_of_isSmoothEmbedding hemb hdis
  have hab : Crosses B.lower b' := fun k l _ _ hkl => FloerAnalysis.HS.transverse_of_range_eq
    (B.lower_isSmoothEmbedding k) (B.upper_isSmoothEmbedding l) (hemb l) (hr' l) (B.crosses k l) hkl
  have hAeq : A.map 1 ∘ B.lower i = b' j := hbj.symm
  -- the regions and the jumps
  have hloc : ∀ p ∈ offCurves (range ∘ B.lower) (range ∘ b'), ∀ᶠ z in 𝓝 p, P z = P p := by
    intro p hp
    refine hP p fun h => hp ?_
    rw [← hr' j] at h
    exact h.imp (fun h => mem_iUnion.2 ⟨i, h⟩) fun h => mem_iUnion.2 ⟨j, h⟩
  have hconst : ∀ z ∉ (⋃ k, range (B.lower k)) ∪ ⋃ k, range (b' k), ∀ w ∈ connectedComponentIn
      ((⋃ k, range (B.lower k)) ∪ ⋃ k, range (b' k))ᶜ z, P w = P z := fun z hz w hw =>
    FloerTheory.AbsoluteGrading.eq_of_isPreconnected isPreconnected_connectedComponentIn
      (fun x hx => hloc x (connectedComponentIn_subset _ _ hx)) hw (mem_connectedComponentIn hz)
  have hregions : ∀ R ∈ regions (range ∘ B.lower) (range ∘ b'), ∀ s ∈ R,
      P s = regionValue P R := by
    rintro R ⟨p, hp, rfl⟩ s hs
    have hne : (connectedComponentIn (offCurves (range ∘ B.lower) (range ∘ b')) p).Nonempty :=
      ⟨s, hs⟩
    rw [regionValue, dif_pos hne]
    exact FloerTheory.AbsoluteGrading.eq_of_isPreconnected isPreconnected_connectedComponentIn
      (fun x hx => hloc x (connectedComponentIn_subset _ _ hx)) hs hne.some_mem
  have hja : ∀ k s, (∀ l, B.lower k (Circle.exp s) ∉ range (b' l)) →
      HasJump P (B.lower k) s (if k = i then ε else 0) := by
    intro k s hks
    rcases eq_or_ne k i with rfl | hki
    · rw [if_pos rfl]
      exact hjb s (hr' j ▸ hks j)
    · rw [if_neg hki]
      refine hasJump_zero_of_eventually (hP _ ?_)
      rintro (h | h)
      · exact disjoint_left.1 (B.lower_disjoint hki) (mem_range_self _) h
      · exact hks j ((hr' j).symm ▸ h)
  have hjb' : ∀ k s, (∀ l, b' k (Circle.exp s) ∉ range (B.lower l)) →
      HasJump P (b' k) s (if k = j then -ε else 0) := by
    intro k s hks
    rcases eq_or_ne k j with rfl | hkj
    · rw [if_pos rfl, hbj]
      exact hjc s (by simpa [hbj, hcdef] using hks i)
    · rw [if_neg hkj]
      refine hasJump_zero_of_eventually (hP _ ?_)
      rintro (h | h)
      · exact hks i h
      · exact disjoint_left.1 (hdis hkj) (mem_range_self _) ((hr' j).symm ▸ h)
  obtain ⟨m⟩ : Nonempty (Fin B.k) := ⟨⟨0, by omega⟩⟩
  have hwoff : B.w m ∈ offCurves (range ∘ B.lower) (range ∘ b') := by
    rw [hr]
    exact B.w_notMem m
  have he : eulerMeasure (range ∘ B.lower) (range ∘ b') P = 0 :=
    eulerMeasure_eq_zero_of_translate B.lower_isSmoothEmbedding hemb ha hb hab hregions A hAeq hU
      (hwU m) hwoff hPU htrack hja hjb'
  -- the class with this domain
  obtain ⟨p, hp, hpθ⟩ := θ.2.1
  obtain ⟨p', hp', hp'θ⟩ := θ.2.2
  choose u hu using fun k => show p k ∈ range (B.lower k) from hp k
  choose u' hu' using fun k => show p' k ∈ range (b' k) from (hr' k).symm ▸ hp' k
  choose s hs using fun k => Circle.exp_surjective (u k)
  choose s' hs' using fun k => Circle.exp_surjective (u' k)
  set N : Fin B.d → ℤ := fun k => if k = i then ε else 0 with hN
  set N' : Fin B.d → ℤ := fun k => if k = j then -ε else 0 with hN'
  have hexp : ∀ (t : ℝ) (n : ℤ), Circle.exp (t + n * (2 * π)) = Circle.exp t := fun t n => by
    rw [Circle.exp_add, Circle.exp_int_mul_two_pi, mul_one]
  have hcount : ∀ (t r : ℝ) (n : ℤ), crossCount r t (t + n * (2 * π)) = n := fun t r n => by
    rw [crossCount_add_int_mul, crossCount, sub_self, zero_add]
  have hmk : SymmetricProductSpace.mk (fun k => B.lower k (Circle.exp (s k))) = θ.1 := by
    simp only [hs, hu]
    exact hpθ
  have hmk' : SymmetricProductSpace.mk (fun k => b' k (Circle.exp (s' k))) = θ.1 := by
    simp only [hs', hu']
    exact hp'θ
  have hd1 : 2 ≤ B.d ∨ (B.d = 1 ∧ B.genus ≤ 1) := by
    have := B.d_add_one
    have := i.isLt
    omega
  obtain ⟨φ, c₀, hφ⟩ := exists_class_of_jumps B.isOfType hd1 ha hb hab hmk
    (t := fun k => s k + N k * (2 * π)) (by simpa only [hexp] using hmk) hmk'
    (t' := fun k => s' k + N' k * (2 * π)) (by simpa only [hexp] using hmk') hloc
    (fun k r h => by rw [hcount]; exact hja k r h) fun k r h => by rw [hcount]; exact hjb' k r h
  rw [hr] at he hregions
  obtain ⟨φ, hφ⟩ : ∃ φ' : WhitneyClass (torus (range ∘ B.lower)) (torus (range ∘ B.upper)) θ.1 θ.1,
      IsDomain (range ∘ B.lower) (range ∘ B.upper) φ' fun q => P q + c₀ := by
    revert φ
    rw [hr]
    exact fun φ h => ⟨φ, h⟩
  obtain ⟨μ, hμ, -⟩ := DiagramClasses.existsUnique_hasClassMaslovIndex B.isCurveFamily_lower
    B.isCurveFamily_upper B.crosses φ
  have hw' : ∀ l, IsClassMultiplicity (range ∘ B.lower) (range ∘ B.upper) (B.w l) φ c₀ := fun l =>
    (hφ (B.w l) (B.w_notMem l) c₀).2 (by
      show c₀ = P (B.w l) + c₀
      rw [hPU _ (hwU l), zero_add])
  have hμ0 : maslovDifference μ (fun _ : Fin B.k => c₀) = 0 := ht _ ⟨φ, μ, _, hμ, hw', rfl⟩
  rw [maslovDifference, Finset.sum_eq_single_of_mem m (Finset.mem_univ m) fun l _ hl =>
    absurd (Subsingleton.elim l m) hl, sub_eq_zero] at hμ0
  have hidx := B.maslovIndex_eq_measures θ θ hμ hφ
  rw [FloerAnalysis.eulerMeasure_add_const B.isCurveFamily_lower B.isCurveFamily_upper B.crosses
      B.contMDiff_lower B.contMDiff_upper hregions,
    pointMeasure_add_const P c₀ fun q => B.isCrossing_of_mem_points θ, he,
    B.isOfType.eulerCharacteristic_eq_of_punctured, hμ0] at hidx
  have hdg : (B.d : ℚ) + 1 = B.genus + B.k := by exact_mod_cast B.d_add_one
  rw [hk] at hdg
  push_cast at hidx hdg
  have hpm : pointMeasure (range ∘ B.lower) (range ∘ B.upper) P θ.1 = 0 := by
    linear_combination (-1 / 2 : ℚ) * hidx - (c₀ : ℚ) * hdg
  -- only the point on the two circles has a point measure
  rw [← hpθ, IND.pointMeasure_mk] at hpm
  have hpu : ∀ k, ∃ l, p k ∈ range (B.upper l) := fun k => by
    obtain ⟨τ, hτ⟩ := (SymmetricProductSpace.mk_eq_mk_iff _ _).1 (hp'θ.trans hpθ.symm)
    exact ⟨τ k, (congrFun hτ k) ▸ hp' (τ k)⟩
  have hzero : ∀ k, k ≠ i → pointMeasureAt (range ∘ B.lower) (range ∘ B.upper) P (p k) = 0 := by
    intro k hki
    obtain ⟨l, hl⟩ := hpu k
    have hlj : l ≠ j := fun e => disjoint_left.1 (hcb k hki) (hp k) (e ▸ hl)
    have hoff : p k ∉ range (B.lower i) ∪ range (B.upper j) := by
      rintro (h | h)
      exacts [disjoint_left.1 (B.lower_disjoint hki) (hp k) h,
        disjoint_left.1 (B.upper_disjoint hlj) hl h]
    refine BP.pointMeasureAt_eq_zero B (fun x hx => hP x fun h => hx ?_)
      ⟨mem_iUnion.2 ⟨k, hp k⟩, mem_iUnion.2 ⟨l, hl⟩⟩ ?_
    · exact h.imp (fun h => mem_iUnion.2 ⟨i, h⟩) fun h => mem_iUnion.2 ⟨j, h⟩
    · filter_upwards [hP _ hoff] with y hy
      rw [hy, ← hu k, hPb k hki]
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i) fun k _ hki => hzero k hki] at hpm
  have hpj : p i ∈ range (B.upper j) := by
    obtain ⟨l, hl⟩ := hpu i
    rcases eq_or_ne l j with rfl | hlj
    exacts [hl, absurd hl (disjoint_left.1 (hbc l hlj) (hp i))]
  rw [← hr] at hpm
  obtain ⟨h1, h2⟩ := mem_closure_of_pointMeasureAt_eq_zero ha hb hab hconst (hp i)
    ((hr' j).symm ▸ hpj) hε (k := -ε) (by rwa [Int.natAbs_neg])
    (fun s h => by simpa using hja i s h) (fun s h => by simpa using hjb' j s h) hpm
  have hsub : offCurves (range ∘ B.lower) (range ∘ b') ⊆
      (range (B.lower i) ∪ range (B.upper j))ᶜ := fun x hx h => hx (h.imp
    (fun h => mem_iUnion.2 ⟨i, h⟩) fun h => mem_iUnion.2 ⟨j, show x ∈ range (b' j) from
      (hr' j).symm ▸ h⟩)
  exact ⟨p i, ⟨hp i, hpj⟩, closure_mono (inter_subset_inter_left _ hsub) h1,
    closure_mono (inter_subset_inter_left _ hsub) h2⟩

end FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading
