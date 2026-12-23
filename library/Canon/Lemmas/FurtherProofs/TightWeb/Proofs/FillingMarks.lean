/-
The bundle of a filling is that of the Hopf link on the ball.
-/
import Canon.Lemmas.Manifold.EquationSystem.PositiveFactor
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.LinedMap
import Canon.Lemmas.FurtherProofs.Orbifold.Hopf.AgreeAt
import Canon.Lemmas.FurtherProofs.Orbifold.Hopf.OfFrames
import Canon.Lemmas.FurtherProofs.TightWeb.FillingBifold
import Canon.Lemmas.FurtherProofs.TightWeb.Proofs.ExistsFilling
import Canon.Lemmas.FurtherProofs.WebHomology.HopfMap
import Canon.Lemmas.FurtherProofs.WebHomology.Marked

/-!
# The marks of a filling

A manifold is cut along tori, and solid tori are glued in, two of which are the neighbourhoods of a
Hopf link in a ball.  On this ball the bundle of the filling is that of the Hopf link.

## Main result

* `FurtherProofs.TightWeb.IsHopfFilling.isMarked`
-/

open Set Filter Function Topology
open scoped Manifold ContDiff Quaternion ComplexConjugate

noncomputable section

namespace FurtherProofs.TightWeb

open Orbifold Orbifold.OrbifoldSpace

private abbrev S3 : Type := Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

/-- Two points of the three-sphere have the same angles. -/
private def SameAngles (x y : S3) : Prop :=
  ∃ c d : ℝ, 0 < c ∧ 0 < d ∧
    (sphereMap x).1 = c * (sphereMap y).1 ∧ (sphereMap x).2 = d * (sphereMap y).2

private theorem SameAngles.trans {x y z : S3} (h : SameAngles x y) (h' : SameAngles y z) :
    SameAngles x z := by
  obtain ⟨c, d, hc, hd, h1, h2⟩ := h
  obtain ⟨c', d', hc', hd', h1', h2'⟩ := h'
  refine ⟨c * c', d * d', mul_pos hc hc', mul_pos hd hd', ?_, ?_⟩
  · rw [h1, h1', Complex.ofReal_mul, mul_assoc]
  · rw [h2, h2', Complex.ofReal_mul, mul_assoc]

/-- The points of the collar. -/
private theorem exists_sphereMap_hopfCollar (z : Circle × Circle) (t : ℝ) :
    ∃ c d : ℝ, 0 < c ∧ 0 < d ∧ sphereMap (hopfCollar (z, t)) = ((c * z.1 : ℂ), (d * z.2 : ℂ)) := by
  have h1 : 0 < √(Real.exp t ^ 2 + 1) := by positivity
  refine ⟨(√(Real.exp t ^ 2 + 1))⁻¹ * Real.exp t, (√(Real.exp t ^ 2 + 1))⁻¹, by positivity,
    by positivity, Prod.ext ?_ ?_⟩ <;> apply Complex.ext <;>
      simp [sphereMap, hopfCollar, mul_assoc, Complex.exp_ofReal_re]

private theorem sameAngles_hopfCollar (z : Circle × Circle) (t t' : ℝ) :
    SameAngles (hopfCollar (z, t)) (hopfCollar (z, t')) := by
  obtain ⟨c, d, hc, hd, h⟩ := exists_sphereMap_hopfCollar z t
  obtain ⟨c', d', hc', hd', h'⟩ := exists_sphereMap_hopfCollar z t'
  refine ⟨c / c', d / d', div_pos hc hc', div_pos hd hd', ?_, ?_⟩
  · rw [h, h', ← mul_assoc, ← Complex.ofReal_mul, div_mul_cancel₀ _ hc'.ne']
  · rw [h, h', ← mul_assoc, ← Complex.ofReal_mul, div_mul_cancel₀ _ hd'.ne']

/-- Off the link the angles are those of the torus. -/
private theorem SameAngles.eq {z z' : Circle × Circle} {t t' : ℝ}
    (h : SameAngles (hopfCollar (z, t)) (hopfCollar (z', t'))) : z = z' := by
  obtain ⟨a, b, ha, hb, h1, h2⟩ := h
  obtain ⟨c, d, hc, hd, h⟩ := exists_sphereMap_hopfCollar z t
  obtain ⟨c', d', hc', hd', h'⟩ := exists_sphereMap_hopfCollar z' t'
  have key {r s : ℝ} (hr : 0 < r) (hs : 0 < s) {u v : Circle} (h : (r * u : ℂ) = s * v) :
      u = v := by
    have h3 := congrArg norm h
    rw [norm_mul, norm_mul, Circle.norm_coe, Circle.norm_coe, mul_one, mul_one,
      Complex.norm_of_nonneg hr.le, Complex.norm_of_nonneg hs.le] at h3
    rw [h3] at h
    exact Circle.ext (mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hs.ne') h)
  rw [h, h', ← mul_assoc, ← Complex.ofReal_mul] at h1 h2
  exact Prod.ext (key hc (mul_pos ha hc') h1) (key hd (mul_pos hb hd') h2)

private theorem isOpen_hopfCap : IsOpen hopfCap :=
  isOpen_lt continuous_const (by fun_prop)

private theorem continuous_sphereMap : Continuous sphereMap := by
  have h (i k : Fin 4) : Continuous fun x : S3 => (⟨x.1 i, x.1 k⟩ : ℂ) :=
    Complex.equivRealProdCLM.symm.continuous.comp (f := fun x : S3 => (x.1 i, x.1 k)) (by fun_prop)
  exact (h 0 1).prodMk (h 2 3)

/-- The points of the cores. -/
private theorem sphereMap_hopfTube_zero (s : Bool) (a : Circle) :
    sphereMap (hopfTube s (a, 0)) = if s then (0, (a : ℂ)) else ((a : ℂ), 0) := by
  cases s <;> apply Prod.ext <;> apply Complex.ext <;> simp [sphereMap, hopfTube]

variable {N ι μ : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {oN : Manifold.Orientation (𝓡 3) N} {L : Set N}
  {V : ι ⊕ Bool → Circle × ℂ → N} {m : ι ⊕ Bool → μ × Bool} {q : S3 → N}

/-- The solid tori round the Hopf link have the angles of the three-sphere. -/
private theorem IsHopfCut.sameAngles (hq : IsHopfCut L oN V m q) (hV : ∀ k, Continuous (V k))
    {w : S3} (hw : w ∈ hopfCap) {s : Bool} {p : Circle × ℂ} (h : V (.inr s) p = q w) :
    SameAngles w (hopfTube (m (.inr s)).2 p) := by
  obtain ⟨a, c⟩ := p
  obtain rfl | hc := eq_or_ne c 0
  · have hl := hq.isLocalDiffeomorphAt w hw
    have h1 : hl.localInverse (q w) = w := hl.localInverse_eventuallyEq_left.self_of_nhds
    have h2 : Tendsto hl.localInverse (𝓝 (q w)) (𝓝 w) := by
      have h2 := hl.localInverse_contMDiffAt.continuousAt
      rwa [ContinuousAt, h1] at h2
    have key (b : Circle) :
        let z := if (m (.inr s)).2 then (b, a) else (a, b)
        (sphereMap w).1 = ‖(sphereMap w).1‖ * z.1 ∧ (sphereMap w).2 = ‖(sphereMap w).2‖ * z.2 := by
      intro z
      let C : Set S3 := {v | (sphereMap v).1 = ‖(sphereMap v).1‖ * z.1 ∧
        (sphereMap v).2 = ‖(sphereMap v).2‖ * z.2}
      have hC : IsClosed C := by
        have hs := continuous_sphereMap
        exact (isClosed_eq hs.fst ((Complex.continuous_ofReal.comp hs.fst.norm).mul
          continuous_const)).inter (isClosed_eq hs.snd ((Complex.continuous_ofReal.comp
            hs.snd.norm).mul continuous_const))
      have hzC (t) : hopfCollar (z, t) ∈ C := by
        obtain ⟨c, d, hc, hd, h8⟩ := exists_sphereMap_hopfCollar z t
        have h9 {r : ℝ} (hr : 0 < r) (u : Circle) : (r * u : ℂ) = ‖(r * u : ℂ)‖ * u := by
          rw [norm_mul, Complex.norm_of_nonneg hr.le, Circle.norm_coe, mul_one]
        show (sphereMap _).1 = _ ∧ (sphereMap _).2 = _
        rw [h8]
        exact ⟨h9 hc _, h9 hd _⟩
      have h3 : Tendsto (fun r : ℝ => V (.inr s) (a, r * b)) (𝓝[>] 0) (𝓝 (q w)) :=
        (((hV _).comp (by fun_prop : Continuous fun r : ℝ => ((a, r * b) : Circle × ℂ))).tendsto'
          0 _ (by simp [h])).mono_left nhdsWithin_le_nhds
      refine hC.mem_of_tendsto (h2.comp h3) ?_
      filter_upwards [h3.eventually hl.localInverse_eventuallyEq_right,
        (h2.comp h3).eventually_mem (isOpen_hopfCap.mem_nhds hw), self_mem_nhdsWithin]
        with r h4 h5 h6
      obtain ⟨x, hx, h7, ⟨⟨z', t⟩, ⟨h8, -⟩, rfl⟩⟩ := hq.apply_tube s a b r h6
      obtain rfl : z' = z := h8
      exact mem_of_eq_of_mem (hq.injOn h5 hx (h4.trans h7)) (hzC t)
    have h3 {u : ℂ} (h : ∀ b : Circle, u = ‖u‖ * b) : u = 0 := by
      have h4 := h 1
      have h5 := h (-1)
      rw [Circle.coe_one, mul_one] at h4
      rw [← h4, Circle.coe_neg, Circle.coe_one, mul_neg_one] at h5
      exact self_eq_neg.1 h5
    have h4 : sphereMap w ≠ 0 := fun h4 => by
      have h5 := congrArg Prod.fst h4
      have h6 := congrArg Prod.snd h4
      simp [sphereMap, Complex.ext_iff] at h5 h6
      have h7 := mem_sphere_zero_iff_norm.1 w.2
      rw [EuclideanSpace.norm_eq] at h7
      simp [Fin.sum_univ_four, h5, h6] at h7
    cases hs : (m (.inr s)).2 <;> simp only [hs, Bool.false_eq_true, if_true, if_false] at key
    · have h5 := h3 fun b => (key b).2
      refine ⟨‖(sphereMap w).1‖, 1, norm_pos_iff.2 fun h6 => h4 (Prod.ext h6 h5), one_pos, ?_, ?_⟩
      · rw [sphereMap_hopfTube_zero]
        exact (key 1).1
      · rw [sphereMap_hopfTube_zero, h5]
        simp
    · have h5 := h3 fun b => (key b).1
      refine ⟨1, ‖(sphereMap w).2‖, one_pos, norm_pos_iff.2 fun h6 => h4 (Prod.ext h5 h6), ?_, ?_⟩
      · rw [sphereMap_hopfTube_zero, h5]
        simp
      · rw [sphereMap_hopfTube_zero]
        exact (key 1).2
  · obtain ⟨b, hb⟩ := exists_eq_norm_mul c
    obtain ⟨x, hx, h1, ⟨⟨z', t⟩, ⟨rfl, -⟩, rfl⟩⟩ := hq.apply_tube s a b ‖c‖ (norm_pos_iff.2 hc)
    rw [← hb, h] at h1
    rw [hq.injOn hw hx h1, hb, hopfTube_mul _ _ _ (norm_pos_iff.2 hc)]
    split_ifs
    exacts [sameAngles_hopfCollar _ _ _, sameAngles_hopfCollar _ _ _]

variable {Z : Type} [TopologicalSpace Z] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Z]
  [IsManifold (𝓡 3) ∞ Z] {oZ : Manifold.Orientation (𝓡 3) Z}
  {U : μ → (Circle × Circle) × ℝ → Z} {j : N → Z}
  [OrbifoldSpace (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)]
  {T₀ : MetricFrame (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 3}
  {F₀ : QuaternionBundle T₀} {P : Z → Matrix (Fin 2) (Fin 2) ℂ} {Y : Type} [TopologicalSpace Y]
  [OrbifoldSpace (𝓡 3) Y] {T : MetricFrame (𝓡 3) Y 3} {F : QuaternionBundle T} {a : Z → Y}
  {b : μ → OpenPartialHomeomorph (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) Y}
  {u : Bool → OpenPartialHomeomorph (ℝ × Σ _ : μ, Circle × Circle) Y} [OrbifoldSpace (𝓡 3) N]
  {TN : MetricFrame (𝓡 3) N 3} {FN : QuaternionBundle TN}

/-- **Outside the solid tori** the bundle of a filling is kept by maps which keep the lines. -/
private theorem IsHopfFilling.agreesAt_of_eventually_eq (h : IsHopfFilling F₀ F a V j m FN)
    (hY : IsHopfSum F₀ oZ P U F a b u) (hV : IsTorusCut oN oZ V j U m) (hs : IsSharp (𝓡 3) Y)
    {f : N → N} {x : N} (hx : x ∉ ⋃ k, V k '' {p | ‖p.2‖ ≤ 1})
    (hfx : f x ∉ ⋃ k, V k '' {p | ‖p.2‖ ≤ 1}) (hf : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ f x)
    (hfo : oN.PreservesAt oN f x) (hP : ∀ᶠ y in 𝓝 x, P (j (f y)) = P (j y)) :
    FN.AgreesAt FN.toMetricBundle f x := by
  obtain ⟨TZ, FZ, hTZ, hFZ, hw⟩ := hY.isWindow
  have hr : (proj : Cover (𝓡 3) Y → Y) ⁻¹' range a ⊆ regular := by
    rintro y ⟨z, hz⟩
    obtain ⟨σ, hσ, hσy, hσa, -⟩ := hw.exists_sheet hz.symm
    refine hs _ ⟨σ.target, σ.open_target.mem_nhds (hσy ▸ σ.map_source hσ), fun v hv w hv' e => ?_⟩
    rw [← σ.right_inv hv, ← σ.right_inv hv', hσa _ (σ.map_target hv), hσa _ (σ.map_target hv')] at e
    rw [← σ.right_inv hv, ← σ.right_inv hv', hw.isOpenEmbedding.injective e]
  have hj := hV.isLocalDiffeomorphAt x hx
  have hj' := hV.isLocalDiffeomorphAt (f x) hfx
  let c : Z → Z := fun z => j (f (hj.localInverse z))
  have hcj : ∀ᶠ y in 𝓝 x, c (j y) = j (f y) :=
    hj.localInverse_eventuallyEq_left.mono fun y hy => congrArg (fun y => j (f y)) hy
  have hc : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ c (j x) :=
    Manifold.isLocalDiffeomorphAt_of_eventually_comp_eq hj (hf.comp (𝓡 3) Z hj') hcj
  have hjd := hj.mdifferentiableAt (by simp)
  obtain ⟨J, hJ, hJc⟩ := QuaternionBundle.exists_agreesAt_of_consistsOf hw hr hFZ hTZ hc
    ((hV.preservesAt x hx).of_comp_right (((hV.preservesAt _ hfx).comp hfo
      (hj'.mdifferentiableAt (by simp)) (hf.mdifferentiableAt (by simp))).congr_of_eventuallyEq
        (hcj.mono fun y hy => hy.symm)) (hc.mdifferentiableAt (by simp)) hjd) <| by
    have h1 := hj.localInverse_contMDiffAt.continuousAt
    have h2 : hj.localInverse (j x) = x := hj.localInverse_eventuallyEq_left.self_of_nhds
    rw [ContinuousAt, h2] at h1
    filter_upwards [hj.localInverse_eventuallyEq_right, h1.eventually hP] with w h3 h4
    exact h4.trans (congrArg P h3)
  refine (hJ.comp (a := fun y => a (j y)) (w := x) (h.agreesAt hx)).of_eq_comp (h.agreesAt hfx)
    hf.contMDiffAt.continuousAt ?_
  filter_upwards [hcj, hj.contMDiffAt.continuousAt.eventually hJc] with y h1 h2
  exact h2.trans (congrArg a h1)

/-- **Near each point of the ball** the bundle is that of the three-sphere, by a map which keeps the
angles. -/
private theorem IsHopfFilling.exists_agreesAt [T2Space N] (h : IsHopfFilling F₀ F a V j m FN)
    (hY : IsHopfSum F₀ oZ P U F a b u) (hV : IsTorusCut oN oZ V j U m) (hs : IsSharp (𝓡 3) Y)
    (hq : IsHopfCut L oN V m q)
    (hP : ∀ p, hopfCollar p ∈ hopfCap → q (hopfCollar p) ∉ ⋃ k, V k '' {p | ‖p.2‖ ≤ 1} →
      P (j (q (hopfCollar p))) = torusLine p.1) {w : S3} (hw : w ∈ hopfCap) :
    ∃ G : N → S3, FN.AgreesAt F₀.toMetricBundle G (q w) ∧
      IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ G (q w) ∧ ∀ᶠ v in 𝓝 w, SameAngles v (G (q v)) := by
  have hVc (k) : Continuous (V k) := (hV.isOpenEmbedding_tube k).continuous
  have hl := hq.isLocalDiffeomorphAt w hw
  have hqc {v : S3} (hv : v ∈ hopfCap) : ContinuousAt q v :=
    (hq.isLocalDiffeomorphAt v hv).contMDiffAt.continuousAt
  have hO (k) : IsOpen (V k '' {p | ‖p.2‖ < 2}) :=
    (hV.isOpenEmbedding_tube k).isOpenMap _ (isOpen_lt continuous_snd.norm continuous_const)
  by_cases hwD : q w ∈ ⋃ k, V k '' {p | ‖p.2‖ ≤ 1}
  · obtain ⟨i | s, p, hp, hpw⟩ := mem_iUnion.1 hwD
    · exact ((hq.disjoint w hw).2 i ⟨p, hpw⟩).elim
    replace hp : ‖p.2‖ < 2 := lt_of_le_of_lt hp one_lt_two
    obtain ⟨t, ht, ht', hF⟩ := h.exists_tube (.inr s)
    have hwt := mem_image_of_mem (V (.inr s)) (show p ∈ {p | ‖p.2‖ < 2} from hp)
    rw [hpw] at hwt
    refine ⟨t, hF.agreesAt (ht ▸ hwt), hpw ▸ hV.isLocalDiffeomorphAt_of_eq ht' hp, ?_⟩
    filter_upwards [isOpen_hopfCap.mem_nhds hw, (hqc hw).eventually_mem ((hO _).mem_nhds hwt)]
      with v hv hvt
    obtain ⟨p', hp', hpv⟩ := hvt
    rw [← hpv, ht' _ hp']
    exact hq.sameAngles hVc hv hpv
  -- outside the solid tori
  have hD {v : S3} (hv : v ∈ hopfCap) (hvD : q v ∉ ⋃ k, V k '' {p | ‖p.2‖ ≤ 1}) :
      ∀ᶠ u in 𝓝 v, q u ∉ ⋃ k, V k '' {p | ‖p.2‖ ≤ 1} := by
    have h1 (s : Bool) : ∀ᶠ u in 𝓝 v, q u ∉ V (.inr s) '' {p | ‖p.2‖ ≤ 1} := by
      have h2 : {p : Circle × ℂ | ‖p.2‖ ≤ 1} = univ ×ˢ Metric.closedBall 0 1 := by
        ext p
        simp
      have h3 : IsClosed (V (.inr s) '' {p | ‖p.2‖ ≤ 1}) :=
        ((h2 ▸ isCompact_univ.prod (isCompact_closedBall 0 1)).image (hVc _)).isClosed
      exact (hqc hv).eventually_mem
        (h3.isOpen_compl.mem_nhds fun h4 => hvD (mem_iUnion_of_mem _ h4))
    filter_upwards [h1 false, h1 true, isOpen_hopfCap.mem_nhds hv] with u h2 h3 hu h4
    obtain ⟨i | s, h5⟩ := mem_iUnion.1 h4
    · exact (hq.disjoint u hu).2 i (image_subset_range _ _ h5)
    · cases s
      exacts [h2 h5, h3 h5]
  obtain ⟨⟨z, t₀⟩, rfl⟩ : w ∈ range hopfCollar := by
    rw [range_hopfCollar]
    refine fun hw' => hwD ?_
    have h1 := hq.range_core.ge (.inr (mem_image_of_mem q hw'))
    obtain ⟨k, c, hc⟩ := mem_iUnion.1 h1
    exact mem_iUnion_of_mem k ⟨(c, 0), by simp, hc⟩
  set k : ι ⊕ Bool := .inr true
  let p₀ : Circle × ℂ := (if (m k).2 then z.2 else z.1,
    (3 / 2 : ℝ) * (if (m k).2 then z.1 else z.2 : Circle))
  have hp₀ : ‖p₀.2‖ = 3 / 2 := by
    rw [norm_mul, Circle.norm_coe, mul_one]
    norm_num
  obtain ⟨t₁, hx, h1⟩ : ∃ t₁, hopfCollar (z, t₁) ∈ hopfCap ∧ V k p₀ = q (hopfCollar (z, t₁)) := by
    obtain ⟨x, hx, h1, ⟨⟨z', t₁⟩, ⟨h2, -⟩, rfl⟩⟩ := hq.apply_tube true
      (if (m k).2 then z.2 else z.1) (if (m k).2 then z.1 else z.2) (3 / 2) (by norm_num)
    obtain rfl : z' = z := Eq.trans h2 (by split_ifs <;> rfl)
    exact ⟨t₁, hx, h1⟩
  -- the points are moved to the solid torus
  let S : S3 → S3 := extend hopfCollar (fun g => hopfCollar (g.1, g.2 + (t₁ - t₀))) id
  have hS (g) : S (hopfCollar g) = hopfCollar (g.1, g.2 + (t₁ - t₀)) :=
    injective_hopfCollar.extend_apply _ _ _
  have hS₀ : S (hopfCollar (z, t₀)) = hopfCollar (z, t₁) := by
    rw [hS, add_sub_cancel]
  have hSx : S (hopfCollar (z, t₀)) ∈ hopfCap := hS₀ ▸ hx
  have hg : ContDiff ℝ ∞ fun t => t + (t₁ - t₀) := contDiff_id.add contDiff_const
  have hgp : (Surface.torusOrientation.prod Manifold3.realLine).Preserves
      (Surface.torusOrientation.prod Manifold3.realLine) (Prod.map id fun t => t + (t₁ - t₀)) :=
    Skein.Height.preserves_prodMap_id _ _ (hg.differentiable (by simp)) fun t => by simp
  have hgm : ContMDiff (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) ∞
      (Prod.map id fun t => t + (t₁ - t₀) : (Circle × Circle) × ℝ → (Circle × Circle) × ℝ) :=
    contMDiff_id.prodMap hg.contMDiff
  have hc := isLocalDiffeomorph_hopfCollar
  have hSl : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ S (hopfCollar (z, t₀)) :=
    Manifold.isLocalDiffeomorphAt_of_eventually_comp_eq (hc _)
      (hc.comp' (hgp.isLocalDiffeomorph hgm) _) (.of_forall hS)
  have hSo : (Manifold.sphereOrientation 3).PreservesAt (Manifold.sphereOrientation 3) S
      (hopfCollar (z, t₀)) :=
    (preserves_hopfCollar _).of_comp_right (((preserves_hopfCollar _).comp (hgp _)
      ((hc _).mdifferentiableAt (by simp)) ((hgm _).mdifferentiableAt
        (by simp))).congr_of_eventuallyEq (.of_forall fun g => (hS g).symm))
      (hSl.mdifferentiableAt (by simp)) ((hc _).mdifferentiableAt (by simp))
  let f : N → N := fun y => q (S (hl.localInverse y))
  have hfq : ∀ᶠ v in 𝓝 (hopfCollar (z, t₀)), f (q v) = q (S v) :=
    hl.localInverse_eventuallyEq_left.mono fun v hv => congrArg (fun v => q (S v)) hv
  have hSq := hq.isLocalDiffeomorphAt _ hSx
  have hf : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ f (q (hopfCollar (z, t₀))) :=
    Manifold.isLocalDiffeomorphAt_of_eventually_comp_eq hl (hSl.comp (𝓡 3) N hSq) hfq
  have hfo : oN.PreservesAt oN f (q (hopfCollar (z, t₀))) :=
    (hq.preservesAt _ hw).of_comp_right (((hq.preservesAt _ hSx).comp hSo
      (hSq.mdifferentiableAt (by simp)) (hSl.mdifferentiableAt (by simp))).congr_of_eventuallyEq
        (hfq.mono fun v hv => hv.symm)) (hf.mdifferentiableAt (by simp))
      (hl.mdifferentiableAt (by simp))
  have hf₀ : f (q (hopfCollar (z, t₀))) = V k p₀ := by
    rw [hfq.self_of_nhds, hS₀, h1]
  have hfD : f (q (hopfCollar (z, t₀))) ∉ ⋃ k, V k '' {p | ‖p.2‖ ≤ 1} := fun h2 => by
    rw [hf₀, hV.mem_iff, hp₀] at h2
    norm_num at h2
  have hn : ∀ᶠ v in 𝓝 (hopfCollar (z, t₀)), v ∈ range hopfCollar ∧ v ∈ hopfCap ∧ S v ∈ hopfCap :=
    (hc.isOpen_range.eventually_mem (mem_range_self _)).and
      ((isOpen_hopfCap.eventually_mem hw).and
        (hSl.contMDiffAt.continuousAt.eventually_mem (isOpen_hopfCap.mem_nhds hSx)))
  obtain ⟨t, ht, ht', hF⟩ := h.exists_tube k
  have hp₀' : ‖p₀.2‖ < 2 := by
    rw [hp₀]
    norm_num
  have hft : f (q (hopfCollar (z, t₀))) ∈ V k '' {p | ‖p.2‖ < 2} := hf₀ ▸ mem_image_of_mem _ hp₀'
  refine ⟨t ∘ f, (hF.agreesAt (ht ▸ hft)).comp (h.agreesAt_of_eventually_eq hY hV hs hwD hfD hf hfo
    ?_), hf.comp (𝓡 3) S3 (hf₀ ▸ hV.isLocalDiffeomorphAt_of_eq ht' hp₀'), ?_⟩
  · rw [← hl.map_nhds_eq', eventually_map]
    filter_upwards [hfq, hn, hD hw hwD, hSl.contMDiffAt.continuousAt.eventually
      (hD hSx (hfq.self_of_nhds ▸ hfD))] with v h2 h3 h4 h5
    obtain ⟨⟨g, rfl⟩, h6, h7⟩ := h3
    rw [h2, hP g h6 h4]
    rw [hS] at h5 h7 ⊢
    exact hP _ h7 h5
  · filter_upwards [hfq, hn, (hf.contMDiffAt.continuousAt.comp (hqc hw)).eventually_mem
      ((hO k).mem_nhds hft)] with v h2 h3 h4
    obtain ⟨⟨g, rfl⟩, h6, h7⟩ := h3
    obtain ⟨p, hp, hpv⟩ := h4
    replace hpv : V k p = f (q (hopfCollar g)) := hpv
    rw [comp_apply, ← hpv, ht' _ hp]
    have h8 := hq.sameAngles hVc h7 (hpv.trans h2)
    rw [hS] at h8
    exact (sameAngles_hopfCollar g.1 g.2 _).trans h8

/-- Off the link the automorphism of the fibre depends on the angles only. -/
private theorem IsHopfSphere.apply_eq {U₀ : S3 → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} (h₀ : IsHopfSphere F₀ U₀)
    {x y : S3} (h : SameAngles x y) (hx : x ∉ hopfLink) : U₀ x = U₀ y := by
  have hy : y ∉ hopfLink := fun hy => hx <| by
    obtain ⟨c, d, hc, hd, h1, h2⟩ := h
    simp only [hopfLink, mem_ofPred_eq, sphereMap, Complex.ext_iff] at hy h1 h2 ⊢
    simpa [h1, h2, hc.ne', hd.ne'] using hy
  rw [← mem_compl_iff, ← range_hopfCollar] at hx hy
  obtain ⟨⟨z, t⟩, rfl⟩ := hx
  obtain ⟨⟨z', t'⟩, rfl⟩ := hy
  rw [h₀.eq_torusTurn, h₀.eq_torusTurn, h.eq]

/-- **On the ball of the Hopf link** the bundle of a filling is that of the link. -/
theorem IsHopfFilling.isMarked [T2Space N] [CompactSpace N]
    {U₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
    (h : IsHopfFilling F₀ F a V j m FN) (h₀ : IsHopfSphere F₀ U₀)
    (hY : IsHopfSum F₀ oZ P U F a b u) (hV : IsTorusCut oN oZ V j U m) (hs : IsSharp (𝓡 3) Y)
    (hq : IsHopfCut L oN V m q)
    (hP : ∀ p, hopfCollar p ∈ hopfCap → q (hopfCollar p) ∉ ⋃ k, V k '' {p | ‖p.2‖ ≤ 1} →
      P (j (q (hopfCollar p))) = torusLine p.1)
    {φ : OpenPartialHomeomorph N Space} (hφ : WebHomology.IsHopfBall oN L φ)
    (hφL : φ.symm '' InstantonWeb.hopfLink 1 = q '' hopfLink)
    (hφq : ∀ x ∈ φ.target, ∃ p ∈ hopfCap, φ.symm x = q p ∧ ∃ r : ℝ, 0 < r ∧
      (WebHomology.hopfFunctions x).1 = r * (sphereMap p).1 ∧
      (WebHomology.hopfFunctions x).2 = -(r * conj (sphereMap p).2)) :
    WebHomology.IsMarked FN φ := by
  have hB := h.isBifold h₀ hY hV hs
  rw [hq.range_core, ← hφL] at hB
  obtain ⟨ψ, hψ, hψ', hn, -⟩ := hB.exists_hopfMap hφ (empty_subset _)
  refine ⟨ψ, hψ, hn, ?_⟩
  -- the points of the three-sphere
  let M := WebHomology.unitPart φ
  have : Nonempty S3 := ⟨hopfTube true (1, 0)⟩
  let p : N → S3 := invFunOn q hopfCap
  have hp {w} (hw : w ∈ hopfCap) : p (q w) = w := hq.injOn.leftInvOn_invFunOn hw
  have hpM (x : M) : p x ∈ hopfCap ∧ q (p x) = x ∧
      ((sphereMap (p x)).1 = 0 ↔ (WebHomology.hopfFunctions (φ x)).1 = 0) ∧
      ((sphereMap (p x)).2 = 0 ↔ (WebHomology.hopfFunctions (φ x)).2 = 0) := by
    obtain ⟨w, hw, h1, r, hr, h2, h3⟩ := hφq (φ x) (φ.map_source x.2.1)
    rw [φ.left_inv x.2.1] at h1
    rw [h2, h3, h1, hp hw]
    exact ⟨hw, rfl, by simp [hr.ne'], by simp [hr.ne']⟩
  have hpl (x : M) : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ p x := by
    obtain ⟨hx, hx', -⟩ := hpM x
    rw [← hx']
    exact Manifold.isLocalDiffeomorphAt_of_eventually_comp_eq (hq.isLocalDiffeomorphAt _ hx)
      ((Diffeomorph.refl (𝓡 3) S3 ∞).isLocalDiffeomorph _)
      ((isOpen_hopfCap.eventually_mem hx).mono fun v hv => hp hv)
  have hv := Manifold.isLocalDiffeomorph_subtype_val (I := 𝓡 3) (n := ∞) M
  have hH := h₀.isHopfOver.isHopfMap
  have hψ₀ : IsHopfMap (𝓡 3) fun x : M => sphereMap (p x) :=
    hH.comp fun x => (hv x).comp (𝓡 3) S3 (hpl x)
  have hreg {y : Cover (𝓡 3) M} : y ∈ regular ↔ p (proj y).1 ∉ hopfLink := by
    obtain ⟨-, -, h1, h2⟩ := hpM (proj y)
    rw [hψ'.mem_regular_iff, Ne, Ne, WebHomology.eq_zero_iff (hn.1 _),
      WebHomology.eq_zero_iff (hn.2 _), ← h1, ← h2, ← not_or]
    exact mem_hopfLink_iff.not.symm
  suffices h1 : ∃ U, (FN.onPart M).IsHopfBy (fun x : M => sphereMap (p x)) U by
    obtain ⟨U, hU⟩ := h1
    exact WebHomology.exists_isHopfBy_unitPart hφ.closedBall_subset hU hψ₀ hψ hψ'
      (fun x => (hpM x).2.2) fun x => ⟨WebHomology.eq_zero_iff (hn.1 x),
        WebHomology.eq_zero_iff (hn.2 x)⟩
  refine QuaternionBundle.exists_isHopfBy (D := {x : M | p x ∉ hopfLink}) (U₀ := fun x => U₀ (p x))
    (dense_regular.mono fun y => hreg.1) (fun y hy => not_or.1 (mem_hopfLink_iff.not.1 (hreg.1 hy)))
    (fun x _ => h₀.isHopfOver.map_mul _) fun x => ?_
  obtain ⟨hx, hx', -⟩ := hpM x
  obtain ⟨G, hG, hGl, hGp⟩ := h.exists_agreesAt hY hV hs hq hP hx
  rw [hx'] at hG hGl
  have hG' : (FN.onPart M).AgreesAt F₀.toMetricBundle (fun y => G y) x :=
    hG.comp ((FN.isIdentification_onPart (O := M) (j := M.openPartialHomeomorphSubtypeCoe ⟨x⟩)
      fun _ _ => rfl).agreesAlong.agreesAt (mem_univ x))
  have hpv : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (fun y : M => p y) x := (hv x).comp (𝓡 3) S3 (hpl x)
  have hGv : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (fun y : M => G y) x := (hv x).comp (𝓡 3) S3 hGl
  have hs : ∀ᶠ y : M in 𝓝 x, SameAngles (p y) (G y) :=
    (hpv.contMDiffAt.continuousAt.eventually hGp).mono fun y hy => by rwa [(hpM y).2.1] at hy
  -- smooth positive factors
  have key {f : S3 → ℂ} (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ f)
      (hfs : ∀ v, f v = 0 → Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℂ) f v))
      (hfp : ∀ᶠ y : M in 𝓝 x, ∃ c : ℝ, 0 < c ∧ f (p y) = c * f (G y)) : ∃ c : M → ℝ,
        ∀ᶠ y in 𝓝 x, ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ) ∞ c y ∧ 0 < c y ∧ f (p y) = c y * f (G y) := by
    have h1 {g : M → S3} (hg : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ g x) :
        (∀ᶠ y in 𝓝 x, ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ (f ∘ g) y) ∧
          (f (g x) = 0 → Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℂ) (f ∘ g) x)) := by
      refine ⟨?_, fun h1 => ?_⟩
      · obtain ⟨Φ, h1, h2⟩ := hg
        filter_upwards [Φ.open_source.mem_nhds h1] with y hy
        exact hf.contMDiffAt.comp y (IsLocalDiffeomorphAt.contMDiffAt ⟨Φ, hy, h2⟩)
      · rw [mfderiv_comp x (hf.mdifferentiableAt (by simp)) (hg.mdifferentiableAt (by simp))]
        exact (hfs _ h1).comp (hg.mfderivToContinuousLinearEquiv (by simp)).surjective
    exact Manifold.exists_pos_mul_of_mfderiv (h1 hpv).1 (h1 hGv).1 (h1 hpv).2 (h1 hGv).2 hfp
  obtain ⟨c, hc⟩ := key (contDiff_fst.contMDiff.comp hH.contMDiff) (fun v => hH.surjective_fst)
    (hs.mono fun y ⟨c, _, hc, _, h1, _⟩ => ⟨c, hc, h1⟩)
  obtain ⟨d, hd⟩ := key (contDiff_snd.contMDiff.comp hH.contMDiff) (fun v => hH.surjective_snd)
    (hs.mono fun y ⟨_, d, _, hd, _, h1⟩ => ⟨d, hd, h1⟩)
  obtain ⟨D, hD, hDo, hxD⟩ := eventually_nhds_iff.1 hs
  obtain ⟨W, r, R, hW, hr, hR, hRU⟩ := h₀.isHopfOver.exists_frame_of_agreesAt hG'
    (ψ' := fun y => sphereMap (p y)) (c := fun y => (c (proj y), d (proj y))) <| by
      have h1 := hc.and hd
      rw [← proj_lift (I := 𝓡 3) x] at h1
      filter_upwards [continuous_proj.continuousAt.eventually h1] with y ⟨⟨h2, h3, h4⟩, h5, h6, h7⟩
      exact ⟨(h2.comp y hψ'.contMDiff_proj.contMDiffAt).prodMk_space
        (h5.comp y hψ'.contMDiff_proj.contMDiffAt), h3, h6, Prod.ext h4 h7⟩
  have hDo' := hDo.preimage (continuous_proj (I := 𝓡 3))
  refine ⟨W ∩ proj ⁻¹' D, r, R, ⟨hW, by rwa [mem_preimage, proj_lift]⟩, ⟨hr.isOpen.inter hDo',
    hr.contMDiffOn.mono inter_subset_left, fun hy => hr.sq_eq hy.1⟩, fun p y hy => hR p y hy.1,
    fun y hy hyD => ?_⟩
  rw [hRU y hy.1 (.inr (hreg.2 hyD)), h₀.apply_eq (hD _ hy.2) hyD]

end FurtherProofs.TightWeb

end
