import Canon.Lemmas.FloerTheory.NegativeDefinite.Attain.StrandBand
import Canon.Lemmas.NegativeDefiniteFilling.Winding.Frame
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.Attain.Proofs.SpiralTurn
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.Attain.Proofs.SpiralTwist

/-!
# The spirals of a strand at a pushed frame

Let the coordinates of a frame `G` be those of `F` twisted by `σ`, falling against the strand `p`
of the lower circles on the width `w`, and push the lower circles round an annulus on the other
side of the meridian.  On the strip of the spirals the pushed circles are the old ones.  So every
level `j` between the turns at the meridian and at the depth `w` has one height `θ` at which the
middle circle meets the strand, and the triangle from the crossing of the strand with the
meridian to this point has a class of index zero with its multiplicities and an odd count.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.frame_lower_eq`: the pushed circles on the
  strip.
* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.annulus_frame`: the annulus at the pushed
  frame.
* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.pushTurn_mem_inter`: the ends of the
  triangles are crossings.
* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.exists_pushSpiral`: the heights and the
  classes. -/

open scoped Manifold ContDiff Topology Real

open Set Function Filter Metric HeegaardFloer HeegaardFloer.ClassMaslov HeegaardFloer.CurveFamily
  Manifold3 FloerAnalysis FloerAnalysis.Surgery FloerAnalysis.Winding

open FloerAnalysis.Isotopy (IsBand cutTriangle)

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.NegativeDefinite

open _root_.FloerTheory.NegativeDefinite

open FurtherProofs.DInvariant

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {t : ℕ}
  {F G : TriangleFrame S t} {a m : ℕ} {w₀ : ℝ} (hP : IsPush G a w₀) (ha : 0 < a) (hm : m ≤ a)
  {ι : Type*} [Finite ι] {cir : ι → Fin (t + 1)} {gam : ι → ℝ → ℝ} {W L c : ℝ} {σ : ℝ → ℝ}

omit [RiemannSurface S] [Finite ι] in
/-- A point of the strip is none of the cross to the right of the meridian. -/
theorem torus_ne_of_strip
    (hann : ∀ x : ℝ × ℝ, |x.1| < W → (∀ i (p : ℝ × ℝ), |p.2| < 1 → G.band i p ≠ G.torus x) ∧
      ∀ y : ℝ × ℝ, |y.1| < W ∨ y ∈ cross G.radius → G.torus x = G.torus y →
        (∃ i : ℤ, x.1 - y.1 = i) ∧ ∃ j : ℤ, x.2 - y.2 = j)
    {w u u' v' : ℝ} (hw : w < W ∧ w < 1 / 2) (hu : u ∈ Icc (-w) 0) (v : ℝ)
    (hu' : u' ∈ Ioo (0 : ℝ) (1 / 2)) (hmem : (u', v') ∈ cross G.radius) :
    G.torus (u, v) ≠ G.torus (u', v') := fun e => by
  obtain ⟨⟨i, hi⟩, -⟩ := (hann (u, v) (abs_lt.2 ⟨by linarith [hu.1], by linarith [hu.1, hu.2]⟩)).2
    _ (Or.inr hmem) e
  simp only at hi
  have h1 : ((-1 : ℤ) : ℝ) < i := by push_cast; linarith [hu.1, hu'.2]
  have h2 : (i : ℝ) < ((0 : ℤ) : ℝ) := by push_cast; linarith [hu.2, hu'.1]
  have h1' := Int.cast_lt.1 h1
  have h2' := Int.cast_lt.1 h2
  omega

omit [Finite ι] in
include hP in
/-- The push fixes a neighbourhood of every point of the strip. -/
theorem map_eventuallyEq_strip
    (hann : ∀ x : ℝ × ℝ, |x.1| < W → (∀ i (p : ℝ × ℝ), |p.2| < 1 → G.band i p ≠ G.torus x) ∧
      ∀ y : ℝ × ℝ, |y.1| < W ∨ y ∈ cross G.radius → G.torus x = G.torus y →
        (∃ i : ℤ, x.1 - y.1 = i) ∧ ∃ j : ℤ, x.2 - y.2 = j)
    {w u : ℝ} (hw : w < W ∧ w < 1 / 2) (hu : u ∈ Icc (-w) 0) (v : ℝ) :
    (hP.map : S → S) =ᶠ[𝓝 (G.torus (u, v))] id := hP.map_eventuallyEq fun p hp e' => by
  obtain ⟨h1, h2⟩ := abs_le.1 hp
  rw [pushBand_apply G w₀ (hp.trans (by norm_num))] at e'
  have hpos := hP.pos
  refine torus_ne_of_strip hann hw hu v ⟨by nlinarith, by
    nlinarith [hP.le_radius, G.radius_lt]⟩ ?_ e'.symm
  have := (hP.band_coordinate p.2).2 (p.1 / (2 * π))
  rwa [clampParam_of_abs_le (hp.trans (by norm_num))] at this

omit [Finite ι] in
include hP in
/-- **On the strip the pushed circles are the old ones**, with the same velocities. -/
theorem frame_lower_eq
    (hann : ∀ x : ℝ × ℝ, |x.1| < W → (∀ i (p : ℝ × ℝ), |p.2| < 1 → G.band i p ≠ G.torus x) ∧
      ∀ y : ℝ × ℝ, |y.1| < W ∨ y ∈ cross G.radius → G.torus x = G.torus y →
        (∃ i : ℤ, x.1 - y.1 = i) ∧ ∃ j : ℤ, x.2 - y.2 = j)
    {w u : ℝ} (hw : w < W ∧ w < 1 / 2) (hu : u ∈ Icc (-w) 0) (v : ℝ) {k : Fin (t + 1)}
    {z : Circle} (e : G.lower k z = G.torus (u, v)) :
    (hP.frame ha hm).lower k z = G.torus (u, v) ∧
      velocity ((hP.frame ha hm).lower k) z = velocity (G.lower k) z := by
  have hev := map_eventuallyEq_strip hP hann hw hu v
  refine ⟨(congrArg hP.map e).trans hev.self_of_nhds, ?_⟩
  obtain ⟨φ, rfl⟩ := Circle.exp_surjective z
  have hc : ∀ k', ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 1 fun s : ℝ => G.lower k' (Circle.exp s) := fun k' =>
    ((G.lower_isSmoothEmbedding k').contMDiff.comp contMDiff_circleExp).of_le (by simp)
  have hc' : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 1 fun s : ℝ => (hP.frame ha hm).lower k (Circle.exp s) :=
    (((hP.frame ha hm).lower_isSmoothEmbedding k).contMDiff.comp contMDiff_circleExp).of_le
      (by simp)
  rw [← RegionIndex.curveVelocity_comp_exp hc', ← RegionIndex.curveVelocity_comp_exp (hc k)]
  refine BP.curveVelocity_congr ?_
  have hev' : (hP.map : S → S) =ᶠ[𝓝 (G.lower k (Circle.exp φ))] id := e.symm ▸ hev
  filter_upwards [(hc k).continuous.continuousAt.eventually hev'] with s hs
  exact hs

omit [Finite ι] in
include hP in
/-- **On the strip the pushed circles pass the same points.** -/
theorem mem_range_frame_lower_iff
    (hann : ∀ x : ℝ × ℝ, |x.1| < W → (∀ i (p : ℝ × ℝ), |p.2| < 1 → G.band i p ≠ G.torus x) ∧
      ∀ y : ℝ × ℝ, |y.1| < W ∨ y ∈ cross G.radius → G.torus x = G.torus y →
        (∃ i : ℤ, x.1 - y.1 = i) ∧ ∃ j : ℤ, x.2 - y.2 = j)
    {w u : ℝ} (hw : w < W ∧ w < 1 / 2) (hu : u ∈ Icc (-w) 0) (v : ℝ) (k : Fin (t + 1)) :
    G.torus (u, v) ∈ range ((hP.frame ha hm).lower k) ↔ G.torus (u, v) ∈ range (G.lower k) := by
  refine ⟨fun ⟨z, hz⟩ => ⟨z, hP.map.injective (hz.trans ?_)⟩,
    fun ⟨z, hz⟩ => ⟨z, (frame_lower_eq hP ha hm hann hw hu v hz).1⟩⟩
  exact (map_eventuallyEq_strip hP hann hw hu v).self_of_nhds.symm

omit [Finite ι] in
include hP in
/-- **The annulus at a pushed frame.**  Over depths below `w` it misses the tunnels and its
coordinates are those of the torus up to periods, also against the pushed cross. -/
theorem annulus_frame
    (hann : ∀ x : ℝ × ℝ, |x.1| < W → (∀ i (p : ℝ × ℝ), |p.2| < 1 → G.band i p ≠ G.torus x) ∧
      ∀ y : ℝ × ℝ, |y.1| < W ∨ y ∈ cross G.radius → G.torus x = G.torus y →
        (∃ i : ℤ, x.1 - y.1 = i) ∧ ∃ j : ℤ, x.2 - y.2 = j)
    {w : ℝ} (hw : w < W) :
    (∀ i (p x : ℝ × ℝ), |p.2| < 1 → |x.1| < w →
      (hP.frame ha hm).band i p ≠ (hP.frame ha hm).torus x) ∧
      ∀ x y : ℝ × ℝ, |x.1| < w → |y.1| < w ∨ y ∈ cross (hP.frame ha hm).radius →
        (hP.frame ha hm).torus x = (hP.frame ha hm).torus y →
          (∃ i : ℤ, x.1 - y.1 = i) ∧ ∃ j : ℤ, x.2 - y.2 = j := by
  have hr₀ : (hP.frame ha hm).radius ≤ G.radius := by
    show w₀ ≤ G.radius
    linarith [hP.le_radius, hP.pos]
  exact ⟨fun i p x hp hx => (hann x (hx.trans hw)).1 i p hp, fun x y hx hy e =>
    (hann x (hx.trans hw)).2 y (hy.imp (fun h' => h'.trans hw) fun h' => mem_cross.2
      ((mem_cross.1 h').imp (fun ⟨i, hi⟩ => ⟨i, hi.trans_le hr₀⟩)
        fun ⟨i, hi⟩ => ⟨i, hi.trans_le hr₀⟩)) e⟩

variable {ε : ℝ} {hε : 0 < ε} {hε' : ε ≤ 1}

omit [Finite ι] in
include hP in
/-- **The ends of a spiral are crossings at the pushed frame.** -/
theorem pushTurn_mem_inter
    (hstrand : ∀ p, ∃ η, IsStrand F.torus F.lower (cir p) (gam p 0) η W L (gam p))
    (hlow : G.lower = F.lower) (htor : G.torus = fun x => F.torus (x.2 + c + σ x.1, -x.1))
    (hann : ∀ x : ℝ × ℝ, |x.1| < W → (∀ i (p : ℝ × ℝ), |p.2| < 1 → G.band i p ≠ G.torus x) ∧
      ∀ y : ℝ × ℝ, |y.1| < W ∨ y ∈ cross G.radius → G.torus x = G.torus y →
        (∃ i : ℤ, x.1 - y.1 = i) ∧ ∃ j : ℤ, x.2 - y.2 = j)
    {w θ : ℝ} (hw : w < W ∧ w < 1 / 2) (hw0 : 0 < w) (hθ : θ ∈ Icc (0 : ℝ) 1) {T : ℝ → ℝ} (p : ι)
    (hT : T (-(w * θ)) = c + σ (-(w * θ)) - gam p (w * θ)) {j : ℤ}
    (he : spiralCurve hε hε' w T θ = 2 * π * j) :
    F.torus (gam p 0, 0) ∈ range ((hP.frame ha hm).lower (cir p)) ∩
        range ((hP.frame ha hm).meridianSystem (Fin.last t)) ∧
      F.torus (gam p (w * θ), w * θ) ∈ range ((hP.frame ha hm).lower (cir p)) ∩
        range ((hP.frame ha hm).middleSystem hε hε' (Fin.last t)) := by
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := turn_mem_inter hstrand hlow htor hw0 hw.1
    (abs_le.2 ⟨by linarith [hθ.1], hθ.2⟩) p hT he
  have hfix : ∀ u v, u ∈ Icc (-w) 0 → ∀ z, z = G.torus (u, v) → z ∈ range (G.lower (cir p)) →
      z ∈ range ((hP.frame ha hm).lower (cir p)) := fun u v hu z e hz => by
    subst e
    exact (mem_range_frame_lower_iff hP ha hm hann hw hu v _).2 hz
  refine ⟨⟨hfix 0 (gam p 0 - c - σ 0) ⟨by linarith, le_rfl⟩ _ ?_ h1, h2⟩,
    hfix (-(w * θ)) (gam p (w * θ) - c - σ (-(w * θ))) ⟨by nlinarith [hθ.2], by nlinarith [hθ.1]⟩
      _ ?_ h3, h4⟩
  · simp only [htor, neg_zero]
    congr 2
    ring
  · simp only [htor, neg_neg]
    congr 2
    ring

variable [Nonempty S] [CompactSpace S] {Q K : Set S} {circ : S → Fin (t + 1)}
  {lo hi : S → ℝ} {ch : S → OpenPartialHomeomorph (univ : Set S) ℂ} {q : S → ZMod 4 → S}
  (hS : _root_.Surface.IsOfType S (t + 1) 0 0)
  (hc : ∀ i, i ≠ 0 → IsPreconnected (circleSet ((hP.frame ha hm).families hε hε' i))ᶜ)

/-- **The spirals of a strand at a pushed frame.**  For every level `j`
strictly between the turns at the meridian and at the depth `w` there is a height `θ` in `(0, 1)`
where the middle circle meets the strand, with the class of the triangle from the meridian, its
multiplicities and its odd count. -/
theorem exists_pushSpiral (h : (hP.frame ha hm).IsSmall Q K circ lo hi ch q hε hε')
    (hε3 : 3 * ε < 1) (hεr : 2 * ε ≤ (hP.frame ha hm).radius)
    (hK : Disjoint ((hP.frame ha hm).thinSet (3 * ε) (2 * ε)) K)
    (hadm : ((hP.frame ha hm).quadruple h hS hc).IsAdmissible) (hWF : W ≤ F.radius)
    (hstrand : ∀ p, ∃ η, IsStrand F.torus F.lower (cir p) (gam p 0) η W L (gam p))
    (hlines : ∀ x : ℝ × ℝ, |x.2| < W → F.torus x ∈ circleSet F.lower →
      ∃! p, ∃ j : ℤ, x.1 = gam p x.2 + j)
    (hlow : G.lower = F.lower) (hσ : ContDiff ℝ ∞ σ)
    (htor : G.torus = fun x => F.torus (x.2 + c + σ x.1, -x.1))
    (hann : ∀ x : ℝ × ℝ, |x.1| < W → (∀ i (p : ℝ × ℝ), |p.2| < 1 → G.band i p ≠ G.torus x) ∧
      ∀ y : ℝ × ℝ, |y.1| < W ∨ y ∈ cross G.radius → G.torus x = G.torus y →
        (∃ i : ℤ, x.1 - y.1 = i) ∧ ∃ j : ℤ, x.2 - y.2 = j)
    {w b : ℝ} (hw : 0 < w) (hwb : w < b) (hbW : b < W) (p : ι)
    (hfall : AntitoneOn (fun u => c + σ u - gam p (-u)) (Icc (-b) b)) (j : ℤ)
    (hj : (j : ℝ) ∈ Ioo (3 / 10 * ε + (c + σ 0 - gam p 0))
      (3 / 10 * ε + (c + σ (-w) - gam p w))) :
    ∃ (B : ℝ × ℝ → S) (T : ℝ → ℝ) (θ : ℝ), θ ∈ Ioo (0 : ℝ) 1 ∧ IsBand B ∧
      (∀ x : ℝ × ℝ, |x.2| ≤ 1 → B x = F.torus (gam p (w * x.2) + x.1 / (2 * π), w * x.2)) ∧
      (∀ u, |u| ≤ w → T u = c + σ u - gam p (-u)) ∧
      spiralCurve hε hε' w T θ = 2 * π * j ∧
      ∀ {x : ((hP.frame ha hm).quadruple h hS hc).Generator 0 1}
        {v : ((hP.frame ha hm).quadruple h hS hc).Generator 0 2}
        {τ : Equiv.Perm (Fin (t + 1))} {P V : Fin (t + 1) → S},
        x.1 = SymmetricProductSpace.mk P → v.1 = SymmetricProductSpace.mk V →
        cir p = τ.symm (Fin.last t) → P (cir p) = F.torus (gam p 0, 0) →
        V (cir p) = F.torus (gam p (w * θ), w * θ) →
        (∀ k (i : Fin t), τ k = i.castSucc →
          (hP.frame ha hm).HasLocalTriangle (hP.frame ha hm).meridianSystem
            ((hP.frame ha hm).middleSystem hε hε') ε k i.castSucc (P k)
            ((hP.frame ha hm).band i (0, 0)) (V k)) →
        ∃ ψ : ((hP.frame ha hm).quadruple h hS hc).TriClass x (h.topFirst hS hc) v,
          IsTriangleIndex (range ∘ ((hP.frame ha hm).quadruple h hS hc).curve 0)
            (range ∘ ((hP.frame ha hm).quadruple h hS hc).curve 1)
              (range ∘ ((hP.frame ha hm).quadruple h hS hc).curve 2) ψ 0 ∧
          IsTriangleMultiplicity (show ((hP.frame ha hm).quadruple h hS hc).Surface from
            (hP.frame ha hm).base) ψ 0 ∧
          (∀ z, z ∉ B '' cutTriangle (spiralCurve hε hε' w T) (2 * π * j) θ →
            (∀ i : Fin t, z ∉ (hP.frame ha hm).band i '' {p | |p.2| ≤ 3 * ε}) →
            IsTriangleMultiplicity (show ((hP.frame ha hm).quadruple h hS hc).Surface from z) ψ 0) ∧
          (∀ i : Fin t, ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ y : ℝ, |y| < 1 → ∀ s : ℝ, s = π - δ ∨ s = π + δ →
            IsTriangleMultiplicity (show ((hP.frame ha hm).quadruple h hS hc).Surface from
              (hP.frame ha hm).band i (s, y)) ψ 0) ∧
          (∀ z : ℝ × ℝ, |z.2| < 1 → B z ∉ circleSet (hP.frame ha hm).lower →
            B z ∉ circleSet (hP.frame ha hm).meridianSystem →
            B z ∉ circleSet ((hP.frame ha hm).middleSystem hε hε') →
            IsTriangleMultiplicity (show ((hP.frame ha hm).quadruple h hS hc).Surface from B z) ψ
              ({k : ℤ | (z.1 + k * (2 * π), z.2) ∈
                cutTriangle (spiralCurve hε hε' w T) (2 * π * j) θ}.ncard : ℤ)) ∧
          (∃ (u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace
            ((hP.frame ha hm).quadruple h hS hc).Surface
              ((hP.frame ha hm).quadruple h hS hc).d)) (Ψ : Fin (t + 1) → ℂ → S) (Φ : ℂ → ℝ × ℝ),
            u ∈ triangleModuli 𝓘(ℝ, Fin ((hP.frame ha hm).quadruple h hS hc).d → ℂ)
              (fun _ => StandardDisk.smulI 0) ψ ∧
            (∀ z, u z = SymmetricProductSpace.mk fun k => Ψ k z) ∧
            Ψ (τ.symm (Fin.last t)) = B ∘ Φ ∧
            (∀ k, τ k ≠ Fin.last t → Ψ k '' closedBall 0 1 ⊆ (hP.frame ha hm).piece (τ k)) ∧
            ContinuousOn Φ (closedBall 0 1) ∧
            BijOn Φ (closedBall 0 1) (cutTriangle (spiralCurve hε hε' w T) (2 * π * j) θ) ∧
            HasCutSides (spiralCurve hε hε' w T) (2 * π * j) θ Φ ∧
            IsSpiralFactors (hP.frame ha hm) hε hε' τ Ψ) ∧
          ∀ Δ : MultiAnalyticData ((hP.frame ha hm).quadruple h hS hc),
            Surgery.HasOddCountAt Δ 0 1 2 x.1 (h.topFirst hS hc).1 v.1
              {z | (∀ m, z ∉ circleSet (((hP.frame ha hm).quadruple h hS hc).curve m)) ∧
                IsTriangleMultiplicity z ψ 0} := by
  obtain ⟨B, T, hB, hT, hanti, hTeq, hBeq, htw, hrun, hrest⟩ :=
    exists_strandBand hWF hw hwb hbW hstrand hlines hlow hσ (c := c)
      (fun u v _ => by rw [htor]) p hfall
  have hw1 : w < 1 / 2 := by linarith [F.radius_lt]
  have hw' : w < W ∧ w < 1 / 2 := ⟨hwb.trans hbW, hw1⟩
  have hT0 : T 0 = c + σ 0 - gam p 0 := by rw [hTeq 0 (by simpa using hw.le), neg_zero]
  have hTw : T (-w) = c + σ (-w) - gam p w := by
    rw [hTeq _ (by rw [abs_neg, abs_of_pos hw]), neg_neg]
  have hmono := strictMono_spiralCurve hε hε' hT hanti hw
  have hC0 : spiralCurve hε hε' w T 0 < 2 * π * j := by
    rw [spiralCurve_zero, hT0]
    exact mul_lt_mul_of_pos_left hj.1 Real.two_pi_pos
  have hC1 : 2 * π * j < spiralCurve hε hε' w T 1 := by
    refine lt_of_lt_of_le ?_ (spiralCurve_mem_Icc hε hε' hw zero_le_one (by linarith)).1
    rw [mul_one, hTw]
    exact mul_lt_mul_of_pos_left hj.2 Real.two_pi_pos
  obtain ⟨θ, hθ1, hθ⟩ := exists_spiralCurve_eq_of_mem hε hε' hT
    ⟨(hmono (by norm_num : (-1 : ℝ) < 0)).trans hC0, hC1⟩
  have hθ0 : 0 < θ := hmono.lt_iff_lt.1 (hθ.symm ▸ hC0)
  refine ⟨B, T, θ, ⟨hθ0, (abs_lt.1 hθ1).2⟩, hB, hBeq, hTeq, hθ, ?_⟩
  intro x v τ P V hx hv hτ hPv hV hloc
  -- in the strip the pushed circles are the old ones
  have hstrip : ∀ z : ℝ × ℝ, z ∈ cutTriangle (spiralCurve hε hε' w T) (2 * π * j) θ →
      ∃ u v, u ∈ Icc (-w) 0 ∧ B z = G.torus (u, v) ∧ |z.2| < 1 := fun z hz => by
    have h1 := hz.1
    rw [uIcc_of_le hθ0.le] at h1
    have hz1 : |z.2| < 1 := abs_lt.2 ⟨by linarith [h1.1], by linarith [h1.2, (abs_lt.1 hθ1).2]⟩
    refine ⟨-(w * z.2), _, ⟨?_, by nlinarith [h1.1]⟩, band_eq_torus (F := G) htw hz1, hz1⟩
    nlinarith [h1.2, (abs_lt.1 hθ1).2]
  have hrest' : IsClosed ((circleSet (hP.frame ha hm).lower ∩
      B '' cutTriangle (spiralCurve hε hε' w T) (2 * π * j) θ) \
        B '' {x | |x.2| ≤ |θ| ∧ ∃ k : ℤ, x.1 = 2 * π * j + k * (2 * π)}) := by
    convert hrest _ (contDiff_spiralCurve hε hε' hT).continuous j θ hθ1 using 2
    ext z
    refine and_congr_left fun hz => ?_
    obtain ⟨z, hz, rfl⟩ := hz
    obtain ⟨u, v', hu, e, -⟩ := hstrip z hz
    simp only [mem_iUnion, e, circleSet]
    exact exists_congr fun k => mem_range_frame_lower_iff hP ha hm hann hw' hu v' k
  have hrun' : ∀ r ∈ uIcc 0 θ, ∃ (u : Circle) (a' : ℝ), a' ≠ 0 ∧
      (hP.frame ha hm).lower (cir p) u = B (2 * π * j, r) ∧
      velocity ((hP.frame ha hm).lower (cir p)) u =
        a' * FloerAnalysis.Isotopy.bandDeriv B (2 * π * j, r) (0, 1) := fun r hr => by
    have hr' : |r| < 1 := lt_of_le_of_lt (by simpa using abs_sub_left_of_mem_uIcc hr) hθ1
    obtain ⟨u, a', ha', e, hv'⟩ := hrun j r hr'
    have hz : (2 * π * j, r) ∈ cutTriangle (spiralCurve hε hε' w T) (2 * π * j) θ :=
      ⟨hr, left_mem_uIcc⟩
    obtain ⟨u', v', hu', e', -⟩ := hstrip _ hz
    obtain ⟨hl, hvel⟩ := frame_lower_eq hP ha hm hann hw' hu' v' (e.trans e')
    exact ⟨u, a', ha', (hl.trans e'.symm), hvel.trans hv'⟩
  have hrb : ∀ u v : ℝ, u ∈ uIcc 0 (-(w * θ)) → G.torus (u, v) ≠ pushPoint G w₀ a m := by
    intro u v hu e
    rw [uIcc_of_ge (by nlinarith)] at hu
    obtain ⟨⟨h1, h2⟩, -⟩ := pushPoint_coordinate hP.pos hm ha
    exact torus_ne_of_strip hann hw' ⟨by nlinarith [hu.1, (abs_lt.1 hθ1).2], hu.2⟩ v
      ⟨by linarith [hP.pos], by linarith [hP.le_radius, G.radius_lt, hP.pos]⟩
      (mem_cross.2 (Or.inl ⟨0, by
        rw [Int.cast_zero, sub_zero, abs_of_pos (by linarith [hP.pos])]
        linarith [hP.le_radius, hP.pos]⟩)) e
  have hper : ∀ y : ℝ × ℝ, F.torus (y.1 + (j : ℝ), y.2) = F.torus y := fun y => by
    simpa using F.torus_periodic y j 0
  exact exists_twistSpiral hS hc h hε3 hεr hK hadm hB hw hT hanti
    (annulus_frame hP ha hm hann (hwb.trans hbW)).1
    (annulus_frame hP ha hm hann (hwb.trans hbW)).2
    (by linarith) htw hθ hθ0.ne' hθ1
    hrest' hrb hx hv
    (fun r hr => hτ ▸ hrun' r hr)
    (by
      rw [← hτ, hPv, hBeq _ (by simp), mul_zero, mul_div_cancel_left₀ _ Real.two_pi_pos.ne']
      exact hper (gam p 0, 0))
    (by
      rw [← hτ, hV, hBeq _ hθ1.le, mul_div_cancel_left₀ _ Real.two_pi_pos.ne']
      exact hper (gam p (w * θ), w * θ))
    hloc

end FurtherProofs.DInvariant.FloerTheory.NegativeDefinite

end
