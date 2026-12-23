import Canon.Lemmas.FloerTheory.NegativeDefinite.Attain.Proofs.SpiralPaths
import Canon.Lemmas.FloerTheory.NegativeDefinite.Attain.Proofs.SpiralValues
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.Attain.Proofs.GeneratorMatch
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.Attain.Proofs.SpiralPush

/-!
# One level of a spiral

At a pushed twisted frame a generator with a vertex on the strand `p` at the meridian has, at
every level `j` between the turns there and at the depth `w`, one height `θ` where the middle
circle meets the strand.  The generator of this crossing and the matched vertices is joined to it
by the triangle of the spiral, and its turns under a map to the circle that turns `μ` times along
the longitude are `R - 2 π μ j` with `R` free of `j`.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.existsUnique_levelHeight`: the height.
* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.exists_levelClass`: the triangle, with its
  properties and edges.
* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.exists_levelValue`: the values.
-/

open scoped Manifold ContDiff Topology Real

open Set Function Filter Metric HeegaardFloer HeegaardFloer.CurveFamily Manifold3 FloerAnalysis
  FloerAnalysis.Surgery FloerAnalysis.Winding

open FloerAnalysis.Isotopy (IsBand cutTriangle)

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.NegativeDefinite

open _root_.FloerTheory.NegativeDefinite

open FurtherProofs.DInvariant

section Height

variable {w b ε c : ℝ} {σ γ : ℝ → ℝ} (hε : 0 < ε) (hε' : ε ≤ 1)

/-- **One height for a level.**  The turns of the middle circle against a strand rise from the
meridian to the depth `w`, so a level between their values is taken once. -/
theorem existsUnique_levelHeight (hw : 0 < w) (hwb : w ≤ b) (hσ : Continuous σ)
    (hγ : ContinuousOn γ (Icc 0 w))
    (hfall : AntitoneOn (fun u => c + σ u - γ (-u)) (Icc (-b) b)) {j : ℝ}
    (hj : j ∈ Ioo (3 / 10 * ε + (c + σ 0 - γ 0)) (3 / 10 * ε + (c + σ (-w) - γ w))) :
    ∃! θ, θ ∈ Icc (0 : ℝ) 1 ∧
      middleHeight hε hε' (-(w * θ)) + (c + σ (-(w * θ)) - γ (w * θ)) = j := by
  set g := fun r => middleHeight hε hε' (-(w * r)) + (c + σ (-(w * r)) - γ (w * r))
  have hmem : ∀ r ∈ Icc (0 : ℝ) 1, -(w * r) ∈ Icc (-b) b := fun r hr =>
    ⟨by nlinarith [hr.2], by nlinarith [hr.1]⟩
  have hg : StrictMonoOn g (Icc 0 1) := fun r hr r' hr' hlt => by
    have hu : -(w * r') < -(w * r) := by nlinarith
    have h1 := strictAnti_middleHeight hε hε' hu
    have h2 := hfall (hmem r' hr') (hmem r hr) hu.le
    simp only [neg_neg] at h2
    simp only [g]
    linarith
  have hgc : ContinuousOn g (Icc 0 1) :=
    ((contDiff_diagonalHeight _ _ hε hε' _).continuous.comp (by fun_prop)).continuousOn.add
      ((continuousOn_const.add (hσ.comp (by fun_prop)).continuousOn).sub
        (hγ.comp (by fun_prop) fun r hr => ⟨by nlinarith [hr.1], by nlinarith [hr.2]⟩))
  have h0 : g 0 = 3 / 10 * ε + (c + σ 0 - γ 0) := by
    simp only [g, mul_zero, neg_zero]
    exact congrArg (· + _) (middleHeight_zero hε hε')
  have h1 : 3 / 10 * ε + (c + σ (-w) - γ w) ≤ g 1 := by
    simp only [g, mul_one]
    have := (strictAnti_middleHeight hε hε').antitone (show -w ≤ 0 by linarith)
    have e : middleHeight hε hε' 0 = 3 / 10 * ε := middleHeight_zero hε hε'
    linarith
  obtain ⟨θ, hθ, hθj⟩ := intermediate_value_Icc zero_le_one hgc
    (show j ∈ Icc (g 0) (g 1) from ⟨h0 ▸ hj.1.le, hj.2.le.trans h1⟩)
  exact ⟨θ, ⟨hθ, hθj⟩, fun θ' hθ' => hg.injOn hθ'.1 hθ (hθ'.2.trans hθj.symm)⟩

end Height

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  [CompactSpace S] {t : ℕ} {F G : TriangleFrame S t} {a m : ℕ} {w₀ : ℝ}
  (hP : IsPush G a w₀) (ha : 0 < a) (hm : m ≤ a)
  {ι : Type*} [Finite ι] {cir : ι → Fin (t + 1)} {gam : ι → ℝ → ℝ} {W L c : ℝ} {σ : ℝ → ℝ}
  {ε : ℝ} {hε : 0 < ε} {hε' : ε ≤ 1} {Q K : Set S} {circ : S → Fin (t + 1)}
  {lo hi : S → ℝ} {ch : S → OpenPartialHomeomorph (univ : Set S) ℂ} {q : S → ZMod 4 → S}
  {hS : _root_.Surface.IsOfType S (t + 1) 0 0}
  {hc : ∀ i, i ≠ 0 → IsPreconnected (circleSet ((hP.frame ha hm).families hε hε' i))ᶜ}
  {Mu : S → S} {P : Fin (t + 1) → S} {τ : Equiv.Perm (Fin (t + 1))}

omit [Nonempty S] [CompactSpace S] [Finite ι] [RiemannSurface S] in
/-- The coordinates of a height of a strand in the twisted frame. -/
theorem strand_eq_torus (htor : G.torus = fun x => F.torus (x.2 + c + σ x.1, -x.1)) (x y : ℝ) :
    F.torus (x, y) = G.torus (-y, x - c - σ (-y)) := by
  simp only [htor, neg_neg]
  congr 2
  ring

/-- **The triangle of a level.** -/
theorem exists_levelClass (h : (hP.frame ha hm).IsSmall Q K circ lo hi ch q hε hε')
    (hε3 : 3 * ε < 1) (hεr : 2 * ε ≤ (hP.frame ha hm).radius) (hε2 : ε < 1 / 2)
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
    (hfall : AntitoneOn (fun u => c + σ u - gam p (-u)) (Icc (-b) b))
    (hMu : ∀ (k : Fin (t + 1)) (i : Fin t),
      BijOn Mu (range ((hP.frame ha hm).lower k) ∩
          range ((hP.frame ha hm).meridianSystem i.castSucc))
        (range ((hP.frame ha hm).lower k) ∩
          range ((hP.frame ha hm).middleSystem hε hε' i.castSucc)) ∧
        ∀ x ∈ range ((hP.frame ha hm).lower k) ∩
            range ((hP.frame ha hm).meridianSystem i.castSucc),
          (hP.frame ha hm).HasLocalTriangle (hP.frame ha hm).meridianSystem
            ((hP.frame ha hm).middleSystem hε hε') ε k i.castSucc x
            ((hP.frame ha hm).band i (0, 0)) (Mu x))
    {x : ((hP.frame ha hm).quadruple h hS hc).Generator 0 1}
    (hx : x.1 = SymmetricProductSpace.mk P)
    (hPm : ∀ k, P k ∈ range ((hP.frame ha hm).lower k) ∩
      range ((hP.frame ha hm).meridianSystem (τ k)))
    (hcir : cir p = τ.symm (Fin.last t)) (hPp : P (cir p) = F.torus (gam p 0, 0))
    {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1) (j : ℤ)
    (hj : (j : ℝ) ∈ Ioo (3 / 10 * ε + (c + σ 0 - gam p 0))
      (3 / 10 * ε + (c + σ (-w) - gam p w)))
    (heq : middleHeight hε hε' (-(w * θ)) + (c + σ (-(w * θ)) - gam p (w * θ)) = j)
    {Good : ∀ x v : SymmetricProductSpace S (t + 1),
      TriangleClass (torus (range ∘ (hP.frame ha hm).lower))
        (torus (range ∘ (hP.frame ha hm).meridianSystem))
        (torus (range ∘ (hP.frame ha hm).middleSystem hε hε')) x
        ((hP.frame ha hm).topFirst ε) v → Prop}
    (hGood : ∀ (x : ((hP.frame ha hm).quadruple h hS hc).Generator 0 1)
      (v : ((hP.frame ha hm).quadruple h hS hc).Generator 0 2)
      (ψ : ((hP.frame ha hm).quadruple h hS hc).TriClass x (h.topFirst hS hc) v)
      (τ : Equiv.Perm (Fin (t + 1))) (P V : Fin (t + 1) → S) (p : ι) (B : ℝ × ℝ → S)
      (T : ℝ → ℝ) (θ : ℝ) (j : ℤ)
      (u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace
        ((hP.frame ha hm).quadruple h hS hc).Surface ((hP.frame ha hm).quadruple h hS hc).d))
      (Ψ : Fin (t + 1) → ℂ → S) (Φ : ℂ → ℝ × ℝ),
      x.1 = SymmetricProductSpace.mk P → v.1 = SymmetricProductSpace.mk V →
      (∀ k, P k ∈ range ((hP.frame ha hm).lower k) ∩
        range ((hP.frame ha hm).meridianSystem (τ k))) →
      (∀ k, V k ∈ range ((hP.frame ha hm).lower k) ∩
        range ((hP.frame ha hm).middleSystem hε hε' (τ k))) →
      cir p = τ.symm (Fin.last t) → P (cir p) = F.torus (gam p 0, 0) →
      V (cir p) = F.torus (gam p (w * θ), w * θ) → θ ∈ Ioo (0 : ℝ) 1 → IsBand B →
      (∀ x : ℝ × ℝ, |x.2| ≤ 1 → B x = F.torus (gam p (w * x.2) + x.1 / (2 * π), w * x.2)) →
      (∀ u, |u| ≤ w → T u = c + σ u - gam p (-u)) →
      spiralCurve hε hε' w T θ = 2 * π * j →
      (∀ k (i : Fin t), τ k = i.castSucc →
        (hP.frame ha hm).HasLocalTriangle (hP.frame ha hm).meridianSystem
          ((hP.frame ha hm).middleSystem hε hε') ε k i.castSucc (P k)
          ((hP.frame ha hm).band i (0, 0)) (V k)) →
      u ∈ triangleModuli 𝓘(ℝ, Fin ((hP.frame ha hm).quadruple h hS hc).d → ℂ)
        (fun _ => StandardDisk.smulI 0) ψ →
      (∀ z, u z = SymmetricProductSpace.mk fun k => Ψ k z) →
      Ψ (τ.symm (Fin.last t)) = B ∘ Φ →
      (∀ k, τ k ≠ Fin.last t → Ψ k '' closedBall 0 1 ⊆ (hP.frame ha hm).piece (τ k)) →
      ContinuousOn Φ (closedBall 0 1) →
      BijOn Φ (closedBall 0 1) (cutTriangle (spiralCurve hε hε' w T) (2 * π * j) θ) →
      HasCutSides (spiralCurve hε hε' w T) (2 * π * j) θ Φ →
      IsSpiralFactors (hP.frame ha hm) hε hε' τ Ψ →
      Good x.1 v.1 ψ) :
    ∃ (v : ((hP.frame ha hm).quadruple h hS hc).Generator 0 2)
      (ψ : ((hP.frame ha hm).quadruple h hS hc).TriClass x (h.topFirst hS hc) v),
      v.1 = SymmetricProductSpace.mk
        (update (Mu ∘ P) (τ.symm (Fin.last t)) (F.torus (gam p (w * θ), w * θ))) ∧
      Good x.1 v.1 ψ ∧
      IsTriangleMultiplicity (show ((hP.frame ha hm).quadruple h hS hc).Surface from
        (hP.frame ha hm).base) ψ 0 ∧
      (∀ z : S, (∀ i : Fin t, ∀ s y, |y| ≤ 3 * ε → z ≠ (hP.frame ha hm).band i (s, y)) →
        (∀ y : ℝ × ℝ, |y.2| < W → z ≠ F.torus y) →
        IsTriangleMultiplicity (show ((hP.frame ha hm).quadruple h hS hc).Surface from z) ψ 0) ∧
      (∀ i : Fin t, ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ y : ℝ, |y| < 1 → ∀ s : ℝ, s = π - δ ∨ s = π + δ →
        IsTriangleMultiplicity (show ((hP.frame ha hm).quadruple h hS hc).Surface from
          (hP.frame ha hm).band i (s, y)) ψ 0) ∧
      (∀ Δ : MultiAnalyticData ((hP.frame ha hm).quadruple h hS hc),
        Surgery.HasOddCountAt Δ 0 1 2 x.1 (h.topFirst hS hc).1 v.1
          {z | (∀ i, z ∉ circleSet (((hP.frame ha hm).quadruple h hS hc).curve i)) ∧
            IsTriangleMultiplicity z ψ 0}) ∧
      ∃ (pa : Path (SymmetricProductSpace.mk P) (SymmetricProductSpace.mk
          (update (Mu ∘ P) (τ.symm (Fin.last t)) (F.torus (gam p (w * θ), w * θ)))))
        (pb : Path (SymmetricProductSpace.mk P) ((hP.frame ha hm).topFirst ε))
        (pc : Path ((hP.frame ha hm).topFirst ε) (SymmetricProductSpace.mk
          (update (Mu ∘ P) (τ.symm (Fin.last t)) (F.torus (gam p (w * θ), w * θ))))),
        (∀ r : unitInterval, pa r ∈ torus (range ∘ (hP.frame ha hm).lower)) ∧
        (∀ r : unitInterval, pb r ∈ torus (range ∘ (hP.frame ha hm).meridianSystem)) ∧
        (∀ r : unitInterval,
          pc r ∈ torus (range ∘ (hP.frame ha hm).middleSystem hε hε')) ∧
        (∀ f : C(S, Circle), Circle.displacement (ClassExistence.productMap f) pa =
          Circle.displacement (ClassExistence.productMap f) pb +
            Circle.displacement (ClassExistence.productMap f) pc) ∧
        ∀ (f : C(S, Circle)) (H : Fin (t + 1) → C(ℝ, ℝ))
          (hcm : IsCurveFamily ((hP.frame ha hm).middleSystem hε hε')),
          (∀ k r, Circle.exp (H k r) =
            f ((hP.frame ha hm).middleSystem hε hε' k (Circle.exp r))) →
          (∀ k, k ≠ Fin.last t → Circle.degree
            (f.comp ⟨(hP.frame ha hm).middleSystem hε hε' k, hcm.continuous k⟩) = 0) →
          ∀ r : Fin (t + 1) → ℝ, SymmetricProductSpace.mk
              (fun k => (hP.frame ha hm).middleSystem hε hε' k (Circle.exp (r k))) =
            SymmetricProductSpace.mk
              (update (Mu ∘ P) (τ.symm (Fin.last t)) (F.torus (gam p (w * θ), w * θ))) →
            |r (Fin.last t)| < π →
            Circle.displacement (ClassExistence.productMap f) pc =
              (∑ k, (H k (r k) - H k 0)) / (2 * π) := by
  obtain ⟨B, T, θ', hθ', hB, hBeq, hTeq, hcurve, hclass⟩ :=
    exists_pushSpiral hP ha hm hS hc h hε3 hεr hK hadm hWF hstrand hlines hlow hσ htor hann
      hw hwb hbW p hfall j hj
  have hwW : w < W := hwb.trans hbW
  obtain ⟨η, hp⟩ := hstrand p
  have hTθ : ∀ r ∈ Icc (0 : ℝ) 1, T (-(w * r)) = c + σ (-(w * r)) - gam p (w * r) := fun r hr => by
    rw [hTeq _ (by rw [abs_neg, abs_of_nonneg (mul_nonneg hw.le hr.1)]; nlinarith [hr.2]), neg_neg]
  obtain rfl : θ = θ' := by
    have hγ : ContinuousOn (gam p) (Icc 0 w) := fun y hy => (hp.differentiableAt y
      ⟨by linarith [hy.1], by linarith [hy.2]⟩).continuousAt.continuousWithinAt
    refine (existsUnique_levelHeight hε hε' hw hwb.le hσ.continuous hγ hfall hj).unique
      ⟨hθ, heq⟩ ⟨Ioo_subset_Icc_self hθ', ?_⟩
    have e := hcurve
    rw [spiralCurve, hTθ θ' (Ioo_subset_Icc_self hθ'), mul_right_inj' Real.two_pi_pos.ne'] at e
    exact e
  have hw' : w < W ∧ w < 1 / 2 := ⟨hwW, by linarith [F.radius_lt]⟩
  obtain ⟨-, hv⟩ := pushTurn_mem_inter hP ha hm hstrand hlow htor hann hw' hw hθ p (hTθ θ hθ)
    (hε := hε) (hε' := hε') hcurve
  rw [hcir] at hv
  obtain ⟨v, hvV, hloc⟩ := exists_matchedGenerator (hS := hS) (hc := hc) h hMu hPm hv
  have hVm := matched_mem (fun k i => (hMu k i).1.mapsTo) hPm hv
  have hVp : update (Mu ∘ P) (τ.symm (Fin.last t)) (F.torus (gam p (w * θ), w * θ)) (cir p) =
      F.torus (gam p (w * θ), w * θ) := by rw [hcir, update_self]
  obtain ⟨ψ, -, hbase, hzero, hlens, -, ⟨u, Ψ, Φ, hu, huΨ, hΨlast, hΨ, hΦc, hΦ,
      hsides, hfactors⟩, hodd⟩ :=
    hclass hx hvV hcir hPp hVp hloc
  refine ⟨v, ψ, hvV, hGood x v ψ τ P _ p B T θ j u Ψ Φ hx hvV hPm hVm hcir hPp hVp hθ' hB hBeq
    hTeq hcurve hloc hu huΨ hΨlast hΨ hΦc hΦ hsides hfactors, hbase,
    fun z hz hzs => hzero z ?_ ?_, hlens,
    hodd, ?_⟩
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨h1, h2⟩ := mem_Icc.1 (uIcc_of_le hθ.1 ▸ hy.1)
    have hy1 : |y.2| ≤ 1 := abs_le.2 ⟨by linarith, by linarith [hθ.2]⟩
    refine hzs _ ?_ (hBeq y hy1)
    show |w * y.2| < W
    rw [abs_mul, abs_of_pos hw]
    exact lt_of_le_of_lt (mul_le_of_le_one_right hw.le hy1) hwW
  · rintro i ⟨⟨s, y⟩, hy, e⟩
    exact hz i s y hy e.symm
  -- the edges
  set G' := hP.frame ha hm
  have hwr : ε ≤ G'.radius := by linarith
  have hcm : IsCurveFamily (G'.middleSystem hε hε') :=
    Diag.isCurveFamily_of_isSmoothEmbedding
      (G'.isSmoothEmbedding_middleSystem hε (hε2.trans (by norm_num)) hwr)
      (G'.disjoint_middleSystem hε (hε2.trans (by norm_num)) hwr)
  have hq : G'.middleSystem hε hε' (Fin.last t) (Circle.exp π) =
      G.torus (1 / 2, middleHeight hε hε' (1 / 2)) := by
    rw [middleSystem_last_exp, show π / (2 * π) = 1 / 2 by field_simp]
    rfl
  have hqc : ((1 / 2 : ℝ), middleHeight hε hε' (1 / 2)) ∈ cross G'.radius :=
    diagonalHeight_mem_cross (η := 1 / 8) (c := 3 / 10) (by norm_num) (by norm_num) hε hε'
      (by norm_num) (by norm_num) hwr _
  obtain ⟨A, Bp, Cp, hA, hBp, hCp, hsum, hCd⟩ :=
    exists_spiralEdges G' hε hε' hcm (x := SymmetricProductSpace.mk P)
      (v := SymmetricProductSpace.mk
        (update (Mu ∘ P) (τ.symm (Fin.last t)) (F.torus (gam p (w * θ), w * θ))))
      (hx ▸ hvV ▸ hu.choose) huΨ fun z hz k hk => by
      have hzb : z ∈ closedBall (0 : ℂ) 1 := mem_closedBall_zero_iff.2 hz.le
      rw [hq] at hk
      by_cases hτk : τ k = Fin.last t
      · obtain rfl : k = τ.symm (Fin.last t) := τ.eq_symm_apply.2 hτk
        obtain ⟨hy, -⟩ := hΦ.mapsTo hzb
        obtain ⟨h1, h2⟩ := mem_Icc.1 (uIcc_of_le hθ.1 ▸ hy)
        rw [hΨlast, comp_apply, hBeq _ (abs_le.2 ⟨by linarith, by linarith [hθ.2]⟩),
          strand_eq_torus htor] at hk
        have hu1 : |-(w * (Φ z).2)| < W := by
          rw [abs_neg, abs_of_nonneg (mul_nonneg hw.le h1)]
          nlinarith [hθ.2]
        obtain ⟨⟨i, hi⟩, -⟩ := (hann (-(w * (Φ z).2), _) hu1).2 _ (Or.inr (mem_cross.2
          ((mem_cross.1 hqc).imp (fun ⟨l, hl⟩ => ⟨l, hl.trans_le (by
              show w₀ ≤ G.radius
              linarith [hP.le_radius, hP.pos])⟩)
            fun ⟨l, hl⟩ => ⟨l, hl.trans_le (by
              show w₀ ≤ G.radius
              linarith [hP.le_radius, hP.pos])⟩))) hk
        simp only at hi
        have hn1 : (-1 : ℝ) < i := by nlinarith [hθ.2, hw'.2]
        have hn2 : (i : ℝ) < 0 := by nlinarith
        have hn1' : (-1 : ℤ) < i := by exact_mod_cast hn1
        have hn2' : i < 0 := by exact_mod_cast hn2
        omega
      · refine hτk (G'.eq_of_mem_piece (hΨ k hτk ⟨z, hzb, rfl⟩) ?_)
        simp only [TriangleFrame.piece, Fin.snoc_last]
        exact ⟨_, hqc, hk.symm⟩
  exact ⟨A, Bp, Cp, hA, hBp, hCp, hsum, fun f H _ hH h0 r hr hlast => hCd f H hH h0 r hr hlast⟩

omit [Nonempty S] [CompactSpace S] [Finite ι] in
/-- **The values of the levels.**  They are `R - 2 π μ j`, with `R` bounded and free of `j`. -/
theorem exists_levelValue (hlow : G.lower = F.lower)
    (htor : G.torus = fun x => F.torus (x.2 + c + σ x.1, -x.1))
    (hann : ∀ x : ℝ × ℝ, |x.1| < W → (∀ i (p : ℝ × ℝ), |p.2| < 1 → G.band i p ≠ G.torus x) ∧
      ∀ y : ℝ × ℝ, |y.1| < W ∨ y ∈ cross G.radius → G.torus x = G.torus y →
        (∃ i : ℤ, x.1 - y.1 = i) ∧ ∃ j : ℤ, x.2 - y.2 = j)
    (hstrand : ∀ p, ∃ η, IsStrand F.torus F.lower (cir p) (gam p 0) η W L (gam p))
    {w : ℝ} (hw : 0 < w) (hwW : w < W) (hw2 : w < 1 / 2) (p : ι) (f : C(S, Circle)) {μ : ℤ}
    {W₁ C : ℝ} {U : ℝ × ℝ → ℝ} (hWW : W ≤ W₁) (hW₁ : W₁ < F.radius)
    (hUc : ContinuousOn U {x | |x.2| ≤ W₁})
    (hUe : ∀ x : ℝ × ℝ, |x.2| ≤ W₁ → Circle.exp (U x) = f (F.torus x))
    (hUp : ∀ x : ℝ × ℝ, |x.2| ≤ W₁ → U (x.1 + 1, x.2) = U x + 2 * π * μ)
    (hUb : ∀ x : ℝ × ℝ, |x.2| ≤ W₁ → |U x - 2 * π * μ * x.1| ≤ C)
    (hgam : |gam p 0| ≤ C) {La H : Fin (t + 1) → C(ℝ, ℝ)}
    (hLa : ∀ k s, Circle.exp (La k s) = f (F.lower k (Circle.exp s)) ∧
      La k (s + 2 * π) = La k s ∧ |La k s| ≤ C)
    (hH : ∀ k, k ≠ Fin.last t → ∀ s, |H k s| ≤ C)
    (hHU : ∀ u ∈ Ioc (-W) 0, H (Fin.last t) (2 * π * u) =
      U (middleHeight hε hε' u + c + σ u, -u))
    (hPm : ∀ k, P k ∈ range ((hP.frame ha hm).lower k) ∩
      range ((hP.frame ha hm).meridianSystem (τ k)))
    (hMu : ∀ (k : Fin (t + 1)) (i : Fin t),
      MapsTo Mu (range ((hP.frame ha hm).lower k) ∩
          range ((hP.frame ha hm).meridianSystem i.castSucc))
        (range ((hP.frame ha hm).lower k) ∩
          range ((hP.frame ha hm).middleSystem hε hε' i.castSucc)))
    (hcir : cir p = τ.symm (Fin.last t)) :
    ∃ R : ℝ, |R| ≤ (2 * t + 4) * C + 2 * π * |(μ : ℝ)| * C ∧ ∀ θ ∈ Icc (0 : ℝ) 1, ∀ j : ℤ,
      middleHeight hε hε' (-(w * θ)) + (c + σ (-(w * θ)) - gam p (w * θ)) = j →
      ∃ sv r : Fin (t + 1) → ℝ,
        SymmetricProductSpace.mk (fun k => (hP.frame ha hm).lower k (Circle.exp (sv k))) =
          SymmetricProductSpace.mk
            (update (Mu ∘ P) (τ.symm (Fin.last t)) (F.torus (gam p (w * θ), w * θ))) ∧
        SymmetricProductSpace.mk
            (fun k => (hP.frame ha hm).middleSystem hε hε' k (Circle.exp (r k))) =
          SymmetricProductSpace.mk
            (update (Mu ∘ P) (τ.symm (Fin.last t)) (F.torus (gam p (w * θ), w * θ))) ∧
        r (Fin.last t) = 2 * π * -(w * θ) ∧
        ∑ k, (La k (sv k) - H k (r k)) = R - 2 * π * μ * j := by
  classical
  set G' := hP.frame ha hm
  set k₀ := τ.symm (Fin.last t) with hk₀
  obtain ⟨η, hp⟩ := hstrand p
  have hγ : ContinuousOn (gam p) (Icc 0 w) := fun y hy => (hp.differentiableAt y
    ⟨by linarith [hy.1], by linarith [hy.2]⟩).continuousAt.continuousWithinAt
  have hon : ∀ y ∈ Icc 0 w, F.torus (gam p y, y) ∈ range (F.lower k₀) := fun y hy =>
    hcir ▸ hp.mem y ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have hon' : ∀ y ∈ Icc 0 w, ∀ s, F.lower k₀ (Circle.exp s) = F.torus (gam p y, y) →
      G'.lower k₀ (Circle.exp s) = F.torus (gam p y, y) := fun y hy s hs => by
    rw [strand_eq_torus htor] at hs ⊢
    exact (frame_lower_eq hP ha hm hann ⟨hwW, hw2⟩
      ⟨by linarith [hy.2], by linarith [hy.1]⟩ _ (hlow.symm ▸ hs)).1
  choose sA hsA using fun k (x : S) => show ∃ s : ℝ, x ∈ range (G'.lower k) →
      G'.lower k (Circle.exp s) = x from by
    by_cases hx : x ∈ range (G'.lower k)
    · obtain ⟨z, rfl⟩ := hx
      obtain ⟨s, rfl⟩ := Circle.exp_surjective z
      exact ⟨s, fun _ => rfl⟩
    · exact ⟨0, fun h => absurd h hx⟩
  choose sC hsC using fun k (x : S) => show ∃ s : ℝ, x ∈ range (G'.middleSystem hε hε' k) →
      G'.middleSystem hε hε' k (Circle.exp s) = x from by
    by_cases hx : x ∈ range (G'.middleSystem hε hε' k)
    · obtain ⟨z, rfl⟩ := hx
      obtain ⟨s, rfl⟩ := Circle.exp_surjective z
      exact ⟨s, fun _ => rfl⟩
    · exact ⟨0, fun h => absurd h hx⟩
  obtain ⟨z₀, hz₀⟩ := hon 0 ⟨le_rfl, hw.le⟩
  obtain ⟨s₀, rfl⟩ := Circle.exp_surjective z₀
  set V₀ := Mu ∘ P
  set R := (∑ k ∈ Finset.univ.erase k₀, La k (sA k (V₀ k))) + (La k₀ s₀ - U (gam p 0, 0)) -
    ∑ k ∈ Finset.univ.erase (Fin.last t), H k (sC k (V₀ (τ.symm k))) with hR
  refine ⟨R, ?_, fun θ hθ j hj => ?_⟩
  · have hC : 0 ≤ C := (abs_nonneg _).trans (hLa k₀ 0).2.2
    have e1 : ∀ s : Finset (Fin (t + 1)), (s.card : ℝ) ≤ t + 1 := fun s => by
      exact_mod_cast (Finset.card_le_univ s).trans_eq (Fintype.card_fin _)
    have b1 : |∑ k ∈ Finset.univ.erase k₀, La k (sA k (V₀ k))| ≤ (t + 1) * C := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ C
        fun k _ => (hLa k _).2.2).trans ?_)
      rw [nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (e1 _) hC
    have b2 : |∑ k ∈ Finset.univ.erase (Fin.last t), H k (sC k (V₀ (τ.symm k)))| ≤
        (t + 1) * C := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ C
        fun k hk => hH k (Finset.ne_of_mem_erase hk) _).trans ?_)
      rw [nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (e1 _) hC
    have b3 : |La k₀ s₀| ≤ C := (hLa k₀ _).2.2
    have b4 : |U (gam p 0, 0)| ≤ C + 2 * π * |(μ : ℝ)| * C := by
      have := hUb (gam p 0, 0) (by simpa using (hw.trans hwW).le.trans hWW)
      refine le_trans (le_of_eq (congrArg abs (sub_add_cancel (U (gam p 0, 0))
        (2 * π * μ * gam p 0)).symm)) ((abs_add_le _ _).trans (add_le_add this ?_))
      rw [abs_mul, abs_mul, abs_of_pos Real.two_pi_pos]
      exact mul_le_mul_of_nonneg_left hgam (by positivity)
    obtain ⟨u1, v1⟩ := abs_le.1 b1
    obtain ⟨u2, v2⟩ := abs_le.1 b2
    obtain ⟨u3, v3⟩ := abs_le.1 b3
    obtain ⟨u4, v4⟩ := abs_le.1 b4
    rw [hR, abs_le]
    constructor <;> linarith
  have hy : w * θ ∈ Icc 0 w := ⟨mul_nonneg hw.le hθ.1, mul_le_of_le_one_right hw.le hθ.2⟩
  obtain ⟨z₁, hz₁⟩ := hon _ hy
  obtain ⟨s₁, rfl⟩ := Circle.exp_surjective z₁
  have hval := strandValue_sub_eq F f (fun s => (hLa k₀ s).1) (fun s => (hLa k₀ s).2.1) hγ
    (hwW.le.trans hWW) hW₁ hUc hUe hon hy hz₁ hz₀
  set V := update V₀ k₀ (F.torus (gam p (w * θ), w * θ))
  set sv : Fin (t + 1) → ℝ := fun k => if k = k₀ then s₁ else sA k (V₀ k)
  set r : Fin (t + 1) → ℝ :=
    fun k => if k = Fin.last t then 2 * π * -(w * θ) else sC k (V₀ (τ.symm k))
  have hV₀ : ∀ k, k ≠ k₀ → V₀ k ∈ range (G'.lower k) ∩
      range (G'.middleSystem hε hε' (τ k)) := fun k hk => by
    obtain ⟨i, hi⟩ := Fin.exists_castSucc_eq.2 fun e => hk (τ.eq_symm_apply.2 e)
    rw [← hi]
    exact hMu k i (hi ▸ hPm k)
  have hu : -(w * θ) ∈ Ioc (-W) 0 := ⟨by linarith [hy.2], by linarith [hy.1]⟩
  have hend : G'.middleSystem hε hε' (Fin.last t) (Circle.exp (2 * π * -(w * θ))) =
      F.torus (gam p (w * θ), w * θ) := by
    rw [middleSystem_last_exp, mul_div_cancel_left₀ _ Real.two_pi_pos.ne']
    show G.torus _ = _
    simp only [htor, neg_neg]
    refine Eq.trans ?_ (by simpa using F.torus_periodic (gam p (w * θ), w * θ) j 0 :
      F.torus (gam p (w * θ) + j, w * θ) = F.torus (gam p (w * θ), w * θ))
    exact congrArg F.torus (Prod.ext (by
      show middleHeight hε hε' (-(w * θ)) + c + σ (-(w * θ)) = _
      linarith) rfl)
  refine ⟨sv, r, congrArg SymmetricProductSpace.mk (funext fun k => ?_), ?_, if_pos rfl, ?_⟩
  · rcases eq_or_ne k k₀ with rfl | hk
    · simp only [sv, if_pos rfl, V, update_self]
      exact hon' _ hy _ hz₁
    · simp only [sv, if_neg hk, V, update_of_ne hk]
      exact hsA k _ (hV₀ k hk).1
  · refine (congrArg SymmetricProductSpace.mk (funext fun k => ?_)).trans
      ((SymmetricProductSpace.mk_eq_mk_iff V (V ∘ τ.symm)).2 ⟨τ.symm, rfl⟩).symm
    rcases eq_or_ne k (Fin.last t) with rfl | hk
    · simp only [r, if_pos rfl, comp_apply, V, ← hk₀, update_self]
      exact hend
    · have hne : τ.symm k ≠ k₀ := fun e => hk (τ.symm.injective e)
      simp only [r, if_neg hk, comp_apply, V, update_of_ne hne]
      refine hsC k _ ?_
      simpa using (hV₀ _ hne).2
  · have eL : ∑ k, La k (sv k) =
        La k₀ s₁ + ∑ k ∈ Finset.univ.erase k₀, La k (sA k (V₀ k)) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k₀)]
      congr 1
      · simp [sv]
      · exact Finset.sum_congr rfl fun k hk => by simp [sv, Finset.ne_of_mem_erase hk]
    have eH : ∑ k, H k (r k) = (U (gam p (w * θ), w * θ) + 2 * π * μ * j) +
        ∑ k ∈ Finset.univ.erase (Fin.last t), H k (sC k (V₀ (τ.symm k))) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (Fin.last t))]
      congr 1
      · simp only [r, if_pos rfl]
        rw [hHU _ hu, neg_neg, show middleHeight hε hε' (-(w * θ)) + c + σ (-(w * θ)) =
          gam p (w * θ) + j by linarith]
        have hper : Periodic (fun x => U (x, w * θ) - 2 * π * μ * x) 1 := fun x => by
          simp only [hUp (x, w * θ) (by
            show |w * θ| ≤ W₁
            rw [abs_of_nonneg hy.1]; linarith [hy.2])]
          ring
        have := hper.int_mul j (gam p (w * θ))
        simp only [mul_one] at this
        linarith
      · exact Finset.sum_congr rfl fun k hk => by simp [r, Finset.ne_of_mem_erase hk]
    rw [Finset.sum_sub_distrib, eL, eH, hR]
    linarith

end FurtherProofs.DInvariant.FloerTheory.NegativeDefinite

end
