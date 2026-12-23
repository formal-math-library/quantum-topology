/-
Lemmas only: small waves of a band family have copies of the generators of the cores, matched by
units at their tops, and triangles between the copies form no cycle.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Finger.Proofs.Birth
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Proofs.TriangleMatrix
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Proofs.WaveRegions
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Shifts

/-!
# Shifts by small waves

When the lower circles of a based diagram cross the cores of bands off the zeros of the sine,
every family of small multiples of the sine has copies of the generators of the cores.  Two
different ones are matched through their top in either order, and the non-negative triangles
between all copies form no cycle, so products of such matchings are triangular.

## Main results

* `FloerTheory.BorderedUniqueness.exists_waveShifts`: the copies.
* `FloerTheory.BorderedUniqueness.exists_domain_of_triangleMatrix_ne_zero`: the domains of entries.
-/

open Set Function Filter Topology HeegaardFloer Manifold3 FloerAnalysis
open FloerAnalysis.Isotopy (IsBandFamily IsCircleWitness bandCurve topPoint)
open FarFloer.Based (BasedDiagram MultiAnalyticData)
open FarFloer.Based.Isotopy (IsDiagramFamily withCircles withTriple isDiagramFamily_lower)
open FarFloer.Signs (HasWaveRegion)
open scoped Manifold ContDiff Real

noncomputable section

namespace FloerTheory.BorderedUniqueness

open Finger (IsFingerMatched)

/-- An entry that is not zero has a non-negative domain that vanishes at the basepoints. -/
theorem exists_domain_of_triangleMatrix_ne_zero {n : ℕ} {N : FarFloer.Based.MultiDiagram n}
    {i j l : Fin n}
    (Δ : MultiAnalyticData N) {Jij Jjl Jil : N.PathOn} {t : ℝ} {K : N.FamilyOn}
    (hK : IsTriangleFamily (range ∘ N.curve i) (range ∘ N.curve j) (range ∘ N.curve l) Δ.marked
      Δ.nearDiagonal Δ.metric Jij Jjl Jil t K) {θ : N.Generator j l} {x : N.Generator i j}
    {v : N.Generator i l} (h : triangleMatrix K θ x v ≠ 0) :
    ∃ f : N.Surface → ℤ, HS.IsTriangleDomain (N.curve i) (N.curve j) (N.curve l) x.1 θ.1 v.1 f ∧
      (∀ u ∈ range N.w, f u = 0) ∧
      ∀ u ∈ (univ \ (circleSet (N.curve i) ∪ circleSet (N.curve j))) \ circleSet (N.curve l),
        0 ≤ f u := by
  obtain ⟨u, ψ, hψ, -, hu⟩ := nonempty_rigidTriangles_of_triangleMatrix_ne_zero h
  obtain ⟨f, hf, hfw, hnn, -⟩ := FarFloer.Based.HS.exists_nonneg_domain_of_mem_moduli Δ hK hψ hu
  exact ⟨f, hf, hfw, hnn⟩

/-- What small waves `b k` get from the cores: copies of the generators near the old crossings
with regions at the tops, units there, and no cycle of triangles. -/
structure IsWaveShifts {ι : Type*} (D : BasedDiagram) (G : Fin D.d → ℝ × ℝ → D.Surface)
    (Q : Set D.Surface) (U : D.Surface → Set D.Surface) (ε : ℝ) (b : ι → ℝ)
    {hc₀ : IsDiagramFamily D (bandCurve G 0)}
    {hx₀ : CurveFamily.Crosses D.lower (bandCurve G 0)}
    {hd : ∀ k, IsDiagramFamily D (bandCurve G (b k, 0))}
    {hx : ∀ k, CurveFamily.Crosses D.lower (bandCurve G (b k, 0))}
    (e : ∀ k, (withCircles (isDiagramFamily_lower D) hc₀ hx₀).Generator ≃
      (withCircles (isDiagramFamily_lower D) (hd k) (hx k)).Generator) : Prop where
  /-- The waves keep the witness. -/
  witness : ∀ k, IsCircleWitness (range D.w) Q D.lower (bandCurve G (b k, 0))
  /-- Two different waves are in general position with the lower circles. -/
  generic : ∀ k l, b k ≠ b l → CurveFamily.Crosses (bandCurve G (b k, 0)) (bandCurve G (b l, 0)) ∧
    circleSet D.lower ∩ circleSet (bandCurve G (b k, 0)) ∩ circleSet (bandCurve G (b l, 0)) = ∅
  /-- The copies, on the same circles and near, with regions at the tops. -/
  copies : ∀ g, ∃ (σ : Equiv.Perm (Fin D.d)) (p : Fin D.d → D.Surface)
      (y : ι → Fin D.d → D.Surface),
    (∀ m, p m ∈ range (D.lower m) ∩ range (bandCurve G 0 (σ m))) ∧
    (∀ k m, y k m ∈ range (D.lower m) ∩ range (bandCurve G (b k, 0) (σ m)) ∧ y k m ∈ U (p m) ∧
      (b k = 0 → y k m = p m)) ∧
    g.1 = SymmetricProductSpace.mk p ∧ (∀ k, (e k g).1 = SymmetricProductSpace.mk (y k)) ∧
    ∀ k l, b k ≠ b l → ∀ m,
      HasWaveRegion G D.lower ε (b k, 0) (b l, 0) m (σ m) (y k m) (y l m)
  /-- Copies are matched. -/
  matched : ∀ k l, b k ≠ b l → ∀ hkl h3,
    (withTriple (isDiagramFamily_lower D) (hd k) (hd l) (hx k) hkl (hx l) h3).IsAdmissible ∧
    IsFingerMatched D G (b k, 0) (b l, 0) (hd k) (hd l) (hx k) (hx l) hkl h3
      fun x y => ∃ g, (e k g).1 = x ∧ (e l g).1 = y
  /-- Non-negative triangles between any copies form no cycle. -/
  acyclic : ∀ g, ¬ Relation.TransGen (fun g g' => g ≠ g' ∧ ∃ k l z f,
    HS.IsTriangleDomain D.lower (bandCurve G (b k, 0)) (bandCurve G (b l, 0)) (e k g).1 z
      (e l g').1 f ∧ (∀ u ∈ range D.w, f u = 0) ∧
      ∀ u ∈ (univ \ (circleSet D.lower ∪ circleSet (bandCurve G (b k, 0)))) \
        circleSet (bandCurve G (b l, 0)), 0 ≤ f u) g g

/-- **Shifts by small waves.** -/
theorem exists_waveShifts {ι : Type*} {D : BasedDiagram} {Q : Set D.Surface}
    {G : Fin D.d → ℝ × ℝ → D.Surface} (hc₀ : IsDiagramFamily D (bandCurve G 0))
    (hx₀ : CurveFamily.Crosses D.lower (bandCurve G 0)) (hQ : Q.Finite)
    (hwit : IsCircleWitness (range D.w) Q D.lower (bandCurve G 0))
    (hG : IsBandFamily (range D.w ∪ Q) G)
    (hoff : ∀ i u, Real.sin u = 0 → G i (u, 0) ∉ circleSet D.lower)
    {U : D.Surface → Set D.Surface}
    (hU : ∀ p ∈ circleSet D.lower ∩ circleSet (bandCurve G 0), U p ∈ 𝓝 p) :
    ∃ τ > 0, ∃ ε > 0, ∀ b : ι → ℝ, (∀ k, |b k| < τ) →
      ∃ (hd : ∀ k, IsDiagramFamily D (bandCurve G (b k, 0)))
        (hx : ∀ k, CurveFamily.Crosses D.lower (bandCurve G (b k, 0)))
        (e : ∀ k, (withCircles (isDiagramFamily_lower D) hc₀ hx₀).Generator ≃
          (withCircles (isDiagramFamily_lower D) (hd k) (hx k)).Generator),
        IsWaveShifts D G Q U ε b e := by
  classical
  have : Nonempty (Fin D.d) := ⟨⟨0, D.d_pos⟩⟩
  let D₀ := withCircles (isDiagramFamily_lower D) hc₀ hx₀
  have haf := D₀.isCurveFamily_lower
  have hb₀ := D₀.isCurveFamily_upper
  have hexp : ∀ i u, bandCurve G 0 i (Circle.exp u) = G i (u, 0) := fun i u => by
    rw [Finger.bandCurve_exp hG]
    simp [FloerAnalysis.Isotopy.wave]
  set X := circleSet D.lower ∩ circleSet (bandCurve G 0)
  have hXfin : X.Finite := FloerAnalysis.finite_curves_inter haf hb₀ hx₀
  -- the regions at the crossings of the cores
  have hloc : ∀ p ∈ X, ∃ (m i : Fin D.d) (N : Set D.Surface), p ∈ range (D.lower m) ∧
      p ∈ range (bandCurve G 0 i) ∧ N ∈ 𝓝 p ∧ ∃ ε > 0, ∃ τ > 0, ∀ c c' : ℝ, |c| < τ → |c'| < τ →
        c ≠ c' → ∀ x ∈ range (D.lower m) ∩ range (bandCurve G (c, 0) i), x ∈ N →
          ∀ v ∈ range (D.lower m) ∩ range (bandCurve G (c', 0) i), v ∈ N →
            HasWaveRegion G D.lower ε (c, 0) (c', 0) m i x v := by
    rintro p ⟨hpA, hpB⟩
    obtain ⟨m, u, hu⟩ := mem_iUnion.1 hpA
    obtain ⟨i, z, hz⟩ := mem_iUnion.1 hpB
    obtain ⟨N, hN, ε, hε, τ, hτ, hreg⟩ := exists_sineRegion i (hG.isBand i) haf m
      (hb₀.contMDiff i) (hexp i) (hu.trans hz.symm) (hx₀ m i u z (hu.trans hz.symm)) fun him => by
        obtain ⟨t, rfl⟩ := Circle.exp_surjective z
        rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_im] at him
        exact hoff i t him (by rw [← hexp, hz]; exact hpA)
    have hN' : N ∈ 𝓝 p := by simpa only [← hz] using hN
    clear hN
    exact ⟨m, i, N, ⟨u, hu⟩, ⟨z, hz⟩, hN', ε, hε, τ, hτ, fun c c' hc hc' hne x hx hxN v hv hvN =>
      hreg c c' hc hc' hne _ _
        (fun t => by rw [Finger.bandCurve_exp hG]; simp [FloerAnalysis.Isotopy.wave])
        (fun t => by rw [Finger.bandCurve_exp hG]; simp [FloerAnalysis.Isotopy.wave])
        x hx hxN v hv hvN⟩
  choose! mp ip N hmp hip hN εp hεp τp hτp hreg using hloc
  obtain ⟨ε, hε, hεle⟩ : ∃ ε > 0, ∀ p ∈ X, ε ≤ εp p :=
    (((hXfin.eventually_all.2 fun p hp => eventually_le_nhds (hεp p hp)).filter_mono
      (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))).and self_mem_nhdsWithin).exists.imp
      fun e he => ⟨he.2, he.1⟩
  -- the copies, in neighbourhoods with no other crossing
  obtain ⟨τ₀, hτ₀, hcopy⟩ := exists_shiftEquivs (ι := ι) haf hb₀ hx₀ (finite_range D.w)
    (fun x ⟨k, hk⟩ => ⟨mem_univ x, fun h => h.elim
      (fun h => (isDiagramFamily_lower D).w_notMem k (hk ▸ h)) fun h => hc₀.w_notMem k (hk ▸ h)⟩)
    (FarFloer.Based.Isotopy.isAdmissible_withCircles (isDiagramFamily_lower D) hc₀ hx₀ hwit)
    hG.isBand hexp hG.eq_of_apply_eq (U := fun p => U p ∩ N p ∩ (X \ {p})ᶜ) fun p hp =>
      inter_mem (inter_mem (hU p hp) (hN p hp)) (hXfin.sdiff.isClosed.isOpen_compl.mem_nhds
        fun h => h.2 rfl)
  -- the bounds on the slopes
  have hcore : ∀ᶠ c in 𝓝 (0 : ℝ), ∀ hc : IsDiagramFamily D (bandCurve G (c, 0)),
      CurveFamily.Crosses D.lower (bandCurve G (c, 0)) := by
    have hα := FloerAnalysis.Isotopy.isCircleSystem_comp_exp (K := (∅ : Set D.Surface))
      D.lower_isSmoothEmbedding haf.disjoint fun i => disjoint_empty _
    have h₀ := FloerAnalysis.Isotopy.isTransverse_comp_exp D.lower_isSmoothEmbedding
      hc₀.isSmoothEmbedding hx₀
    simp only [show ∀ i, bandCurve G 0 i ∘ Circle.exp = fun u => G i (u, 0) from
      fun i => funext (hexp i)] at h₀
    have hev := eventually_all.2 fun j => eventually_all.2 fun i =>
      (hG.isBand i).eventually_transverse_wave (hα.contMDiff j) (hα.periodic j) (h₀ j i)
    filter_upwards [((continuous_id.prodMk continuous_const).tendsto' (0 : ℝ) (0 : ℝ × ℝ) rfl
      ).eventually hev, (continuous_abs.tendsto' (0 : ℝ) 0 abs_zero).eventually_lt_const
        one_pos] with c h hc hd j i s t hst
    have := FloerAnalysis.Isotopy.IsTransverse.velocity_circleDescent
      (α := fun j => D.lower j ∘ Circle.exp)
      (γ := FloerAnalysis.Isotopy.waveGraph G (c, 0)) (fun j i => h j i) hα
      (hG.isCircleSystem_waveGraph (by simpa using hc)) j i s t
    simp only [Manifold.circleDescent_comp_exp] at this
    exact this hst
  have hsmall : ∀ᶠ c in 𝓝 (0 : ℝ), |c| < τ₀ ∧ (∀ p ∈ X, |c| < τp p) ∧ |c| * 3 < 1 := by
    have h := fun {r : ℝ} (hr : 0 < r) =>
      (continuous_abs.tendsto' (0 : ℝ) 0 abs_zero).eventually_lt_const hr
    filter_upwards [h hτ₀, hXfin.eventually_all.2 fun p hp => h (hτp p hp),
      h (r := 1 / 3) (by norm_num)] with c h₀ h₁ h₂
    exact ⟨h₀, h₁, by linarith⟩
  obtain ⟨τ, hτ, hball⟩ := Metric.eventually_nhds_iff.1 (hsmall.and hcore)
  refine ⟨τ, hτ, ε, hε, fun b hb => ?_⟩
  have hbd : ∀ k, (|b k| < τ₀ ∧ (∀ p ∈ X, |b k| < τp p) ∧ |b k| * 3 < 1) ∧ _ := fun k =>
    hball (y := b k) (by rw [Real.dist_eq, sub_zero]; exact hb k)
  have hlt : ∀ k, |((b k, 0) : ℝ × ℝ).1| + |((b k, 0) : ℝ × ℝ).2| < 1 := fun k => by
    show |b k| + |(0 : ℝ)| < 1
    rw [abs_zero]
    linarith [abs_nonneg (b k), (hbd k).1.2.2]
  have hd : ∀ k, IsDiagramFamily D (bandCurve G (b k, 0)) := fun k => by
    have hs := hG.isCircleSystem_waveGraph (hlt k)
    refine hc₀.move (finite_range D.w).isClosed subset_rfl
      (FloerAnalysis.Isotopy.isSmoothCircleIsotopy_mono
        (hG.isSmoothCircleIsotopy_bandCurve (v := 0) (by simp) (hlt k)) subset_union_left)
      hs.isSmoothEmbedding_circleDescent fun i j hij => ?_
    simp only [bandCurve, Manifold.range_circleDescent (hs.periodic _)]
    exact hs.disjoint hij
  have hx : ∀ k, CurveFamily.Crosses D.lower (bandCurve G (b k, 0)) := fun k => (hbd k).2 (hd k)
  obtain ⟨e, hcopies, hac⟩ := hcopy (fun k _ s => b k * Real.sin s)
    (fun k _ => Real.differentiable_sin.const_mul _) (fun k _ s => by simp [Real.sin_add_two_pi])
    (fun k _ s => ⟨by
      rw [abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one s)).trans_lt (hbd k).1.1, by
      rw [deriv_const_mul _ (Real.differentiable_sin s), Real.deriv_sin, abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one s)).trans_lt (hbd k).1.1⟩)
    (fun k => bandCurve G (b k, 0))
    (fun k => (withCircles (isDiagramFamily_lower D) (hd k) (hx k)).isCurveFamily_upper)
    fun k i s => by rw [Finger.bandCurve_exp hG]; simp [FloerAnalysis.Isotopy.wave]
  have hwitk : ∀ k, IsCircleWitness (range D.w) Q D.lower (bandCurve G (b k, 0)) := fun k =>
    hwit.move ((finite_range D.w).union hQ).isClosed subset_rfl
      (hG.isSmoothCircleIsotopy_bandCurve (v := 0) (by simp) (hlt k))
  -- regions at the tops of two copies
  have hcopy' : ∀ g, ∃ (σ : Equiv.Perm (Fin D.d)) (p : Fin D.d → D.Surface)
      (y : ι → Fin D.d → D.Surface),
      (∀ m, p m ∈ range (D.lower m) ∩ range (bandCurve G 0 (σ m))) ∧
      (∀ k m, y k m ∈ range (D.lower m) ∩ range (bandCurve G (b k, 0) (σ m)) ∧ y k m ∈ U (p m) ∧
        (b k = 0 → y k m = p m)) ∧
      g.1 = SymmetricProductSpace.mk p ∧ (∀ k, (e k g).1 = SymmetricProductSpace.mk (y k)) ∧
      ∀ k l, b k ≠ b l → ∀ m,
        HasWaveRegion G D.lower ε (b k, 0) (b l, 0) m (σ m) (y k m) (y l m) := by
    intro g
    obtain ⟨σ, p, y, hp, hy, hgp, hey⟩ := hcopies g
    have hpX : ∀ m, p m ∈ X := fun m =>
      ⟨mem_iUnion.2 ⟨m, (hp m).1⟩, mem_iUnion.2 ⟨σ m, (hp m).2⟩⟩
    have hm : ∀ m, mp (p m) = m := fun m => by
      by_contra hne
      exact disjoint_left.1 (haf.disjoint hne) (hmp _ (hpX m)) (hp m).1
    have hi : ∀ m, ip (p m) = σ m := fun m => by
      by_contra hne
      exact disjoint_left.1 (hb₀.disjoint hne) (hip _ (hpX m)) (hp m).2
    refine ⟨σ, p, y, hp, fun k m => ⟨(hy k m).1, (hy k m).2.1.1, fun h0 => ?_⟩, hgp, hey,
      fun k l hkl m => ?_⟩
    · have hmem := (hy k m).1
      rw [h0] at hmem
      by_contra hne
      exact (hy k m).2.2 ⟨⟨mem_iUnion.2 ⟨m, hmem.1⟩, mem_iUnion.2 ⟨σ m, hmem.2⟩⟩, hne⟩
    · have h := hreg _ (hpX m) _ _ ((hbd k).1.2.1 _ (hpX m)) ((hbd l).1.2.1 _ (hpX m)) hkl
      rw [hm, hi] at h
      obtain ⟨S, E, Φ, Ψ, φ, hR, hS, h1, h2, h3⟩ :=
        h _ (hy k m).1 (hy k m).2.1.2 _ (hy l m).1 (hy l m).2.1.2
      exact ⟨S, E, Φ, Ψ, φ, hR, hS.trans (image_mono fun q hq =>
        ⟨hq.1, by linarith [hq.2, hεle _ (hpX m)]⟩), h1, h2, h3⟩
  refine ⟨hd, hx, e, hwitk, fun k l hkl => ⟨?_, ?_⟩, hcopy', fun k l hkl hcr h3 => ?_, hac⟩
  · exact fun i j s t hst => (hG.isTransverse_waveGraph (hlt k) (hlt l) fun h =>
      hkl (congrArg Prod.fst h)).velocity_circleDescent (hG.isCircleSystem_waveGraph (hlt k))
        (hG.isCircleSystem_waveGraph (hlt l)) i j s t hst
  · refine FarFloer.Based.Isotopy.inter_waves_eq_empty hG (hlt k) (hlt l) fun i t ht => ?_
    have h0 : Real.sin t = 0 :=
      (mul_eq_zero.1 (show (b k - b l) * Real.sin t = 0 by
        simpa [FloerAnalysis.Isotopy.wave] using ht)).resolve_left (sub_ne_zero.2 hkl)
    simpa [FloerAnalysis.Isotopy.wave, h0] using hoff i t h0
  have hsum : |b l - b k| + |(0 : ℝ) - 0| < 1 - (|b k| + |(0 : ℝ)|) := by
    rw [sub_zero, abs_zero]
    linarith [abs_sub (b l) (b k), (hbd k).1.2.2, (hbd l).1.2.2, abs_nonneg (b k),
      abs_nonneg (b l)]
  have hadm := FarFloer.Based.Isotopy.isAdmissible_waveTriple (v := (b k, 0)) (v' := (b l, 0)) hG
    (by linarith [hsum]) (isDiagramFamily_lower D) (hd k) (hd l) (hx k) hcr (hx l) h3 (hwitk k)
  have hne : ((b k, 0) : ℝ × ℝ) ≠ (b l, 0) := fun h => hkl (congrArg Prod.fst h)
  have hR : ∀ (x : (withCircles (isDiagramFamily_lower D) (hd k) (hx k)).Generator)
      (z : (withCircles (isDiagramFamily_lower D) (hd l) (hx l)).Generator),
      (∃ g, (e k g).1 = x.1 ∧ (e l g).1 = z.1) →
      ∃ (τ : Equiv.Perm (Fin D.d)) (p p' : Fin D.d → D.Surface),
        x.1 = SymmetricProductSpace.mk p ∧ z.1 = SymmetricProductSpace.mk p' ∧
        ∀ m, HasWaveRegion G D.lower ε (b k, 0) (b l, 0) m (τ m) (p m) (p' m) := by
    rintro x z ⟨g, hgx, hgz⟩
    obtain ⟨σ, p, y, -, -, -, hey, hyreg⟩ := hcopy' g
    exact ⟨σ, y k, y l, hgx.symm.trans (hey k), hgz.symm.trans (hey l), hyreg k l hkl⟩
  exact ⟨hadm, Finger.eventually_ncard_eq_one_of_waveRegions
      (D := D) (R := fun x z => ∃ g, (e k g).1 = x ∧ (e l g).1 = z) hG (hlt k) hsum hne
      (hwitk k) hadm hε hR,
    Finger.exists_nhds_ncard_eq_one_of_waveRegions
      (D := D) (R := fun x z => ∃ g, (e k g).1 = x ∧ (e l g).1 = z) hG (hlt k) hsum hne
      (hwitk k) hadm hε hR⟩

end FloerTheory.BorderedUniqueness

end
