import Canon.Lemmas.FloerTheory.AbsoluteGrading.DiagramSystems
import Canon.Lemmas.FloerTheory.AbsoluteGrading.Invariant.Proofs.Relation
import Canon.Lemmas.FloerTheory.AbsoluteGrading.Periodic.BandTranslate
import Canon.Lemmas.FloerAnalysis.ISO.BandModelExists
import Canon.Lemmas.FloerAnalysis.ISO.TransverseLift
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.AbsoluteGrading.Proofs.OfDegree.Handles

/-!
# The law of short steps

A short step replaces the cores of bands by the graphs of a small sine in them.  With the fixed
system they are a triple subordinate to the empty link, the top crossings are the top generator of
the two waves and the shift of every class of triangles from a generator with torsion is zero.  So
a degree that pointed diffeomorphisms keep and that has the degree of two-handles satisfies the
law of short steps.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.isTopIntersectionPoint_of_waves`: the top
  generator.
* `FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.isTwoHandleTriple_of_waves`: the triple.
* `FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.sub_eq_of_step`: the law of short steps. -/

open Set Function Manifold3 HeegaardFloer FloerAnalysis

open scoped Manifold ContDiff Real

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading

open _root_.FloerTheory.AbsoluteGrading

open FloerAnalysis.Isotopy (IsBandFamily bandCurve waveGraph wave topPoint)

/-- The top crossings of two different waves are the top generator of their pair. -/
theorem isTopIntersectionPoint_of_waves {D : PointedDiagram} (m : Fin D.k)
    {G : Fin D.d → ℝ × ℝ → D.Surface} (hG : IsBandFamily (range D.w) G) {v v' : ℝ × ℝ}
    (hv : |v.1| + |v.2| < 1) (hv' : |v'.1| + |v'.2| < 1) (hne : v ≠ v')
    (hl : ∀ i, range (D.lower i) = range (bandCurve G v i))
    (hu : ∀ i, range (D.upper i) = range (bandCurve G v' i)) :
    IsTopIntersectionPoint (range ∘ D.lower) (range ∘ D.upper) (D.w m)
      (SymmetricProductSpace.mk (topPoint G v v')) := by
  obtain ⟨G', h, htop⟩ := Isotopy.exists_isBandPair_wave hG hv hv' hne hl hu
  obtain ⟨R, hR⟩ := h.exists_pairRealisation
  have hθ : (R.generator fun _ => true).1 = SymmetricProductSpace.mk (topPoint G v v') :=
    congrArg SymmetricProductSpace.mk (funext fun i => (hR (i, true)).1.trans (htop i))
  rw [← hθ]
  refine ⟨(R.generator fun _ => true).2, fun y hy => ?_⟩
  obtain ⟨b, hb⟩ := R.bijective_generator.surjective ⟨y, hy⟩
  obtain rfl : (R.generator b).1 = y := congrArg Subtype.val hb
  -- the sum of the lenses that start at the top
  set val : Fin D.d × Bool → ℤ :=
    fun c => if c.2 then Isotopy.choiceDiff (fun _ => true) b c.1 else 0
  have hval : ∀ i, Isotopy.pairValue val i = Isotopy.choiceDiff (fun _ => true) b i := fun i => by
    simp [val, Isotopy.pairValue]
  obtain ⟨φ, hφ⟩ := h.exists_isDomain_spread hR (fun _ => true) b hval fun i => Or.inr rfl
  obtain ⟨μ, hμ, -⟩ := TR.existsUnique_isMaslovIndex φ
  refine ⟨φ, μ, 0, hμ, (((hφ.isWFree_iff D.w_notMem).2 (R.spread_w val)) m 0).2 rfl, ?_⟩
  rw [degreeDrop, mul_zero, sub_zero, R.index_eq hφ hμ]
  refine Finset.sum_nonneg fun i _ => ?_
  rw [hval]
  unfold Isotopy.choiceDiff
  cases b i <;> simp

/-- The waves of bands cross the circles that circles with the same point sets cross. -/
theorem crosses_bandCurve {D : PointedDiagram} {a c : Fin D.d → Circle → D.Surface}
    (ha : Isotopy.IsDiagramFamily D a) (hc : Isotopy.IsDiagramFamily D c)
    (hx : CurveFamily.Crosses a c) {K : Set D.Surface} {G : Fin D.d → ℝ × ℝ → D.Surface}
    (hG : IsBandFamily K G) {v : ℝ × ℝ} (hv : |v.1| + |v.2| < 1)
    (h : ∀ i, range (bandCurve G v i) = range (c i)) :
    CurveFamily.Crosses a (bandCurve G v) := fun j i s t hst => by
  have := D.isOfType.compactSpace
  have hT : Isotopy.IsTransverse (fun i => a i ∘ Circle.exp) (waveGraph G v) :=
    (Isotopy.isTransverse_comp_exp ha.isSmoothEmbedding hc.isSmoothEmbedding hx).of_range_eq
      (Isotopy.isCircleSystem_comp_exp hc.isSmoothEmbedding hc.disjoint (K := ∅)
        fun i => disjoint_empty _)
      (hG.isCircleSystem_waveGraph hv) fun i => ⟨i, by
        rw [Circle.exp_surjective.range_comp, ← h]
        exact (Manifold.range_circleDescent ((hG.isCircleSystem_waveGraph hv).periodic i)).symm⟩
  have := hT.velocity_circleDescent (Isotopy.isCircleSystem_comp_exp ha.isSmoothEmbedding
    ha.disjoint (K := ∅) fun i => disjoint_empty _) (hG.isCircleSystem_waveGraph hv) j i s t
  rw [Manifold.circleDescent_comp_exp] at this
  exact this hst

/-- **The triple of two waves** with a system that avoids their crossings is one of surgery on no
component. -/
theorem isTwoHandleTriple_of_waves {D : PointedDiagram} (hk : D.k = 1) (m : Fin D.k)
    {a : Fin D.d → Circle → D.Surface} {G : Fin D.d → ℝ × ℝ → D.Surface}
    (hG : IsBandFamily (range D.w) G) {r : ℝ} (hr : 0 < r) (hr1 : r < 1)
    (ha : Isotopy.IsDiagramFamily D a) (hb : Isotopy.IsDiagramFamily D (bandCurve G 0))
    (hc : Isotopy.IsDiagramFamily D (bandCurve G (r, 0)))
    (hab : CurveFamily.Crosses a (bandCurve G 0))
    (hac : CurveFamily.Crosses a (bandCurve G (r, 0)))
    (hoff : ∀ i t, Real.sin t = 0 → G i (t, 0) ∉ circleSet a) :
    IsTwoHandleTriple a (bandCurve G 0) (bandCurve G (r, 0)) (D.w m) 0 := by
  have h0 : |(0 : ℝ × ℝ).1| + |(0 : ℝ × ℝ).2| < 1 := by simp
  have hv : |((r, 0) : ℝ × ℝ).1| + |((r, 0) : ℝ × ℝ).2| < 1 := by simp [abs_of_pos hr, hr1]
  have hne : (0 : ℝ × ℝ) ≠ (r, 0) := fun h => hr.ne (congrArg Prod.fst h)
  have hsign : ∀ {g g' : Fin D.d → Circle → D.Surface}, CurveFamily.Crosses g g' →
      IsTransversePair g g' := fun h i j s t hst =>
    SmallTranslate.crossingSign_ne_zero (h i j s t hst)
  have hbc : CurveFamily.Crosses (bandCurve G 0) (bandCurve G (r, 0)) := fun i j s t hst =>
    (hG.isTransverse_waveGraph h0 hv hne).velocity_circleDescent
      (hG.isCircleSystem_waveGraph h0) (hG.isCircleSystem_waveGraph hv) i j s t hst
  have hw : ∀ (v : ℝ × ℝ) t, |v.1| + |v.2| < 1 → |wave v t| < 1 := fun v t h =>
    (Isotopy.abs_wave_le v t).trans_lt h
  -- a common point is a zero of the sine
  have hmeet : ∀ {i j s t}, G i (s, wave 0 s) = G j (t, wave (r, 0) t) →
      i = j ∧ Real.sin t = 0 ∧ ∃ l : ℤ, t = s + l * (2 * π) := fun {i j s t} e => by
    obtain rfl := hG.eq_of_apply_eq i j _ _ (hw 0 s h0) (hw _ t hv) e
    obtain ⟨h2, l, hl⟩ := (hG.isBand i).injective _ _ (hw 0 s h0) (hw _ t hv) e
    simp only [wave, Prod.fst_zero, Prod.snd_zero, zero_mul, add_zero] at h2 hl
    exact ⟨rfl, by simpa [hr.ne'] using h2.symm, -l, by push_cast; linarith⟩
  refine ⟨⟨by
      have := D.d_add_one
      rw [show D.d = D.genus by omega]
      exact D.isOfType, isAttachingFamily_of_isDiagramFamily hk ha m,
      isAttachingFamily_of_isDiagramFamily hk hb m, isAttachingFamily_of_isDiagramFamily hk hc m,
      hsign hab, hsign hac, hsign hbc, ?_⟩, Equiv.refl _, ∅, rfl, fun i j hij => ?_,
    fun i hi => absurd hi (Finset.notMem_empty i), fun i _ => ⟨?_, ?_⟩⟩
  · refine eq_empty_of_forall_notMem fun p ⟨⟨hpa, hpb⟩, hpc⟩ => ?_
    simp only [circleSet, mem_iUnion, hG.range_bandCurve, mem_range] at hpb hpc
    obtain ⟨i, s, rfl⟩ := hpb
    obtain ⟨j, t, ht⟩ := hpc
    obtain ⟨-, hsin, l, rfl⟩ := hmeet ht.symm
    refine hoff i s ?_ ?_
    · rwa [Real.sin_add_int_mul_two_pi] at hsin
    · simpa [wave] using hpa
  · rw [disjoint_left]
    simp only [hG.range_bandCurve, mem_range]
    rintro _ ⟨s, rfl⟩ ⟨t, ht⟩
    exact hij (hmeet ht.symm).1.symm
  · have hpi := Real.pi_pos
    have hset : range (bandCurve G 0 i) ∩ range (bandCurve G (r, 0) i) =
        {G i (0, 0), G i (π, 0)} := by
      simp only [hG.range_bandCurve]
      refine Subset.antisymm ?_ ?_
      · rintro _ ⟨⟨s, rfl⟩, t, ht⟩
        obtain ⟨-, hsin, l, rfl⟩ := hmeet ht.symm
        rw [Real.sin_add_int_mul_two_pi] at hsin
        obtain ⟨q, hq⟩ := Real.sin_eq_zero_iff.1 hsin
        simp only [wave, Prod.fst_zero, Prod.snd_zero, zero_mul, add_zero, mem_insert_iff,
          mem_singleton_iff]
        rcases Int.even_or_odd q with ⟨u, rfl⟩ | ⟨u, rfl⟩
        · left
          rw [show s = 0 + u * (2 * π) by push_cast at hq; linarith, (hG.isBand i).periodic_int]
        · right
          rw [show s = π + u * (2 * π) by push_cast at hq; linarith, (hG.isBand i).periodic_int]
      · rintro _ (rfl | rfl)
        · exact ⟨⟨0, by simp [wave]⟩, 0, by simp [wave]⟩
        · exact ⟨⟨π, by simp [wave]⟩, π, by simp [wave]⟩
    rw [Equiv.refl_apply, hset, ncard_pair]
    intro e
    obtain ⟨-, l, hl⟩ := (hG.isBand i).injective _ _ (by simp) (by simp) e
    simp only at hl
    have h1 : ((2 * l : ℤ) : ℝ) * π = (-1 : ℤ) * π := by push_cast; linarith
    have h2 : (2 * l : ℤ) = -1 := Int.cast_injective (mul_right_cancel₀ hpi.ne' h1)
    omega
  · -- the waves in between
    have hu : ∀ u : unitInterval, |((u : ℝ) * r, (0 : ℝ)).1| + |((u : ℝ) * r, (0 : ℝ)).2| < 1 :=
      fun u => by
        simp only [abs_zero, add_zero, abs_mul, abs_of_nonneg u.2.1, abs_of_pos hr]
        nlinarith [u.2.1, u.2.2]
    refine ⟨fun p => bandCurve G ((p.1 : ℝ) * r, 0) i p.2, ?_, fun u => ?_, ?_, ?_, fun p => ?_⟩
    · have hq : IsOpenQuotientMap Circle.exp :=
        ⟨Circle.exp_surjective, Circle.exp.continuous,
          Circle.isCoveringMap_exp.isLocalHomeomorph.isOpenMap⟩
      refine ((IsOpenQuotientMap.id (X := unitInterval)).prodMap hq).isQuotientMap.continuous_iff.2
        ((hG.isBand i).contMDiff.continuous.comp
          (f := fun p : unitInterval × ℝ => (p.2, wave ((p.1 : ℝ) * r, 0) p.2))
          (by unfold wave; fun_prop) |>.congr fun p =>
            (hG.bandCurve_exp (hu p.1) i p.2).symm)
    · obtain ⟨t, rfl⟩ := Circle.exp_surjective u
      show bandCurve G (((0 : unitInterval) : ℝ) * r, 0) i (Circle.exp t) = _
      rw [hG.bandCurve_exp (hu 0), hG.bandCurve_exp h0]
      simp [wave]
    · simp only [show (((1 : unitInterval) : ℝ) * r, (0 : ℝ)) = (r, 0) by simp]
      exact ((hc.isSmoothEmbedding i).isEmbedding.injective)
    · simp [Equiv.refl_apply]
    · obtain ⟨t, ht⟩ := Circle.exp_surjective p.2
      show bandCurve G _ i p.2 ∉ _
      rw [← ht, hG.bandCurve_exp (hu p.1)]
      simp only [otherCircles, empty_union, mem_insert_iff, mem_union, mem_iUnion,
        hG.range_bandCurve, mem_range, not_or, not_exists, Equiv.refl_apply]
      refine ⟨fun e => hG.notMem i (t, wave ((p.1 : ℝ) * r, 0) t) (hw _ _ (hu p.1)) (by rw [e]; exact mem_range_self m),
        fun j hj s e => ?_, fun j hj s e => ?_⟩
      · exact hj (hG.eq_of_apply_eq j i _ _ (hw 0 s h0) (hw _ _ (hu p.1)) e)
      · exact hj (hG.eq_of_apply_eq j i _ _ (hw _ s hv) (hw _ _ (hu p.1)) e)

/-- A degree that pointed diffeomorphisms keep is the same for circles with the same point
sets. -/
theorem eq_of_range_eq {δ : PointedDegree}
    (hdiffeo : ∀ (E E' : PointedDiagram) (e : E.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ E'.Surface),
      E.k = 1 → E.IsPointedDiffeomorphism E' e → ∀ (h : E'.d = E.d) (x : E.Generator)
        (y : E'.Generator) (q : Fin E.d → E.Surface), x.1 = SymmetricProductSpace.mk q →
        y.1 = SymmetricProductSpace.mk (fun i => e (q (Fin.cast h i))) → IsTorsionAt E x →
        δ E' y = δ E x)
    {D : PointedDiagram} (hk : D.k = 1) {a c c' : Fin D.d → Circle → D.Surface}
    (ha : Isotopy.IsDiagramFamily D a) (hc : Isotopy.IsDiagramFamily D c)
    (hc' : Isotopy.IsDiagramFamily D c') (hx : CurveFamily.Crosses a c)
    (hx' : CurveFamily.Crosses a c') (h : ∀ i, range (c' i) = range (c i))
    (x : (Isotopy.withCircles ha hc hx).Generator)
    (y : (Isotopy.withCircles ha hc' hx').Generator) (e : y.1 = x.1)
    (ht : IsTorsionAt (Isotopy.withCircles ha hc hx) x) :
    δ (Isotopy.withCircles ha hc' hx') y = δ (Isotopy.withCircles ha hc hx) x := by
  obtain ⟨q, -, hq⟩ := x.2.1
  exact hdiffeo (Isotopy.withCircles ha hc hx) (Isotopy.withCircles ha hc' hx')
    (Transport.realMap (Diffeomorph.refl 𝓘(ℂ) D.Surface ∞)) hk
    (isPointedDiffeomorphism_realMap (D := Isotopy.withCircles ha hc hx)
      (D' := Isotopy.withCircles ha hc' hx') (σ := Diffeomorph.refl 𝓘(ℂ) D.Surface ∞) rfl
      (congrArg range (funext fun i => (h i).symm)) (image_id _)) rfl x y q hq.symm
    (e.trans hq.symm) ht

/-- **The law of short steps.** -/
theorem sub_eq_of_step {δ : PointedDegree}
    (hdiffeo : ∀ (E E' : PointedDiagram) (e : E.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ E'.Surface),
      E.k = 1 → E.IsPointedDiffeomorphism E' e → ∀ (h : E'.d = E.d) (x : E.Generator)
        (y : E'.Generator) (q : Fin E.d → E.Surface), x.1 = SymmetricProductSpace.mk q →
        y.1 = SymmetricProductSpace.mk (fun i => e (q (Fin.cast h i))) → IsTorsionAt E x →
        δ E' y = δ E x)
    (htwo : HasTwoHandleLaw δ) (D : PointedDiagram) {a c c' : Fin D.d → Circle → D.Surface}
    (ha : Isotopy.IsDiagramFamily D a) (hc : Isotopy.IsDiagramFamily D c)
    (hc' : Isotopy.IsDiagramFamily D c') (hx : CurveFamily.Crosses a c)
    (hx' : CurveFamily.Crosses a c') (G : Fin D.d → ℝ × ℝ → D.Surface) (hk : D.k = 1)
    (hG : IsBandFamily (range D.w) G) (h0 : ∀ i, range (c i) = range fun t => G i (t, 0))
    (h1 : ∀ i, range (c' i) = range fun t => G i (t, 1 / 4 * Real.sin t))
    (hoff : ∀ i t, Real.sin t = 0 → G i (t, 0) ∉ circleSet a)
    (x : (Isotopy.withCircles ha hc hx).Generator)
    (y : (Isotopy.withCircles ha hc' hx').Generator) (μ n : ℤ)
    (ht : IsTorsionAt (Isotopy.withCircles ha hc hx) x)
    (htri : HasTriangle D a c c' x.1
      (SymmetricProductSpace.mk (topPoint G 0 ((1 / 4 : ℝ), (0 : ℝ)))) y.1 μ n) :
    δ (Isotopy.withCircles ha hc' hx') y - δ (Isotopy.withCircles ha hc hx) x =
      -((μ - 2 * n : ℤ) : ℚ) := by
  have hv0 : |(0 : ℝ × ℝ).1| + |(0 : ℝ × ℝ).2| < 1 := by simp
  have hv1 : |((1 / 4 : ℝ), (0 : ℝ)).1| + |((1 / 4 : ℝ), (0 : ℝ)).2| < 1 := by norm_num
  have hne : (0 : ℝ × ℝ) ≠ ((1 / 4 : ℝ), (0 : ℝ)) := fun h => by
    have := congrArg Prod.fst h
    norm_num at this
  have e0 : ∀ i, range (bandCurve G 0 i) = range (c i) := fun i => by
    rw [hG.range_bandCurve_zero, h0]
  have e1 : ∀ i, range (bandCurve G ((1 / 4 : ℝ), (0 : ℝ)) i) = range (c' i) := fun i => by
    rw [hG.range_bandCurve, h1]
    simp [wave]
  have hb : Isotopy.IsDiagramFamily D (bandCurve G 0) := hc.of_range_eq
    (fun i => (hG.isCircleSystem_waveGraph hv0).isSmoothEmbedding_circleDescent i) e0
  have hb' : Isotopy.IsDiagramFamily D (bandCurve G ((1 / 4 : ℝ), (0 : ℝ))) := hc'.of_range_eq
    (fun i => (hG.isCircleSystem_waveGraph hv1).isSmoothEmbedding_circleDescent i) e1
  have hxb := crosses_bandCurve ha hc hx hG hv0 e0
  have hxb' := crosses_bandCurve ha hc' hx' hG hv1 e1
  have er : range ∘ bandCurve G 0 = range ∘ c := funext e0
  have er' : range ∘ bandCurve G ((1 / 4 : ℝ), (0 : ℝ)) = range ∘ c' := funext e1
  set E := Isotopy.withCircles ha hb hxb
  have hxm : x.1 ∈ torus (range ∘ a) ∩ torus (range ∘ bandCurve G 0) := by
    rw [er]
    exact x.2
  have hym : y.1 ∈ torus (range ∘ a) ∩ torus (range ∘ bandCurve G ((1 / 4 : ℝ), (0 : ℝ))) := by
    rw [er']
    exact y.2
  -- torsion at the first vertex
  have htx : IsTorsionAt E ⟨x.1, hxm⟩ := by
    intro k hd
    refine ht k ?_
    have hd' : ∃ (φ : WhitneyClass (torus (range ∘ a)) (torus (range ∘ bandCurve G 0)) x.1 x.1)
        (ν : ℤ) (nw : Fin D.k → ℤ), IsMaslovIndex (range ∘ a) (range ∘ bandCurve G 0) φ ν ∧
        (∀ i, IsClassMultiplicity (range ∘ a) (range ∘ bandCurve G 0) (D.w i) φ (nw i)) ∧
        k = maslovDifference ν nw := hd
    rw [er] at hd'
    exact hd'
  let j : Fin D.k := ⟨0, by omega⟩
  have : Subsingleton (Fin D.k) := by rw [hk]; infer_instance
  have hT2 := isTwoHandleTriple_of_waves hk j hG (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num) ha hb
    hb' hxb hxb' hoff
  obtain ⟨ψ, hψμ, hψn⟩ : HasTriangle D a (bandCurve G 0) (bandCurve G ((1 / 4 : ℝ), (0 : ℝ))) x.1
      (SymmetricProductSpace.mk (topPoint G 0 ((1 / 4 : ℝ), (0 : ℝ)))) y.1 μ n := by
    unfold HasTriangle
    rw [er, er']
    exact htri
  have hzero : ∀ (γ : WhitneyClass (torus (range ∘ a)) (torus (range ∘ bandCurve G 0)) x.1 x.1)
      (ν l : ℤ), IsMaslovIndex (range ∘ a) (range ∘ bandCurve G 0) γ ν →
      HasClassMultiplicity SymmetricProductSpace.mk (range ∘ a) (range ∘ bandCurve G 0) (D.w j) γ
        l → ν = 2 * l := fun γ ν l hν hl => by
    have := htx (maslovDifference ν fun _ : Fin D.k => l)
      ⟨γ, ν, fun _ => l, hν, fun i => Subsingleton.elim j i ▸ hl, rfl⟩
    rw [maslovDifference, Fintype.sum_subsingleton _ j] at this
    linarith
  have hθ : SymmetricProductSpace.mk (topPoint G 0 ((1 / 4 : ℝ), (0 : ℝ))) ∈
      torus (range ∘ bandCurve G 0) ∩ torus (range ∘ bandCurve G ((1 / 4 : ℝ), (0 : ℝ))) :=
    ⟨⟨_, fun k => (Isotopy.topPoint_mem hG _ _ k).1, rfl⟩,
      ⟨_, fun k => (Isotopy.topPoint_mem hG _ _ k).2, rfl⟩⟩
  have hzK : D.w j ∈ range D.w := mem_range_self j
  -- torsion at the third vertex
  have hty : IsTorsionAt (Isotopy.withCircles ha hb' hxb') ⟨y.1, hym⟩ := by
    rintro k ⟨φ, ν, nw, hν, hn, rfl⟩
    rw [maslovDifference, Fintype.sum_subsingleton _ j,
      eq_two_mul_of_waves hT2.1 hG hzK hv0 hv1 hne hxm hθ hym hzero ψ hν (hn j)]
    ring
  have htop := isTopIntersectionPoint_of_waves
    (D := Isotopy.withCircles hb hb' fun i l s t h =>
      SmallTranslate.crosses_of_isTransversePair hT2.1.2.2.2.2.2.2.1 i l s t h)
    j hG hv0 hv1 hne (fun _ => rfl) fun _ => rfl
  have key := htwo E (c := bandCurve G ((1 / 4 : ℝ), (0 : ℝ)))
    ⟨hb'.isSmoothEmbedding, hb'.disjoint, hb'.w_notMem, hb'.component⟩ hxb' j 0 ⟨x.1, hxm⟩
    ⟨y.1, hym⟩ _ ψ 0 (μ - 2 * n) hk htx hty hT2 htop ⟨μ, n, hψμ, hψn j, rfl⟩
    (hasTriangleShift_zero_of_waves hT2.1 hG hzK hv0 hv1 hne hT2 hxm hθ hzero ψ)
  rw [eq_of_range_eq hdiffeo hk ha hb hc hxb hx (fun i => (e0 i).symm) ⟨x.1, hxm⟩ x rfl htx,
    eq_of_range_eq hdiffeo hk ha hb' hc' hxb' hx' (fun i => (e1 i).symm) ⟨y.1, hym⟩ y rfl hty]
  exact key.trans (by rw [triangleDegree, zero_sub])

end FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading

end
