/-
Lemmas only: test points of the capped left piece at two small waves.
-/
import Canon.Lemmas.BorderedFloer.Gluing.NiceBordered
import Canon.Lemmas.FloerApplications.Based.Isotopy.BandModel
import Canon.Lemmas.FloerApplications.Based.Isotopy.Witness
import Canon.Lemmas.FloerApplications.Signs.Marked.Proofs.Isotopy
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Cap.LeftGenerators
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Glue.Steps
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Split.Exclusion.Proofs.FarPoints
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Split.Exclusion.Proofs.LeftDisc
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Split.Exclusion.Proofs.WaveIndex
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Proofs.WaveShifts
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Upper.Pushed

/-!
# Test points of the left piece

For a nice admissible left piece and two small waves in the left bands, one of them the cores,
finitely many points of the left part and the basepoint decide the classes of triangles through
the top from a thin start: non-negative at these points, zero at the basepoint and of index at
most zero, they end at the thin vertex and vanish off the thin triangles.

## Main results

* `FloerTheory.BorderedUniqueness.topPoint_scale`: tops in scaled bands.
* `FloerTheory.BorderedUniqueness.exists_leftTests`: the points.
-/

open scoped Manifold ContDiff Topology ENNReal Real
open Set Filter Function Metric HeegaardFloer FloerAnalysis BorderedFloer BorderedFloer.Gluing
open Manifold3 CurveFamily
open FloerAnalysis.Isotopy (IsBand IsBandFamily IsCircleWitness bandCurve wave waveArg topPoint
  topAngle)
open FarFloer.Based hiding MultiDiagram
open FarFloer.Based.Isotopy (IsDiagramFamily withCircles isDiagramFamily_lower
  isDiagramFamily_upper)
open FloerTheory.BorderedUniqueness.Cap FloerTheory.BorderedUniqueness.Glue
open FarFloer.Signs (HasWaveRegion)

noncomputable section

namespace FloerTheory.BorderedUniqueness

/-- The tops of waves in scaled bands are those of the scaled waves. -/
theorem topPoint_scale {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
    {n : Type*} {G : n → ℝ × ℝ → S} (hG : ∀ i, IsBand (G i)) {ρ : ℝ} (hρ : 0 < ρ) (v v' : ℝ × ℝ) :
    topPoint (fun i q => G i (q.1, ρ * q.2)) (v.1 / ρ, v.2 / ρ) (v'.1 / ρ, v'.2 / ρ) =
      topPoint G v v' := by
  have harg : waveArg (v.1 / ρ, v.2 / ρ) (v'.1 / ρ, v'.2 / ρ) = waveArg v v' := by
    rw [waveArg, waveArg, ← Complex.arg_real_mul
      (⟨(v' - v).1, -(v' - v).2⟩ : ℂ) (inv_pos.2 hρ)]
    congr 1
    refine Complex.ext ?_ ?_ <;> simp <;> ring
  have harea : ∀ i, HS.bandArea (fun q : ℝ × ℝ => G i (q.1, ρ * q.2)) (G i (0, ρ * 0)) (0, 0) =
      ρ * HS.bandArea (G i) (G i (0, 0)) (0, 0) := fun i => by
    set L : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
      (ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ρ • ContinuousLinearMap.snd ℝ ℝ ℝ) with hL
    set Γ := fun r : ℝ × ℝ => chartAt ℂ (G i (0, 0)) (G i r)
    have hd : HasFDerivAt (fun r => Γ (L r)) ((fderiv ℝ Γ (0, 0)).comp L) (0, 0) := by
      refine HasFDerivAt.comp (g := Γ) (0, 0) ?_ L.hasFDerivAt
      have hL0 : L (0, 0) = (0, 0) := by simp [hL]
      rw [hL0]
      exact ((HS.contDiffAt_chart_band (hG i) (mem_chart_source ℂ _)).differentiableAt
        one_ne_zero).hasFDerivAt
    have he : (fun r : ℝ × ℝ => chartAt ℂ (G i (0, ρ * 0)) (G i (r.1, ρ * r.2))) =
        fun r => Γ (L r) := funext fun r => by simp [Γ, hL]
    rw [HS.bandArea, he, hd.fderiv, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.comp_apply, Isotopy.signedArea_map]
    simp [hL, HS.bandArea, Γ]
  classical
  funext i
  have htop : topAngle (fun i q => G i (q.1, ρ * q.2)) (v.1 / ρ, v.2 / ρ) (v'.1 / ρ, v'.2 / ρ) i =
      topAngle G v v' i := by
    simp only [topAngle, harg, Isotopy.IsPositiveAt, harea, mul_pos_iff_of_pos_left hρ]
    congr
  show G i (_, ρ * wave _ _) = G i (_, _)
  rw [htop]
  congr 2
  simp only [wave]
  field_simp

variable {W : PointedMatchedCircle 1} {L : AnalyticBorderedDiagram W.reverse}
  {H : AnalyticBorderedDiagram W}

local instance : Nonempty (GluedSurface L H) := ⟨gluedBasepoint L H⟩

/-- The basepoint of the neck is not in the left part. -/
theorem gluedBasepoint_notMem_leftPart : gluedBasepoint L H ∉ leftPart L H := by
  rintro ⟨x, hx, he⟩
  have hn := norm_neckAt (θ := (0 : ℝ)) (show (0 : ℝ) ≤ 1 / 4 by norm_num)
  refine hx ⟨_, mem_closedBall_zero_iff.2 hn.le, ((left L H).injOn
    (mem_left_of_notMem L H (by norm_num) hx) (mem_left_of_notMem L H le_rfl ?_) he).symm⟩
  rintro ⟨z, hz, hze⟩
  rw [mem_closedBall_zero_iff] at hz
  have h := L.endChart.symm.injOn (mem_endChart_target L (hz.trans_lt (by norm_num)))
    (mem_endChart_target L (hn.trans_lt (by norm_num))) hze
  rw [h, hn] at hz
  norm_num at hz

/-- [B: UPPER-FINAL] **Left classes of index at most zero from a thin start are thin.** -/
theorem exists_leftTests {GB : Fin L.genus → ℝ × ℝ → GluedSurface L H}
    (hGL : IsLeftBands L H GB) (hadm : L.IsAdmissible) (hN : IsNiceBordered L) :
    ∃ τ > 0, ∀ v v' : ℝ, |v| < τ → |v'| < τ → v ≠ v' → (v = 0 ∨ v' = 0) →
    ∀ {Qw : Set (GluedSurface L H)} {a : Fin H.genus → Circle → GluedSurface L H}
      (h : IsRightNode L H Qw a) (i : Fin 2),
      (∃ y : h.diagram.Generator, i ∈ h.diagram.occupied y) →
    ∀ {X : Set (GluedSurface L H)}, interior X = ∅ → gluedBasepoint L H ∉ X →
    ∃ O : Set (GluedSurface L H), O.Finite ∧ gluedBasepoint L H ∈ O ∧
      O ⊆ leftPart L H ∪ {gluedBasepoint L H} ∧
      Disjoint O (X ∪ (circleSet (lowerCircle L H) ∪ circleSet (bandCurve GB (v, 0)) ∪
        circleSet (bandCurve GB (v', 0)))) ∧
      ∀ {P : Set (GluedSurface L H)} {ε : ℝ} {σ : Equiv.Perm (Fin L.genus)}
        {xs ys : Fin L.genus → GluedSurface L H}
        {Ψ : Fin L.genus → C(closedBall (0 : ℂ) 1, GluedSurface L H)},
        (∀ l, HasWaveRegion GB (leftLower L H i) ε (v, 0) (v', 0) l (σ l) (xs l) (ys l)) →
        IsThinTriangles (leftPart L H) P (leftLower L H i) (bandCurve GB (v, 0) ∘ σ)
          (bandCurve GB (v', 0) ∘ σ) xs (fun l => topPoint GB (v, 0) (v', 0) (σ l)) ys Ψ →
        ∀ vL ∈ torus (range ∘ leftLower L H i) ∩ torus (range ∘ bandCurve GB (v', 0)),
        ∀ (ψ : TriangleClass (torus (range ∘ leftLower L H i))
            (torus (range ∘ bandCurve GB (v, 0))) (torus (range ∘ bandCurve GB (v', 0)))
            (SymmetricProductSpace.mk xs)
            (SymmetricProductSpace.mk (topPoint GB (v, 0) (v', 0))) vL) (ν : ℤ),
          IsTriangleIndex (range ∘ leftLower L H i) (range ∘ bandCurve GB (v, 0))
            (range ∘ bandCurve GB (v', 0)) ψ ν → ν ≤ 0 →
          (∀ p ∈ O, ∀ n, IsTriangleMultiplicity p ψ n → 0 ≤ n) →
          IsTriangleMultiplicity (gluedBasepoint L H) ψ 0 →
          vL = SymmetricProductSpace.mk ys ∧
          ∀ q ∈ P, q ∈ leftPart L H ∪ {gluedBasepoint L H} →
            q ∉ circleSet (leftLower L H i) ∪ circleSet (bandCurve GB (v, 0)) ∪
              circleSet (bandCurve GB (v', 0)) → IsTriangleMultiplicity q ψ 0 := by
  classical
  have hT := isOfType_gluedSurface L H
  have := hT.compactSpace
  have := hT.connectedSpace
  -- the cores are the left β-circles
  have hcore : ∀ l, range (bandCurve GB 0 l) = range (leftUpper L H l) := hGL.core
  have hemb := (hGL.bands.isCircleSystem_waveGraph (v := 0) (by simp)
    ).isSmoothEmbedding_circleDescent
  have hc₀ : ∀ i, IsDiagramFamily (leftBased L H i) (bandCurve GB 0) := fun i =>
    (isDiagramFamily_upper (leftBased L H i)).of_range_eq hemb hcore
  have hx₀ : ∀ i, CurveFamily.Crosses (leftLower L H i) (bandCurve GB 0) := fun i =>
    FarFloer.Signs.crosses_of_range_eq (leftBased L H i).lower_isSmoothEmbedding
      (leftBased L H i).lower_disjoint (leftBased L H i).upper_isSmoothEmbedding
      (leftBased L H i).upper_disjoint hemb (hc₀ i).disjoint (leftBased L H i).transverse
      (congrArg range (funext hcore))
  choose Q hQ hwit using fun i => FarFloer.Based.exists_isCircleWitness
    (isAdmissible_leftBased L H i hadm)
  have hlower : ∀ i, circleSet (leftLower L H i) ⊆ circleSet (gluedBased L H).lower := fun i => by
    refine iUnion_subset fun k => subset_iUnion_of_subset
      ((lowerIndex L H).symm (lowerPlace L H i (Sum.inl k))) (Eq.subset ?_)
    exact (congrArg range (congrArg (lowerCircle L H) ((lowerIndex L H).apply_symm_apply _))).symm
  have hsub : leftCore L H ⊆ leftPart L H := image_mono fun x hx =>
    notMem_disc_of_ball (show (1 / 4 : ℝ) < 1 / 3 by norm_num) hx
  have hband : ∀ l (q : ℝ × ℝ), |q.2| < 1 → GB l q ∈ interior (leftCore L H) := fun l q hq =>
    notMem_compl_iff.1 (hGL.bands.notMem l q hq)
  -- thin bands
  have hscale : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ i : Fin 2,
      (∀ q ∈ Q i, ∀ l (r : ℝ × ℝ), |r.2| < ρ → GB l r ≠ q) ∧
      ∀ p ∈ offCurves (range ∘ leftLower L H i) (range ∘ bandCurve GB 0),
        ∃ q ∈ connectedComponentIn (offCurves (range ∘ leftLower L H i)
          (range ∘ bandCurve GB 0)) p,
          q ∈ interior {q' | ∀ l (r : ℝ × ℝ), |r.2| < ρ → GB l r ≠ q'} :=
    eventually_all.2 fun i => ((hQ i).eventually_all.2 fun q hq =>
      eventually_forall_strip_ne hGL.bands fun h => disjoint_left.1 (hwit i).1 (Or.inr hq)
        (Or.inr ((show circleSet (bandCurve GB 0) = circleSet (leftBased L H i).upper from
          iUnion_congr hcore) ▸ h))).and
      (eventually_forall_region_far hGL.bands (leftBased L H i).isCurveFamily_lower (hx₀ i))
  obtain ⟨ρ, hρQ, hρ⟩ := (hscale.and (Ioc_mem_nhdsGT one_pos)).exists
  set G : Fin L.genus → ℝ × ℝ → GluedSurface L H := fun l q => GB l (q.1, ρ * q.2) with hGdef
  have hsc : ∀ {q : ℝ × ℝ}, |q.2| < 1 → |ρ * q.2| < 1 := fun hq =>
    Surgery.abs_mul_lt hρ.1 hρ.2 hq
  have hlt : ∀ {q : ℝ × ℝ}, |q.2| < 1 → |ρ * q.2| < ρ := fun hq => by
    rw [abs_mul, abs_of_pos hρ.1]
    exact mul_lt_of_lt_one_right hρ.1 hq
  have hGK : ∀ i, IsBandFamily (range (leftBased L H i).w ∪ Q i) G := fun i =>
    { isBand := fun l => Surgery.isBand_scale (hGL.bands.isBand l) hρ.1 hρ.2
      eq_of_apply_eq := fun l j p q hp hq => hGL.bands.eq_of_apply_eq l j _ _ (hsc hp) (hsc hq)
      notMem := fun l p hp h => h.elim
        (fun ⟨_, hw⟩ => gluedBasepoint_notMem_leftPart
          ((show GB l (p.1, ρ * p.2) = gluedBasepoint L H from hw.symm) ▸
            hsub (interior_subset (hband l (p.1, ρ * p.2) (hsc hp)))))
        fun h => (hρQ i).1 _ h l _ (hlt hp) rfl }
  have hG0 : bandCurve G 0 = bandCurve GB 0 := by
    have h := bandCurve_scale GB hρ.1.ne' 0
    simp only [Prod.fst_zero, Prod.snd_zero, zero_div] at h
    exact h
  have hoff : ∀ i l u, Real.sin u = 0 → G l (u, 0) ∉ circleSet (leftLower L H i) :=
    fun i l u hu h => hGL.off l u hu (hlower i (by simpa [G] using h))
  have hw₀ : gluedBasepoint L H ∈
      interior {p | ∀ l (r : ℝ × ℝ), |r.2| < 1 → G l r ≠ p} :=
    mem_interior.2 ⟨(leftCore L H)ᶜ,
      fun p hp l r hr he => hp (he ▸ interior_subset (hband l _ (hsc hr))),
      (isSplitPiece_cappedBased L H 0).isCompact_left.isClosed.isOpen_compl,
      fun h => gluedBasepoint_notMem_leftPart (hsub h)⟩
  have hfar : ∀ i, ∀ p ∈ offCurves (range ∘ leftLower L H i) (range ∘ bandCurve G 0),
      ∃ q ∈ connectedComponentIn (offCurves (range ∘ leftLower L H i) (range ∘ bandCurve G 0)) p,
        q = gluedBasepoint L H ∨
          q ∈ leftPart L H ∩ interior {p | ∀ l (r : ℝ × ℝ), |r.2| < 1 → G l r ≠ p} := by
    intro i p hp
    rw [hG0] at hp ⊢
    have hoffeq : offCurves (range ∘ leftLower L H i) (range ∘ bandCurve GB 0) =
        offCurves (range ∘ (leftBased L H i).lower) (range ∘ (leftBased L H i).upper) :=
      congrArg (offCurves (range ∘ leftLower L H i)) (funext hcore)
    obtain ⟨q, hq, hqi⟩ := (hρQ i).2 p hp
    by_cases hqc : q ∈ interior (leftCore L H)
    · exact ⟨q, hq, Or.inr ⟨hsub (interior_subset hqc),
        by
          refine interior_mono ?_ hqi
          exact fun r hr l s hs => hr l (s.1, ρ * s.2) (hlt hs)⟩⟩
    · obtain ⟨k, hm⟩ := mem_iUnion.1 (mem_baseRegion_leftBased L H i
        (hoffeq ▸ connectedComponentIn_subset _ _ hq) hqc)
      refine ⟨_, ?_, Or.inl rfl⟩
      rw [connectedComponentIn_eq hq, hoffeq, ← connectedComponentIn_eq hm]
      refine mem_connectedComponentIn fun h => (leftBased L H i).w_notMem 0 ?_
      exact h
  have htests : ∀ i, _ := fun i => exists_waveTests (hGK i) (leftBased L H i).isCurveFamily_lower
    (show CurveFamily.Crosses (leftLower L H i) (bandCurve G 0) from hG0 ▸ hx₀ i) (hoff i)
    (isOpen_leftPart L H) (fun l q hq => hsub (interior_subset (hband l _ (hsc hq))))
    (fun h => (leftBased L H i).w_notMem 0 (Or.inl h)) hw₀ (hfar i)
  choose τ₁ hτ₁ htest using htests
  choose τ₂ hτ₂ εs hεs hshift using fun i => exists_waveShifts (ι := Fin 2)
    (D := leftBased L H i) (hG0 ▸ hc₀ i) (hG0 ▸ hx₀ i) (hQ i)
    (hG0 ▸ (hwit i).of_range_eq hcore) (hGK i) (hoff i) (U := fun _ => univ) fun _ _ => univ_mem
  refine ⟨ρ * min (min (τ₁ 0) (τ₁ 1)) (min (min (τ₂ 0) (τ₂ 1)) 1),
    mul_pos hρ.1 (lt_min (lt_min (hτ₁ 0) (hτ₁ 1)) (lt_min (lt_min (hτ₂ 0) (hτ₂ 1)) one_pos)),
    fun v v' hv hv' hne hor {Qw a} h i hcap X hX hwX => ?_⟩
  have hsmall : ∀ w : ℝ, |w| < ρ * min (min (τ₁ 0) (τ₁ 1)) (min (min (τ₂ 0) (τ₂ 1)) 1) →
      |w / ρ| < τ₁ i ∧ |w / ρ| < τ₂ i ∧ |w / ρ| < 1 := fun w hw => by
    have hw' : |w / ρ| < min (min (τ₁ 0) (τ₁ 1)) (min (min (τ₂ 0) (τ₂ 1)) 1) := by
      rw [abs_div, abs_of_pos hρ.1, div_lt_iff₀' hρ.1]
      exact hw
    simp only [lt_min_iff] at hw'
    obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩, h5⟩ := hw'
    fin_cases i <;> [exact ⟨h1, h3, h5⟩; exact ⟨h2, h4, h5⟩]
  obtain ⟨hd, hx, e, hI⟩ := hshift i ![v / ρ, v' / ρ] (fun k => by
    fin_cases k <;> [exact (hsmall v hv).2.1; exact (hsmall v' hv').2.1])
  have hne' : v / ρ ≠ v' / ρ := fun h => hne ((div_left_inj' hρ.1.ne').1 h)
  have hvec : ∀ w : ℝ, bandCurve G (w / ρ, 0) = bandCurve GB (w, 0) := fun w => by
    simpa using bandCurve_scale GB hρ.1.ne' (w, 0)
  have htop : topPoint G (v / ρ, 0) (v' / ρ, 0) = topPoint GB (v, 0) (v', 0) := by
    simpa using topPoint_scale hGL.bands.isBand hρ.1 (v, 0) (v', 0)
  obtain ⟨hbc, h3⟩ := hI.generic 0 1 hne'
  have hab : CurveFamily.Crosses (leftLower L H i) (bandCurve G (v / ρ, 0)) := hx 0
  have hac : CurveFamily.Crosses (leftLower L H i) (bandCurve G (v' / ρ, 0)) := hx 1
  obtain ⟨c, hc, hcτ, hcase⟩ : ∃ c : ℝ, c ≠ 0 ∧ |c| < τ₁ i ∧
      ((v / ρ, (0 : ℝ)) = 0 ∧ (v' / ρ, (0 : ℝ)) = (c, 0) ∨
        (v / ρ, (0 : ℝ)) = (c, 0) ∧ (v' / ρ, (0 : ℝ)) = 0) := by
    rcases hor with rfl | rfl
    · exact ⟨v' / ρ, div_ne_zero (Ne.symm hne) hρ.1.ne', (hsmall v' hv').1,
        Or.inl ⟨by simp, rfl⟩⟩
    · exact ⟨v / ρ, div_ne_zero hne hρ.1.ne', (hsmall v hv).1, Or.inr ⟨rfl, by simp⟩⟩
  obtain ⟨O, hO, hwO, hOR, hOd, hmain⟩ := htest i (hεs i) hc hcτ hcase hab hbc hac
    (fun g₁ g₂ φ g ν => trivial_disc_of_leftBased (e := bandCurve G 0) hN 1
      (fun k => (congrArg range (congrFun hG0 k)).trans (hcore k)) g₁ g₂ φ g ν)
    (X := circleSet (lowerCircle L H) ∪ X)
    (by
      show interior ((⋃ k, range (lowerCircle L H k)) ∪ X) = ∅
      rw [interior_union_isClosed_of_interior_empty
        (isClosed_iUnion_of_finite fun k => (isCompact_range
          ((lowerCircle_spec L H).1 k).isEmbedding.continuous).isClosed) hX]
      exact interior_eq_empty_iff_dense_compl.2 (dense_compl_lower L H))
    fun h => h.elim (isPreconnected_compl_lowerCircle L H).2 hwX
  rw [← hvec v, ← hvec v', ← htop]
  refine ⟨O, hO, hwO, hOR, ?_, fun {P ε σ xs ys Ψ} _ hΨ vL hvL ψ ν hν hν0 hnn hw => ?_⟩
  · refine disjoint_left.2 fun p hp h => disjoint_left.1 hOd hp ?_
    rcases h with h | (h | h) | h
    exacts [Or.inl (Or.inr h), Or.inl (Or.inl h), Or.inr (Or.inl (Or.inr h)), Or.inr (Or.inr h)]
  -- the thin classes of the copies
  have hs₀ : |((v / ρ, 0) : ℝ × ℝ).1| + |((v / ρ, 0) : ℝ × ℝ).2| < 1 := by
    simpa using (hsmall v hv).2.2
  have hs₁ : |((v' / ρ, 0) : ℝ × ℝ).1| + |((v' / ρ, 0) : ℝ × ℝ).2| < 1 := by
    simpa using (hsmall v' hv').2.2
  have hla : CurveFamily.IsCurveFamily (leftLower L H i) := (leftBased L H i).isCurveFamily_lower
  have hlb := (hGK i).isCurveFamily_bandCurve hs₀
  have hlc := (hGK i).isCurveFamily_bandCurve hs₁
  have hall : ∀ g, ∃ (ψ' : TriangleClass (torus (range ∘ leftLower L H i))
      (torus (range ∘ bandCurve G (v / ρ, 0))) (torus (range ∘ bandCurve G (v' / ρ, 0)))
      (e 0 g).1 (SymmetricProductSpace.mk (topPoint G (v / ρ, 0) (v' / ρ, 0))) (e 1 g).1)
      (f' : GluedSurface L H → ℤ),
      IsTriangleIndex (range ∘ leftLower L H i) (range ∘ bandCurve G (v / ρ, 0))
        (range ∘ bandCurve G (v' / ρ, 0)) ψ' 0 ∧
      HS.IsTriangleMultiplicities (leftLower L H i) (bandCurve G (v / ρ, 0))
        (bandCurve G (v' / ρ, 0)) ψ' f' ∧
      ∀ p, p ∉ circleSet (leftLower L H i) → p ∉ circleSet (bandCurve G (v / ρ, 0)) →
        p ∉ circleSet (bandCurve G (v' / ρ, 0)) → (∀ l (q : ℝ × ℝ), |q.2| < 1 →
          εs i - 1 < Real.cos (q.1 - topAngle G (v / ρ, 0) (v' / ρ, 0) l) → G l q ≠ p) →
          f' p = 0 := fun g => by
    obtain ⟨σg, pg, yg, -, -, -, hey, hreg⟩ := hI.copies g
    obtain ⟨ψ', f', hμ', hf', hz'⟩ := exists_thinClass_of_waveRegions (hGK i) hs₀ hs₁ hla
      (fun k => ((leftBased L H i).lower_isSmoothEmbedding k).contMDiff.comp contMDiff_circleExp)
      hab hbc hac h3 (fun k => hreg 0 1 hne' k)
    rw [hey 0, hey 1]
    exact ⟨ψ', f', hμ', hf', fun p h₁ h₂ h₃ => (hz' p h₁ h₂ h₃).2⟩
  -- the class of the given triangles
  obtain ⟨ψt, ft, hμt, hft, -, hft'⟩ := hΨ.exists_class
  have hσ : ∀ w : ℝ × ℝ, circleSet (bandCurve G w ∘ σ) = circleSet (bandCurve G w) := fun w =>
    σ.surjective.iUnion_comp fun k => range (bandCurve G w k)
  obtain ⟨ψt', hμt', hft₁⟩ := exists_class_of_reorder σ hμt hft
  revert ψt'
  rw [show SymmetricProductSpace.mk (fun l => topPoint G (v / ρ, 0) (v' / ρ, 0) (σ l)) =
    SymmetricProductSpace.mk (topPoint G (v / ρ, 0) (v' / ρ, 0)) from
      Transport.mk_comp_perm (topPoint G (v / ρ, 0) (v' / ρ, 0)) σ]
  intro ψt' hμt' hft₁
  have hW := hΨ.isWhitneyTriangle_thinPart
  have hσT : ∀ w : ℝ × ℝ, torus (range ∘ (bandCurve G w ∘ σ)) = torus (range ∘ bandCurve G w) :=
    fun w => torus_comp_perm (range ∘ bandCurve G w) σ
  have hxs : SymmetricProductSpace.mk xs ∈ torus (range ∘ leftLower L H i) ∩
      torus (range ∘ bandCurve G (v / ρ, 0)) := by
    have h1 := hW.1 ⟨-Complex.I, by simp⟩ rfl
    rw [← hσT (v / ρ, 0), ← h1]
    exact ⟨hW.2.2.2.1 _ (by simp) (by simp), hW.2.2.2.2.1 _ (by simp) (by simp) (by simp)⟩
  have hys : SymmetricProductSpace.mk ys ∈ torus (range ∘ leftLower L H i) ∩
      torus (range ∘ bandCurve G (v' / ρ, 0)) := by
    have h1 := hW.2.2.1 ⟨Complex.I, by simp⟩ rfl
    rw [← hσT (v' / ρ, 0), ← h1]
    exact ⟨hW.2.2.2.1 _ (by simp) (by simp), hW.2.2.2.2.2 _ (by simp) (by simp) (by simp)⟩
  have hy : SymmetricProductSpace.mk (topPoint G (v / ρ, 0) (v' / ρ, 0)) ∈
      torus (range ∘ bandCurve G (v / ρ, 0)) ∩ torus (range ∘ bandCurve G (v' / ρ, 0)) :=
    ⟨⟨_, fun k => (Isotopy.topPoint_mem (hGK i) _ _ k).1, rfl⟩,
      ⟨_, fun k => (Isotopy.topPoint_mem (hGK i) _ _ k).2, rfl⟩⟩
  obtain ⟨g₀, hg₀⟩ := (e 0).surjective ⟨SymmetricProductSpace.mk xs, hxs⟩
  have hg₀' : (e 0 g₀).1 = SymmetricProductSpace.mk xs := congrArg Subtype.val hg₀
  have h₀ := hall g₀
  rw [hg₀'] at h₀
  obtain ⟨ψ₀, f₀, hμ₀, hf₀, hz₀⟩ := h₀
  have key := @hmain _ _ _ hxs hy (e 1 g₀).2 ψ₀ f₀ hμ₀ hf₀ hz₀ fun _ z hz => by
    obtain ⟨g, hg⟩ := (e 1).surjective ⟨z, hz⟩
    have hg' : (e 1 g).1 = z := congrArg Subtype.val hg
    refine ⟨(e 0 g).1, (e 0 g).2, fun he => ?_, ?_⟩
    · rw [← hg', (e 0).injective (Subtype.ext (he.trans hg₀'.symm))]
    · exact hg' ▸ hall g
  obtain ⟨f, hf⟩ := HS.exists_isTriangleMultiplicities ψ
  have hnot : ∀ {p : GluedSurface L H} {c : Fin L.genus → Circle → GluedSurface L H},
      p ∉ circleSet c → ∀ k, p ∉ range (c k) := fun h k hk => h (mem_iUnion.2 ⟨k, hk⟩)
  have hOc : ∀ p ∈ O, p ∉ circleSet (leftLower L H i) ∧ p ∉ circleSet (bandCurve G (v / ρ, 0)) ∧
      p ∉ circleSet (bandCurve G (v' / ρ, 0)) := fun p hp =>
    have h := fun h => disjoint_left.1 hOd hp (Or.inr h)
    ⟨fun h' => h (Or.inl (Or.inl h')), fun h' => h (Or.inl (Or.inr h')), fun h' => h (Or.inr h')⟩
  have hfO : ∀ p ∈ O, IsTriangleMultiplicity p ψ (f p) := fun p hp =>
    hf p (hnot (hOc p hp).1) (hnot (hOc p hp).2.1) (hnot (hOc p hp).2.2)
  obtain ⟨hw₁, hw₂, hw₃⟩ := hOc _ hwO
  obtain ⟨-, rfl, hψ⟩ := key hvL hν hν0 hf (fun p hp => hnn p hp _ (hfO p hp))
    ((existsUnique_isTriangleMultiplicity (a := range ∘ leftLower L H i)
      (b := range ∘ bandCurve G (v / ρ, 0)) (c := range ∘ bandCurve G (v' / ρ, 0))
      (hnot hw₁) (hnot hw₂) (hnot hw₃) ψ).unique (hfO _ hwO) hw)
  have hftσ : ∀ p, p ∉ circleSet (leftLower L H i) → p ∉ circleSet (bandCurve G (v / ρ, 0)) →
      p ∉ circleSet (bandCurve G (v' / ρ, 0)) →
      0 ≤ ft p ∧ ((∀ k, p ∉ range (Ψ k)) → ft p = 0) := fun p h₁ h₂ h₃ =>
    (hft' p h₁ (by rwa [hσ]) (by rwa [hσ])).imp id Iff.mpr
  obtain ⟨-, hyz, hψt⟩ := key hys hμt' le_rfl hft₁
    (fun p hp => (hftσ p (hOc p hp).1 (hOc p hp).2.1 (hOc p hp).2.2).1)
    ((hftσ _ hw₁ hw₂ hw₃).2 fun k ⟨z, hz⟩ =>
      gluedBasepoint_notMem_leftPart (hz ▸ hΨ.mem k z))
  refine ⟨hyz.symm, fun q hqP _ hq => ?_⟩
  have q₁ := fun h => hq (Or.inl (Or.inl h))
  have q₂ := fun h => hq (Or.inl (Or.inr h))
  have q₃ := fun h => hq (Or.inr h)
  have := hf q (hnot q₁) (hnot q₂) (hnot q₃)
  rwa [hψ q q₁ q₂ q₃, ← hψt q q₁ q₂ q₃,
    (hftσ q q₁ q₂ q₃).2 fun k ⟨z, hz⟩ => hΨ.notMem k z (hz ▸ hqP)] at this

end FloerTheory.BorderedUniqueness

end
