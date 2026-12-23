/-
The term of the parallel circles of a flat tube on another four-manifold.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.CarriedPerturbation
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.CompactCutoff
import Canon.Lemmas.FurtherProofs.InstantonKnot.Metrics.One
import Canon.Lemmas.FurtherProofs.InstantonKnot.Metrics.Perturbation
import Canon.Lemmas.FurtherProofs.InstantonKnot.Metrics.Relative
import Canon.Lemmas.FurtherProofs.InstantonKnot.Rigidity.CirclePerturbation
import Canon.Lemmas.FurtherProofs.InstantonKnot.Rigidity.TubeCore

/-!
# The term of the parallel circles on another manifold

A part of a closed four-manifold is a part of another four-manifold, too.  If it contains a shell of
a flat tube, then the term of the parallel circles is a perturbation on the second manifold.  The
metric for which the tube is flat may be another one than that of the frames.

## Main results

* `FurtherProofs.InstantonKnot.FlatTube.circleTerm_stretch_congr`: the term only depends on the
  metric on the shell.
* `FurtherProofs.InstantonKnot.FlatTube.exists_carriedTerm`: the perturbation.
-/

open scoped Manifold ContDiff Quaternion Topology ENNReal
open Set Filter Manifold
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot.FlatTube

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {L : Type*} [TopologicalSpace L]
  [ChartedSpace H L] [IsManifold I ∞ L] {T : MetricFrame I L 4} {F : QuaternionBundle T}
  {G G' : T.Stretch} {ℓ c σ ρ R r : ℝ} {U : FlatTube (T.stretch G) ℓ c σ ρ}

/-- **The term of the parallel circles** only depends on the metric on the shell. -/
theorem circleTerm_stretch_congr {U' : FlatTube (T.stretch G') ℓ c σ ρ} (hm : U'.map = U.map)
    (hg : U'.gauge = U.gauge) (hσ : σ < R / 2) (hR : R < ρ)
    (h : ∀ x ∈ U.shell R, G'.toFun x = G.toFun x) (A : L → FormSpace) :
    U'.circleTerm (F.stretch G') R r A = U.circleTerm (F.stretch G) R r A := by
  have hs : U'.shell R = U.shell R := by rw [shell, shell, hm]
  funext x
  by_cases hx : x ∈ U.shell R
  · have hx' := hs ▸ hx
    obtain ⟨v, hv, rfl⟩ := id hx
    have hv' : v ∈ tubeDomain σ ρ := ⟨hσ.trans_le hv.1, hv.2.trans_lt hR⟩
    have h1 : U'.holonomy (F.stretch G') A (U.map v) = U.holonomy (F.stretch G) A (U.map v) := by
      have h2 := U'.holonomy_map (F := F.stretch G') (A := A) hv'
      have h3 := U'.alongCurve_eq (F := F.stretch G') (A := A) hv'
      rw [hm, hg] at h2 h3
      rw [h2, U.holonomy_map hv']
      refine congrArg (PropertyP.transport · ℓ) (funext fun t => ?_)
      rw [h3, U.alongCurve_eq hv']
      refine congrArg (c • ·) (congrArg (_ + ·) (Finset.sum_congr rfl fun j _ => ?_))
      refine congrArg (T.turn U.gauge (U.map (v.1 + t, v.2)) 0 j • ·) ?_
      refine (QuaternionBundle.potential_stretch G' F U.gauge j _).trans (Eq.trans ?_
        (QuaternionBundle.potential_stretch G F U.gauge j _).symm)
      rw [h _ ⟨(v.1 + t, v.2), hv, rfl⟩]
    have h2 : U'.coord (U.map v) = U.coord (U.map v) := by rw [coord, coord, hm]
    rw [circleTerm, circleTerm, MetricBundle.ofGauge, MetricBundle.ofGauge, indicator_of_mem hx',
      indicator_of_mem hx, h1, h2, hg]
    rfl
  · rw [circleTerm_of_notMem _ _ hx, circleTerm_of_notMem _ _ (hs ▸ hx)]

variable [FiniteDimensional ℝ E] [T2Space L] [CompactSpace L] [BoundarylessManifold I L]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {M : Type*} [TopologicalSpace M] [ChartedSpace H' M]
  [IsManifold I' ∞ M] [MeasurableSpace M] [BorelSpace M] [T2Space M] [SigmaCompactSpace M]
  [BoundarylessManifold I' M] {T₁ : MetricFrame I' M 4} {F₁ : QuaternionBundle T₁}
  {j : OpenPartialHomeomorph L M}

/-- **The term of the parallel circles on another manifold** is a perturbation. -/
theorem exists_carriedTerm (U : FlatTube (T.stretch G) ℓ c σ ρ)
    (hj : F.IsIdentification F₁.toMetricBundle j) (hℓ : 0 < ℓ) (hc : 0 < c) (hR0 : 0 < R)
    (hσ : σ < R / 2) (hR : R < ρ) (hr : 0 < r) (hs : U.shell R ⊆ j.source) :
    ∃ P : Perturbation F₁, P.support = j '' U.shell R ∧
      DependsOn P.majorant.toFun (j '' U.shell R) ∧
        (∀ f, ∀ x ∉ j '' U.shell R, P.majorant.toFun f x = 0) ∧
          ∀ A, F₁.IsConnection A → ∀ x ∈ j.source, P.toFun A (j x) =
            U.circleTerm (F.stretch G) R r (G.components (A ∘ j)) x := by
  borelize E L
  have hC := U.isCompact_shell hℓ hσ hR
  obtain ⟨P, hP, hPs, hPU⟩ := U.exists_perturbation (F.stretch G) hℓ hc hR0 hσ hR hr
  let Q := P.stretch (G := G.relative 1) isCompact_univ fun x hx => absurd (mem_univ x) hx
  have hQ {f g : L → ℝ≥0∞} (hfg : ∀ x ∈ U.shell R, f x = g x) :
      Q.majorant.toFun f = Q.majorant.toFun g :=
    funext fun x => congrArg (_ * ·) (congrFun (hP hfg) x)
  have hj' : ((F.stretch G).stretch (G.relative 1)).IsIdentification F₁.toMetricBundle j :=
    .of_eqOnSource ((MetricBundle.isIdentification_relative F.toMetricBundle G 1).trans
      ((MetricBundle.isIdentification_stretch F.toMetricBundle isOpen_univ
        fun _ _ => rfl).symm.trans hj)) ⟨by simp, fun _ _ => rfl⟩
  have := Manifold.locallyCompact_of_finiteDimensional I (M := L)
  obtain ⟨K, hK, hCK, hKj⟩ := exists_compact_between hC j.open_source hs
  obtain ⟨χ, h1, h2, h3⟩ := exists_contMDiffMap_one_nhds_of_subset_interior (n := ⊤) I
    hC.isClosed hCK
  have hχs : tsupport χ ⊆ K := closure_minimal (fun x hx => by_contra fun h => hx (h2 x h))
    hK.isClosed
  obtain ⟨δ, χ', hχ⟩ := hj'.toIsIdentification.exists_isSharedCutoff χ.contMDiff
    (hK.of_isClosed_subset (isClosed_tsupport _) hχs) (hχs.trans hKj) fun x => by
      rw [abs_of_nonneg (h3 x).1]
      exact (h3 x).2
  obtain ⟨P', hP', hPJ, hPA⟩ := hχ.exists_perturbation (Q := Q)
    (fun x hx => h1.filter_mono (nhds_le_nhdsSet hx)) hj'
    (fun f g hfg => fun x _ => congrFun (hQ hfg) x) hC.isClosed hPs.le
  refine ⟨P', hP', fun f g hfg => ?_, fun f x hx => ?_, fun A hA x hx => ?_⟩
  · rw [hPJ, hPJ, show _ = _ from indicator_congr (f := f ∘ j) (g := g ∘ j) fun x hx =>
      hfg (j x) (mem_image_of_mem j hx)]
  · rw [hPJ, indicator_of_notMem hx]
  · have h4 (B : L → FormSpace) : Q.toFun B = U.circleTerm (F.stretch G) R r (G.components B) := by
      rw [← hPU, ← P.stretch_toFun isCompact_univ fun x hx => absurd (mem_univ x) hx,
        G.relative_components]
      exact congrArg Q.toFun (funext fun x =>
        (MetricFrame.Stretch.components_of_eq_one (G := 1) (a := B) rfl).symm)
    rw [hPA, indicator_of_mem (j.map_source hx), j.left_inv hx, h4]
    refine congrFun (U.circleTerm_congr hσ hR fun y hy => ?_) x
    refine congrArg (fun a : FormSpace => WithLp.toLp 2 fun i => ∑ l, G.toFun y i l • a l) ?_
    show χ y • A (j y) = A (j y)
    rw [h1.self_of_nhdsSet y hy, one_smul]

end FurtherProofs.InstantonKnot.FlatTube
