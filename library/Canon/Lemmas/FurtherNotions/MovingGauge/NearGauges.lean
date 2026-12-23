/-
Framings carried along gauge transformations which converge.
-/
import Canon.Lemmas.FurtherNotions.MovingGauge.GaugePath
import Canon.Lemmas.FurtherNotions.MovingGauge.NearBorders
import Canon.Lemmas.FurtherProofs.SingularSigns.WeightedLines

/-!
# Near gauge transformations

Let paths of gauge transformations converge pointwise to a path of gauge transformations.  Then in
the end they carry a border of smooth sections with compact support to framings of an operator over
an orbifold which give the same orientation as that of the limit.

## Main results

* `FurtherNotions.MovingGauge.eventually_relSign_push`: the relative sign.
-/

open scoped Manifold Quaternion Topology BoundedContinuousFunction
open MeasureTheory Filter Metric SingularInstanton FurtherProofs.Orbifold

noncomputable section

namespace FurtherNotions.MovingGauge

set_option maxSynthPendingDepth 3

variable {U V : Set ℍ[ℝ]} {G R : Gram} {A₀ : Form} {N : SliceDatum (𝓡 3)} {r : N.Slice → ℍ[ℝ]}
  {𝒮 : WeightedSpaces N V G} {ε : ℝ}

/-- Square integrable sections converge in the weighted norm if they converge over the orbifold. -/
private theorem tendsto_normSq_iff (h𝒮 : 𝒮.IsReadBy R r) (h : IsSphere V G A₀ R N.bundle r)
    {v : ℕ → 𝒮.values ε} {w : 𝒮.values ε} :
    Tendsto (fun n =>
      (cylinderData V G).normSq (cylinderData V G).norm ε ((v n : SectionClass) - w)) atTop (𝓝 0) ↔
    Tendsto (fun n => (𝒮.realisation ε).tgt (v n)) atTop (𝓝 ((𝒮.realisation ε).tgt w)) := by
  obtain ⟨A, hA⟩ := h.exists_squareSpace ε
  have h1 (u : 𝒮.values ε) : A.Is u ((toPairs N.frame).symm ((𝒮.realisation ε).tgt u)) :=
    (h𝒮.is_iff hA).2 ⟨u.2, ((toPairs N.frame).apply_symm_apply _).symm⟩
  refine (SobolevData.SquareSpace.tendsto_iff (fun n => h1 (v n)) (h1 w)).trans ?_
  exact (toPairs N.frame).symm.toHomeomorph.isInducing.tendsto_nhds_iff.symm

variable (hU : IsOpen U) (hV : V = U ∩ sphere 0 1) {D : PairPath → PairPath}
  {c : ℝ →ᵇ N.ZeroTerm} {b : Border PairPath PairPath} {k : ℕ → ℝ → ℍ[ℝ] → ℍ[ℝ]}
  {l : ℝ → ℍ[ℝ] → ℍ[ℝ]} (hk : ∀ i, IsGaugePath (fun _ => V) (k i))
  (hl : IsGaugePath (fun _ => V) l)

/-- **Near gauge transformations** carry a border to framings that orient an operator alike. -/
theorem eventually_relSign_push (h𝒮 : 𝒮.IsReadBy R r) (h : IsSphere V G A₀ R N.bundle r)
    (hN : (cylinderData V G).IsQuadratic (cylinderData V G).norm) (hD : 𝒮.IsLine D c)
    (hF : (N.pairLine (c - .const ℝ (ε • .id ℝ _))).IsFredholm)
    (hb : (cylinderData V G).IsTestBorder b)
    (hkl : ∀ t, ∀ x ∈ V, Tendsto (fun i => k i t x) atTop (𝓝 (l t x)))
    (hfk : ∀ i, (((hk i).move (G := G) hU hV).push (classBorder b)).IsFraming
      ((cylinderData V G).extend D ε) (𝒮.unknowns ε) (𝒮.values ε) (cylinderData V G).forms)
    (hfl : ((hl.move (G := G) hU hV).push (classBorder b)).IsFraming
      ((cylinderData V G).extend D ε) (𝒮.unknowns ε) (𝒮.values ε) (cylinderData V G).forms) :
    ∀ᶠ i in atTop, relSign ((cylinderData V G).extend D ε) (𝒮.unknowns ε : Set SectionClass)
      (𝒮.values ε) (cylinderData V G).forms (((hk i).move (G := G) hU hV).push (classBorder b))
        ((hl.move (G := G) hU hV).push (classBorder b)) = 1 := by
  have hw := 𝒮.areWeightedPaths ε
  have hv {u : SectionClass} : u ∈ 𝒮.values ε ↔ u ∈ (cylinderData V G).values ε := by
    rw [← 𝒮.coe_values, SetLike.mem_coe]
  have hN' : IsConjInvariant (cylinderData V G).norm := isConjInvariant_pairNorm G
  have hk' (i : ℕ) := (hk i).isUnitPath hU hV
  have hl' := hl.isUnitPath hU hV
  refine eventually_relSign_eq_one (hD.realises ε) hF hfl (fun i => rfl) hfk (fun j => ?_)
    fun u v hu j => ?_
  · have h1 : (classBorder b).ψ j ∈ 𝒮.values ε :=
      Set.mem_iInter.1 ((𝒮.isCompactBorder hb).vector_mem j) ε
    have h2 {m : ℝ → ℍ[ℝ] → ℍ[ℝ]} (hm : IsUnitPath m) :
        hm.conj ((classBorder b).ψ j) ∈ 𝒮.values ε :=
      hv.2 (hm.conj_mem hN' (hv.1 h1))
    have h3 := (tendsto_normSq_iff h𝒮 h (v := fun i => ⟨_, h2 (hk' i)⟩) (w := ⟨_, h2 hl'⟩)).1
      (tendsto_conj hN hN' hk' hl' hkl (hv.1 h1))
    refine ⟨fun i => ⟨_, h2 (hk' i)⟩ - ⟨_, h2 hl'⟩, fun i => rfl, ?_⟩
    simpa only [map_sub, sub_self] using h3.sub_const ((𝒮.realisation ε).tgt ⟨_, h2 hl'⟩)
  · have h1 := (N.bundle.imaginaryPairs.cylinder.jetValue.continuous.tendsto _).comp hu
    simp only [Function.comp_def, hw.jetValue_emb] at h1
    have h2 := (tendsto_normSq_iff h𝒮 h (v := fun i => ⟨_, hw.le (u i).2⟩)
      (w := ⟨_, hw.le v.2⟩)).2 h1
    obtain ⟨η, hη, e⟩ := hb.2 j
    have h3 := tendsto_conj hN hN' (fun i => (hk' i).star) hl'.star
      (fun t x hx => (hkl t x hx).star) (hv.1 (hw.le v.2))
    have hs {m : ℝ → ℍ[ℝ] → ℍ[ℝ]} (hm : IsUnitPath m) {w : SectionClass} (hw : w ∈ 𝒮.values ε) :
        (cylinderData V G).IsSupported (hm.star.conj w) :=
      SobolevData.isSupported_of_mem (hm.star.conj_mem hN' (hv.1 hw))
    have h4 := hN.tendsto_add_smul (a := fun i => (hk' i).star.conj (u i - v)) (u := 0)
      (fun i => hs (hk' i) (sub_mem (hw.le (u i).2) (hw.le v.2))) (fun i => hs (hk' i) (hw.le v.2))
      SobolevData.isSupported_zero (hs hl' (hw.le v.2))
      (h2.congr fun i => by rw [sub_zero, IsUnitPath.normSq_conj _ hN']) h3 1
    have h5 := SobolevData.tendsto_integralAgainst (a := fun i => (hk' i).star.conj (u i)) hN hη
      (hl'.star.conj_mem hN' (hv.1 (hw.le v.2))).2 (h4.congr fun i => by
        rw [map_sub]
        congr 1
        module)
    rw [e] at h5
    exact h5

end FurtherNotions.MovingGauge
