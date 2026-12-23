import Canon.FloerAnalysis.Naturality.StripTransversality
import Canon.Lemmas.FloerAnalysis.Orientation.Framing.Coefficients
import Canon.Lemmas.FloerAnalysis.TRI.FamilyCoefficients
import Canon.Lemmas.HeegaardFloer.Conjugation.ChartDerivatives
import Canon.Lemmas.HeegaardFloer.Conjugation.StripReflection
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerAnalysis.CONT.FamilyPullback
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.HeegaardFloer.Conjugation.ContinuationModuli

/-!
# Transversality under conjugation

Let `Φ` exchange two pairs of subsets and carry the family `K` to the conjugate of the family
`K'`.  A representative over a class of disks, reflected in `s`, pushed by `Φ` and with the
opposite potential, is one over the conjugate class, whose operator is minus the reflection of
the first.  At a disk holomorphic for `K` it is the linearised equation again, the second
derivatives of `Φ` cancelling by the equation.  So conjugation preserves transversality.

## Main results

* `FurtherProofs.DInvariant.HeegaardFloer.Conjugation.isOver_conjRep`: the representative lies
  over the conjugate class.
* `FurtherProofs.DInvariant.HeegaardFloer.Conjugation.isFamilyLinearization_conjRep`: it is a
  linearisation again. -/

open Set Filter Metric

open scoped Manifold ContDiff Topology ComplexConjugate

noncomputable section

namespace FurtherProofs.DInvariant.HeegaardFloer

open _root_.HeegaardFloer

namespace Conjugation

open _root_.HeegaardFloer.Conjugation

open _root_.FloerAnalysis FurtherProofs.DInvariant.FloerAnalysis PathCoefficients

variable {d : ℕ} {X X' : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] [TopologicalSpace X'] [ChartedSpace (Fin d → ℂ) X']
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X']
  (Φ : X ≃ₘ^∞⟮𝓘(ℝ, Fin d → ℂ), 𝓘(ℝ, Fin d → ℂ)⟯ X')

/-- The differential of a diffeomorphism as an endomorphism of `ℂ^d`. -/
def diffeoDeriv (m : X) : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) :=
  mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) Φ m

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X'] in
/-- The differential of the inverse undoes the differential. -/
theorem diffeoDeriv_symm_diffeoDeriv (m : X) (v : Fin d → ℂ) :
    diffeoDeriv Φ.symm (Φ m) (diffeoDeriv Φ m v) = v :=
  ModuliTransport.mfderiv_mfderiv_symm Φ.symm m v

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X'] in
/-- The differential undoes that of the inverse. -/
theorem diffeoDeriv_diffeoDeriv_symm (m : X) (v : Fin d → ℂ) :
    diffeoDeriv Φ m (diffeoDeriv Φ.symm (Φ m) v) = v := by
  obtain ⟨w, rfl⟩ := ModuliTransport.mfderiv_surjective Φ m v
  exact congrArg (diffeoDeriv Φ m) (diffeoDeriv_symm_diffeoDeriv Φ m w)

/-- The representative reflected in `s` and pushed by `Φ`, with the opposite potential. -/
def conjRep (r : StripRep d X) : StripRep d X' :=
  (fun p => Φ (r.map (reflectStrip p)),
    fun p => (diffeoDeriv Φ (r.map (reflectStrip p))).comp (r.frame (reflectStrip p)),
    fun p => (r.coframe (reflectStrip p)).comp
      (diffeoDeriv Φ.symm (Φ (r.map (reflectStrip p)))),
    fun p => -r.potential (reflectStrip p))

variable {Φ} {r : StripRep d X}
  {K : ℝ → ℝ → ∀ x : X, TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
  {K' : ℝ → ℝ → ∀ x : X', TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X'] in
/-- **The operator of the conjugate representative is minus the reflected operator.** -/
theorem familyOperator_conjRep (h : IntertwinesConjugateFamily Φ K K') {ξ : ℝ × ℝ → Fin d → ℂ}
    (hξ : ξ ∈ stripTargets d) (p : ℝ × ℝ) :
    familyOperator (conjRep Φ r) K' (reflectSection 1 ξ) p =
      -familyOperator r K ξ (reflectStrip p) := by
  by_cases hp : p ∈ strip
  · set q := reflectStrip p with hq
    have hqs : q ∈ strip := reflectStrip_mem_strip_iff.2 hp
    have hfd : fderivWithin ℝ (reflectSection 1 ξ) strip p =
        (fderivWithin ℝ ξ strip q).comp reflectDeriv := by
      rw [show reflectSection 1 ξ = ξ ∘ reflectStrip from funext fun _ => one_smul ℝ _]
      exact fderivWithin_reflectStrip hp ((hξ.2.1 q hqs).differentiableWithinAt (by simp))
    have hK : diffeoDeriv Φ (r.map q)
        (K q.1 q.2 (r.map q) (r.frame q (fderivWithin ℝ ξ strip q (0, 1)))) =
        -(K' p.1 p.2 (Φ (r.map q))
          (diffeoDeriv Φ (r.map q) (r.frame q (fderivWithin ℝ ξ strip q (0, 1))))) := by
      have h1 := h q.2 q.1 hqs.1 (r.map q) (r.frame q (fderivWithin ℝ ξ strip q (0, 1)))
      simp only [hq, reflectStrip_fst, reflectStrip_snd, sub_sub_cancel] at h1 ⊢
      exact h1
    simp only [familyOperator, StripRep.operator, if_pos hp, if_pos hqs, hfd]
    show ((fderivWithin ℝ ξ strip q).comp reflectDeriv) (1, 0) +
        r.coframe q (diffeoDeriv Φ.symm (Φ (r.map q)) (K' p.1 p.2 (Φ (r.map q))
          (diffeoDeriv Φ (r.map q)
            (r.frame q (((fderivWithin ℝ ξ strip q).comp reflectDeriv) (0, 1)))))) +
        -r.potential q ((1 : ℝ) • ξ q) = _
    simp only [ContinuousLinearMap.comp_apply, reflectDeriv_apply, neg_zero, one_smul]
    erw [← neg_eq_iff_eq_neg.2 hK, map_neg, diffeoDeriv_symm_diffeoDeriv, map_neg,
      show ((-1 : ℝ), (0 : ℝ)) = -((1 : ℝ), (0 : ℝ)) by simp, map_neg]
    abel
  · simp only [familyOperator, StripRep.operator, if_neg hp,
      if_neg fun h => hp (reflectStrip_mem_strip_iff.1 h), neg_zero]

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X'] in
/-- The differential carries tangent vectors of a set to tangent vectors of any set that contains
its image. -/
theorem diffeoDeriv_mem_tangentVectors {T : Set X} {T' : Set X'} (hT : MapsTo Φ T T') {m : X}
    {v : Fin d → ℂ} (hv : v ∈ tangentVectors T m) :
    diffeoDeriv Φ m v ∈ tangentVectors T' (Φ m) := by
  obtain ⟨c, hc, hcT, rfl, rfl⟩ := hv
  refine ⟨Φ ∘ c, Φ.contMDiff.comp hc, ?_, rfl, ?_⟩
  · rintro _ ⟨s, rfl⟩
    exact hT (hcT (mem_range_self s))
  · rw [mfderiv_comp (0 : ℝ) ((Φ.contMDiff _).mdifferentiableAt (by simp))
      ((hc 0).mdifferentiableAt (by simp))]
    rfl

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X'] in
/-- The differential carries the tangent vectors of a set onto those of its image. -/
theorem image_tangentVectors {T : Set X} {T' : Set X'} (hT : Φ.toHomeomorph '' T = T') (m : X) :
    diffeoDeriv Φ m '' tangentVectors T m = tangentVectors T' (Φ m) := by
  refine subset_antisymm ?_ fun v hv => ?_
  · rintro _ ⟨v, hv, rfl⟩
    exact diffeoDeriv_mem_tangentVectors (mapsTo_iff_image_subset.2 hT.le) hv
  · have hback : MapsTo Φ.symm T' T := fun y hy => by
      obtain ⟨x, hx, rfl⟩ := hT.ge hy
      simpa using hx
    have h1 := diffeoDeriv_mem_tangentVectors hback hv
    rw [Φ.symm_apply_apply] at h1
    exact ⟨_, h1, diffeoDeriv_diffeoDeriv_symm Φ m v⟩

/-- The frame of the conjugate representative read in a chart. -/
theorem frameInChart_conjRep {x₀ : X} {x₁ : X'} {p : ℝ × ℝ}
    (hm : r.map (reflectStrip p) ∈ (extChartAt 𝓘(ℝ, Fin d → ℂ) x₀).source)
    (hm' : Φ (r.map (reflectStrip p)) ∈ (extChartAt 𝓘(ℝ, Fin d → ℂ) x₁).source) :
    (conjRep Φ r).frameInChart x₁ p = (fderiv ℝ (chartMap Φ x₀ x₁)
      (extChartAt 𝓘(ℝ, Fin d → ℂ) x₀ (r.map (reflectStrip p)))).comp
        (r.frameInChart x₀ (reflectStrip p)) :=
  ContinuousLinearMap.ext fun _ => (fderiv_chartMap_extChartAt Φ.contMDiff hm hm' _).symm

variable {Tα Tβ : Set X} {Tα' Tβ' : Set X'} {x y : X} {φ : WhitneyClass Tα Tβ x y}

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X'] in
/-- The map of a representative over a class is smooth on the strip. -/
theorem contMDiffOn_map (hr : r.IsOver φ) :
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin d → ℂ) ∞ r.map strip := by
  have h := (Bundle.contMDiff_proj (IB := 𝓘(ℝ, Fin d → ℂ)) (n := ∞)
    (TangentSpace 𝓘(ℝ, Fin d → ℂ) : X → Type _)).comp_contMDiffOn hr.2.2.1
  exact h.comp (contDiff_id.prodMk contDiff_const : ContDiff ℝ ∞
    fun q : ℝ × ℝ => (q, (0 : Fin d → ℂ))).contMDiff.contMDiffOn fun q hq => ⟨hq, mem_univ _⟩

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X'] in
/-- The coordinates of the map of a representative over a class are smooth. -/
theorem contDiffWithinAt_extChartAt_map (hr : r.IsOver φ) {z : X} {p : ℝ × ℝ} (hp : p ∈ strip)
    (hz : r.map p ∈ (extChartAt 𝓘(ℝ, Fin d → ℂ) z).source) :
    ContDiffWithinAt ℝ ∞ (fun q => extChartAt 𝓘(ℝ, Fin d → ℂ) z (r.map q)) strip p :=
  contMDiffWithinAt_iff_contDiffWithinAt.1 ((contMDiffAt_extChartAt'
    (by rwa [extChartAt_source] at hz)).comp_contMDiffWithinAt p (contMDiffOn_map hr p hp))

/-- Where the map of the representative converges to a point, so does that of the conjugate
representative, to the image. -/
theorem convergesAtEnd_map_conjRep {z : X} {σ : ℤˣ} {ρ R : ℝ} (hρ : 0 < ρ)
    (hD : ball (extChartAt 𝓘(ℝ, Fin d → ℂ) z z) ρ ⊆ chartMapDomain Φ z (Φ z))
    (hR : ∀ p ∈ strip, R ≤ ((σ : ℤ) : ℝ) * p.2 →
      r.map (reflectStrip p) ∈ (extChartAt 𝓘(ℝ, Fin d → ℂ) z).source)
    (hsm : ∀ p ∈ strip, R ≤ ((σ : ℤ) : ℝ) * p.2 → ContDiffWithinAt ℝ ∞
      (fun q => extChartAt 𝓘(ℝ, Fin d → ℂ) z (r.map (reflectStrip q))) strip p)
    (hc : ConvergesAtEnd (fun q => extChartAt 𝓘(ℝ, Fin d → ℂ) z (r.map (reflectStrip q)))
      (fun _ => extChartAt 𝓘(ℝ, Fin d → ℂ) z z) σ) :
    ConvergesAtEnd (fun p => extChartAt 𝓘(ℝ, Fin d → ℂ) (Φ z) ((conjRep Φ r).map p))
      (fun _ => extChartAt 𝓘(ℝ, Fin d → ℂ) (Φ z) (Φ z)) σ := by
  have hval : extChartAt 𝓘(ℝ, Fin d → ℂ) (Φ z) (Φ z) =
      chartMap Φ z (Φ z) (extChartAt 𝓘(ℝ, Fin d → ℂ) z z) := by
    simp only [chartMap, Function.comp_apply,
      (extChartAt 𝓘(ℝ, Fin d → ℂ) z).left_inv (mem_extChartAt_source z)]
  rw [hval]
  refine convergesAtEnd_comp (G := fun a : ℝ × (Fin d → ℂ) => chartMap Φ z (Φ z) a.2) hρ
    ((contDiffOn_chartMap Φ.contMDiff z (Φ z)).comp contDiff_snd.contDiffOn fun a ha => hD ha.2)
    hsm hc fun p hp hpR => ?_
  show extChartAt 𝓘(ℝ, Fin d → ℂ) (Φ z) (Φ (r.map (reflectStrip p))) = _
  simp only [chartMap, Function.comp_apply,
    (extChartAt 𝓘(ℝ, Fin d → ℂ) z).left_inv (hR p hp hpR)]

/-- Where the frame of the representative converges, so does that of the conjugate
representative. -/
theorem convergesAtEnd_frame_conjRep {z : X} {σ : ℤˣ} {ρ R : ℝ} (hρ : 0 < ρ)
    {l : ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} (hl : ContDiffOn ℝ ∞ l (Icc 0 1))
    (hD : ball (extChartAt 𝓘(ℝ, Fin d → ℂ) z z) ρ ⊆ chartMapDomain Φ z (Φ z))
    (hR : ∀ p ∈ strip, R ≤ ((σ : ℤ) : ℝ) * p.2 →
      r.map (reflectStrip p) ∈ (extChartAt 𝓘(ℝ, Fin d → ℂ) z).source ∧
        Φ (r.map (reflectStrip p)) ∈ (extChartAt 𝓘(ℝ, Fin d → ℂ) (Φ z)).source)
    (hsm : ∀ p ∈ strip, R ≤ ((σ : ℤ) : ℝ) * p.2 → ContDiffWithinAt ℝ ∞
      (fun q => extChartAt 𝓘(ℝ, Fin d → ℂ) z (r.map (reflectStrip q))) strip p)
    (hfs : ∀ p ∈ strip, R ≤ ((σ : ℤ) : ℝ) * p.2 → ContDiffWithinAt ℝ ∞
      (fun q => r.frameInChart z (reflectStrip q) - l q.1) strip p)
    (hc : ConvergesAtEnd (fun q => extChartAt 𝓘(ℝ, Fin d → ℂ) z (r.map (reflectStrip q)))
      (fun _ => extChartAt 𝓘(ℝ, Fin d → ℂ) z z) σ)
    (hf : ConvergesAtEnd (fun q => r.frameInChart z (reflectStrip q) - l q.1) (fun _ => 0) σ) :
    ConvergesAtEnd ((conjRep Φ r).frameInChart (Φ z))
      (fun s => (diffeoDeriv Φ z).comp (l s)) σ := by
  set G := chartMap (E := Fin d → ℂ) Φ z (Φ z)
  have hDG : ContDiffOn ℝ ∞ (fderiv ℝ G) (chartMapDomain Φ z (Φ z)) :=
    (contDiffOn_chartMap Φ.contMDiff z (Φ z)).fderiv_of_isOpen
      (isOpen_chartMapDomain Φ.continuous z (Φ z)) le_rfl
  have hA : fderiv ℝ G (extChartAt 𝓘(ℝ, Fin d → ℂ) z z) = diffeoDeriv Φ z :=
    ContinuousLinearMap.ext fun v => fderiv_chartMap_self Φ.contMDiff z v
  let H : ℝ × ((Fin d → ℂ) × ((Fin d → ℂ) →L[ℝ] (Fin d → ℂ))) → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) :=
    fun a => (fderiv ℝ G a.2.1).comp (l a.1 + a.2.2)
  have hH : ContDiffOn ℝ ∞ H (Icc (0 : ℝ) 1 ×ˢ ball
      (extChartAt 𝓘(ℝ, Fin d → ℂ) z z, (0 : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ))) ρ) :=
    (hDG.comp (contDiff_fst.comp contDiff_snd).contDiffOn fun a ha => hD (by
      rw [← ball_prod_same] at ha
      exact ha.2.1)).clm_comp ((hl.comp contDiff_fst.contDiffOn fun a ha => ha.1).add
        (contDiff_snd.comp contDiff_snd).contDiffOn)
  have hconv := convergesAtEnd_comp (φ := (conjRep Φ r).frameInChart (Φ z)) (G := H) hρ hH
    (fun p hp hpR => (hsm p hp hpR).prodMk (hfs p hp hpR))
    (convergesAtEnd_prodMk hsm hfs hc hf) fun p hp hpR => by
      rw [frameInChart_conjRep (hR p hp hpR).1 (hR p hp hpR).2]
      simp [H, G]
  simp only [H, add_zero, hA] at hconv
  exact hconv

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X'] in
/-- Where the potential of the representative converges to that of the constant map, so does that
of the conjugate representative. -/
theorem convergesAtEnd_potential_conjRep {z : X} {σ : ℤˣ}
    {l l' : ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} (hl : ContDiffOn ℝ ∞ l (Icc 0 1))
    (hpot : ConvergesAtEnd r.potential (fun s => (l' s).comp (derivWithin l (Icc 0 1) s)) σ) :
    ConvergesAtEnd (conjRep Φ r).potential (fun s =>
      ((l' (1 - s)).comp (diffeoDeriv Φ.symm (Φ z))).comp
        (derivWithin (fun s => (diffeoDeriv Φ z).comp (l (1 - s))) (Icc 0 1) s)) σ := by
  have key : ∀ s ∈ Icc (0 : ℝ) 1,
      ((l' (1 - s)).comp (diffeoDeriv Φ.symm (Φ z))).comp
          (derivWithin (fun s => (diffeoDeriv Φ z).comp (l (1 - s))) (Icc 0 1) s) =
        -((l' (1 - s)).comp (derivWithin l (Icc 0 1) (1 - s))) := by
    intro s hs
    have hs' : 1 - s ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hs.2], by linarith [hs.1]⟩
    have h1 : HasDerivWithinAt (fun u : ℝ => l (1 - u))
        (-derivWithin l (Icc 0 1) (1 - s)) (Icc 0 1) s := by
      simpa [Function.comp_def] using
        ((hl.differentiableOn (by simp) _ hs').hasDerivWithinAt.scomp s
          ((hasDerivWithinAt_id s _).const_sub 1) fun u hu =>
            ⟨by linarith [hu.2], by linarith [hu.1]⟩)
    rw [((hasDerivWithinAt_const s _ (diffeoDeriv Φ z)).clm_comp h1).derivWithin
      (uniqueDiffOn_Icc zero_lt_one s hs)]
    refine ContinuousLinearMap.ext fun v => ?_
    simp [diffeoDeriv_symm_diffeoDeriv]
  intro n
  obtain ⟨δ, hδ, C, R, hC⟩ := convergesAtEnd_neg (convergesAtEnd_reflectStrip hpot) n
  refine ⟨δ, hδ, C, R, fun p hp hpR => ?_⟩
  rw [iteratedFDerivWithin_congr (f := fun q : ℝ × ℝ => -r.potential (reflectStrip q) -
    -((l' (1 - q.1)).comp (derivWithin l (Icc 0 1) (1 - q.1)))) (fun q hq => ?_) hp]
  · exact hC p hp hpR
  · dsimp only
    rw [key q.1 hq.1]
    rfl

/-- A representative with an end at `z` goes to one with an end at the image. -/
theorem hasEnd_conjRep (hr : r.IsOver φ) {z : X} {σ : ℤˣ} (he : r.HasEnd z σ) :
    (conjRep Φ r).HasEnd (Φ z) σ := by
  obtain ⟨l, l', hinv, hl, ⟨R, hR⟩, hmap, hfr, hpot⟩ := he
  set e := extChartAt 𝓘(ℝ, Fin d → ℂ) z
  have hcD : e z ∈ chartMapDomain (E := Fin d → ℂ) Φ z (Φ z) := by
    refine ⟨e.map_source (mem_extChartAt_source z), ?_⟩
    show Φ (e.symm (e z)) ∈ (chartAt (Fin d → ℂ) (Φ z)).source
    rw [e.left_inv (mem_extChartAt_source z)]
    exact mem_chart_source _ _
  obtain ⟨ρ, hρ, hρD⟩ := Metric.mem_nhds_iff.1
    ((isOpen_chartMapDomain Φ.continuous z (Φ z)).mem_nhds hcD)
  obtain ⟨δ, hδ, C, R₁, hC⟩ := hmap 0
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.1 ((show Tendsto (fun t => |C| * Real.exp (-δ * t)) atTop
    (𝓝 0) by simpa using (Real.tendsto_exp_atBot.comp ((tendsto_id (α := ℝ)).const_mul_atTop_of_neg
      (neg_neg_of_pos hδ))).const_mul |C|).eventually_lt_const hρ)
  set R' := max (max R R₁) T₀
  have hnear : ∀ p ∈ strip, R' ≤ ((σ : ℤ) : ℝ) * p.2 →
      r.map (reflectStrip p) ∈ e.source ∧
        Φ (r.map (reflectStrip p)) ∈ (extChartAt 𝓘(ℝ, Fin d → ℂ) (Φ z)).source := by
    intro p hp hpR
    have hp' : reflectStrip p ∈ strip := reflectStrip_mem_strip_iff.2 hp
    have hqR : R' ≤ ((σ : ℤ) : ℝ) * (reflectStrip p).2 := hpR
    have hs := hR _ hp' (((le_max_left _ _).trans (le_max_left _ _)).trans hqR)
    have habs : ((σ : ℤ) : ℝ) * (reflectStrip p).2 ≤ |(reflectStrip p).2| := by
      rcases Int.units_eq_one_or σ with rfl | rfl <;> simp [le_abs_self, neg_le_abs]
    have hd := hC _ hp' (((le_max_right _ _).trans (le_max_left _ _)).trans hqR)
    rw [norm_iteratedFDerivWithin_zero] at hd
    have h1 : Φ (e.symm (e (r.map (reflectStrip p)))) ∈ (chartAt (Fin d → ℂ) (Φ z)).source :=
      (hρD (mem_ball_iff_norm.2 ((hd.trans
        (mul_le_mul_of_nonneg_right (le_abs_self C) (Real.exp_pos _).le)).trans_lt
        (hT₀ _ ((le_max_right _ _).trans (hqR.trans habs)))))).2
    refine ⟨hs, ?_⟩
    rwa [e.left_inv hs, ← extChartAt_source 𝓘(ℝ, Fin d → ℂ)] at h1
  have hsm : ∀ p ∈ strip, R' ≤ ((σ : ℤ) : ℝ) * p.2 →
      ContDiffWithinAt ℝ ∞ (fun q => e (r.map (reflectStrip q))) strip p := fun p hp hpR =>
    (contDiffWithinAt_extChartAt_map hr (reflectStrip_mem_strip_iff.2 hp) (hnear p hp hpR).1).comp p
      contDiff_reflectStrip.contDiffWithinAt fun _ hq => reflectStrip_mem_strip_iff.2 hq
  have hl' : ContDiffOn ℝ ∞ (fun s => l (1 - s)) (Icc 0 1) :=
    hl.comp (contDiff_const.sub contDiff_id).contDiffOn fun s hs =>
      ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have hfs : ∀ p ∈ strip, R' ≤ ((σ : ℤ) : ℝ) * p.2 → ContDiffWithinAt ℝ ∞
      (fun q => r.frameInChart z (reflectStrip q) - l (1 - q.1)) strip p := fun p hp hpR =>
    ((Orientation.contDiffWithinAt_frameInChart hr (reflectStrip_mem_strip_iff.2 hp)
      (hnear p hp hpR).1).1.comp p contDiff_reflectStrip.contDiffWithinAt
        fun _ hq => reflectStrip_mem_strip_iff.2 hq).sub
      ((hl'.comp contDiff_fst.contDiffOn fun q hq => hq.1) p hp)
  have hdiff : ConvergesAtEnd
      (fun q => r.frameInChart z (reflectStrip q) - l (1 - q.1)) (fun _ => 0) σ := fun n => by
    simpa only [sub_zero] using convergesAtEnd_reflectStrip hfr n
  have hc : ConvergesAtEnd (fun q => e (r.map (reflectStrip q))) (fun _ => e z) σ := fun n =>
    convergesAtEnd_reflectStrip (f := fun q => e (r.map q)) (l := fun _ => e z) hmap n
  have hmap' := convergesAtEnd_map_conjRep (r := r) (R := R') hρ hρD
    (fun p hp hpR => (hnear p hp hpR).1) hsm hc
  have hfr' := convergesAtEnd_frame_conjRep (r := r) (R := R') (l := fun s => l (1 - s)) hρ hl' hρD
    hnear hsm hfs hc hdiff
  have hpot' := convergesAtEnd_potential_conjRep (Φ := Φ) (r := r) (z := z) hl hpot
  refine ⟨fun s => (diffeoDeriv Φ z).comp (l (1 - s)),
    fun s => (l' (1 - s)).comp (diffeoDeriv Φ.symm (Φ z)), fun s hs => ?_,
    contDiffOn_const.clm_comp hl', ⟨R', fun p hp hpR => (hnear p hp hpR).2⟩,
    hmap', hfr', hpot'⟩
  obtain ⟨h1, h2⟩ := hinv (1 - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩
  refine ⟨ContinuousLinearMap.ext fun v => ?_, ContinuousLinearMap.ext fun v => ?_⟩
  · have := DFunLike.congr_fun h1 (diffeoDeriv Φ.symm (Φ z) v)
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at this ⊢
    rw [this]
    exact diffeoDeriv_diffeoDeriv_symm Φ z v
  · simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
      diffeoDeriv_symm_diffeoDeriv]
    exact DFunLike.congr_fun h2 v

/-- **The conjugate representative lies over the conjugate class.** -/
theorem isOver_conjRep (ha : Φ.toHomeomorph '' Tβ = Tα') (hb : Φ.toHomeomorph '' Tα = Tβ')
    (hr : r.IsOver φ) :
    (conjRep Φ r).IsOver (classEquiv Φ.toHomeomorph ha hb x y φ) := by
  obtain ⟨⟨u, hu, rfl, hmap⟩, hinv, hsm, hpot, hedge, hx, hy⟩ := hr
  have hr' : r.IsOver (Quot.mk _ ⟨u, hu⟩ : WhitneyClass Tα Tβ x y) :=
    ⟨⟨u, hu, rfl, hmap⟩, hinv, hsm, hpot, hedge, hx, hy⟩
  have hu' := isWhitneyDisk_conjDisk (Φ.toHomeomorph : C(X, X'))
    (mapsTo_iff_image_subset.2 ha.le) (mapsTo_iff_image_subset.2 hb.le) rfl rfl hu
  refine ⟨⟨_, hu', (classEquiv_mk _ ha hb hu hu').symm, fun p hp => ?_⟩, fun p hp => ?_, ?_,
    (hpot.comp contDiff_reflectStrip.contDiffOn
      fun _ hq => reflectStrip_mem_strip_iff.2 hq).neg,
    fun t => ?_, hasEnd_conjRep hr' hx, hasEnd_conjRep hr' hy⟩
  · show Φ (r.map (reflectStrip p)) = _
    rw [diskExtension_conjDisk, hmap _ (reflectStrip_mem_strip_iff.2 hp),
      stripPoint_reflectStrip]
    rfl
  · obtain ⟨h1, h2⟩ := hinv (reflectStrip p) (reflectStrip_mem_strip_iff.2 hp)
    refine ⟨ContinuousLinearMap.ext fun v => ?_, ContinuousLinearMap.ext fun v => ?_⟩
    · show diffeoDeriv Φ _ (r.frame _ (r.coframe _ (diffeoDeriv Φ.symm _ v))) = v
      rw [show r.frame (reflectStrip p) (r.coframe (reflectStrip p) _) = _ from
        DFunLike.congr_fun h1 _]
      exact diffeoDeriv_diffeoDeriv_symm Φ _ v
    · show r.coframe _ (diffeoDeriv Φ.symm _ (diffeoDeriv Φ _ (r.frame _ v))) = v
      rw [diffeoDeriv_symm_diffeoDeriv]
      exact DFunLike.congr_fun h2 v
  · have hσ : ContMDiff 𝓘(ℝ, (ℝ × ℝ) × (Fin d → ℂ)) 𝓘(ℝ, (ℝ × ℝ) × (Fin d → ℂ)) ∞
        (fun a : (ℝ × ℝ) × (Fin d → ℂ) => (reflectStrip a.1, a.2)) :=
      ((contDiff_reflectStrip.comp contDiff_fst).prodMk contDiff_snd).contMDiff
    exact ((Φ.contMDiff.contMDiff_tangentMap le_rfl).comp_contMDiffOn
      (hsm.comp hσ.contMDiffOn fun a ha => ⟨reflectStrip_mem_strip_iff.2 ha.1, mem_univ _⟩))
  · obtain ⟨h1, h0⟩ := hedge t
    constructor
    · show (fun v => diffeoDeriv Φ (r.map (reflectStrip (1, t)))
        (r.frame (reflectStrip (1, t)) v)) '' realVectors d = _
      rw [show reflectStrip (1, t) = (0, t) by simp [reflectStrip],
        ← Set.image_image (g := diffeoDeriv Φ (r.map (0, t))) (f := r.frame (0, t)), h0,
        image_tangentVectors ha]
      show _ = tangentVectors Tα' (Φ (r.map (reflectStrip (1, t))))
      rw [show reflectStrip (1, t) = (0, t) by simp [reflectStrip]]
    · show (fun v => diffeoDeriv Φ (r.map (reflectStrip (0, t)))
        (r.frame (reflectStrip (0, t)) v)) '' realVectors d = _
      rw [show reflectStrip (0, t) = (1, t) by simp [reflectStrip],
        ← Set.image_image (g := diffeoDeriv Φ (r.map (1, t))) (f := r.frame (1, t)), h1,
        image_tangentVectors hb]
      show _ = tangentVectors Tβ' (Φ (r.map (reflectStrip (0, t))))
      rw [show reflectStrip (0, t) = (1, t) by simp [reflectStrip]]

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X'] in
/-- The coefficients of a smooth family at a point of the strip are differentiable. -/
theorem differentiableAt_coefficients (hK : IsAlmostComplexFamily 𝓘(ℝ, Fin d → ℂ) K) (x₀ : X)
    {w : ℝ × ℝ} (hw : w ∈ strip) {z : Fin d → ℂ}
    (hz : z ∈ (extChartAt 𝓘(ℝ, Fin d → ℂ) x₀).target) :
    DifferentiableAt ℝ (fun z => coefficients (fun _ => K w.1 w.2) x₀ (0, z)) z :=
  (((contDiffOn_coefficients_family (J := fun a : ℝ × ℝ => K a.1 a.2) hK.2 x₀).comp
    (contDiff_const.prodMk contDiff_id).contDiffOn fun z' hz' => ⟨hw, hz'⟩).contDiffAt
      ((isOpen_extChartAt_target x₀).mem_nhds hz)).differentiableAt (by simp)

/-- **The conjugate representative is the linearised equation** for the conjugate family at the
conjugate of a disk that is holomorphic for the family. -/
theorem isFamilyLinearization_conjRep (h : IntertwinesConjugateFamily Φ K K')
    (hK' : IsAlmostComplexFamily 𝓘(ℝ, Fin d → ℂ) K') {u : C(closedBall (0 : ℂ) 1, X)}
    (hu : u ∈ continuationModuli 𝓘(ℝ, Fin d → ℂ) K Tα Tβ x y φ) (hr : r.IsOver φ)
    (hmap : ∀ p ∈ strip, r.map p = diskExtension u (stripPoint p))
    (hlin : IsFamilyLinearization r K) : IsFamilyLinearization (conjRep Φ r) K' := by
  intro ξ' hξ' p hp
  obtain ⟨hK, -, -, hsm, heq⟩ := hu
  set ξ := reflectSection 1 ξ'
  have hξ : ξ ∈ stripSections d := reflectSection_mem_stripSections 1 hξ'
  have hξξ : reflectSection 1 ξ = ξ' :=
    funext fun p => by simp [ξ, reflectSection]
  set q := reflectStrip p with hq
  have hqo : q ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ) :=
    ⟨⟨by simp [q]; exact hp.1.2, by simp [q]; exact hp.1.1⟩, mem_univ _⟩
  have hqs : q ∈ strip := ⟨Ioo_subset_Icc_self hqo.1, mem_univ _⟩
  have hnhds : strip ∈ 𝓝 q :=
    mem_of_superset ((isOpen_Ioo.prod isOpen_univ).mem_nhds hqo)
      (prod_mono Ioo_subset_Icc_self Subset.rfl)
  set m := r.map q with hm
  set e := extChartAt 𝓘(ℝ, Fin d → ℂ) m
  set G := chartMap (E := Fin d → ℂ) Φ m (Φ m)
  set D := chartMapDomain (E := Fin d → ℂ) Φ m (Φ m)
  set c := e m with hc
  have hcD : c ∈ D := by
    refine ⟨e.map_source (mem_extChartAt_source m), ?_⟩
    show Φ (e.symm c) ∈ (chartAt (Fin d → ℂ) (Φ m)).source
    rw [e.left_inv (mem_extChartAt_source m)]
    exact mem_chart_source _ _
  have hGc : ContDiffAt ℝ ∞ G c := (contDiffOn_chartMap Φ.contMDiff m (Φ m)).contDiffAt
    ((isOpen_chartMapDomain Φ.continuous m (Φ m)).mem_nhds hcD)
  set D2 := fderiv ℝ (fderiv ℝ G) c
  have hsym : ∀ a b, D2 a b = D2 b a := fun a b =>
    ContDiffAt.isSymmSndFDerivAt hGc (by simp; exact WithTop.coe_le_coe.2 le_top) a b
  have hDG : HasFDerivAt (fderiv ℝ G) D2 c :=
    ((hGc.fderiv_right (m := 1) (WithTop.coe_le_coe.2 le_top)).differentiableAt
      (by simp)).hasFDerivAt
  have hDc : ∀ v, fderiv ℝ G c v = diffeoDeriv Φ m v := fun v =>
    fderiv_chartMap_self Φ.contMDiff m v
  have hGval : G c = extChartAt 𝓘(ℝ, Fin d → ℂ) (Φ m) (Φ m) := by
    simp only [G, chartMap, Function.comp_apply, c, e,
      (extChartAt 𝓘(ℝ, Fin d → ℂ) m).left_inv (mem_extChartAt_source m)]
  -- the coordinates of the map and of the section near `q`
  set U : ℝ × ℝ → Fin d → ℂ := fun q' => e (r.map q')
  set η : ℝ × ℝ → Fin d → ℂ := fun q' => r.frameInChart m q' (ξ q')
  have hU : HasFDerivAt U (fderiv ℝ U q) q :=
    (((contDiffWithinAt_extChartAt_map hr hqs (mem_extChartAt_source m)).contDiffAt
      hnhds).differentiableAt (by simp)).hasFDerivAt
  obtain ⟨hF, hsrc⟩ :=
    Orientation.contDiffWithinAt_frameInChart hr hqs (mem_extChartAt_source m)
  have hη : HasFDerivAt η (fderiv ℝ η q) q :=
    (((hF.clm_apply (hξ.1.2.1 q hqs)).contDiffAt hnhds).differentiableAt
      (by simp)).hasFDerivAt
  have hηq : η q = r.frame q (ξ q) := by
    show mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) (extChartAt 𝓘(ℝ, Fin d → ℂ) m) m
      (r.frame q (ξ q)) = _
    rw [mfderiv_extChartAt_self]
    rfl
  have hUq : U q = c := rfl
  have hR := hasFDerivAt_reflectStrip p
  have hnear : ∀ᶠ p' in 𝓝 p, r.map (reflectStrip p') ∈ e.source ∧
      Φ (r.map (reflectStrip p')) ∈ (extChartAt 𝓘(ℝ, Fin d → ℂ) (Φ m)).source := by
    have h1 : ∀ᶠ q' in 𝓝 q, r.map q' ∈ e.source ∧ U q' ∈ D := by
      refine Filter.Eventually.and ?_ (hU.continuousAt.preimage_mem_nhds
        ((isOpen_chartMapDomain Φ.continuous m (Φ m)).mem_nhds (hUq.symm ▸ hcD)))
      rwa [nhdsWithin_eq_nhds.2 hnhds] at hsrc
    filter_upwards [hR.continuousAt.tendsto.eventually h1] with p' hp'
    refine ⟨hp'.1, ?_⟩
    have h2 : Φ (e.symm (e (r.map (reflectStrip p')))) ∈ (chartAt (Fin d → ℂ) (Φ m)).source :=
      hp'.2.2
    rwa [e.left_inv hp'.1, ← extChartAt_source 𝓘(ℝ, Fin d → ℂ)] at h2
  -- the derivatives at `p` of the coordinates for the conjugate representative
  have hη' : HasFDerivAt (fun p' => (conjRep Φ r).frameInChart (Φ m) p' (ξ' p'))
      (((fderiv ℝ G c).comp ((fderiv ℝ η q).comp reflectDeriv)) +
        ((D2.comp ((fderiv ℝ U q).comp reflectDeriv)).flip (η q))) p := by
    have h1 := ((hUq ▸ hDG : HasFDerivAt (fderiv ℝ G) D2 (U q)).comp p (hU.comp p hR)).clm_apply
      (hη.comp p hR)
    refine h1.congr_of_eventuallyEq (hnear.mono fun p' hp' => ?_)
    show (conjRep Φ r).frameInChart (Φ m) p' (ξ' p') =
      fderiv ℝ G (U (reflectStrip p')) (η (reflectStrip p'))
    rw [frameInChart_conjRep hp'.1 hp'.2, ← hξξ]
    simp [η, U, G, e, reflectSection]
  have hu' : HasFDerivAt
      (fun p' => extChartAt 𝓘(ℝ, Fin d → ℂ) (Φ m) ((conjRep Φ r).map p'))
      ((fderiv ℝ G c).comp ((fderiv ℝ U q).comp reflectDeriv)) p := by
    refine ((hUq ▸ (hGc.differentiableAt (by simp)).hasFDerivAt :
      HasFDerivAt G (fderiv ℝ G c) (U q)).comp p (hU.comp p hR)).congr_of_eventuallyEq
        (hnear.mono fun p' hp' => ?_)
    show extChartAt 𝓘(ℝ, Fin d → ℂ) (Φ m) (Φ (r.map (reflectStrip p'))) = G (U (reflectStrip p'))
    simp only [G, U, chartMap, Function.comp_apply, e,
      (extChartAt 𝓘(ℝ, Fin d → ℂ) m).left_inv hp'.1]
  -- the relation of the two structures in the charts, differentiated
  set A : (Fin d → ℂ) → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) := fun z =>
    pathInChart 𝓘(ℝ, Fin d → ℂ) (fun s => K s q.2) m (q.1, z)
  set A' : (Fin d → ℂ) → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) := fun z =>
    pathInChart 𝓘(ℝ, Fin d → ℂ) (fun s => K' s p.2) (Φ m) (p.1, z)
  have hAe : ∀ z, A z = coefficients (fun _ => K q.1 q.2) m (0, z) := fun z =>
    congrFun (pathInChart_eq_coefficients (fun s => K s q.2) m) (q.1, z)
  have hAe' : ∀ z, A' z = coefficients (fun _ => K' p.1 p.2) (Φ m) (0, z) := fun z =>
    congrFun (pathInChart_eq_coefficients (fun s => K' s p.2) (Φ m)) (p.1, z)
  have hrel : ∀ᶠ z in 𝓝 c, ∀ v, A' (G z) (fderiv ℝ G z v) = -fderiv ℝ G z (A z v) := by
    have hint : ModuliTransport.Intertwines Φ (fun _ x => (-1 : ℝ) • K q.1 q.2 x)
        fun _ => K' p.1 p.2 := fun _ x v => by
      have h1 := h q.2 q.1 hqs.1 x v
      simp only [hq, reflectStrip_fst, reflectStrip_snd, sub_sub_cancel] at h1 ⊢
      show mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) Φ x
        (((-1 : ℝ) • K (1 - p.1) p.2 x) v) = _
      rw [smul_apply, neg_one_smul]
      exact (map_neg _ _).trans ((congrArg Neg.neg h1).trans (neg_neg _))
    filter_upwards [(isOpen_chartMapDomain Φ.continuous m (Φ m)).mem_nhds hcD] with z hz v
    have h2 := coefficients_intertwine hint hz (0 : ℝ) v
    erw [FamilyPullback.coefficients_smul] at h2
    rw [hAe', ← h2, smul_apply, neg_one_smul, map_neg, hAe]
  have hrelD := fderiv_relation hGc
    (by simpa only [funext hAe] using differentiableAt_coefficients hK m hqs (z := c) hcD.1)
    (by
      simpa only [funext hAe', hGval] using differentiableAt_coefficients hK' (Φ m) (w := p)
        ⟨Ioo_subset_Icc_self hp.1, mem_univ _⟩
        ((extChartAt 𝓘(ℝ, Fin d → ℂ) (Φ m)).map_source (mem_extChartAt_source (Φ m))))
    hrel (η q) (fderiv ℝ U q (0, 1))
  -- the values of the coefficients at the centres
  have hAc : ∀ v, A c v = K q.1 q.2 m v := fun v => by
    rw [hAe]
    exact Conjugation.coefficients_self (fun _ => K q.1 q.2) m 0 v
  have hAc' : ∀ v, A' (G c) v = K' p.1 p.2 (Φ m) v := fun v => by
    rw [hAe', hGval]
    exact Conjugation.coefficients_self (fun _ => K' p.1 p.2) (Φ m) 0 v
  have hKDG : ∀ v, K' p.1 p.2 (Φ m) (fderiv ℝ G c v) = -fderiv ℝ G c (K q.1 q.2 m v) := fun v => by
    rw [← hAc' (fderiv ℝ G c v), hrel.self_of_nhds v, hAc]
  -- the equation at `q`
  have hequ : fderiv ℝ U q (1, 0) + A c (fderiv ℝ U q (0, 1)) = 0 := by
    have hform : ∀ᶠ q' in 𝓝 q, r.map q' = stripForm u q' := by
      filter_upwards [hnhds] with q' hq'
      rw [hmap q' hq', stripForm, stripPoint, stripMap]
      ring_nf
    have hflat := Continuation.flat_equation (K := fun t s => K s t)
      (fun t s hs => hK.1 s hs t) hsm heq (p := q) hqo.1
    have hd : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin d → ℂ) (stripForm u) q :=
      ((StripDisc.contMDiffOn_stripForm hsm).contMDiffAt
        ((isOpen_Ioo.prod isOpen_univ).mem_nhds hqo)).mdifferentiableAt (by simp)
    have hqm : stripForm u q = m := hform.self_of_nhds.symm
    have hder : GLUB.flatDeriv (stripForm u) q = fderiv ℝ U q := by
      rw [GLUB.flatDeriv, hd.mfderiv]
      simp only [writtenInExtChartAt, modelWithCornersSelf_coe, range_id, fderivWithin_univ,
        extChartAt_model_space_eq_id, PartialEquiv.refl_symm, PartialEquiv.refl_coe,
        Function.comp_id, id, hqm]
      exact Filter.EventuallyEq.fderiv_eq (hform.mono fun q' hq' => by simp [U, e, hq'])
    have key : ∀ (a : X) (_ : a = m) (w : Fin d → ℂ),
        GLUB.flatPath (fun s => K s q.2) q.1 a w = A c w := by
      rintro a rfl w
      exact (hAc w).symm
    rw [hder] at hflat
    exact (congrArg (fderiv ℝ U q (1, 0) + ·) (key _ hqm _).symm).trans hflat
  -- the two sides
  have hl : r.frame q (familyOperator r K ξ q) = fderiv ℝ η q (1, 0) +
      A c (fderiv ℝ η q (0, 1)) + fderiv ℝ A c (r.frame q (ξ q)) (fderiv ℝ U q (0, 1)) := by
    rw [hAc]
    exact hlin ξ hξ q hqo
  have key : diffeoDeriv Φ m (r.frame q (familyOperator (conjRep Φ r) K' ξ' p)) =
      fderiv ℝ (fun p' => (conjRep Φ r).frameInChart (Φ m) p' (ξ' p')) p (1, 0) +
        A' (G c) (fderiv ℝ (fun p' => (conjRep Φ r).frameInChart (Φ m) p' (ξ' p')) p (0, 1)) +
        fderiv ℝ A' (G c) (fderiv ℝ G c (η q))
          (fderiv ℝ (fun p' => extChartAt 𝓘(ℝ, Fin d → ℂ) (Φ m) ((conjRep Φ r).map p')) p
            (0, 1)) := by
    have hrelc : ∀ v, A' (G c) (fderiv ℝ G c v) = -fderiv ℝ G c (A c v) := hrel.self_of_nhds
    rw [hη'.fderiv, hu'.fderiv, ← hξξ, familyOperator_conjRep h hξ.1, map_neg, map_neg, hl,
      ← hDc]
    simp only [_root_.add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.flip_apply, reflectDeriv_apply, neg_zero]
    have hS : D2 (η q) (A c (fderiv ℝ U q (0, 1))) = -D2 (η q) (fderiv ℝ U q (1, 0)) := by
      rw [← map_neg]
      exact congrArg (D2 (η q)) (eq_neg_of_add_eq_zero_right hequ)
    rw [hrelD, show ((-1 : ℝ), (0 : ℝ)) = -((1 : ℝ), (0 : ℝ)) by simp]
    simp only [map_neg, _root_.neg_apply, map_add, hrelc]
    rw [hsym (fderiv ℝ U q (1, 0)) (η q), hsym (fderiv ℝ U q (0, 1)) (η q), hS, hηq]
    abel
  have hfr : (conjRep Φ r).frame p (ξ' p) = fderiv ℝ G c (η q) := by
    rw [hDc, hηq, ← hξξ]
    show diffeoDeriv Φ m (r.frame q ((1 : ℝ) • ξ q)) = _
    rw [one_smul]
  rw [hAc', ← hfr, hGval] at key
  exact key

end Conjugation

end FurtherProofs.DInvariant.HeegaardFloer
