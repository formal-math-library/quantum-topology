/-
Representatives over a class of triangles, read at the rotated points.
-/
import Canon.Lemmas.FloerApplications.Signs.Triangle.Assembly.ReframePotential
import Canon.Lemmas.FloerApplications.Signs.Triangle.Rotation.Change
import Canon.Lemmas.FloerApplications.Signs.Triangle.Rotation.CornerNear
import Canon.Lemmas.FloerAnalysis.TRI.CornerRegion
import Canon.Lemmas.FloerAnalysis.TRI.TriangleRotationRegion
import Canon.Lemmas.FloerTheory.RectangleSigns.Rotation.RotatedRep

/-!
# The rotated representative lies over the rotated triangle

Near each of the three ends the rotation of the triangle is a translation or a half turn up to an
error that dies out exponentially, and its derivative tends to the sign of that affine map.  So a
representative with ends at `x`, `y`, `v` read at the rotated points has its ends at `v`, `x`, `y`.

## Main results

* `FloerTheory.RectangleSigns.hasEnd_comp_near`: ends read through asymptotically affine maps.
* `FloerTheory.RectangleSigns.isOverTriangle_rotatedRep`: **the rotated representative**.
* `FloerTheory.RectangleSigns.isOverTriangle_segment`: segments of potentials stay over the class.
-/

open Set Filter HeegaardFloer
open FloerAnalysis (cornerCoord cornerDeriv EndomorphismFamily TriangleClass IsWhitneyTriangle)
open FloerAnalysis.Orientation (EndLimit endRegion endLimit_of_convergesAtEnd contDiffOn_inverse)
open scoped Manifold ContDiff ComplexConjugate
open Complex (equivRealProdCLM)
open FarFloer.Signs (IsFramedOn mapsTo_cornerCoord endRegion_one_subset_triangleStrip)
open FarFloer.ContactIndependence (triangleStrip scaleBy frameStructure cornerPoint cornerRep
  cornerDerivative IsOverTriangle halfPlanePoint)
open scoped Real

noncomputable section

namespace FloerTheory.RectangleSigns

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {r r' : StripRep d X} {z : X}

/-- A framed map read in a chart is smooth. -/
theorem contDiffWithinAt_chart_map_of_isFramedOn {S : Set (ℝ × ℝ)} (hr : IsFramedOn r S)
    {p : ℝ × ℝ} (hp : p ∈ S) (hz : r.map p ∈ (extChartAt 𝓘(ℝ, Fin d → ℂ) z).source) :
    ContDiffWithinAt ℝ ∞ (fun q => extChartAt 𝓘(ℝ, Fin d → ℂ) z (r.map q)) S p := by
  have h2 : ContMDiffWithinAt 𝓘(ℝ, (ℝ × ℝ) × (Fin d → ℂ)) 𝓘(ℝ, Fin d → ℂ) ∞
      (fun a : (ℝ × ℝ) × (Fin d → ℂ) => r.map a.1) (S ×ˢ univ) (p, 0) :=
    (Bundle.contMDiff_proj (TangentSpace 𝓘(ℝ, Fin d → ℂ))).contMDiffAt.comp_contMDiffWithinAt
      (p, 0) (hr.2 (p, 0) ⟨hp, mem_univ _⟩)
  have h3 : ContMDiffWithinAt 𝓘(ℝ, (ℝ × ℝ) × (Fin d → ℂ)) 𝓘(ℝ, Fin d → ℂ) ∞
      (fun a : (ℝ × ℝ) × (Fin d → ℂ) => extChartAt 𝓘(ℝ, Fin d → ℂ) z (r.map a.1))
      (S ×ˢ univ) (p, 0) :=
    ContMDiffAt.comp_contMDiffWithinAt (g := extChartAt 𝓘(ℝ, Fin d → ℂ) z) (p, 0)
      (contMDiffAt_extChartAt' (by rwa [← extChartAt_source 𝓘(ℝ, Fin d → ℂ)])) h2
  exact (contMDiffWithinAt_iff_contDiffWithinAt.1 h3).comp (f := fun q => (q, (0 : Fin d → ℂ))) p
    (contDiffWithinAt_id.prodMk contDiffWithinAt_const) fun q hq => ⟨hq, mem_univ _⟩

/-- The limits of an end of a representative framed there, each with all derivatives. -/
theorem exists_endLimits_of_hasEnd {σ : ℤˣ} {N : ℝ} (hr : IsFramedOn r (endRegion σ N))
    (hB : ContDiffOn ℝ ∞ r.potential (endRegion σ N)) (h : r.HasEnd z σ) :
    ∃ (l l' : ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) (R : ℝ),
      (∀ s ∈ Icc (0 : ℝ) 1, (l s).comp (l' s) = ContinuousLinearMap.id ℝ _ ∧
        (l' s).comp (l s) = ContinuousLinearMap.id ℝ _) ∧
      ContDiffOn ℝ ∞ l (Icc 0 1) ∧
      (∀ p ∈ strip, R ≤ ((σ : ℤ) : ℝ) * p.2 →
        r.map p ∈ (extChartAt 𝓘(ℝ, Fin d → ℂ) z).source) ∧
      EndLimit (fun p => extChartAt 𝓘(ℝ, Fin d → ℂ) z (r.map p))
        (fun _ => extChartAt 𝓘(ℝ, Fin d → ℂ) z z) σ ∧
      EndLimit (r.frameInChart z) l σ ∧
      EndLimit r.potential (fun s => (l' s).comp (derivWithin l (Icc 0 1) s)) σ := by
  obtain ⟨l, l', hll, hl, ⟨R, hR⟩, hm, hf, hp⟩ := h
  have hu : ∀ s ∈ Icc (0 : ℝ) 1, IsUnit (l s) := fun s hs =>
    ⟨⟨l s, l' s, (hll s hs).1, (hll s hs).2⟩, rfl⟩
  have hlim : ContDiffOn ℝ ∞ (fun s => (l' s).comp (derivWithin l (Icc 0 1) s)) (Icc 0 1) :=
    ((contDiffOn_inverse hl hu).mul
      (hl.derivWithin (uniqueDiffOn_Icc zero_lt_one) le_rfl)).congr fun s hs => by
      rw [show Ring.inverse (l s) = l' s from Ring.inverse_unit
        (⟨l s, l' s, (hll s hs).1, (hll s hs).2⟩ : ((Fin d → ℂ) →L[ℝ] (Fin d → ℂ))ˣ)]
      rfl
  have hmem : ∀ p ∈ endRegion σ (max N R), p ∈ endRegion σ N ∧
      r.map p ∈ (extChartAt 𝓘(ℝ, Fin d → ℂ) z).source := fun p hp => by
    have h : max N R < ((σ : ℤ) : ℝ) * p.2 := hp.2
    simp only [max_lt_iff] at h
    exact ⟨⟨hp.1, h.1⟩, hR p hp.1 h.2.le⟩
  exact ⟨l, l', R, hll, hl, hR,
    endLimit_of_convergesAtEnd (R := max N R) (fun p hp =>
      (contDiffWithinAt_chart_map_of_isFramedOn hr (hmem p hp).1 (hmem p hp).2).mono
        fun q hq => (hmem q hq).1) contDiffOn_const hm,
    endLimit_of_convergesAtEnd (R := max N R) (fun p hp =>
      ((FarFloer.Signs.contDiffWithinAt_frameInChart hr (hmem p hp).1 (hmem p hp).2).1).mono
        fun q hq => (hmem q hq).1) hl hf,
    endLimit_of_convergesAtEnd hB hlim hp⟩

/-- **Ends read through asymptotically affine maps.**  If deep in the end `σ` the representative
`r'` is `r` read at `Φ`, with the potential multiplied by a field with limit the sign `η` of `Φ`,
it has the end that `r` has at `η σ`. -/
theorem hasEnd_comp_near {σ η : ℤˣ} {N : ℝ} (hr : IsFramedOn r (endRegion (η * σ) N))
    (hB : ContDiffOn ℝ ∞ r.potential (endRegion (η * σ) N)) (h : r.HasEnd z (η * σ))
    {e Φ : ℝ × ℝ → ℝ × ℝ} (he : EndLimit e (fun _ => 0) σ) {v : ℝ × ℝ}
    (hv : ∀ s ∈ Icc (0 : ℝ) 1, ((η : ℤ) : ℝ) * s + v.1 ∈ Icc (0 : ℝ) 1) {T₀ : ℝ}
    (hΦ : ∀ p ∈ strip, T₀ ≤ ((σ : ℤ) : ℝ) * p.2 →
      Φ p = ((η : ℤ) : ℝ) • p + v + e p ∧ Φ p ∈ strip)
    {G : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    (hG : EndLimit G (fun _ => ((η : ℤ) : ℝ) • (1 : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ))) σ)
    (hr' : ∀ p ∈ strip, T₀ ≤ ((σ : ℤ) : ℝ) * p.2 → r'.map p = r.map (Φ p) ∧
      r'.frame p = r.frame (Φ p) ∧ r'.potential p = G p * r.potential (Φ p)) :
    r'.HasEnd z σ := by
  obtain ⟨l, l', R, hll, hl, hR, hm, hf, hp⟩ := exists_endLimits_of_hasEnd hr hB h
  obtain ⟨T₁, hT₁⟩ := FarFloer.Signs.exists_forall_norm_le_of_endLimit he one_pos
  have hd : ∀ s ∈ Icc (0 : ℝ) 1,
      derivWithin (fun t => l (((η : ℤ) : ℝ) * t + v.1)) (Icc 0 1) s =
        ((η : ℤ) : ℝ) • derivWithin l (Icc 0 1) (((η : ℤ) : ℝ) * s + v.1) := fun s hs => by
    have := ((hl _ (hv s hs)).differentiableWithinAt (by simp)).hasDerivWithinAt.scomp s
      ((((hasDerivAt_id s).const_mul (((η : ℤ) : ℝ))).add_const v.1).hasDerivWithinAt) hv
    simpa [Function.comp_def] using this.derivWithin (uniqueDiffOn_Icc zero_lt_one s hs)
  refine ⟨fun s => l (((η : ℤ) : ℝ) * s + v.1), fun s => l' (((η : ℤ) : ℝ) * s + v.1),
    fun s hs => hll _ (hv s hs), hl.comp (by fun_prop) hv,
    ⟨max (max T₀ T₁) (R + |v.2| + 1), fun p hps hpT => ?_⟩, ?_, ?_, ?_⟩
  · simp only [max_le_iff] at hpT
    obtain ⟨⟨h₀, h₁⟩, h₂⟩ := hpT
    rw [(hr' p hps h₀).1]
    refine hR _ (hΦ p hps h₀).2 ?_
    have he2 := (norm_snd_le (e p)).trans (hT₁ p hps h₁)
    rw [Real.norm_eq_abs, abs_le] at he2
    rw [(hΦ p hps h₀).1]
    simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, Units.val_mul, Int.cast_mul]
    rcases Int.units_eq_one_or σ with rfl | rfl <;>
      rcases Int.units_eq_one_or η with rfl | rfl <;> simp at h₂ ⊢ <;>
        linarith [le_abs_self v.2, neg_abs_le v.2]
  · exact ((hm.comp_near he hv hΦ).congr (T₀ := T₀) fun p hps hpT => by
      simp only [Function.comp_apply, (hr' p hps hpT).1]).convergesAtEnd
  · exact ((hf.comp_near he hv hΦ).congr (T₀ := T₀) fun p hps hpT => by
      obtain ⟨e₁, e₂, -⟩ := hr' p hps hpT
      simp only [Function.comp_apply, FloerAnalysis.Orientation.frameInChart_eq, e₁,
        e₂]).convergesAtEnd
  · exact (((hG.mul (hp.comp_near he hv hΦ)).congr (T₀ := T₀) fun p hps hpT => by
      rw [(hr' p hps hpT).2.2]; rfl).congr_limit fun s hs => by
        rw [hd s hs]
        ext w : 1
        simp).convergesAtEnd

/-- The field of scalars with a real limit in structures with a limit tends to that real. -/
theorem endLimit_scaleBy_real {f : ℝ × ℝ → ℂ} {A : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    {a : ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} {c : ℝ} {σ : ℤˣ}
    (hf : EndLimit f (fun _ => (c : ℂ)) σ) (hA : EndLimit A a σ) :
    EndLimit (fun p => scaleBy (conj (f p)) (A p))
      (fun _ => c • (1 : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ))) σ := by
  refine ((hf.prodMk hA).comp_contDiff
    (Φ := fun w : ℂ × ((Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) => scaleBy (conj w.1) w.2)
    (((Complex.reCLM.contDiff.comp (Complex.conjCLE.contDiff.comp contDiff_fst)).smul
      contDiff_const).add
      ((Complex.imCLM.contDiff.comp (Complex.conjCLE.contDiff.comp contDiff_fst)).smul
        contDiff_snd))).congr_limit fun s _ => ContinuousLinearMap.ext fun w => ?_
  simp [scaleBy]

variable {K K' : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X} {Tα Tβ Tγ : Set X} {x y v : X}
  {ψ : TriangleClass Tα Tβ Tγ x y v}

/-- Far out at the two ends of the strip a frame on the triangle is a frame. -/
theorem isFramedOn_endRegion (hr : IsFramedOn r triangleStrip) (σ : ℤˣ) :
    IsFramedOn r (endRegion σ 1) :=
  ⟨fun p hp => hr.1 p (endRegion_one_subset_triangleStrip σ hp),
    hr.2.mono (prod_mono (endRegion_one_subset_triangleStrip σ) Subset.rfl)⟩

/-- The end at the end `t → +∞` rotates to the end `t → -∞`. -/
theorem hasEnd_rotatedRep_left {v : X} (hfr : IsFramedOn r triangleStrip)
    (hpot : ContDiffOn ℝ ∞ r.potential triangleStrip) (hv : r.HasEnd v 1)
    (hAe : ∃ a, EndLimit (frameStructure r K) a 1) : (rotatedRep r K).HasEnd v (-1) := by
  obtain ⟨e, T, he, hΦ⟩ := FarFloer.Signs.exists_cornerCoord_left
  obtain ⟨a, ha⟩ := hAe
  have hv' : ∀ s ∈ Icc (0 : ℝ) 1, (((-1 : ℤˣ) : ℤ) : ℝ) * s + ((1 : ℝ), (0 : ℝ)).1 ∈
      Icc (0 : ℝ) 1 := fun s hs => by constructor <;> simp <;> linarith [hs.1, hs.2]
  have hΦ' : ∀ p ∈ strip, T ≤ (((-1 : ℤˣ) : ℤ) : ℝ) * p.2 →
      cornerCoord p = (((-1 : ℤˣ) : ℤ) : ℝ) • p + ((1 : ℝ), (0 : ℝ)) + e p ∧
        cornerCoord p ∈ strip := fun p hp ht => by
    obtain ⟨hpt, e'⟩ := hΦ p hp (by simpa using ht)
    exact ⟨by simpa using e', (mapsTo_cornerCoord hpt).1⟩
  refine hasEnd_comp_near (N := 1) (η := -1) (isFramedOn_endRegion hfr _)
    (hpot.mono (endRegion_one_subset_triangleStrip _)) (by simpa using hv) he hv' hΦ'
    ((endLimit_scaleBy_real (c := -1)
      (FarFloer.Signs.endLimit_cornerDeriv_left.congr_limit fun s _ => by simp)
      (ha.comp_near (η := -1) (σ := -1) he hv' hΦ')).congr_limit fun s _ => by simp)
    fun p _ _ => ⟨rfl, rfl, ?_⟩
  rw [ContinuousLinearMap.mul_def]
  unfold rotatedRep StripRep.potential
  rfl

/-- The end at the middle corner rotates to the end `t → +∞`. -/
theorem hasEnd_rotatedRep_right {y : X} (hcr : IsFramedOn (cornerRep r K) (endRegion (-1) 1))
    (hcB : ContDiffOn ℝ ∞ (cornerRep r K).potential (endRegion (-1) 1))
    (hy : (cornerRep r K).HasEnd y (-1))
    (hsq : ∀ p ∈ triangleStrip, frameStructure r K p * frameStructure r K p = -1)
    (hAc : ∃ a, EndLimit (frameStructure r K ∘ cornerPoint) a (-1)) :
    (rotatedRep r K).HasEnd y 1 := by
  obtain ⟨e, T, he, hΦ⟩ := FarFloer.Signs.exists_cornerCoord_right
  obtain ⟨a, ha⟩ := hAc
  set Φ : ℝ × ℝ → ℝ × ℝ := fun p => -p + ((1 : ℝ), -(Real.log 2 / π)) + e p
  have hv' : ∀ s ∈ Icc (0 : ℝ) 1, (((-1 : ℤˣ) : ℤ) : ℝ) * s +
      ((1 : ℝ), -(Real.log 2 / π)).1 ∈ Icc (0 : ℝ) 1 := fun s hs => by
    constructor <;> simp <;> linarith [hs.1, hs.2]
  have hΦ' : ∀ p ∈ strip, T ≤ (((1 : ℤˣ) : ℤ) : ℝ) * p.2 →
      Φ p = (((-1 : ℤˣ) : ℤ) : ℝ) • p + ((1 : ℝ), -(Real.log 2 / π)) + e p ∧
        Φ p ∈ strip := fun p hp ht => by
    obtain ⟨-, hs, -, -⟩ := hΦ p hp (by simpa using ht)
    exact ⟨by simp [Φ], hs⟩
  refine hasEnd_comp_near (r := cornerRep r K) (σ := 1) (η := -1) (N := 1) (T₀ := T)
    (by simpa using hcr) (by simpa using hcB) (by simpa using hy) he hv' hΦ'
    ((endLimit_scaleBy_real (c := -1)
      (FarFloer.Signs.endLimit_right_ratio.congr_limit fun s _ => by simp)
      (ha.comp_near (η := -1) (σ := 1) he hv' hΦ')).congr_limit fun s _ => by simp)
    fun p hp ht => ?_
  obtain ⟨hpt, -, hq, he'⟩ := hΦ p hp (by simpa using ht)
  refine ⟨congrArg r.map he', congrArg r.frame he', ?_⟩
  have hqt : cornerPoint (Φ p) ∈ triangleStrip := he' ▸ mapsTo_cornerCoord hpt
  show (scaleBy (conj (cornerDeriv 0 (equivRealProdCLM.symm p)))
      (frameStructure r K (cornerCoord p))).comp (r.potential (cornerCoord p)) =
    scaleBy _ (frameStructure r K (cornerPoint (Φ p))) *
      (scaleBy (conj (cornerDerivative (Φ p))) (frameStructure r K (cornerPoint (Φ p))) *
        r.potential (cornerPoint (Φ p)))
  rw [← mul_assoc, FarFloer.Signs.scaleBy_mul_scaleBy (hsq _ hqt), ← map_mul, he',
    (FarFloer.Signs.cornerDeriv_right hpt hq he').2]
  rfl

/-- The end at the end `t → -∞` rotates to the middle corner. -/
theorem hasEnd_rotatedRep_corner {x : X} (hfr : IsFramedOn r triangleStrip)
    (hpot : ContDiffOn ℝ ∞ r.potential triangleStrip) (hx : r.HasEnd x (-1))
    (hK : IsRotatedFamily K K')
    (hsq : ∀ p ∈ triangleStrip, frameStructure r K p * frameStructure r K p = -1)
    (hAe : ∃ a, EndLimit (frameStructure r K) a (-1)) :
    (cornerRep (rotatedRep r K) K').HasEnd x (-1) := by
  obtain ⟨e, T, he, hΦ⟩ := FarFloer.Signs.exists_cornerCoord_corner
  obtain ⟨a, ha⟩ := hAe
  have hv' : ∀ s ∈ Icc (0 : ℝ) 1, (((1 : ℤˣ) : ℤ) : ℝ) * s +
      ((0 : ℝ), Real.log 2 / π).1 ∈ Icc (0 : ℝ) 1 := fun s hs => by simpa using hs
  have hΦ' : ∀ q ∈ strip, max T 1 ≤ (((-1 : ℤˣ) : ℤ) : ℝ) * q.2 →
      (cornerCoord ∘ cornerPoint) q = (((1 : ℤˣ) : ℤ) : ℝ) • q + ((0 : ℝ), Real.log 2 / π) + e q ∧
        (cornerCoord ∘ cornerPoint) q ∈ strip := fun q hq ht => by
    obtain ⟨hpt, e'⟩ := hΦ q hq (le_trans (le_max_left T 1) (by simpa using ht))
    exact ⟨by simpa using e', (mapsTo_cornerCoord hpt).1⟩
  refine hasEnd_comp_near (N := 1) (σ := -1) (η := 1) (T₀ := max T 1) (isFramedOn_endRegion hfr _)
    (hpot.mono (endRegion_one_subset_triangleStrip _)) (by simpa using hx) he hv' hΦ'
    ((endLimit_scaleBy_real (c := 1)
      (FarFloer.Signs.endLimit_corner_ratio.congr_limit fun s _ => by simp)
      (ha.comp_near (η := 1) (σ := -1) he hv' hΦ')).congr_limit fun s _ => by simp)
    fun q hq ht => ?_
  have hq0 : q.2 < 0 := by
    simp at ht
    linarith [ht.2]
  have hpt := (hΦ q hq (le_trans (le_max_left T 1) (by simpa using ht))).1
  refine ⟨rfl, rfl, ?_⟩
  show (scaleBy (conj (cornerDerivative q))
      (frameStructure (rotatedRep r K) K' (cornerPoint q))).comp
    ((scaleBy (conj (cornerDeriv 0 (equivRealProdCLM.symm (cornerPoint q))))
        (frameStructure r K (cornerCoord (cornerPoint q)))).comp
      (r.potential (cornerCoord (cornerPoint q)))) =
    scaleBy _ (frameStructure r K (cornerCoord (cornerPoint q))) *
      r.potential (cornerCoord (cornerPoint q))
  rw [hK.frameStructure_eq r hpt, ← ContinuousLinearMap.comp_assoc,
    ← ContinuousLinearMap.mul_def, ← ContinuousLinearMap.mul_def,
    FarFloer.Signs.scaleBy_mul_scaleBy (hsq _ (mapsTo_cornerCoord hpt)), ← map_mul,
    mul_comm (cornerDerivative q), FarFloer.Signs.cornerDeriv_corner hq0]

/-- **The rotated representative lies over the rotated triangle.** -/
theorem isOverTriangle_rotatedRep (hr : IsOverTriangle r K ψ) (hK : IsRotatedFamily K K')
    (hA : ContDiffOn ℝ ∞ (frameStructure r K) triangleStrip)
    (hsq : ∀ p ∈ triangleStrip, frameStructure r K p * frameStructure r K p = -1)
    (hAe : ∀ σ : ℤˣ, ∃ a, EndLimit (frameStructure r K) a σ)
    (hAc : ∃ a, EndLimit (frameStructure r K ∘ cornerPoint) a (-1))
    (u' : C(Metric.closedBall (0 : ℂ) 1, X)) (hu' : IsWhitneyTriangle Tγ Tα Tβ v x y u')
    (hmap : ∀ p ∈ triangleStrip, diskExtension u' (stripPoint p) = r.map (cornerCoord p)) :
    IsOverTriangle (rotatedRep r K) K' (Quot.mk _ ⟨u', hu'⟩) := by
  have hfr := FarFloer.Signs.isFramedOn_triangle hr
  have hcr := FarFloer.Signs.isFramedOn_cornerRep hr
  have hcB : ContDiffOn ℝ ∞ (cornerRep r K).potential (endRegion (-1) 1) :=
    (FarFloer.Signs.contDiffOn_cornerRep_potential hr hA).mono fun p hp => by
      refine ⟨hp.1, ?_⟩
      have : (1 : ℝ) < (((-1 : ℤˣ) : ℤ) : ℝ) * p.2 := hp.2
      show (0 : ℝ) < _
      linarith
  obtain ⟨-, hinv, hsm, hpot, hedge, hx, hv, hy⟩ := hr
  refine ⟨⟨u', hu', rfl, fun p hp => (hmap p hp).symm⟩,
    fun p hp => hinv _ (mapsTo_cornerCoord hp), ?_, ?_, fun t => ?_,
    hasEnd_rotatedRep_left hfr hpot hv (hAe 1), hasEnd_rotatedRep_right hcr hcB hy hsq hAc,
    hasEnd_rotatedRep_corner hfr hpot hx hK hsq (hAe (-1))⟩
  · refine hsm.comp (f := fun a : (ℝ × ℝ) × (Fin d → ℂ) => (cornerCoord a.1, a.2))
      (((FloerAnalysis.contDiffOn_cornerCoord.comp contDiff_fst.contDiffOn fun a ha => ha.1).prodMk
        contDiff_snd.contDiffOn).contMDiffOn) fun a ha => ⟨mapsTo_cornerCoord ha.1, mem_univ _⟩
  · have hc := Complex.conjCLE.toContinuousLinearMap.contDiff.comp_contDiffOn
      FarFloer.Signs.contDiffOn_cornerDeriv
    exact (((Complex.reCLM.contDiff.comp_contDiffOn hc).smul contDiffOn_const).add
      ((Complex.imCLM.contDiff.comp_contDiffOn hc).smul
        (hA.comp FloerAnalysis.contDiffOn_cornerCoord mapsTo_cornerCoord))).clm_comp
      (hpot.comp FloerAnalysis.contDiffOn_cornerCoord mapsTo_cornerCoord)
  · have key : ∀ {p : ℝ × ℝ} {c : ℝ}, (cornerCoord p).1 = c →
        cornerCoord p = (c, (cornerCoord p).2) := fun h => Prod.ext h rfl
    refine ⟨?_, fun ht => ?_, fun ht => ?_⟩
    · obtain ⟨h0, h1⟩ := FloerAnalysis.cornerCoord_right t
      show r.frame (cornerCoord (1, t)) '' _ = tangentVectors Tγ (r.map (cornerCoord (1, t)))
      rw [key h0]
      exact (hedge _).2.2 h1
    · show r.frame (cornerCoord (0, t)) '' _ = tangentVectors Tα (r.map (cornerCoord (0, t)))
      rw [key (FloerAnalysis.cornerCoord_fst_lower ht)]
      exact (hedge _).1
    · obtain ⟨h0, h1⟩ := FloerAnalysis.cornerCoord_upper ht
      show r.frame (cornerCoord (0, t)) '' _ = tangentVectors Tβ (r.map (cornerCoord (0, t)))
      rw [key h0]
      exact (hedge _).2.1 h1

/-- A combination of two representatives with one map and frame keeps an end. -/
theorem hasEnd_segment {σ : ℤˣ} {N : ℝ} (hr : IsFramedOn r (endRegion σ N))
    (hr' : IsFramedOn r' (endRegion σ N)) (hB : ContDiffOn ℝ ∞ r.potential (endRegion σ N))
    (hB' : ContDiffOn ℝ ∞ r'.potential (endRegion σ N)) (he : r.HasEnd z σ)
    (he' : r'.HasEnd z σ) (hm : r'.map = r.map) (hf : r'.frame = r.frame) (u : ℝ) {T : ℝ}
    {q : StripRep d X} (hqm : q.map = r.map) (hqf : q.frame = r.frame)
    (hqp : ∀ p ∈ strip, T ≤ ((σ : ℤ) : ℝ) * p.2 →
      q.potential p = (1 - u) • r.potential p + u • r'.potential p) :
    q.HasEnd z σ := by
  obtain ⟨l, l', R, hll, hl, hR, hlm, hlf, hlp⟩ := exists_endLimits_of_hasEnd hr hB he
  obtain ⟨m, m', -, hmm, -, -, -, hmf, hmp⟩ := exists_endLimits_of_hasEnd hr' hB' he'
  have hfc : ∀ {s t : StripRep d X}, s.map = t.map → s.frame = t.frame →
      s.frameInChart z = t.frameInChart z := fun h₁ h₂ => funext fun p => by
    rw [FloerAnalysis.Orientation.frameInChart_eq, FloerAnalysis.Orientation.frameInChart_eq,
      h₁, h₂]
  have heq : EqOn m l (Icc 0 1) := fun s hs => by
    rw [hfc hm hf] at hmf
    refine sub_eq_zero.1 (norm_le_zero_iff.1 ((hmf.sub hlf).norm_limit_le (fun p _ => ?_) hs))
    rw [sub_self, norm_zero]
  have hinv : ∀ s ∈ Icc (0 : ℝ) 1, m' s = l' s := fun s hs => by
    have h1 : m' s * l s = 1 := heq hs ▸ (hmm s hs).2
    have h2 : l s * l' s = 1 := (hll s hs).1
    rw [← mul_one (m' s), ← h2, ← mul_assoc, h1, one_mul]
  refine ⟨l, l', hll, hl, ⟨R, fun p hp ht => hqm ▸ hR p hp ht⟩, ?_, ?_, ?_⟩
  · rw [hqm]; exact hlm.convergesAtEnd
  · rw [hfc hqm hqf]; exact hlf.convergesAtEnd
  · refine (((hlp.combination hmp (1 - u) u).congr (T₀ := T) hqp).congr_limit
      fun s hs => ?_).convergesAtEnd
    rw [derivWithin_congr heq (heq hs), hinv s hs, ← add_smul, sub_add_cancel, one_smul]

/-- **Segments of potentials** of representatives over one class with one map and frame stay over
it. -/
theorem isOverTriangle_segment (hr : IsOverTriangle r K ψ) (hr' : IsOverTriangle r' K ψ)
    (hA : ContDiffOn ℝ ∞ (frameStructure r K) triangleStrip) (hm : r'.map = r.map)
    (hf : r'.frame = r.frame) (hcf : r'.coframe = r.coframe) (u : ℝ) :
    IsOverTriangle ((r.map, r.frame, r.coframe, fun p =>
      (1 - u) • r.potential p + u • r'.potential p) : StripRep d X) K ψ := by
  have hfs : frameStructure r' K = frameStructure r K :=
    frameStructure_eq_of_frames hm hf hcf K
  have hA' : ContDiffOn ℝ ∞ (frameStructure r' K) triangleStrip := hfs ▸ hA
  have hfrσ : ∀ {r₀ : StripRep d X}, IsOverTriangle r₀ K ψ → ∀ σ : ℤˣ,
      IsFramedOn r₀ (endRegion σ 1) ∧ ContDiffOn ℝ ∞ r₀.potential (endRegion σ 1) :=
    fun {r₀} h σ => by
    have hsub := endRegion_one_subset_triangleStrip σ
    exact ⟨⟨fun p hp => h.2.1 p (hsub hp), h.2.2.1.mono (prod_mono hsub Subset.rfl)⟩,
      h.2.2.2.1.mono hsub⟩
  have hcB : ∀ {r₀ : StripRep d X}, IsOverTriangle r₀ K ψ →
      ContDiffOn ℝ ∞ (frameStructure r₀ K) triangleStrip →
      ContDiffOn ℝ ∞ (cornerRep r₀ K).potential (endRegion (-1) 1) := fun {r₀} h hA₀ =>
    (FarFloer.Signs.contDiffOn_cornerRep_potential h hA₀).mono fun p hp => by
      refine ⟨hp.1, ?_⟩
      have : (1 : ℝ) < (((-1 : ℤˣ) : ℤ) : ℝ) * p.2 := hp.2
      show (0 : ℝ) < _
      linarith
  refine ⟨hr.1, hr.2.1, hr.2.2.1,
    (hr.2.2.2.1.const_smul (1 - u)).add (hr'.2.2.2.1.const_smul u), hr.2.2.2.2.1,
    hasEnd_segment (T := 0) (hfrσ hr _).1 (hfrσ hr' _).1 (hfrσ hr _).2 (hfrσ hr' _).2
      hr.2.2.2.2.2.1 hr'.2.2.2.2.2.1 hm hf u rfl rfl fun _ _ _ => rfl,
    hasEnd_segment (T := 0) (hfrσ hr _).1 (hfrσ hr' _).1 (hfrσ hr _).2 (hfrσ hr' _).2
      hr.2.2.2.2.2.2.1 hr'.2.2.2.2.2.2.1 hm hf u rfl rfl fun _ _ _ => rfl,
    hasEnd_segment (r := cornerRep r K) (r' := cornerRep r' K) (T := 0)
      (FarFloer.Signs.isFramedOn_cornerRep hr) (FarFloer.Signs.isFramedOn_cornerRep hr')
      (hcB hr hA) (hcB hr' hA') hr.2.2.2.2.2.2.2 hr'.2.2.2.2.2.2.2
      ((stripRep_map_mk _ _ _ _).trans
        ((congrArg (· ∘ cornerPoint) hm).trans (stripRep_map_mk _ _ _ _).symm))
      ((stripRep_frame_mk _ _ _ _).trans
        ((congrArg (· ∘ cornerPoint) hf).trans (stripRep_frame_mk _ _ _ _).symm)) u
      ((stripRep_map_mk _ _ _ _).trans ((congrArg (· ∘ cornerPoint) (stripRep_map_mk _ _ _ _)).trans
        (stripRep_map_mk _ _ _ _).symm))
      ((stripRep_frame_mk _ _ _ _).trans
        ((congrArg (· ∘ cornerPoint) (stripRep_frame_mk _ _ _ _)).trans
          (stripRep_frame_mk _ _ _ _).symm)) fun q _ _ => ?_⟩
  show (scaleBy _ (frameStructure r K (cornerPoint q))).comp _ =
    (1 - u) • (scaleBy _ (frameStructure r K (cornerPoint q))).comp (r.potential (cornerPoint q)) +
      u • (scaleBy _ (frameStructure r' K (cornerPoint q))).comp (r'.potential (cornerPoint q))
  rw [hfs]
  show ContinuousLinearMap.comp _ ((1 - u) • _ + u • _) = _
  rw [ContinuousLinearMap.comp_add, ContinuousLinearMap.comp_smul, ContinuousLinearMap.comp_smul]

end FloerTheory.RectangleSigns

end
