/-
The two descriptions of the Euler measure of a triply periodic domain.
-/
import Canon.Lemmas.FloerAnalysis.HS.PairData
import Canon.Lemmas.NegativeDefiniteFilling.SpinC.SectionShift
import Canon.Lemmas.NegativeDefiniteFilling.SpinC.TransverseTriple
import Canon.Lemmas.FurtherNotions.TriangleChern.EulerNumberTriple
import Canon.Lemmas.FurtherNotions.TriangleChern.EulerRegions

/-!
# The Euler measure by regions and by representatives

The Euler measure of a triply periodic domain is the relative Euler number of any surface that
represents the domain.  It is also the sum over the regions of the coefficients times the Euler
characteristic less a quarter of the number of corners.

## Main results

* `FurtherNotions.TriangleChern.IsRepresentative.isEulerNumber_iff_tripleEulerMeasure`: the two
  Euler measures agree.
* `FurtherNotions.TriangleChern.IsRepresentative.existsUnique_isEulerNumber`: every representative has
  exactly one relative Euler number.
-/

noncomputable section

namespace FurtherNotions.TriangleChern

open Set HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis FloerAnalysis.IND
  FloerAnalysis.TransverseField FloerTheory.NegativeDefinite
open scoped Manifold ContDiff Real

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {d : ℕ}
  {a b c : Fin d → Circle → S} {z : S} {P : S → ℤ} {T : Type*} [TopologicalSpace T]
  [ChartedSpace ℂ T] [RiemannSurface T] {m : ℕ} {F : Set T} {e : Fin m → Circle → T} {Φ : T → S}

/-- A smoothly embedded circle is continuously differentiable. -/
private theorem contMDiff_of_embedded {γ : Circle → S}
    (h : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ γ) : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) 1 γ := by
  have hS : IsManifold 𝓘(ℝ, ℂ) ∞ S := by
    first
    | infer_instance
    | exact isManifold_of_contDiffOn _ _ _ fun e e' he he' =>
        ((mem_groupoid_of_pregroupoid.1
          ((contDiffGroupoid ω 𝓘(ℂ, ℂ)).compatible he he')).1.restrict_scalars ℝ).of_le le_top
  have hγ : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ γ := by
    first
    | exact h.contMDiff
    | exact h.isImmersion.contMDiff
  exact hγ.of_le (by simp)

/-- An embedded circle keeps the velocity of a regular path in the circle from zero. -/
private theorem deriv_chart_ne_zero {γ : Circle → S}
    (h : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ γ) {c : ℝ → Circle}
    (hc : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 1) c 0) {v : ℂ}
    (hv : HasDerivAt (fun θ : ℝ => (c θ : ℂ)) v 0) (hv0 : v ≠ 0) :
    deriv (fun θ : ℝ => chartAt ℂ (γ (c 0)) (γ (c θ))) 0 ≠ 0 := by
  have hfact : Fact (Module.finrank ℝ ℂ = 1 + 1) := ⟨Complex.finrank_real_complex⟩
  have hγ : MDifferentiableAt (𝓡 1) 𝓘(ℝ, ℂ) γ (c 0) :=
    (contMDiff_of_embedded h).contMDiffAt.mdifferentiableAt (by simp)
  have hinj : Function.Injective (mfderiv (𝓡 1) 𝓘(ℝ, ℂ) γ (c 0)) := by
    first
    | exact (h.isImmersion.isImmersionAt (c 0)).injective_mfderiv
    | exact (h.isImmersion.isImmersionAt (c 0)).injective_mfderiv (by simp)
    | simpa using (h.isImmersion.isImmersionAt (c 0)).injective_mfderiv
  have hcoe : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) 1 (fun x : Circle => (x : ℂ)) := contMDiff_coe_sphere
  obtain ⟨C, hC⟩ : ∃ C : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1),
      HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡 1) c 0 C :=
    ⟨mfderiv 𝓘(ℝ, ℝ) (𝓡 1) c 0, hc.hasMFDerivAt⟩
  obtain ⟨G, hG, hGi⟩ : ∃ G : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℂ,
      HasMFDerivAt (𝓡 1) 𝓘(ℝ, ℂ) γ (c 0) G ∧ Function.Injective G :=
    ⟨mfderiv (𝓡 1) 𝓘(ℝ, ℂ) γ (c 0), hγ.hasMFDerivAt, hinj⟩
  obtain ⟨E, hE⟩ : ∃ E : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℂ,
      HasMFDerivAt (𝓡 1) 𝓘(ℝ, ℂ) (fun x : Circle => (x : ℂ)) (c 0) E :=
    ⟨mfderiv (𝓡 1) 𝓘(ℝ, ℂ) (fun x : Circle => (x : ℂ)) (c 0),
      (hcoe.contMDiffAt.mdifferentiableAt (by simp)).hasMFDerivAt⟩
  have hGC : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) (γ ∘ c) 0 (G.comp C) := HasMFDerivAt.comp 0 hG hC
  have hEC : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ((fun x : Circle => (x : ℂ)) ∘ c) 0 (E.comp C) :=
    HasMFDerivAt.comp 0 hE hC
  have h2 : HasFDerivWithinAt (fun θ : ℝ => chartAt ℂ (γ (c 0)) (γ (c θ))) (G.comp C)
      (range 𝓘(ℝ, ℝ)) 0 := hGC.2
  have h3 : HasFDerivAt (fun θ : ℝ => (c θ : ℂ)) (E.comp C) 0 :=
    hasMFDerivAt_iff_hasFDerivAt.1 hEC
  intro h0
  have h1 : G (C 1) = 0 := (h2.hasFDerivAt (by simp)).hasDerivAt.deriv.symm.trans h0
  have hC1 : C 1 = 0 := hGi (h1.trans (map_zero G).symm)
  have h4 : v = E (C 1) := hv.unique h3.hasDerivAt
  exact hv0 (by rw [h4, hC1, map_zero])

/-- A smoothly embedded circle has no zero of its velocity. -/
private theorem velocity_ne_zero_of_embedded {γ : Circle → S}
    (h : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ γ) (s : Circle) : velocity γ s ≠ 0 := by
  have hc : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 1) (fun θ : ℝ => s * Circle.exp θ) 0 := by
    have e : (fun θ : ℝ => s * Circle.exp θ) =
        fun θ : ℝ => Circle.exp (Complex.arg (s : ℂ) + θ) := by
      funext θ
      rw [Circle.exp_add, Circle.exp_arg]
    have hl : ContDiff ℝ 1 (fun θ : ℝ => Complex.arg (s : ℂ) + θ) := by fun_prop
    have hs : ContMDiff 𝓘(ℝ, ℝ) (𝓡 1) 1 (fun θ : ℝ => Circle.exp (Complex.arg (s : ℂ) + θ)) :=
      contMDiff_circleExp.comp hl.contMDiff
    rw [e]
    exact hs.contMDiffAt.mdifferentiableAt (by simp)
  have hv : HasDerivAt (fun θ : ℝ => ((s * Circle.exp θ : Circle) : ℂ)) (s * Complex.I) 0 := by
    have H := (((hasDerivAt_id (0 : ℝ)).ofReal_comp.mul_const Complex.I).cexp).const_mul (s : ℂ)
    exact (H.congr_deriv (by simp)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun θ => by simp)
  have key := deriv_chart_ne_zero h hc hv (mul_ne_zero (Circle.coe_ne_zero s) Complex.I_ne_zero)
  simpa [velocity] using key

/-- Disjoint smoothly embedded circles are a curve family. -/
private theorem isCurveFamily_of_embedded {γ : Fin d → Circle → S}
    (h : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (γ i))
    (hd : Pairwise (Function.onFun Disjoint (range ∘ γ))) : IsCurveFamily γ :=
  ⟨fun k => (h k).isEmbedding.injective, hd,
    fun k => (contMDiff_of_embedded (h k)).comp contMDiff_circleExp,
    fun k s => velocity_ne_zero_of_embedded (h k) s⟩

/-- The families of a transverse pair cross. -/
private theorem crosses_of_isTransversePair {a b : Fin d → Circle → S}
    (h : IsTransversePair a b) : Crosses a b := by
  first
  | exact IsTransversePair.crosses h
  | exact fun i j s t e => h i j s t e
  | exact fun i j s t e h0 => h i j s t e (by simp [crossingSign, h0])
  | exact fun i j s t e h0 => h i j s t e (by simp_all [crossingSign, velocity])
  | (intro i j s t e
     have h1 := h i j s t e
     simpa [crossingSign] using h1)
  | (intro i j s t e
     have h1 := h i j s t e
     simpa [crossingSign, velocity, e] using h1)
  | (unfold Crosses
     unfold IsTransversePair crossingSign at h)

/-- A field that points to the left of all circles of a pointed triple. -/
theorem exists_pointsTo_left (h : IsPointedTriple a b c z) :
    ∃ V : S → ℂ, IsContinuousField V ∧ PointsTo a (fun _ => 1) V ∧ PointsTo b (fun _ => 1) V ∧
      PointsTo c (fun _ => 1) V := by
  have hcompact : CompactSpace S := h.1.compactSpace
  exact exists_transverse_triple (isCurveFamily_of_embedded h.2.1.1 h.2.1.2.1)
    (isCurveFamily_of_embedded h.2.2.1.1 h.2.2.1.2.1)
    (isCurveFamily_of_embedded h.2.2.2.1.1 h.2.2.2.1.2.1)
    (crosses_of_isTransversePair h.2.2.2.2.1) (crosses_of_isTransversePair h.2.2.2.2.2.2.1)
    (crosses_of_isTransversePair h.2.2.2.2.2.1)
    (fun i j k r s t e e' => (Set.ext_iff.1 h.2.2.2.2.2.2.2 (b j s)).1
      ⟨⟨mem_iUnion.2 ⟨i, r, e⟩, mem_iUnion.2 ⟨j, s, rfl⟩⟩, mem_iUnion.2 ⟨k, t, e'.symm⟩⟩)
    (fun _ => one_ne_zero) (fun _ => one_ne_zero) fun _ => one_ne_zero

/-- **The two Euler measures agree.**  The relative Euler number of a surface that represents a
triply periodic domain is the Euler measure by regions. -/
theorem IsRepresentative.isEulerNumber_iff_tripleEulerMeasure (h : IsPointedTriple a b c z)
    (hP : IsTriplyPeriodicDomain a b c z P) (hR : IsRepresentative a b c P F e Φ) {n : ℤ} :
    IsEulerNumber F e Φ n ↔ tripleEulerMeasure (range ∘ a) (range ∘ b) (range ∘ c) P = n := by
  classical
  obtain ⟨ja, jb, jc, hP⟩ := hP
  have hcompact : CompactSpace S := h.1.compactSpace
  have hconn : ConnectedSpace S := h.1.connectedSpace
  have ha : IsCurveFamily a := isCurveFamily_of_embedded h.2.1.1 h.2.1.2.1
  have hb : IsCurveFamily b := isCurveFamily_of_embedded h.2.2.1.1 h.2.2.1.2.1
  have hc : IsCurveFamily c := isCurveFamily_of_embedded h.2.2.2.1.1 h.2.2.2.1.2.1
  obtain ⟨V, hV, hPa, hPb, hPc⟩ := exists_pointsTo_left h
  have hCd : Dense (offTriple a b c) := by
    rw [offTriple, compl_union, compl_union]
    exact ((dense_compl_iUnion_range ha).inter_of_isOpen_left (dense_compl_iUnion_range hb)
      (isOpen_offFamily ha)).inter_of_isOpen_right (dense_compl_iUnion_range hc)
        (isOpen_offFamily hc)
  obtain ⟨σ, Z, sgn, hσ, hzero, hsgn, hZC, -⟩ :=
    exists_quarticSection_off (C := (offTriple a b c)ᶜ) (by rwa [compl_compl])
  have hZoff : ∀ q ∈ Z, q ∈ offTriple a b c := fun q hq => not_notMem.1 (hZC q hq)
  rw [hR.isEulerNumber_iff ha hb hc (crosses_of_isTransversePair h.2.2.2.2.1)
    (crosses_of_isTransversePair h.2.2.2.2.2.1) (crosses_of_isTransversePair h.2.2.2.2.2.2.1)
    hV hPa hPb hPc hσ hzero hsgn hZoff hP,
    eulerValue_eq_tripleEulerMeasure h hV hPa hPb hPc hσ hzero hsgn hZoff hP,
    mul_left_inj' Complex.two_pi_I_ne_zero]
  push_cast
  rw [mul_right_inj' (show (4 : ℂ) ≠ 0 by norm_num)]
  norm_cast

/-- **The Euler measure of a representative exists** and is unique. -/
theorem IsRepresentative.existsUnique_isEulerNumber (h : IsPointedTriple a b c z)
    (hP : IsTriplyPeriodicDomain a b c z P) (hR : IsRepresentative a b c P F e Φ) :
    ∃! n, IsEulerNumber F e Φ n := by
  have hcompact : CompactSpace S := h.1.compactSpace
  obtain ⟨V, hV, hPa, hPb, hPc⟩ := exists_pointsTo_left h
  obtain ⟨n, hn⟩ := hR.exists_isEulerNumber (isCurveFamily_of_embedded h.2.1.1 h.2.1.2.1)
    (isCurveFamily_of_embedded h.2.2.1.1 h.2.2.1.2.1)
    (isCurveFamily_of_embedded h.2.2.2.1.1 h.2.2.2.1.2.1) hV hPa hPb hPc
  refine ⟨n, hn, fun k hk => ?_⟩
  have h1 := (hR.isEulerNumber_iff_tripleEulerMeasure h hP).1 hk
  rw [(hR.isEulerNumber_iff_tripleEulerMeasure h hP).1 hn] at h1
  exact_mod_cast h1.symm

end FurtherNotions.TriangleChern
