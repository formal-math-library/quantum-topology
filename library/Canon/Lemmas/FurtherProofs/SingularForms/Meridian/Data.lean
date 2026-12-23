/-
A cylinder function without flat critical connections.
-/
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.Manifold.Orientation.OpensMap
import Canon.Lemmas.FurtherProofs.PropertyP.Loops.Cylinder
import Canon.Lemmas.FurtherProofs.SingularForms.FlatSections
import Canon.Lemmas.FurtherProofs.SingularForms.Meridian.Circles
import Canon.Lemmas.FurtherProofs.SingularForms.Meridian.Direction
import Canon.Lemmas.FurtherProofs.SingularForms.PartCylinders

/-!
# A cylinder function without flat critical connections

The average of the real part of the holonomy round a meridian of a link has no flat singular
connections as critical points: their holonomies round the meridians are imaginary, and change in
some direction.

## Main results

* `FurtherProofs.Orbifold.IsSphere.exists_lift_part`: solid tori in the trivial part.
* `FurtherProofs.Orbifold.IsSphere.exists_meridianData`: the cylinder function.
-/

open scoped Manifold ContDiff Quaternion Topology
open Metric Set TopologicalSpace SingularInstanton
open InstantonFloer.Closed (CylinderData OrientedFrame)
open FurtherProofs.InstantonKnot FurtherProofs.PropertyP

noncomputable section

namespace FurtherProofs.Orbifold.IsSphere

open OrbifoldSpace RegularPart

variable {X : Type} [TopologicalSpace X] [OrbifoldSpace (𝓡 3) X]
  {T : MetricFrame (𝓡 3) X 3} {F : QuaternionBundle T} {V : Set ℍ[ℝ]} {r : X → ℍ[ℝ]} {G R : Gram}
  {A₀ : Form} {U : Opens (RegularPart (𝓡 3) X)}

/-- **Solid tori** in the sphere lift to the trivial part. -/
theorem exists_lift_part (h : IsSphere V G A₀ R F r)
    (hr : ∀ y : Cover (𝓡 3) X, r (proj y) ∈ V → y ∈ regular) (hU : ∀ x, x ∈ U ↔ r x.1 ∈ V)
    {Q : ℝ × EuclideanSpace ℝ (Fin 2) → ℍ[ℝ]} (hQ : ContDiff ℝ ∞ Q) (hQV : ∀ z, Q z ∈ V)
    (hQi : ∀ z, Function.Injective (fderiv ℝ Q z)) :
    ∃ c : ℝ × EuclideanSpace ℝ (Fin 2) → U,
      IsLocalDiffeomorph 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 2)) (𝓡 3) ∞ c ∧
        ∀ z, r (c z).1.1 = Q z := by
  obtain ⟨c, hc, hcQ⟩ := h.isReading_onRegular.exists_lift
    (fun x _ y _ hxy => Subtype.ext (h.injective hxy)) (fun x hx => by
      obtain ⟨y, rfl⟩ := h.subset_range hx
      exact ⟨⟨y, hr _ (by rwa [proj_lift])⟩, rfl⟩) hQ hQV
  have hcU (z : ℝ × EuclideanSpace ℝ (Fin 2)) : c z ∈ U :=
    (hU _).2 ((congrArg (· ∈ V) (hcQ z)).mpr (hQV z))
  have hc' : ContMDiff 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 2)) (𝓡 3) ∞ fun z => (⟨c z, hcU z⟩ : U) :=
    Manifold.contMDiff_opens_iff.2 hc
  refine ⟨fun z => ⟨c z, hcU z⟩, fun z => ?_, hcQ⟩
  refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
    BoundarylessManifold.isInteriorPoint (.of_forall fun y => hc' y) ?_
  have h1 := mfderiv_comp z ((h.isReading_onRegular.contMDiff.comp
    contMDiff_subtype_val).mdifferentiableAt (x := (⟨c z, hcU z⟩ : U)) (by simp))
      (hc'.mdifferentiableAt (x := z) (by simp))
  have h2 : (((r ∘ val) ∘ Subtype.val) ∘ fun z => (⟨c z, hcU z⟩ : U)) = Q := funext hcQ
  rw [h2, mfderiv_eq_fderiv] at h1
  have h3 : Function.Injective (mfderiv 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 2)) (𝓡 3)
      (fun z => (⟨c z, hcU z⟩ : U)) z) := by
    refine Function.Injective.of_comp (f := mfderiv (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ((r ∘ val) ∘ Subtype.val)
      (⟨c z, hcU z⟩ : U)) ?_
    have h4 := hQi z
    rw [h1] at h4
    exact h4
  exact ⟨h3, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (K := ℝ)
    (V := ℝ × EuclideanSpace ℝ (Fin 2)) (V₂ := EuclideanSpace ℝ (Fin 3)) (by simp)).1 h3⟩

/-- **A cylinder function without flat critical connections**: the average of the real part of the
holonomy round a meridian of the link. -/
theorem exists_meridianData [CompactSpace (Cover (𝓡 3) X)]
    [MeasurableSpace X] [BorelSpace X] {n : ℕ}
    {Γ : ArcLink (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    {o : Manifold.Orientation (𝓡 3) U} {e : OrientedFrame o}
    (h : IsSphere Γ.complement G A₀ R F r) (hG : IsOrbifoldMetric Γ G) (hA : IsSingularModel Γ A₀)
    (hr : ∀ y : Cover (𝓡 3) X, r (proj y) ∈ Γ.complement → y ∈ regular)
    (hU : ∀ x, x ∈ U ↔ r x.1 ∈ Γ.complement)
    (he : F.IsPart e fun i x => ∑ a, R (r x.1.1) i a • A₀ a (r x.1.1)) :
    ∃ D : CylinderData U,
      (∀ a, (0 : SliceTerm F).IsCritical a → ∃ b, F.IsConnection b ∧
        deriv (fun s : ℝ => D.eval e ((fun i x => ∑ a, R (r x.1.1) i a • A₀ a (r x.1.1)) +
          onPart U a + s • onPart U b)) 0 ≠ 0) ∧
      ∃ V : Set X, IsOpen V ∧ V.Nonempty ∧ ∀ j τ y, ‖y‖ ≤ 1 → (D.q j τ y).1.1 ∉ V := by
  obtain ⟨ζ, hζ, C, hC⟩ := exists_norm_mul_gram_le hG
  obtain ⟨η, O, S, t, ε, hε, hS, hol⟩ := exists_isMeridianChart hζ
  obtain ⟨P, hP, ⟨L, hLW, hL, hPL⟩, hQ, hQi⟩ := hS.exists_circles hζ hε
  set Q : ℝ × EuclideanSpace ℝ (Fin 2) → ℍ[ℝ] := fun z => polarMap S (P z.2 + (0, z.1 * Complex.I))
    with hQdef
  obtain ⟨c, hc, hcQ⟩ := h.exists_lift_part hr hU hQ
    (fun z => hS.mapsTo_polarMap hε (IsMeridianChart.line_mem (hP z.2) z.1)) hQi
  have hper (y : EuclideanSpace ℝ (Fin 2)) :
      Function.Periodic (fun τ => c (τ, y)) (2 * Real.pi) := fun τ => by
    refine Subtype.ext (Subtype.ext (h.injective ((hcQ _).trans (Eq.trans ?_ (hcQ _).symm))))
    refine Eq.trans (congrArg (polarMap S) ?_)
      (polarMap_add_polarPeriod S (P y + (0, τ * Complex.I)))
    simp [polarPeriod, add_mul, add_assoc]
  let χ : ContDiffBump (0 : EuclideanSpace ℝ (Fin 2)) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
  have hμ : IsDiscDensity (χ.normed MeasureTheory.volume) := ⟨χ.contDiff_normed, χ.nonneg_normed,
    ⟨1 / 2, by norm_num, fun y hy => Function.notMem_support.1 fun hy' => by
      rw [χ.support_normed_eq] at hy'
      exact hy.not_gt (mem_ball_zero_iff.1 hy')⟩, χ.integral_normed⟩
  set D := loopDatum (c := fun τ y => c (τ, y)) hc hper hμ
  refine ⟨D, fun a ha => ?_, ?_⟩
  · set B := A₀ + ofForm Γ.complement R r a with hBdef
    have hB : B ∈ configurationSpace Γ.complement G A₀ := h.add_ofForm_mem ha.1
    have hBa : toForm Γ.complement R r F (B - A₀) = a := by
      rw [hBdef, add_sub_cancel_left, h.toForm_ofForm ha.1]
    have hflat := (h.isCritical_toForm_iff (h.isTermOf (f := fun _ => 0) fun B _ => rfl) hB).1
      (by rwa [hBa])
    obtain ⟨b, hb1, hb2, ⟨K, hK, hKc, hK0⟩, hb3⟩ := hS.exists_re_holonomyAround_eq_sin hζ hε hA
      (hol A₀ hA) hC (fun x hx => GaugeAnalysis.InstantonChain.posDef_of_isOrbifoldMetric hG hx) hB
        (fun j x hx => by
          simpa [variation_const h.isReading.isOpen h.eq_inter] using hflat j x hx) hL hLW
    refine ⟨readForm R r b, ⟨h.isSmooth_readForm (fun a => (hb1 a).mono_sphere fun x hx =>
      mem_sphere_zero_iff_norm.2 hx.1) hK hKc hK0, fun x i => by
        simp [readForm, Fin.sum_univ_three, hb2]⟩, ?_⟩
    have key (s : ℝ) : D.eval e ((fun i x => ∑ a, R (r x.1.1) i a • A₀ a (r x.1.1)) +
        onPart U a + s • onPart U (readForm R r b)) = Real.sin (2 * Real.pi * s) := by
      have h1 : onPart U a + s • onPart U (readForm R r b) =
          onPart U (toForm Γ.complement R r F (B + s • b - A₀)) := by
        funext i x
        have hx := (hU x.1).1 x.2
        have h2 := congrArg (fun w => w i) ((congrFun hBa x.1.1).symm.trans (toForm_apply _ hx))
        refine (congrArg (· + s • readForm R r b x.1.1 i) h2).trans
          (Eq.trans ?_ (congrArg (fun w => w i) (toForm_apply (F := F) _ hx)).symm)
        simp only [readForm, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, Fin.sum_univ_three]
        module
      rw [add_assoc, h1, h.eval_eq_cylinderFunctional hU he]
      have h2 (y : EuclideanSpace ℝ (Fin 2)) : (holonomyAround (B + s • b) fun τ =>
          r (c (τ, y)).1.1).re = Real.sin (2 * Real.pi * s) := by
        simp only [hcQ]
        exact hb3 s (P y) (hP y) (hPL y)
      refine (MeasureTheory.integral_congr_ae (.of_forall fun y =>
        congrArg (· * D.μ y) (h2 y))).trans ?_
      rw [MeasureTheory.integral_const_mul, D.integral_μ, mul_one]
    simp only [key]
    have h1 : HasDerivAt (fun s : ℝ => Real.sin (2 * Real.pi * s)) (2 * Real.pi) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (2 * Real.pi)).sin
    rw [h1.deriv]
    positivity
  · have h1 : ∀ᶠ z in 𝓝 (0 : ℂ), (t, z) ∈ ball (t, (0 : ℂ)) ε ∩ Lᶜ :=
      (Continuous.prodMk_right t).continuousAt.eventually ((isOpen_ball.inter
        hL.isClosed.isOpen_compl).mem_nhds ⟨mem_ball_self hε, fun h => (hLW h).2 rfl⟩)
    obtain ⟨z, ⟨hz, hzL⟩, hz0⟩ :=
      ((h1.filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := {0}ᶜ))).exists
    obtain ⟨x, hx⟩ := h.subset_range (hS.mem_complement hz hz0)
    refine ⟨r ⁻¹' (S '' L)ᶜ, (hL.image_of_continuousOn (hS.contDiffOn.continuousOn.mono fun q hq =>
      (hLW hq).1)).isClosed.isOpen_compl.preimage h.continuous, ⟨x, ?_⟩,
        fun j τ y _ h1 => h1 ⟨_, hPL y τ, ?_⟩⟩
    · rintro ⟨q, hq, hqx⟩
      rw [hx] at hqx
      refine hzL ?_
      rwa [← hS.apply_eq hz, ← hqx, hS.apply_eq (hLW hq).1]
    · refine Eq.trans ?_ (hcQ (τ, y)).symm
      simp [hQdef, polarMap]

end FurtherProofs.Orbifold.IsSphere
