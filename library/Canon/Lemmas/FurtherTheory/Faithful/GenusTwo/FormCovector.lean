/-
The covector of a connection form on a manifold.
-/
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.ContactCovector
import Canon.Lemmas.FurtherTheory.Faithful.Lifts.PullForm
import Canon.Lemmas.Disproofs.HitchinConnection.Slice

/-!
# The covector of a connection form on a manifold

For a map `f` of the circle bundle to a complex vector space that gives coordinates of the cone, the
connection form is given by a covector with values in the dual space, which depends smoothly on the
point and on parameters.

## Main definitions and results

* `FurtherTheory.Faithful.IsContactFrameAt`
* `FurtherTheory.Faithful.formCovector`
* `FurtherTheory.Faithful.contDiffOn_formCovector`
-/

open Set Filter Topology Module Matrix QuantumRep.SUn Disproofs
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheory.Faithful

variable {F P : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace P]
  [ChartedSpace F P] {m : ℕ}

/-- The map `f` is a coordinate system of the cone at `p` for the connection form `θ`. -/
def IsContactFrameAt (θ : Π p : P, TangentSpace 𝓘(ℝ, F) p →L[ℝ] ℝ) (f : P → Fin m → ℂ)
    (p : P) : Prop :=
  IsContactFrame (f p) (rawDeriv 𝓘(ℝ, F) 𝓘(ℝ, Fin m → ℂ) f p) (θ p)

/-- The covector of the connection form `θ` in the coordinates `f`. -/
def formCovector (θ : Π p : P, TangentSpace 𝓘(ℝ, F) p →L[ℝ] ℝ) (f : P → Fin m → ℂ) (p : P) :
    Fin m → ℂ :=
  contactCovector (f p) (rawDeriv 𝓘(ℝ, F) 𝓘(ℝ, Fin m → ℂ) f p) (θ p)

/-- A linear change of the tangent space does not change the covector. -/
theorem IsContactFrame.comp {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] {z : Fin m → ℂ} {L : E →L[ℝ] Fin m → ℂ}
    {ϑ : E →L[ℝ] ℝ} (h : IsContactFrame z L ϑ) (D : E' ≃L[ℝ] E) :
    IsContactFrame z (L.comp (D : E' →L[ℝ] E)) (ϑ.comp (D : E' →L[ℝ] E)) := by
  obtain ⟨e, he⟩ := h.exists_equiv
  refine ⟨⟨((ContinuousLinearEquiv.refl ℝ ℝ).prodCongr D).trans e, ?_⟩, fun r v => ?_⟩
  · refine ContinuousLinearMap.ext fun q => ?_
    exact congrArg (fun A : ℝ × E →L[ℝ] Fin m → ℂ => A (q.1, D q.2)) he
  · obtain ⟨v', h1, h2⟩ := h.exists_rotated r (D v)
    exact ⟨D.symm v', by simpa using h1, by simpa using h2⟩

variable {θ : Π p : P, TangentSpace 𝓘(ℝ, F) p →L[ℝ] ℝ} [IsManifold 𝓘(ℝ, F) ∞ P]

section Chart

variable {f : P → Fin m → ℂ} {p₀ : P} {x : F} (hx : x ∈ (chartAt F p₀).target)
  (hf : MDifferentiableAt 𝓘(ℝ, F) 𝓘(ℝ, Fin m → ℂ) f ((chartAt F p₀).symm x))
include hx hf

/-- The differential of a map in a chart. -/
theorem fderiv_comp_chart_symm : fderiv ℝ (fun x => f ((chartAt F p₀).symm x)) x =
    (rawDeriv 𝓘(ℝ, F) 𝓘(ℝ, Fin m → ℂ) f ((chartAt F p₀).symm x)).comp
      (rawDeriv 𝓘(ℝ, F) 𝓘(ℝ, F) (chartAt F p₀).symm x) := by
  have h1 : MDifferentiableAt 𝓘(ℝ, F) 𝓘(ℝ, F) (chartAt F p₀).symm x :=
    ((contMDiffOn_chart_symm (n := ∞)).contMDiffAt
      ((chartAt F p₀).open_target.mem_nhds hx)).mdifferentiableAt (by simp)
  have h2 := (hf.hasMFDerivAt.comp x h1.hasMFDerivAt).mfderiv
  rw [mfderiv_eq_fderiv] at h2
  exact h2

/-- A coordinate system of the cone in a chart. -/
theorem IsContactFrameAt.chart (h : IsContactFrameAt θ f ((chartAt F p₀).symm x)) :
    IsContactFrame (f ((chartAt F p₀).symm x))
      (fderiv ℝ (fun x => f ((chartAt F p₀).symm x)) x) (pullForm θ (chartAt F p₀).symm x) := by
  obtain ⟨D, hD⟩ := exists_equiv_eq_rawDeriv (c := chartAt F p₀) (contMDiffOn_chart (n := ∞))
    (contMDiffOn_chart_symm (n := ∞)) hx
  have h1 := IsContactFrame.comp h D
  rw [hD] at h1
  rw [fderiv_comp_chart_symm hx hf]
  exact h1

/-- The covector in a chart. -/
theorem IsContactFrameAt.formCovector_eq (h : IsContactFrameAt θ f ((chartAt F p₀).symm x)) :
    formCovector θ f ((chartAt F p₀).symm x) = contactCovector (f ((chartAt F p₀).symm x))
      (fderiv ℝ (fun x => f ((chartAt F p₀).symm x)) x) (pullForm θ (chartAt F p₀).symm x) := by
  refine (h.chart hx hf).eq_contactCovector (IsContactFrame.dotProduct_self h) fun v => ?_
  rw [fderiv_comp_chart_symm hx hf]
  exact IsContactFrame.dotProduct_apply h _

end Chart

section Family

variable {T : Type*} [NormedAddCommGroup T] [NormedSpace ℝ T] {W : Set T} (hW : IsOpen W)
  {f : T → P → Fin m → ℂ} (hf : ContMDiffOn (𝓘(ℝ, T).prod 𝓘(ℝ, F)) 𝓘(ℝ, Fin m → ℂ) ∞
    (fun z : T × P => f z.1 z.2) (W ×ˢ univ))

include hf in
/-- A smooth family in a chart. -/
theorem contDiffOn_family_chart (p₀ : P) :
    ContDiffOn ℝ ∞ (fun z : T × F => f z.1 ((chartAt F p₀).symm z.2))
      (W ×ˢ (chartAt F p₀).target) := by
  rw [← contMDiffOn_iff_contDiffOn, modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
  refine hf.comp (t := W ×ˢ univ) (contMDiffOn_fst.prodMk
    ((contMDiffOn_chart_symm (n := ∞)).comp contMDiffOn_snd fun z hz => hz.2)) fun z hz =>
      ⟨hz.1, trivial⟩

include hW hf in
/-- The differential along the fibres of a smooth family in a chart. -/
theorem fderiv_family_chart {p₀ : P} {z : T × F} (hz : z ∈ W ×ˢ (chartAt F p₀).target) :
    fderiv ℝ (fun x => f z.1 ((chartAt F p₀).symm x)) z.2 =
      (fderiv ℝ (fun z : T × F => f z.1 ((chartAt F p₀).symm z.2)) z).comp
        (ContinuousLinearMap.inr ℝ T F) := by
  have h1 := ((contDiffOn_family_chart hf p₀).contDiffAt
    ((hW.prod (chartAt F p₀).open_target).mem_nhds hz)).differentiableAt (by simp)
  have h2 : HasFDerivAt (fun x : F => (z.1, x)) (ContinuousLinearMap.inr ℝ T F) z.2 :=
    hasFDerivAt_prodMk_right z.1 z.2
  exact (HasFDerivAt.comp z.2 (g := fun z : T × F => f z.1 ((chartAt F p₀).symm z.2))
    h1.hasFDerivAt h2).fderiv

variable [FiniteDimensional ℝ F] [T2Space P]
  (hθ : ∀ X : Π p : P, TangentSpace 𝓘(ℝ, F) p,
    ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, F).tangent ∞ (fun p => (⟨p, X p⟩ : TangentBundle 𝓘(ℝ, F) P)) →
      ContMDiff 𝓘(ℝ, F) 𝓘(ℝ) ∞ fun p => θ p (X p))
  (h : ∀ y ∈ W, ∀ p, IsContactFrameAt θ (f y) p)
include hW hf hθ h

/-- **The covector depends smoothly on the point and on parameters.** -/
theorem contDiffOn_formCovector (p₀ : P) :
    ContDiffOn ℝ ∞ (fun z : T × F => formCovector θ (f z.1) ((chartAt F p₀).symm z.2))
      (W ×ˢ (chartAt F p₀).target) := by
  have : CompleteSpace F := FiniteDimensional.complete ℝ F
  have ho := hW.prod (chartAt F p₀).open_target
  have hfy : ∀ z ∈ W ×ˢ (chartAt F p₀).target,
      MDifferentiableAt 𝓘(ℝ, F) 𝓘(ℝ, Fin m → ℂ) (f z.1) ((chartAt F p₀).symm z.2) := fun z hz => by
    have h1 := hf.contMDiffAt (x := (z.1, (chartAt F p₀).symm z.2))
      ((hW.prod isOpen_univ).mem_nhds ⟨hz.1, trivial⟩)
    exact (h1.comp ((chartAt F p₀).symm z.2)
      (contMDiffAt_const.prodMk contMDiffAt_id)).mdifferentiableAt (by simp)
  intro z hz
  have h1 := (contDiffOn_family_chart hf p₀).contDiffAt (ho.mem_nhds hz)
  have h2 : ContDiffAt ℝ ∞ (fun z : T × F => pullForm θ (chartAt F p₀).symm z.2) z :=
    ((contDiffOn_pullForm hθ contMDiffOn_chart contMDiffOn_chart_symm).contDiffAt
      ((chartAt F p₀).open_target.mem_nhds hz.2)).comp z contDiffAt_snd
  have h3 := contDiffAt_contactCovector h1
    (L := fun z => (fderiv ℝ (fun z : T × F => f z.1 ((chartAt F p₀).symm z.2)) z).comp
        (ContinuousLinearMap.inr ℝ T F))
    ((h1.fderiv_right (m := ∞) le_rfl).clm_comp contDiffAt_const) h2 (by
      rw [← fderiv_family_chart hW hf hz]
      exact (h z.1 hz.1 _).chart hz.2 (hfy z hz))
  refine (h3.congr_of_eventuallyEq ?_).contDiffWithinAt
  filter_upwards [ho.mem_nhds hz] with w hw
  rw [(h w.1 hw.1 _).formCovector_eq hw.2 (hfy w hw), fderiv_family_chart hW hf hw]

/-- The covector is a smooth function. -/
theorem contMDiff_formCovector {y : T} (hy : y ∈ W) :
    ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, Fin m → ℂ) ∞ (formCovector θ (f y)) := by
  intro p
  have h1 := ((contDiffOn_formCovector hW hf hθ h p).contDiffAt
    ((hW.prod (chartAt F p).open_target).mem_nhds (x := (y, chartAt F p p))
      ⟨hy, (chartAt F p).map_source (mem_chart_source F p)⟩)).comp (chartAt F p p)
        (contDiffAt_const.prodMk contDiffAt_id)
  have h2 := h1.contMDiffAt.comp p ((contMDiffOn_chart (n := ∞)).contMDiffAt
    ((chartAt F p).open_source.mem_nhds (mem_chart_source F p)))
  refine h2.congr_of_eventuallyEq ?_
  filter_upwards [(chartAt F p).open_source.mem_nhds (mem_chart_source F p)] with q hq
  simp [(chartAt F p).left_inv hq]

end Family

section Curvature

variable [FiniteDimensional ℝ F] [T2Space P]
  (hθ : ∀ X : Π p : P, TangentSpace 𝓘(ℝ, F) p,
    ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, F).tangent ∞ (fun p => (⟨p, X p⟩ : TangentBundle 𝓘(ℝ, F) P)) →
      ContMDiff 𝓘(ℝ, F) 𝓘(ℝ) ∞ fun p => θ p (X p))
  {f : P → Fin m → ℂ} (hf : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, Fin m → ℂ) ∞ f)
  (h : ∀ p, IsContactFrameAt θ f p)

/-- The part of type `(0, 1)` of the derivative of the covector, for a vector `v` and its image `v'`
under the complex structure. -/
def formDbar (θ : Π p : P, TangentSpace 𝓘(ℝ, F) p →L[ℝ] ℝ) (f : P → Fin m → ℂ) (p : P) (v v' : F) :
    Fin m → ℂ :=
  (2 : ℂ)⁻¹ • (rawDeriv 𝓘(ℝ, F) 𝓘(ℝ, Fin m → ℂ) (formCovector θ f) p v' -
    (θ p v' * Complex.I) • formCovector θ f p -
      Complex.I • (rawDeriv 𝓘(ℝ, F) 𝓘(ℝ, Fin m → ℂ) (formCovector θ f) p v -
        (θ p v * Complex.I) • formCovector θ f p))

include hθ hf h

/-- The covector is smooth. -/
theorem contMDiff_formCovector_of_contMDiff :
    ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, Fin m → ℂ) ∞ (formCovector θ f) :=
  contMDiff_formCovector (T := ℝ) isOpen_univ (f := fun _ => f)
    (hf.comp contMDiff_snd).contMDiffOn hθ (fun _ _ => h) (mem_univ 0)

/-- **The derivative of the covector of a connection form**: its part of type `(0, 1)` is the part
of type `(1, 0)` of the curvature. -/
theorem formDbar_dotProduct {Ω : Π p : P, TangentSpace 𝓘(ℝ, F) p → TangentSpace 𝓘(ℝ, F) p → ℝ}
    (hΩ : HasCurvatureForm 𝓘(ℝ, F) θ Ω) {p : P} {v v' : F}
    (hv : rawDeriv 𝓘(ℝ, F) 𝓘(ℝ, Fin m → ℂ) f p v' + (θ p v' * Complex.I) • f p =
      Complex.I • (rawDeriv 𝓘(ℝ, F) 𝓘(ℝ, Fin m → ℂ) f p v + (θ p v * Complex.I) • f p)) :
    formDbar θ f p v v' ⬝ᵥ f p = 0 ∧
      ∀ w, formDbar θ f p v v' ⬝ᵥ rawDeriv 𝓘(ℝ, F) 𝓘(ℝ, Fin m → ℂ) f p w =
        Real.pi * (Ω p v w + Complex.I * Ω p v' w) := by
  obtain ⟨p₀, x, hx, rfl⟩ : ∃ p₀ x, x ∈ (chartAt F p₀).target ∧ (chartAt F p₀).symm x = p :=
    ⟨p, chartAt F p p, (chartAt F p).map_source (mem_chart_source F p),
      (chartAt F p).left_inv (mem_chart_source F p)⟩
  obtain ⟨D, hD⟩ := exists_equiv_eq_rawDeriv (c := chartAt F p₀) (contMDiffOn_chart (n := ∞))
    (contMDiffOn_chart_symm (n := ∞)) hx
  have hDv : ∀ v, rawDeriv 𝓘(ℝ, F) 𝓘(ℝ, F) (chartAt F p₀).symm x (D.symm v) = v := fun v => by
    rw [← hD]
    exact D.apply_symm_apply v
  have hb := contMDiff_formCovector_of_contMDiff hθ hf h
  have hsymm : ContMDiffAt 𝓘(ℝ, F) 𝓘(ℝ, F) ∞ (chartAt F p₀).symm x :=
    (contMDiffOn_chart_symm (n := ∞)).contMDiffAt ((chartAt F p₀).open_target.mem_nhds hx)
  have hdf : ∀ v, fderiv ℝ (fun x => f ((chartAt F p₀).symm x)) x (D.symm v) =
      rawDeriv 𝓘(ℝ, F) 𝓘(ℝ, Fin m → ℂ) f ((chartAt F p₀).symm x) v := fun v => by
    rw [fderiv_comp_chart_symm hx (hf.mdifferentiable (by simp) _)]
    exact congrArg _ (hDv v)
  have hdb : ∀ v, fderiv ℝ (fun x => formCovector θ f ((chartAt F p₀).symm x)) x (D.symm v) =
      rawDeriv 𝓘(ℝ, F) 𝓘(ℝ, Fin m → ℂ) (formCovector θ f) ((chartAt F p₀).symm x) v := fun v => by
    rw [fderiv_comp_chart_symm hx (hb.mdifferentiable (by simp) _)]
    exact congrArg _ (hDv v)
  have hϑ : ∀ v, pullForm θ (chartAt F p₀).symm x (D.symm v) = θ ((chartAt F p₀).symm x) v :=
    fun v => congrArg _ (hDv v)
  have hcurv : ∀ v w, fderiv ℝ (pullForm θ (chartAt F p₀).symm) x (D.symm v) (D.symm w) -
      fderiv ℝ (pullForm θ (chartAt F p₀).symm) x (D.symm w) (D.symm v) =
        -(2 * Real.pi) * Ω ((chartAt F p₀).symm x) v w := fun v w => by
    refine (fderiv_pullForm_sub hθ (contMDiffOn_chart (n := ∞)) (contMDiffOn_chart_symm (n := ∞)) hΩ
      hx (D.symm v) (D.symm w)).trans ?_
    exact congrArg₂ (fun v w => -(2 * Real.pi) * Ω ((chartAt F p₀).symm x) v w) (hDv v) (hDv w)
  have hbx : DifferentiableAt ℝ (fun x => formCovector θ f ((chartAt F p₀).symm x)) x :=
    ((hb _).comp x hsymm).contDiffAt.differentiableAt (by simp)
  have hfx : ContDiffAt ℝ ∞ (fun x => f ((chartAt F p₀).symm x)) x :=
    ((hf _).comp x hsymm).contDiffAt
  have h1 : ∀ᶠ y in 𝓝 x,
      formCovector θ f ((chartAt F p₀).symm y) ⬝ᵥ f ((chartAt F p₀).symm y) = 1 :=
    Eventually.of_forall fun y => IsContactFrame.dotProduct_self (h _)
  have h2 : ∀ᶠ y in 𝓝 x, ∀ v, formCovector θ f ((chartAt F p₀).symm y) ⬝ᵥ
      fderiv ℝ (fun x => f ((chartAt F p₀).symm x)) y v =
        -(pullForm θ (chartAt F p₀).symm y v * Complex.I) := by
    filter_upwards [(chartAt F p₀).open_target.mem_nhds hx] with y hy v
    rw [fderiv_comp_chart_symm hy (hf.mdifferentiable (by simp) _)]
    exact IsContactFrame.dotProduct_apply (h _) _
  have h3 : formDbar θ f ((chartAt F p₀).symm x) v v' =
      covectorDbar (fun x => formCovector θ f ((chartAt F p₀).symm x))
        (pullForm θ (chartAt F p₀).symm) x (D.symm v) (D.symm v') := by
    rw [formDbar, covectorDbar, hdb, hdb, hϑ, hϑ]
  rw [h3]
  refine ⟨covectorDbar_dotProduct_self hbx hfx h1 h2 _ _, fun w => ?_⟩
  have h4 := covectorDbar_dotProduct_fderiv hbx hfx h1 h2
    (((contDiffOn_pullForm hθ contMDiffOn_chart contMDiffOn_chart_symm).contDiffAt
      ((chartAt F p₀).open_target.mem_nhds hx)).differentiableAt (by simp))
    (v := D.symm v) (v' := D.symm v') (by rw [hdf, hdf, hϑ, hϑ]; exact hv) (D.symm w)
  rw [hdf, hcurv, hcurv] at h4
  rw [h4]
  push_cast
  ring

end Curvature

end FurtherTheory.Faithful
