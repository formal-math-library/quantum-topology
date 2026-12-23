import Canon.Lemmas.Links3.Proofs.Manifold.GluedAtlas
import Canon.Lemmas.Links3.Proofs.Manifold.KahlerHodgeStar
import Canon.Lemmas.Manifold.DifferentialForm.Leibniz
import Canon.Lemmas.Manifold.DifferentialForm.Pullback

/-!
# Global families of forms in charts

In the proof of the Hodge-Riemann relations a form on a compact complex manifold is a family of
fields of forms, one in each chart, which the transition maps respect.  In every degree these
families are the smooth forms on the manifold glued from the charts.

## Main definitions and results

* `Published3.Links.GluedAtlas.form`: the form of a family in one degree.
* `Published3.Links.GluedAtlas.isGlobal_iff`: global families are families of smooth forms.
* `Published3.Links.GluedAtlas.existsUnique_global`: every smooth form comes from one global family.
-/

open HodgeRiemann Set Topology
open scoped Manifold ContDiff

noncomputable section

namespace Published3.Links.GluedAtlas

open CoordinateForms KahlerHodgeStar

variable {ι : Type} [Fintype ι] {d : ℕ} {X : ChartAtlas ι d} {σ τ : ι} {z w : Fin d → ℂ}

variable {k : ℕ}

/-- A form on the glued space read in the chart at a point is its pullback along the inverse of this
chart. -/
theorem formInChartB_eq (η : (x : Space X) → TangentSpace 𝓘(ℝ, Fin d → ℂ) x [⋀^Fin k]→L[ℝ] ℝ)
    (x : Space X) : Manifold.formInChartB 𝓘(ℝ, Fin d → ℂ) x η =
      Manifold.pullback 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) (param X (index x)) η := by
  funext z
  have h : tangentCoordChange 𝓘(ℝ, Fin d → ℂ) x (param X (index x) z) (param X (index x) z) =
      mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) (param X (index x)) z := by
    have h1 : extChartAt 𝓘(ℝ, Fin d → ℂ) x (param X (index x) z) = z := chart_param
    rw [tangentCoordChange_def, h1, (contMDiff_param.mdifferentiableAt (by simp)).mfderiv]
    rfl
  exact congrArg (fun A : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) =>
    (show (Fin d → ℂ) [⋀^Fin k]→L[ℝ] ℝ from η (param X (index x) z)).compContinuousLinearMap A) h

/-- A form on the glued space is smooth if and only if its pullbacks to the charts are smooth. -/
theorem isSmoothForm_iff
    {η : (x : Space X) → TangentSpace 𝓘(ℝ, Fin d → ℂ) x [⋀^Fin k]→L[ℝ] ℝ} :
    Manifold.IsSmoothForm 𝓘(ℝ, Fin d → ℂ) η ↔ ∀ σ, Manifold.IsSmoothForm 𝓘(ℝ, Fin d → ℂ)
      (Manifold.pullback 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) (param X σ) η) := by
  refine ⟨fun h σ => h.pullback contMDiff_param, fun h x => ?_⟩
  rw [formInChartB_eq]
  exact ((Manifold.isSmoothForm_self_iff _).1 (h _)).contDiffOn

/-- The form of degree `k` on the glued space that a family of fields of forms gives: at every point
it is read in the chart at this point. -/
def form (f : ι → (Fin d → ℂ) → Form d) (k : ℕ) (x : Space X) :
    TangentSpace 𝓘(ℝ, Fin d → ℂ) x [⋀^Fin k]→L[ℝ] ℝ :=
  show (Fin d → ℂ) [⋀^Fin k]→L[ℝ] ℝ from alternating k (f (index x) (chart X (index x) x))

/-- The form of a global family is in every chart the form of the family. -/
theorem pullback_form {f : ι → (Fin d → ℂ) → Form d} (hf : X.IsGlobal f) :
    Manifold.pullback 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) (param X σ) (form f k) z =
      alternating k (f σ z) := by
  refine ContinuousAlternatingMap.ext fun v => ?_
  have h : z ∈ X.dom σ (index (param X σ z)) := mem_dom_index
  rw [← hf.2 σ _ z h]
  refine Eq.trans ?_ (alternating_pullback _ _ v).symm
  rw [← chart_param_of_mem h, ← mfderiv_param]
  rfl

/-- The form of a global family is smooth. -/
theorem isSmoothForm_form {f : ι → (Fin d → ℂ) → Form d} (hf : X.IsGlobal f) (k : ℕ) :
    Manifold.IsSmoothForm 𝓘(ℝ, Fin d → ℂ) (form (X := X) f k) := by
  refine isSmoothForm_iff.2 fun σ => ?_
  rw [show Manifold.pullback _ _ (param X σ) (form f k) = fun z => alternating k (f σ z) from
    funext fun z => pullback_form hf, Manifold.isSmoothForm_self_iff]
  exact (alternating k).toContinuousLinearMap.contDiff.comp (hf.1 σ)

/-- The derivatives of the inverses of two charts differ by that of the transition map. -/
theorem mfderiv_param_comp (hz : z ∈ X.dom σ τ) :
    (show (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) from
      mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) (param X τ) (X.trans σ τ z)).comp
        (fderiv ℝ (X.trans σ τ) z) =
      mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) (param X σ) z := by
  have h0 : z ∈ X.dom σ (index (param X σ z)) := mem_dom_index
  have h1 := (X.cocycle σ τ _ z hz h0).1
  rw [mfderiv_param, mfderiv_param, param_trans hz, ← fderiv_comp z
    ((X.contDiffAt_trans h1).differentiableAt (by simp))
    ((X.contDiffAt_trans hz).differentiableAt (by simp))]
  refine Filter.EventuallyEq.fderiv_eq ?_
  filter_upwards [((X.isOpen_dom _ _).inter (X.isOpen_dom _ _)).mem_nhds ⟨hz, h0⟩] with w hw
  exact (X.cocycle σ τ _ w hw.1 hw.2).2

/-- The coefficient of a form at a set of coordinates as a value of one of its alternating forms. -/
theorem alternating_apply_card (f : Form d) (s : Finset (Coord d)) :
    alternating s.card f (Form.coordVec ∘ Set.powersetCard.ofFinEmbEquiv.symm ⟨s, rfl⟩) = f s :=
  alternating_apply_coordVec f ⟨s, rfl⟩

/-- **Global families of forms are the smooth forms of the glued manifold.** A family `f` of fields
of forms in the charts is global if and only if in every degree `k` its alternating forms are the
pullbacks to the charts of a smooth form of degree `k`. -/
theorem isGlobal_iff (f : ι → (Fin d → ℂ) → Form d) :
    X.IsGlobal f ↔ ∀ k, ∃ η : (x : Space X) → TangentSpace 𝓘(ℝ, Fin d → ℂ) x [⋀^Fin k]→L[ℝ] ℝ,
      Manifold.IsSmoothForm 𝓘(ℝ, Fin d → ℂ) η ∧ ∀ σ z,
        Manifold.pullback 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) (param X σ) η z =
          alternating k (f σ z) := by
  refine ⟨fun hf k => ⟨form f k, isSmoothForm_form hf k, fun σ z => pullback_form hf⟩, fun h => ?_⟩
  choose η hη h using h
  refine ⟨fun σ => contDiff_pi.2 fun s => ?_, fun σ τ z hz => ?_⟩
  · have h1 := (Manifold.isSmoothForm_self_iff _).1 (isSmoothForm_iff.1 (hη s.card) σ)
    simp_rw [← alternating_apply_card, ← h]
    exact (ContinuousAlternatingMap.apply ℝ (Fin d → ℂ) ℝ _).contDiff.comp h1
  · obtain ⟨e, he⟩ := exists_alternating_equiv d
    refine e.injective (funext fun k => ?_)
    rw [he, he, ← h]
    refine ContinuousAlternatingMap.ext fun v => (alternating_pullback _ _ v).trans ?_
    rw [← h]
    have key : ∀ x y : Space X, x = y → ∀ u : Fin k → (Fin d → ℂ),
        (show (Fin d → ℂ) [⋀^Fin k]→L[ℝ] ℝ from η k x) u =
          (show (Fin d → ℂ) [⋀^Fin k]→L[ℝ] ℝ from η k y) u := by
      rintro x _ rfl u
      rfl
    refine (key _ _ (param_trans hz) _).trans (congrArg (fun u : Fin k → (Fin d → ℂ) =>
      (show (Fin d → ℂ) [⋀^Fin k]→L[ℝ] ℝ from η k (param X σ z)) u) (funext fun i => ?_))
    exact congrArg (fun A : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) => A (v i)) (mfderiv_param_comp hz)

/-- A form on the glued space from its pullbacks to the charts. -/
theorem apply_eq_pullback (η : (x : Space X) → TangentSpace 𝓘(ℝ, Fin d → ℂ) x [⋀^Fin k]→L[ℝ] ℝ)
    (x : Space X) : η x = Manifold.pullback 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) (param X (index x)) η
      (chart X (index x) x) := by
  rw [← formInChartB_eq]
  exact ContinuousAlternatingMap.ext fun v => (Manifold.formInChart_self x η v).symm

/-- **Every smooth form of the glued manifold** of degree `k` is the form of exactly one global
family of degree `k`. -/
theorem existsUnique_global {η : (x : Space X) → TangentSpace 𝓘(ℝ, Fin d → ℂ) x [⋀^Fin k]→L[ℝ] ℝ}
    (hη : Manifold.IsSmoothForm 𝓘(ℝ, Fin d → ℂ) η) :
    ∃! f : ι → (Fin d → ℂ) → Form d, (X.IsGlobal f ∧ f ∈ ChartAtlas.gr k) ∧ form f k = η := by
  obtain ⟨e, he⟩ := exists_alternating_equiv d
  let P (σ : ι) (z : Fin d → ℂ) : (Fin d → ℂ) [⋀^Fin k]→L[ℝ] ℝ :=
    Manifold.pullback 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) (param X σ) η z
  let f : ι → (Fin d → ℂ) → Form d := fun σ z => e.symm (Pi.single k (P σ z))
  have hk : ∀ σ z, alternating k (f σ z) = P σ z := fun σ z => by
    rw [← he, LinearEquiv.apply_symm_apply, Pi.single_eq_same]
  have h0 : ∀ j, j ≠ k → ∀ σ z, alternating j (f σ z) = 0 := fun j hj σ z => by
    rw [← he, LinearEquiv.apply_symm_apply, Pi.single_eq_of_ne hj]
  have hs0 : ∀ σ z (s : Finset (Coord d)), s.card ≠ k → f σ z s = 0 := fun σ z s hs =>
    (alternating_apply_card (f σ z) s).symm.trans (by rw [h0 _ hs]; rfl)
  refine ⟨f, ⟨⟨(isGlobal_iff f).2 fun j => ?_, hs0⟩, funext fun x => ?_⟩, ?_⟩
  · obtain rfl | hj := eq_or_ne j k
    · exact ⟨η, hη, fun σ z => (hk σ z).symm⟩
    · exact ⟨0, Manifold.isSmoothForm_zero, fun σ z => (h0 j hj σ z).symm⟩
  · exact (hk _ _).trans (apply_eq_pullback η x).symm
  · rintro f' ⟨⟨hf', hk'⟩, rfl⟩
    funext σ z
    refine Form.ext fun s => ?_
    by_cases hs : s.card = k
    · subst hs
      refine (alternating_apply_card (f' σ z) s).symm.trans
        (Eq.trans ?_ (alternating_apply_card (f σ z) s))
      rw [hk, ← pullback_form hf']
    · exact (hk' σ z s hs).trans (hs0 σ z s hs).symm

end Published3.Links.GluedAtlas
