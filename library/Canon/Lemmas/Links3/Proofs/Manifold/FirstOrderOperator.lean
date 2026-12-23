import Canon.Lemmas.Links3.Proofs.Manifold.GlobalForms
import Canon.Lemmas.QuantumGroup.Positivity.Hodge.Approximation
import Canon.Published3.Manifold.FirstOrderOperator

/-!
# Operators of first order on global families of forms

In the proof of the Hodge-Riemann relations an operator between the global forms of two degrees is
of first order if in every chart the coefficients of its values are combinations, with smooth
coefficients, of those of the form and of their partial derivatives.  On the manifold glued from the
charts these operators are the linear differential operators of order at most one.

## Main results

* `Published3.Links.FirstOrderOperator.exists_isFirstOrder_iff`: the two notions agree.
-/

open HodgeRiemann Set Topology
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace Published3.Links.FirstOrderOperator

open CoordinateForms GluedAtlas

variable {ι : Type} [Fintype ι] {d : ℕ} {X : ChartAtlas ι d} {S : HodgeStar X} {k l : ℕ}

/-- A form of degree `k` depends linearly on its alternating form. -/
theorem exists_alternating_section (d k : ℕ) :
    ∃ c : ((Fin d → ℂ) [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] Form d,
      ∀ f ∈ Form.gr d k, c (alternating k f) = f := by
  refine ⟨ContinuousLinearMap.pi fun s => if h : s.card = k then
    ContinuousAlternatingMap.apply ℝ (Fin d → ℂ) ℝ
      (Form.coordVec ∘ Set.powersetCard.ofFinEmbEquiv.symm ⟨s, h⟩) else 0,
    fun f hf => Form.ext fun s => ?_⟩
  change (if h : s.card = k then ContinuousAlternatingMap.apply ℝ (Fin d → ℂ) ℝ
    (Form.coordVec ∘ Set.powersetCard.ofFinEmbEquiv.symm ⟨s, h⟩) else 0) (alternating k f) = f s
  split_ifs with h
  · exact alternating_apply_coordVec f ⟨s, h⟩
  · exact (hf s h).symm

/-- The derivatives and values that a field of forms can have at a point. -/
abbrev Jet (d : ℕ) : Type := ((Fin d → ℂ) →L[ℝ] Form d) × Form d

/-- The derivative and the value of a field of forms at a point. -/
def jet (f : (Fin d → ℂ) → Form d) (z : Fin d → ℂ) : Jet d := (fderiv ℝ f z, f z)

/-- The pullback of forms along a linear map as a continuous linear map. -/
def pull (A : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) : Form d →L[ℝ] Form d :=
  (Form.pullback A.toLinearMap).toLinearMap.toContinuousLinearMap

/-- The pullbacks along the derivatives of a transition map depend smoothly on the point. -/
theorem contDiffOn_pull {σ τ : ι} :
    ContDiffOn ℝ ∞ (fun z => pull (fderiv ℝ (X.trans σ τ) z)) (X.dom σ τ) :=
  contDiffOn_clm_apply.2 fun x _ hz =>
    (Form.contDiffAt_pullback_fderiv (X.contDiffAt_trans hz) x).contDiffWithinAt

/-- The derivative and the value of a global form in one chart depend linearly on those in another
chart, with smooth coefficients. -/
theorem exists_jet_eq (σ τ : ι) : ∃ J : (Fin d → ℂ) → Jet d →L[ℝ] Jet d,
    ContDiffOn ℝ ∞ J (X.dom τ σ) ∧ ∀ f, X.IsGlobal f → ∀ w ∈ X.dom τ σ,
      jet (f τ) w = J w (jet (f σ) (X.trans τ σ w)) := by
  let R (w : Fin d → ℂ) : Form d →L[ℝ] Form d := pull (fderiv ℝ (X.trans τ σ) w)
  have hR : ContDiffOn ℝ ∞ R (X.dom τ σ) := contDiffOn_pull
  have hT : ContDiffOn ℝ ∞ (fderiv ℝ (X.trans τ σ)) (X.dom τ σ) :=
    ((X.holomorphic τ σ).restrict_scalars ℝ).fderiv_of_isOpen (X.isOpen_dom τ σ) (by norm_cast)
  refine ⟨fun w => ((((ContinuousLinearMap.compL ℝ (Fin d → ℂ) (Form d) (Form d) (R w)).comp
    ((ContinuousLinearMap.compL ℝ (Fin d → ℂ) (Fin d → ℂ) (Form d)).flip
      (fderiv ℝ (X.trans τ σ) w))).comp (ContinuousLinearMap.fst ℝ _ _)) +
    (fderiv ℝ R w).flip.comp (ContinuousLinearMap.snd ℝ _ _)).prod
      ((R w).comp (ContinuousLinearMap.snd ℝ _ _)), contDiffOn_clm_apply.2 fun y => ?_,
    fun f hf w hw => ?_⟩
  · have hR' : ContDiffOn ℝ ∞ (fun w => (fderiv ℝ R w).flip y.2) (X.dom τ σ) :=
      contDiffOn_clm_apply.2 fun v => ((hR.fderiv_of_isOpen (X.isOpen_dom τ σ)
        (by norm_cast)).clm_apply contDiffOn_const).clm_apply contDiffOn_const
    exact ((hR.clm_comp (contDiffOn_const.clm_comp hT)).add hR').prodMk
      (hR.clm_apply contDiffOn_const)
  · have h : f τ =ᶠ[𝓝 w] fun w => R w (f σ (X.trans τ σ w)) := by
      filter_upwards [(X.isOpen_dom τ σ).mem_nhds hw] with w hw
      exact (hf.2 τ σ w hw).symm
    have h1 := ((hR.differentiableOn (by simp)).differentiableAt
      ((X.isOpen_dom τ σ).mem_nhds hw)).hasFDerivAt.clm_apply
      (((hf.1 σ).differentiable (by simp) _).hasFDerivAt.comp w
        ((X.contDiffAt_trans hw).differentiableAt (by simp)).hasFDerivAt)
    exact Prod.ext (h.fderiv_eq.trans h1.fderiv) h.self_of_nhds

/-- An operator with smooth coefficients in one chart has smooth coefficients in the part of every
other chart that lies in this chart. -/
theorem exists_of_dom {D : S.Smooth k →ₗ[ℝ] S.Smooth l} {τ : ι}
    {C : (Fin d → ℂ) → Jet d →L[ℝ] Form d} (hC : ContDiff ℝ ∞ C)
    (h : ∀ p z, S.toForm l (D p) τ z = C z (jet (S.toForm k p τ) z)) (σ : ι) :
    ∃ C' : (Fin d → ℂ) → Jet d →L[ℝ] Form d, ContDiffOn ℝ ∞ C' (X.dom σ τ) ∧
      ∀ p, ∀ z ∈ X.dom σ τ, S.toForm l (D p) σ z = C' z (jet (S.toForm k p σ) z) := by
  obtain ⟨J, hJ, hJp⟩ := exists_jet_eq (X := X) σ τ
  have hT : ContDiffOn ℝ ∞ (X.trans σ τ) (X.dom σ τ) := (X.holomorphic σ τ).restrict_scalars ℝ
  refine ⟨fun z => (pull (fderiv ℝ (X.trans σ τ) z)).comp ((C (X.trans σ τ z)).comp
    (J (X.trans σ τ z))), contDiffOn_pull.clm_comp ((hC.comp_contDiffOn hT).clm_comp
      (hJ.comp hT (X.mapsTo σ τ))), fun p z hz => ?_⟩
  rw [← (S.toForm_mem (D p)).1.2 σ τ z hz, h, hJp _ (S.toForm_mem p).1 _ (X.mapsTo σ τ hz),
    X.inverse σ τ z hz]
  rfl

/-- An operator with smooth coefficients near every point of a chart has smooth coefficients in the
chart. -/
theorem exists_of_local {D : S.Smooth k →ₗ[ℝ] S.Smooth l} {σ : ι}
    (h : ∀ z, ∃ U ∈ 𝓝 z, ∃ C : (Fin d → ℂ) → Jet d →L[ℝ] Form d, ContDiffOn ℝ ∞ C U ∧
      ∀ w ∈ U, ∀ p, S.toForm l (D p) σ w = C w (jet (S.toForm k p σ) w)) :
    ∃ C : (Fin d → ℂ) → Jet d →L[ℝ] Form d, ContDiff ℝ ∞ C ∧
      ∀ p z, S.toForm l (D p) σ z = C z (jet (S.toForm k p σ) z) := by
  obtain ⟨C, hC⟩ := exists_contMDiffMap_forall_mem_convex_of_local 𝓘(ℝ, Fin d → ℂ) (n := ⊤)
    (t := fun z => {c : Jet d →L[ℝ] Form d |
      ∀ p, S.toForm l (D p) σ z = c (jet (S.toForm k p σ) z)})
    (fun z c hc c' hc' a b _ _ hab p => by
      change _ = a • c _ + b • c' _
      rw [← hc p, ← hc' p, ← add_smul, hab, one_smul]) fun z => by
    obtain ⟨U, hU, C, hC, h⟩ := h z
    exact ⟨U, hU, C, hC.contMDiffOn, h⟩
  exact ⟨C, C.contMDiff.contDiff, fun p z => hC z p⟩

/-- An operator that depends linearly on the derivatives and the values in every chart, with smooth
coefficients, is of first order. -/
theorem exists_isFirstOrder {D : S.Smooth k →ₗ[ℝ] S.Smooth l}
    (h : ∀ σ, ∃ C : (Fin d → ℂ) → Jet d →L[ℝ] Form d, ContDiff ℝ ∞ C ∧
      ∀ p z, S.toForm l (D p) σ z = C z (jet (S.toForm k p σ) z)) :
    ∃ a b, S.IsFirstOrder D a b := by
  choose C hC h using h
  let c (i : Coord d) : Form d →L[ℝ] (Fin d → ℂ) →L[ℝ] Form d :=
    ContinuousLinearMap.smulRightL ℝ _ _ (Form.coordFun i).toContinuousLinearMap
  have hc (T : (Fin d → ℂ) →L[ℝ] Form d) : ∑ i, c i (T (Form.coordVec i)) = T := by
    refine ContinuousLinearMap.ext fun v => ?_
    conv_rhs => rw [← Form.sum_coordFun v]
    simp [c]
  refine ⟨fun σ i z => (C σ z).comp ((ContinuousLinearMap.inl ℝ _ _).comp (c i)),
    fun σ z => (C σ z).comp (ContinuousLinearMap.inr ℝ _ _), fun σ i => (hC σ).clm_comp
      contDiff_const, fun σ => (hC σ).clm_comp contDiff_const, fun p σ z => ?_⟩
  have hj : jet (S.toForm k p σ) z = (∑ i, ContinuousLinearMap.inl ℝ _ _
      (c i (fderiv ℝ (S.toForm k p σ) z (Form.coordVec i)))) +
        ContinuousLinearMap.inr ℝ _ _ (S.toForm k p σ z) := by
    rw [← map_sum, hc, ContinuousLinearMap.inl_apply, ContinuousLinearMap.inr_apply]
    simp [jet]
  rw [h, hj, map_add, map_sum]
  rfl

/-- The form of a global family read in the chart at a point. -/
theorem formInChartB_form {f : ι → (Fin d → ℂ) → Form d} (hf : X.IsGlobal f) (x : Space X) :
    Manifold.formInChartB 𝓘(ℝ, Fin d → ℂ) x (form f k) =
      fun z => alternating k (f (index x) z) := by
  rw [formInChartB_eq]
  exact funext fun z => pullback_form hf

/-- The derivative of the alternating forms of a field of forms. -/
theorem fderivWithin_alternating {u : (Fin d → ℂ) → Form d} (hu : ContDiff ℝ ∞ u)
    (z v : Fin d → ℂ) :
    fderivWithin ℝ (fun z => alternating k (u z)) (range 𝓘(ℝ, Fin d → ℂ)) z v =
      alternating k (fderiv ℝ u z v) := by
  rw [modelWithCornersSelf_coe, range_id, fderivWithin_univ]
  exact congrArg (· v) ((alternating k).toContinuousLinearMap.hasFDerivAt.comp z
    (hu.differentiable (by simp) z).hasFDerivAt).fderiv

variable (S) in
/-- **Operators of first order agree.** Let `D` be a linear operator from the global forms of degree
`k` to those of degree `l`, and `L` an operator on the forms of the glued manifold that is `D` on
the smooth forms.  Then `D` is of first order, with some coefficients, if and only if `L` is a
linear differential operator of order at most one. -/
theorem exists_isFirstOrder_iff (D : S.Smooth k →ₗ[ℝ] S.Smooth l)
    (L : ((x : Space X) → TangentSpace 𝓘(ℝ, Fin d → ℂ) x [⋀^Fin k]→L[ℝ] ℝ) →
      (x : Space X) → TangentSpace 𝓘(ℝ, Fin d → ℂ) x [⋀^Fin l]→L[ℝ] ℝ)
    (hL : ∀ p, L (form (S.toForm k p) k) = form (S.toForm l (D p)) l) :
    (∃ a b, S.IsFirstOrder D a b) ↔ IsFirstOrderOperator 𝓘(ℝ, Fin d → ℂ) L := by
  constructor
  · rintro ⟨a, b, h⟩ x
    obtain ⟨c, hc⟩ := exists_alternating_section d k
    let A : Form d →L[ℝ] (Fin d → ℂ) [⋀^Fin l]→L[ℝ] ℝ := (alternating l).toContinuousLinearMap
    refine ⟨fun z => ∑ i, A.comp ((a (index x) i z).comp
      (c.comp (ContinuousLinearMap.apply ℝ _ (Form.coordVec i)))),
      fun z => A.comp ((b (index x) z).comp c), ?_, ?_, fun η hη z _ => ?_⟩
    · exact ContDiff.contDiffOn (ContDiff.sum fun i _ => contDiff_const.clm_comp
        ((h.contDiff_symbol _ i).clm_comp contDiff_const))
    · exact ContDiff.contDiffOn (contDiff_const.clm_comp
        ((h.contDiff_zeroOrder _).clm_comp contDiff_const))
    · obtain ⟨f, ⟨hf, rfl⟩, -⟩ := existsUnique_global hη
      obtain ⟨p, rfl⟩ : ∃ p : S.Smooth k, S.toForm k p = f := ⟨⟨f, hf⟩, rfl⟩
      have h0 := ((hf.1.1 (index x)).differentiable (by simp) z).hasFDerivAt
      have h1 (v : Fin d → ℂ) : c (alternating k (fderiv ℝ (S.toForm k p (index x)) z v)) =
          fderiv ℝ (S.toForm k p (index x)) z v :=
        congrArg (· v) (((c.comp (alternating k).toContinuousLinearMap).hasFDerivAt.comp z
          h0).congr_of_eventuallyEq (Filter.Eventually.of_forall fun w =>
            (hc _ (hf.2 _ w)).symm)).fderiv.symm
      rw [hL, formInChartB_form hf.1, formInChartB_form (S.toForm_mem _).1]
      simp only [h.toForm_apply, sum_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.apply_apply, fderivWithin_alternating (hf.1.1 _), h1,
        hc _ (hf.2 _ _), map_add, map_sum]
      rfl
  · intro h
    refine exists_isFirstOrder fun σ => exists_of_local fun z => ?_
    obtain ⟨A, B, hA, hB, h⟩ := h (param X σ z)
    obtain ⟨c, hc⟩ := exists_alternating_section d l
    have h0 : (chartAt (Fin d → ℂ) (param X σ z)).target = univ := rfl
    have ht : (extChartAt 𝓘(ℝ, Fin d → ℂ) (param X σ z)).target = univ := by
      simp [h0]
    rw [ht, contDiffOn_univ] at hA hB
    let K : Form d →L[ℝ] (Fin d → ℂ) [⋀^Fin k]→L[ℝ] ℝ := (alternating k).toContinuousLinearMap
    refine (exists_of_dom (S := S) (D := D) (τ := index (param X σ z))
      (C := fun w => c.comp (((A w).comp ((ContinuousLinearMap.compL ℝ _ _ _ K).comp
        (ContinuousLinearMap.fst ℝ _ _))) + (B w).comp (K.comp (ContinuousLinearMap.snd ℝ _ _))))
      (contDiff_const.clm_comp ((hA.clm_comp contDiff_const).add (hB.clm_comp contDiff_const)))
      (fun p w => ?_) σ).elim fun C hC => ⟨_, (X.isOpen_dom _ _).mem_nhds mem_dom_index, C, hC.1,
        fun w hw p => hC.2 p w hw⟩
    rw [← hc _ ((S.toForm_mem (D p)).2 _ w)]
    refine congrArg c ?_
    have h1 := h _ (isSmoothForm_form (S.toForm_mem p).1 k) w (ht ▸ trivial)
    rw [hL, formInChartB_form (S.toForm_mem _).1, formInChartB_form (S.toForm_mem _).1] at h1
    refine h1.trans (congrArg₂ (· + ·) (congrArg (A w) ?_) rfl)
    exact ContinuousLinearMap.ext fun v => fderivWithin_alternating ((S.toForm_mem p).1.1 _) w v

end Published3.Links.FirstOrderOperator
