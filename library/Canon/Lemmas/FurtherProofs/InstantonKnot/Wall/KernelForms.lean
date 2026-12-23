/-
The kernel of the deformation operator on a line bundle in terms of sections of the bundle.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Regularity.SmoothJet
import Canon.Lemmas.FurtherProofs.InstantonKnot.Wall.LineKernel

/-!
# The kernel of the deformation operator and sections

On the product of a surface and a flat plane the forms in the kernel of the deformation operator of
a line bundle of constant curvature are smooth.  They are given by the sections of the bundle which
are antiholomorphic along the surface and holomorphic along the plane.

## Main definition

* `FurtherProofs.InstantonKnot.typeForm`: the one-forms of one type along the plane.

## Main results

* `FurtherProofs.InstantonKnot.MetricBundle.HasConstantCurvature.exists_isJet_typeForm`: the forms
  in the kernel.
* `FurtherProofs.InstantonKnot.MetricBundle.HasConstantCurvature.exists_equiv_ker`: the kernel is
  the space of these sections.
-/

open scoped Manifold ContDiff
open Set Manifold MeasureTheory Module

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {T : MetricFrame I M 4} {κ : ℝ}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {F : MetricBundle T V}
  {n : V →ₗ[ℝ] V}

/-- The one-forms of one type along the plane of the last two vectors of a frame: a vector and its
image under a complex structure. -/
def typeForm (n : V →ₗ[ℝ] V) : V →ₗ[ℝ] PiLp 2 fun _ : Fin 4 => V where
  toFun v := WithLp.toLp 2 ![0, 0, v, n v]
  map_add' v w := by
    ext i
    fin_cases i <;> simp
  map_smul' c v := by
    ext i
    fin_cases i <;> simp

variable [FiniteDimensional ℝ V]

theorem MetricFrame.IsSurfaceTimesPlane.isParallel_typeForm (hT : T.IsSurfaceTimesPlane κ)
    (hn : IsParallel F F n) : IsParallel F F.forms (typeForm n) where
  turn hk v := by
    obtain ⟨a, b, -, h⟩ := hT.exists_turn_eq hk
    ext i
    fin_cases i <;> simp [MetricBundle.forms_turn_apply, Fin.sum_univ_four, h, typeForm,
      hn.turn hk]
  form {k x} hk i v := by
    have h2 (m : Fin 4) := hT.connection hk i m (le_refl 2)
    have h3 (m : Fin 4) := hT.connection hk i m (show (2 : Fin 4) ≤ 3 by decide)
    have h (j m : Fin 4) := T.connection_swap k i j m x
    ext j
    fin_cases j <;> simp [MetricBundle.forms_form_apply, Fin.sum_univ_four, typeForm, h2, h3,
      h _ 2, h _ 3, hn.form hk]

theorem MetricFrame.IsSurfaceTimesPlane.isParallel_proj (hT : T.IsSurfaceTimesPlane κ) :
    IsParallel F.forms F (PiLp.projₗ 2 (fun _ : Fin 4 => V) 2) where
  turn hk v := by
    obtain ⟨a, b, -, h⟩ := hT.exists_turn_eq hk
    simp [MetricBundle.forms_turn_apply, Fin.sum_univ_four, h]
  form {k x} hk i v := by
    have h2 (m : Fin 4) := hT.connection hk i m (le_refl 2)
    simp [MetricBundle.forms_form_apply, h2]

namespace MetricBundle.HasConstantCurvature

variable {c₁ c₂ : ℝ} {f : M → V} {x : M} (hF : F.HasConstantCurvature n c₁ c₂)
  (hT : T.IsSurfaceTimesPlane κ)
include hF hT

/-- The linearised equation for the forms of one type. -/
theorem sum_valueSymbol_typeForm (hf : F.IsDiffAt f x) :
    ∑ k, valueSymbol V k (F.forms.deriv k (fun y => typeForm n (f y)) x) = 0 ↔
      F.deriv 0 f x = n (F.deriv 1 f x) ∧ F.deriv 2 f x = -n (F.deriv 3 f x) := by
  simp only [(hT.isParallel_typeForm hF.isParallel).deriv hf]
  have h : ∑ k, valueSymbol V k (typeForm n (F.deriv k f x)) = WithLp.toLp 2
      ![F.deriv 2 f x + n (F.deriv 3 f x), n (F.deriv 2 f x + n (F.deriv 3 f x)),
        F.deriv 0 f x - n (F.deriv 1 f x), n (F.deriv 0 f x - n (F.deriv 1 f x))] := by
    ext i
    fin_cases i <;> simp [Fin.sum_univ_four, valueSymbol_apply, symbolMatrix, typeForm,
      hF.apply_apply, sub_eq_add_neg]
  rw [h]
  constructor
  · intro h1
    have h2 (i : Fin 4) := congrArg (fun p : PiLp 2 fun _ : Fin 4 => V => p i) h1
    exact ⟨sub_eq_zero.1 (h2 2), eq_neg_of_add_eq_zero_left (h2 0)⟩
  · rintro ⟨h1, h2⟩
    rw [h1, h2]
    ext i
    fin_cases i <;> simp

variable [BoundarylessManifold I M] [T2Space M] [CompactSpace M] [MeasurableSpace E]
  [BorelSpace E] [MeasurableSpace M] [BorelSpace M]

/-- **The forms in the kernel** are smooth and of one type along the plane. -/
theorem exists_isJet_typeForm (hE : finrank ℝ E = 4) (h1 : c₁ < κ) (h2 : 0 < c₁ + c₂)
    {J : F.forms.jets} (hJ : J ∈ F.formDeformation.ker) : ∃ f, F.IsSmooth f ∧
      F.forms.IsJet J.1 (fun x => typeForm n (f x)) ∧
        ∀ x, F.deriv 0 f x = n (F.deriv 1 f x) ∧ F.deriv 2 f x = -n (F.deriv 3 f x) := by
  obtain ⟨w, hw, hw'⟩ := F.isParallelSymbol_valueSymbol.exists_isJet isDiracSymbol_valueSymbol
    hE (κ := 0) (J := J) isSmooth_zero (by
      rw [show F.forms.diracOperator (valueSymbol V) 0 J = 0 from hJ]
      exact Lp.coeFn_zero _ _ _)
  have hs := hw.isSmooth
  have hc := HasCompactSupport.of_compactSpace w
  have hi (A : (PiLp 2 fun _ : Fin 4 => V) →ₗ[ℝ] V) :
      Integrable (fun x => ‖A (w x)‖ ^ 2) T.volume :=
    (A.toContinuousLinearMap.comp_memLp' (hs.memLp 2 hc)).integrable_norm_pow two_ne_zero
  let p (i : Fin 4) := PiLp.projₗ (𝕜 := ℝ) 2 (fun _ : Fin 4 => V) i
  have h3 := hF.integral_le_forms hT h2.le hs hc
  have h4 : 0 < κ - c₁ := sub_pos.2 h1
  have h5 (x : M) : 0 ≤ (κ - c₁) * (‖w x 0‖ ^ 2 + ‖w x 1‖ ^ 2) + (c₁ + c₂) *
      ‖w x 2 + n (w x 3)‖ ^ 2 := by positivity
  have h6 := (integral_eq_zero_iff_of_nonneg h5 ((((hi (p 0)).add (hi (p 1))).const_mul _).add
    ((hi (p 2 + n ∘ₗ p 3)).const_mul _))).1 (le_antisymm (h3.trans_eq (by simp [hw']))
      (integral_nonneg h5))
  have h7 : w = fun x => typeForm n (w x 2) := by
    refine funext fun x => MetricBundle.eqOn_of_ae_eq isOpen_univ (fun x _ => hs.isSmoothAt x)
      (fun x _ => ((hT.isParallel_typeForm hF.isParallel).isSmooth
        (hT.isParallel_proj.isSmooth hs)).isSmoothAt x) ?_ (mem_univ x)
    filter_upwards [h6] with x hx _
    obtain ⟨e1, e2⟩ := (add_eq_zero_iff_of_nonneg (by positivity) (by positivity)).1 hx
    obtain ⟨e3, e4⟩ := (add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).1
      ((mul_eq_zero.1 e1).resolve_left h4.ne')
    have e5 := congrArg n
      (norm_eq_zero.1 (sq_eq_zero_iff.1 ((mul_eq_zero.1 e2).resolve_left h2.ne')))
    rw [map_add, hF.apply_apply, map_zero, ← sub_eq_add_neg, sub_eq_zero] at e5
    ext i
    fin_cases i
    · exact norm_eq_zero.1 (sq_eq_zero_iff.1 e3)
    · exact norm_eq_zero.1 (sq_eq_zero_iff.1 e4)
    · rfl
    · exact e5.symm
  have h8 : F.IsSmooth fun x => w x 2 := hT.isParallel_proj.isSmooth hs
  refine ⟨_, h8, h7 ▸ hw, fun x => ?_⟩
  rw [← hF.sum_valueSymbol_typeForm hT (h8.isDiffAt x), ← h7, hw' x]
  rfl

/-- **The kernel** is the space of the solutions of the equations. -/
theorem exists_equiv_ker (hE : finrank ℝ E = 4) (h1 : c₁ < κ) (h2 : 0 < c₁ + c₂)
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    {f : W →ₗ[ℝ] M → V} (hf : Function.Injective f) (hf' : ∀ g, (∃ w, f w = g) ↔ F.IsSmooth g ∧
      ∀ x, F.deriv 0 g x = n (F.deriv 1 g x) ∧ F.deriv 2 g x = -n (F.deriv 3 g x)) :
    ∃ e : W ≃L[ℝ] F.formDeformation.ker, ∀ w,
      F.forms.jetValue (e w).1 =ᵐ[T.volume] fun x => typeForm n (f w x) := by
  have hP := hT.isParallel_typeForm hF.isParallel
  have h3 (w : W) := (hf' (f w)).1 ⟨w, rfl⟩
  choose J hJ using fun w =>
    (hP.isSmooth (h3 w).1).exists_isJet (HasCompactSupport.of_compactSpace _)
  have h4 (w : W) : J w ∈ F.formDeformation.ker := by
    refine Lp.ext (((hJ w).coeFn_diracOperator _).trans (Filter.EventuallyEq.trans ?_
      (Lp.coeFn_zero _ _ _).symm))
    exact .of_forall fun x => (hF.sum_valueSymbol_typeForm hT ((h3 w).1.isDiffAt x)).2 ((h3 w).2 x)
  let Φ : W →ₗ[ℝ] F.forms.jets :=
    { toFun := J
      map_add' := fun w v => Subtype.ext <| (hJ (w + v)).eq (by simpa using (hJ w).add (hJ v))
      map_smul' := fun c w => Subtype.ext <| (hJ (c • w)).eq (by simpa using (hJ w).smul c) }
  have h5 : Function.Injective (Φ.codRestrict F.formDeformation.ker h4) := fun w v h =>
    hf <| funext fun x => by
      have h6 : J w = J v := congrArg Subtype.val h
      exact congrArg (fun p : PiLp 2 fun _ : Fin 4 => V => p 2)
        (congrFun ((hJ w).section_eq (h6 ▸ hJ v)) x)
  have h6 : Function.Surjective (Φ.codRestrict F.formDeformation.ker h4) := fun K => by
    have h7 := hF.exists_isJet_typeForm hT hE h1 h2 K.2
    obtain ⟨g, hg, hK, hg'⟩ := h7
    have h8 := (hf' g).2 ⟨hg, hg'⟩
    obtain ⟨w, rfl⟩ := h8
    exact ⟨w, Subtype.ext (Subtype.ext ((hJ w).eq hK))⟩
  exact ⟨(LinearEquiv.ofBijective _ ⟨h5, h6⟩).toContinuousLinearEquiv, fun w => (hJ w).fst_ae_eq⟩

end MetricBundle.HasConstantCurvature

end FurtherProofs.InstantonKnot
