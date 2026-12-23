/-
The kernels of the linearised problems of families of metrics and perturbations over orbifolds are
smooth.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Metrics.CurvatureForm
import Canon.Lemmas.FurtherProofs.Orbifold.Equation.Pointwise
import Canon.Lemmas.FurtherProofs.Orbifold.Linear.FieldOperator
import Canon.Lemmas.FurtherProofs.Orbifold.Metrics.SliceZero
import Canon.Lemmas.FurtherProofs.Orbifold.PointIndex.FarOut
import Canon.Lemmas.FurtherProofs.Orbifold.Regularity.Derivative
import Canon.Lemmas.FurtherProofs.Orbifold.Regularity.SliceZero
import Canon.Lemmas.FurtherProofs.Orbifold.Regularity.SmoothJet
import Canon.Lemmas.FurtherProofs.Orbifold.Universal.Multiples

/-!
# Smooth kernels, over an orbifold

The linearised problem of a family of metrics and perturbations is an operator of Dirac type for one
of the metrics, together with the derivative of the equation in the parameters, which is smooth.  So
its kernel consists of parameters and smooth forms.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.isSmoothFamily_equation`: the equation for the
  metrics of a smooth family.
* `FurtherProofs.Orbifold.Perturbation.exists_isJet_of_sliceDeriv`: solutions of the
  linearised equation are smooth.
* `FurtherProofs.Orbifold.Family.exists_isJet_of_apply_eq_zero`: the kernel of the linearised
  problem.
-/

open scoped Manifold ContDiff Quaternion Topology ENNReal NNReal
open Set Manifold MeasureTheory Filter Module
open FurtherProofs.PropertyP (FormSpace formBracket rotated selfDual)

noncomputable section

namespace FurtherProofs.Orbifold

open InstantonKnot (ImaginaryForm imaginaryPart imaginaryPart_toForm isDiracSymbol_valueSymbol
  toForm valueSymbol)
open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {Λ Φ : Type*} [NormedAddCommGroup Λ]
  [NormedSpace ℝ Λ]

section Manifold

variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {T : InstantonKnot.MetricFrame I M 4} {F : InstantonKnot.QuaternionBundle T} {A : M → FormSpace}
  {x : M}

/-- The equation for another metric in a gauge. -/
private theorem read_equation (G : T.Stretch) (k : T.Index) (hA : F.forms.IsSmoothAt A x) :
    F.values.read k (F.theory.equation G A) x = WithLp.toLp 2 (Fin.cons 0 fun i => selfDual
      (rotated (G.turned k x) fun a b => F.forms.forms.read k (F.curvatureForm A) x a b) i) := by
  set Ω : Fin 4 → Fin 4 → ℍ[ℝ] := fun a b => F.turn k x (F.curvature A a b x)
  have h1 : (fun a b => F.forms.forms.read k (F.curvatureForm A) x a b) =
      rotated (T.turn k x) Ω := by
    funext a b
    have h1 : F.forms.forms.read k (F.curvatureForm A) x a =
      ∑ p, T.turn k x a p • F.forms.turn k x (F.curvatureForm A x p) := rfl
    have h2 (p : Fin 4) : F.forms.turn k x (F.curvatureForm A x p) b =
      ∑ q, T.turn k x b q • F.turn k x (F.curvature A p q x) := rfl
    rw [h1]
    simp only [WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, h2, Finset.smul_sum, smul_smul]
    rfl
  have h2 : (fun a b => F.turn k x ((F.stretch G).curvature (G.components A) a b x)) =
      rotated (G.toFun x) Ω := by
    funext a b
    rw [F.curvature_stretch G hA]
    simp only [rotated, map_sum, map_smul]
    rfl
  rw [h1, PropertyP.rotated_rotated, G.turned_mul_turn, ← PropertyP.rotated_rotated, ← h2]
  ext i : 1
  refine (F.values_turn_apply k x _ i).trans (Fin.cases ?_ (fun i => ?_) i)
  · simp [PropertyP.valueTurn, Pi.single_apply]
  · have h := PropertyP.selfDual_rotated_eq (T.turn_mem k x)
      (F := fun p q => F.turn k x ((F.stretch G).curvature (G.components A) p q x))
      (fun p q => by rw [(F.stretch G).curvature_swap, map_neg]) i
    have h3 (j : Fin 3) : selfDual
        (fun p q => F.turn k x ((F.stretch G).curvature (G.components A) p q x)) j =
          F.turn k x ((F.stretch G).selfDualCurvature (G.components A) j x) :=
      (map_add (F.turn k x) _ _).symm
    simp only [h3] at h
    refine Eq.trans ?_ h.symm
    simp [PropertyP.valueTurn, Fin.sum_univ_succ]

/-- The equation for the metrics of a smooth family on a manifold. -/
private theorem isSmoothFamily_equation_of_manifold [BoundarylessManifold I M] {G : Λ → T.Stretch}
    (hG : InstantonKnot.MetricFrame.IsSmoothFamily G) (hA : F.forms.IsSmooth A) :
    F.values.IsSmoothFamily univ fun l => F.theory.equation (G l) A := fun k => by
  have h1 (i j : Fin 4) : ContMDiffOn (𝓘(ℝ, Λ).prod I) 𝓘(ℝ, ℍ[ℝ]) ∞
      (fun z : Λ × M => F.forms.forms.read k (F.curvatureForm A) z.2 i j)
        (univ ×ˢ T.source k) := by
    have h := (InstantonKnot.QuaternionBundle.isSmooth_curvatureForm hA k).comp
      (I := 𝓘(ℝ, Λ).prod I) (M := Λ × M) (s := univ ×ˢ T.source k) contMDiff_snd.contMDiffOn
        fun _ hz => hz.2
    exact ((PiLp.proj 2 (fun _ : Fin 4 => ℍ[ℝ]) j : _ →L[ℝ] ℍ[ℝ]).comp
      (PiLp.proj 2 (fun _ : Fin 4 => FormSpace) i : _ →L[ℝ] FormSpace)).contMDiff.comp_contMDiffOn h
  have h2 (i j : Fin 4) : ContMDiffOn (𝓘(ℝ, Λ).prod I) 𝓘(ℝ, ℍ[ℝ]) ∞
      (fun z : Λ × M => rotated ((G z.1).turned k z.2)
        (fun a b => F.forms.forms.read k (F.curvatureForm A) z.2 a b) i j) (univ ×ˢ T.source k) :=
    contMDiffOn_finsetSum fun a _ => contMDiffOn_finsetSum fun b _ =>
      ((hG k i a).mul (hG k j b)).smul (h1 a b)
  have h3 : ContMDiffOn (𝓘(ℝ, Λ).prod I) 𝓘(ℝ, FormSpace) ∞ (fun z : Λ × M =>
      (WithLp.toLp 2 (Fin.cons 0 fun i => selfDual (rotated ((G z.1).turned k z.2) fun a b =>
        F.forms.forms.read k (F.curvatureForm A) z.2 a b) i) : FormSpace)) (univ ×ˢ T.source k) :=
    (PiLp.contDiff_toLp (n := ∞)).contMDiff.comp_contMDiffOn (contMDiffOn_pi_space.2
      (Fin.cases contMDiffOn_const fun i => (h2 _ _).add (h2 _ _)))
  exact h3.congr fun z _ => read_equation (G z.1) k (hA.isSmoothAt z.2)

end Manifold

variable {X : Type*} [TopologicalSpace X] [OrbifoldSpace I X] {T : MetricFrame I X 4}
  {F : QuaternionBundle T} {A a : X → FormSpace} {x : X}

namespace QuaternionBundle

/-- **The equation of anti-self-duality for the metrics of a smooth family** is a smooth family. -/
theorem isSmoothFamily_equation [I.Boundaryless] {G : Λ → T.Stretch}
    (hG : MetricFrame.IsSmoothFamily G) (hA : F.forms.IsSmooth A) :
    F.values.IsSmoothFamily univ fun l => F.theory.equation (G l) A := by
  have h (l : Λ) : F.theory.equation (G l) A ∘ proj =
      F.onCover.theory.equation (G l).cover (A ∘ proj) := by
    have h1 (y : Cover I X) : (F.stretch (G l)).forms.IsDiffAt ((G l).components A) (proj y) :=
      ((F.toMetricBundle.isSmoothAt_components (G l)).2 (hA.isSmoothAt _)).isDiffAt
    exact funext fun y => PiLp.ext (Fin.cases rfl fun i => (selfDualCurvature_proj (h1 y) i).symm)
  have h1 := isSmoothFamily_equation_of_manifold (F := F.onCover) hG hA
  simp only [← h] at h1
  exact h1

end QuaternionBundle

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace X] [BorelSpace X]

namespace Family

/-- **The equation for one connection** depends smoothly on the parameter. -/
theorem isSmoothFamily_equation [I.Boundaryless] (P : Family F Λ)
    {c : Λ → (X → FormSpace) → Φ} (hA : F.IsConnection A) :
    F.values.IsSmoothFamily univ fun l => (P.problem c).equation (l, A) :=
  (QuaternionBundle.isSmoothFamily_equation P.isSmoothFamily_metric hA.1).add
    (((P.fixedTerm.isSmooth hA).isSmoothFamily).add (MetricBundle.IsSmoothFamily.sum fun m _ =>
      MetricBundle.IsSmoothFamily.smul (P.contDiff_coefficient m).contDiffOn
        ((P.localTerm m).isSmooth hA).isSmoothFamily))

end Family

variable [I.Boundaryless] [T2Space X]

/-- **Solutions of the linearised equation are smooth**, also for smooth right sides. -/
theorem Perturbation.exists_isJet_of_sliceDeriv {P : Perturbation F} (hE : finrank ℝ E = 4)
    (hA : F.IsConnection A) (hb : ∃ K, ∀ x, ‖A x‖ ≤ K) {C : ℝ≥0}
    (hC : F.imaginaryForms.IsEmbedded C) {J : F.imaginaryForms.jets} {h : X → FormSpace}
    (hh : F.values.IsSmooth h) (hJ : ∀ᵐ x ∂T.volume, toForm (P.sliceDeriv hA hb hC 0 J x) = h x) :
    ∃ w, F.imaginaryForms.IsJet J.1 w := by
  have hF : IsParallelPairing F.forms F.forms F.values
      (0 : FormSpace →ₗ[ℝ] FormSpace →ₗ[ℝ] FormSpace) :=
    ⟨fun _ _ _ => by simp, fun _ _ _ _ => by simp⟩
  have hloc := IsParallel.isLocalJet (L := (toForm (n := 4)).toContinuousLinearMap)
    QuaternionBundle.isParallel_toForm (MetricBundle.isLocalJet_jet J)
  set p := P.valueDeriv hA hC (F.imaginaryForms.jetValue J) with hp
  have h0 : P.sliceDeriv hA hb hC 0 J = F.deformationOperator hA hb J + p := by
    rw [hp, valueDeriv_jetValue]
    simp [sliceDeriv]
  obtain ⟨b, hb', hab⟩ := hloc.exists_isSmooth hE F.isParallelSymbol_valueSymbol
    isDiracSymbol_valueSymbol (Z := fun x => formBracket (A x)) (q := 0)
    (κ := fun x => h x - toForm (p x)) (fun x u hu =>
      F.onCover.isParallelPairing_formBracket.isSmoothAt
        (InstantonKnot.MetricBundle.IsSmooth.isSmoothAt hA.1 x) hu) hF (by
      filter_upwards [hJ, Lp.coeFn_add (F.deformationOperator hA hb J) p,
        QuaternionBundle.toForm_deformationOperator_apply hA hb J] with x h1 h2 h3
      rw [h0, h2, Pi.add_apply, map_add, h3] at h1
      rw [← h1]
      simp) fun m hm => (hh.memLoc _).sub (QuaternionBundle.isParallel_toForm_values.memLoc
        (memLoc_valueDeriv hA hC ((QuaternionBundle.isParallel_imaginaryPart.memLoc hm).congr_ae
          (ae_of_all _ fun x => imaginaryPart_toForm _))))
  have h1 : F.imaginaryForms.jetValue J =ᵐ[T.volume] fun x => imaginaryPart (b x) :=
    hab.mono fun x hx => (imaginaryPart_toForm _).symm.trans (congrArg imaginaryPart hx)
  have h2 : F.imaginaryForms.IsSmooth fun x => imaginaryPart (b x) :=
    QuaternionBundle.isParallel_imaginaryPart.isSmooth hb'
  exact ⟨_, h2, h1, ((MetricBundle.isLocalJet_jet J).congr h1 (ae_eq_refl _)).ae_eq h2.isLocalJet⟩

/-- **Solutions of the linearised equation for another metric** are smooth. -/
private theorem Perturbation.exists_isJet_of_components {Q : Perturbation F} {G : T.Stretch}
    {K : Set X} (hK : IsCompact K) (h1 : ∀ x ∉ K, G.toFun x = 1) (hA : F.theory.IsField A) {C : ℝ≥0}
    (hC : F.imaginaryForms.IsEmbedded C)
    {D : F.imaginaryForms.jets →L[ℝ] Lp (ImaginaryForm 4) 2 T.volume}
    (hD : ∀ (J : F.imaginaryForms.jets) (w : X → ImaginaryForm 4), F.imaginaryForms.IsJet J.1 w →
      ∀ᵐ x ∂T.volume, toForm (D J x) = (F.stretch G).deformation (G.components A)
        (G.components fun y => toForm (w y)) x + Q.deriv A (fun y => toForm (w y)) x)
    {J : F.imaginaryForms.jets} {κ : X → FormSpace} (hκ : F.values.IsSmooth κ)
    (hJ : ∀ᵐ x ∂T.volume, toForm (D J x) = κ x) : ∃ w, F.imaginaryForms.IsJet J.1 w := by
  obtain _ | _ := isEmpty_or_nonempty X
  · exact ⟨0, MetricBundle.isSmooth_zero, ae_of_all _ isEmptyElim, ae_of_all _ isEmptyElim⟩
  obtain ⟨⟨B, hB⟩, B', hB'⟩ := F.exists_isJetField_formMap hK h1
  obtain ⟨e, he, he'⟩ := F.exists_jetEquiv_formMap hK h1
  have hC' := hB.isEmbedded hB' G.formMap_inv_formMap G.formMap_formMap_inv hC
  obtain ⟨v, -, hv⟩ := PropertyP.exists_lpMap (W := ImaginaryForm 4) hB.volume_le hB.one_le
    (B := fun _ => ContinuousLinearMap.id ℝ (ImaginaryForm 4)) aestronglyMeasurable_const (b := 1)
      fun _ => ContinuousLinearMap.norm_id_le
  have hac := hB.absolutelyContinuous
  have hA₁ := (F.isConnection_components G).2 hA.1
  have hb₁ : ∃ K, ∀ x, ‖G.components A x‖ ≤ K := by
    obtain ⟨D, hD⟩ := G.exists_enorm_components_le ℍ[ℝ] hK h1
    obtain ⟨N, hN⟩ := hA.2
    refine ⟨D * N, fun x => ?_⟩
    have h2 := hD A x
    simp only [enorm_eq_nnnorm] at h2
    exact (show ‖G.components A x‖ ≤ D * ‖A x‖ by exact_mod_cast h2).trans (by gcongr; exact hN x)
  set S := (Q.stretch hK h1).sliceDeriv hA₁ hb₁ hC' 0 with hS
  have key (J : F.imaginaryForms.jets) : v (D J) = S (e J) := by
    refine MetricBundle.jets_induction (P := fun J => v (D J) = S (e J))
      (isClosed_eq (by fun_prop) (by fun_prop)) (fun J w _ hJ => Lp.ext ?_) J
    have h3 : (fun y => toForm (G.formMap y (w y))) = G.components fun y => toForm (w y) :=
      funext fun y => (G.toForm_formMap y (w y)).trans
        (G.componentMap_apply (fun y => toForm (w y)) y)
    have h4 := Perturbation.toForm_sliceDeriv (P := Q.stretch hK h1) hA₁ hb₁ hC' (he J w hJ)
    rw [h3] at h4
    have h5 := Q.stretch_deriv hK h1 A fun y => toForm (w y)
    filter_upwards [hac.ae_le (hD J w hJ), hv (D J), h4] with x h6 h7 h8
    exact toForm.injective ((congrArg toForm h7).trans (h6.trans
      (h8.trans (congrArg (_ + ·) (congrFun h5 x))).symm))
  obtain ⟨w, hw⟩ := Perturbation.exists_isJet_of_sliceDeriv (P := Q.stretch hK h1) (h := κ)
    T.finrank_eq hA₁ hb₁ hC' (J := e J) hκ (by
      filter_upwards [hac.ae_le hJ, hv (D J)] with x h4 h5
      exact (congrArg (fun f : Lp (ImaginaryForm 4) 2 (T.stretch G).volume => toForm (f x))
        (key J).symm).trans ((congrArg toForm h5).trans h4))
  have h4 := he' _ w hw
  rw [e.symm_apply_apply] at h4
  exact ⟨_, h4⟩

omit [T2Space X] in
/-- **The derivative of the equation with gauge fixing** in the direction of a form. -/
private theorem Family.hasDerivAt_equation {P : Family F Λ} {l : Λ} {Q : Perturbation F}
    (hQ : Q.toFun = P.term l) {c : Λ → (X → FormSpace) → Φ} (hA : F.IsConnection A)
    (ha : F.IsConnection a) (h : Q.majorant.toFun (fun y => ‖a y‖ₑ) x ≠ ⊤) :
    HasDerivAt (fun s : ℝ => (P.problem c).sliceEquation (l, A) (s • (0, a)) x)
      ((F.stretch (P.metric l)).deformation ((P.metric l).components A)
        ((P.metric l).components a) x + Q.deriv A a x) 0 := by
  set G := P.metric l
  set D := (F.stretch G).deformation (G.components A) (G.components a) x
  set B := formBracket (G.components a x) (G.components a x)
  have h1 (s : ℝ) : (P.problem c).sliceEquation (l, A) (s • (0, a)) x =
      F.theory.equation G A x + s • D + (s * s) • ((1 / 2 : ℝ) • B) + Q.toFun (A + s • a) x := by
    have h2 := QuaternionBundle.equation_add_fixing G (hA.1.isSmoothAt x)
      ((ha.const_smul s).1.isSmoothAt x)
    have h3 : F.theory.fixing G A (s • a) x + F.theory.equation G (A + s • a) x =
        F.theory.equation G A x + s • D + (s * s) • ((1 / 2 : ℝ) • B) := by
      rw [add_comm, h2, G.components_smul, QuaternionBundle.deformation_const_smul _ _
        (((F.isConnection_components G).2 ha).1.isDiffAt x), Pi.smul_apply, map_smul, map_smul,
        _root_.smul_apply]
      module
    have h4 : (P.problem c).sliceEquation (l, A) (s • (0, a)) x =
        F.theory.equation (P.metric (l + s • 0)) (A + s • a) x + P.term (l + s • 0) (A + s • a) x +
          F.theory.fixing G A (s • a) x := rfl
    rw [h4, smul_zero, add_zero, ← h3, hQ]
    abel
  have h2 := ((((hasDerivAt_id (0 : ℝ)).smul_const D).const_add (F.theory.equation G A x)).add
    (((hasDerivAt_id (0 : ℝ)).mul (hasDerivAt_id (0 : ℝ))).smul_const ((1 / 2 : ℝ) • B))).add
      (Perturbation.hasDerivAt_toFun hA ha x h)
  refine (h2.congr_of_eventuallyEq (.of_forall h1)).congr_deriv ?_
  simp

variable [NormedAddCommGroup Φ] [NormedSpace ℝ Φ] {P : Family F Λ} {c : Λ → (X → FormSpace) → Φ}
  {l₀ : Λ} {L : Λ × F.imaginaryForms.jets →L[ℝ] Lp (ImaginaryForm 4) 2 T.volume × Φ}

omit [T2Space X] in
/-- The linearised problem in the direction of a parameter. -/
private theorem Family.linearization_apply_inl (hA : F.IsConnection A)
    (hL : (P.problem c).IsLinearization (l₀, A) L) (l : Λ) : ∀ᵐ x ∂T.volume,
      toForm ((L (l, 0)).1 x) = fderiv ℝ (fun q => (P.problem c).equation (q, A) x) l₀ l := by
  filter_upwards [(hL l 0 0 .zero).1] with x hx
  have h1 : DifferentiableAt ℝ (fun q => (P.problem c).equation (q, A) x) l₀ :=
    (((P.isSmoothFamily_equation (c := c) hA).contDiffOn x).contDiffAt univ_mem).differentiableAt
      (by simp)
  have h2 : HasDerivAt (fun s : ℝ => l₀ + s • l) l 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const l).const_add l₀
  have h3 : HasFDerivAt (fun q => (P.problem c).equation (q, A) x)
      (fderiv ℝ (fun q => (P.problem c).equation (q, A) x) l₀) (l₀ + (0 : ℝ) • l) := by
    rw [zero_smul, add_zero]
    exact h1.hasFDerivAt
  refine hx.unique ((h3.comp_hasDerivAt (0 : ℝ) h2).congr_of_eventuallyEq (.of_forall fun s => ?_))
  have h4 : (s • fun y => toForm ((0 : X → ImaginaryForm 4) y)) = (0 : X → FormSpace) := by
    funext y
    simp
  have h5 : (P.metric l₀).components (0 : X → FormSpace) = 0 := by
    simpa using (P.metric l₀).components_smul (0 : X → FormSpace) 0
  have h6 : F.theory.fixing (P.metric l₀) A 0 x = 0 := by
    rw [QuaternionBundle.fixing_eq, h5, QuaternionBundle.deformation_eq_zero _ .rfl, map_zero]
  refine (congrArg (fun a => (P.problem c).equation (l₀ + s • l, A + a) x +
    F.theory.fixing (P.metric l₀) A a x) h4).trans ?_
  rw [h6, add_zero, add_zero]
  rfl

variable (P) in
/-- **The kernel of the linearised problem of a family is smooth.** -/
theorem Family.exists_isJet_of_apply_eq_zero {C : ℝ≥0} (hA : F.theory.IsField A)
    (hC : F.imaginaryForms.IsEmbedded C) (hL : (P.problem c).IsLinearization (l₀, A) L) {l : Λ}
    {J : F.imaginaryForms.jets} (h : (L (l, J)).1 = 0) : ∃ w, F.imaginaryForms.IsJet J.1 w := by
  obtain ⟨Q, -, hQ, -⟩ := P.exists_perturbation l₀
  have h1 : (L (0, J)).1 = -(L (l, 0)).1 := by
    have h3 : L (l, J) = L (l, 0) + L (0, J) := by
      rw [← map_add, Prod.mk_add_mk, add_zero, zero_add]
    rw [h3, Prod.fst_add] at h
    exact eq_neg_of_add_eq_zero_right h
  refine Perturbation.exists_isJet_of_components (Q := Q) P.isCompact_core
    (fun x hx => P.metric_eq_one l₀ hx) hA hC (D := .fst ℝ _ _ ∘L L ∘L .inr ℝ _ _) (J := J)
    (κ := -fun x => fderiv ℝ (fun q => (P.problem c).equation (q, A) x) l₀ l)
    (fun J w hJ => ?_) (MetricBundle.IsSmooth.neg
      (((P.isSmoothFamily_equation (c := c) hA.1).fderiv isOpen_univ l).isSmooth (mem_univ l₀))) ?_
  · have ha := QuaternionBundle.isConnection_toForm (F := F) hJ.isSmooth
    have h2 : eLpNorm (fun y => toForm (w y)) 2 T.volume ≠ ⊤ := by
      rw [eLpNorm_congr_norm_ae (ae_of_all _ fun x => toForm.norm_map (w x)),
        ← eLpNorm_congr_ae hJ.fst_ae_eq]
      exact Lp.eLpNorm_ne_top _
    filter_upwards [(hL 0 J w hJ).1, Perturbation.ae_majorant_ne_top (P := Q) ha.1 h2] with x h6 h7
    exact h6.unique (Family.hasDerivAt_equation hQ hA.1 ha h7)
  · show ∀ᵐ x ∂T.volume, toForm ((L (0, J)).1 x) = _
    rw [h1]
    filter_upwards [Family.linearization_apply_inl hA.1 hL l, Lp.coeFn_neg (L (l, 0)).1]
      with x h4 h6
    rw [h6, Pi.neg_apply, map_neg, h4]
    rfl

end FurtherProofs.Orbifold
