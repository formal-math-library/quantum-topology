/-
Equations over manifolds and over orbifolds.
-/
import Canon.Lemmas.FloerAnalysis.CR.FredholmOperations
import Canon.Lemmas.FurtherProofs.InstantonKnot.Count.Regular
import Canon.Lemmas.FurtherProofs.InstantonKnot.Metrics.Perturbation
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.Fields
import Canon.Lemmas.FurtherProofs.Orbifold.Count.Regular
import Canon.Lemmas.FurtherProofs.Orbifold.Plain.Connections
import Canon.Lemmas.FurtherProofs.Orbifold.Metrics.Perturbation
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.Fields

/-!
# Equations over manifolds and orbifolds

If an orbifold of dimension four with a bundle is a manifold with a bundle, then the solutions of
the equation of anti-self-duality with the same perturbation and the same conditions are the same.
So are the linearised equations and the numbers of solutions.

## Main definition

* `FurtherProofs.Orbifold.Problem.IsPlain Q P`: the same problem over an orbifold and over a
  manifold.

## Main results

* `FurtherProofs.Orbifold.Problem.IsPlain.solutions_eq`: the solutions.
* `FurtherProofs.Orbifold.Problem.IsPlain.fieldOperator_apply`: the linearised equations.
* `FurtherProofs.Orbifold.Problem.IsPlain.isRegularTo`: regular problems.
* `FurtherProofs.Orbifold.Problem.IsPlain.number_eq`: the numbers of solutions.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter Manifold MeasureTheory
open FurtherProofs.InstantonKnot (ImaginaryForm toForm)
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [ChartedSpace H M] [IsManifold I ∞ M]
  {T : MetricFrame I M 4} {S : InstantonKnot.MetricFrame I M 4} {F : QuaternionBundle T}
  {G : InstantonKnot.QuaternionBundle S}

namespace MetricBundle.IsPlain

variable (h : F.toMetricBundle.IsPlain G.toMetricBundle) {A a : M → FormSpace}
include h

theorem isField_iff : F.theory.IsField A ↔ G.theory.IsField A :=
  and_congr_left fun _ => h.isConnection_iff

omit h [ChartedSpace H M] [IsManifold I ∞ M] [I.Boundaryless] in
private theorem components_one : (1 : T.Stretch).components a = a :=
  funext fun _ => MetricFrame.Stretch.components_of_eq_one _ _ rfl

omit h [OrbifoldSpace I M] [FiniteDimensional ℝ E] [I.Boundaryless] in
private theorem components_one' : (1 : S.Stretch).components a = a :=
  funext fun _ => InstantonKnot.MetricFrame.Stretch.components_of_eq_one _ _ rfl

omit h [ChartedSpace H M] [IsManifold I ∞ M] in
private theorem isConnection_stretch (hA : F.IsConnection A) : (F.stretch 1).IsConnection A := by
  have h1 := (QuaternionBundle.isConnection_components (F := F) (G := 1)).2 hA
  rwa [components_one] at h1

theorem equation_eq (hA : F.IsConnection A) : F.theory.equation 1 A = G.theory.equation 1 A := by
  have h1 : (F.stretch 1).curvature A = (G.stretch 1).curvature A :=
    IsPlain.curvature_eq (F := F.stretch 1) (G := G.stretch 1) h.stretch_one
      (isConnection_stretch hA)
  funext x
  refine congrArg (fun f => (WithLp.toLp 2 (Fin.cons (α := fun _ => ℍ[ℝ]) 0 f) : FormSpace))
    (funext fun i => ?_)
  show (F.stretch 1).selfDualCurvature ((1 : T.Stretch).components A) i x =
    (G.stretch 1).selfDualCurvature ((1 : S.Stretch).components A) i x
  rw [components_one, components_one', QuaternionBundle.selfDualCurvature, h1]
  rfl

theorem fixing_eq (ha : F.IsConnection a) :
    F.theory.fixing 1 A a = G.theory.fixing 1 A a := by
  have h1 : (F.stretch 1).divergence a = (G.stretch 1).divergence a :=
    h.stretch_one.divergence_eq (isConnection_stretch ha).1
  funext x
  refine congrArg (fun p => (WithLp.toLp 2 (Fin.cons (α := fun _ => ℍ[ℝ]) p 0) : FormSpace)) ?_
  show (F.stretch 1).divergence ((1 : T.Stretch).components a) x +
    ∑ k, ⁅(1 : T.Stretch).components A x k, (1 : T.Stretch).components a x k⁆ =
      (G.stretch 1).divergence ((1 : S.Stretch).components a) x +
        ∑ k, ⁅(1 : S.Stretch).components A x k, (1 : S.Stretch).components a x k⁆
  simp only [components_one, components_one']
  exact congrArg (· + _) (congrFun h1 x)

end MetricBundle.IsPlain

variable {Λ Φ : Type*}

/-- The problem `Q` over an orbifold is the problem `P` over a manifold, for the metric of the
frames themselves. -/
structure Problem.IsPlain (Q : Problem F.theory Λ Φ) (P : InstantonKnot.Problem G.theory Λ Φ) :
    Prop where
  metric_eq_one (l : Λ) : Q.metric l = 1
  metric_eq_one' (l : Λ) : P.metric l = 1
  term_eq (l : Λ) {A : M → FormSpace} : F.IsConnection A → Q.term l A = P.term l A
  condition_eq (l : Λ) {A : M → FormSpace} : F.IsConnection A → Q.condition l A = P.condition l A

namespace Problem.IsPlain

variable {Q : Problem F.theory Λ Φ} {P : InstantonKnot.Problem G.theory Λ Φ} (hQ : Q.IsPlain P)
  (h : F.toMetricBundle.IsPlain G.toMetricBundle) {z : Λ × (M → FormSpace)}
include hQ h

theorem equation_eq (hz : F.IsConnection z.2) : Q.equation z = P.equation z := by
  funext x
  rw [equation, InstantonKnot.Problem.equation, hQ.metric_eq_one, hQ.metric_eq_one',
    h.equation_eq hz, hQ.term_eq z.1 hz]

/-- **The solutions** are the same. -/
theorem isSolution_iff [Zero Φ] : Q.IsSolution z ↔ P.IsSolution z := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h.isField_iff.1 h1, hQ.equation_eq h h1.1 ▸ h2, hQ.condition_eq z.1 h1.1 ▸ h3⟩
  · rintro ⟨h1, h2, h3⟩
    have h4 := h.isField_iff.2 h1
    exact ⟨h4, (hQ.equation_eq h h4.1).trans h2, (hQ.condition_eq z.1 h4.1).trans h3⟩

theorem solutions_eq [Zero Φ] (K : Set (Λ × (M → FormSpace))) : Q.solutions K = P.solutions K :=
  Set.ext fun _ => and_congr_left' (hQ.isSolution_iff h)

end Problem.IsPlain

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] [SigmaCompactSpace M]
  [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [NormedAddCommGroup Φ] [NormedSpace ℝ Φ]

/-- Sums over the classes of equal equivalence relations. -/
private theorem finsum_quotient_congr {α : Type*} {A B : Set α} (hAB : A = B) {r : Setoid A}
    {s : Setoid B} {f g : α → ℤ} (hrs : ∀ x y (hx : x ∈ A) (hy : y ∈ A) (hx' : x ∈ B) (hy' : y ∈ B),
      r ⟨x, hx⟩ ⟨y, hy⟩ ↔ s ⟨x, hx'⟩ ⟨y, hy'⟩) (hfg : ∀ x ∈ A, f x = g x) :
    ∑ᶠ c : Quotient r, f c.out.1 = ∑ᶠ c : Quotient s, g c.out.1 := by
  subst hAB
  obtain rfl : r = s := Setoid.ext fun x y => hrs x y x.2 y.2 x.2 y.2
  exact finsum_congr fun c => hfg _ c.out.2

omit [TopologicalSpace M] in
/-- Equal measures have the same null sets. -/
private theorem ae_congr {μ ν : Measure M} (h : μ = ν) {p q : M → Prop}
    (hpq : ∀ x, p x ↔ q x) : (∀ᵐ x ∂μ, p x) ↔ ∀ᵐ x ∂ν, q x := by
  subst h
  simp only [hpq]

/-- The linearised problems over the orbifold as ones over the manifold. -/
def MetricBundle.IsPlain.operators (h : F.toMetricBundle.IsPlain G.toMetricBundle) (Λ Φ : Type*)
    [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [NormedAddCommGroup Φ] [NormedSpace ℝ Φ] :
    (Λ × F.imaginaryForms.jets →L[ℝ] Lp (ImaginaryForm 4) 2 T.volume × Φ) ≃L[ℝ]
      (Λ × G.imaginaryForms.jets →L[ℝ] Lp (ImaginaryForm 4) 2 S.volume × Φ) :=
  ((ContinuousLinearEquiv.refl ℝ Λ).prodCongr
    h.imaginaryForms.jetEquiv.toContinuousLinearEquiv).arrowCongr
      ((h.imaginaryForms.lpEquiv (ImaginaryForm 4)).toContinuousLinearEquiv.prodCongr (.refl ℝ Φ))

theorem MetricBundle.IsPlain.operators_apply (h : F.toMetricBundle.IsPlain G.toMetricBundle)
    (L : Λ × F.imaginaryForms.jets →L[ℝ] Lp (ImaginaryForm 4) 2 T.volume × Φ) (l : Λ)
    (J : F.imaginaryForms.jets) : h.operators Λ Φ L (l, h.imaginaryForms.jetEquiv J) =
      (h.imaginaryForms.lpEquiv _ (L (l, J)).1, (L (l, J)).2) := by
  rw [MetricBundle.IsPlain.operators, ContinuousLinearEquiv.arrowCongr_apply]
  simp

namespace Problem.IsPlain

variable {Q : Problem F.theory Λ Φ} {P : InstantonKnot.Problem G.theory Λ Φ} (hQ : Q.IsPlain P)
  (h : F.toMetricBundle.IsPlain G.toMetricBundle) {z : Λ × (M → FormSpace)}
  {L : Λ × F.imaginaryForms.jets →L[ℝ] Lp (ImaginaryForm 4) 2 T.volume × Φ}
include hQ h

omit [SigmaCompactSpace M] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [NormedSpace ℝ Λ] [NormedAddCommGroup Φ] [NormedSpace ℝ Φ] in
private theorem sliceEquation_eq (hz : F.IsConnection z.2) {y : Λ × (M → FormSpace)}
    (hy : F.IsConnection y.2) : Q.sliceEquation z y = P.sliceEquation z y := by
  have h1 : F.IsConnection (z + y).2 := hz.add hy
  funext x
  rw [InstantonKnot.Problem.sliceEquation, sliceEquation, hQ.metric_eq_one, hQ.metric_eq_one']
  exact congrArg₂ (· + ·) (congrFun (hQ.equation_eq h h1) x) (congrFun (h.fixing_eq hy) x)

/-- **The linearised problems** are the same. -/
theorem isLinearization_iff (hz : F.IsConnection z.2) :
    P.IsLinearization z (h.operators Λ Φ L) ↔ Q.IsLinearization z L := by
  refine forall_congr' fun l => (h.imaginaryForms.jetEquiv.surjective.forall).trans
    (forall_congr' fun J => forall_congr' fun w =>
      imp_congr_ctx h.imaginaryForms.isJet_jetEquiv_iff fun hw => ?_)
  have hy := QuaternionBundle.isConnection_toForm hw.isSmooth
  set y : Λ × (M → FormSpace) := (l, fun x => toForm (w x))
  have h1 (s : ℝ) : Q.sliceEquation z (s • y) = P.sliceEquation z (s • y) :=
    hQ.sliceEquation_eq h hz (hy.const_smul s)
  have h2 (s : ℝ) : Q.condition (z + s • y).1 (z + s • y).2 =
      P.condition (z + s • y).1 (z + s • y).2 := hQ.condition_eq _ (hz.add (hy.const_smul s))
  have h3 := h.operators_apply L l J
  have h4 (x : M) : (h.operators Λ Φ L (l, h.imaginaryForms.jetEquiv J)).1 x = (L (l, J)).1 x := by
    rw [h3, h.imaginaryForms.coeFn_lpEquiv]
  refine and_congr (ae_congr h.volume_eq.symm fun x => iff_of_eq ?_) (iff_of_eq ?_)
  · exact congrArg₂ (fun f v => HasDerivAt f v (0 : ℝ)) (funext fun s => congrFun (h1 s).symm x)
      (congrArg toForm (h4 x))
  · exact congrArg₂ (fun f v => HasDerivAt f v (0 : ℝ)) (funext fun s => (h2 s).symm)
      (congrArg Prod.snd h3)

theorem linearization_eq (hz : F.IsConnection z.2) :
    P.linearization z = h.operators Λ Φ (Q.linearization z) := by
  by_cases h1 : ∃ L, Q.IsLinearization z L
  · obtain ⟨L, hL⟩ := h1
    rw [hL.linearization_eq]
    exact ((hQ.isLinearization_iff h hz).2 hL).linearization_eq
  · have h2 : ¬∃ L, P.IsLinearization z L := fun ⟨L, hL⟩ => h1 ⟨(h.operators Λ Φ).symm L,
      (hQ.isLinearization_iff h hz).1 (((h.operators Λ Φ).apply_symm_apply L).symm ▸ hL)⟩
    have h3 : Q.linearization z = 0 := dif_neg h1
    exact (dif_neg h2).trans ((h.operators Λ Φ).map_zero.symm.trans
      (congrArg (h.operators Λ Φ) h3.symm))

/-- **The linearised equations** are the same. -/
theorem fieldOperator_apply (J : F.imaginaryForms.jets) :
    P.fieldOperator z (h.imaginaryForms.jetEquiv J) =
      h.imaginaryForms.lpEquiv _ (Q.fieldOperator z J) := by
  by_cases hz : F.theory.IsField z.2
  · rw [InstantonKnot.Problem.fieldOperator, fieldOperator, if_pos hz,
      if_pos (h.isField_iff.1 hz), hQ.linearization_eq h hz.1]
    exact congrArg Prod.fst (h.operators_apply (Q.linearization z) 0 J)
  · rw [InstantonKnot.Problem.fieldOperator, fieldOperator, if_neg hz,
      if_neg fun h1 => hz (h.isField_iff.2 h1)]
    exact (map_zero _).symm

/-- **Regular solutions** are the same. -/
theorem isRegular_iff (hz : F.IsConnection z.2) : Q.IsRegular z ↔ P.IsRegular z := by
  refine Iff.symm ((h.operators Λ Φ).surjective.exists.trans (exists_congr fun L =>
    and_congr (hQ.isLinearization_iff h hz) ?_))
  exact ContinuousLinearMap.isInvertible_equiv_comp.trans
    ContinuousLinearMap.isInvertible_comp_equiv

/-- **Regular problems** over the manifold are regular over the orbifold. -/
theorem isRegularTo {K : Set (Λ × (M → FormSpace))} {k : ℤ} (hP : P.IsRegularTo K k) :
    Q.IsRegularTo K k := fun z hz L hL hF hk y => by
  obtain ⟨h1, h2⟩ := FloerAnalysis.isFredholm_equiv_comp hF
    ((ContinuousLinearEquiv.refl ℝ Λ).prodCongr
      h.imaginaryForms.jetEquiv.toContinuousLinearEquiv).symm
    ((h.imaginaryForms.lpEquiv (ImaginaryForm 4)).toContinuousLinearEquiv.prodCongr (.refl ℝ Φ))
  obtain ⟨⟨l, J⟩, h3⟩ := hP z (hQ.solutions_eq h K ▸ hz) _
    ((hQ.isLinearization_iff h hz.1.isField.1).2 hL) h1 (h2.trans_le hk)
      (h.imaginaryForms.lpEquiv _ y.1, y.2)
  obtain ⟨J, rfl⟩ := h.imaginaryForms.jetEquiv.surjective J
  obtain ⟨h4, h5⟩ := Prod.ext_iff.1 ((h.operators_apply L l J).symm.trans h3)
  exact ⟨(l, J), Prod.ext ((h.imaginaryForms.lpEquiv _).injective h4) h5⟩

/-- **The numbers of solutions** are the same. -/
theorem number_eq {K : Set (Λ × (M → FormSpace))}
    {σ : Λ × (M → FormSpace) → (Λ × F.imaginaryForms.jets →L[ℝ]
      Lp (ImaginaryForm 4) 2 T.volume × Φ) → ℤ}
    {τ : Λ × (M → FormSpace) → (Λ × G.imaginaryForms.jets →L[ℝ]
      Lp (ImaginaryForm 4) 2 S.volume × Φ) → ℤ}
    (hσ : ∀ z ∈ P.solutions K, σ z (Q.linearization z) = τ z (P.linearization z)) :
    Q.number K σ = P.number K τ := by
  classical
  refine finsum_quotient_congr (hQ.solutions_eq h K)
    (f := fun z => if Q.IsRegular z then σ z (Q.linearization z) else 0)
    (g := fun z => if P.IsRegular z then τ z (P.linearization z) else 0)
    (fun _ _ _ _ _ _ => and_congr_right' h.isGaugeEquivalent_iff) fun z hz => ?_
  rw [hσ z (hQ.solutions_eq h K ▸ hz)]
  exact if_congr (hQ.isRegular_iff h hz.1.isField.1) rfl rfl

end Problem.IsPlain

end FurtherProofs.Orbifold
