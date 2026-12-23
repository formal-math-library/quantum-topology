/-
Families of perturbations with further terms.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Invariance.SliceChart

/-!
# Further terms

Multiples of finitely many perturbations are added to those of a family.  The coefficients are new
parameters.

## Main definitions

* `FurtherProofs.PropertyP.Perturbation.addTerms P R w`: the perturbation `P` and the multiples
  `w m` of the perturbations `R m`.
* `FurtherProofs.PropertyP.termFamily P R ρ`: the family `P t` with the multiples `ρ t * w m` of
  the perturbations `R m`.

## Main results

* `FurtherProofs.PropertyP.IsPerturbationPath.termFamily`: it is a path of perturbations.
* `FurtherProofs.PropertyP.IsPerturbationPath.comp`: other parameters.
-/

open scoped Manifold ContDiff ENNReal NNReal Topology Quaternion
open MeasureTheory Set Filter Manifold

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] {e : Fin 4 → (x : M) → TangentSpace I x}
  {G : Type*} [Group G] [MulAction G M] {q : G → ℍ[ℝ]} {ν : Type*} [Fintype ν]

namespace Perturbation

variable (P : Perturbation (I := I) e q) (R : ν → Perturbation (I := I) e q) (w : ν → ℝ)

/-- The perturbation `P` and the multiples `w m` of the perturbations `R m`. -/
def addTerms : Perturbation (I := I) e q :=
  (Finset.univ : Finset ν).toList.foldr (fun m P' => w m • R m + P') P

variable {P R w}

/-- Properties of perturbations with further terms. -/
theorem addTerms_induction {p : Perturbation (I := I) e q → Prop} (h0 : p P)
    (h : ∀ m (c : ℝ) P', p P' → p (c • R m + P')) : p (P.addTerms R w) := by
  rw [addTerms]
  induction (Finset.univ : Finset ν).toList with
  | nil => exact h0
  | cons m l ih => exact h m _ _ ih

theorem addTerms_toFun (A : Fin 4 → M → ℍ[ℝ]) :
    (P.addTerms R w).toFun A = P.toFun A + ∑ m, w m • (R m).toFun A := by
  have h : ∀ l : List ν, (l.foldr (fun m P' => w m • R m + P') P).toFun A =
      P.toFun A + (l.map fun m => w m • (R m).toFun A).sum := fun l => by
    induction l with
    | nil => simp
    | cons m l ih =>
      rw [List.foldr_cons, add_toFun, smul_toFun, ih, List.map_cons, List.sum_cons]
      abel
  rw [addTerms, h, Finset.sum_map_toList]

/-- The support with further terms. -/
theorem support_addTerms_subset : (P.addTerms R w).support ⊆ P.support ∪ ⋃ m, (R m).support :=
  addTerms_induction (p := fun P' => P'.support ⊆ P.support ∪ ⋃ m, (R m).support)
    subset_union_left fun m _ _ h =>
      union_subset ((subset_iUnion (fun m => (R m).support) m).trans subset_union_right) h

theorem HasCompactDomain.addTerms (hP : P.HasCompactDomain) (hR : ∀ m, (R m).HasCompactDomain) :
    (P.addTerms R w).HasCompactDomain :=
  addTerms_induction hP fun m c _ h => ((hR m).smul c).add h

end Perturbation

variable {κ Λ T : Type*} [Fintype κ] [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
  [NormedAddCommGroup T] [NormedSpace ℝ T] {Q : κ → Perturbation (I := I) e q}

/-- **Other parameters** in a family of perturbations. -/
theorem IsPerturbationPath.comp {P : Λ → Perturbation (I := I) e q} {c : κ → Λ → ℝ}
    (hP : IsPerturbationPath P Q c) {f : T → Λ} (hf : ContDiff ℝ 1 f) :
    IsPerturbationPath (P ∘ f) Q fun m => c m ∘ f where
  toFun_eq t t' _ hA := hP.toFun_eq (f t) (f t') hA
  contDiff m := (hP.contDiff m).comp hf
  support_ne_top := hP.support_ne_top

variable (I e q) in
/-- The perturbations on sets of finite volume. -/
abbrev FiniteTerm : Type _ := {R : Perturbation (I := I) e q // frameVolume e R.support ≠ ⊤}

/-- The family `P t` with the multiples `ρ t * w m` of the perturbations `R m`. -/
def termFamily (P : T → Perturbation (I := I) e q) (R : ν → Perturbation (I := I) e q) (ρ : T → ℝ)
    (x : (ν → ℝ) × T) : Perturbation (I := I) e q :=
  (P x.2).addTerms R (ρ x.2 • x.1)

/-- **Families with further terms** are paths of perturbations. -/
theorem IsPerturbationPath.termFamily {P : T → Perturbation (I := I) e q} {c : κ → T → ℝ}
    (hP : IsPerturbationPath P Q c) {R : ν → Perturbation (I := I) e q}
    (hR : ∀ m, frameVolume e (R m).support ≠ ⊤) {ρ : T → ℝ} (hρ : ContDiff ℝ 1 ρ) :
    IsPerturbationPath (termFamily P R ρ) (Sum.elim Q R)
      (Sum.elim (fun m x => c m x.2) fun m x => ρ x.2 * x.1 m) where
  toFun_eq x y A hA := by
    simp only [PropertyP.termFamily, Perturbation.addTerms_toFun, hP.toFun_eq x.2 y.2 hA,
      Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Pi.smul_apply, smul_eq_mul, sub_smul,
      Finset.sum_sub_distrib]
    abel
  contDiff
    | .inl m => (hP.contDiff m).comp contDiff_snd
    | .inr m => (hρ.comp contDiff_snd).mul ((contDiff_apply ℝ ℝ m).comp contDiff_fst)
  support_ne_top
    | .inl m => hP.support_ne_top m
    | .inr m => hR m

section Congr

variable [BoundarylessManifold I M] {he : IsLocalFrameOn I E ∞ e univ} {A : Fin 4 → M → ℍ[ℝ]}
  {C : ℝ≥0} (ht : IsTwist e q) (hA : IsConnection I q A) (hC : IsEmbedded he q C)
  (hd : DenseRange (smoothJet (twistForm q) imaginaryForms he))

/-- The derivative of a perturbation only depends on its values. -/
theorem perturbationDeriv_congr {P P' : Perturbation (I := I) e q}
    (h : ∀ {A : Fin 4 → M → ℍ[ℝ]}, IsConnection I q A → P'.toFun A = P.toFun A)
    (J : TwistedJets (twistForm q) imaginaryForms he) :
    perturbationDeriv P' hA hC ht hd J = perturbationDeriv P hA hC ht hd J := by
  refine (hasFDerivAt_perturbationMap (P := P') hA hC ht hd J).unique ?_
  have h1 : perturbationMap P' hA hC ht hd = perturbationMap P hA hC ht hd := funext fun J => by
    rw [perturbationMap_eq_add ht hA hC hd (P := P) (P' := P') (κ := Fin 0) (b := 0)
      (Q := fun _ => P) fun hA => by rw [h hA, Finset.univ_eq_empty, Finset.sum_empty, add_zero],
      Finset.univ_eq_empty, Finset.sum_empty, add_zero]
  rw [h1]
  exact hasFDerivAt_perturbationMap hA hC ht hd J

end Congr

namespace SolutionSpace

variable {he : IsLocalFrameOn I E ∞ e univ} {A₀ : Fin 4 → M → ℍ[ℝ]}

/-- The solutions for the parameters `f t`. -/
def reindex {P : Λ → Perturbation (I := I) e q} (f : T → Λ) (z : SolutionSpace he (P ∘ f) A₀) :
    SolutionSpace he P A₀ :=
  ⟨f z.time, z.form, z.isSolution, z.isNear⟩

omit [NormedSpace ℝ Λ] [NormedSpace ℝ T] in
/-- The solutions for other parameters depend continuously on them. -/
theorem continuous_reindex {P : Λ → Perturbation (I := I) e q} {f : T → Λ} (hf : Continuous f) :
    Continuous (reindex f : SolutionSpace he (P ∘ f) A₀ → SolutionSpace he P A₀) :=
  have : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
  have h : Topology.IsInducing fun z : SolutionSpace he P A₀ =>
      (z.time, z.isNear.memLp_two.toLp, z.isNear.memLp_four.toLp) := ⟨rfl⟩
  have h' : Topology.IsInducing fun z : SolutionSpace he (P ∘ f) A₀ =>
      (z.time, z.isNear.memLp_two.toLp, z.isNear.memLp_four.toLp) := ⟨rfl⟩
  h.continuous_iff.2 ((hf.comp (continuous_fst.comp h'.continuous)).prodMk
    (continuous_snd.comp h'.continuous))

/-- The solutions as solutions of the family with further terms, with the coefficients zero. -/
def withTerms {P : T → Perturbation (I := I) e q} (R : ν → Perturbation (I := I) e q) (ρ : T → ℝ)
    (z : SolutionSpace he P A₀) : SolutionSpace he (termFamily P R ρ) A₀ :=
  ⟨(0, z.time), z.form, z.isSolution.congr (by simp [termFamily, Perturbation.addTerms_toFun]),
    z.isNear⟩

omit [NormedSpace ℝ T] in
theorem isometry_withTerms {P : T → Perturbation (I := I) e q}
    (R : ν → Perturbation (I := I) e q) (ρ : T → ℝ) :
    Isometry (withTerms (he := he) (A₀ := A₀) (P := P) R ρ) :=
  fun y z => by
    rw [edist_def, edist_def, withTerms, withTerms, Prod.edist_eq, edist_self, zero_max]

omit [NormedAddCommGroup T] [NormedSpace ℝ T] in
/-- The solutions with the coefficients zero. -/
theorem exists_withTerms_eq {P : T → Perturbation (I := I) e q}
    {R : ν → Perturbation (I := I) e q} {ρ : T → ℝ} (z : SolutionSpace he (termFamily P R ρ) A₀)
    (hz : z.time.1 = 0) : ∃ y : SolutionSpace he P A₀, y.withTerms R ρ = z :=
  ⟨⟨z.time.2, z.form, z.isSolution.congr (by
    simp [termFamily, Perturbation.addTerms_toFun, hz]), z.isNear⟩,
    SolutionSpace.ext (Prod.ext hz.symm rfl) rfl⟩

variable [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M] [Fintype G]
  (hN : ∃ N, ∀ x i j k, |structureFunction he i j k x| ≤ N) (hA₀ : ∃ K, ∀ i x, ‖A₀ i x‖ ≤ K)
  {C : ℝ≥0} (ht : IsTwist e q) (hC : IsEmbedded he q C)
  (hd : DenseRange (smoothJet (twistForm q) imaginaryForms he))

/-- **The linearised equation with other parameters.** -/
theorem linearisation_comp {P : Λ → Perturbation (I := I) e q} {c : κ → Λ → ℝ}
    (hP : IsPerturbationPath P Q c) {f : T → Λ} (hf : ContDiff ℝ 1 f)
    (z : SolutionSpace he (P ∘ f) A₀) : z.linearisation (hP.comp hf) hN hA₀ ht hC hd =
      (z.reindex f).linearisation hP hN hA₀ ht hC hd ∘L (fderiv ℝ f z.time).prodMap (.id ℝ _) := by
  refine ContinuousLinearMap.ext fun x => ?_
  have h1 : ∀ m, fderiv ℝ (c m ∘ f) z.time = fderiv ℝ (c m) (f z.time) ∘L fderiv ℝ f z.time :=
    fun m => fderiv_comp _ ((hP.contDiff m).differentiable one_ne_zero _)
      (hf.differentiable one_ne_zero _)
  refine (pathDeriv_apply (hP.comp hf) ht z.isSolution.isConnection hC hd _ z.time x).trans
    (Eq.trans ?_ (pathDeriv_apply hP ht z.isSolution.isConnection hC hd _ (f z.time)
      (fderiv ℝ f z.time x.1, x.2)).symm)
  simp only [h1, ContinuousLinearMap.comp_apply, Function.comp_apply]

/-- **The linearised equation for fixed parameters** only depends on the perturbation for these
parameters. -/
theorem linearisation_congr {κ' : Type*} [Fintype κ'] {Q' : κ' → Perturbation (I := I) e q}
    {P : Λ → Perturbation (I := I) e q} {c : κ → Λ → ℝ} (hP : IsPerturbationPath P Q c)
    {P' : T → Perturbation (I := I) e q} {c' : κ' → T → ℝ} (hP' : IsPerturbationPath P' Q' c')
    {y : SolutionSpace he P A₀} {z : SolutionSpace he P' A₀} (hform : z.form = y.form)
    (h : ∀ {A : Fin 4 → M → ℍ[ℝ]}, IsConnection I q A → (P' z.time).toFun A = (P y.time).toFun A)
    (J : TwistedJets (twistForm q) imaginaryForms he) :
    z.linearisation hP' hN hA₀ ht hC hd (0, J) = y.linearisation hP hN hA₀ ht hC hd (0, J) := by
  obtain ⟨t', A, hA, hn⟩ := z
  obtain ⟨t, _, hA', hn'⟩ := y
  obtain rfl : A = _ := hform
  refine (pathDeriv_apply hP' ht hA.isConnection hC hd _ t' (0, J)).trans
    (Eq.trans ?_ (pathDeriv_apply hP ht hA.isConnection hC hd _ t (0, J)).symm)
  simp only [perturbationDeriv_congr ht hA.isConnection hC hd (P := P t) (P' := P' t') h, map_zero,
    zero_smul, Finset.sum_const_zero]

/-- **The equation with other parameters.** -/
theorem equation_comp {P : Λ → Perturbation (I := I) e q} {c : κ → Λ → ℝ}
    (hP : IsPerturbationPath P Q c) {f : T → Λ} (hf : ContDiff ℝ 1 f)
    (z : SolutionSpace he (P ∘ f) A₀) (s : T)
    (J : TwistedJets (twistForm q) imaginaryForms he) :
    z.equation (hP.comp hf) hN hA₀ ht hC hd (s, J) =
      (z.reindex f).equation hP hN hA₀ ht hC hd (f (z.time + s) - f z.time, J) := by
  show pathMap (hP.comp hf) ht _ hC hd _ z.time (s, J) = pathMap hP ht _ hC hd _ (f z.time) _
  simp only [pathMap, add_sub_cancel]
  rfl

/-- **The linearised equation with further terms.** -/
theorem linearisation_withTerms {P : T → Perturbation (I := I) e q} {c : κ → T → ℝ}
    (hP : IsPerturbationPath P Q c) {R : ν → Perturbation (I := I) e q}
    (hR : ∀ m, frameVolume e (R m).support ≠ ⊤) {ρ : T → ℝ} (hρ : ContDiff ℝ 1 ρ)
    (z : SolutionSpace he P A₀) (w : ν → ℝ) (s : T)
    (J : TwistedJets (twistForm q) imaginaryForms he) :
    (z.withTerms R ρ).linearisation (hP.termFamily hR hρ) hN hA₀ ht hC hd ((w, s), J) =
      z.linearisation hP hN hA₀ ht hC hd (s, J) +
        ∑ m, (ρ z.time * w m) • perturbationForm z.isSolution.isConnection (hR m) := by
  have hA := z.isSolution.isConnection
  have h1 : ∀ m, fderiv ℝ (fun x : (ν → ℝ) × T => c m x.2) (0, z.time) (w, s) =
      fderiv ℝ (c m) z.time s := fun m => by
    have h2 : HasFDerivAt (c m) (fderiv ℝ (c m) z.time) z.time :=
      ((hP.contDiff m).differentiable one_ne_zero _).hasFDerivAt
    exact DFunLike.congr_fun
      (h2.comp (f := Prod.snd) ((0 : ν → ℝ), z.time) hasFDerivAt_snd).fderiv (w, s)
  have h2 : ∀ m, fderiv ℝ (fun x : (ν → ℝ) × T => ρ x.2 * x.1 m) (0, z.time) (w, s) =
      ρ z.time * w m := fun m => by
    have h3 : HasFDerivAt ρ (fderiv ℝ ρ z.time) z.time :=
      (hρ.differentiable one_ne_zero _).hasFDerivAt
    have h4 : HasFDerivAt (fun x : (ν → ℝ) × T => x.1 m) (.proj m ∘L .fst ℝ (ν → ℝ) T)
        ((0 : ν → ℝ), z.time) := (ContinuousLinearMap.proj m ∘L .fst ℝ (ν → ℝ) T).hasFDerivAt
    refine (DFunLike.congr_fun ((h3.comp (f := Prod.snd) ((0 : ν → ℝ), z.time)
      hasFDerivAt_snd).mul h4).fderiv (w, s)).trans ?_
    simp
  refine (pathDeriv_apply (hP.termFamily hR hρ) ht hA hC hd _ (0, z.time) ((w, s), J)).trans ?_
  rw [linearisation, pathDeriv_apply hP ht hA hC hd _ z.time (s, J), Fintype.sum_sum_type,
    perturbationDeriv_congr ht hA hC hd (P := P z.time) (P' := PropertyP.termFamily P R ρ _)
      (by simp [PropertyP.termFamily, Perturbation.addTerms_toFun]), ← add_assoc]
  simp only [Sum.elim_inl, Sum.elim_inr, h1, h2]

end SolutionSpace

end FurtherProofs.PropertyP
