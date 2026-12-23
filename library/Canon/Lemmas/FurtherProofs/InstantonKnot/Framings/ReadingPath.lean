/-
Paths of smooth sections which are bounded in every order, in charts.
-/
import Canon.Lemmas.Analysis.DiracSystem.Scale.Convergence
import Canon.Lemmas.Analysis.DiracSystem.Scale.Family.Smooth
import Canon.Lemmas.FurtherProofs.InstantonKnot.Framings.ScalePath
import Canon.Lemmas.FurtherProofs.InstantonKnot.Framings.WeightedField

/-!
# Weighted paths of sections in charts

A path of smooth sections over a closed manifold is bounded, after an exponential weight, with all
derivatives in every order of an operator of Dirac type exactly when its readings in the charts are
smooth on the product with the line and all their derivatives are bounded by the inverse weight,
uniformly on each compact subset of each chart.

## Main definition

* `FurtherProofs.InstantonKnot.IsReadingPath X w p`: the readings are bounded by the weight `w`.

## Main results

* `FurtherProofs.InstantonKnot.hasSmoothCore_of_isDirac`: the points of every order are sections.
* `FurtherProofs.InstantonKnot.mem_weightedPaths_iff`: weighted paths in charts.
-/

open Set Module Filter Topology UniformSpace MeasureTheory
open DiracSystem (Readings)
open FarTopology.InstantonClosed.Cylinder
open scoped ContDiff RealInnerProductSpace

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.InstantonKnot

section Calculus

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {U : Set E}

/-- The derivatives of a function of the time and a point along the points. -/
theorem norm_iteratedFDeriv_slice_le (hU : IsOpen U) {f : ℝ × E → F}
    (hf : ContDiffOn ℝ ∞ f (univ ×ˢ U)) {x : E} (hx : x ∈ U) (t : ℝ) (j : ℕ) :
    ‖iteratedFDeriv ℝ j (fun y => f (t, y)) x‖ ≤ ‖iteratedFDeriv ℝ j f (t, x)‖ := by
  set g : ℝ × E → F := fun z => f (z + (t, 0))
  have hO : IsOpen (univ ×ˢ U : Set (ℝ × E)) := isOpen_univ.prod hU
  have hg : ContDiffOn ℝ ∞ g (univ ×ˢ U) :=
    hf.comp (contDiff_id.add contDiff_const).contDiffOn fun z hz =>
      ⟨mem_univ _, by simpa using hz.2⟩
  have hpre : ContinuousLinearMap.inr ℝ ℝ E ⁻¹' (univ ×ˢ U) = U := by ext y; simp
  have h := (ContinuousLinearMap.inr ℝ ℝ E).iteratedFDerivWithin_comp_right hg hO.uniqueDiffOn
    (hpre.symm ▸ hU.uniqueDiffOn : UniqueDiffOn ℝ _) (x := x) (i := j) ⟨mem_univ _, hx⟩
    (by exact_mod_cast le_top)
  rw [hpre, iteratedFDerivWithin_of_isOpen j hU hx, iteratedFDerivWithin_of_isOpen j hO
    ⟨mem_univ _, hx⟩, iteratedFDeriv_comp_add_right] at h
  have hfun : g ∘ ContinuousLinearMap.inr ℝ ℝ E = fun y => f (t, y) := funext fun y => by simp [g]
  rw [hfun] at h
  rw [h]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  simp only [ContinuousLinearMap.inr_apply, Prod.mk_add_mk, zero_add, add_zero]
  exact mul_le_of_le_one_right (norm_nonneg _) (Finset.prod_le_one (fun _ _ => norm_nonneg _)
    fun _ _ => ContinuousLinearMap.norm_inr_le_one ℝ ℝ E)

/-- The derivatives of a path and a field of linear maps applied to it are bounded on compact
sets. -/
theorem exists_norm_iteratedFDeriv_clm_le (hU : IsOpen U) {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {k : ℕ} {L : E → X →L[ℝ] F} (hL : ContDiffOn ℝ k L U) {u : ℝ → X}
    (hu : ∀ j, IsBddSmooth j u) {K : Set E} (hK : IsCompact K) (hKU : K ⊆ U) :
    ∃ C : ℝ, ∀ t, ∀ x ∈ K, ‖iteratedFDeriv ℝ k (fun z : ℝ × E => L z.2 (u z.1)) (t, x)‖ ≤ C := by
  have hO : IsOpen (univ ×ˢ U : Set (ℝ × E)) := isOpen_univ.prod hU
  have hsm := contDiff_of_forall_isBddSmooth hu
  choose C hC using fun j => (forall_isBddSmooth_iteratedDeriv hu j 0).exists_bound
  have hLb : ∀ i, ∃ D : ℝ, i ≤ k → ∀ x ∈ K, ‖iteratedFDerivWithin ℝ i L U x‖ ≤ D := fun i => by
    by_cases hi : i ≤ k
    · obtain ⟨D, hD⟩ := hK.exists_bound_of_continuousOn
        ((hL.continuousOn_iteratedFDerivWithin (m := i) (by exact_mod_cast hi)
          hU.uniqueDiffOn).mono hKU)
      exact ⟨D, fun _ => hD⟩
    · exact ⟨0, fun h => absurd h hi⟩
  choose D hD using hLb
  have hfst : ∀ (A : ℝ × E →L[ℝ] ℝ) (i : ℕ) (z : ℝ × E), ‖A‖ ≤ 1 →
      ‖iteratedFDeriv ℝ i (fun z => u (A z)) z‖ ≤ C i := fun A i z hA => by
    have h := A.iteratedFDeriv_comp_right hsm z (i := i) (by exact_mod_cast le_top)
    rw [show (fun z => u (A z)) = u ∘ A from rfl, h]
    refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
    refine (mul_le_of_le_one_right (norm_nonneg _) (Finset.prod_le_one (fun _ _ => norm_nonneg _)
      fun _ _ => hA)).trans ?_
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]
    exact hC i _
  refine ⟨∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * D i * C (k - i), fun t x hx => ?_⟩
  have hx' : ((t, x) : ℝ × E) ∈ (univ ×ˢ U : Set (ℝ × E)) := ⟨mem_univ _, hKU hx⟩
  have hpre : ContinuousLinearMap.snd ℝ ℝ E ⁻¹' U = univ ×ˢ U := by ext y; simp
  rw [← iteratedFDerivWithin_of_isOpen k hO hx']
  refine (norm_iteratedFDerivWithin_clm_apply (N := k)
    (hL.comp contDiffOn_snd fun z hz => hz.2) ((hsm.comp contDiff_fst).contDiffOn.of_le
      (by exact_mod_cast le_top)) hO.uniqueDiffOn hx' le_rfl).trans ?_
  refine Finset.sum_le_sum fun i hi => ?_
  have hik : i ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  have h1 : ‖iteratedFDerivWithin ℝ i (fun z : ℝ × E => L z.2) (univ ×ˢ U) (t, x)‖ ≤ D i := by
    have h := (ContinuousLinearMap.snd ℝ ℝ E).iteratedFDerivWithin_comp_right hL hU.uniqueDiffOn
      (hpre ▸ hO.uniqueDiffOn) (x := (t, x)) (i := i) (hKU hx) (by exact_mod_cast hik)
    rw [hpre] at h
    rw [show (fun z : ℝ × E => L z.2) = L ∘ ContinuousLinearMap.snd ℝ ℝ E from rfl, h]
    refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
    exact (mul_le_of_le_one_right (norm_nonneg _) (Finset.prod_le_one (fun _ _ => norm_nonneg _)
      fun _ _ => ContinuousLinearMap.norm_snd_le ℝ ℝ E)).trans (hD i hik x hx)
  have h2 : ‖iteratedFDerivWithin ℝ (k - i) (fun z : ℝ × E => u z.1) (univ ×ˢ U) (t, x)‖ ≤
      C (k - i) := by
    rw [iteratedFDerivWithin_of_isOpen _ hO hx']
    exact hfst (ContinuousLinearMap.fst ℝ ℝ E) _ _ (ContinuousLinearMap.norm_fst_le ℝ ℝ E)
  exact mul_le_mul (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)) h2 (norm_nonneg _)
    (mul_nonneg (Nat.cast_nonneg _) ((norm_nonneg _).trans h1))

end Calculus

section Weight

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The derivatives of a path which is bounded with all derivatives, as a function of more
variables. -/
theorem derivBoundOn_fst {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {u : ℝ → X}
    (hu : ∀ j, IsBddSmooth j u) (N : ℕ) (s : Set (ℝ × E)) :
    DerivBoundOn N (fun _ => 1) (fun z : ℝ × E => u z.1) s := by
  refine DerivBoundOn.comp (T := univ) (v := fun _ => 1) (K := 1) isOpen_univ (subset_univ s)
    isOpen_univ subset_rfl (contDiff_of_forall_isBddSmooth hu).contDiffOn contDiff_fst.contDiffOn
    (mapsTo_univ _ _) (mapsTo_univ _ _) (fun _ _ => zero_le_one) (fun _ _ => by simp)
    ⟨fun k _ => ?_⟩ (DerivBoundOn.fderiv_clm (ContinuousLinearMap.fst ℝ ℝ E) s)
  obtain ⟨C, hC⟩ := (forall_isBddSmooth_iteratedDeriv hu k 0).exists_bound
  exact ⟨C, fun t _ => by rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, mul_one]; exact hC t⟩

/-- The derivatives of an exponential are bounded by it, if its exponent has a derivative which is
bounded with all derivatives. -/
theorem derivBoundOn_exp {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hd : ∀ j, IsBddSmooth j (deriv φ))
    (N : ℕ) (s : Set (ℝ × E)) :
    DerivBoundOn N (fun z : ℝ × E => Real.exp (φ z.1)) (fun z => Real.exp (φ z.1)) s := by
  have h0 : ∃ C, ∀ z ∈ s, ‖Real.exp (φ z.1)‖ ≤ C * Real.exp (φ z.1) :=
    ⟨1, fun z _ => by rw [one_mul, Real.norm_of_nonneg (Real.exp_pos _).le]⟩
  induction N with
  | zero => exact DerivBoundOn.of_norm_le h0
  | succ N ih =>
    refine DerivBoundOn.of_fderiv h0 ?_
    have hsm : ContDiff ℝ ∞ fun z : ℝ × E => Real.exp (φ z.1) := (hφ.comp contDiff_fst).exp
    have hsd : ContDiff ℝ ∞ fun z : ℝ × E => deriv φ z.1 :=
      (contDiff_of_forall_isBddSmooth hd).comp contDiff_fst
    have h1 := (ih.bilinear isOpen_univ (subset_univ s) (ContinuousLinearMap.mul ℝ ℝ)
      hsm.contDiffOn hsd.contDiffOn (fun _ _ => (Real.exp_pos _).le) (fun _ _ => zero_le_one)
      (derivBoundOn_fst hd N s)).clm isOpen_univ (subset_univ s)
        ((ContinuousLinearMap.id ℝ ℝ).smulRight (ContinuousLinearMap.fst ℝ ℝ E))
        (hsm.mul hsd).contDiffOn
    simp only [mul_one] at h1
    refine h1.congr_eventuallyEq fun z _ => .of_forall fun z => ?_
    have h2 := ((hφ.differentiable (by simp) z.1).hasDerivAt.exp.hasFDerivAt.comp z
      (ContinuousLinearMap.fst ℝ ℝ E).hasFDerivAt).fderiv
    refine h2.trans (ContinuousLinearMap.ext fun v => ?_)
    simp [mul_comm]

end Weight

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E}
  {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] {κ : Type*} [Fintype κ]

/-- The readings of the path `p` in the charts are smooth, and all their derivatives are bounded by
multiples of the weight `w`, uniformly on each compact subset of each chart. -/
def IsReadingPath (X : Readings F S κ μ) (w : ℝ → ℝ) (p : ℝ → S) : Prop :=
  ∀ c, IsWeightedOn w (X.domain c) fun z : ℝ × E => X.read c (p z.1) z.2

variable {X : Readings F S κ μ} {p : ℝ → S} {w : ℝ → ℝ}

omit [FiniteDimensional ℝ E] [BorelSpace E] in
/-- An exponential factor changes the weight. -/
theorem IsReadingPath.exp_smul {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hd : ∀ j, IsBddSmooth j (deriv φ)) (hw : ∀ t, 0 ≤ w t) (hp : IsReadingPath X w p) :
    IsReadingPath X (fun t => Real.exp (φ t) * w t) fun t => Real.exp (φ t) • p t := fun c => by
  obtain ⟨hsm, hb⟩ := hp c
  have hexp : ContDiffOn ℝ ∞ (fun z : ℝ × E => Real.exp (φ z.1)) (univ ×ˢ X.domain c) :=
    (hφ.comp contDiff_fst).exp.contDiffOn
  have hread : (fun z : ℝ × E => X.read c (Real.exp (φ z.1) • p z.1) z.2) =
      fun z => Real.exp (φ z.1) • X.read c (p z.1) z.2 := funext fun z => by
    rw [map_smul, Pi.smul_apply]
  rw [hread]
  exact ⟨hexp.smul hsm, fun K hK hKU N => (derivBoundOn_exp hφ hd N _).bilinear
    (isOpen_univ.prod (X.isOpen_domain c)) (prod_mono subset_rfl hKU)
    (ContinuousLinearMap.lsmul ℝ ℝ) hexp hsm (fun _ _ => (Real.exp_pos _).le) (fun z _ => hw z.1)
    (hb K hK hKU N)⟩

variable [μ.IsAddHaarMeasure] [FiniteDimensional ℝ F] {ι : Type*} [Fintype ι] {T : End ℝ S}
  {a : κ → ι → E → F →L[ℝ] F} {b : κ → E → F →L[ℝ] F} {bas : Basis ι ℝ E}
  (h : X.IsDirac bas T a b)

include h

/-- The points of every order of an operator of Dirac type are smooth sections. -/
theorem hasSmoothCore_of_isDirac : HasSmoothCore h.solvableOperator := fun _ hx =>
  h.exists_embed_eq_of_mem_range 0 hx

/-- **Bounded paths in charts.** -/
theorem isBddFieldPath_iff :
    IsBddFieldPath h.solvableOperator p ↔ IsReadingPath X (fun _ => 1) p := by
  refine ⟨fun hp c => ⟨h.contDiffOn_read_of_embed (fun m =>
    (contDiff_of_forall_isBddSmooth (hp m)).contDiffOn) c, fun K hK hKU N => ⟨fun k _ => ?_⟩⟩,
    fun hp n j => ?_⟩
  · obtain ⟨L, hL, hLe⟩ :=
      h.exists_contDiffOn_evaluation (k := k) (m := k + 1 + Fintype.card ι) le_rfl c
    obtain ⟨C, hC⟩ := exists_norm_iteratedFDeriv_clm_le (X.isOpen_domain c) hL
      (hp (k + 1 + Fintype.card ι)) hK hKU
    refine ⟨C, fun z hz => ?_⟩
    have he : (fun z : ℝ × E => X.read c (p z.1) z.2) =ᶠ[𝓝 z] fun z => L z.2
        (h.solvableOperator.embed (k + 1 + Fintype.card ι) (p z.1)) := by
      filter_upwards [(isOpen_univ.prod (X.isOpen_domain c)).mem_nhds
        (show z ∈ univ ×ˢ X.domain c from ⟨mem_univ _, hKU hz.2⟩)] with y hy
      exact (hLe y.2 hy.2 _).symm
    rw [(he.iteratedFDeriv ℝ k).eq_of_nhds, mul_one]
    exact hC z.1 z.2 hz.2
  · have hbd : ∀ {p : ℝ → S}, IsReadingPath X (fun _ => 1) p → ∀ n,
        ∃ C, ∀ t, ‖h.solvableOperator.embed n (p t)‖ ≤ C := fun {p} hp n => by
      obtain ⟨C, hC⟩ := h.exists_norm_pow_le_of_read (m := n) (p := p) fun c =>
        DiracSystem.isBddSobolev_of_bound (X.isOpen_domain c) (fun t => X.contDiffOn_read c _)
          fun K hK hKU j _ => by
            obtain ⟨C, hC⟩ := ((hp c).2 K hK hKU j).exists_bound j le_rfl
            exact ⟨C, fun t x hx => (norm_iteratedFDeriv_slice_le (X.isOpen_domain c) (hp c).1
              (hKU hx) t j).trans ((hC (t, x) ⟨mem_univ _, hx⟩).trans_eq (mul_one C))⟩
      exact ⟨C, fun t => (h.solvableOperator.norm_embed n (p t)).trans_le (hC t)⟩
    have hsm : ∀ {p : ℝ → S}, IsReadingPath X (fun _ => 1) p → ∀ n,
        ContDiff ℝ ∞ fun t => h.solvableOperator.embed n (p t) := fun {p} hp n =>
      contDiffOn_univ.1 (h.contDiffOn_embed_of_read isOpen_univ (fun c => (hp c).1) n)
    induction j generalizing p with
    | zero => exact ⟨(hsm hp n).continuous, hbd hp n⟩
    | succ j ih =>
      obtain ⟨q, hq⟩ := exists_derivative_of_contDiff (hasSmoothCore_of_isDirac h) (hsm hp)
      refine ⟨hbd hp n, _, hq n, ih fun c => ?_⟩
      have hread : ∀ z ∈ (univ ×ˢ X.domain c : Set (ℝ × E)), X.read c (q z.1) z.2 =
          ContinuousLinearMap.apply ℝ F ((1, 0) : ℝ × E)
            (fderiv ℝ (fun z : ℝ × E => X.read c (p z.1) z.2) z) := by
        rintro ⟨t, x⟩ ⟨-, hx⟩
        obtain ⟨L, -, hLe⟩ :=
          h.exists_contDiffOn_evaluation (k := 0) (m := 1 + Fintype.card ι) (by omega) c
        have h1 := (L x).hasFDerivAt.comp_hasDerivAt t (hq (1 + Fintype.card ι) t)
        have h2 : HasDerivAt (fun s : ℝ => ((s, x) : ℝ × E)) (1, 0) t :=
          (hasDerivAt_id t).prodMk (hasDerivAt_const t x)
        have h3 := ((((hp c).1.contDiffAt ((isOpen_univ.prod (X.isOpen_domain c)).mem_nhds
          ⟨mem_univ t, hx⟩)).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t h2)
        rw [hLe x hx] at h1
        exact h1.unique (h3.congr_of_eventuallyEq (.of_forall fun s => hLe x hx (p s)))
      have hO := isOpen_univ.prod (X.isOpen_domain c) (X := ℝ)
      have hf := (hp c).1.fderiv_of_isOpen hO (m := ∞) (by simp)
      refine ⟨((ContinuousLinearMap.apply ℝ F ((1, 0) : ℝ × E)).contDiff.comp_contDiffOn hf).congr
        hread, fun K hK hKU N => ?_⟩
      exact ((((hp c).2 K hK hKU (N + 1)).fderiv.clm hO (prod_mono subset_rfl hKU) _ hf)
        ).congr_eventuallyEq fun z hz => by
          filter_upwards [hO.mem_nhds ⟨mem_univ _, hKU hz.2⟩] with y hy using hread y hy

/-- **Weighted paths in charts.** -/
theorem mem_weightedPaths_iff {r s : ℝ} : p ∈ weightedPaths h.solvableOperator r s ↔
    IsReadingPath X (fun t => Real.exp (-weightExponent r s t)) p := by
  have hφ := contDiff_weightExponent r s
  have hd := isBddSmooth_deriv_weightExponent r s
  rw [mem_weightedPaths, isBddFieldPath_iff h]
  refine ⟨fun hp => ?_, fun hp => ?_⟩
  · have h1 := hp.exp_smul (φ := fun t => -weightExponent r s t) hφ.neg (fun j => by
      have h2 := (hd j).map (-ContinuousLinearMap.id ℝ ℝ)
      simpa [deriv.fun_neg] using h2) fun _ => zero_le_one
    simpa [smul_smul, ← Real.exp_add] using h1
  · have h1 := hp.exp_smul hφ hd fun _ => (Real.exp_pos _).le
    simpa [← Real.exp_add] using h1

end FurtherProofs.InstantonKnot
