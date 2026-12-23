/-
Paths of smooth sections which are bounded in every order, in charts.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Framings.ReadingPath
import Canon.Lemmas.FurtherProofs.Orbifold.Space

/-!
# Weighted paths of sections in charts

## Main definition

* `FurtherProofs.Orbifold.IsReadingPath X w p`: the readings are bounded by the weight `w`.

## Main results

* `FurtherProofs.Orbifold.mem_weightedPaths_iff`: weighted paths in charts.
-/

open Set Module Filter Topology UniformSpace MeasureTheory
open DiracSystem (Readings)
open FarTopology.InstantonClosed.Cylinder
open scoped ContDiff RealInnerProductSpace

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.Orbifold

open FurtherProofs.InstantonKnot (IsWeightedOn derivBoundOn_exp exists_derivative_of_contDiff)

open FurtherProofs.InstantonKnot (exists_norm_iteratedFDeriv_clm_le hasSmoothCore_of_isDirac)

open FurtherProofs.InstantonKnot (mem_weightedPaths norm_iteratedFDeriv_slice_le weightedPaths)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} {F : Type} [NormedAddCommGroup F]
  [InnerProductSpace ℝ F] {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] {κ : Type*}
  [Fintype κ]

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
  {a : κ → ι → E → F →L[ℝ] F} {b : κ → E → F →L[ℝ] F} {bas : Basis ι ℝ E} (h : X.IsDirac bas T a b)

include h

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

end FurtherProofs.Orbifold
