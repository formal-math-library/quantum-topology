/-
Regularity on products of sections orthogonal to the range of an operator of Dirac type.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Rigidity.Resolvent
import Canon.Lemmas.FurtherProofs.InstantonKnot.UniqueContinuation.Cokernel
import Canon.Lemmas.FurtherProofs.PropertyP.Linear.TwistedField.Core

/-!
# Smoothness of the cokernel on products

On a product of an interval of times with compact slices an operator of Dirac type may have a
non-local term along the slices.  If this term is symmetric and keeps the Sobolev classes, then the
sections orthogonal to the range are smooth there.

## Main result

* `FurtherProofs.InstantonKnot.IsParallelSymbol.exists_isSmooth_indicator`: the product of a
  section in the cokernel with a function of the time is smooth.
-/

open scoped Manifold ContDiff ENNReal RealInnerProductSpace Topology
open Set Manifold MeasureTheory Filter Module
open FurtherProofs.PropertyP (IsDiracSymbol coeFn_lpSmul inner_lpSmul lpSmul)

noncomputable section

namespace FurtherProofs.InstantonKnot.IsParallelSymbol

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [BoundarylessManifold I M]
  [MeasurableSpace M] [BorelSpace M] [T2Space M] [SigmaCompactSpace M] {T : MetricFrame I M 4}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {F F' : MetricBundle T V} {γ : Fin 4 → V →L[ℝ] V} {t : M → ℝ} {N : Set M} {J O : Set ℝ}

/-- Functions with compact support which are one on a compact set. -/
private theorem exists_contDiff_one {C : Set ℝ} (hC : IsCompact C) (hO : IsOpen O) (hCO : C ⊆ O) :
    ∃ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧ tsupport ψ ⊆ O ∧ ∀ s ∈ C, ψ s = 1 := by
  obtain ⟨L, hL, hCL, hLO⟩ := exists_compact_between hC hO hCO
  obtain ⟨ψ, h1, h2, -⟩ := exists_contMDiffMap_one_nhds_of_subset_interior (n := ⊤) 𝓘(ℝ, ℝ)
    hC.isClosed hCL
  have h3 : tsupport ψ ⊆ L := closure_minimal (Function.support_subset_iff'.2 h2) hL.isClosed
  exact ⟨ψ, ψ.contMDiff.contDiff, hL.of_isClosed_subset (isClosed_tsupport _) h3, h3.trans hLO,
    fun s hs => h1.self_of_nhdsSet s hs⟩

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [BoundarylessManifold I M]
  [MeasurableSpace M] [BorelSpace M] [T2Space M] [SigmaCompactSpace M] in
/-- The adjoint of the symbol at the gradient of the time. -/
private theorem sum_adjoint {x : M} (ht : ∀ p, ∑ j, frameDeriv T.frame j t x • γ j p = p) (p : V) :
    ∑ i, frameDeriv T.frame i t x • ContinuousLinearMap.adjoint (γ i) p = p :=
  ext_inner_right ℝ fun v => by
    rw [sum_inner]
    conv_rhs => rw [← ht v, inner_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [real_inner_smul_left, real_inner_smul_right, ContinuousLinearMap.adjoint_inner_left]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [BoundarylessManifold I M]
  [MeasurableSpace M] [BorelSpace M] [T2Space M] [SigmaCompactSpace M] in
/-- The derivatives of a function of the time. -/
private theorem frameDeriv_indicator (hN : T.IsProduct t N J) {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ)
    {x : M} (hx : x ∈ N) (i : Fin 4) :
    frameDeriv T.frame i (N.indicator fun x => χ (t x)) x =
      deriv χ (t x) * frameDeriv T.frame i t x := by
  rw [← MetricBundle.deriv_trivial, MetricBundle.deriv_congr_of_eventuallyEq
    (g := fun x => χ (t x)) (by
      filter_upwards [hN.isOpen.mem_nhds hx] with y hy using indicator_of_mem hy _),
    MetricBundle.deriv_trivial]
  exact PropertyP.frameDeriv_comp_real (hχ.differentiable (by simp) _)
    ((hN.contMDiffOn.contMDiffAt (hN.isOpen.mem_nhds hx)).mdifferentiableAt (by simp)) i

/-- The product of a real form and a vector. -/
private def tensorForm (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V] :
    (PiLp 2 fun _ : Fin 4 => ℝ) →ₗ[ℝ] V →ₗ[ℝ] PiLp 2 fun _ : Fin 4 => V :=
  (mapForm 4 ∘ₗ (LinearMap.lsmul ℝ V).flip).flip

omit [MeasurableSpace E] [BorelSpace E] [BoundarylessManifold I M] [MeasurableSpace M]
  [BorelSpace M] [T2Space M] [SigmaCompactSpace M] in
/-- The symbol at the gradient of a function takes smooth sections to smooth sections. -/
private theorem isSmoothAt_sum_smul (h : IsParallelSymbol F F' γ) {x : M}
    (ht : ContMDiffAt I 𝓘(ℝ) ∞ t x) {v : M → V} (hv : F.IsSmoothAt v x) :
    F'.IsSmoothAt (fun y => ∑ j, frameDeriv T.frame j t y • γ j (v y)) x := by
  have h1 := ((isParallelSymbol_iff.1 h).comp_pairing (B := tensorForm V)
    F.isParallelPairing_smul.flip.forms.flip).isSmoothAt
      (MetricBundle.isSmoothAt_trivial.2 ht).gradient hv
  simpa [tensorForm, mapForm_apply, MetricBundle.gradient_apply, MetricBundle.deriv_trivial]
    using h1

omit [MeasurableSpace E] [BorelSpace E] [BoundarylessManifold I M] [MeasurableSpace M]
  [BorelSpace M] [T2Space M] [SigmaCompactSpace M] in
/-- Smooth sections of the second bundle, multiplied by functions with support in the product, are
smooth sections of the first one. -/
private theorem isSmooth_smul (h : IsParallelSymbol F F' γ) (hN : T.IsProduct t N J)
    (ht : ∀ x ∈ N, ∀ p, ∑ j, frameDeriv T.frame j t x • γ j p = p) {θ : M → ℝ}
    (hθ : ContMDiff I 𝓘(ℝ) ∞ θ) (hθN : tsupport θ ⊆ N) {u : M → V} (hu : F'.IsSmooth u) :
    F.IsSmooth fun x => θ x • u x := by
  refine MetricBundle.isSmooth_iff.2 fun x => ?_
  by_cases hx : x ∈ tsupport θ
  · refine (isSmoothAt_sum_smul h.adjoint (hN.contMDiffOn.contMDiffAt (hN.isOpen.mem_nhds (hθN hx)))
      ((hu.smul hθ).const_smul (-1) |>.isSmoothAt x)).congr_of_eventuallyEq ?_
    filter_upwards [hN.isOpen.mem_nhds (hθN hx)] with y hy
    conv_lhs => rw [← sum_adjoint (ht y hy) (θ y • u y)]
    simp
  · refine (MetricBundle.isSmooth_zero.isSmoothAt x).congr_of_eventuallyEq ?_
    filter_upwards [(isClosed_tsupport θ).isOpen_compl.mem_nhds hx] with y hy
    rw [image_eq_zero_of_notMem_tsupport hy, zero_smul]
    rfl

variable {S : Lp V 2 T.volume →L[ℝ] Lp V 2 T.volume} {χ ψ : ℝ → ℝ}

omit [TopologicalSpace M] [MeasurableSpace M] in
/-- Products with a function which is one where the other one does not vanish. -/
private theorem indicator_mul_indicator (hψχ : ∀ s ∈ tsupport χ, ψ s = 1) (x : M) :
    N.indicator (fun x => ψ (t x)) x * N.indicator (fun x => χ (t x)) x =
      N.indicator (fun x => χ (t x)) x := by
  by_cases hx : x ∈ N
  · rw [indicator_of_mem hx, indicator_of_mem hx]
    by_cases hs : t x ∈ tsupport χ
    · rw [hψχ _ hs, one_mul]
    · rw [image_eq_zero_of_notMem_tsupport hs, mul_zero]
  · rw [indicator_of_notMem hx, zero_mul, indicator_of_notMem hx]

omit [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
/-- Products of sections with such functions. -/
private theorem lpSmul_lpSmul (hχ : IsBoundedCutoff T.frame (N.indicator fun x => χ (t x)))
    (hψ : IsBoundedCutoff T.frame (N.indicator fun x => ψ (t x)))
    (hψχ : ∀ s ∈ tsupport χ, ψ s = 1) (p : Lp V 2 T.volume) :
    lpSmul V hψ (lpSmul V hχ p) = lpSmul V hχ p := by
  refine Lp.ext ?_
  filter_upwards [coeFn_lpSmul hψ (lpSmul V hχ p), coeFn_lpSmul hχ p] with x h1 h2
  rw [h1, h2, smul_smul, indicator_mul_indicator hψχ]

omit [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
/-- The operator is its own adjoint on sections with support in the product. -/
private theorem adjoint_lpSmul
    (hSc : ∀ {χ : ℝ → ℝ} (hχ : IsBoundedCutoff T.frame (N.indicator fun x => χ (t x)))
      (f : Lp V 2 T.volume), S (lpSmul V hχ f) = lpSmul V hχ (S f))
    (hχ : IsBoundedCutoff T.frame (N.indicator fun x => χ (t x)))
    (hψ : IsBoundedCutoff T.frame (N.indicator fun x => ψ (t x)))
    (hSs : ∀ f g : Lp V 2 T.volume,
      ⟪S (lpSmul V hψ f), lpSmul V hψ g⟫ = ⟪lpSmul V hψ f, S (lpSmul V hψ g)⟫)
    (hψχ : ∀ s ∈ tsupport χ, ψ s = 1) (p : Lp V 2 T.volume) :
    ContinuousLinearMap.adjoint S (lpSmul V hχ p) = S (lpSmul V hχ p) := by
  set q := lpSmul V hχ p
  have e : lpSmul V hψ q = q := lpSmul_lpSmul hχ hψ hψχ p
  refine ext_inner_right ℝ fun g => ?_
  have h2 : ⟪q, S g⟫ = ⟪lpSmul V hψ q, S (lpSmul V hψ g)⟫ := by
    rw [hSc, ← inner_lpSmul, e, e]
  rw [ContinuousLinearMap.adjoint_inner_left, h2, ← hSs, ← inner_lpSmul, ← hSc, e, e]

variable (h : IsParallelSymbol F F' γ) (hγ : IsDiracSymbol γ) (hN : T.IsProduct t N J)
  (ht : ∀ x ∈ N, ∀ p, ∑ j, frameDeriv T.frame j t x • γ j p = p) {Y : M → V →L[ℝ] V}
  (hY : MemLp Y ∞ T.volume)
  (hSc : ∀ {χ : ℝ → ℝ} (hχ : IsBoundedCutoff T.frame (N.indicator fun x => χ (t x)))
    (f : Lp V 2 T.volume), S (lpSmul V hχ f) = lpSmul V hχ (S f))
  {p : Lp V 2 T.volume}
  (hp : ∀ K, ⟪p, F.diracOperator γ (fieldMulL T.volume Y hY + S) K⟫ = 0)
include h hγ hN ht hSc hp

/-- The equation for the products of a section in the cokernel with functions of the time. -/
private theorem exists_jet_indicator (hχ : ContDiff ℝ ∞ χ)
    (hθ : IsBoundedCutoff T.frame (N.indicator fun x => χ (t x)))
    (hc : HasCompactSupport (N.indicator fun x => χ (t x)))
    (hχN : tsupport (N.indicator fun x => χ (t x)) ⊆ N)
    (hS : ContinuousLinearMap.adjoint S (lpSmul V hθ p) = S (lpSmul V hθ p)) :
    ∃ K : F'.jets, F'.jetValue K = lpSmul V hθ p ∧ ∀ᵐ x ∂T.volume,
      ∑ i, (-ContinuousLinearMap.adjoint (γ i)) (F'.jetGradient K x i) +
        ContinuousLinearMap.adjoint (Y x) (F'.jetValue K x) =
          -S (lpSmul V hθ p) x - N.indicator (fun x => deriv χ (t x)) x • p x := by
  set B := fieldMulL T.volume Y hY + S
  have hw (J : F.jets) : ⟪p, F.diracOperator γ 0 J⟫ =
      ⟪-ContinuousLinearMap.adjoint B p, F.jetValue J⟫ := by
    have h1 := hp J
    rw [MetricBundle.diracOperator_eq_add, inner_add_right] at h1
    rw [inner_neg_left, ContinuousLinearMap.adjoint_inner_left]
    exact eq_neg_of_add_eq_zero_left h1
  obtain ⟨K, hK⟩ := h.exists_jet_lpSmul hγ hw hθ hc
  have h1 := h.formalAdjoint_of_jetValue_eq hw hθ hK
  have h2 : lpSmul V hθ (-ContinuousLinearMap.adjoint B p) = -(fieldMulL T.volume _
      (PropertyP.memLp_top_adjoint hY) (lpSmul V hθ p) + S (lpSmul V hθ p)) := by
    rw [← hS, ← PropertyP.adjoint_fieldMulL, ← _root_.add_apply, ← map_add, map_neg, neg_inj]
    refine ext_inner_right ℝ fun g => ?_
    rw [inner_lpSmul, ContinuousLinearMap.adjoint_inner_left,
      ContinuousLinearMap.adjoint_inner_left, inner_lpSmul, _root_.add_apply, _root_.add_apply,
      T.fieldMulL_lpSmul, hSc, map_add]
  refine ⟨K, hK, ?_⟩
  set q := lpSmul V hθ p
  rw [MetricBundle.formalAdjoint, map_zero, h2] at h1
  filter_upwards [MetricBundle.coeFn_diracOperator_zero
      (γ := fun i => -ContinuousLinearMap.adjoint (γ i)) K,
    T.coeFn_lpSymbol (γ := fun i => -ContinuousLinearMap.adjoint (γ i)) hθ p,
    Lp.coeFn_add (-(fieldMulL T.volume _ (PropertyP.memLp_top_adjoint hY) q + S q))
      (T.lpSymbol (fun i => -ContinuousLinearMap.adjoint (γ i)) hθ p),
    Lp.coeFn_neg (fieldMulL T.volume _ (PropertyP.memLp_top_adjoint hY) q + S q),
    Lp.coeFn_add (fieldMulL T.volume _ (PropertyP.memLp_top_adjoint hY) q) (S q),
    coeFn_fieldMulL (PropertyP.memLp_top_adjoint hY) q] with x h3 h4 h5 h6 h7 h8
  rw [← h3, h1, h5, Pi.add_apply, h6, Pi.neg_apply, h7, Pi.add_apply, h8, h4, hK]
  have h9 : ∑ i, frameDeriv T.frame i (N.indicator fun x => χ (t x)) x •
      (-ContinuousLinearMap.adjoint (γ i)) (p x) =
        -(N.indicator (fun x => deriv χ (t x)) x • p x) := by
    by_cases hx : x ∈ N
    · rw [indicator_of_mem hx]
      conv_rhs => rw [← sum_adjoint (ht x hx) (p x), Finset.smul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [frameDeriv_indicator hN hχ hx, _root_.neg_apply, smul_neg, mul_smul]
    · rw [indicator_of_notMem hx, zero_smul, neg_zero]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [← MetricBundle.deriv_trivial, MetricBundle.deriv_eq_zero_of_notMem_tsupport i
        fun h0 => hx (hχN h0), zero_smul]
  rw [h9]
  abel

variable [Nonempty M] (hY' : ∀ u, F.IsSmooth u → F'.IsSmooth fun x => Y x (u x)) (hO : IsOpen O)
  (hOJ : O ⊆ J) (hSm : ∀ (m : ℕ) (f : Lp V 2 T.volume), F.MemLoc m f → F'.MemLoc m (S f))
  (hSs : ∀ {χ : ℝ → ℝ} (hχ : IsBoundedCutoff T.frame (N.indicator fun x => χ (t x))),
    ContDiff ℝ ∞ χ → HasCompactSupport χ → tsupport χ ⊆ O → ∀ f g : Lp V 2 T.volume,
      ⟪S (lpSmul V hχ f), lpSmul V hχ g⟫ = ⟪lpSmul V hχ f, S (lpSmul V hχ g)⟫)
include hY' hO hOJ hSm hSs

/-- The products with functions of the time are of every Sobolev class. -/
private theorem memLoc_indicator (m : ℕ) (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ)
    (hχO : tsupport χ ⊆ O) :
    F'.MemLoc (m + 1) fun x => N.indicator (fun x => χ (t x)) x • p x := by
  induction m using Nat.strong_induction_on generalizing χ with
  | _ m ih =>
  obtain ⟨ψ, hψ, hψc, hψO, hψχ⟩ := exists_contDiff_one hc hO hχO
  obtain ⟨h1, h2, h3⟩ := hN.contMDiff_indicator hχ hc (hχO.trans hOJ)
  obtain ⟨k1, k2, k3⟩ := hN.contMDiff_indicator hψ hψc (hψO.trans hOJ)
  have hθ := MetricBundle.isBoundedCutoff_of_hasCompactSupport T h1 h2
  have hη := MetricBundle.isBoundedCutoff_of_hasCompactSupport T k1 k2
  obtain ⟨K, hK, hKp⟩ := exists_jet_indicator h hγ hN ht hY hSc hp hχ hθ h2
    (h3.trans inter_subset_left) (adjoint_lpSmul hSc hθ hη (hSs hη hψ hψc hψO) hψχ p)
  set q := lpSmul V hθ p
  have hq : F'.jetValue K =ᵐ[T.volume] fun x => N.indicator (fun x => χ (t x)) x • p x := by
    rw [hK]
    exact coeFn_lpSmul hθ p
  have hK1 := MetricBundle.isLocalJet_jet K
  rcases m with _ | m
  · exact hK1.memLoc.congr_ae hq
  -- the product with a function which is one where `χ` does not vanish is a section of `F`
  have key {g : M → V} (hg : F'.MemLoc (m + 1) g)
      (h0 : ∀ᵐ x ∂T.volume, N.indicator (fun x => ψ (t x)) x • g x = g x) :
      F.MemLoc (m + 1) g := by
    exact (hg.field (Z := fun x => N.indicator (fun x => ψ (t x)) x • ContinuousLinearMap.id ℝ V)
      fun u hu => isSmooth_smul h hN ht k1 (k3.trans inter_subset_left) hu).congr_ae h0
  have e : lpSmul V hη q = q := lpSmul_lpSmul hθ hη hψχ p
  have h4 := (ih m m.lt_succ_self hχ hc hχO).congr_ae (coeFn_lpSmul hθ p).symm
  have h5 : F.MemLoc (m + 1) q := key h4 (by
    filter_upwards [coeFn_lpSmul hη q] with x hx
    rw [← hx, e])
  have h6 : F.MemLoc (m + 1) (S q) := key (hSm _ _ h5) (by
    filter_upwards [coeFn_lpSmul hη (S q)] with x hx
    rw [← hx, ← hSc, e])
  have h7 := key (ih m m.lt_succ_self (contDiff_infty_iff_deriv.1 hχ).2 hc.deriv
    (tsupport_deriv_subset.trans hχO)) (ae_of_all _ fun x => by
      rw [smul_smul, indicator_mul_indicator fun s hs => hψχ s (tsupport_deriv_subset hs)])
  refine (hK1.memLoc_succ T.finrank_eq h.adjoint hγ.adjoint
    (Z := fun x => ContinuousLinearMap.adjoint (Y x))
    (fun x u hu => MetricBundle.isSmoothAt_adjoint hY' hu) (q := 0)
    ⟨fun _ _ _ => by simp, fun _ _ _ _ => by simp⟩ (by simpa using hKp)
    (by rwa [hK]) ?_).congr_ae hq
  exact ((h6.const_smul (-1)).sub h7).congr_ae (ae_of_all _ fun x => by simp)

/-- **Smoothness of the cokernel on products.**  The product of a section in the cokernel with a
function of the time is smooth, and it solves the adjoint equation up to the derivative of the
function. -/
theorem exists_isSmooth_indicator (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ)
    (hχO : tsupport χ ⊆ O) : ∃ (f : Lp V 2 T.volume) (w : M → V), f =ᵐ[T.volume] w ∧
      F.IsSmooth w ∧ F'.IsSmooth w ∧
      (∀ᵐ x ∂T.volume, w x = N.indicator (fun x => χ (t x)) x • p x) ∧ ∀ᵐ x ∂T.volume,
        ∑ i, ContinuousLinearMap.adjoint (γ i) (F'.deriv i w x) =
          ContinuousLinearMap.adjoint (Y x) (w x) + S f x +
            N.indicator (fun x => deriv χ (t x)) x • p x := by
  obtain ⟨ψ, hψ, hψc, hψO, hψχ⟩ := exists_contDiff_one hc hO hχO
  obtain ⟨h1, h2, h3⟩ := hN.contMDiff_indicator hχ hc (hχO.trans hOJ)
  obtain ⟨k1, k2, k3⟩ := hN.contMDiff_indicator hψ hψc (hψO.trans hOJ)
  have hθ := MetricBundle.isBoundedCutoff_of_hasCompactSupport T h1 h2
  have hη := MetricBundle.isBoundedCutoff_of_hasCompactSupport T k1 k2
  obtain ⟨K, hK, hKp⟩ := exists_jet_indicator h hγ hN ht hY hSc hp hχ hθ h2
    (h3.trans inter_subset_left) (adjoint_lpSmul hSc hθ hη (hSs hη hψ hψc hψO) hψχ p)
  obtain ⟨w, hw, hpw⟩ := MetricBundle.exists_isSmooth_of_forall_memLoc (F := F') fun m =>
    (memLoc_indicator h hγ hN ht hY hSc hp hY' hO hOJ hSm hSs m hχ hc hχO).of_le (Nat.le_succ m)
  have hKw : F'.jetValue K =ᵐ[T.volume] w := by
    rw [hK]
    exact (coeFn_lpSmul hθ p).trans hpw
  have h4 := ((MetricBundle.isLocalJet_jet K).congr hKw (ae_eq_refl _)).ae_eq hw.isLocalJet
  refine ⟨lpSmul V hθ p, w, (coeFn_lpSmul hθ p).trans hpw, ?_, hw, hpw.symm, ?_⟩
  · have h5 : (fun x => N.indicator (fun x => ψ (t x)) x • w x) = w :=
      eqOn_univ _ _ |>.1 (MetricBundle.eqOn_of_ae_eq isOpen_univ
        (fun x _ => (hw.smul k1).isSmoothAt x) (fun x _ => hw.isSmoothAt x) (by
          filter_upwards [hpw] with x hx _
          rw [← hx, smul_smul, indicator_mul_indicator hψχ]))
    rw [← h5]
    exact isSmooth_smul h hN ht k1 (k3.trans inter_subset_left) hw
  · filter_upwards [hKp, hKw, h4] with x h5 h6 h7
    rw [h6, h7, ← eq_sub_iff_add_eq] at h5
    simp only [_root_.neg_apply, Finset.sum_neg_distrib] at h5
    rw [← neg_inj]
    refine h5.trans ?_
    abel

end FurtherProofs.InstantonKnot.IsParallelSymbol
