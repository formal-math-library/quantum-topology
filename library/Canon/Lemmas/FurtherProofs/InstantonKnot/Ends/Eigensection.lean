/-
The lowest eigensection of the covariant Laplacian over a closed manifold.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Ends.ClosedBound
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.BundleCurvature
import Canon.Lemmas.FurtherProofs.InstantonKnot.Hessian.Extended
import Canon.Lemmas.FurtherProofs.InstantonKnot.Hessian.Family

/-!
# The lowest eigensection

Among the sections of a metric bundle over a closed manifold whose square has integral one, the
integral of the square of the covariant derivative has a minimum, which is a smooth eigensection of
the covariant Laplacian.  This is shown for the dimensions in which the Laplacian is, up to a term
of order zero, the square of an operator of Dirac type on a larger bundle.  Over a three-manifold
this is the operator `(f, a) ↦ (div a, curl a - grad f)`.

## Main definitions

* `FurtherProofs.InstantonKnot.IsLaplaceSymbol`: the symbol of the operator.
* `FurtherProofs.InstantonKnot.MetricBundle.IsLowestEigensection`: lowest eigensections.

## Main results

* `FurtherProofs.InstantonKnot.IsLaplaceSymbol.exists_isLowestEigensection`: they exist.
* `FurtherProofs.InstantonKnot.MetricBundle.exists_isLowestEigensection`: three-manifolds.
-/

open Set Module MeasureTheory Manifold
open scoped Manifold ContDiff Topology RealInnerProductSpace

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {N : Type*} [TopologicalSpace N] [ChartedSpace H N]
  [IsManifold I ∞ N] {n : ℕ} {T : MetricFrame I N n} {V : Type*} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]

/-- The symbol `σ` of an operator of Dirac type on the sections of `G`, and a parallel isometry `L`
of `F` to `G`, such that the square of the operator is the covariant Laplacian on the sections of
`F`, up to a term of order zero. -/
structure IsLaplaceSymbol (F : MetricBundle T V) (G : MetricBundle T W) (σ : Fin n → W →L[ℝ] W)
    (L : V →L[ℝ] W) : Prop where
  isParallelSymbol : IsParallelSymbol G G σ
  inner_symbol (i : Fin n) (p q : W) : ⟪σ i p, q⟫ = -⟪p, σ i q⟫
  symbol_symbol (i j : Fin n) (p : W) :
    σ i (σ j p) + σ j (σ i p) = (if i = j then (-2 : ℝ) else 0) • p
  isParallel : IsParallel F G (L : V →ₗ[ℝ] W)
  inner_map (p q : V) : ⟪L p, L q⟫ = ⟪p, q⟫
  inner_symbol_map (i j : Fin n) (hij : i ≠ j) (p q : V) : ⟪σ i (L p), σ j (L q)⟫ = 0

/-- A **lowest eigensection** of the covariant Laplacian, with the eigenvalue `μ`. -/
structure MetricBundle.IsLowestEigensection [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] [MeasurableSpace N] [BorelSpace N] [FiniteDimensional ℝ V]
    (F : MetricBundle T V) (μ : ℝ) (f : N → V) : Prop where
  isSmooth : F.IsSmooth f
  integral_eq_one : ∫ x, ‖f x‖ ^ 2 ∂T.volume = 1
  divergence_gradient (x : N) : F.divergence (F.gradient f) x = -(μ • f x)
  le_integral (g : N → V) (hg : F.IsSmooth g) :
    μ * ∫ x, ‖g x‖ ^ 2 ∂T.volume ≤ ∫ x, ‖F.gradient g x‖ ^ 2 ∂T.volume

/-- A parallel symbol after a parallel map. -/
theorem IsParallelSymbol.comp {V' : Type*} [NormedAddCommGroup V'] [InnerProductSpace ℝ V']
    {F : MetricBundle T V} {F' : MetricBundle T V'} {G : MetricBundle T W}
    {γ : Fin n → V' →L[ℝ] W} (hγ : IsParallelSymbol F' G γ) {L : V →L[ℝ] V'}
    (hL : IsParallel F F' (L : V →ₗ[ℝ] V')) : IsParallelSymbol F G fun i => γ i ∘L L where
  turn {k x} hk i p := by
    have h := hL.turn hk p
    simp only [ContinuousLinearMap.coe_coe] at h
    simp only [ContinuousLinearMap.comp_apply, hγ.turn hk, h]
  form {k x} hk i j p := by
    have h := hL.form hk i p
    simp only [ContinuousLinearMap.coe_coe] at h
    simp only [ContinuousLinearMap.comp_apply, hγ.form hk, h]

namespace IsLaplaceSymbol

variable {F : MetricBundle T V} {G : MetricBundle T W} {σ : Fin n → W →L[ℝ] W} {L : V →L[ℝ] W}
  (h : IsLaplaceSymbol F G σ L)
include h

/-- The operator preserves the norm of the covariant derivative of a section. -/
theorem norm_symbolMap (a : PiLp 2 fun _ : Fin n => V) :
    ‖symbolMap (fun i => σ i ∘L L) a‖ = ‖a‖ := by
  have h1 (i j : Fin n) : ⟪σ i (L (a i)), σ j (L (a j))⟫ = if i = j then ‖a i‖ ^ 2 else 0 := by
    split_ifs with hij
    · subst hij
      have h2 := congrArg (fun v => ⟪L (a i), v⟫) (h.symbol_symbol i i (L (a i)))
      simp only [if_pos, inner_add_right, inner_smul_right, h.inner_map,
        real_inner_self_eq_norm_sq] at h2
      rw [h.inner_symbol]
      linarith
    · exact h.inner_symbol_map i j hij _ _
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  rw [← real_inner_self_eq_norm_sq, PiLp.norm_sq_eq_of_L2, symbolMap_apply, sum_inner]
  simp only [ContinuousLinearMap.comp_apply, inner_sum, h1]
  simp

variable [FiniteDimensional ℝ V] [FiniteDimensional ℝ W]

/-- The adjoint of the isometry is a left inverse. -/
theorem adjoint_map (p : V) : ContinuousLinearMap.adjoint L (L p) = p :=
  ext_inner_right ℝ fun q => by rw [ContinuousLinearMap.adjoint_inner_left, h.inner_map]

omit h in
/-- The curvature of `F`, contracted with the symbol. -/
def curvaturePart [FiniteDimensional ℝ E] (F : MetricBundle T V) (σ : Fin n → W →L[ℝ] W)
    (L : V →L[ℝ] W) (x : N) : W →L[ℝ] W :=
  (-(1 / 2 : ℝ)) • ∑ i, ∑ j,
    σ j ∘L σ i ∘L L ∘L F.curvatureMap i j x ∘L ContinuousLinearMap.adjoint L

variable [FiniteDimensional ℝ E] [I.Boundaryless] {f : N → V}

/-- **The square of the operator** on a section. -/
theorem sum_symbol_symbolMap (hf : F.IsSmooth f) (x : N) :
    ∑ i, σ i (G.deriv i (fun y => symbolMap (fun i => σ i ∘L L) (F.gradient f y)) x) =
      -L (F.divergence (F.gradient f) x) + curvaturePart F σ L x (L (f x)) := by
  have h1 := (isParallelSymbol_iff.1 (h.isParallelSymbol.comp h.isParallel)).deriv
    ((MetricBundle.isSmooth_gradient hf).isDiffAt x)
  simp only [ContinuousLinearMap.coe_coe, symbolMap_apply, ContinuousLinearMap.comp_apply] at h1 ⊢
  simp only [h1, map_sum]
  set D := fun i j => F.forms.deriv i (F.gradient f) x j with hD
  have h2 (i j : Fin n) : σ i (σ j (L (D i j))) + σ j (σ i (L (D j i))) =
      (if i = j then (-2 : ℝ) else 0) • L (D i j) -
        σ j (σ i (L (F.curvatureMap i j x (f x)))) := by
    rw [← h.symbol_symbol, ← MetricBundle.extDeriv_gradient (hf.isSmoothAt x)]
    simp only [MetricBundle.extDeriv, map_sub, hD]
    abel
  have h3 : (2 : ℝ) • ∑ i, ∑ j, σ i (σ j (L (D i j))) =
      ∑ i, ∑ j, (σ i (σ j (L (D i j))) + σ j (σ i (L (D j i)))) := by
    simp only [Finset.sum_add_distrib, two_smul]
    exact congrArg _ Finset.sum_comm
  refine smul_right_injective W (two_ne_zero' ℝ) (h3.trans ?_)
  simp only [h2, Finset.sum_sub_distrib, curvaturePart, MetricBundle.divergence]
  simp [h.adjoint_map, smul_smul, hD, map_sum, Finset.smul_sum]
  exact sub_eq_add_neg _ _

omit [I.Boundaryless] in
/-- The curvature has no part in the sections of `F`. -/
theorem adjoint_curvaturePart [BoundarylessManifold I N] (x : N) (w : W) :
    ContinuousLinearMap.adjoint L (curvaturePart F σ L x w) = 0 := by
  refine ext_inner_right ℝ fun q => ?_
  have h1 (i j : Fin n) (p : V) : ⟪σ j (σ i (L (F.curvatureMap i j x p))), L q⟫ = 0 := by
    rw [h.inner_symbol, neg_eq_zero]
    obtain rfl | hij := eq_or_ne i j
    · simp [F.curvatureMap_self]
    · exact h.inner_symbol_map i j hij _ _
  rw [ContinuousLinearMap.adjoint_inner_left, inner_zero_left]
  simp [curvaturePart, sum_inner, inner_smul_left, h1]

/-- The curvature is a smooth field of linear maps. -/
theorem isSmooth_curvaturePart {u : N → W} (hu : G.IsSmooth u) :
    G.IsSmooth fun x => curvaturePart F σ L x (u x) := by
  set L' := ContinuousLinearMap.adjoint L
  have hL' : IsParallel G F (L' : W →ₗ[ℝ] V) := h.isParallel.adjoint
  have hf : F.IsSmooth fun x => L' (u x) := hL'.isSmooth hu
  have h1 := (isParallelSymbol_iff.1 (h.isParallelSymbol.comp h.isParallel)).isSmooth
    (MetricBundle.isSmooth_gradient hf)
  have h2 := (isParallelSymbol_iff.1 h.isParallelSymbol).isSmooth
    (MetricBundle.isSmooth_gradient h1)
  convert h2.sub ((h.isParallel.comp hL').isSmooth h2) using 2 with x
  have h3 : curvaturePart F σ L x (L (L' (u x))) = curvaturePart F σ L x (u x) := by
    simp [curvaturePart, L', h.adjoint_map]
  have h4 := h.sum_symbol_symbolMap hf x
  rw [h3] at h4
  simp only [ContinuousLinearMap.coe_coe, symbolMap_apply, MetricBundle.gradient_apply] at h4 ⊢
  rw [h4, LinearMap.comp_apply, ContinuousLinearMap.coe_coe, ContinuousLinearMap.coe_coe, map_add,
    map_neg, h.adjoint_map, h.adjoint_curvaturePart, add_zero, map_neg, add_sub_cancel_left]

variable [MeasurableSpace E] [BorelSpace E] [T2Space N] [CompactSpace N]

/-- The operator on a section. -/
private theorem operator_apply (hf : F.IsSmooth f) :
    ⇑(h.isParallelSymbol.operator (.mk G (fun x => L (f x)) (h.isParallel.isSmooth hf))) =
      fun x => symbolMap (fun i => σ i ∘L L) (F.gradient f x) := by
  funext x
  have h1 := h.isParallel.deriv (hf.isDiffAt x)
  simp only [ContinuousLinearMap.coe_coe] at h1
  simp only [h.isParallelSymbol.operator_apply, SmoothSection.coe_mk, h1, symbolMap_apply,
    ContinuousLinearMap.comp_apply, MetricBundle.gradient_apply]

private theorem operator_operator_apply (hf : F.IsSmooth f) (x : N) :
    h.isParallelSymbol.operator (h.isParallelSymbol.operator
      (.mk G (fun x => L (f x)) (h.isParallel.isSmooth hf))) x =
        -L (F.divergence (F.gradient f) x) + curvaturePart F σ L x (L (f x)) := by
  rw [h.isParallelSymbol.operator_apply, h.operator_apply hf, h.sum_symbol_symbolMap hf]

variable [MeasurableSpace N] [BorelSpace N]

/-- **The lowest eigensection of the covariant Laplacian.** -/
theorem exists_isLowestEigensection [Nontrivial V] [Nonempty N] :
    ∃ μ f, F.IsLowestEigensection μ f := by
  -- a section which does not vanish
  obtain ⟨p, hp⟩ := exists_ne (0 : V)
  obtain ⟨x₀⟩ := ‹Nonempty N›
  obtain ⟨s, hs, hs'⟩ := F.exists_read_eventuallyEq (T.mem_source_index x₀) p
  have hs0 : s x₀ ≠ 0 := fun h => hp (by rw [← hs'.self_of_nhds, MetricBundle.read, h, map_zero])
  set L' := ContinuousLinearMap.adjoint L
  have hL' : IsParallel G F (L' : W →ₗ[ℝ] V) := h.isParallel.adjoint
  have hσ := h.isParallelSymbol
  set D : Module.End ℝ (SmoothSection G) := hσ.operator
  -- the square of the operator on the sections of `F`
  have hD {u : SmoothSection G} (hu : ∀ x, L (L' (u x)) = u x) (x : N) :
      D (D u) x = -L (F.divergence (F.gradient fun x => L' (u x)) x) +
        curvaturePart F σ L x (u x) := by
    have hf : F.IsSmooth fun x => L' (u x) := hL'.isSmooth u.isSmooth
    have h1 : .mk G (fun x => L (L' (u x))) (h.isParallel.isSmooth hf) = u :=
      DFunLike.ext _ _ hu
    have h2 := h.operator_operator_apply hf x
    rwa [h1, hu] at h2
  have hR {u : SmoothSection G} (hu : ∀ x, L (L' (u x)) = u x) (x : N) :
      D (D u) x = L (L' (D (D u) x)) + curvaturePart F σ L x (u x) := by
    rw [hD hu, map_add, map_neg, h.adjoint_map, h.adjoint_curvaturePart, add_zero, map_neg]
  have hLL (q : W) : L' (L (L' q)) = L' q := h.adjoint_map _
  have hζ (q r : W) : ⟪L (L' q), r⟫ = ⟪q, L (L' r)⟫ := by
    rw [← ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.adjoint_inner_left]
  set ζ : W →L[ℝ] W := L ∘L L' with hζ0
  have hζt (k : T.Index) (x : N) (hx : x ∈ T.source k) (q : W) :
      G.turn k x (ζ q) = ζ (G.turn k x q) := (h.isParallel.comp hL').turn hx q
  have hY (k : T.Index) (p : W) : ContMDiffOn I 𝓘(ℝ, W) ∞
      (fun x => G.turn k x ((0 : N → W →L[ℝ] W) x ((G.turn k x).symm p))) (T.source k) :=
    (contMDiffOn_const (c := 0)).congr fun x _ => map_zero (G.turn k x)
  have hDY (u : SmoothSection G) (x : N) :
      D u x = ∑ i, σ i (G.deriv i u x) + (0 : N → W →L[ℝ] W) x (u x) :=
    (hσ.operator_apply u x).trans (add_zero _).symm
  have hsymm : D.IsSymmetric := hσ.isSymmetric_operator h.inner_symbol
  have hρ' := MetricBundle.contMDiffOn_turn_comp
    (Y := fun x => (curvaturePart F σ L x).toLinearMap) fun u hu => h.isSmooth_curvaturePart hu
  obtain ⟨w, hw⟩ : ∃ w : SmoothSection G, ∀ x, w x = L (s x) :=
    ⟨.mk G _ (h.isParallel.isSmooth hs), fun x => rfl⟩
  obtain ⟨μ, u, hu, hu1, hu2, hmin⟩ := MetricBundle.exists_square_eq_smul h.inner_symbol
    h.symbol_symbol (fun k x hx i p => hσ.turn hx i p) hY hDY hsymm (ζ := ζ)
    (fun q => congrArg L (hLL q)) hζ hζt (ρ := curvaturePart F σ L) hρ' (fun u hu x => hR hu x)
    (w := w) (fun x => by rw [hw]; exact congrArg L (h.adjoint_map _)) fun h0 => hs0 <| by
      rw [← h.adjoint_map (s x₀), ← hw, h0]
      exact map_zero L'
  have hf : F.IsSmooth fun x => L' (u x) := hL'.isSmooth u.isSmooth
  have hn (f : N → V) (hf : F.IsSmooth f) :
      ‖SmoothSection.mk G (fun x => L (f x)) (h.isParallel.isSmooth hf)‖ ^ 2 =
        ∫ x, ‖f x‖ ^ 2 ∂T.volume := by
    rw [← real_inner_self_eq_norm_sq, SmoothSection.inner_def]
    simp only [SmoothSection.coe_mk, h.inner_map, real_inner_self_eq_norm_sq]
  refine ⟨μ, fun x => L' (u x), hf, ?_, fun x => ?_, fun g hg => ?_⟩
  · rw [← hn _ hf, ← one_pow 2, ← hu1]
    exact congrArg (‖·‖ ^ 2) (DFunLike.ext _ _ hu)
  · have h1 : L' (L (L' (D (D u) x))) = L' (μ • u x) := congrArg L' (hu2 x)
    rw [hLL, hD hu, map_add, map_neg, h.adjoint_map, h.adjoint_curvaturePart, add_zero,
      map_smul] at h1
    exact neg_eq_iff_eq_neg.1 h1
  · have h1 := hmin (.mk G (fun x => L (g x)) (h.isParallel.isSmooth hg))
      fun x => congrArg L (h.adjoint_map (g x))
    rw [hn g hg] at h1
    refine h1.trans_eq ?_
    rw [← real_inner_self_eq_norm_sq, SmoothSection.inner_def]
    simp only [D, h.operator_apply hg, real_inner_self_eq_norm_sq, h.norm_symbolMap]

end IsLaplaceSymbol

/-- The symbol of the operator `(f, a) ↦ (div a, curl a - grad f)` on a three-manifold. -/
theorem isLaplaceSymbol_hessianSymbol [FiniteDimensional ℝ E] [FiniteDimensional ℝ V]
    {T : MetricFrame I N 3} (F : MetricBundle T V) :
    IsLaplaceSymbol F (F.prod F.forms) (hessianSymbol V)
      ((WithLp.prodContinuousLinearEquiv 2 ℝ V (PiLp 2 fun _ : Fin 3 => V)).symm ∘L
        .inl ℝ V (PiLp 2 fun _ : Fin 3 => V)) where
  isParallelSymbol := isParallelSymbol_hessianSymbol F
  inner_symbol := inner_hessianMap
  symbol_symbol := hessianMap_hessianMap
  isParallel :=
    { turn := fun {k x} _ p => WithLp.ofLp_injective 2 (Prod.ext rfl (map_zero (F.forms.turn k x)))
      form := fun {k x} _ i p =>
        WithLp.ofLp_injective 2 (Prod.ext rfl (map_zero (F.forms.form k i x))) }
  inner_map p q := by
    show ⟪p, q⟫ + ⟪(0 : PiLp 2 fun _ : Fin 3 => V), 0⟫ = _
    rw [inner_zero_left, add_zero]
  inner_symbol_map i j hij p q := by
    set P : WithLp 2 (V × PiLp 2 fun _ : Fin 3 => V) := WithLp.toLp 2 (p, 0)
    set Q : WithLp 2 (V × PiLp 2 fun _ : Fin 3 => V) := WithLp.toLp 2 (q, 0)
    show ⟪(hessianMap i P).fst, (hessianMap j Q).fst⟫ +
      ⟪(hessianMap i P).snd, (hessianMap j Q).snd⟫ = 0
    simp only [PiLp.inner_apply, hessianMap_fst, hessianMap_snd, Fin.sum_univ_three, P, Q]
    fin_cases i <;> fin_cases j <;> simp at hij ⊢

/-- **The lowest eigensection** over a closed three-manifold. -/
theorem MetricBundle.exists_isLowestEigensection [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] [I.Boundaryless] [T2Space N] [CompactSpace N] [MeasurableSpace N] [BorelSpace N]
    [FiniteDimensional ℝ V] [Nontrivial V] [Nonempty N] {T : MetricFrame I N 3}
    (F : MetricBundle T V) : ∃ μ f, F.IsLowestEigensection μ f :=
  (isLaplaceSymbol_hessianSymbol F).exists_isLowestEigensection

end FurtherProofs.InstantonKnot
