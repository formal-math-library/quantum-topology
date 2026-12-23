/-
Deformations to complex linear operators over a four-orbifold with ends in Sobolev spaces.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.SobolevSizes
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.TameTerms
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.Deformation
import Canon.Lemmas.FurtherProofs.SingularSigns.Limits

/-!
# Deformations lose no regularity

Over a four-orbifold with cylindrical ends a smooth self-dual two-form of length one, which is given
by one-forms on the slices far out, gives the complex linear part of the linearised equation of
anti-self-duality.  The deformations to it along the time, also those with a small exponential
weight, differ from the equation by terms of order zero, which are bounded in the Sobolev norms of
each order, uniformly in the time and in the weight.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.Ends.exists_isTame_weightTerm`,
  `FurtherProofs.Orbifold.QuaternionBundle.Ends.exists_orderSize_gradient_time_le`: weights which
  are functions of the time.
* `FurtherProofs.Orbifold.QuaternionBundle.Ends.IsClock.exists_isTame_withWeight`,
  `FurtherProofs.Orbifold.QuaternionBundle.Ends.exists_isTame_complexPart`: the weight and the
  complex linear part.
* `FurtherProofs.Orbifold.QuaternionBundle.Ends.IsClock.exists_isTame_switch`: operators which
  change along the time.
* `FurtherProofs.Orbifold.QuaternionBundle.Ends.exists_isTame_zero`: the perturbation.
-/

open scoped ContDiff ENNReal NNReal Quaternion Topology
open Set MeasureTheory
open FurtherProofs.InstantonKnot (ImaginaryForm fieldForm formProduct imaginarySymbol mapForm
  symbolMap toForm_imaginaryPart toForm_imaginaryProduct toForm_imaginarySymbol valueSymbol
  valueSymbol_formProduct)
open FurtherProofs.PropertyP (FormSpace)
open SingularInstanton (endTransition)

noncomputable section

namespace FurtherProofs.Orbifold

section Tame

variable {U V Z W E X : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup V] [Module ℝ V]
  [AddCommGroup Z] [Module ℝ Z] [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup E]
  [NormedSpace ℝ E] [NormedAddCommGroup X] [NormedSpace ℝ X] {i : U →ₗ[ℝ] W} {j : V →ₗ[ℝ] E}
  {l : Z →ₗ[ℝ] X} {ν : ℕ → Seminorm ℝ U} {μ : ℕ → Seminorm ℝ V} {ρ : ℕ → Seminorm ℝ Z} {k : ℕ}
  {K K' : ℝ≥0} {B B' : W →L[ℝ] E} {D : E →L[ℝ] X}

/-- **Sums** of tame operators. -/
theorem IsTame.add (h : IsTame i j ν μ k K B) (h' : IsTame i j ν μ k K' B') :
    IsTame i j ν μ k (K + K') (B + B') := fun u => by
  obtain ⟨v, hv, hvm⟩ := h u
  obtain ⟨v', hv', hvm'⟩ := h' u
  refine ⟨v + v', by rw [add_apply, hv, hv', map_add], fun m hm => ?_⟩
  rw [NNReal.coe_add, add_mul]
  exact (map_add_le_add _ _ _).trans (add_le_add (hvm m hm) (hvm' m hm))

/-- **Multiples** of tame operators. -/
theorem IsTame.smul (h : IsTame i j ν μ k K B) (c : ℝ) :
    IsTame i j ν μ k (‖c‖₊ * K) (c • B) := fun u => by
  obtain ⟨v, hv, hvm⟩ := h u
  refine ⟨c • v, by rw [smul_apply, hv, map_smul], fun m hm => ?_⟩
  rw [map_smul_eq_mul, NNReal.coe_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hvm m hm) (norm_nonneg c)

/-- **Compositions** of tame operators. -/
theorem IsTame.comp (h' : IsTame j l μ ρ k K' D) (h : IsTame i j ν μ k K B) :
    IsTame i l ν ρ k (K' * K) (D ∘L B) := fun u => by
  obtain ⟨v, hv, hvm⟩ := h u
  obtain ⟨z, hz, hzm⟩ := h' v
  refine ⟨z, by rw [ContinuousLinearMap.comp_apply, hv, hz], fun m hm => (hzm m hm).trans ?_⟩
  rw [NNReal.coe_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hvm m hm) K'.coe_nonneg

theorem IsTame.mono (h : IsTame i j ν μ k K B) (hK : K ≤ K') :
    IsTame i j ν μ k K' B := fun u => (h u).imp fun _ hv => ⟨hv.1, fun m hm =>
      (hv.2 m hm).trans (mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.2 hK) (apply_nonneg _ _))⟩

end Tame

/-- The derivatives of the transition are bounded. -/
private theorem exists_abs_iteratedDeriv_endTransition_le (m : ℕ) :
    ∃ C : ℝ≥0, ∀ t, |iteratedDeriv m endTransition t| ≤ C := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 0)).exists_bound_of_continuousOn
    (contDiff_endTransition.continuous_iteratedDeriv m (by exact_mod_cast le_top)).continuousOn
  have h (c : ℝ) (hc : |c| ≤ 1) {t : ℝ} (h : endTransition =ᶠ[𝓝 t] fun _ => c) :
      |iteratedDeriv m endTransition t| ≤ 1 := by
    rw [h.iteratedDeriv_eq, iteratedDeriv_const]
    split_ifs <;> simp [hc]
  refine ⟨max C.toNNReal 1, fun t => ?_⟩
  rw [NNReal.coe_max]
  rcases lt_or_ge t (-1) with ht | ht
  · refine (h 1 (by simp) ?_).trans (le_max_right _ _)
    filter_upwards [Iio_mem_nhds ht] with s hs
    exact Real.smoothTransition.one_of_one_le (by linarith [mem_Iio.1 hs])
  rcases le_or_gt t 0 with ht' | ht'
  · exact (hC t ⟨ht, ht'⟩).trans (C.le_coe_toNNReal.trans (le_max_left _ _))
  · refine (h 0 (by simp) ?_).trans (le_max_right _ _)
    filter_upwards [Ioi_mem_nhds ht'] with s hs
    exact Real.smoothTransition.zero_of_nonpos (by linarith [mem_Ioi.1 hs])

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [OrbifoldSpace I M] {T : MetricFrame I M 4} {F : QuaternionBundle T}

private theorem isParallelPairing_formProduct (F : QuaternionBundle T) :
    IsParallelPairing (MetricBundle.trivial T ℝ).values F.forms F.forms (formProduct ℍ[ℝ]) :=
  F.cover.isParallelPairing_formProduct

private theorem isParallelPairing_formProduct_values (F : QuaternionBundle T) :
    IsParallelPairing (MetricBundle.trivial T ℝ).values F.values F.values (formProduct ℍ[ℝ]) :=
  F.cover.isParallelPairing_formProduct_values

private theorem re_formProduct (a : PiLp 2 fun _ : Fin 4 => ℝ) (b : FormSpace)
    (h : ∀ k, (b k).re = 0) (k : Fin 4) : (formProduct ℍ[ℝ] a b k).re = 0 := by
  simp [InstantonKnot.formProduct_apply, Fin.sum_univ_four, h]

/-- The product of a one-form with a form, followed by the symbol of the equation. -/
private def symbolPairing {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (B : V →ₗ[ℝ] FormSpace →ₗ[ℝ] FormSpace) :
    (PiLp 2 fun _ : Fin 4 => V) →ₗ[ℝ] FormSpace →ₗ[ℝ] FormSpace :=
  ((mapForm 4 ∘ₗ B.flip).compr₂ (symbolMap (valueSymbol ℍ[ℝ])).toLinearMap).flip

private theorem symbolPairing_apply {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (B : V →ₗ[ℝ] FormSpace →ₗ[ℝ] FormSpace) (a : PiLp 2 fun _ : Fin 4 => V) (b : FormSpace) :
    symbolPairing B a b = ∑ i, valueSymbol ℍ[ℝ] i (B (a i) b) :=
  InstantonKnot.symbolMap_apply (valueSymbol ℍ[ℝ]) (mapForm 4 (B.flip b) a)

private theorem isParallelPairing_symbolPairing {V : Type} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {G₀ : MetricBundle T V}
    {B : V →ₗ[ℝ] FormSpace →ₗ[ℝ] FormSpace} (hB : IsParallelPairing G₀ F.forms F.forms B) :
    IsParallelPairing G₀.forms F.forms F.values (symbolPairing B) :=
  ((isParallelSymbol_iff.1 F.isParallelSymbol_valueSymbol).comp_pairing hB.flip.forms).flip

private theorem re_symbolPairing {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {B : V →ₗ[ℝ] FormSpace →ₗ[ℝ] FormSpace}
    (hB : ∀ a b, (∀ k, (b k).re = 0) → ∀ k, (B a b k).re = 0) (a : PiLp 2 fun _ : Fin 4 => V)
    (b : FormSpace) (h : ∀ k, (b k).re = 0) (k : Fin 4) : (symbolPairing B a b k).re = 0 := by
  have h1 (i : Fin 4) := hB (a i) b h
  simp [symbolPairing_apply, Fin.sum_univ_four, InstantonKnot.valueSymbol_apply, h1]

/-- The derivative of a function of the time. -/
private theorem gradient_comp {τ : M → ℝ} (hτ : IsSmoothFunction I τ) {ψ : ℝ → ℝ}
    (hψ : Differentiable ℝ ψ) : (MetricBundle.trivial T ℝ).gradient (fun x => ψ (τ x)) = fun x =>
      LinearMap.lsmul ℝ _ (deriv ψ (τ x)) ((MetricBundle.trivial T ℝ).gradient τ x) :=
  funext fun x => PiLp.ext fun i => by
    refine (MetricBundle.deriv_trivial i _ x).trans ((T.frameDeriv_fun_comp hτ (hψ _) i).trans ?_)
    rw [LinearMap.lsmul_apply, PiLp.smul_apply, MetricBundle.gradient_apply,
      MetricBundle.deriv_trivial]
    rfl

variable [I.Boundaryless]

/-- **Functions of the time** have bounded derivatives if those of the time and of the function are
bounded. -/
private theorem exists_orderSize_comp_le {τ : M → ℝ} (hτ : IsSmoothFunction I τ) {ψ : ℝ → ℝ}
    (hψ : ContDiff ℝ ∞ ψ) (hψ' : ∀ m, ∃ C : ℝ≥0, ∀ t, |iteratedDeriv m ψ t| ≤ C)
    (h : ∀ m, ∃ C : ℝ≥0, ∀ x, (MetricBundle.trivial T ℝ).forms.orderSize m
      ((MetricBundle.trivial T ℝ).gradient τ) x ≤ C) (m j : ℕ) :
    ∃ C : ℝ≥0, ∀ a x, (MetricBundle.trivial T ℝ).orderSize m
      (fun x => iteratedDeriv j ψ (τ x + a)) x ≤ C := by
  induction m generalizing j with
  | zero => exact (hψ' j).imp fun C hC a x => enorm_le_coe.2 (hC _)
  | succ m ih =>
    obtain ⟨C, hC⟩ := hψ' j
    obtain ⟨C₁, hC₁⟩ := ih (j + 1)
    obtain ⟨C₂, hC₂⟩ := h m
    obtain ⟨K, hK⟩ :=
      (MetricBundle.trivial T ℝ).forms.isParallelPairing_smul.exists_orderSize_le_mul m C₁
    have hs (j : ℕ) (a : ℝ) : ContDiff ℝ ∞ fun t => iteratedDeriv j ψ (t + a) := by
      rw [iteratedDeriv_eq_iterate]
      exact (hψ.iterate_deriv j).comp (contDiff_id.add contDiff_const)
    have hs' (j : ℕ) (a : ℝ) : (MetricBundle.trivial T ℝ).IsSmooth fun x =>
        iteratedDeriv j ψ (τ x + a) := MetricBundle.isSmooth_trivial.2 ((hs j a).comp_contMDiff hτ)
    refine ⟨C + K * C₂, fun a x => ?_⟩
    rw [MetricBundle.orderSize_succ, ENNReal.coe_add, ENNReal.coe_mul]
    refine add_le_add (enorm_le_coe.2 (hC _)) ?_
    have h1 : (MetricBundle.trivial T ℝ).gradient (fun x => iteratedDeriv j ψ (τ x + a)) = fun x =>
        LinearMap.lsmul ℝ _ (iteratedDeriv (j + 1) ψ (τ x + a))
          ((MetricBundle.trivial T ℝ).gradient τ x) := by
      rw [gradient_comp hτ ((hs j a).differentiable (by simp))]
      simp only [deriv_comp_add_const, iteratedDeriv_succ]
    rw [h1]
    exact (hK _ _ x (hs' (j + 1) a) (MetricBundle.isSmooth_gradient
      (MetricBundle.isSmooth_trivial.2 hτ)) (hC₁ a x)).trans (mul_le_mul_right (hC₂ x) _)

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] {E' : Type}
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] [MeasurableSpace E']
  [BorelSpace E'] {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {κ : Type*} {N : κ → SliceDatum J} {ε : κ → ℝ} {W : F.Ends N ε}

/-- The sections in `D` are those with imaginary values which decay exponentially, and `ν` are their
Sobolev norms. -/
private structure IsScale (W : F.Ends N ε) (G : MetricBundle T FormSpace)
    (D : Submodule ℝ (M → FormSpace)) (ν : ℕ → Seminorm ℝ D) : Prop where
  mem_iff (u : M → FormSpace) : u ∈ D ↔ G.IsSmooth u ∧ (∀ x k, (u x k).re = 0) ∧
    ∃ δ > 0, ∀ m, ∃ C : ℝ≥0, ∀ x, G.orderSize m u x ≤ C * ENNReal.ofReal (Real.exp (-δ * W.time x))
  apply_eq (m : ℕ) (u : D) : ν m u = (eLpNorm (G.orderSize m u.1) 2 T.volume).toReal

section Product

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {G₀ : MetricBundle T V} {G G' : MetricBundle T FormSpace} {D D' : Submodule ℝ (M → FormSpace)}
  {ν : ℕ → Seminorm ℝ D} {μ : ℕ → Seminorm ℝ D'} (h : IsScale W G D ν) (h' : IsScale W G' D' μ)
  {B : V →ₗ[ℝ] FormSpace →ₗ[ℝ] FormSpace} (hB : IsParallelPairing G₀ G G' B)
  (hre : ∀ a b, (∀ k, (b k).re = 0) → ∀ k, (B a b k).re = 0)
include h h' hB hre

/-- Products with bounded sections decay exponentially. -/
private theorem IsScale.mem {a : M → V} (ha : G₀.IsSmooth a)
    (hab : ∀ m, ∃ C : ℝ≥0, ∀ x, G₀.orderSize m a x ≤ C) (u : D) :
    (fun x => B (a x) (u.1 x)) ∈ D' := by
  obtain ⟨hu, hre', δ, hδ, hd⟩ := (h.mem_iff u).1 u.2
  refine (h'.mem_iff _).2 ⟨hB.isSmooth ha hu, fun x => hre _ _ (hre' x), δ, hδ, fun m => ?_⟩
  obtain ⟨C₁, hC₁⟩ := hab m
  obtain ⟨K₁, hK₁⟩ := hB.exists_orderSize_le_mul m C₁
  obtain ⟨C₂, hC₂⟩ := hd m
  refine ⟨K₁ * C₂, fun x => (hK₁ a u.1 x ha hu (hC₁ x)).trans ?_⟩
  rw [ENNReal.coe_mul, mul_assoc]
  exact mul_le_mul_right (hC₂ x) _

variable [J.Boundaryless] [Finite κ]

/-- **Products with bounded sections** lose no regularity. -/
private theorem IsScale.exists_isTame {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (i : D →ₗ[ℝ] X) (j : D' →ₗ[ℝ] Y) (k : ℕ) (C : ℝ≥0) :
    ∃ K : ℝ≥0, ∀ a : M → V, G₀.IsSmooth a → (∀ m, ∃ C : ℝ≥0, ∀ x, G₀.orderSize m a x ≤ C) →
      (∀ x, G₀.orderSize k a x ≤ C) → ∀ L : X →L[ℝ] Y,
        (∀ (u : D) (v : D'), (∀ x, v.1 x = B (a x) (u.1 x)) → L (i u) = j v) →
          IsTame i j ν μ k K L := by
  choose K hK using hB.exists_orderSize_le_mul (C := C)
  refine ⟨∑ m ∈ Finset.range (k + 1), K m, fun a ha hab haC L hL u =>
    ⟨⟨_, h.mem h' hB hre ha hab u⟩, hL u _ fun _ => rfl, fun m hm => ?_⟩⟩
  obtain ⟨hu, -, hd⟩ := (h.mem_iff u).1 u.2
  rw [h.apply_eq, h'.apply_eq, ← ENNReal.coe_toReal, ← ENNReal.toReal_mul]
  refine ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top
    (eLpNorm_orderSize_ne_top W m hd)) (eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul'
      (.of_forall fun x => ?_) 2)
  refine (hK m a u.1 x ha hu ((MetricBundle.orderSize_le_orderSize hm).trans (haC x))).trans
    (mul_le_mul_left (ENNReal.coe_le_coe.2 (Finset.single_le_sum (f := K) (fun _ _ => zero_le)
      (Finset.mem_range.2 (Nat.lt_succ_of_le hm)))) _)

end Product

variable [J.Boundaryless] [Finite κ]

private theorem isScale_forms (W : F.Ends N ε) : IsScale W F.forms W.decayingForms W.formSize :=
  ⟨fun _ => and_assoc, fun _ _ => rfl⟩

private theorem isScale_values (W : F.Ends N ε) : IsScale W F.values W.decayingValues W.valueSize :=
  ⟨fun _ => Iff.rfl, fun _ _ => rfl⟩

namespace QuaternionBundle.Ends

variable [T2Space M]

private theorem eq_valueClass {f : Lp (ImaginaryForm 4) 2 T.volume} {v : W.decayingValues}
    (h : ∀ᵐ x ∂T.volume, InstantonKnot.toForm (f x) = v.1 x) : f = W.valueClass v := Lp.ext <| by
  filter_upwards [h, toForm_valueClass v] with x h1 h2
  exact InstantonKnot.toForm.injective (h1.trans h2.symm)

private theorem toForm_jetValue (u : W.decayingForms) :
    ∀ᵐ x ∂T.volume, InstantonKnot.toForm (F.imaginaryForms.jetValue (W.formJet u) x) = u.1 x := by
  filter_upwards [(isJet_formJet u).fst_ae_eq] with x hx
  exact (congrArg InstantonKnot.toForm hx).trans (toForm_imaginaryPart (u.2.1.2 x))

private theorem toForm_principalPart (u : W.decayingForms) : ∀ᵐ x ∂T.volume,
    InstantonKnot.toForm (F.principalPart (W.formJet u) x) =
      ∑ i, valueSymbol ℍ[ℝ] i (F.forms.deriv i u.1 x) := by
  have h1 := isJet_formJet u
  filter_upwards [h1.coeFn_diracOperator imaginarySymbol] with x hx
  rw [principalPart, hx, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h2 := isParallel_toForm.deriv (h1.isSmooth.isDiffAt x) i
  simp only [LinearIsometry.coe_toLinearMap, toForm_imaginaryPart (u.2.1.2 _)] at h2
  rw [toForm_imaginarySymbol]
  exact congrArg _ h2.symm

section Structures

variable {w : F.TwoForm}

omit [I.Boundaryless] [T2Space M] in
private theorem toForm_lpStructure (f : Lp (ImaginaryForm 4) 2 T.volume) : ∀ᵐ x ∂T.volume,
    InstantonKnot.toForm (w.lpStructure f x) =
      -formProduct ℍ[ℝ] (fieldForm (w.toFun x)) (InstantonKnot.toForm (f x)) := by
  filter_upwards [w.coeFn_lpStructure f] with x hx
  rw [hx, map_neg, toForm_imaginaryProduct]

/-- The complex structure of a form which decays. -/
private theorem jetStructure_formJet {u v : W.decayingForms}
    (h : ∀ x, v.1 x = -formProduct ℍ[ℝ] (fieldForm (w.toFun x)) (u.1 x)) :
    w.jetStructure (W.formJet u) = W.formJet v := by
  refine F.imaginaryForms.injective_jetValue (Lp.ext ?_)
  rw [w.jetValue_jetStructure]
  filter_upwards [toForm_lpStructure (w := w) (F.imaginaryForms.jetValue (W.formJet u)),
    toForm_jetValue u, toForm_jetValue v] with x h1 h2 h3
  exact InstantonKnot.toForm.injective (h1.trans (by rw [h2, h3, h]))

variable (hw : (MetricBundle.trivial T ℝ).values.IsSmooth fun x => fieldForm (w.toFun x))
  (hb : ∀ m, ∃ C : ℝ≥0, ∀ x, (MetricBundle.trivial T ℝ).values.orderSize m
    (fun x => fieldForm (w.toFun x)) x ≤ C) (k : ℕ)
include hw hb

private theorem exists_isTame_jetStructure :
    ∃ K, Orbifold.IsTame W.formJet W.formJet W.formSize W.formSize k K w.jetStructure := by
  obtain ⟨C, hC⟩ := hb k
  obtain ⟨K, hK⟩ := (isScale_forms W).exists_isTame (isScale_forms W)
    ((isParallelPairing_formProduct F).const_smul (-1)) (fun a b h k => by
      simp [re_formProduct a b h k]) W.formJet W.formJet k C
  exact ⟨K, hK _ hw hb hC _ fun u v h => jetStructure_formJet fun x => by
    rw [h, LinearMap.smul_apply, LinearMap.smul_apply, neg_one_smul]⟩

/-- **The complex structure** of the values loses no regularity. -/
theorem exists_isTame_lpStructure :
    ∃ K, Orbifold.IsTame W.valueClass W.valueClass W.valueSize W.valueSize k K w.lpStructure := by
  obtain ⟨C, hC⟩ := hb k
  obtain ⟨K, hK⟩ := (isScale_values W).exists_isTame (isScale_values W)
    ((isParallelPairing_formProduct_values F).const_smul (-1)) (fun a b h k => by
      simp [re_formProduct a b h k]) W.valueClass W.valueClass k C
  refine ⟨K, hK _ hw hb hC _ fun u v h => eq_valueClass ?_⟩
  filter_upwards [toForm_lpStructure (w := w) (W.valueClass u), toForm_valueClass u] with x h1 h2
  rw [h1, h2, h, LinearMap.smul_apply, LinearMap.smul_apply, neg_one_smul]

private theorem exists_isTame_commutator : ∃ K, Orbifold.IsTame W.formJet W.valueClass W.formSize
    W.valueSize k K (w.commutator ∘L F.imaginaryForms.jetValue) := by
  have hb' (m : ℕ) := (hb (m + 1)).imp fun C hC x => le_add_self.trans (hC x)
  obtain ⟨C, hC⟩ := hb' k
  have hf := (isParallelPairing_formProduct F).const_smul (-1)
  have hre (a : PiLp 2 fun _ : Fin 4 => ℝ) (b : FormSpace) (h : ∀ k, (b k).re = 0) (k : Fin 4) :
      ((((-1 : ℝ) • formProduct ℍ[ℝ]) a b) k).re = 0 := by simp [re_formProduct a b h k]
  obtain ⟨K, hK⟩ := (isScale_forms W).exists_isTame (isScale_values W)
    (isParallelPairing_symbolPairing hf) (re_symbolPairing hre) W.formJet W.valueClass k C
  refine ⟨K, hK _ (MetricBundle.isSmooth_gradient hw) hb' hC _ fun u v huv => eq_valueClass ?_⟩
  have hz := (isScale_forms W).mem (isScale_forms W) hf hre hw hb u
  have h1 := w.principalPart_jetStructure (W.formJet u)
  rw [jetStructure_formJet (v := ⟨_, hz⟩) fun x => neg_one_smul ℝ _, ← sub_eq_iff_eq_add'] at h1
  rw [ContinuousLinearMap.comp_apply, ← h1]
  filter_upwards [Lp.coeFn_sub (F.principalPart (W.formJet ⟨_, hz⟩))
    (w.lpStructure (F.principalPart (W.formJet u))), toForm_principalPart ⟨_, hz⟩,
    toForm_principalPart u, toForm_lpStructure (w := w) (F.principalPart (W.formJet u))]
    with x h2 h3 h4 h5
  rw [h2, Pi.sub_apply, map_sub, h3, h5, h4, huv, symbolPairing_apply, map_sum, sub_neg_eq_add,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hf.deriv (hw.isDiffAt x) (u.2.1.1.isDiffAt x), ← valueSymbol_formProduct, ← map_add]
  refine congrArg _ ?_
  simp

end Structures

/-- **Weights with bounded derivatives** are terms of order zero. -/
theorem exists_isTame_weightTerm {φ : M → ℝ} (hφ : T.IsExponent φ)
    (h : ∀ m, ∃ C : ℝ≥0, ∀ x, (MetricBundle.trivial T ℝ).forms.orderSize m
      ((MetricBundle.trivial T ℝ).gradient φ) x ≤ C) (k : ℕ) :
    ∃ K, Orbifold.IsTame W.formJet W.valueClass W.formSize W.valueSize k K
      (T.weightTerm imaginarySymbol hφ ∘L F.imaginaryForms.jetValue) := by
  obtain ⟨C, hC⟩ := h k
  obtain ⟨K, hK⟩ := (isScale_forms W).exists_isTame (isScale_values W)
    (isParallelPairing_symbolPairing F.forms.isParallelPairing_smul)
    (re_symbolPairing fun a b h k => by simp [h]) W.formJet W.valueClass k C
  refine ⟨K, hK _ (MetricBundle.isSmooth_gradient (MetricBundle.isSmooth_trivial.2 hφ.contMDiff))
    h hC _ fun u v huv => eq_valueClass ?_⟩
  filter_upwards [T.coeFn_weightTerm imaginarySymbol hφ
    (F.imaginaryForms.jetValue (W.formJet u)), toForm_jetValue u] with x h1 h2
  rw [ContinuousLinearMap.comp_apply, h1, huv, symbolPairing_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, toForm_imaginarySymbol, h2, LinearMap.lsmul_apply, map_smul,
    MetricBundle.gradient_apply, MetricBundle.deriv_trivial]

omit [T2Space M] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] [Finite κ] in
/-- The derivatives of a function which is affine in the time on each end are bounded. -/
private theorem exists_orderSize_gradient_le {τ : M → ℝ} (hτ : IsSmoothFunction I τ)
    (h : ∀ k, ∃ a c, ∀ p : ℝ × (N k).Slice, 0 < ε k * p.1 →
      τ ((W.endAt k).map p) = a * p.1 + c) (m : ℕ) : ∃ C : ℝ≥0, ∀ x,
    (MetricBundle.trivial T ℝ).forms.orderSize m ((MetricBundle.trivial T ℝ).gradient τ) x ≤ C := by
  refine exists_orderSize_le_of_static W
    (MetricBundle.isSmooth_gradient (MetricBundle.isSmooth_trivial.2 hτ))
    (G' := fun k => (MetricBundle.trivial (N k).frame.cylinder ℝ).forms)
    (fun k => (W.endAt k).isIdentification.toIsIdentification.trivial.forms)
    (fun k c => ((N k).frame.isIdentification_translate c).trivial.forms)
    ⟨0, fun k y s t hs ht => PiLp.ext fun i => ?_⟩ m
  obtain ⟨a, c, h⟩ := h k
  have h1 (r : ℝ) (hr : 0 < ε k * r) := (MetricBundle.deriv_trivial i τ _).trans
    (frameDeriv_map hτ h hr (((W.endAt k).mem_source_map (r, y)).2 hr) i)
  exact (h1 s hs).trans (h1 t ht).symm

omit [T2Space M] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] [Finite κ] in
/-- **Functions of the time** have bounded derivatives if those of the function are bounded. -/
theorem exists_orderSize_gradient_time_le (W : F.Ends N ε) {s : ℝ → ℝ} (hs : ContDiff ℝ ∞ s)
    (hs' : ∀ m, ∃ C : ℝ≥0, ∀ t, |iteratedDeriv (m + 1) s t| ≤ C) (m : ℕ) : ∃ C : ℝ≥0, ∀ x,
      (MetricBundle.trivial T ℝ).forms.orderSize m
        ((MetricBundle.trivial T ℝ).gradient fun x => s (W.time x)) x ≤ C := by
  have hτ := W.isEndSystem.contMDiff
  have hd : ContDiff ℝ ∞ (deriv s) := (contDiff_infty_iff_deriv.1 hs).2
  have h := exists_orderSize_gradient_le (W := W) hτ fun k => ⟨ε k, 0, fun p hp =>
    (W.isEndSystem.apply_map k p (((W.endAt k).mem_source_map p).2 hp)).trans (add_zero _).symm⟩
  obtain ⟨C₁, hC₁⟩ := exists_orderSize_comp_le (T := T) hτ hd
    (fun m => by simpa only [← iteratedDeriv_succ'] using hs' m) h m 0
  obtain ⟨C₂, hC₂⟩ := h m
  obtain ⟨K, hK⟩ :=
    (MetricBundle.trivial T ℝ).forms.isParallelPairing_smul.exists_orderSize_le_mul m C₁
  refine ⟨K * C₂, fun x => ?_⟩
  rw [gradient_comp hτ (hs.differentiable (by simp)), ENNReal.coe_mul]
  refine (hK (fun x => deriv s (W.time x)) _ x
    (MetricBundle.isSmooth_trivial.2 (hd.comp_contMDiff hτ))
    (MetricBundle.isSmooth_gradient (MetricBundle.isSmooth_trivial.2 hτ)) ?_).trans
      (mul_le_mul_right (hC₂ x) _)
  simpa using hC₁ 0 x

section Clock

variable {τ : M → ℝ} {c : κ → ℝ} (hτ : W.IsClock τ c)
include hτ

omit [T2Space M] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] [Finite κ] in
/-- The derivatives of the time are bounded. -/
private theorem IsClock.exists_orderSize_gradient_le (m : ℕ) : ∃ C : ℝ≥0, ∀ x,
    (MetricBundle.trivial T ℝ).forms.orderSize m ((MetricBundle.trivial T ℝ).gradient τ) x ≤ C :=
  Ends.exists_orderSize_gradient_le (W := W) hτ.contMDiff
    (fun k => ⟨1, c k, fun p hp => by rw [hτ.apply_map k p hp, one_mul]⟩) m

/-- **The transition** along the time loses no regularity. -/
private theorem exists_isTame_lpSmul (k : ℕ) : ∃ K, ∀ a, Orbifold.IsTame W.valueClass W.valueClass
    W.valueSize W.valueSize k K (lpSmul (ImaginaryForm 4) (hτ.isBoundedCutoff a)) := by
  have h (m : ℕ) := exists_orderSize_comp_le hτ.contMDiff contDiff_endTransition
    exists_abs_iteratedDeriv_endTransition_le hτ.exists_orderSize_gradient_le m 0
  simp only [iteratedDeriv_zero] at h
  obtain ⟨C, hC⟩ := h k
  obtain ⟨K, hK⟩ := (isScale_values W).exists_isTame (isScale_values W)
    F.values.isParallelPairing_smul (fun a b h k => by simp [h]) W.valueClass W.valueClass k C
  refine ⟨K, fun a => hK _ (MetricBundle.isSmooth_trivial.2 (hτ.isBoundedCutoff a).contMDiff)
    (fun m => (h m).imp fun C hC => hC a) (hC a) _ fun u v huv => eq_valueClass ?_⟩
  filter_upwards [coeFn_lpSmul (hτ.isBoundedCutoff a) (W.valueClass u), toForm_valueClass u]
    with x h1 h2
  rw [h1, map_smul, h2, huv]
  rfl

/-- **The weight** is a term of order zero. -/
theorem IsClock.exists_isTame_withWeight (k : ℕ) : ∃ K : ℝ≥0, ∀ δ ∈ Icc (0 : ℝ) 1, ∀ L,
    Orbifold.IsTame W.formJet W.valueClass W.formSize W.valueSize k K
      (F.withWeight (hτ.isExponent.const_mul δ) L - L) := by
  obtain ⟨K, h⟩ := exists_isTame_weightTerm (W := W) hτ.isExponent hτ.exists_orderSize_gradient_le k
  refine ⟨K, fun δ hδ L => (congrArg (Orbifold.IsTame _ _ _ _ _ _) (ContinuousLinearMap.ext fun u =>
    ?_)).mp ((h.smul (-δ)).mono (mul_le_of_le_one_left zero_le ?_))⟩
  · have h1 (f : Lp (ImaginaryForm 4) 2 T.volume) : T.weightTerm imaginarySymbol
        (hτ.isExponent.const_mul δ) f = δ • T.weightTerm imaginarySymbol hτ.isExponent f := by
      refine Lp.ext ?_
      filter_upwards [T.coeFn_weightTerm imaginarySymbol (hτ.isExponent.const_mul δ) f,
        T.coeFn_weightTerm imaginarySymbol hτ.isExponent f, Lp.coeFn_smul δ
          (T.weightTerm imaginarySymbol hτ.isExponent f)] with x h1 h2 h3
      rw [h1, h3, Pi.smul_apply, h2, Finset.smul_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [hτ.isExponent.frameDeriv_const_mul, mul_smul]
    rw [withWeight, sub_sub_cancel_left, neg_apply, smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.comp_apply, h1, neg_smul]
  · rw [← NNReal.coe_le_coe, coe_nnnorm, norm_neg, Real.norm_eq_abs, abs_of_nonneg hδ.1]
    exact hδ.2

/-- **Operators which change along the time** to an operator with another term of order zero, with
small weights, differ by terms of order zero, with uniform bounds. -/
theorem IsClock.exists_isTame_switch {k : ℕ} {K : ℝ≥0}
    {L C : F.imaginaryForms.jets →L[ℝ] Lp (ImaginaryForm 4) 2 T.volume}
    (h : Orbifold.IsTame W.formJet W.valueClass W.formSize W.valueSize k K (C - L)) :
    ∃ K' : ℝ≥0, ∀ δ ∈ Icc (0 : ℝ) 1, ∀ a,
      Orbifold.IsTame W.formJet W.valueClass W.formSize W.valueSize k K'
        (F.withWeight (hτ.isExponent.const_mul δ) (F.switch (hτ.isBoundedCutoff a) L C) - L) := by
  obtain ⟨K₀, h₀⟩ := hτ.exists_isTame_withWeight k
  obtain ⟨K₁, h₁⟩ := exists_isTame_lpSmul hτ k
  refine ⟨K₀ + K₁ * K, fun δ hδ a => (congrArg (Orbifold.IsTame _ _ _ _ _ _) ?_).mp
    ((h₀ δ hδ (F.switch (hτ.isBoundedCutoff a) L C)).add ((h₁ a).comp h))⟩
  rw [← neg_sub L, ContinuousLinearMap.comp_neg, switch]
  abel

end Clock

section Equation

variable {P : Perturbation F} {R : ℝ} {A A₁ : M → FormSpace}
  {B : ∀ k, (N k).Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
  (hP : ∀ k, (W.toEnd k).IsSliceTermAfter P.toFun R) (hA₁ : F.IsConnection A₁)
  (hA₁B : ∀ k t y, R < ε k * t → A₁ ((W.endAt k).map (t, y)) = liftForm (B k y))
  (hA : F.IsConnection A) (hd : A - A₁ ∈ W.decayingForms) (hb : ∃ K, ∀ x, ‖A x‖ ≤ K)
  {C : ℝ≥0} (hC : F.imaginaryForms.IsEmbedded C) (k : ℕ)
include hA₁ hA₁B hd

include hP in
private theorem exists_isTame_valueDeriv : ∃ K, Orbifold.IsTame W.formJet W.valueClass W.formSize
    W.valueSize k K (P.valueDeriv hA hC ∘L F.imaginaryForms.jetValue) := by
  choose D hD using exists_orderSize_le_of_sub_mem hA₁ hA₁B hd
  choose K hK using fun m => P.exists_eLpNorm_orderSize_deriv_le_of_le hA (hD m)
  refine ⟨∑ m ∈ Finset.range (k + 1), K m, fun u => ⟨⟨_, deriv_mem_decayingValues hP hA₁ hA₁B hA hd
    u.2⟩, eq_valueClass ?_, fun m hm => ?_⟩⟩
  · have h1 := P.toForm_valueDeriv hA hC (isJet_formJet u)
    simp only [toForm_imaginaryPart (u.2.1.2 _)] at h1
    exact h1
  · rw [(isScale_forms W).apply_eq, (isScale_values W).apply_eq, ← ENNReal.coe_toReal,
      ← ENNReal.toReal_mul]
    refine ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top
      (eLpNorm_orderSize_ne_top W m u.2.2)) ((hK m _ u.2.1).trans (mul_le_mul_left
        (ENNReal.coe_le_coe.2 (Finset.single_le_sum (f := K) (fun _ _ => zero_le)
          (Finset.mem_range.2 (Nat.lt_succ_of_le hm)))) _))

include hP in
/-- **The equation without a perturbation** differs by a term of order zero. -/
theorem exists_isTame_zero : ∃ K, Orbifold.IsTame W.formJet W.valueClass W.formSize W.valueSize k K
    ((0 : Perturbation F).sliceDeriv hA hb hC 0 - P.sliceDeriv hA hb hC 0) := by
  obtain ⟨K, hK⟩ := exists_isTame_valueDeriv hP hA₁ hA₁B hA hd hC k
  refine ⟨_, fun u => (hK.smul (-1) u).imp fun v hv => ⟨Eq.trans (Lp.ext ?_) hv.1, hv.2⟩⟩
  have h1 := isJet_formJet u
  filter_upwards [(0 : Perturbation F).toForm_sliceDeriv hA hb hC h1,
    P.toForm_sliceDeriv hA hb hC h1, P.toForm_valueDeriv hA hC h1,
    Lp.coeFn_sub ((0 : Perturbation F).sliceDeriv hA hb hC 0 (W.formJet u))
      (P.sliceDeriv hA hb hC 0 (W.formJet u)),
    Lp.coeFn_smul (-1 : ℝ) (P.valueDeriv hA hC (F.imaginaryForms.jetValue (W.formJet u)))]
    with x h2 h3 h4 h5 h6
  refine InstantonKnot.toForm.injective ((congrArg _ h5).trans (Eq.trans ?_ (congrArg _ h6).symm))
  rw [Pi.sub_apply, Pi.smul_apply, map_sub, map_smul, h2, h3, h4, neg_one_smul]
  exact (congrArg (· - _) (add_zero _)).trans (sub_add_cancel_left _ _)

private theorem exists_isTame_bracket : ∃ K, Orbifold.IsTame W.formJet W.valueClass W.formSize
    W.valueSize k K ((0 : Perturbation F).sliceDeriv hA hb hC 0 - F.principalPart) := by
  have hAb := exists_orderSize_le_of_sub_mem hA₁ hA₁B hd
  obtain ⟨D, hD⟩ := hAb k
  obtain ⟨K, hK⟩ := (isScale_forms W).exists_isTame (isScale_values W)
    F.isParallelPairing_formBracket (fun a b _ => PropertyP.formBracket_mem_imaginaryForms a b)
    W.formJet W.valueClass k D
  refine ⟨K, hK A hA.1 hAb hD _ fun u v huv => eq_valueClass ?_⟩
  have h1 := (0 : Perturbation F).toForm_sliceDeriv hA hb hC (isJet_formJet u)
  simp only [toForm_imaginaryPart (u.2.1.2 _)] at h1
  filter_upwards [h1, toForm_principalPart u, Lp.coeFn_sub
    ((0 : Perturbation F).sliceDeriv hA hb hC 0 (W.formJet u)) (F.principalPart (W.formJet u))]
    with x h1 h2 h3
  refine (congrArg InstantonKnot.toForm h3).trans ?_
  rw [Pi.sub_apply, map_sub, h1, h2, huv, deformation_eq]
  exact (congrArg (· - _) (add_zero _)).trans (add_sub_cancel_left _ _)

section ComplexPart

variable {v : ∀ k, (N k).UnitForm} {w : F.TwoForm}
  (hw : (MetricBundle.trivial T ℝ).values.IsSmooth fun x => fieldForm (w.toFun x))
  (hv : W.IsAtEnds v w)
include hw hv

omit [Finite κ] [T2Space M] hA₁ hA₁B hd in
/-- The derivatives of the two-form are bounded. -/
theorem IsAtEnds.exists_orderSize_le (m : ℕ) : ∃ C : ℝ≥0, ∀ x,
    (MetricBundle.trivial T ℝ).values.orderSize m (fun x => fieldForm (w.toFun x)) x ≤ C :=
  W.exists_orderSize_le_of_static hw
    (G' := fun k => (MetricBundle.trivial (N k).frame.cylinder ℝ).values)
    (fun k => (W.endAt k).isIdentification.toIsIdentification.trivial.values)
    (fun k c => ((N k).frame.isIdentification_translate c).trivial.values)
    (hv.imp fun _ hR k y s t hs ht => congrArg fieldForm ((hR k (s, y) hs).trans
      (hR k (t, y) ht).symm)) m

omit hA₁ hA₁B hd in
/-- **The complex linear part** of an operator with the principal part of the linearised equation
and a term of order zero. -/
private theorem exists_isTame_complexPart_of
    {L : F.imaginaryForms.jets →L[ℝ] Lp (ImaginaryForm 4) 2 T.volume} (hL : ∃ K,
      Orbifold.IsTame W.formJet W.valueClass W.formSize W.valueSize k K (L - F.principalPart)) :
    ∃ K : ℝ≥0, Orbifold.IsTame W.formJet W.valueClass W.formSize W.valueSize k K
      (w.complexPart L - L) := by
  have hwb := hv.exists_orderSize_le hw
  obtain ⟨K₁, h₁⟩ := exists_isTame_jetStructure (W := W) hw hwb k
  obtain ⟨K₂, h₂⟩ := exists_isTame_lpStructure (W := W) hw hwb k
  obtain ⟨K₃, h₃⟩ := exists_isTame_commutator (W := W) hw hwb k
  obtain ⟨K₀, h₀⟩ := hL
  refine ⟨_, (congrArg (Orbifold.IsTame _ _ _ _ _ _) (ContinuousLinearMap.ext fun u => ?_)).mp
    ((h₀.add (h₂.comp ((h₀.comp h₁).add h₃))).smul (-2⁻¹))⟩
  have hw₂ (f : Lp (ImaginaryForm 4) 2 T.volume) : w.lpStructure (w.lpStructure f) = -f :=
    DFunLike.congr_fun w.lpStructure_comp_self f
  simp only [TwoForm.complexPart, PropertyP.complexPart, add_apply, sub_apply, smul_apply,
    ContinuousLinearMap.comp_apply, map_sub, map_add, hw₂, w.principalPart_jetStructure]
  module

/-- **The complex linear part** of the equation without a perturbation differs from it by a term of
order zero. -/
theorem exists_isTame_complexPart_zero : ∃ K : ℝ≥0, Orbifold.IsTame W.formJet W.valueClass
    W.formSize W.valueSize k K (w.complexPart ((0 : Perturbation F).sliceDeriv hA hb hC 0) -
      (0 : Perturbation F).sliceDeriv hA hb hC 0) :=
  exists_isTame_complexPart_of k hw hv (exists_isTame_bracket hA₁ hA₁B hA hd hb hC k)

include hP in
/-- **The complex linear part** of the linearised equation differs from it by a term of order zero.
-/
theorem exists_isTame_complexPart : ∃ K : ℝ≥0, Orbifold.IsTame W.formJet W.valueClass W.formSize
    W.valueSize k K (w.complexPart (P.sliceDeriv hA hb hC 0) - P.sliceDeriv hA hb hC 0) := by
  obtain ⟨K, h⟩ := exists_isTame_zero hP hA₁ hA₁B hA hd hb hC k
  obtain ⟨K', h'⟩ := exists_isTame_bracket hA₁ hA₁B hA hd hb hC k
  refine exists_isTame_complexPart_of k hw hv ⟨_, (congrArg (Orbifold.IsTame _ _ _ _ _ _) ?_).mp
    ((h.smul (-1)).add h')⟩
  rw [neg_one_smul, neg_sub, sub_add_sub_cancel]

end ComplexPart

end Equation

end QuaternionBundle.Ends

end FurtherProofs.Orbifold
