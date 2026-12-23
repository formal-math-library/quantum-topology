/-
Signed numbers of solutions with parameters and conditions.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Invariance.Translates
import Mathlib.Analysis.InnerProductSpace.EuclideanDist
import Mathlib.Analysis.InnerProductSpace.ProdL2

/-!
# Equations with parameters and conditions

The unknowns of an equation with parameters are a parameter and a vector; the values are a vector of
a Hilbert space and the values of further conditions.  One more condition changes the linearised
equation by one row.  This file states the invariance of signed numbers of solutions on the levels
of a condition for such equations.

## Main definitions

* `FurtherProofs.InstantonKnot.withCondition L l`: the operator `L` with the further condition
  `l`.

## Main results

* `FurtherProofs.InstantonKnot.exists_sum_withCondition_eq`: the signed numbers on two levels
  agree.
-/

open Set Filter Topology Module
open scoped NNReal ENNReal RealInnerProductSpace

noncomputable section

namespace FurtherProofs.InstantonKnot

open PropertyP PropertyP.Invariance

section Regular

variable {X F : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {L L' : X →L[ℝ] F} {m : X →L[ℝ] ℝ}

/-- An operator which one more condition makes invertible is onto with a kernel of dimension one. -/
theorem isRegular_of_isInvertible_prod (h : (L.prod m).IsInvertible) : Invariance.IsRegular L := by
  obtain ⟨e, he⟩ := h
  have h1 (p : F × ℝ) : L (e.symm p) = p.1 ∧ m (e.symm p) = p.2 := by
    have h2 : (L.prod m) (e.symm p) = p := by
      rw [← he]
      exact e.apply_symm_apply _
    exact Prod.ext_iff.1 h2
  refine ⟨fun y => ⟨_, (h1 (y, 0)).1⟩, finrank_eq_one_iff'.2 ⟨⟨e.symm (0, 1), (h1 (0, 1)).1⟩,
    fun h0 => ?_, fun ⟨x, hx⟩ => ⟨m x, Subtype.ext (e.injective ?_)⟩⟩⟩
  · have h2 : m (0 : X) = 1 := by
      rw [← show e.symm (0, 1) = 0 from congrArg Subtype.val h0]
      exact (h1 (0, 1)).2
    rw [map_zero] at h2
    exact zero_ne_one h2
  · have h2 : e x = (0, m x) := by
      rw [← ContinuousLinearEquiv.coe_coe, he]
      exact Prod.ext hx rfl
    show e (m x • e.symm (0, 1)) = e x
    rw [map_smul, e.apply_symm_apply, h2, Prod.smul_mk, smul_zero, smul_eq_mul, mul_one]

/-- Isomorphisms carry regular operators along. -/
theorem isRegular_of_comp (h : Invariance.IsRegular L) {A : X →L[ℝ] X} (hA : A.IsInvertible)
    {B : F →L[ℝ] F} (hB : B.IsInvertible) (hAB : ∀ x, L' (A x) = B (L x)) :
    Invariance.IsRegular L' := by
  obtain ⟨A, rfl⟩ := hA
  obtain ⟨B, rfl⟩ := hB
  obtain ⟨⟨v, hv⟩, hv0, hv'⟩ := finrank_eq_one_iff'.1 h.2
  have hker (x : X) (hx : L x = 0) : L' (A x) = 0 := (hAB x).trans (by rw [hx, map_zero])
  refine ⟨fun y => ?_, finrank_eq_one_iff'.2 ⟨⟨A v, hker v hv⟩, fun h0 => hv0 (Subtype.ext ?_),
    fun ⟨x, hx⟩ => ?_⟩⟩
  · obtain ⟨x, hx⟩ := h.1 (B.symm y)
    exact ⟨A x, (hAB x).trans (by rw [hx]; exact B.apply_symm_apply y)⟩
  · exact A.injective ((congrArg Subtype.val h0).trans (map_zero A).symm)
  · have hx' : L (A.symm x) = 0 := B.injective (by
      have h1 := hAB (A.symm x)
      rw [ContinuousLinearEquiv.coe_coe, A.apply_symm_apply] at h1
      exact h1.symm.trans (hx.trans (map_zero B).symm))
    obtain ⟨c, hc⟩ := hv' ⟨A.symm x, hx'⟩
    have hc : c • v = A.symm x := congrArg Subtype.val hc
    exact ⟨c, Subtype.ext (by
      show c • A v = x
      rw [← map_smul, hc, A.apply_symm_apply])⟩

variable [CompleteSpace X] [CompleteSpace F]

/-- Regular operators form an open set. -/
theorem eventually_isRegular (h : Invariance.IsRegular L) :
    ∀ᶠ L' in 𝓝 L, Invariance.IsRegular L' := by
  obtain ⟨⟨v, hv⟩, hv0, -⟩ := finrank_eq_one_iff'.1 h.2
  have hv0 : v ≠ 0 := fun h0 => hv0 (Subtype.ext h0)
  obtain ⟨m, hm⟩ := SeparatingDual.exists_eq_one (R := ℝ) hv0
  have h1 := h.isInvertible (l := m) hv (by rw [hm]; exact one_ne_zero)
  have h2 : Continuous fun L : X →L[ℝ] F => L.prod m :=
    (ContinuousLinearMap.prodₗᵢ ℝ).continuous.comp (continuous_id.prodMk continuous_const)
  exact (h2.continuousAt.eventually h1.eventually_nhds).mono fun _ =>
    isRegular_of_isInvertible_prod

end Regular

variable {X Y Φ : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y]

section Operators

variable [NormedSpace ℝ Y] [NormedAddCommGroup Φ] [NormedSpace ℝ Φ] {L : X →L[ℝ] Y × Φ}
  {l m : X →L[ℝ] ℝ}

/-- The operator `L` with the further condition `l`. -/
def withCondition (L : X →L[ℝ] Y × Φ) (l : X →L[ℝ] ℝ) : X →L[ℝ] Y × Φ × ℝ :=
  (ContinuousLinearEquiv.prodAssoc ℝ Y Φ ℝ).toContinuousLinearMap ∘L L.prod l

theorem withCondition_apply (L : X →L[ℝ] Y × Φ) (l : X →L[ℝ] ℝ) (x : X) :
    withCondition L l x = ((L x).1, (L x).2, l x) := rfl

theorem isInvertible_withCondition_iff :
    (withCondition L l).IsInvertible ↔ (L.prod l).IsInvertible :=
  ⟨fun h => (ContinuousLinearMap.isInvertible_equiv
    (f := (ContinuousLinearEquiv.prodAssoc ℝ Y Φ ℝ).symm)).comp h,
    fun h => ContinuousLinearMap.isInvertible_equiv.comp h⟩

theorem continuous_withCondition (l : X →L[ℝ] ℝ) :
    Continuous fun L : X →L[ℝ] Y × Φ => withCondition L l := by
  have h : Continuous fun L : X →L[ℝ] Y × Φ => L.prod l :=
    (ContinuousLinearMap.prodₗᵢ ℝ).continuous.comp (continuous_id.prodMk continuous_const)
  exact continuous_const.clm_comp h

end Operators

variable [InnerProductSpace ℝ Y] [NormedAddCommGroup Φ] [NormedSpace ℝ Φ] {W : Type*}
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W] {G S : Type*} [Group G]
  [MulAction G S] [PseudoEMetricSpace S] {X₁ Y₁ : Type*} [NormedAddCommGroup X₁] [NormedSpace ℝ X₁]
  [NormedAddCommGroup Y₁] [NormedSpace ℝ Y₁] [CompleteSpace X] [CompleteSpace Y] [CompleteSpace Φ]
  [CompleteSpace X₁] [CompleteSpace Y₁] {i : X₁ →L[ℝ] X} {q : Y₁ →L[ℝ] Y} {v : S → X →L[ℝ] Y}
  {w : S → W} {δ : S → S → Y} {τ : S → ℝ} {L : S → W × X →L[ℝ] Y × Φ} {l : S → W × X →L[ℝ] ℝ}
  {s : S → (W × X →L[ℝ] Y × Φ × ℝ) → ℤ} {t : S → W × X₁ → S → Prop} {Ψ : S → W × X₁ → Y₁ × Φ}
  {U : S → Set (W × X₁)} {κ : S → W × X₁ → ℝ}

/-- **The signed numbers of solutions on two levels of a condition agree.**  The solution `y` has
the parameter `w y` and the map `v y` from the vectors to a Hilbert space, and the group acts on the
vectors by isomorphisms. -/
theorem exists_sum_withCondition_eq [IsIsometricSMul G S] (hv : ∀ z, Function.Injective (v z))
    (hreg : ∀ z, IsRegular (L z))
    (hs : ∀ z l, ((L z).prod l).IsInvertible →
      s z (withCondition (L z) l) = 1 ∨ s z (withCondition (L z) l) = -1)
    (hs' : ∀ z l m, ((L z).prod l).IsInvertible → ((L z).prod m).IsInvertible →
      s z (withCondition (L z) m) =
        s z (withCondition (L z) l) * relSign (withCondition (L z) l) (withCondition (L z) m))
    (hchart : ∀ z, IsTranslateChart G (t z) z (Ψ z) (U z)) (ht0 : ∀ z, t z 0 z)
    (ht : ∀ z x y y', t z x y → t z x y' → ∃ g : G, g • y = y')
    (hΨ : ∀ z, IsPart ((ContinuousLinearMap.id ℝ W).prodMap i)
      (q.prodMap (ContinuousLinearMap.id ℝ Φ)) (fderiv ℝ (Ψ z) 0) (L z))
    (hκ : ∀ z, ContDiff ℝ 1 (κ z))
    (hκl : ∀ z, fderiv ℝ (κ z) 0 = l z ∘L (ContinuousLinearMap.id ℝ W).prodMap i)
    (hτκ : ∀ z x y, t z x y → τ y - τ z = κ z x)
    (hδ : ∀ z x y x' y', t z x y → t z x' y' →
      w y' - w y = (x' - x).1 ∧ δ y y' = v y (i (x' - x).2))
    (hL : ∀ z, ∀ N ∈ 𝓝 (L z), ∀ᶠ x in 𝓝 0, Ψ z x = 0 → ∀ y, t z x y → L y ∈ N)
    (hl : ∀ z, ∀ N ∈ 𝓝 (l z), ∀ᶠ x in 𝓝 0, Ψ z x = 0 → ∀ y, t z x y → l y ∈ N)
    (hvc : ∀ z, ∀ N ∈ 𝓝 (v z), ∀ᶠ x in 𝓝 0, Ψ z x = 0 → ∀ y, t z x y → v y ∈ N)
    (hsl : ∀ z m, ((L z).prod m).IsInvertible → ∀ᶠ x in 𝓝 0, Ψ z x = 0 → ∀ y, t z x y →
      s y (withCondition (L y) m) = s z (withCondition (L z) m))
    (hw : ∀ (g : G) (y : S), w (g • y) = w y)
    (hG : ∀ g : G, ∃ (a : X ≃L[ℝ] X) (b r : Y ≃ₗᵢ[ℝ] Y),
      (∀ y x, v (g • y) (a x) = r (v y x)) ∧ (∀ y y', δ (g • y) (g • y') = r (δ y y')) ∧
      (∀ y q x, withCondition (L (g • y)) (l (g • y)) (q, a x) =
        (b (withCondition (L y) (l y) (q, x)).1, (withCondition (L y) (l y) (q, x)).2)) ∧
      ∀ (y : S) (A A' : W × X →L[ℝ] Y × Φ × ℝ), A.IsInvertible → (∀ x, (A x).1 = (L y x).1) →
        (∀ q x, A' (q, a x) = (b (A (q, x)).1, (A (q, x)).2)) → s (g • y) A' = s y A)
    (hfirst : ∀ z k, L z k = 0 → ∀ c : ℝ≥0, 0 < c → ∀ᶠ p in 𝓝 (z, z), (∃ g : G, g • p.1 = p.2) →
      ENNReal.ofReal |⟪v z k.2, δ z p.1 - δ z p.2⟫| ≤ c * (edist p.1 z + edist p.2 z))
    (hτc : Continuous τ) (hτ : ∀ (g : G) (y : S), τ (g • y) = τ y) {a b : ℝ} (hab : a < b)
    (hcompact : ∀ y : ℕ → S, (∀ n, τ (y n) ∈ Icc a b) → ∃ (z : S) (φ : ℕ → ℕ) (g : ℕ → G),
      StrictMono φ ∧ Tendsto (fun n => g n • y (φ n)) atTop (𝓝 z))
    (hend : ∀ z, τ z = a ∨ τ z = b → (withCondition (L z) (l z)).IsInvertible) :
    ∃ Ra Rb : Finset S,
      ((∀ r ∈ Ra, τ r = a) ∧ ∀ y, τ y = a → ∃! r, r ∈ Ra ∧ ∃ g : G, g • y = r) ∧
      ((∀ r ∈ Rb, τ r = b) ∧ ∀ y, τ y = b → ∃! r, r ∈ Rb ∧ ∃ g : G, g • y = r) ∧
      ∑ r ∈ Ra, s r (withCondition (L r) (l r)) = ∑ r ∈ Rb, s r (withCondition (L r) (l r)) := by
  set e : W ≃L[ℝ] EuclideanSpace ℝ (Fin (finrank ℝ W)) := toEuclidean
  set J : (X →L[ℝ] Y) → W × X →L[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin (finrank ℝ W)) × Y) := fun v =>
    (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).symm.toContinuousLinearMap ∘L
      e.toContinuousLinearMap.prodMap v
  have hJ : Continuous J := continuous_const.clm_comp (continuous_const.prod_mapL ℝ continuous_id)
  refine exists_sum_sign_level_eq (s := fun z m => s z (withCondition (L z) m))
    (j := fun y => J (v y)) (δ := fun y y' => WithLp.toLp 2 (e (w y' - w y), δ y y'))
    (fun z => (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).symm.injective.comp
      (e.injective.prodMap (hv z))) hreg (fun z => ?_) hchart ht0 ht hΨ hκ hκl hτκ
    (fun z x y x' y' h h' => ?_) hL hl (fun z N hN => hvc z _ (hJ.continuousAt hN)) hsl
    (fun g y => ?_) (fun z k hk c hc => ?_) hτc hτ hab hcompact
    fun z hz => isInvertible_withCondition_iff.1 (hend z hz)
  · exact ⟨hs z _, fun hl hm => by
      rw [hs' z _ _ hl hm, withCondition, withCondition,
        relSign_comp_left ContinuousLinearMap.isInvertible_equiv]⟩
  · obtain ⟨h1, h2⟩ := hδ z x y x' y' h h'
    rw [h1, h2]
    rfl
  · obtain ⟨a, b, r, hr, hδr, hLl, hsg⟩ := hG g
    refine ⟨((ContinuousLinearEquiv.refl ℝ W).prodCongr a).toContinuousLinearMap,
      (b.toContinuousLinearEquiv.prodCongr (.refl ℝ Φ)).toContinuousLinearMap,
      LinearIsometry.withLpProdMap 2 .id r.toLinearIsometry, ContinuousLinearMap.isInvertible_equiv,
      fun x => ?_, fun x => ?_, fun m hm => ?_, fun x => ?_, fun y' => ?_⟩
    · have h1 := hLl y x.1 x.2
      have h2 : (L (g • y) (x.1, a x.2)).1 = b (L y x).1 := congrArg Prod.fst h1
      have h3 : (L (g • y) (x.1, a x.2)).2 = (L y x).2 := congrArg (fun p => p.2.1) h1
      exact Prod.ext h2 h3
    · exact congrArg (fun p => p.2.2) (hLl y x.1 x.2)
    · refine hsg y _ _ (isInvertible_withCondition_iff.2 hm) (fun _ => rfl) fun q x => ?_
      have h1 := hLl y q x
      have h2 : (L (g • y) (q, a x)).1 = b (L y (q, x)).1 := congrArg Prod.fst h1
      have h3 : (L (g • y) (q, a x)).2 = (L y (q, x)).2 := congrArg (fun p => p.2.1) h1
      exact Prod.ext h2 (Prod.ext h3 rfl)
    · exact congrArg (WithLp.toLp 2) (Prod.ext rfl (hr y x.2))
    · refine congrArg (WithLp.toLp 2) (Prod.ext ?_ (hδr y y'))
      simp only [hw]
      rfl
  · filter_upwards [hfirst z k hk c hc] with p hp ⟨g, hg⟩
    have h1 : w p.1 = w p.2 := by rw [← hg, hw]
    have h2 : ⟪J (v z) k, WithLp.toLp 2 (e (w p.1 - w z), δ z p.1) -
        WithLp.toLp 2 (e (w p.2 - w z), δ z p.2)⟫ = ⟪v z k.2, δ z p.1 - δ z p.2⟫ := by
      rw [h1, ← WithLp.toLp_sub, Prod.mk_sub_mk, sub_self, WithLp.prod_inner_apply,
        inner_zero_right, zero_add]
      rfl
    rw [h2]
    exact hp ⟨g, hg⟩

end FurtherProofs.InstantonKnot
