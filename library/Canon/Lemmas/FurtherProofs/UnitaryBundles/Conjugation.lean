/-
Elements of a compact group that are conjugate in its complexification.
-/
import Canon.Lie.Complexification
import Mathlib.Algebra.Star.Module
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.RingTheory.HopfAlgebra.Convolution
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.Topology.UrysohnsLemma

/-!
# Conjugate families in a compact group

Two families of elements of a compact group that are conjugate in the complexification are conjugate
in the group: the integrals over the two orbits of a function on the group that is regular agree,
and the regular functions are dense.

## Main results

* `HopfAlgebra.IsComplexification.exists_mul_eq_mul`
-/

open MeasureTheory Set TensorProduct WithConv

namespace HopfAlgebra

variable {A : Type*} [CommRing A] [HopfAlgebra ℂ A]

/-- A regular function is regular along a class of conjugate points. -/
theorem exists_apply_eq_conj (x : WithConv (A →ₐ[ℂ] ℂ)) (a : A) :
    ∃ b : A, ∀ h : WithConv (A →ₐ[ℂ] ℂ), h.ofConv b = (h * x * h⁻¹).ofConv a := by
  have h1 : ∀ t : A ⊗[ℂ] A, ∃ b : A, ∀ h : WithConv (A →ₐ[ℂ] ℂ), h.ofConv b =
      Algebra.TensorProduct.lift h.ofConv x.ofConv (fun _ _ => Commute.all _ _) t := fun t => by
    induction t using TensorProduct.induction_on with
    | zero => exact ⟨0, fun h => by simp only [map_zero]⟩
    | tmul a b => exact ⟨x.ofConv b • a, fun h => by
        rw [map_smul, smul_eq_mul, Algebra.TensorProduct.lift_tmul, mul_comm]⟩
    | add s t hs ht =>
      obtain ⟨a, ha⟩ := hs
      obtain ⟨b, hb⟩ := ht
      exact ⟨a + b, fun h => by rw [map_add, map_add, ha, hb]⟩
  have h2 : ∀ t : A ⊗[ℂ] A, ∃ b : A, ∀ h : WithConv (A →ₐ[ℂ] ℂ), h.ofConv b =
      Algebra.TensorProduct.lift (h * x).ofConv h⁻¹.ofConv (fun _ _ => Commute.all _ _) t :=
    fun t => by
    induction t using TensorProduct.induction_on with
    | zero => exact ⟨0, fun h => by simp only [map_zero]⟩
    | tmul a b =>
      obtain ⟨c, hc⟩ := h1 (Coalgebra.comul a)
      refine ⟨c * antipode ℂ b, fun h => ?_⟩
      rw [map_mul, hc, Algebra.TensorProduct.lift_tmul, AlgHom.convMul_apply]
      rfl
    | add s t hs ht =>
      obtain ⟨a, ha⟩ := hs
      obtain ⟨b, hb⟩ := ht
      exact ⟨a + b, fun h => by rw [map_add, map_add, ha, hb]⟩
  obtain ⟨b, hb⟩ := h2 (Coalgebra.comul a)
  exact ⟨b, fun h => by rw [hb, AlgHom.convMul_apply]⟩

/-- The conjugate of a representative function is representative. -/
theorem _root_.IsRepresentativeFunction.star {K : Type*} [Mul K] [TopologicalSpace K] {f : K → ℂ}
    (hf : IsRepresentativeFunction f) : IsRepresentativeFunction (star f) := by
  refine ⟨hf.1.star, ?_⟩
  have h1 := Submodule.FG.map (starLinearEquiv ℂ : (K → ℂ) ≃ₗ⋆[ℂ] (K → ℂ)).toLinearMap
    (Module.Finite.iff_fg.1 hf.2)
  rw [Submodule.map_span, ← range_comp] at h1
  exact Module.Finite.iff_fg.2 h1

namespace IsComplexification

variable {K : Type*} [Group K] [TopologicalSpace K] {ι : K →* WithConv (A →ₐ[ℂ] ℂ)}
  (hι : IsComplexification ι)
include hι

/-- Regular functions are continuous on the group. -/
theorem continuous_apply (a : A) : Continuous fun k => (ι k).ofConv a :=
  (hι.range_eq.subset ⟨a, rfl⟩).1

variable [IsTopologicalGroup K] [CompactSpace K]

/-- The integral of a regular function over a coset of the group does not depend on the coset. -/
theorem integral_inv_mul_apply [MeasurableSpace K] [BorelSpace K] (μ : Measure K)
    [IsFiniteMeasure μ] [μ.IsMulLeftInvariant] (h : WithConv (A →ₐ[ℂ] ℂ)) (a : A) :
    ∫ k, (ι k⁻¹ * h).ofConv a ∂μ = ∫ k, (ι k⁻¹).ofConv a ∂μ := by
  have h1 : ∀ t : A ⊗[ℂ] A, ∃ b : A, ∀ h : WithConv (A →ₐ[ℂ] ℂ),
      Integrable (fun k => Algebra.TensorProduct.lift (ι k⁻¹).ofConv h.ofConv
        (fun _ _ => Commute.all _ _) t) μ ∧ h.ofConv b =
      ∫ k, Algebra.TensorProduct.lift (ι k⁻¹).ofConv h.ofConv (fun _ _ => Commute.all _ _) t ∂μ :=
    fun t => by
    induction t using TensorProduct.induction_on with
    | zero => exact ⟨0, fun h => by simp⟩
    | tmul a b =>
      refine ⟨(∫ k, (ι k⁻¹).ofConv a ∂μ) • b, fun h => ?_⟩
      simp only [Algebra.TensorProduct.lift_tmul, map_smul, smul_eq_mul, integral_mul_const]
      exact ⟨(((hι.continuous_apply a).comp continuous_inv).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)).mul_const _, trivial⟩
    | add s t hs ht =>
      obtain ⟨a, ha⟩ := hs
      obtain ⟨b, hb⟩ := ht
      refine ⟨a + b, fun h => ?_⟩
      simp only [map_add]
      exact ⟨(ha h).1.add (hb h).1, by rw [integral_add (ha h).1 (hb h).1, (ha h).2, (hb h).2]⟩
  obtain ⟨b, hb⟩ := h1 (Coalgebra.comul a)
  have h2 : b = algebraMap ℂ A (∫ k, (ι k⁻¹).ofConv a ∂μ) := hι.injective (funext fun k' => by
    have h3 := integral_mul_left_eq_self (μ := μ) (fun k => (ι k⁻¹).ofConv a) k'⁻¹
    simp only [mul_inv_rev, inv_inv, map_mul, AlgHom.convMul_apply] at h3
    exact (hb (ι k')).2.trans (h3.trans (AlgHom.commutes (ι k').ofConv _).symm))
  simp only [AlgHom.convMul_apply]
  rw [← (hb h).2, h2, AlgHom.commutes]
  rfl

variable [T2Space K]

/-- **Conjugate families.** Two families of elements of a compact group that are conjugate in the
complexification are conjugate in the group. -/
theorem exists_mul_eq_mul (hi : Function.Injective ι) {Γ : Type*} {x y : Γ → K}
    {g : WithConv (A →ₐ[ℂ] ℂ)} (hg : ∀ γ, g * ι (x γ) = ι (y γ) * g) :
    ∃ k, ∀ γ, k * x γ = y γ * k := by
  borelize K
  let μ : Measure K := Measure.haarMeasure ⊤
  have hμ : IsProbabilityMeasure μ := ⟨Measure.haarMeasure_self⟩
  -- the algebra of the regular functions of families
  let F : A → Γ → C(Γ → K, ℂ) := fun a γ =>
    ⟨fun z => (ι (z γ)).ofConv a, (hι.continuous_apply a).comp (_root_.continuous_apply γ)⟩
  have hstar : ∀ f ∈ Algebra.adjoin ℂ (range fun p : A × Γ => F p.1 p.2),
      star f ∈ Algebra.adjoin ℂ (range fun p : A × Γ => F p.1 p.2) := fun f hf => by
    induction hf using Algebra.adjoin_induction with
    | mem f hf =>
      obtain ⟨⟨a, γ⟩, rfl⟩ := hf
      obtain ⟨b, hb⟩ := hι.range_eq.ge (hι.range_eq.le ⟨a, rfl⟩).star
      exact Algebra.subset_adjoin ⟨(b, γ), ContinuousMap.ext fun z => congrFun hb (z γ)⟩
    | algebraMap r =>
      rw [← algebraMap_star_comm]
      exact Subalgebra.algebraMap_mem _ _
    | add f f' _ _ h h' =>
      rw [star_add]
      exact add_mem h h'
    | mul f f' _ _ h h' =>
      rw [star_mul]
      exact mul_mem h' h
  let B : StarSubalgebra ℂ C(Γ → K, ℂ) :=
    { Algebra.adjoin ℂ (range fun p : A × Γ => F p.1 p.2) with star_mem' := fun h => hstar _ h }
  have hsep : B.SeparatesPoints := fun z z' hz => by
    obtain ⟨γ, hγ⟩ := Function.ne_iff.1 hz
    obtain ⟨a, ha⟩ : ∃ a, (ι (z γ)).ofConv a ≠ (ι (z' γ)).ofConv a := by
      by_contra! h
      exact hγ (hi (WithConv.ext (AlgHom.ext h)))
    exact ⟨_, ⟨F a γ, Algebra.subset_adjoin ⟨(a, γ), rfl⟩, rfl⟩, ha⟩
  have hd := ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints B hsep
  -- along conjugate families they are regular
  have hreg : ∀ f ∈ Algebra.adjoin ℂ (range fun p : A × Γ => F p.1 p.2), ∃ b : A,
      ∀ (h : WithConv (A →ₐ[ℂ] ℂ)) (z : Γ → K), (∀ γ, h * ι (x γ) = ι (z γ) * h) →
        h.ofConv b = f z := fun f hf => by
    induction hf using Algebra.adjoin_induction with
    | mem f hf =>
      obtain ⟨⟨a, γ⟩, rfl⟩ := hf
      obtain ⟨b, hb⟩ := exists_apply_eq_conj (ι (x γ)) a
      exact ⟨b, fun h z hz => by rw [hb, hz, mul_inv_cancel_right]; rfl⟩
    | algebraMap r => exact ⟨algebraMap ℂ A r, fun h z _ => AlgHom.commutes _ _⟩
    | add f f' _ _ h h' =>
      obtain ⟨b, hb⟩ := h
      obtain ⟨b', hb'⟩ := h'
      exact ⟨b + b', fun h z hz => by rw [map_add, hb h z hz, hb' h z hz]; rfl⟩
    | mul f f' _ _ h h' =>
      obtain ⟨b, hb⟩ := h
      obtain ⟨b', hb'⟩ := h'
      exact ⟨b * b', fun h z hz => by rw [map_mul, hb h z hz, hb' h z hz]; rfl⟩
  -- the integrals over the two orbits agree
  let c : (Γ → K) → K → Γ → K := fun z k γ => k⁻¹ * z γ * k
  have hc : ∀ z, Continuous (c z) := fun z => by fun_prop
  have hint : ∀ f ∈ B, ∫ k, f (c y k) ∂μ = ∫ k, f (c x k) ∂μ := fun f hf => by
    obtain ⟨b, hb⟩ := hreg f hf
    have h1 : ∀ k, (ι k⁻¹ * g).ofConv b = f (c y k) := fun k => hb _ _ fun γ => by
      simp only [c, map_mul, mul_assoc, hg]
      rw [← mul_assoc (ι k), ← map_mul, mul_inv_cancel, map_one, one_mul]
    have h2 : ∀ k, (ι k⁻¹).ofConv b = f (c x k) := fun k => hb _ _ fun γ => by
      simp only [c, ← map_mul, mul_assoc, mul_inv_cancel, mul_one]
    simp only [← h1, ← h2]
    exact hι.integral_inv_mul_apply μ g b
  by_contra! hne
  have hdis : Disjoint (range (c x)) (range (c y)) := by
    rw [disjoint_left]
    rintro _ ⟨k, rfl⟩ ⟨k', h⟩
    obtain ⟨γ, hγ⟩ := hne (k' * k⁻¹)
    have h1 := congrArg (fun z => k' * z * k⁻¹) (congrFun h γ)
    exact hγ (by simpa [c, mul_assoc] using h1.symm)
  obtain ⟨u, hu0, hu1, -⟩ := exists_continuous_zero_one_of_isClosed
    (isCompact_range (hc x)).isClosed (isCompact_range (hc y)).isClosed hdis
  let v : C(Γ → K, ℂ) := ⟨fun z => u z, Complex.continuous_ofReal.comp u.continuous⟩
  obtain ⟨f, hf, hvf⟩ := Metric.mem_closure_iff.1 (show v ∈ closure (B : Set C(Γ → K, ℂ)) by
    rw [← StarSubalgebra.topologicalClosure_coe, hd]
    exact mem_univ _) (1 / 4) (by norm_num)
  have hk : ∀ (w : C(Γ → K, ℂ)) z, Integrable (fun k => w (c z k)) μ := fun w z =>
    (w.continuous.comp (hc z)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have h1 : ∀ z, ‖∫ k, v (c z k) ∂μ - ∫ k, f (c z k) ∂μ‖ ≤ 1 / 4 := fun z => by
    rw [← integral_sub (hk v z) (hk f z)]
    refine (norm_integral_le_of_norm_le_const (C := 1 / 4) (.of_forall fun k => ?_)).trans_eq
      (by simp)
    rw [← dist_eq_norm]
    exact (ContinuousMap.dist_apply_le_dist _).trans hvf.le
  have h2 := h1 x
  have h3 := h1 y
  rw [hint f hf] at h3
  have h4 : ∀ k, v (c x k) = 0 := fun k => by simp [v, hu0 (mem_range_self k)]
  have h5 : ∀ k, v (c y k) = 1 := fun k => by simp [v, hu1 (mem_range_self k)]
  simp only [h4, integral_zero, zero_sub, norm_neg] at h2
  simp only [h5, integral_const, probReal_univ, one_smul] at h3
  have h6 := norm_add_le (1 - ∫ k, f (c x k) ∂μ) (∫ k, f (c x k) ∂μ)
  rw [sub_add_cancel, norm_one] at h6
  linarith

end IsComplexification

end HopfAlgebra
