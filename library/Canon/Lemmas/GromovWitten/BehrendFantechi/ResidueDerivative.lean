/-
The derivative of the residues of polar parts at the zero vectors.
-/
import Canon.Lemmas.GromovWitten.VirtualClass.FibreResidue
import Canon.Lemmas.GromovWitten.VirtualClass.ObstructionTheory
import Canon.Lemmas.GromovWitten.VirtualClass.PartVelocity
import Canon.Lemmas.GromovWitten.VirtualClass.PolarVectorLimit

/-!
# The derivative of the residues

The space of stable maps has charts at the vertices of a fixed map: vectors of polar parts, with the
residues of these polar parts as a section.  At the zero vectors the derivative of the residues sees
only the tangent vectors at the simple poles.

## Main definitions

* `GromovWitten.CurveBundle.FibreMap.IsDerivative`: the derivative of a family of maps of the fibres
  of curve bundles.
* `GromovWitten.polarDerivative`: the derivative of the residues of polar parts.

## Main results

* `GromovWitten.isDerivative_polarDerivative`
* `GromovWitten.polarDerivative_apply`: it is the sum of the values of the differentials on the
  tangent vectors at the simple poles.
-/

open Filter Set Topology StableMappingClass.Moduli StableMappingClass.Recon RiemannSurface
open GromovWitten.TorusKnotBrane TopologicalRecursion

noncomputable section

namespace GromovWitten

variable {g n : ℕ}

namespace CurveBundle.FibreMap

variable {ι ι' : Type} {w : ι → ℕ} {w' : ι' → ℕ} {V : CurveBundle g n w} {V' : CurveBundle g n w'}
  (f : V.FibreMap V')

/-- **Continuous families of maps** carry converging vectors to converging vectors. -/
theorem tendsToVector [Fintype ι'] {C : StableNodalCurve g n} {D : ℕ → StableNodalCurve g n}
    {h : ∀ k, C.carrier → (D k).carrier} (H : IsNearLimit C D h) {x : ∀ k, V.fibre (D k)}
    {x₀ : V.fibre C} (hx : V.TendsToVector h x x₀) :
    V'.TendsToVector h (fun k => f.toFun _ (x k)) (f.toFun _ x₀) := by
  refine tendsToVector_of_subseq fun φ hφ => ?_
  obtain ⟨χ, E, F, hN, a, p, h', e, γ, hχ, rfl, H', he, hγ, hl, hl'⟩ := (H.comp hφ).exists_model
  refine ⟨χ, hχ, tendsToVector_of_frame (V'.zero_mem_domain F hN) H' he hγ hl' ?_⟩
  have h1 := H'.tendsto.prodMk_nhds
    (hx E F hN 0 (V.zero_mem_domain F hN) p h' H' _ (hφ.comp hχ) e he γ hγ hl)
  have h2 := ((f.continuousOn_toFun F hN).continuousAt (prod_mem_nhds (inter_mem
    (Total.eventually_mem_base F hN) (Total.eventually_mem_base F hN)) univ_mem)).tendsto.comp h1
  simpa only [Function.comp_def, LinearEquiv.symm_apply_apply, f.map_toFun] using h2

/-- Linear maps of the fibres are the **derivative of a family of maps** at the zero vectors, and
they carry converging vectors to converging vectors. -/
structure IsDerivative (δ : ∀ C, V.fibre C →ₗ[ℂ] V'.fibre C) : Prop where
  tendsto : ∀ {C} (x : V.fibre C) (ψ : Module.Dual ℂ (V'.fibre C)),
    Tendsto (fun t : ℂ => t⁻¹ * ψ (f.toFun C (t • x))) (𝓝[≠] 0) (𝓝 (ψ (δ C x)))
  tendsToVector : ∀ {C} {D : ℕ → StableNodalCurve g n} {h : ∀ k, C.carrier → (D k).carrier},
    IsNearLimit C D h → ∀ {x : ∀ k, V.fibre (D k)} {x₀}, V.TendsToVector h x x₀ →
      V'.TendsToVector h (fun k => δ (D k) (x k)) (δ C x₀)

/-- The derivative of zero maps. -/
theorem isDerivative_zero (hf : ∀ C x, f.toFun C x = 0) : f.IsDerivative fun _ => 0 where
  tendsto x ψ := by simp [hf]
  tendsToVector _ _ _ _ := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => by simp

variable {f} {δ : ∀ C, V.fibre C →ₗ[ℂ] V'.fibre C} (H : f.IsDerivative δ)
include H

/-- Linear maps that commute with the family commute with the derivative. -/
theorem IsDerivative.apply_eq {C C' : StableNodalCurve g n} (A : V.fibre C →ₗ[ℂ] V.fibre C')
    (B : V'.fibre C →ₗ[ℂ] V'.fibre C') (hf : ∀ x, f.toFun C' (A x) = B (f.toFun C x))
    (x : V.fibre C) : δ C' (A x) = B (δ C x) :=
  Module.eval_apply_injective ℂ (LinearMap.ext fun ψ => tendsto_nhds_unique
    ((H.tendsto (A x) ψ).congr fun t => by rw [← map_smul, hf]; rfl) (H.tendsto x (ψ ∘ₗ B)))

/-- The derivative respects the isomorphisms of curves. -/
theorem IsDerivative.map {C C' : StableNodalCurve g n} (e : Biholomorph C.carrier C'.carrier)
    (he : IsNodalIso C C' e) (x : V.fibre C) : δ C' (V.map e he x) = V'.map e he (δ C x) :=
  H.apply_eq (V.map e he).toLinearMap (V'.map e he).toLinearMap (f.map_toFun C C' e he) x

/-- The derivative of the maps on the first summand. -/
theorem IsDerivative.onFst [Fintype ι] {κ : Type} [Fintype κ] {u : κ → ℕ}
    (W : CurveBundle g n u) : (f.onFst W).IsDerivative fun C =>
      δ C ∘ₗ LinearMap.fst ℂ (V.fibre C) (W.fibre C) where
  tendsto x := H.tendsto x.1
  tendsToVector h _ _ hx := H.tendsToVector h ((tendsToVector_sum_iff h).1 hx).1

end CurveBundle.FibreMap

variable {μ k : Fin n → ℕ} {N : ℕ} {z : ∀ C : StableNodalCurve g n, Fin n → C.carrier → ℂ}
  {C : StableNodalCurve g n}

/-- The **derivative of the residues** of polar parts at the zero vectors. -/
def polarDerivative (hz : IsMarkCoordinates N z) (C : StableNodalCurve g n) :
    (polarBundle g μ k).fibre C →ₗ[ℂ] Module.Dual ℂ (regularOneForms C.node) :=
  principalForm (C := toNodalCurve C) (μ := μ) (hz.order_mark C) ∘ₗ
    (LinearMap.pi fun i => partVelocity (0 : ℂ × (Fin (μ i - 1) → ℂ)) ∘ₗ LinearMap.proj i :
      (∀ i, ℂ × (Fin (μ i - 1) → ℂ)) →ₗ[ℂ] ∀ i, Fin (μ i) → ℂ)

/-- The residue of a regular differential divided by a coordinate is its value. -/
theorem IsMarkCoordinates.residueAt_div_mul (hz : IsMarkCoordinates N z) (i : Fin n) (u : ℂ)
    (ω : regularOneForms C.node) :
    residueAt (fun e w => u / z C i (e.1.symm w) * ω.1 e w) (C.mark i) =
      u * coefficient (chartAt ℂ (C.mark i)) (C.mark i) (ω : atlas ℂ C.carrier → ℂ → ℂ) := by
  set a := chartAt ℂ (C.mark i) (C.mark i)
  set F := z C i ∘ (chartAt ℂ (C.mark i)).symm
  have hF : AnalyticAt ℂ F a := analyticAt_chart (mem_chart_source ℂ _) (hz.mdifferentiableAt C i)
  have h0 : F a = 0 := (congrArg (z C i) ((chartAt ℂ (C.mark i)).left_inv
    (mem_chart_source ℂ _))).trans (hz.apply_mark C i)
  have h1 : dslope F a a = 1 := (dslope_same F a).trans ((curveDeriv_eq_deriv
    (hz.mdifferentiableAt C i).self_of_nhds).symm.trans (hz.curveDeriv_mark C i))
  obtain ⟨p, hp⟩ := hF
  have h2 := (analyticAt_const (v := u)).mul
    ((hp.has_fpower_series_dslope_fslope.analyticAt.inv (h1.trans_ne one_ne_zero)).mul
      (analyticAt_chartMem_mark (C := toNodalCurve C) ω.2 i))
  refine (congrArg (residue · a) (funext fun w => ?_)).trans ((residue_div_sub h2).trans ?_)
  · have h3 : F w = (w - a) * dslope F a w := by
      rw [← smul_eq_mul, sub_smul_dslope, h0, sub_zero]
    change u / F w * _ = _
    rw [h3, div_eq_mul_inv, mul_inv]
    simp only [Pi.mul_apply, Pi.inv_apply]
    ring
  · rw [coefficient_chart ω.2 ⟨_, chart_mem_atlas ℂ _⟩ (mem_chart_source ℂ _)]
    simp only [Pi.mul_apply, Pi.inv_apply, h1, inv_one, one_mul]
    rfl

/-- **The derivative of the residues** is the sum of the values of a differential on the tangent
vectors at the simple poles. -/
theorem polarDerivative_apply (hz : IsMarkCoordinates N z) (hμ : ∀ i, 0 < μ i)
    (v : (polarBundle g μ k).fibre C) (ω : regularOneForms C.node) :
    polarDerivative hz C v ω = ∑ i, (if μ i = 1 then (v i).1 else 0 : ℂ) *
      coefficient (chartAt ℂ (C.mark i)) (C.mark i) (ω : atlas ℂ C.carrier → ℂ → ℂ) := by
  change ∑ i, residueAt (fun e w => principalParts _ (z C) i (e.1.symm w) * ω.1 e w) _ = _
  refine Finset.sum_congr rfl fun i _ => Eq.trans (congrArg (residueAt · (C.mark i))
    (funext₂ fun e w => congrArg (· * ω.1 e w) ?_)) (hz.residueAt_div_mul i _ ω)
  have h1 (j : Fin (μ i)) :=
    partVelocity_of_eq_zero (x := (0 : ℂ × (Fin (μ i - 1) → ℂ))) rfl (v i) j
  have h2 : (polarPolynomial (μ i) (0 : ℂ × (Fin (μ i - 1) → ℂ)).2).coeff 1 =
      if μ i = 1 then 1 else 0 := by
    rw [Prod.snd_zero, polarPolynomial_zero, Polynomial.coeff_X_pow]
    simp only [eq_comm]
  refine (Finset.sum_eq_single (⟨0, hμ i⟩ : Fin (μ i)) (fun j _ hj => ?_)
    fun h => absurd (Finset.mem_univ _) h).trans ?_
  · change partVelocity _ (v i) j * _ = 0
    rw [h1, if_neg fun h => hj (Fin.ext h), zero_mul]
  · change partVelocity _ (v i) ⟨0, hμ i⟩ * _ = _
    rw [h1, h2, if_pos rfl, ite_mul, one_mul, zero_mul, zero_add, pow_one, div_eq_mul_inv]

/-- The derivative of the residues is that of simple poles. -/
theorem polarDerivative_eq (hz : IsMarkCoordinates N z) (hμ : ∀ i, 0 < μ i) (m : Fin n → ℕ)
    (v : (polarBundle g μ k).fibre C) : polarDerivative hz C v =
      polarForm hz C (fun i => (if μ i = 1 then (v i).1 else 0, 0) :
        (polarBundle g (fun _ => 1) m).fibre C) := by
  refine LinearMap.ext fun ω => (polarDerivative_apply hz hμ v ω).trans
    (Finset.sum_congr rfl fun i _ => (hz.residueAt_div_mul i _ ω).symm.trans
      (congrArg (residueAt · (C.mark i)) (funext₂ fun e w => congrArg (· * ω.1 e w) ?_)))
  change _ = (polarPolynomial 1 0).eval ((if μ i = 1 then (v i).1 else 0 : ℂ) / _)
  rw [polarPolynomial_zero, pow_one, Polynomial.eval_X]

/-- **The residues of polar parts** have this derivative. -/
theorem isDerivative_polarDerivative (hz : IsMarkCoordinates (N + 1) z) (hN : ∀ i, μ i ≤ N)
    (hμ : ∀ i, 0 < μ i) (m : ℕ) :
    (polarFibreMap (k := k) hz hN m).IsDerivative (polarDerivative hz) where
  tendsto {C} v φ := by
    let L : (∀ i, Fin (μ i) → ℂ) →ₗ[ℂ] ℂ :=
      φ ∘ₗ principalForm (C := toNodalCurve C) (μ := μ) (hz.order_mark C)
    let x : ∀ i, ℂ × (Fin (μ i - 1) → ℂ) := v
    have h1 : Tendsto (fun t : ℂ => t⁻¹ • polarCoordinates (t • x)) (𝓝[≠] 0)
        (𝓝 fun i => partVelocity 0 (x i)) :=
      tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => by
        have h := hasDerivAt_iff_tendsto_slope_zero.1 (hasDerivAt_polarCoordinates 0 x i j)
        have h2 : polarCoordinates (0 : ∀ i, ℂ × (Fin (μ i - 1) → ℂ)) i j = 0 := by
          rw [polarCoordinates, Pi.zero_apply, Prod.fst_zero, zero_pow (Nat.succ_ne_zero _),
            mul_zero]
        simp only [zero_add, zero_smul, h2, sub_zero] at h
        exact h
    refine ((L.continuous_of_finiteDimensional.tendsto _).comp h1).congr fun t => ?_
    refine (map_smul L _ _).trans (congrArg (t⁻¹ * φ ·) ?_)
    exact (polarForm_eq_principalForm (k := k) hz hμ (t • v)).symm
  tendsToVector {C D h} H v v₀ hv := by
    refine (congrArg₂ (((hodgeBundle g n).dual.power m).TendsToVector h)
      (funext fun j => polarDerivative_eq hz hμ (fun _ => m) (v j))
        (polarDerivative_eq hz hμ (fun _ => m) v₀)).mpr ?_
    have h1 (i : Fin n) (p : Prop) [Decidable p] {x : ∀ j, (tangentBundle i).fibre (D j)} {x₀}
        (hx : (tangentBundle i).TendsToVector h x x₀) : (tangentBundle i).TendsToVector h
          (fun j => if p then x j else 0) (if p then x₀ else 0) := by
      split_ifs
      exacts [hx, fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => by simp]
    exact (polarFibreMap (k := fun _ => m) hz (fun i => (hμ i).trans_le (hN i)) m).tendsToVector H
      ((tendsToVector_polarBundle_iff H).2 fun i =>
        ⟨h1 i _ ((tendsToVector_polarBundle_iff H).1 hv i).1, tendsto_const_nhds⟩)

end GromovWitten
