/-
Converging vectors of the polar bundle.
-/
import Canon.Lemmas.GromovWitten.BranchMap.PolarBundle
import Canon.Lemmas.GromovWitten.VirtualClass.TangentLimit

/-!
# Converging polar parts

Vectors of a direct sum converge when their parts do so, and vectors of a trivial bundle when they
do so as such.  So vectors of the polar bundle over converging curves converge exactly when the
tangent vectors at the marks and the coefficients of the polynomials converge.

## Main definitions

* `GromovWitten.CurveBundle.Total.prodHomeomorph`: the total space of a sum with a trivial bundle.

## Main results

* `GromovWitten.CurveBundle.tendsToVector_sum_iff`
* `GromovWitten.CurveBundle.tendsToVector_trivial_iff`
* `GromovWitten.tendsToVector_polarBundle_iff`
-/

open Function Set Filter Topology StableMappingClass.Moduli

noncomputable section

namespace GromovWitten

variable {g n : ℕ} {C : StableNodalCurve g n} {D : ℕ → StableNodalCurve g n}
  {h : ∀ k, C.carrier → (D k).carrier}

namespace CurveBundle

variable {ι ι' : Type} {w : ι → ℕ} {w' : ι' → ℕ}

/-- **Vectors of a direct sum converge** when their parts do. -/
theorem tendsToVector_sum_iff [Fintype ι] [Fintype ι'] (H : IsNearLimit C D h)
    {V : CurveBundle g n w} {V' : CurveBundle g n w'} {x : ∀ k, V.fibre (D k) × V'.fibre (D k)}
    {x₀ : V.fibre C × V'.fibre C} : (V.sum V').TendsToVector h x x₀ ↔
      V.TendsToVector h (fun k => (x k).1) x₀.1 ∧ V'.TendsToVector h (fun k => (x k).2) x₀.2 := by
  constructor
  · intro hx
    constructor <;> refine tendsToVector_of_subseq fun φ hφ => ?_
    all_goals
      obtain ⟨χ, E, F, hN, a, p, h', e, γ, hχ, rfl, H', he, hγ, hl, hl'⟩ := (H.comp hφ).exists_model
      have h₁ := hx E F hN 0 ((V.sum V').zero_mem_domain F hN) p h' H' _ (hφ.comp hχ) e he γ hγ hl
    · exact ⟨χ, hχ, tendsToVector_of_frame (V.zero_mem_domain F hN) H' he hγ hl'
        (tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.1 h₁ (.inl i))⟩
    · exact ⟨χ, hχ, tendsToVector_of_frame (V'.zero_mem_domain F hN) H' he hγ hl'
        (tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.1 h₁ (.inr i))⟩
  · intro hx E F hN a ha p h' H' φ hφ e he γ hγ hl
    refine tendsto_pi_nhds.2 fun i => ?_
    cases i with
    | inl i => exact tendsto_pi_nhds.1 (hx.1 E F hN a ha.1 p h' H' φ hφ e he γ hγ hl) i
    | inr i => exact tendsto_pi_nhds.1 (hx.2 E F hN a ha.2 p h' H' φ hφ e he γ hγ hl) i

/-- **Vectors of a trivial bundle converge** when they do so as such. -/
theorem tendsToVector_trivial_iff (H : IsNearLimit C D h) {x : ℕ → ι → ℂ} {x₀ : ι → ℂ} :
    (trivial g n w).TendsToVector h x x₀ ↔ Tendsto x atTop (𝓝 x₀) := by
  refine ⟨fun hx => tendsto_of_subseq_tendsto fun ns hns => ?_,
    fun hx E F hN a _ p h' H' φ hφ e he γ hγ hl => hx.comp hφ.tendsto_atTop⟩
  obtain ⟨ψ, hψ, hnψ⟩ := strictMono_subseq_of_tendsto_atTop hns
  obtain ⟨φ, E, F, hN, a, p, h', e, γ, hφ, rfl, H', he, hγ, hl, -⟩ := (H.comp hnψ).exists_model
  exact ⟨fun k => ψ (φ k), hx E F hN 0 (mem_univ _) p h' H' _ (hnψ.comp hφ) e he γ hγ hl⟩

/-- **The total space of a sum with a trivial bundle** is a product. -/
def Total.prodHomeomorph [Fintype ι] [Fintype ι'] (V : CurveBundle g n w) (w' : ι' → ℕ) :
    (V.sum (trivial g n w')).Total ≃ₜ V.Total × (ι' → ℂ) where
  toFun x := (x.fst, Quotient.lift (s := (V.sum (trivial g n w')).setoid) (fun x => x.2.2)
    (fun _ _ ⟨_, _, h⟩ => congrArg Prod.snd h) x)
  invFun y := Quotient.lift (s := V.setoid)
    (fun x => mk (V := V.sum (trivial g n w')) (C := x.1) (x.2, y.2))
    (fun _ _ ⟨e, he, h⟩ => mk_eq_mk_iff.2 ⟨e, he, Prod.ext h rfl⟩) y.1
  left_inv x := Quotient.inductionOn x fun _ => rfl
  right_inv := fun ⟨x, c⟩ => Quotient.inductionOn x fun _ => rfl
  continuous_toFun := continuous_of_tendsToVector fun H hx =>
    have h := (tendsToVector_sum_iff H).1 hx
    (h.1.tendsto_mk H).prodMk_nhds ((tendsToVector_trivial_iff H).1 h.2)
  continuous_invFun := by
    refine continuous_iff_seqContinuous.2 fun X ⟨X₀, c₀⟩ hX => ?_
    obtain ⟨C, D, h, x, x₀, H, hx, hk, rfl⟩ := exists_tendsToVector
      ((_root_.continuous_fst.tendsto _).comp hX)
    have h₁ := ((tendsToVector_sum_iff (V' := trivial g n w') (x := fun k => (x k, (X k).2))
      (x₀ := (x₀, c₀)) H).2 ⟨hx, (tendsToVector_trivial_iff H).2
        ((_root_.continuous_snd.tendsto _).comp hX)⟩).tendsto_mk H
    refine h₁.congr' (hk.mono fun k hk => ?_)
    rw [comp_apply] at hk ⊢
    rw [← hk]
    rfl

end CurveBundle

/-- **Vectors of the polar bundle converge** when the tangent vectors at the marks and the
coefficients of the polynomials do. -/
theorem tendsToVector_polarBundle_iff {μ m : Fin n → ℕ} (H : IsNearLimit C D h)
    {x : ∀ k, (polarBundle g μ m).fibre (D k)} {x₀ : (polarBundle g μ m).fibre C} :
    (polarBundle g μ m).TendsToVector h x x₀ ↔ ∀ i,
      (tangentBundle i).TendsToVector h (fun k => (x k i).1) (x₀ i).1 ∧
        Tendsto (fun k => (x k i).2) atTop (𝓝 (x₀ i).2) :=
  (CurveBundle.tendsToVector_pi_iff H).trans (forall_congr' fun _ =>
    (CurveBundle.tendsToVector_sum_iff H).trans
      (and_congr Iff.rfl (CurveBundle.tendsToVector_trivial_iff H)))

end GromovWitten
