/-
The bundle of polar parts at the marks of stable curves, and the branch map on it.
-/
import Canon.Lemmas.GromovWitten.BranchMap.PairingForm
import Canon.Lemmas.GromovWitten.BranchMap.PolarVector
import Canon.Lemmas.GromovWitten.CurveBundle.Operations
import Canon.Lemmas.GromovWitten.Hodge.Bundle
import Canon.Lemmas.GromovWitten.MarkCoordinates.Basic

/-!
# The polar bundle and the branch map

A vector of the polar bundle at a stable curve is a tangent vector `u` at each mark and the
coefficients of a monic polynomial `Q` without constant term.  With coordinates `z` at the marks,
which have values in the tangent lines, it describes the polar parts `Q (u / z)`.  The pairing of
these with the regular differentials is a map to the dual of the Hodge bundle.  Where it vanishes
there is a function with these polar parts, and the branch map gives the centred power sums of its
branch divisor.  Both maps are homogeneous, and they vanish together only at the zero vectors.

## Main definitions

* `GromovWitten.polarBundle`: the polar bundle.
* `GromovWitten.polarForm`: the pairing with the regular differentials.
* `GromovWitten.branchMap`: the branch map.

## Main results

* `GromovWitten.polarForm_map`, `GromovWitten.polarForm_dilate`: the pairing as a map of bundles.
* `GromovWitten.polarForm_eq_zero_iff`: its zeros are the polar parts of functions.
* `GromovWitten.branchMap_smul`: the branch map is homogeneous.
* `GromovWitten.eq_zero_of_branchMap`: the common zeros are the zero vectors.
-/

open Set Filter Topology StableMappingClass.Moduli StableMappingClass.Recon
open scoped Manifold ContDiff

noncomputable section

namespace GromovWitten

variable {g n : ℕ}

/-- **The bundle of polar parts** of order `μ i` at the marks: a tangent vector at each mark, and
the coefficients of a monic polynomial of degree `μ i` without constant term. -/
def polarBundle (g : ℕ) (μ k : Fin n → ℕ) : CurveBundle g n
    (fun i : Σ i : Fin n, Unit ⊕ Fin (μ i - 1) => Sum.elim (fun _ => k i.1 * 1)
      (fun j : Fin (μ i.1 - 1) => k i.1 * (μ i.1 - (j.1 + 1))) i.2) :=
  .pi fun i => ((tangentBundle i).power (k i)).sum
    (.trivial g n fun j : Fin (μ i - 1) => k i * (μ i - (j.1 + 1)))

variable {μ k : Fin n → ℕ} {C D : StableNodalCurve g n}

/-- The scalars act on the polar parts. -/
theorem dilate_polarBundle (t : ℂ) (v : (polarBundle g μ k).fibre C) :
    (polarBundle g μ k).dilate C t v = dilatePolar k t v :=
  rfl

/-- An isomorphism of curves acts by its derivatives at the marks. -/
theorem map_polarBundle {e : RiemannSurface.Biholomorph C.carrier D.carrier}
    (he : IsNodalIso C D e) (v : (polarBundle g μ k).fibre C) (i : Fin n) :
    (polarBundle g μ k).map e he v i = (markDeriv i e (v i).1, (v i).2) :=
  rfl

/-! ### Coordinates at the marks -/

section Coordinates

variable {N : ℕ} {z : ∀ C : StableNodalCurve g n, Fin n → C.carrier → ℂ}

/-- The coordinates have simple zeros at the marks. -/
theorem IsMarkCoordinates.order_mark (hz : IsMarkCoordinates N z) (C : StableNodalCurve g n)
    (i : Fin n) : RiemannSurface.order (z C i) (C.mark i) = 1 := by
  have h := order_sub_eq_one (mem_chart_source ℂ (C.mark i))
    (analyticAt_chart (mem_chart_source ℂ _) (hz.mdifferentiableAt C i)) (by
      rw [← curveDeriv_eq_deriv (hz.mdifferentiableAt C i).self_of_nhds, hz.curveDeriv_mark]
      exact one_ne_zero)
  simp only [hz.apply_mark, sub_zero] at h
  exact h

/-- The polar parts are meromorphic at the marks. -/
theorem IsMarkCoordinates.meromorphicAt_polarParts (hz : IsMarkCoordinates N z)
    (v : (polarBundle g μ k).fibre C) (i : Fin n) :
    RiemannSurface.MeromorphicAt (polarParts v (z C) i) (C.mark i) :=
  meromorphicAt_polarPart _ _
    (analyticAt_chart (mem_chart_source ℂ _) (hz.mdifferentiableAt C i)).meromorphicAt

/-- Isomorphisms of curves keep the polar parts, up to holomorphic functions. -/
theorem IsMarkCoordinates.mdifferentiableAt_polarParts (hz : IsMarkCoordinates (N + 1) z)
    (hN : ∀ i, μ i ≤ N) {e : RiemannSurface.Biholomorph C.carrier D.carrier}
    (he : IsNodalIso C D e) (v : (polarBundle g μ k).fibre C) (i : Fin n) :
    MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (fun y =>
      polarParts ((polarBundle g μ k).map e he v) (z D) i (e.toEquiv y) - polarParts v (z C) i y)
        (C.mark i) := by
  obtain ⟨x, rfl⟩ : ∃ x : ∀ i, ℂ × (Fin (μ i - 1) → ℂ), x = v := ⟨v, rfl⟩
  set c := curveDeriv e.toEquiv (C.mark i) 1
  have hc : c ≠ 0 := curveDeriv_biholomorph_ne_zero e _ one_ne_zero
  have hem : e.toEquiv (C.mark i) = D.mark i := (he.2 i).symm
  have hd := hz.mdifferentiableAt D i
  have h1 : ∀ᶠ y in 𝓝 (C.mark i), MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (z D i ∘ e.toEquiv) y := by
    have h2 := (e.mdifferentiable_toFun (C.mark i)).continuousAt.eventually (hem ▸ hd)
    exact h2.mono fun y hy => hy.comp y (e.mdifferentiable_toFun y)
  have h2 : ∀ᶠ y in 𝓝 (C.mark i), MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (fun y => c * z C i y) y :=
    (hz.mdifferentiableAt C i).mono fun y hy => hy.const_smul c
  have key := mdifferentiableAt_polarPart_sub (m := N) h1 h2
    (by rw [Function.comp_apply, hem, hz.apply_mark]) (by rw [hz.apply_mark, mul_zero]) ?_ ?_
    ((hz.isBigO_map he i).congr_left fun y => by rw [markDeriv_eq_mul]; rfl)
    ((natDegree_polarPolynomial (x i).2).le.trans (hN i)) (c * (x i).1)
  · refine key.congr_of_eventuallyEq (Eventually.of_forall fun y => ?_)
    have h3 : ((polarBundle g μ k).map e he x i).1 = c * (x i).1 := markDeriv_eq_mul i e (x i).1
    simp only [polarParts, polarPart]
    rw [mul_div_mul_left _ _ hc, h3]
    rfl
  · have h5 : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (z D i) (e.toEquiv (C.mark i)) := hem ▸ hd.self_of_nhds
    have h3 : curveDeriv (z D i ∘ e.toEquiv) (C.mark i) 1 =
        curveDeriv (z D i) (e.toEquiv (C.mark i)) (c • 1) :=
      (curveDeriv_comp_at h5 (e.mdifferentiable_toFun _) 1).trans (congrArg _ (mul_one c).symm)
    rwa [h3, map_smul, hem, hz.curveDeriv_mark, smul_eq_mul, mul_one]
  · have h3 := (hz.mdifferentiableAt C i).self_of_nhds
    rw [curveDeriv_eq_deriv h2.self_of_nhds]
    have h4 := deriv_const_mul_field c (v := z C i ∘ (chartAt ℂ (C.mark i)).symm)
      (x := chartAt ℂ (C.mark i) (C.mark i))
    rw [← curveDeriv_eq_deriv h3, hz.curveDeriv_mark, mul_one] at h4
    exact h4.trans_ne hc

/-! ### The pairing with the regular differentials -/

/-- The polar parts paired with the regular differentials. -/
def polarForm (hz : IsMarkCoordinates N z) (C : StableNodalCurve g n)
    (v : (polarBundle g μ k).fibre C) : (hodgeBundle g n).dual.fibre C :=
  pairingForm (hz.meromorphicAt_polarParts v)

/-- **The pairing vanishes** exactly when there is a function with the polar parts. -/
theorem polarForm_eq_zero_iff (hz : IsMarkCoordinates N z) (v : (polarBundle g μ k).fibre C) :
    polarForm hz C v = 0 ↔ ∃ f, IsPolarFunction C (polarParts v (z C)) f :=
  pairingForm_eq_zero_iff _

/-- Isomorphisms of curves keep the pairing. -/
theorem polarForm_map (hz : IsMarkCoordinates (N + 1) z) (hN : ∀ i, μ i ≤ N) (m : ℕ)
    {e : RiemannSurface.Biholomorph C.carrier D.carrier} (he : IsNodalIso C D e)
    (v : (polarBundle g μ k).fibre C) :
    polarForm hz D ((polarBundle g μ k).map e he v) =
      ((hodgeBundle g n).dual.power m).map e he (polarForm hz C v) := by
  refine LinearMap.ext fun θ => ?_
  obtain ⟨θ, rfl⟩ := (RiemannSurface.regularMap e he).surjective θ
  refine (polarPairing_regularMap he (hz.meromorphicAt_polarParts v)
    (hz.meromorphicAt_polarParts _) (hz.mdifferentiableAt_polarParts hN he v) θ).trans ?_
  exact congrArg (pairingForm (hz.meromorphicAt_polarParts v))
    ((RiemannSurface.regularMap e he).symm_apply_apply θ).symm

/-- The pairing is homogeneous. -/
theorem polarForm_dilate (hz : IsMarkCoordinates N z) {m : ℕ} (hk : ∀ i, k i * μ i = m) (t : ℂ)
    (v : (polarBundle g μ k).fibre C) :
    polarForm hz C ((polarBundle g μ k).dilate C t v) =
      ((hodgeBundle g n).dual.power m).dilate C t (polarForm hz C v) := by
  refine LinearMap.ext fun (θ : RiemannSurface.regularOneForms C.node) => ?_
  change polarPairing C (polarParts (dilatePolar k t v) (z C)) θ =
    polarPairing C (polarParts v (z C)) (t ^ m • (θ : atlas ℂ C.carrier → ℂ → ℂ))
  refine Finset.sum_congr rfl fun i _ =>
    congrArg (residueAt · (C.mark i)) (funext fun e => funext fun w => ?_)
  refine (congrArg (· * (θ : atlas ℂ C.carrier → ℂ → ℂ) e w)
    (polarParts_dilatePolar (x := v) hk t (z C) i (e.1.symm w))).trans ?_
  exact (mul_assoc _ _ _).trans (mul_left_comm _ _ _)

/-! ### The branch map -/

/-- Isomorphisms of curves keep the centred power sums of the branch divisor. -/
theorem branchPowerSum_map_polarBundle (hz : IsMarkCoordinates (N + 1) z) (hN : ∀ i, μ i ≤ N)
    (hμ : ∀ i, 0 < μ i) {e : RiemannSurface.Biholomorph C.carrier D.carrier}
    (he : IsNodalIso C D e) (v : (polarBundle g μ k).fibre C) (l : ℕ) :
    branchPowerSum D (z D) ((polarBundle g μ k).map e he v) l = branchPowerSum C (z C) v l :=
  branchPowerSum_map (x := v) (x' := (polarBundle g μ k).map e he v) he hμ (hz.order_mark D)
    (fun i => (markDeriv i e).map_eq_zero_iff) (fun _ => rfl)
    (hz.mdifferentiableAt_polarParts hN he v) l

/-- **The branch map**: the centred power sums of degrees `2`, …, `r + 1` of the branch divisor of
the function with given polar parts, zero if there is no such function. -/
def branchMap (z : ∀ C : StableNodalCurve g n, Fin n → C.carrier → ℂ) (r : ℕ)
    (x : (polarBundle g μ k).Total) (l : Fin r) : ℂ :=
  branchPowerSum (Quotient.out x).1 (z (Quotient.out x).1) (Quotient.out x).2 (l + 2)

/-- The branch map in terms of any curve with a vector. -/
theorem branchMap_mk (hz : IsMarkCoordinates (N + 1) z) (hN : ∀ i, μ i ≤ N) (hμ : ∀ i, 0 < μ i)
    {r : ℕ} (v : (polarBundle g μ k).fibre C) (l : Fin r) :
    branchMap z r (.mk v) l = branchPowerSum C (z C) v (l + 2) := by
  obtain ⟨e, he, h⟩ := Quotient.mk_out (s := (polarBundle g μ k).setoid) ⟨C, v⟩
  exact (branchPowerSum_map_polarBundle hz hN hμ he _ _).symm.trans
    (congrArg (branchPowerSum C (z C) · _) h)

/-- The branch map is homogeneous. -/
theorem branchMap_smul (hz : IsMarkCoordinates (N + 1) z) (hN : ∀ i, μ i ≤ N) (hμ : ∀ i, 0 < μ i)
    {m : ℕ} (hm : 0 < m) (hk : ∀ i, k i * μ i = m) {r : ℕ} (t : ℂ) (x : (polarBundle g μ k).Total)
    (l : Fin r) : branchMap z r (t • x) l = t ^ (m * (l + 2)) * branchMap z r x l := by
  obtain ⟨C, v, rfl⟩ := x.exists_mk
  rw [CurveBundle.Total.smul_mk, branchMap_mk hz hN hμ, branchMap_mk hz hN hμ]
  exact branchPowerSum_dilatePolar hk hm (Nat.succ_pos _) t

/-- **The zeros**: where the pairing with the regular differentials and the branch map vanish, the
vector is zero. -/
theorem eq_zero_of_branchMap (hz : IsMarkCoordinates (N + 1) z) (hN : ∀ i, μ i ≤ N)
    (hμ : ∀ i, 0 < μ i) {r : ℕ} (hr : r + 3 = 2 * g + n + ∑ i, μ i)
    {v : (polarBundle g μ k).fibre C} (h0 : polarForm hz C v = 0)
    (h1 : branchMap z r (.mk v) = 0) : v = 0 := by
  obtain ⟨f, hf⟩ := (polarForm_eq_zero_iff hz v).1 h0
  refine eq_zero_of_branchPowerSum hμ (hz.order_mark C) hf fun l h2 hl => ?_
  obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le' h2
  exact (branchMap_mk hz hN hμ v ⟨l, by omega⟩).symm.trans (congrFun h1 _)

end Coordinates

end GromovWitten
