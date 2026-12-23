/-
Killing a map to the circle by cutting.
-/
import Canon.Lemmas.CassonGordon.Filling.Direction
import Canon.Lemmas.Manifold.RegularValue
import Canon.Lemmas.FurtherProofs.RationalSurgery.Bordism.OpenSurgery.Proofs.LevelCut
import Mathlib.Geometry.Manifold.SmoothApprox

/-!
# Cutting along the preimage of a point of the circle

A pair of maps `(ε, φ)` of a closed oriented manifold, `ε` to the circle, is bordant to a pair
whose first map is constant, when maps of closed manifolds of one dimension less to the target of
`φ` extend over manifolds with ends: cut along the preimage of a regular value of `ε`.

## Main results

* `ContinuousMap.exists_contMDiff_circle_homotopic`: maps to the circle are homotopic to smooth
  ones.
* `ContinuousMap.homotopic_const_of_notMem_range`: a map to the circle which misses a point is
  null-homotopic.
* `BordismB.exists_isBordantMap_const_prodMk`: the cut.
-/

open scoped Manifold ContDiff Topology
open Set Function Module

noncomputable section

attribute [local instance] finrank_real_complex_fact'

namespace FurtherProofs.RationalSurgery

/-- A map to the circle is homotopic to a smooth one. -/
theorem ContinuousMap.exists_contMDiff_circle_homotopic {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M] (f : C(M, Circle)) :
    ∃ g : C(M, Circle), ContMDiff I (𝓡 1) ∞ g ∧ f.Homotopic g := by
  obtain ⟨g, hg, -⟩ := (continuous_subtype_val.comp f.continuous).exists_contMDiff_approx I
    ⊤ (ε := fun _ => (1 : ℝ)) continuous_const (fun _ => one_pos)
  have hne : ∀ (t : ℝ) (x : M), 0 ≤ t → t ≤ 1 → (1 - (t : ℂ)) * (f x : ℂ) + t * g x ≠ 0 := by
    intro t x h0 h1 h
    have h2 : (f x : ℂ) = (t : ℂ) * ((f x : ℂ) - g x) := by linear_combination h
    have h3 := congrArg (‖·‖) h2
    simp only [Circle.norm_coe, norm_mul, Complex.norm_real, Real.norm_of_nonneg h0] at h3
    have h4 : dist (g x) ((f x : Circle) : ℂ) < 1 := hg x
    rw [dist_eq_norm, ← norm_neg, neg_sub] at h4
    nlinarith [norm_nonneg ((f x : ℂ) - g x)]
  have hgne : ∀ x, g x ≠ 0 := fun x h => hne 1 x zero_le_one le_rfl (by simp [h])
  have hgs : ContMDiff I (𝓡 1) ∞ fun x => Complex.circleArg (g x) := fun x =>
    (Complex.contMDiffAt_circleArg (hgne x)).comp x (g.contMDiff x)
  refine ⟨⟨fun x => Complex.circleArg (g x), hgs.continuous⟩, hgs,
    ⟨{ toFun := fun p =>
        Complex.circleArg ((1 - ((p.1 : ℝ) : ℂ)) * (f p.2 : ℂ) + ((p.1 : ℝ) : ℂ) * g p.2)
       continuous_toFun := ?_
       map_zero_left := fun x => by simp [Complex.circleArg_coe]
       map_one_left := fun x => by simp }⟩⟩
  refine continuous_iff_continuousAt.2 fun p => ContinuousAt.comp (g := Complex.circleArg)
    (Complex.continuousAt_circleArg (hne _ _ p.1.2.1 p.1.2.2)) ?_
  have hc : Continuous g := g.contMDiff.continuous
  exact (by fun_prop : Continuous fun p : unitInterval × M =>
    (1 - ((p.1 : ℝ) : ℂ)) * (f p.2 : ℂ) + ((p.1 : ℝ) : ℂ) * g p.2).continuousAt

/-- A map to the circle which misses a point is null-homotopic. -/
theorem ContinuousMap.homotopic_const_of_notMem_range {X : Type*} [TopologicalSpace X]
    (f : C(X, Circle)) {p : Circle} (hp : p ∉ range f) :
    f.Homotopic (ContinuousMap.const X 1) := by
  -- the angle from `p`, in `(-π, π)` about its antipode
  let θ : X → ℝ := fun x => ((f x : ℂ) * (-(p⁻¹ : Circle) : ℂ)).arg
  have hmem : ∀ x, (f x : ℂ) * (-(p⁻¹ : Circle) : ℂ) ∈ Complex.slitPlane := by
    intro x
    set z : Circle := f x * p⁻¹ with hz
    have hz1 : z ≠ 1 := fun h => hp ⟨x, mul_inv_eq_one.1 h⟩
    rw [show (f x : ℂ) * (-(p⁻¹ : Circle) : ℂ) = -(z : ℂ) by simp [hz]]
    refine Complex.mem_slitPlane_iff_arg.2 ⟨fun h => ?_, neg_ne_zero.2 (Circle.coe_ne_zero z)⟩
    obtain ⟨hre, him⟩ := Complex.arg_eq_pi_iff.1 h
    have hn : (z : ℂ).re ^ 2 + (z : ℂ).im ^ 2 = 1 := by
      have := Circle.normSq_coe z
      rw [Complex.normSq_apply] at this
      nlinarith
    simp only [Complex.neg_re, Complex.neg_im, neg_eq_zero] at hre him
    rw [him] at hn
    have : (z : ℂ).re = 1 := by nlinarith
    exact hz1 (Circle.ext (Complex.ext (by simpa using this) (by simpa using him)))
  have hθ : Continuous θ := continuous_iff_continuousAt.2 fun x =>
    ContinuousAt.comp (g := Complex.arg) (Complex.continuousAt_arg (hmem x))
      ((continuous_subtype_val.comp f.continuous).mul continuous_const).continuousAt
  have hf : ∀ x, f x = Circle.exp (θ x + (-(p : ℂ)).arg) := fun x => by
    rw [Circle.exp_add]
    refine Circle.ext ?_
    have h1 : ((f x : ℂ) * (-(p⁻¹ : Circle) : ℂ)) ≠ 0 := Complex.slitPlane_ne_zero (hmem x)
    show (f x : ℂ) = ((Circle.exp (θ x)) : ℂ) * (Circle.exp ((-(p : ℂ)).arg) : ℂ)
    have e1 := Complex.norm_mul_exp_arg_mul_I ((f x : ℂ) * (-(p⁻¹ : Circle) : ℂ))
    have e2 := Complex.norm_mul_exp_arg_mul_I (-(p : ℂ))
    simp only [norm_mul, norm_neg, Circle.norm_coe, one_mul, Complex.ofReal_one] at e1 e2
    rw [Circle.coe_exp, Circle.coe_exp, e1, e2, Circle.coe_inv]
    field_simp [Circle.coe_ne_zero p]
  refine ⟨{ toFun := fun q => Circle.exp ((1 - (q.1 : ℝ)) * (θ q.2 + (-(p : ℂ)).arg))
            continuous_toFun := by fun_prop
            map_zero_left := fun x => by simp [hf x]
            map_one_left := fun x => by simp }⟩

end FurtherProofs.RationalSurgery

namespace FurtherProofs.RationalSurgery.BordismB

open _root_.BordismB
open FurtherProofs.RationalSurgery

/-- **The cut along the preimage of a point of the circle.** -/
theorem exists_isBordantMap_const_prodMk {k : ℕ} (N : ClosedOrientedManifold (k + 1))
    {Y₂ : Type} [TopologicalSpace Y₂]
    (hfill : ∀ (F : ClosedOrientedManifold k) (u : C(F.carrier, Y₂)), IsEndExtendable u)
    (ε : C(N.carrier, Circle)) (φ : C(N.carrier, Y₂)) :
    ∃ (L : ClosedOrientedManifold (k + 1)) (φ' : C(L.carrier, Y₂)),
      IsBordantMap (ε.prodMk φ) ((ContinuousMap.const L.carrier (1 : Circle)).prodMk φ') := by
  obtain ⟨ε₀, hε₀, hεh⟩ := ε.exists_contMDiff_circle_homotopic (I := 𝓡 (k + 1))
  have hcoe : ContMDiff (𝓡 (k + 1)) 𝓘(ℝ, ℂ) ∞ fun x => (ε₀ x : ℂ) :=
    (contMDiff_coe_sphere (E := ℂ) (n := 1)).comp hε₀
  have him : ContMDiff (𝓡 (k + 1)) 𝓘(ℝ, ℝ) ∞ fun x => (ε₀ x : ℂ).im :=
    Complex.imCLM.contMDiff.comp hcoe
  let M₀ : TopologicalSpace.Opens N.carrier :=
    ⟨{x | 0 < (ε₀ x : ℂ).re},
      isOpen_lt continuous_const (Complex.continuous_re.comp hcoe.continuous)⟩
  have : SecondCountableTopology N.carrier :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin (k + 1))) N.carrier
  have : LocallyCompactSpace N.carrier :=
    ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin (k + 1))) N.carrier
  have : LocallyCompactSpace M₀ := M₀.isOpen.isOpenEmbedding_subtypeVal.locallyCompactSpace
  have : SigmaCompactSpace M₀ := sigmaCompactSpace_of_locallyCompact_secondCountable
  have him₀ : ContMDiff (𝓡 (k + 1)) 𝓘(ℝ, ℝ) ∞ fun x : M₀ => (ε₀ x : ℂ).im :=
    him.comp contMDiff_subtype_val
  obtain ⟨c₀, ⟨hc₁, hc₂⟩, hc₀⟩ := Manifold.exists_mem_Ioo_forall_mfderiv_ne_zero
    (fun _ : M₀ => BoundarylessManifold.isInteriorPoint) him₀ (show (-(1 / 2) : ℝ) <
      1 / 2 by norm_num)
  let g : M₀ → ℝ := fun x => (ε₀ x : ℂ).im - c₀
  have hsq : ∀ z : Circle, (z : ℂ).re ^ 2 + (z : ℂ).im ^ 2 = 1 := fun z => by
    have := Circle.normSq_coe z
    rw [Complex.normSq_apply] at this
    nlinarith
  have hexp : ∀ z : Circle, 0 ≤ (z : ℂ).re → Circle.exp (Real.arcsin (z : ℂ).im) = z :=
    fun z hz => by
    refine Circle.ext ?_
    rw [Circle.coe_exp]
    refine Complex.ext ?_ ?_
    · rw [Complex.exp_ofReal_mul_I_re, Real.cos_arcsin,
        show 1 - (z : ℂ).im ^ 2 = (z : ℂ).re ^ 2 by linarith [hsq z], Real.sqrt_sq hz]
    · rw [Complex.exp_ofReal_mul_I_im, Real.sin_arcsin (by nlinarith [hsq z])
        (by nlinarith [hsq z])]
  have hK : IsCompact {x : M₀ | |g x| ≤ 1 / 4} := by
    rw [Topology.IsInducing.subtypeVal.isCompact_iff]
    have hc : IsCompact {x : N.carrier | 0 ≤ (ε₀ x : ℂ).re ∧ |(ε₀ x : ℂ).im - c₀| ≤ 1 / 4} :=
      ((isClosed_le continuous_const (Complex.continuous_re.comp hcoe.continuous)).inter
        (isClosed_le (him.continuous.sub continuous_const).abs continuous_const)).isCompact
    convert hc using 1
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨le_of_lt y.2, hy⟩
    · rintro ⟨h0, h1⟩
      refine ⟨⟨x, lt_of_le_of_ne h0 fun h => ?_⟩, h1, rfl⟩
      have h2 := hsq (ε₀ x)
      rw [← h] at h2
      have h3 := abs_le.1 h1
      have h4 : ((ε₀ x : ℂ).im - 1) * ((ε₀ x : ℂ).im + 1) = 0 := by nlinarith
      rcases mul_eq_zero.1 h4 with h5 | h5 <;> linarith [h3.1, h3.2]
  have hreg : ∀ x, g x = 0 → Surjective (mfderiv (𝓡 (k + 1)) 𝓘(ℝ, ℝ) g x) := by
    intro x hx u
    have h1 : HasMFDerivAt (𝓡 (k + 1)) 𝓘(ℝ, ℝ) g x
        (mfderiv (𝓡 (k + 1)) 𝓘(ℝ, ℝ) (fun x : M₀ => (ε₀ x : ℂ).im) x) := by
      have h2 : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun t : ℝ => t - c₀) (ε₀ x : ℂ).im
          (ContinuousLinearMap.id ℝ ℝ) := ((hasFDerivAt_id _).sub_const c₀).hasMFDerivAt
      exact h2.comp x (him₀.mdifferentiable (by simp) x).hasMFDerivAt
    rw [h1.mfderiv]
    set L := mfderiv (𝓡 (k + 1)) 𝓘(ℝ, ℝ) (fun x : M₀ => (ε₀ x : ℂ).im) x
    obtain ⟨v, hv⟩ : ∃ v, L v ≠ 0 := by
      by_contra h
      push Not at h
      exact hc₀ x (sub_eq_zero.1 hx) (ContinuousLinearMap.ext h)
    let a : ℝ := L v
    let b : ℝ := u
    refine ⟨(b / a) • v, ?_⟩
    refine (L.map_smul (b / a) v).trans ?_
    show b / a * a = b
    exact div_mul_cancel₀ b hv
  obtain ⟨L, f₁, hf₁, havoid⟩ := exists_isBordantMap_levelCut N M₀ g
    (him₀.sub contMDiff_const) (δ₀ := 1 / 4) (by norm_num) hK hreg ε₀
    ⟨fun t => Circle.exp (Real.arcsin (t + c₀)), by fun_prop⟩
    (fun x _ => by
      show ε₀ x = Circle.exp (Real.arcsin ((ε₀ x : ℂ).im - c₀ + c₀))
      rw [sub_add_cancel, hexp _ (le_of_lt x.2)]) φ hfill
  let φ' : C(L.carrier, Y₂) := ⟨fun l => (f₁ l).2, f₁.continuous.snd⟩
  let ε' : C(L.carrier, Circle) := ⟨fun l => (f₁ l).1, f₁.continuous.fst⟩
  refine ⟨L, φ', ((IsBordantMap.of_homotopic (hεh.prodMk (ContinuousMap.Homotopic.refl φ))).trans
    hf₁).trans (IsBordantMap.of_homotopic ?_)⟩
  refine (ε'.homotopic_const_of_notMem_range (p := Circle.exp (Real.arcsin c₀)) ?_).prodMk
    (ContinuousMap.Homotopic.refl φ')
  rintro ⟨l, hl⟩
  rcases havoid l with ⟨x, hx, he⟩ | ⟨t, ht, he⟩
  · have he' : ε₀ x = Circle.exp (Real.arcsin c₀) := he.trans hl
    have hre : 0 < (ε₀ x : ℂ).re := by
      rw [he', Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Real.cos_arcsin]
      exact Real.sqrt_pos.2 (by nlinarith)
    refine hx hre ?_
    show (ε₀ x : ℂ).im - c₀ = 0
    rw [he', Circle.coe_exp, Complex.exp_ofReal_mul_I_im,
      Real.sin_arcsin (by linarith) (by linarith), sub_self]
  · refine ht ?_
    have he' : Circle.exp (Real.arcsin (t + c₀)) = Circle.exp (Real.arcsin c₀) := he.trans hl
    obtain ⟨n, hn⟩ := Circle.exp_eq_exp.1 he'
    have h1 := Real.arcsin_mem_Icc (t + c₀)
    have h2 := Real.arcsin_mem_Icc c₀
    have hn0 : n = 0 := by
      have hpi := Real.pi_pos
      have h3 : -1 < (n : ℝ) := by nlinarith [h1.1, h1.2, h2.1, h2.2]
      have h4 : (n : ℝ) < 1 := by nlinarith [h1.1, h1.2, h2.1, h2.2]
      have h5 : -1 < n := by exact_mod_cast h3
      have h6 : n < 1 := by exact_mod_cast h4
      omega
    rw [hn0] at hn
    simp only [Int.cast_zero, zero_mul, add_zero] at hn
    have hlo : -(Real.pi / 2) < Real.arcsin c₀ :=
      Real.neg_pi_div_two_lt_arcsin.2 (by linarith)
    have hhi : Real.arcsin c₀ < Real.pi / 2 := Real.arcsin_lt_pi_div_two.2 (by linarith)
    have hsin := congrArg Real.sin hn
    rw [Real.sin_arcsin' (x := c₀) ⟨by linarith, by linarith⟩] at hsin
    by_cases hb : t + c₀ ∈ Icc (-1 : ℝ) 1
    · rw [Real.sin_arcsin' hb] at hsin
      linarith
    · rcases not_and_or.1 (mem_Icc.not.1 hb) with hb | hb
      · rw [Real.arcsin_of_le_neg_one (le_of_lt (not_le.1 hb))] at hn
        linarith
      · rw [Real.arcsin_of_one_le (le_of_lt (not_le.1 hb))] at hn
        linarith

end FurtherProofs.RationalSurgery.BordismB
