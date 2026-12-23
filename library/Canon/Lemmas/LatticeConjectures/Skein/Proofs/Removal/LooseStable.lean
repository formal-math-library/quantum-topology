/-
Loose data of ribbon diagrams stay loose under small changes of their strands.
-/
import Canon.Bridge.Proofs.CGP.Exists.LoosePath
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Loose data under small changes of the strands

Loose data stay loose when the strands and framings are changed little, smoothly in a parameter,
and not at all near the bases of the coupons.

## Main results

* `LatticeConjectures.Removal.exists_nhds_injOn_graphMap`: a moving immersed curve is injective
  near a point, uniformly in the parameter.
* `LatticeConjectures.Removal.eventually_isLoose`: the stability.
-/

open CategoryTheory MonoidalCategory Set Filter RibbonGraphB RibbonGraphB.Exists
open scoped ContDiff Topology

universe v u

noncomputable section

namespace LatticeConjectures.Removal

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]

omit [FiniteDimensional ℝ P] in
/-- The velocity of a slice of a map of a parameter and a real number. -/
theorem deriv_slice {S : P × ℝ → ℝ × ℝ × ℝ} (hS : ContDiff ℝ ∞ S) (p : P) (s : ℝ) :
    deriv (fun s => S (p, s)) s = fderiv ℝ S (p, s) (0, 1) :=
  ((hS.differentiable (by simp) (p, s)).hasFDerivAt.comp_hasDerivAt s
    ((hasDerivAt_const s p).prodMk (hasDerivAt_id s))).deriv

/-- A moving immersed curve is injective near a point, uniformly in the parameter. -/
theorem exists_nhds_injOn_graphMap {S : P × ℝ → ℝ × ℝ × ℝ} (hS : ContDiff ℝ ∞ S) {x : P × ℝ}
    (h : fderiv ℝ S x (0, 1) ≠ 0) : ∃ U ∈ 𝓝 x, InjOn (fun y => (y.1, S y)) U := by
  set L : P × ℝ →L[ℝ] P × ℝ × ℝ × ℝ :=
    (ContinuousLinearMap.fst ℝ P ℝ).prod (fderiv ℝ S x) with hL
  have hd : HasStrictFDerivAt (fun y => (y.1, S y)) L x :=
    hasStrictFDerivAt_fst.prodMk ((hS.contDiffAt.hasStrictFDerivAt (by simp)))
  have hinj : (L : P × ℝ →ₗ[ℝ] P × ℝ × ℝ × ℝ).ker = ⊥ := by
    refine LinearMap.ker_eq_bot'.2 fun v hv => ?_
    obtain ⟨a, b⟩ := v
    simp only [hL, ContinuousLinearMap.coe_coe, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.coe_fst', Prod.mk_eq_zero] at hv
    obtain ⟨rfl, hv⟩ := hv
    rw [show ((0, b) : P × ℝ) = b • (0, 1) by simp, map_smul] at hv
    simp [(smul_eq_zero.1 hv).resolve_right h]
  obtain ⟨K, hK, hKL⟩ := (L : P × ℝ →ₗ[ℝ] P × ℝ × ℝ × ℝ).exists_antilipschitzWith hinj
  obtain ⟨U, hU, hUs⟩ := hd.approximates_deriv_on_nhds (c := K⁻¹ / 2) (.inr (by positivity))
  refine ⟨U, hU, fun y hy z hz e => ?_⟩
  have h1 : ‖L (y - z)‖ ≤ (K⁻¹ / 2 : NNReal) * ‖y - z‖ := by
    have := hUs y hy z hz
    simp only at e
    beta_reduce at this
    rwa [e, sub_self, zero_sub, norm_neg] at this
  have h2 : ‖y - z‖ ≤ K * ‖L (y - z)‖ := by
    have := hKL.le_mul_dist (y - z) 0
    simpa [dist_eq_norm] using this
  by_contra hne
  have hpos : 0 < ‖y - z‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
  have hK' : (0 : ℝ) < K := NNReal.coe_pos.2 hK
  have h3 : (K : ℝ) * ((K⁻¹ / 2 : NNReal) * ‖y - z‖) = ‖y - z‖ / 2 := by
    push_cast
    field_simp
  nlinarith [mul_le_mul_of_nonneg_left h1 hK'.le]

/-- Curves that move with a parameter, are immersed and meet at one parameter only where one
closes up meet only there at nearby parameters. -/
theorem eventually_strand_injective {ι : Type*} [Finite ι] {annular : ι → Bool}
    {S : ι → P × ℝ → ℝ × ℝ × ℝ} (hS : ∀ r, ContDiff ℝ ∞ (S r))
    (hper : ∀ r, annular r = true → ∀ p, Function.Periodic (fun s => S r (p, s)) 1) {p₀ : P}
    (hv : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, deriv (fun s => S r (p₀, s)) s ≠ 0)
    (h₀ : ∀ r r', ∀ s ∈ Icc (0 : ℝ) 1, ∀ s' ∈ Icc (0 : ℝ) 1,
      S r (p₀, s) = S r' (p₀, s') → r = r' ∧ (s = s' ∨ annular r = true ∧ |s - s'| = 1)) :
    ∀ᶠ p in 𝓝 p₀, ∀ r r', ∀ s ∈ Icc (0 : ℝ) 1, ∀ s' ∈ Icc (0 : ℝ) 1,
      S r (p, s) = S r' (p, s') → r = r' ∧ (s = s' ∨ annular r = true ∧ |s - s'| = 1) := by
  refine eventually_all.2 fun r => eventually_all.2 fun r' => ?_
  have key : ∀ᶠ p in 𝓝 p₀, ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, q.1 ∈ Icc (0 : ℝ) 1 →
      q.2 ∈ Icc (0 : ℝ) 1 → S r (p, q.1) = S r' (p, q.2) →
        r = r' ∧ (q.1 = q.2 ∨ annular r = true ∧ |q.1 - q.2| = 1) := by
    refine (isCompact_Icc.prod isCompact_Icc).eventually_forall_of_forall_eventually
      fun q hq => ?_
    obtain ⟨s, s'⟩ := q
    by_cases he : S r (p₀, s) = S r' (p₀, s')
    swap
    · have h1 : Continuous fun x : P × ℝ × ℝ => S r (x.1, x.2.1) :=
        (hS r).continuous.comp (continuous_fst.prodMk continuous_snd.fst)
      have h2 : Continuous fun x : P × ℝ × ℝ => S r' (x.1, x.2.2) :=
        (hS r').continuous.comp (continuous_fst.prodMk continuous_snd.snd)
      filter_upwards [(isOpen_ne_fun h1 h2).mem_nhds (show (p₀, s, s') ∈ _ by
        simpa using he)] with x hx _ _ e using absurd e hx
    obtain ⟨rfl, hss⟩ := h₀ r r' s hq.1 s' hq.2 he
    have hne : ∀ t ∈ Icc (0 : ℝ) 1, fderiv ℝ (S r) (p₀, t) (0, 1) ≠ 0 := fun t ht => by
      rw [← deriv_slice (hS r)]
      exact hv r t ht
    obtain ⟨U, hU, hUinj⟩ := exists_nhds_injOn_graphMap (hS r) (hne s hq.1)
    rcases hss with rfl | ⟨ha, h1⟩
    · have hc : ∀ᶠ x : P × ℝ × ℝ in 𝓝 (p₀, s, s), (x.1, x.2.1) ∈ U ∧ (x.1, x.2.2) ∈ U :=
        ((continuous_fst.prodMk continuous_snd.fst).continuousAt.eventually_mem hU).and
          ((continuous_fst.prodMk continuous_snd.snd).continuousAt.eventually_mem hU)
      filter_upwards [hc] with x hx _ _ e
      exact ⟨rfl, .inl (congrArg Prod.snd (hUinj hx.1 hx.2 (Prod.ext rfl e)))⟩
    · obtain ⟨k, hk, hkv⟩ : ∃ k : ℝ, s' + k = s ∧ (k = 1 ∨ k = -1) :=
        ⟨s - s', by ring, (abs_eq zero_le_one).1 h1⟩
      have hshift : ∀ p t, S r (p, t + k) = S r (p, t) := fun p t => by
        rcases hkv with rfl | rfl
        · exact (hper r ha p) t
        · simpa [← sub_eq_add_neg] using ((hper r ha p) (t + -1)).symm
      have hc : ∀ᶠ x : P × ℝ × ℝ in 𝓝 (p₀, s, s'),
          (x.1, x.2.1) ∈ U ∧ (x.1, x.2.2 + k) ∈ U :=
        ((continuous_fst.prodMk continuous_snd.fst).continuousAt.eventually_mem hU).and
          ((continuous_fst.prodMk (continuous_snd.snd.add continuous_const)).continuousAt
            |>.eventually_mem (by simpa [hk] using hU))
      filter_upwards [hc] with x hx _ _ e
      have e' := congrArg Prod.snd (hUinj hx.1 hx.2 (Prod.ext rfl (e.trans (hshift _ _).symm)))
      refine ⟨rfl, .inr ⟨ha, ?_⟩⟩
      simp only at e'
      rw [e', add_sub_cancel_left]
      rcases hkv with rfl | rfl <;> simp
  exact key.mono fun p hp s hs s' hs' => hp (s, s') ⟨hs, hs'⟩ hs hs'

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {Γ : RibbonGraphB} {col : Γ.Colouring C}

/-- **Stability of loose data.** Let loose data move smoothly with a parameter. Smooth changes
of their strands and framings, periodic on annuli, that vanish at one parameter and near the bases
of the coupons at all parameters keep the data loose near that parameter. -/
theorem eventually_isLoose {S₀ N₀ : Fin Γ.ribbons → P × ℝ → ℝ × ℝ × ℝ}
    {K : Fin Γ.coupons → P × ℝ × ℝ → ℝ × ℝ × ℝ} (hK : ∀ c, ContDiff ℝ ∞ (K c)) {p₀ : P}
    (hd : ∀ᶠ p in 𝓝 p₀, (Data.shape ⟨fun r s => S₀ r (p, s), fun r s => N₀ r (p, s),
      fun c q => K c (p, q)⟩ col).IsLoose)
    {S N : Fin Γ.ribbons → P × ℝ → ℝ × ℝ × ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hS : ∀ r, ContDiff ℝ ∞ (S r)) (hN : ∀ r, ContDiff ℝ ∞ (N r))
    (hS₀ : ∀ r s, S r (p₀, s) = S₀ r (p₀, s)) (hN₀ : ∀ r s, N r (p₀, s) = N₀ r (p₀, s))
    (hper : ∀ r, Γ.annular r = true → ∀ p,
      Function.Periodic (fun s => S r (p, s)) 1 ∧ Function.Periodic (fun s => N r (p, s)) 1)
    (hend : ∀ r, Γ.annular r = false → ∀ e p s, |s - level e| < δ →
      S r (p, s) = S₀ r (p, s) ∧ N r (p, s) = N₀ r (p, s)) :
    ∀ᶠ p in 𝓝 p₀, (Data.shape ⟨fun r s => S r (p, s), fun r s => N r (p, s),
      fun c q => K c (p, q)⟩ col).IsLoose := by
  have hd₀ := hd.self_of_nhds
  have hslice : ∀ r p, ContDiff ℝ ∞ fun s => S r (p, s) := fun r p =>
    (hS r).comp (contDiff_const.prodMk contDiff_id)
  have hS₀' : ∀ r, (fun s => S r (p₀, s)) = fun s => S₀ r (p₀, s) := fun r => funext (hS₀ r)
  -- the velocity and the framing stay independent
  have hind : ∀ᶠ p in 𝓝 p₀, ∀ r, ∀ s ∈ Icc (0 : ℝ) 1,
      LinearIndependent ℝ ![deriv (fun s => S r (p, s)) s, N r (p, s)] :=
    eventually_all.2 fun r => isCompact_Icc.eventually_forall_of_forall_eventually fun s hs => by
      have hc : Continuous fun q : P × ℝ => ![fderiv ℝ (S r) q (0, 1), N r q] := by
        refine continuous_pi fun i => ?_
        fin_cases i
        · exact ((hS r).continuous_fderiv (by simp)).clm_apply continuous_const
        · exact (hN r).continuous
      refine (hc.continuousAt.eventually_mem
        ((isOpen_setOfPred_linearIndependent (𝕜 := ℝ) (E := ℝ × ℝ × ℝ)
          (ι := Fin 2)).mem_nhds ?_)).mono fun q hq => ?_
      · change LinearIndependent ℝ _
        rw [← deriv_slice (hS r), hS₀' r, hN₀]
        exact hd₀.framing_independent r s hs
      · rwa [deriv_slice (hS r)]
  -- points meet only where they did
  have hinj := eventually_strand_injective (annular := Γ.annular) hS
    (fun r hr p => (hper r hr p).1) (p₀ := p₀)
    (fun r s hs => by rw [hS₀' r]; exact (hd₀.framing_independent r s hs).ne_zero 0)
    fun r r' s hs s' hs' e => hd₀.strand_injective r r' s hs s' hs' (by rwa [hS₀, hS₀] at e)
  -- strands meet squares only at their legs
  have hsp : ∀ᶠ p in 𝓝 p₀, ∀ r c, ∀ s ∈ Icc (0 : ℝ) 1, ∀ q ∈ unitSquare,
      S r (p, s) = K c (p, q) → ∃ e top, (r, e) ∈ Γ.legs c top ∧ s = level e ∧
        q.2 = level top := by
    refine eventually_all.2 fun r => eventually_all.2 fun c => ?_
    have key : ∀ᶠ p in 𝓝 p₀, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ unitSquare, z.1 ∈ Icc (0 : ℝ) 1 →
        z.2 ∈ unitSquare → S r (p, z.1) = K c (p, z.2) →
          ∃ e top, (r, e) ∈ Γ.legs c top ∧ z.1 = level e ∧ z.2.2 = level top := by
      have hbox := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod
        ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod (isCompact_Icc (a := (0 : ℝ)) (b := 1)))
      refine hbox.eventually_forall_of_forall_eventually fun z hz => ?_
      obtain ⟨s, q⟩ := z
      by_cases he : S₀ r (p₀, s) = K c (p₀, q)
      swap
      · have h1 : Continuous fun x : P × ℝ × ℝ × ℝ => S r (x.1, x.2.1) :=
          (hS r).continuous.comp (continuous_fst.prodMk continuous_snd.fst)
        have h2 : Continuous fun x : P × ℝ × ℝ × ℝ => K c (x.1, x.2.2) :=
          (hK c).continuous.comp (continuous_fst.prodMk continuous_snd.snd)
        filter_upwards [(isOpen_ne_fun h1 h2).mem_nhds (show (p₀, s, q) ∈ _ by
          simpa [hS₀] using he)] with x hx _ _ e using absurd e hx
      obtain ⟨e₀, top, hleg, rfl, -⟩ := hd₀.strand_plaque r c s hz.1 q hz.2 he
      have ha : Γ.annular r = false := by
        by_contra ha
        exact Γ.annular_not_leg r e₀ c top (by simpa using ha) hleg
      have hc : ∀ᶠ x : P × ℝ × ℝ × ℝ in 𝓝 (p₀, level e₀, q), |x.2.1 - level e₀| < δ :=
        (continuous_snd.fst.sub continuous_const).abs.continuousAt.eventually_mem
          (isOpen_Iio.mem_nhds (by simpa using hδ))
      filter_upwards [hc, continuous_fst.continuousAt.eventually hd] with x hx hl hxs hxq e
      exact hl.strand_plaque r c _ hxs _ hxq ((hend r ha e₀ x.1 _ hx).1.symm.trans e)
    exact key.mono fun p hp s hs q hq => hp (s, q) ⟨hs, hq⟩ hs hq
  filter_upwards [hind, hinj, hsp, hd] with p h1 h2 h3 hl
  refine
    { closed := hl.closed
      strand_contDiff := fun r => hslice r p
      framing_contDiff := fun r => (hN r).comp (contDiff_const.prodMk contDiff_id)
      plaque_contDiff := hl.plaque_contDiff
      framing_independent := h1
      plaque_immersion := hl.plaque_immersion
      annular_periodic := fun r hr => hper r hr p
      strand_injective := h2
      plaque_injective := hl.plaque_injective
      strand_plaque := h3
      legs_attached := fun c top => ?_ }
  obtain ⟨xs, l1, l2, l3⟩ := hl.legs_attached c top
  refine ⟨xs, l1, l2, List.forall₂_iff_zip.2 ⟨(List.forall₂_iff_zip.1 l3).1, fun {b x} hbx => ?_⟩⟩
  obtain ⟨g1, g2, g3⟩ := (List.forall₂_iff_zip.1 l3).2 hbx
  have ha : Γ.annular b.1 = false := by
    by_contra ha
    exact Γ.annular_not_leg b.1 b.2 c top (by simpa using ha) (List.of_mem_zip hbx).1
  have hev : (fun s => S b.1 (p, s)) =ᶠ[𝓝 (level b.2)] fun s => S₀ b.1 (p, s) := by
    filter_upwards [(continuous_id.sub continuous_const).abs.continuousAt.eventually_mem
      (isOpen_Iio.mem_nhds (show |level b.2 - level b.2| < δ by simpa using hδ))] with s hs
    exact (hend b.1 ha b.2 p s hs).1
  have e0 := hend b.1 ha b.2 p (level b.2) (by simpa using hδ)
  refine ⟨?_, ?_, ?_⟩
  · change S b.1 (p, level b.2) = _
    rw [e0.1]
    exact g1
  · change ∃ a : ℝ, ∃ w > 0, -outward b.2 • deriv (fun s => S b.1 (p, s)) (level b.2) = _
    rw [hev.deriv_eq]
    exact g2
  · change 0 < det3 _ _ (N b.1 (p, level b.2))
    rw [e0.2]
    exact g3

end LatticeConjectures.Removal
