/-
Parallels of the strands of a smooth string link, with any framing.
-/
import Canon.Lemmas.LinkHomotopy.Parallel.PushField
import Canon.Lemmas.LinkHomotopy.Plane.Meridian
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Topology.Algebra.Module.LocallyConvex
import Mathlib.Topology.Homotopy.Lifting

/-!
# Parallels of a strand

A strand of a smooth string link slides off the link to a parallel whose ends stay on an arc:
along a field that is nowhere parallel to it, and in the two faces by turning and shrinking around
the end point.  Putting turns around the end point at the start of a parallel changes its framing.

## Main definitions and results

* `LinkHomotopy.IsParallel L a j τ K`: the conditions on a parallel.
* `LinkHomotopy.exists_isParallel`: parallels exist.
* `LinkHomotopy.IsParallel.exists_turn`: turns at the start of a parallel.
-/

open Set Metric Filter
open scoped Topology unitInterval
open DiscStringLink (complement IsSmoothStringLink puncturedDisc IsArcSystem)

noncomputable section

namespace LinkHomotopy

variable {n : ℕ} {p : Fin n → ℂ} {b : ℂ} {a : Fin n → C(I, ℂ)} {L : Fin n → ℝ → ℂ × ℝ}

/-- `K` slides the `j`-th strand of `L` off the link, its ends along the arc, back to `τ`. -/
structure IsParallel (L : Fin n → ℝ → ℂ × ℝ) (a : Fin n → C(I, ℂ)) (j : Fin n) (τ : I)
    (K : C(I × I, ℂ × ℝ)) : Prop where
  start : ∀ s : I, K (0, s) = L j s
  ends : ∀ u : I, ∃ v : I, (v : ℝ) = 1 - u * (1 - τ) ∧
    K (u, 0) = (a j v, 0) ∧ K (u, 1) = (a j v, 1)
  mem : ∀ u s : I, u ≠ 0 → K (u, s) ∈ complement L

/-- A map that is constant on each segment `{0} × I` stays continuous when its second variable is
rescaled by the first. -/
theorem continuous_scaled {E : Type*} [PseudoMetricSpace E] (B : C(I × I, E)) {c : E}
    (hB : ∀ s, B (0, s) = c) {g : I × I → ℝ} (hg : Continuous g) :
    Continuous fun z : I × I => B (z.1, projIcc 0 1 zero_le_one (g z / z.1)) := by
  refine continuous_iff_continuousAt.2 fun z => ?_
  rcases eq_or_ne z.1 0 with h | h
  · refine Metric.tendsto_nhds.2 fun ε hε => ?_
    obtain ⟨δ, hδ, huc⟩ := Metric.uniformContinuous_iff.1
      (CompactSpace.uniformContinuous_of_continuous B.continuous) ε hε
    filter_upwards [(continuous_fst.tendsto z).eventually (Metric.ball_mem_nhds _ hδ)] with y hy
    show dist (B (y.1, _)) (B (z.1, _)) < ε
    rw [h, hB, ← hB (projIcc 0 1 zero_le_one (g y / y.1))]
    refine huc ?_
    rw [h] at hy
    simpa [Prod.dist_eq, hδ] using hy
  · refine B.continuous.continuousAt.comp (continuousAt_fst.prodMk ?_)
    exact continuous_projIcc.continuousAt.comp (hg.continuousAt.div
      (continuous_subtype_val.comp continuous_fst).continuousAt fun e => h (Subtype.ext e))

/-- A curve that leaves `0` at once turns and shrinks in the punctured plane to a ray. -/
theorem exists_swing (c : C(I, ℂ)) (hc0 : c 0 = 0) (hc : ∀ u, u ≠ 0 → c u ≠ 0) {d : ℂ}
    (hd : d ≠ 0) :
    ∃ B : C(I × I, ℂ), (∀ s, B (0, s) = 0) ∧ (∀ u, B (u, 0) = c u) ∧
      (∀ u : I, B (u, 1) = (u : ℝ) • d) ∧ (∀ u s, u ≠ 0 → B (u, s) ≠ 0) ∧
      ∀ z, ‖B z‖ ≤ max ‖c z.1‖ ‖d‖ := by
  let J := Ioc (0 : ℝ) 1
  have : ContractibleSpace J := (convex_Ioc _ _).contractibleSpace ⟨1, zero_lt_one, le_rfl⟩
  have : LocallyPathConnectedSpace J := (convex_Ioc (0 : ℝ) 1).locallyPathConnectedSpace
  let ι : J → I := fun x => ⟨x, x.2.1.le, x.2.2⟩
  have hι : ∀ x, ι x ≠ 0 := fun x e => x.2.1.ne' (congrArg Subtype.val e)
  have hιc : Continuous ι := continuous_subtype_val.subtype_mk _
  have hmem : ∀ x : J, ‖c (ι x)‖⁻¹ • c (ι x) ∈ Submonoid.unitSphere ℂ := fun x => by
    simp [Submonoid.unitSphere, hc _ (hι x)]
  let f : C(J, Circle) := ⟨fun x => ⟨_, hmem x⟩,
    (((continuous_norm.comp (c.continuous.comp hιc)).inv₀ fun x =>
      norm_ne_zero_iff.2 (hc _ (hι x))).smul
      (c.continuous.comp hιc)).subtype_mk _⟩
  obtain ⟨Φ, ⟨-, hΦ⟩, -⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts f
    ⟨1, zero_lt_one, le_rfl⟩ _ (Circle.exp_arg _)
  have hpolar : ∀ x : J, (‖c (ι x)‖ : ℂ) * Circle.exp (Φ x) = c (ι x) := fun x => by
    rw [show Circle.exp (Φ x) = f x from congrFun hΦ x]
    show (‖c (ι x)‖ : ℂ) * (‖c (ι x)‖⁻¹ • c (ι x)) = _
    rw [Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul,
      mul_inv_cancel₀ (norm_ne_zero_iff.2 (hc _ (hι x))), Complex.ofReal_one, one_mul]
  let θ : I → ℝ := fun u => if h : u = 0 then 0
    else Φ ⟨u, unitInterval.pos_iff_ne_zero.2 h, u.2.2⟩
  have hθc : ∀ u, u ≠ 0 → ContinuousAt θ u := fun u hu => by
    have : ContinuousOn θ {0}ᶜ := by
      rw [continuousOn_iff_continuous_domRestrict]
      exact (Φ.continuous.comp ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk
        fun x : ({0}ᶜ : Set I) => ⟨unitInterval.pos_iff_ne_zero.2 x.2, x.1.2.2⟩)).congr
          fun x => by
            simp only [Set.domRestrict_apply, θ, dif_neg (show (x : I) ≠ 0 from x.2)]; rfl
    exact this.continuousAt (isOpen_compl_singleton.mem_nhds hu)
  let ρ : I × I → ℝ := fun z => (1 - (z.2 : ℝ)) * ‖c z.1‖ + z.2 * ((z.1 : ℝ) * ‖d‖)
  have hρ : Continuous ρ := by fun_prop
  have hρ0 : ∀ z, 0 ≤ ρ z := fun z => by
    have h1 := z.2.2.1
    have h2 := z.1.2.1
    have : 0 ≤ 1 - (z.2 : ℝ) := by linarith [z.2.2.2]
    positivity
  let B₀ : I × I → ℂ := fun z =>
    (ρ z : ℂ) * Circle.exp ((1 - (z.2 : ℝ)) * θ z.1 + z.2 * d.arg)
  have hnorm : ∀ z, ‖B₀ z‖ = ρ z := fun z => by
    rw [norm_mul, Complex.norm_real, Circle.norm_coe, mul_one, Real.norm_of_nonneg (hρ0 z)]
  have h00 : ∀ s, B₀ (0, s) = 0 := fun s => by simp [B₀, ρ, hc0]
  have hB : Continuous B₀ := continuous_iff_continuousAt.2 fun z => by
    rcases eq_or_ne z.1 0 with h | h
    · rw [ContinuousAt, show B₀ z = 0 by rw [show z = (0, z.2) from Prod.ext h rfl]; exact h00 _,
        tendsto_zero_iff_norm_tendsto_zero]
      simp only [hnorm]
      simpa [show ρ z = 0 by simp [ρ, h, hc0]] using hρ.tendsto z
    · exact (Complex.continuous_ofReal.continuousAt.comp hρ.continuousAt).mul
        ((continuous_subtype_val.comp (map_continuous Circle.exp)).continuousAt.comp
          ((((by fun_prop : Continuous fun z : I × I => 1 - (z.2 : ℝ))).continuousAt.mul
            ((hθc z.1 h).comp continuousAt_fst)).add (by fun_prop)))
  refine ⟨⟨B₀, hB⟩, h00, fun u => ?_, fun u => ?_, fun u s hu => ?_, fun z => ?_⟩
  · rcases eq_or_ne u 0 with rfl | hu
    · simpa [hc0] using h00 0
    · simp only [ContinuousMap.coe_mk, B₀, ρ, θ, dif_neg hu]
      simpa using hpolar ⟨u, unitInterval.pos_iff_ne_zero.2 hu, u.2.2⟩
  · have e := Complex.norm_mul_exp_arg_mul_I d
    simp only [ContinuousMap.coe_mk, B₀, ρ]
    simp [Circle.coe_exp, Complex.real_smul, mul_assoc, e]
  · show B₀ _ ≠ 0
    rw [← norm_ne_zero_iff, hnorm]
    refine ne_of_gt ?_
    have h1 := norm_pos_iff.2 (hc u hu)
    have h2 : 0 < (u : ℝ) * ‖d‖ :=
      mul_pos (unitInterval.pos_iff_ne_zero.2 hu) (norm_pos_iff.2 hd)
    rcases eq_or_lt_of_le s.2.2 with e | e
    · simpa [ρ, e] using h2
    · exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.2 e) h1) (mul_nonneg s.2.1 h2.le)
  · show ‖B₀ z‖ ≤ _
    rw [hnorm]
    have h1 := le_max_left ‖c z.1‖ ‖d‖
    have h2 : (z.1 : ℝ) * ‖d‖ ≤ max ‖c z.1‖ ‖d‖ :=
      (mul_le_of_le_one_left (norm_nonneg _) z.1.2.2).trans (le_max_right _ _)
    calc ρ z ≤ (1 - (z.2 : ℝ)) * max ‖c z.1‖ ‖d‖ + z.2 * max ‖c z.1‖ ‖d‖ :=
          add_le_add (mul_le_mul_of_nonneg_left h1 (by linarith [z.2.2.2]))
            (mul_le_mul_of_nonneg_left h2 z.2.2.1)
      _ = _ := by ring

/-- **Every strand of a smooth string link has a parallel.** -/
theorem exists_isParallel (hL : IsSmoothStringLink p L) (ha : IsArcSystem p b a) (j : Fin n) :
    ∃ τ K, τ ≠ 1 ∧ Plane.IsMeridianAt p (a j) j τ ∧ IsParallel L a j τ K := by
  have hp : ∀ i, ‖p i‖ < 1 := fun i => (ha.2.1 i).2 ▸ ha.2.2.2.1 i 1 one_ne_zero
  obtain ⟨τ, hτ⟩ := Plane.exists_isMeridianAt ha j
  have hτ1 := hτ.ne_one ha
  obtain ⟨hτpos, hball, hsep, htail⟩ := hτ
  obtain ⟨N, hN, ⟨hN0, hN0'⟩, ⟨hN1, hN1'⟩, hpush⟩ := exists_push hL hp j
  set ρ₀ := ‖a j τ - p j‖
  have hsmall : ∀ w : ℂ, ∀ᶠ r : ℝ in 𝓝[>] 0, ‖r • w‖ ≤ ρ₀ := fun w =>
    nhdsWithin_le_nhds (((by fun_prop : Continuous fun r : ℝ => ‖r • w‖).tendsto 0).eventually
      (eventually_le_nhds (by simpa using hτpos)))
  obtain ⟨R, hR, hRsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hpush
  obtain ⟨r₀, ⟨⟨hr, hd0⟩, hd1⟩, hr0 : 0 < r₀⟩ :=
    ((((eventually_lt_nhds hR).filter_mono nhdsWithin_le_nhds).and (hsmall (N 0).1)).and
      (hsmall (N 1).1) |>.and self_mem_nhdsWithin).exists
  have hpush' : ∀ u : I, u ≠ 0 → ∀ s ∈ Icc (0 : ℝ) 1,
      L j s + ((u : ℝ) * r₀) • N s ∈ complement L := fun u hu =>
    hRsub ⟨mul_pos (unitInterval.pos_iff_ne_zero.2 hu) hr0,
        lt_of_le_of_lt (mul_le_of_le_one_left hr0.le u.2.2) hr⟩
  -- the arc seen from its end
  let v : C(I, I) := ⟨fun u => ⟨1 - (u : ℝ) * (1 - τ),
    by nlinarith [u.2.1, u.2.2, τ.2.1, τ.2.2], by nlinarith [u.2.1, u.2.2, τ.2.1, τ.2.2]⟩,
    by fun_prop⟩
  have hvτ : ∀ u, τ ≤ v u := fun u => Subtype.coe_le_coe.1
    (show (τ : ℝ) ≤ 1 - (u : ℝ) * (1 - τ) by nlinarith [u.2.1, u.2.2, τ.2.1, τ.2.2])
  have hv1 : ∀ u, u ≠ 0 → v u ≠ 1 := fun u hu e => by
    have e' : 1 - (u : ℝ) * (1 - τ) = 1 := congrArg Subtype.val e
    rcases mul_eq_zero.1 (show (u : ℝ) * (1 - τ) = 0 by linarith) with h | h
    · exact hu (Subtype.ext h)
    · exact hτ1 (Subtype.ext (show (τ : ℝ) = 1 by linarith))
  let c : C(I, ℂ) := ⟨fun u => a j (v u) - p j, by fun_prop⟩
  have hcb : ∀ u, ‖c u‖ ≤ ρ₀ := fun u => by
    have := htail _ (hvτ u)
    rwa [mem_closedBall, Complex.dist_eq] at this
  have hc0 : c 0 = 0 := by
    show a j (v 0) - p j = 0
    rw [show v 0 = 1 from Subtype.ext (by simp [v]), (ha.2.1 j).2, sub_self]
  have hc : ∀ u, u ≠ 0 → c u ≠ 0 := fun u hu e =>
    hv1 u hu (ha.2.2.1 j ((sub_eq_zero.1 e).trans (ha.2.1 j).2.symm))
  obtain ⟨B₀, hB00, hB0c, hB0d, hB0ne, hB0n⟩ :=
    exists_swing c hc0 hc (smul_ne_zero hr0.ne' hN0')
  obtain ⟨B₁, hB10, hB1c, hB1d, hB1ne, hB1n⟩ :=
    exists_swing c hc0 hc (smul_ne_zero hr0.ne' hN1')
  have hdisc : ∀ z : ℂ, z ≠ 0 → ‖z‖ ≤ ρ₀ → p j + z ∈ puncturedDisc p := fun z hz hn => by
    have hzb : p j + z ∈ closedBall (p j) ρ₀ := by simpa [mem_closedBall, Complex.dist_eq] using hn
    refine ⟨hball hzb, fun ⟨i, hi⟩ => ?_⟩
    rcases eq_or_ne i j with rfl | hij
    · exact hz (add_eq_left.1 hi.symm)
    · exact hsep i hij (hi ▸ hzb)
  have hLc : Continuous fun s : I => L j s :=
    (hL.1 j).continuousOn.comp_continuous continuous_subtype_val fun s => s.2
  let ψ : I × I → I := fun z =>
    projIcc 0 1 zero_le_one (((z.2 : ℝ) - z.1 / 4) / (1 - z.1 / 2))
  have hψ : Continuous ψ := continuous_projIcc.comp <| (by fun_prop : Continuous fun z : I × I =>
    (z.2 : ℝ) - z.1 / 4).div (by fun_prop) fun z => by linarith [z.1.2.2]
  let α : I × I → I := fun z => projIcc 0 1 zero_le_one (4 * (z.2 : ℝ) / z.1)
  let β : I × I → I := fun z => projIcc 0 1 zero_le_one (4 * (1 - (z.2 : ℝ)) / z.1)
  let F : I × I → ℂ × ℝ := fun z => L j (ψ z) + ((z.1 : ℝ) * r₀) • N (ψ z) +
    (B₀ (z.1, α z) - ((z.1 : ℝ) * r₀) • (N 0).1 + (B₁ (z.1, β z) - ((z.1 : ℝ) * r₀) • (N 1).1), 0)
  have hF : Continuous F := by
    refine ((hLc.comp hψ).add ((by fun_prop : Continuous fun z : I × I => (z.1 : ℝ) * r₀).smul
      (hN.comp (continuous_subtype_val.comp hψ)))).add (Continuous.prodMk ?_ continuous_const)
    exact ((continuous_scaled B₀ hB00 (by fun_prop)).sub (by fun_prop)).add
      ((continuous_scaled B₁ hB10 (by fun_prop)).sub (by fun_prop))
  have hone : ∀ {x : ℝ}, 1 ≤ x → projIcc (0 : ℝ) 1 zero_le_one x = 1 := fun h =>
    projIcc_of_right_le _ h
  have hzero : ∀ {x : ℝ}, x ≤ 0 → projIcc (0 : ℝ) 1 zero_le_one x = 0 := fun h =>
    projIcc_of_le_left _ h
  have hbot : ∀ u s : I, u ≠ 0 → (s : ℝ) ≤ u / 4 → F (u, s) = (p j + B₀ (u, α (u, s)), 0) := by
    intro u s hu hs
    have hupos : (0 : ℝ) < u := unitInterval.pos_iff_ne_zero.2 hu
    have e1 : ψ (u, s) = 0 := hzero (div_nonpos_of_nonpos_of_nonneg (by linarith)
      (by linarith [u.2.2]))
    have e2 : β (u, s) = 1 := hone ((one_le_div hupos).2 (by linarith [u.2.2]))
    simp only [F, e1, e2, hB1d, mul_smul, sub_self, add_zero]
    rw [show ((0 : I) : ℝ) = 0 from rfl, (hL.2.2.1 j).1]
    refine Prod.ext ?_ ?_
    · simp
    · simp [hN0]
  have htop : ∀ u s : I, u ≠ 0 → 1 - (u : ℝ) / 4 ≤ s → F (u, s) = (p j + B₁ (u, β (u, s)), 1) := by
    intro u s hu hs
    have hupos : (0 : ℝ) < u := unitInterval.pos_iff_ne_zero.2 hu
    have e1 : ψ (u, s) = 1 := hone ((one_le_div (by linarith [u.2.2])).2 (by linarith))
    have e2 : α (u, s) = 1 := hone ((one_le_div hupos).2 (by linarith [u.2.2]))
    simp only [F, e1, e2, hB0d, mul_smul, sub_self, zero_add]
    rw [show ((1 : I) : ℝ) = 1 from rfl, (hL.2.2.1 j).2]
    refine Prod.ext ?_ ?_
    · simp
    · simp [hN1]
  refine ⟨τ, ⟨F, hF⟩, hτ1, ⟨hτpos, hball, hsep, htail⟩, ⟨fun s => ?_, fun u => ⟨v u, rfl, ?_⟩,
    fun u s hu => ?_⟩⟩
  · have : ψ (0, s) = s := by simp [ψ]
    show F (0, s) = _
    simp [F, this, hB00, hB10]
  · rcases eq_or_ne u 0 with rfl | hu
    · have hv : v 0 = 1 := Subtype.ext (by simp [v])
      have h1 : ψ (0, 0) = 0 := by simp [ψ]
      have h2 : ψ (0, 1) = 1 := by simp [ψ]
      constructor <;> show F _ = _ <;>
        simp [F, h1, h2, hB00, hB10, hv, (ha.2.1 j).2, (hL.2.2.1 j).1, (hL.2.2.1 j).2]
    · have hupos : (0 : ℝ) < u := unitInterval.pos_iff_ne_zero.2 hu
      constructor
      · show F (u, 0) = _
        rw [hbot u 0 hu (by simp only [Icc.coe_zero]; linarith),
          show α (u, 0) = 0 from hzero (by simp), hB0c]
        exact Prod.ext (add_sub_cancel (p j) (a j (v u))) rfl
      · show F (u, 1) = _
        rw [htop u 1 hu (by simp only [Icc.coe_one]; linarith),
          show β (u, 1) = 0 from hzero (by simp), hB1c]
        exact Prod.ext (add_sub_cancel (p j) (a j (v u))) rfl
  · have hface : ∀ (z : ℂ) (h : ℝ), h = 0 ∨ h = 1 → z ∈ puncturedDisc p →
        (z, h) ∈ complement L := by
      refine fun z h hh hz => ⟨⟨hz.1, by rcases hh with rfl | rfl <;> norm_num⟩, fun hmem => ?_⟩
      obtain ⟨i, s', hs', e⟩ := mem_iUnion.1 hmem
      rcases eq_or_lt_of_le hs'.1 with rfl | h0
      · exact hz.2 ⟨i, by rw [(hL.2.2.1 i).1] at e; exact congrArg Prod.fst e⟩
      rcases eq_or_lt_of_le hs'.2 with rfl | h1
      · exact hz.2 ⟨i, by rw [(hL.2.2.1 i).2] at e; exact congrArg Prod.fst e⟩
      have := (hL.2.2.2.1 i s' ⟨h0, h1⟩).2
      rw [e] at this
      rcases hh with rfl | rfl
      · exact lt_irrefl _ this.1
      · exact lt_irrefl _ this.2
    show F (u, s) ∈ _
    by_cases h1 : (s : ℝ) ≤ u / 4
    · rw [hbot u s hu h1]
      exact hface _ _ (Or.inl rfl) (hdisc _ (hB0ne _ _ hu) ((hB0n _).trans
        (max_le (hcb u) hd0)))
    by_cases h2 : 1 - (u : ℝ) / 4 ≤ s
    · rw [htop u s hu h2]
      exact hface _ _ (Or.inr rfl) (hdisc _ (hB1ne _ _ hu) ((hB1n _).trans
        (max_le (hcb u) hd1)))
    · have hupos : (0 : ℝ) < u := unitInterval.pos_iff_ne_zero.2 hu
      rw [not_le] at h1 h2
      have e1 : α (u, s) = 1 := hone ((one_le_div hupos).2 (by linarith))
      have e2 : β (u, s) = 1 := hone ((one_le_div hupos).2 (by linarith))
      simpa [F, e1, e2, hB0d, hB1d, mul_smul, Prod.mk_zero_zero] using hpush' u hu _ (ψ (u, s)).2

/-- **Turns at the start of a parallel**: a parallel whose last position begins with a whole
number of turns around the end point and then runs along the given one. -/
theorem IsParallel.exists_turn {j : Fin n} {τ : I} {K : C(I × I, ℂ × ℝ)}
    (hL : IsSmoothStringLink p L)
    (ha : IsArcSystem p b a) (hτ : Plane.IsMeridianAt p (a j) j τ) (hK : IsParallel L a j τ K)
    (k : ℤ) :
    ∃ K' : C(I × I, ℂ × ℝ), IsParallel L a j τ K' ∧
      (∀ s : I, (s : ℝ) ≤ 1 / 2 →
        K' (1, s) = (p j + (a j τ - p j) * Circle.exp (2 * Real.pi * k * (2 * s)), 0)) ∧
      ∀ s : I, 1 / 2 ≤ (s : ℝ) → K' (1, s) = K (1, projIcc 0 1 zero_le_one (2 * (s : ℝ) - 1)) := by
  have hτ1 := hτ.ne_one ha
  choose v hv hv0 hv1 using hK.ends
  let w : C(I, ℂ) := ⟨fun u => (K (u, 0)).1 - p j, by fun_prop⟩
  have hw0 : w 0 = 0 := by
    show (K (0, 0)).1 - p j = 0
    rw [hK.start]; simp [(hL.2.2.1 j).1]
  let B : C(I × I, ℂ) := ⟨fun z => w z.1 * ((Circle.exp (2 * Real.pi * k * (z.2 : ℝ)) : ℂ) - 1),
    by fun_prop⟩
  have hexp : (Circle.exp (2 * Real.pi * k) : ℂ) = 1 := by
    rw [show 2 * Real.pi * (k : ℝ) = k * (2 * Real.pi) by ring, Circle.exp_int_mul_two_pi]
    rfl
  let ψ : I × I → I := fun z =>
    projIcc 0 1 zero_le_one (((z.2 : ℝ) - z.1 / 2) / (1 - z.1 / 2))
  have hψ : Continuous ψ := continuous_projIcc.comp <| (by fun_prop : Continuous fun z : I × I =>
    (z.2 : ℝ) - z.1 / 2).div (by fun_prop) fun z => by linarith [z.1.2.2]
  let α : I × I → I := fun z => projIcc 0 1 zero_le_one (2 * (z.2 : ℝ) / z.1)
  let F : I × I → ℂ × ℝ := fun z => K (z.1, ψ z) + (B (z.1, α z), 0)
  have hF : Continuous F := (K.continuous.comp (continuous_fst.prodMk hψ)).add
    ((continuous_scaled B (c := 0) (fun s => by simp [B, hw0]) (by fun_prop)).prodMk
      continuous_const)
  have hbot : ∀ u s : I, (s : ℝ) ≤ u / 2 →
      F (u, s) = (p j + w u * Circle.exp (2 * Real.pi * k * (α (u, s) : ℝ)), 0) := by
    intro u s hs
    have e : ψ (u, s) = 0 := projIcc_of_le_left _
      (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith [u.2.2]))
    simp only [F, e]
    refine Prod.ext ?_ ?_
    · simp [B, w]; ring
    · simp [hv0 u]
  have hrest : ∀ u s : I, (u : ℝ) / 2 ≤ s → (s : ℝ) ≠ 0 ∨ u ≠ 0 → F (u, s) = K (u, ψ (u, s)) := by
    intro u s hs hne
    rcases eq_or_ne u 0 with rfl | hu
    · simp [F, B, hw0]
    have e : α (u, s) = 1 := projIcc_of_right_le _
      ((one_le_div (unitInterval.pos_iff_ne_zero.2 hu)).2 (by linarith))
    simp only [F, e, B, ContinuousMap.coe_mk, Icc.coe_one, mul_one, hexp, sub_self, mul_zero,
      Prod.mk_zero_zero, add_zero]
  refine ⟨⟨F, hF⟩, ⟨fun s => ?_, fun u => ⟨v u, hv u, ?_, ?_⟩, fun u s hu => ?_⟩,
    fun s hs => ?_, fun s hs => ?_⟩
  · show F (0, s) = _
    have e : ψ (0, s) = s := by simp [ψ]
    simp [F, e, B, hw0, hK.start]
  · show F (u, 0) = _
    rw [hbot u 0 (by simp only [Icc.coe_zero]; linarith [u.2.1]),
      show α (u, 0) = 0 from projIcc_of_le_left _ (by simp)]
    simp [w, hv0 u]
  · show F (u, 1) = _
    have e : ψ (u, 1) = 1 := projIcc_of_right_le _
      ((one_le_div (by linarith [u.2.2])).2 (by norm_num))
    rw [hrest u 1 (by simp; linarith [u.2.2]) (Or.inl one_ne_zero), e, hv1]
  · show F (u, s) ∈ _
    rcases le_total (s : ℝ) (u / 2) with h | h
    · rw [hbot u s h]
      obtain ⟨hpos, hball, hsep, htail⟩ := hτ
      have hvτ : τ ≤ v u := Subtype.coe_le_coe.1
        (show (τ : ℝ) ≤ v u by rw [hv]; nlinarith [u.2.1, u.2.2, τ.2.1, τ.2.2])
      have hwv : w u = a j (v u) - p j := by simp [w, hv0 u]
      have hne : w u ≠ 0 := fun e => by
        rw [hwv, sub_eq_zero] at e
        have e1 : v u = 1 := ha.2.2.1 j (e.trans (ha.2.1 j).2.symm)
        have e2 := hv u
        rw [e1] at e2
        rcases mul_eq_zero.1 (show (u : ℝ) * (1 - τ) = 0 by simp at e2; linarith) with h' | h'
        · exact hu (Subtype.ext h')
        · exact hτ1 (Subtype.ext (show (τ : ℝ) = 1 by linarith))
      have hzb : p j + w u * Circle.exp (2 * Real.pi * k * (α (u, s) : ℝ)) ∈
          closedBall (p j) ‖a j τ - p j‖ := by
        have := htail _ hvτ
        rw [mem_closedBall, Complex.dist_eq] at this ⊢
        rw [add_sub_cancel_left, norm_mul, Circle.norm_coe, mul_one, hwv]
        exact this
      refine ⟨⟨hball hzb, by norm_num⟩, fun hmem => ?_⟩
      obtain ⟨i, s', hs', e⟩ := mem_iUnion.1 hmem
      have hi : p i = p j + w u * Circle.exp (2 * Real.pi * k * (α (u, s) : ℝ)) := by
        rcases eq_or_lt_of_le hs'.1 with rfl | h0
        · rw [(hL.2.2.1 i).1] at e; exact congrArg Prod.fst e
        rcases eq_or_lt_of_le hs'.2 with rfl | h1
        · rw [(hL.2.2.1 i).2] at e; simpa using congrArg Prod.snd e
        have := (hL.2.2.2.1 i s' ⟨h0, h1⟩).2
        rw [e] at this
        exact absurd this.1 (lt_irrefl _)
      rcases eq_or_ne i j with rfl | hij
      · exact mul_ne_zero hne (Circle.coe_ne_zero _) (add_eq_left.1 hi.symm)
      · exact hsep i hij (hi ▸ hzb)
    · rw [hrest u s h (Or.inr hu)]
      exact hK.mem _ _ hu
  · show F (1, s) = _
    rw [hbot 1 s (by simpa using hs)]
    have e : ((α (1, s) : I) : ℝ) = 2 * s := by
      simp only [α]
      rw [projIcc_of_mem _ ⟨by simp [s.2.1], by simp; linarith⟩]
      simp
    have hw1 : w 1 = a j τ - p j := by
      have : v 1 = τ := Subtype.ext (by simpa using hv 1)
      simp [w, hv0 1, this]
    rw [e, hw1]
  · show F (1, s) = _
    rw [hrest 1 s (by simpa using hs) (Or.inr one_ne_zero)]
    refine congrArg (fun x => K ((1 : I), projIcc 0 1 zero_le_one x)) ?_
    simp
    ring

end LinkHomotopy

end
