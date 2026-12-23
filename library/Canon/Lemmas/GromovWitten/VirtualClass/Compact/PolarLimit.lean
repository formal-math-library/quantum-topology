/-
Limits of functions with simple poles at marks and bounded branch values.
-/
import Canon.Lemmas.GromovWitten.BranchMap.Continuity
import Canon.Lemmas.GromovWitten.LocalDegree.CurvePoles
import Canon.Lemmas.GromovWitten.LocalDegree.FibreDerivative

/-!
# Limits of functions with bounded branch values

Let model curves `D(w)` tend to `D(w₀)`, and let functions on them have simple poles at some of the
marks, bounded branch values and two fixed different values at two other marks.  Then they converge,
along every ultrafilter, to a function on `D(w₀)` with at most simple poles at the same marks: their
residues neither tend to zero, as there are two values, nor to infinity, as else multiples of the
functions would have a limit with poles all of whose branch values are zero.

## Main results

* `GromovWitten.HasMarkPoles.norm_branchDivisor_le`: the branch values.
* `GromovWitten.exists_limit_of_norm_le`: the limit.
-/

open Set Metric Filter Topology Function Polynomial
open StableMappingClass.Moduli StableMappingClass.Moduli.CoverDiscs StableMappingClass.Recon
open scoped Manifold ContDiff

noncomputable section

namespace GromovWitten

variable {g n : ℕ}

/-- **The branch values** of a function with simple poles are its values at special points and at
points where it is ramified or constant. -/
theorem HasMarkPoles.norm_branchDivisor_le {C : StableNodalCurve g n} {u : Fin n → ℂ}
    {f : C.carrier → ℂ} (hf : HasMarkPoles C (fun _ => 1) u f) {R : ℝ}
    (hR : ∀ x, (∀ i, u i ≠ 0 → C.mark i ≠ x) →
      x ∈ finiteSpecial C u ∨ RiemannSurface.order (fun y => f y - f x) x ≠ 1 → ‖f x‖ ≤ R) :
    ∀ b ∈ branchDivisor C (fun _ => X) u f, ‖b‖ ≤ R := by
  classical
  have := C.compactSpace
  have : LocallyConnectedSpace C.carrier := ChartedSpace.locallyConnectedSpace ℂ C.carrier
  let := Fintype.ofFinite (ConnectedComponents C.carrier)
  have hpole : ∀ x, ¬ RiemannSurface.order f x < 0 → ∀ i, u i ≠ 0 → C.mark i ≠ x := by
    rintro x hx i hi rfl
    exact hx (hf.order_neg _ (mem_poles.2 ⟨i, hi, rfl⟩))
  have hspecial : ∀ x ∈ finiteSpecial C u, ‖f x‖ ≤ R := fun x hx => hR x (fun i hi he =>
    disjoint_left.1 disjoint_finiteSpecial_poles hx (Finset.mem_coe.2 (mem_poles.2 ⟨i, hi, he⟩)))
      (Or.inl hx)
  intro b hb
  rw [branchDivisor_eq, Multiset.mem_add, Multiset.mem_sum, Multiset.mem_sum] at hb
  obtain ⟨K, -, hb⟩ | ⟨i, hi, hb⟩ := hb
  · set x₀ := componentPoint K
    by_cases h : RiemannSurface.order (fun y => f y - f x₀) x₀ = ⊤
    · rw [componentBranch, if_pos h] at hb
      rw [Multiset.eq_of_mem_replicate hb]
      exact hR x₀ (hpole x₀ fun hneg => hneg.ne_top (order_sub_apply_of_neg hneg ▸ h))
        (Or.inr (h ▸ WithTop.top_ne_one))
    · have hfin := hf.finite_branchWeight h
      rw [componentBranch, if_neg h, finsum_mem_eq_sum_of_inter_support_eq (t := hfin.toFinset),
        Multiset.mem_sum] at hb
      · obtain ⟨y, hy, hb⟩ := hb
        rw [Multiset.eq_of_mem_replicate hb]
        by_cases hs : y ∈ finiteSpecial C u
        · exact hspecial y hs
        have hr : ramification f y ≠ 0 := by
          simpa [branchWeight, hs] using (hfin.mem_toFinset.1 hy).2
        refine hR y (hpole y fun hneg => hr (ramification_eq_zero hneg)) (Or.inr fun h1 => hr ?_)
        rw [ramification, h1]
        rfl
      · ext z
        simp only [mem_inter_iff, Function.mem_support, Finset.mem_coe, hfin.mem_toFinset,
          mem_ofPred_eq]
        exact ⟨fun hz => ⟨⟨hz.1, fun h0 => hz.2 (by simp [h0])⟩, hz.2⟩, fun hz => ⟨hz.1.1, hz.2⟩⟩
  · obtain rfl : b = f (C.mark i) := by simpa using hb
    exact hspecial _ (Or.inr ⟨i, (Finset.mem_filter.1 hi).2, rfl⟩)

variable {C : StableNodalCurve g n} {F : CoverDiscs C}

section Coordinate

variable {w : Param F.crit C.nodes n} {hw : ‖w‖ < 1 / 8}

/-- The coordinate of the disc of a mark, with the mark in the middle. -/
theorem taylorCoord_markCoord (hw : ‖w‖ < 1 / 8) (i : Fin n) :
    (∀ᶠ P in 𝓝 (F.markPoint w hw i), MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ)
      (fun P => taylorCoord 1 1 (w.2.2 i) (markCoord F w hw i P)) P) ∧
    taylorCoord 1 1 (w.2.2 i) (markCoord F w hw i (F.markPoint w hw i)) = 0 ∧
    curveDeriv (fun P => taylorCoord 1 1 (w.2.2 i) (markCoord F w hw i P)) (F.markPoint w hw i) 1 ≠
      0 := by
  have hx : ‖w.2.2 i‖ < 2 := (Param.norm_mark_lt hw i).trans (by norm_num)
  have hz : ∀ v : ℂ, ‖v‖ ≤ 2 → MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ)
      (fun P => taylorCoord 1 1 (w.2.2 i) (markCoord F w hw i P)) (discPoint F w hw i v) :=
    fun v hv => (mdifferentiableAt_iff_differentiableAt.2
      (differentiable_taylorCoord 1 1 (w.2.2 i)).differentiableAt).comp _
        (mdifferentiableAt_markCoord hw hv)
  rw [← discPoint_mark hw]
  refine ⟨?_, by simp [markCoord_discPoint hw hx.le, taylorCoord], fun h0 => ?_⟩
  · filter_upwards [eventually_discPoint hw hx (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hx))]
      with P hP
    obtain ⟨v, hv, rfl⟩ := hP
    exact hz v (mem_ball_zero_iff.1 hv).le
  · have h2 := curveDeriv_comp_at (hz _ hx.le) (mdifferentiableAt_discPoint hw hx) 1
    have h3 : (fun P => taylorCoord 1 1 (w.2.2 i) (markCoord F w hw i P)) ∘ discPoint F w hw i
        =ᶠ[𝓝 (w.2.2 i)] fun ζ => ζ - w.2.2 i := by
      filter_upwards [continuous_norm.continuousAt.eventually_lt continuousAt_const hx] with ζ hζ
      simp [markCoord_discPoint hw hζ.le, taylorCoord]
    have h4 : curveDeriv ((fun P => taylorCoord 1 1 (w.2.2 i) (markCoord F w hw i P)) ∘
        discPoint F w hw i) (w.2.2 i) 1 = 1 := by
      rw [curveDeriv, h3.mfderiv_eq, mfderiv_eq_fderiv]
      refine fderiv_apply_one_eq_deriv.trans ?_
      simp
    rw [h4, ← mul_one (curveDeriv (discPoint F w hw i) (w.2.2 i) 1), ← smul_eq_mul, map_smul, h0,
      smul_zero] at h2
    exact one_ne_zero h2

variable {hN : ∃ f P r, F.Normalises f P r}

/-- **Simple polar parts.**  The values at the poles are changed. -/
theorem HasMarkPoles.exists_simple_polarPart {v : Fin n → ℂ} {f : F.Carrier w hw → ℂ}
    (h : HasMarkPoles (F.curve w hN hw) (fun _ => 1) v f) :
    ∃ (s : Fin n → ℂ) (f' : F.Carrier w hw → ℂ), (∀ i, s i = 0 ↔ v i = 0) ∧
      (∀ P, (∀ i, v i ≠ 0 → F.markPoint w hw i ≠ P) → f' P = f P) ∧
        IsPolarFunction (F.curve w hN hw) (fun i P =>
          polarPart X (s i) (taylorCoord 1 1 (w.2.2 i)) (markCoord F w hw i P)) f' := by
  have hz := taylorCoord_markCoord (F := F) hw
  obtain ⟨p, f', hp, hoff, hpol⟩ := h.exists_isPolarFunction (fun i => (hz i).1)
    (fun i => (hz i).2.1) fun i => (hz i).2.2
  have hpol' : IsPolarFunction (F.curve w hN hw) (fun i =>
      polarPart X (p i 0) fun P => taylorCoord 1 1 (w.2.2 i) (markCoord F w hw i P)) f' := by
    refine (congrArg (IsPolarFunction _ · _) ?_).mp hpol
    funext i P
    simp [principalParts, polarPart, div_eq_mul_inv]
  refine ⟨fun i => p i 0, f', fun i => ⟨fun hi => ?_, fun hi => congrFun (hp i hi) 0⟩, hoff, hpol'⟩
  by_contra hv
  have := F.riemannSurface_carrier w hw
  set φ := chartAt ℂ ((F.curve w hN hw).mark i)
  have hne := eventually_ne_mark_and_ne_node (F.curve w hN hw) ((F.curve w hN hw).mark i)
  have ha : AnalyticAt ℂ (f' ∘ φ.symm) (φ ((F.curve w hN hw).mark i)) := by
    refine analyticAt_chart (mem_chart_source ℂ _) ?_
    filter_upwards [eventually_nhdsWithin_iff.1 hne] with y hy
    by_cases he : y = (F.curve w hN hw).mark i
    · subst he
      exact (hpol'.sub i).congr_of_eventuallyEq (Eventually.of_forall fun y => by
        simp only at hi
        simp [polarPart, hi])
    · exact hpol'.mdifferentiableAt y (hy he).1
  have h1 : RiemannSurface.order f' ((F.curve w hN hw).mark i) =
      RiemannSurface.order f ((F.curve w hN hw).mark i) := by
    refine meromorphicOrderAt_congr ?_
    filter_upwards [(tendsto_chartAt_symm_punctured _).eventually hne] with ζ hζ
    exact hoff _ fun j _ => hζ.1 j
  have h2 : (0 : WithTop ℤ) ≤ RiemannSurface.order f' ((F.curve w hN hw).mark i) :=
    ha.meromorphicOrderAt_nonneg
  exact absurd (h2.trans_eq (h1.trans (h.order_mark i hv))) (by decide)

/-- A function with simple polar parts has simple poles. -/
theorem hasMarkPoles_of_simple_polarPart {s : Fin n → ℂ} {f : F.Carrier w hw → ℂ}
    (h : IsPolarFunction (F.curve w hN hw) (fun i P =>
      polarPart X (s i) (taylorCoord 1 1 (w.2.2 i)) (markCoord F w hw i P)) f) :
    HasMarkPoles (F.curve w hN hw) (fun _ => 1) s f := by
  have hz := taylorCoord_markCoord (F := F) hw
  have h1 := IsPolarFunction.hasMarkPoles (C := F.curve w hN hw) (Q := fun _ => X) (u := s)
    (z := fun i P => taylorCoord 1 1 (w.2.2 i) (markCoord F w hw i P)) h
    (fun _ => ⟨monic_X, by simp⟩) (order_coordinate (C := F.curve w hN hw) (fun i => (hz i).1)
      (fun i => (hz i).2.1) fun i => (hz i).2.2)
  simpa only [natDegree_X] using h1

end Coordinate

variable {α : Type*} {U : Ultrafilter α} {w : α → Param F.crit C.nodes n} {hw : ∀ a, ‖w a‖ < 1 / 8}
  {w₀ : Param F.crit C.nodes n} {hN : ∃ f P r, F.Normalises f P r}

/-- **Functions with bounded branch values converge**, if they have simple poles at some of the
marks and two different values at others. -/
theorem exists_limit_of_norm_le (hlim : Tendsto w U (𝓝 w₀)) (hw₀ : ‖w₀‖ < 1 / 8) {v : Fin n → ℂ}
    {k : Fin n} (hk : v k ≠ 0) {Φ : ∀ a, F.Carrier (w a) (hw a) → ℂ}
    (hΦ : ∀ᶠ a in U, HasMarkPoles (F.curve (w a) hN (hw a)) (fun _ => 1) v (Φ a)) {R : ℝ}
    (hR : ∀ᶠ a in U, ∀ P, (∀ i, v i ≠ 0 → F.markPoint (w a) (hw a) i ≠ P) →
      P ∈ finiteSpecial (F.curve (w a) hN (hw a)) v ∨ RiemannSurface.order
        (X := (F.curve (w a) hN (hw a)).carrier) (fun Q => Φ a Q - Φ a P) P ≠ 1 → ‖Φ a P‖ ≤ R)
    {i j : Fin n} (hi : v i = 0) (hj : v j = 0) {c c' : ℂ} (hc : c ≠ c')
    (hci : ∀ᶠ a in U, Φ a (F.markPoint (w a) (hw a) i) = c)
    (hcj : ∀ᶠ a in U, Φ a (F.markPoint (w a) (hw a) j) = c') :
    ∃ (s : Fin n → ℂ) (Φ₀ : F.Carrier w₀ hw₀ → ℂ),
      HasMarkPoles (F.curve w₀ hN hw₀) (fun _ => 1) s Φ₀ ∧ (∀ i, v i = 0 → s i = 0) ∧
      (∀ x : F.core, (∀ i, markCore F w₀ hw₀ i ≠ x) →
        Tendsto (fun a => Φ a (F.ofCore (w a) (hw a) x)) U (𝓝 (Φ₀ (F.ofCore w₀ hw₀ x)))) ∧
      ∀ i, v i = 0 → Tendsto (fun a => Φ a (F.markPoint (w a) (hw a) i)) U
        (𝓝 (Φ₀ (F.markPoint w₀ hw₀ i))) := by
  classical
  -- the polar parts
  have hex : ∀ a, ∃ (s : Fin n → ℂ) (f' : F.Carrier (w a) (hw a) → ℂ),
      HasMarkPoles (F.curve (w a) hN (hw a)) (fun _ => 1) v (Φ a) → (∀ i, s i = 0 ↔ v i = 0) ∧
        (∀ P, (∀ i, v i ≠ 0 → F.markPoint (w a) (hw a) i ≠ P) → f' P = Φ a P) ∧
          IsPolarFunction (F.curve (w a) hN (hw a)) (fun i P => polarPart X (s i)
            (taylorCoord 1 1 ((w a).2.2 i)) (markCoord F (w a) (hw a) i P)) f' := fun a => by
    by_cases h : HasMarkPoles (F.curve (w a) hN (hw a)) (fun _ => 1) v (Φ a)
    · obtain ⟨s, f', h'⟩ := h.exists_simple_polarPart
      exact ⟨s, f', fun _ => h'⟩
    · exact ⟨0, 0, fun h' => absurd h' h⟩
  choose s Φ' hs using hex
  have hs := hΦ.mono fun a ha => hs a ha
  -- multiples with bounded polar parts
  set N : α → ℝ := fun a => ∑ i, ‖s a i‖ with hNdef
  have hN0 : ∀ᶠ a in U, 0 < N a := hs.mono fun a ha => Finset.sum_pos'
    (fun _ _ => norm_nonneg _) ⟨k, Finset.mem_univ k, norm_pos_iff.2 ((ha.1 k).not.2 hk)⟩
  set κ : α → ℂ := fun a => (N a : ℂ)⁻¹ with hκ
  have hκ0 : ∀ᶠ a in U, κ a ≠ 0 := hN0.mono fun a ha =>
    inv_ne_zero (Complex.ofReal_ne_zero.2 ha.ne')
  set t : α → Fin n → ℂ := fun a i => κ a * s a i with ht
  have ht1 : ∀ᶠ a in U, ∑ i, ‖t a i‖ = 1 := hN0.mono fun a ha => by
    simp only [ht, hκ, norm_mul, norm_inv, Complex.norm_of_nonneg ha.le, ← Finset.mul_sum]
    exact inv_mul_cancel₀ ha.ne'
  obtain ⟨t₀, ht₀⟩ : ∃ t₀, Tendsto t U (𝓝 t₀) := by
    obtain ⟨t₀, -, h⟩ := (isCompact_closedBall (0 : Fin n → ℂ) 1).ultrafilter_le_nhds (U.map t) (by
      refine le_principal_iff.2 (mem_map.2 (ht1.mono fun a ha => ?_))
      refine mem_closedBall_zero_iff.2 ((pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => ?_)
      rw [← ha]
      exact Finset.single_le_sum (f := fun i => ‖t a i‖) (fun _ _ => norm_nonneg _)
        (Finset.mem_univ i))
    exact ⟨t₀, h⟩
  have ht₀' := fun i => ((continuous_apply i).tendsto t₀).comp ht₀
  have hsum : ∑ i, ‖t₀ i‖ = 1 := tendsto_nhds_unique
    (tendsto_finsetSum _ fun i _ => (ht₀' i).norm) (tendsto_const_nhds.congr' (ht1.mono fun a ha =>
      ha.symm))
  obtain ⟨ρ, h⟩ := exists_polarPartsTendsto (F := F) hlim (N := 1) one_pos (m := 1)
    (Q := fun _ _ => X) (Q₀ := fun _ => X) (fun _ _ => natDegree_X.le) (fun _ => natDegree_X.le)
    (fun _ _ => tendsto_const_nhds) ht₀' (c := fun _ _ => 1) (c₀ := fun _ => 1)
    (fun _ _ => tendsto_const_nhds) fun _ => one_ne_zero
  -- their limit, up to constants
  set y := F.collarPoint (.inl ⟨0, F.crit_pos⟩)
  have hy : ∀ i, markCore F w₀ hw₀ i ≠ y := fun i h =>
    symm_notMem_cut ((Param.norm_mark_lt hw₀ i).le.trans (by norm_num)) _
      ⟨3 / 2, by rw [mem_closedBall_zero_iff]; norm_num, (congrArg Subtype.val h).symm⟩
  have hΨ' : ∀ b : α → ℂ, ∀ᶠ a in U, IsPolarFunction (F.curve (w a) hN (hw a)) (fun i P =>
      polarPart X (t a i) (taylorCoord 1 1 ((w a).2.2 i)) (markCoord F (w a) (hw a) i P))
        fun P => κ a * Φ' a P + b a := fun b => hs.mono fun a ha => by
    refine (congrArg (IsPolarFunction _ · _) ?_).mp ((ha.2.2.const_mul (κ a)).add_const (b a))
    funext i P
    simp [polarPart, ht, mul_div_assoc]
  have hΨ := hΨ' fun a => -(κ a * Φ' a (F.ofCore (w a) (hw a) y))
  obtain ⟨B, hB⟩ := h.exists_bound_of_point hw₀ hΨ hy (A := 0)
    (Eventually.of_forall fun a => by simp)
  have hL := h.isPolarFunction_polarLim hw₀ hΨ hB
  set L := polarLim (U : Ultrafilter α) (fun a P => κ a * Φ' a P +
    -(κ a * Φ' a (F.ofCore (w a) (hw a) y))) (fun a i => polarPart X (t a i)
      (taylorCoord 1 1 ((w a).2.2 i))) (fun i => polarPart X (t₀ i) (taylorCoord 1 1 (w₀.2.2 i)))
        w₀ hw₀
  have hLy := (h.tendstoUniformlyOn_polarLim hw₀ hΨ hB (isCompact_singleton (x := y))
    fun i hi => hy i hi).tendsto_at (mem_singleton y)
  have hL0 : L (F.ofCore w₀ hw₀ y) = 0 :=
    tendsto_nhds_unique hLy (tendsto_const_nhds.congr fun a => (add_neg_cancel _).symm)
  have hmark : ∀ {Ψ : ∀ a, F.Carrier (w a) (hw a) → ℂ} {G : F.Carrier w₀ hw₀ → ℂ},
      (∀ᶠ a in U, IsPolarFunction (F.curve (w a) hN (hw a)) (fun i P => polarPart X (t a i)
        (taylorCoord 1 1 ((w a).2.2 i)) (markCoord F (w a) (hw a) i P)) (Ψ a)) →
      IsPolarFunction (F.curve w₀ hN hw₀) (fun i P => polarPart X (t₀ i)
        (taylorCoord 1 1 (w₀.2.2 i)) (markCoord F w₀ hw₀ i P)) G →
      Tendsto (fun a => Ψ a (F.ofCore (w a) (hw a) y)) U (𝓝 (G (F.ofCore w₀ hw₀ y))) →
      ∀ i, Tendsto (fun a => Ψ a (F.markPoint (w a) (hw a) i)) U
        (𝓝 (G (F.markPoint w₀ hw₀ i))) := by
    intro Ψ G hΨ hG hlimG i
    obtain ⟨-, hc, hl⟩ := h.tendstoLocallyUniformlyOn_regular hΨ hG hy hlimG i
    have h1 := tendsto_apply_of_tendstoLocallyUniformlyOn hl isOpen_ball hc.continuousOn tendsto_id
      (mem_ball_self (half_pos h.pos)) tendsto_const_nhds
    simpa [discPoint_mark, polarPart, taylorCoord] using h1
  -- the factors converge
  have hpole : ∀ {l : Fin n}, v l = 0 → ∀ a i, v i ≠ 0 →
      F.markPoint (w a) (hw a) i ≠ F.markPoint (w a) (hw a) l := fun hl a i hi he =>
    hi (markPoint_injective (hw a) he ▸ hl)
  have hLi := hmark hΨ hL hLy i
  have hLj := hmark hΨ hL hLy j
  set κ₀ : ℂ := (L (F.markPoint w₀ hw₀ i) - L (F.markPoint w₀ hw₀ j)) / (c - c') with hκ₀
  have hκlim : Tendsto κ U (𝓝 κ₀) := by
    refine ((hLi.sub hLj).div_const (c - c')).congr' ?_
    filter_upwards [hs, hci, hcj] with a ha h₁ h₂
    rw [ha.2.1 _ (hpole hi a), ha.2.1 _ (hpole hj a), h₁, h₂, add_sub_add_right_eq_sub, ← mul_sub,
      mul_div_cancel_right₀ _ (sub_ne_zero.2 hc)]
  -- the multiples converge
  have hβ : Tendsto (fun a => κ a * Φ' a (F.ofCore (w a) (hw a) y)) U
      (𝓝 (κ₀ * c - L (F.markPoint w₀ hw₀ i))) := by
    refine ((hκlim.mul_const c).sub hLi).congr' ?_
    filter_upwards [hs, hci] with a ha h₁
    rw [ha.2.1 _ (hpole hi a), h₁]
    ring
  have hG := hL.add_const (κ₀ * c - L (F.markPoint w₀ hw₀ i))
  set G : F.Carrier w₀ hw₀ → ℂ := fun P => L P + (κ₀ * c - L (F.markPoint w₀ hw₀ i))
  have hGy : G (F.ofCore w₀ hw₀ y) = κ₀ * c - L (F.markPoint w₀ hw₀ i) := by
    simp only [G, hL0, zero_add]
  rw [← hGy] at hβ
  have hΨ₁ := hΨ' 0
  simp only [Pi.zero_apply, add_zero] at hΨ₁
  have hGp := hasMarkPoles_of_simple_polarPart hG
  have hκ₀0 : κ₀ ≠ 0 := by
    intro h0
    have hpow := fun m => h.tendsto_powerSum_branchDivisor (μ := fun _ => 1) (fun _ => one_pos)
      (Eventually.of_forall fun _ _ => ⟨monic_X, natDegree_X, eval_X⟩)
      (fun _ => ⟨monic_X, natDegree_X, eval_X⟩) (fun _ _ => tendsto_const_nhds) ht₀'
      (k := fun _ _ _ => 1) (k₀ := fun _ _ => 1) one_pos
      (Eventually.of_forall fun a i ζ => by simp [taylorCoord]) (fun i ζ => by simp [taylorCoord])
      (Eventually.of_forall fun _ _ => differentiableOn_const 1)
      (fun _ => ⟨differentiableOn_const 1, one_ne_zero⟩)
      (fun _ V hV _ _ => ⟨univ, univ_mem, Eventually.of_forall fun _ _ _ => refl_mem_uniformity hV⟩)
      hΨ₁ hG hy hβ m
    set B₀ := branchDivisor (F.curve w₀ hN hw₀) (fun _ => X) t₀ G
    have hbound : ∀ᶠ a in U, ∀ b ∈ branchDivisor (F.curve (w a) hN (hw a)) (fun _ => X) (t a)
        (fun P => κ a * Φ' a P), ‖b‖ ≤ ‖κ a‖ * R := by
      filter_upwards [hs, hΨ₁, hR, hκ0] with a ha hp hr hκa
      have hz : ∀ i, t a i = 0 ↔ v i = 0 := fun i => by simp [ht, hκa, ha.1]
      have := F.riemannSurface_carrier (w a) (hw a)
      refine (hasMarkPoles_of_simple_polarPart hp).norm_branchDivisor_le fun x hx hx' => ?_
      have hxv : ∀ i, v i ≠ 0 → F.markPoint (w a) (hw a) i ≠ x := fun i hi =>
        hx i ((hz i).not.2 hi)
      rw [norm_mul, ha.2.1 x hxv]
      have hfs : finiteSpecial (F.curve (w a) hN (hw a)) (t a) =
          finiteSpecial (F.curve (w a) hN (hw a)) v := by simp only [finiteSpecial, hz]
      refine mul_le_mul_of_nonneg_left (hr x hxv (hx'.imp (Set.ext_iff.1 hfs x).1 fun h h1 =>
        h (Eq.trans ?_ h1))) (norm_nonneg _)
      refine (congrArg (RiemannSurface.order · x) (funext fun y => (mul_sub _ _ _).symm)).trans
        ((order_const_mul hκa _ x).trans (meromorphicOrderAt_congr ?_))
      filter_upwards [(tendsto_chartAt_symm_punctured x).eventually
        (eventually_ne_mark_and_ne_node (F.curve (w a) hN (hw a)) x)] with ζ hζ
      change Φ' a _ - Φ' a x = Φ a _ - Φ a x
      rw [ha.2.1 x hxv, ha.2.1 _ fun i _ => hζ.1 i]
    have hcard : ∀ᶠ a in U, Multiset.card (branchDivisor (F.curve (w a) hN (hw a)) (fun _ => X)
        (t a) (fun P => κ a * Φ' a P)) ≤ 2 * g + 2 * n := by
      filter_upwards [hΨ₁] with a hp
      have := (hasMarkPoles_of_simple_polarPart hp).card_branchDivisor (Q := fun _ => X)
        fun _ _ => natDegree_X
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at this
      omega
    have hB₀ : ∀ m, 1 ≤ m → powerSum m B₀ = 0 := fun m hm => by
      refine tendsto_nhds_unique (hpow m) (squeeze_zero_norm' (a := fun a =>
        (2 * g + 2 * n : ℕ) * (‖κ a‖ * |R|) ^ m) ?_ ?_)
      · filter_upwards [hbound, hcard] with a h₁ h₂
        rw [powerSum_apply]
        refine (norm_multiset_sum_le _).trans ?_
        rw [Multiset.map_map]
        refine (Multiset.sum_le_card_nsmul _ ((‖κ a‖ * |R|) ^ m) fun x hx => ?_).trans ?_
        · obtain ⟨b, hb, rfl⟩ := Multiset.mem_map.1 hx
          rw [comp_apply, norm_pow]
          gcongr
          exact (h₁ b hb).trans (mul_le_mul_of_nonneg_left (le_abs_self R) (norm_nonneg _))
        · rw [Multiset.card_map, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast h₂) (by positivity)
      · have := (((hκlim.norm.mul_const |R|).pow m).const_mul ((2 * g + 2 * n : ℕ) : ℝ))
        simpa [h0, Nat.one_le_iff_ne_zero.1 hm] using this
    have hrep : B₀ = .replicate (Multiset.card B₀) 0 := eq_of_powerSum_eq (by simp) fun m h1 _ => by
      rw [hB₀ m h1, powerSum_replicate, zero_pow (Nat.one_le_iff_ne_zero.1 h1), mul_zero]
    have hzero := hGp.eq_zero_of_branchDivisor (fun _ => ⟨monic_X, eval_X⟩) fun b hb =>
      Multiset.eq_of_mem_replicate (Multiset.subset_of_le hrep.le hb)
    simp [fun i => (hzero.2 i).1] at hsum
  have hinv : ∀ {z : α → ℂ} {z₀ : ℂ}, Tendsto (fun a => κ a * z a) U (𝓝 z₀) →
      Tendsto z U (𝓝 (κ₀⁻¹ * z₀)) := fun hz => ((hκlim.inv₀ hκ₀0).mul hz).congr'
        (hκ0.mono fun a ha => inv_mul_cancel_left₀ ha _)
  refine ⟨fun i => κ₀⁻¹ * t₀ i, fun P => κ₀⁻¹ * G P, hasMarkPoles_of_simple_polarPart ?_,
    fun i hi => ?_, fun x hx => ?_, fun i hi => ?_⟩
  · refine (congrArg (IsPolarFunction _ · _) ?_).mp (hG.const_mul κ₀⁻¹)
    funext i P
    simp [polarPart, mul_div_assoc]
  · have : t₀ i = 0 := tendsto_nhds_unique (ht₀' i) (tendsto_const_nhds.congr'
      (hs.mono fun a ha => by simp [ht, (ha.1 i).2 hi]))
    exact mul_eq_zero_of_right _ this
  · refine hinv ((h.tendstoUniformlyOn_core hΨ₁ hG hy hβ (isCompact_singleton (x := x)) fun i hi =>
      hx i hi).tendsto_at (mem_singleton x) |>.congr' ?_)
    have h1 : ∀ᶠ a in U, ∀ i, markCore F (w a) (hw a) i ≠ x := eventually_all.2 fun i =>
      ((h.isHolomorphicFamily hw₀ hΨ hB).tendsto_pole i).eventually_ne (hx i)
    filter_upwards [hs, h1] with a ha h1
    rw [ha.2.1 (F.ofCore (w a) (hw a) x) fun i _ hi =>
      h1 i ((F.model (w a) (hw a)).inl_injective hi)]
  · refine hinv ((hmark hΨ₁ hG hβ i).congr' (hs.mono fun a ha => ?_))
    rw [ha.2.1 _ (hpole hi a)]

end GromovWitten
