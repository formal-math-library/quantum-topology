/-
Functions with simple poles on converging stable curves, normalised by their values at marks.
-/
import Canon.Lemmas.GromovWitten.BranchMap.Continuity
import Canon.Lemmas.GromovWitten.Functions.PolarParts

/-!
# Functions with simple poles and given values

Let model curves `D(w)` tend to `D(w₀)`, and let functions on them have simple poles at some marks,
the value `0` at others and the value `1` at one.  If on `D(w₀)` all functions with such poles and
zeros are multiples of one, then the functions converge to it.

## Main results

* `GromovWitten.tendsto_of_simple_poles`.
-/

open Set Metric Filter Topology Function
open scoped Manifold
open StableMappingClass.Moduli StableMappingClass.Moduli.CoverDiscs

noncomputable section

namespace GromovWitten

variable {g n : ℕ} {C : StableNodalCurve g n} {F : CoverDiscs C} {α : Type*}
  {w : α → Param F.crit C.nodes n} {hw : ∀ a, ‖w a‖ < 1 / 8} {w₀ : Param F.crit C.nodes n}

/-- Simple poles with converging coefficients converge. -/
theorem exists_polarPartsTendsto_simple {l : Filter α} (hwl : Tendsto w l (𝓝 w₀))
    {s : α → Fin n → ℂ} {s₀ : Fin n → ℂ} (hs : ∀ i, Tendsto (fun a => s a i) l (𝓝 (s₀ i))) :
    ∃ ρ, PolarPartsTendsto l w w₀ (fun a i ζ => s a i / (ζ - (w a).2.2 i))
      (fun i ζ => s₀ i / (ζ - w₀.2.2 i)) ρ := by
  obtain ⟨ρ, h⟩ := exists_polarPartsTendsto hwl one_pos (m := 1) (Q := fun _ _ => Polynomial.X)
    (Q₀ := fun _ => Polynomial.X) (fun _ _ => Polynomial.natDegree_X_le)
    (fun _ => Polynomial.natDegree_X_le) (fun _ _ => tendsto_const_nhds) hs
    (c := fun _ _ _ => 1) (c₀ := fun _ _ => 1) (fun _ _ => tendsto_const_nhds) fun _ => one_ne_zero
  have hp (v x : ℂ) : polarPart Polynomial.X v (taylorCoord 1 (fun _ => 1) x) =
      fun ζ => v / (ζ - x) := funext fun ζ => by simp [polarPart, taylorCoord]
  exact ⟨ρ, by simpa only [hp] using h⟩

namespace PolarPartsTendsto

variable {R : α → Fin n → ℂ → ℂ} {R₀ : Fin n → ℂ → ℂ} {ρ : ℝ} {u : Ultrafilter α}

/-- The values at a mark converge, if the polar parts have the value `0` there. -/
theorem tendsto_markPoint (h : PolarPartsTendsto (u : Filter α) w w₀ R R₀ ρ) (hw₀ : ‖w₀‖ < 1 / 8)
    {hN : ∃ f P r, F.Normalises f P r} {Φ : ∀ a, F.Carrier (w a) (hw a) → ℂ}
    (hΦ : ∀ᶠ a in (u : Filter α), IsPolarFunction (F.curve (w a) hN (hw a))
      (fun i P => R a i (markCoord F (w a) (hw a) i P)) (Φ a)) {B : ℝ}
    (hB : ∀ᶠ a in (u : Filter α), ∀ x : F.core, (x : C.carrier) ∈ controlSet F w₀ ρ →
      ‖Φ a (F.ofCore (w a) (hw a) x)‖ ≤ B) {i : Fin n} (hR : ∀ a, R a i ((w a).2.2 i) = 0)
    (hR₀ : R₀ i (w₀.2.2 i) = 0) :
    Tendsto (fun a => Φ a (F.markPoint (w a) (hw a) i)) (u : Filter α)
      (𝓝 (polarLim u Φ R R₀ w₀ hw₀ (F.markPoint w₀ hw₀ i))) := by
  obtain ⟨hd, hlim⟩ := h.tendstoUniformlyOn_regularLim hw₀ hΦ hB i
  rw [polarLim_mark, hR₀, add_zero]
  have hρ2 : closedBall (w₀.2.2 i) (ρ / 2) ⊆ ball (w₀.2.2 i) ρ :=
    closedBall_subset_ball (half_lt_self h.pos)
  have h1 := (hlim _ hρ2 (isCompact_closedBall _ _)).tendsto_comp
    ((hd.continuousOn.mono hρ2).continuousWithinAt (mem_closedBall_self (half_pos h.pos).le))
    (tendsto_nhdsWithin_iff.2 ⟨h.tendsto_mark i, (h.tendsto_mark i)
      (closedBall_mem_nhds _ (half_pos h.pos))⟩)
  refine h1.congr fun a => ?_
  rw [hR, sub_zero, discPoint_mark]

end PolarPartsTendsto

/-- Positive numbers and vectors that together have the size `1` have a limit of this size. -/
theorem exists_tendsto_of_add_sum_eq_one (u : Ultrafilter α) {c : α → ℝ} {s : α → Fin n → ℂ}
    (hc : ∀ a, 0 ≤ c a) (h : ∀ a, c a + ∑ i, ‖s a i‖ = 1) :
    ∃ (c₀ : ℝ) (s₀ : Fin n → ℂ), Tendsto c (u : Filter α) (𝓝 c₀) ∧
      (∀ i, Tendsto (fun a => s a i) (u : Filter α) (𝓝 (s₀ i))) ∧ c₀ + ∑ i, ‖s₀ i‖ = 1 := by
  have hc1 (a) : c a ≤ 1 := by
    have := Finset.sum_nonneg fun (i : Fin n) (_ : i ∈ Finset.univ) => norm_nonneg (s a i)
    linarith [h a]
  have hs1 (a i) : ‖s a i‖ ≤ 1 := by
    have := Finset.single_le_sum (fun (i : Fin n) (_ : i ∈ Finset.univ) => norm_nonneg (s a i))
      (Finset.mem_univ i)
    linarith [h a, hc a]
  obtain ⟨c₀, -, hc₀⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).ultrafilter_le_nhds (u.map c)
    (le_principal_iff.2 (mem_map.2 (univ_mem' fun a => ⟨hc a, hc1 a⟩)))
  choose s₀ _ hs₀ using fun i => (isCompact_closedBall (0 : ℂ) 1).ultrafilter_le_nhds
    (u.map fun a => s a i) (le_principal_iff.2 (mem_map.2 (univ_mem' fun a =>
      mem_closedBall_zero_iff.2 (hs1 a i))))
  refine ⟨c₀, s₀, hc₀, hs₀, tendsto_nhds_unique (Tendsto.add hc₀ (tendsto_finsetSum _ fun i _ =>
    (show Tendsto (fun a => s a i) (u : Filter α) (𝓝 (s₀ i)) from hs₀ i).norm)) ?_⟩
  simp only [h]
  exact tendsto_const_nhds

/-- **Convergence of functions with simple poles and given values.** -/
theorem tendsto_of_simple_poles {l : Filter α} (hwl : Tendsto w l (𝓝 w₀)) (hw₀ : ‖w₀‖ < 1 / 8)
    {hN : ∃ f P r, F.Normalises f P r} {s : α → Fin n → ℂ} {s₀ : Fin n → ℂ}
    {Φ : ∀ a, F.Carrier (w a) (hw a) → ℂ} {Φ₀ : F.Carrier w₀ hw₀ → ℂ}
    (hΦ : ∀ᶠ a in l, IsPolarFunction (F.curve (w a) hN (hw a))
      (fun i P => s a i / (markCoord F (w a) (hw a) i P - (w a).2.2 i)) (Φ a))
    (hs : ∀ᶠ a in l, ∀ i, s₀ i = 0 → s a i = 0) {Z : Set (Fin n)} {i₀ i₁ : Fin n} (h₀ : i₀ ∈ Z)
    (hZ : ∀ᶠ a in l, (∀ i ∈ Z, Φ a (F.markPoint (w a) (hw a) i) = 0) ∧
      Φ a (F.markPoint (w a) (hw a) i₁) = 1)
    (hU : ∀ (b : Fin n → ℂ) (G : F.Carrier w₀ hw₀ → ℂ), (∀ i, s₀ i = 0 → b i = 0) →
      IsPolarFunction (F.curve w₀ hN hw₀)
        (fun i P => b i / (markCoord F w₀ hw₀ i P - w₀.2.2 i)) G →
      (∀ i ∈ Z, G (F.markPoint w₀ hw₀ i) = 0) → (∀ i, b i = G (F.markPoint w₀ hw₀ i₁) * s₀ i) ∧
        ∀ P, (∀ i, F.markPoint w₀ hw₀ i ≠ P) → G P = G (F.markPoint w₀ hw₀ i₁) * Φ₀ P)
    {y : F.core} (hy : ∀ i, markCore F w₀ hw₀ i ≠ y) :
    (∀ i, Tendsto (fun a => s a i) l (𝓝 (s₀ i))) ∧
      Tendsto (fun a => Φ a (F.ofCore (w a) (hw a) y)) l (𝓝 (Φ₀ (F.ofCore w₀ hw₀ y))) := by
  suffices key : ∀ u : Ultrafilter α, (u : Filter α) ≤ l →
      (∀ i, Tendsto (fun a => s a i) (u : Filter α) (𝓝 (s₀ i))) ∧
        Tendsto (fun a => Φ a (F.ofCore (w a) (hw a) y)) (u : Filter α)
          (𝓝 (Φ₀ (F.ofCore w₀ hw₀ y))) from
    ⟨fun i => tendsto_iff_ultrafilter _ _ _ |>.2 fun u hu => (key u hu).1 i,
      tendsto_iff_ultrafilter _ _ _ |>.2 fun u hu => (key u hu).2⟩
  intro u hu
  have hpos (a) : 0 < 1 + ∑ i, ‖s a i‖ :=
    add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg fun i _ => norm_nonneg _)
  set c : α → ℝ := fun a => (1 + ∑ i, ‖s a i‖)⁻¹ with hc
  obtain ⟨c₀, b, hc₀, hb, hcb⟩ := exists_tendsto_of_add_sum_eq_one u (c := c)
    (s := fun a i => c a * s a i) (fun a => (inv_pos.2 (hpos a)).le) fun a => by
      simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_pos.2 (hpos a)).le, hc,
        ← Finset.mul_sum]
      rw [← mul_one_add, inv_mul_cancel₀ (hpos a).ne']
  obtain ⟨ρ, hR⟩ := exists_polarPartsTendsto_simple (hwl.mono_left hu) hb
  -- multiples with bounded poles, moved to the value `0` at `y`, converge
  set t : α → ℂ := fun a => c a * Φ a (F.ofCore (w a) (hw a) y)
  set Ψ : ∀ a, F.Carrier (w a) (hw a) → ℂ := fun a P => c a * Φ a P + -t a
  have hΨ : ∀ᶠ a in (u : Filter α), IsPolarFunction (F.curve (w a) hN (hw a))
      (fun i P => c a * s a i / (markCoord F (w a) (hw a) i P - (w a).2.2 i)) (Ψ a) := by
    filter_upwards [hΦ.filter_mono hu] with a ha
    simp only [mul_div_assoc]
    exact (ha.const_mul (c a)).add_const (-t a)
  have hΨy (a) : Ψ a (F.ofCore (w a) (hw a) y) = 0 := add_neg_cancel _
  obtain ⟨B, hB⟩ := hR.exists_bound_of_point hw₀ hΨ hy (A := 0) (Eventually.of_forall fun a => by
    rw [hΨy, norm_zero])
  set Θ := polarLim u Ψ (fun a i ζ => c a * s a i / (ζ - (w a).2.2 i))
    (fun i ζ => b i / (ζ - w₀.2.2 i)) w₀ hw₀
  have hΘ := hR.isPolarFunction_polarLim hw₀ hΨ hB
  have hΘy : Θ (F.ofCore w₀ hw₀ y) = 0 := by
    refine tendsto_nhds_unique ((hR.tendstoUniformlyOn_polarLim hw₀ hΨ hB
      (isCompact_singleton (x := y)) fun i hi => hy i hi).tendsto_at (mem_singleton y)) ?_
    simp only [hΨy]
    exact tendsto_const_nhds
  have hmark (i) : Tendsto (fun a => Ψ a (F.markPoint (w a) (hw a) i)) (u : Filter α)
      (𝓝 (Θ (F.markPoint w₀ hw₀ i))) :=
    hR.tendsto_markPoint hw₀ hΨ hB (fun a => by simp) (by simp)
  have hc' : Tendsto (fun a => (c a : ℂ)) (u : Filter α) (𝓝 c₀) :=
    (Complex.continuous_ofReal.tendsto c₀).comp hc₀
  have hval := hZ.filter_mono hu
  have ht : ∀ i ∈ Z, Tendsto t (u : Filter α) (𝓝 (-Θ (F.markPoint w₀ hw₀ i))) := fun i hi =>
    (hmark i).neg.congr' (hval.mono fun a ha => by simp [Ψ, ha.1 i hi])
  -- the limit is a multiple of the given function
  obtain ⟨t₀, ht₀⟩ : ∃ t₀, Tendsto t (u : Filter α) (𝓝 t₀) := ⟨_, ht i₀ h₀⟩
  have hG1 : Θ (F.markPoint w₀ hw₀ i₁) + t₀ = c₀ := by
    refine tendsto_nhds_unique ((hmark i₁).add ht₀) (hc'.congr' (hval.mono fun a ha => ?_))
    simp [Ψ, ha.2]
  obtain ⟨hbs, hG⟩ := hU b (fun P => Θ P + t₀) (fun i hi => tendsto_nhds_unique (hb i)
    (tendsto_const_nhds.congr' ((hs.filter_mono hu).mono fun a ha => by simp [ha i hi])))
    (hΘ.add_const t₀) fun i hi => (congrArg (Θ _ + ·) (tendsto_nhds_unique ht₀
      (ht i hi))).trans (add_neg_cancel _)
  simp only [hG1] at hbs hG
  have hc0 : (c₀ : ℂ) ≠ 0 := fun h => by
    simp [hbs, Complex.ofReal_eq_zero.1 h] at hcb
  have hca (a) : (c a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (inv_pos.2 (hpos a)).ne'
  refine ⟨fun i => ?_, ?_⟩
  · have h := (hb i).div hc' hc0
    rw [hbs, mul_div_cancel_left₀ _ hc0] at h
    exact h.congr fun a => mul_div_cancel_left₀ _ (hca a)
  · have h := ht₀.div hc' hc0
    have hy' := hG (F.ofCore w₀ hw₀ y) fun i hi => hy i ((F.model w₀ hw₀).inl_injective hi)
    rw [hΘy, zero_add] at hy'
    rw [hy', mul_div_cancel_left₀ _ hc0] at h
    exact h.congr fun a => mul_div_cancel_left₀ _ (hca a)

end GromovWitten
