/-
Gluing two Morse functions along a level.
-/
import Canon.Lemmas.HandleCalculus.Proofs.GoodSide.BirthSide.Raise
import Canon.Lemmas.HandleCalculus.Proofs.GoodSide.FlowsOff

/-!
# Gluing Morse functions along a level

Two functions which vanish on one hypersurface and have the same sides there increase in the same
directions. Morse functions `f₀` and `f₁` which increase across a level of a function `k`, with
`f₀ ≤ t` just below and `t ≤ f₁` just above it for a function `t` which increases there as well,
are glued to a Morse function which is `f₀` below, `t` along the level and `f₁` above.

## Main results

* `FurtherTheory.FloerNaturality.differential_pos_of_neg`: functions with the same sides;
* `FurtherTheory.FloerNaturality.exists_glued`: the glued function.
-/

noncomputable section

open Set Filter Function Real
open scoped Manifold ContDiff Topology

namespace FurtherTheory.FloerNaturality

open Canon HandleCalculus

section Sign

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]

/-- Through every point there is a curve with a given velocity. -/
theorem exists_curve (x : M) (v : EuclideanSpace ℝ (Fin n)) :
    ∃ γ : ℝ → M, γ 0 = x ∧ ContinuousAt γ 0 ∧ ∀ u : M → ℝ, MDifferentiableAt (𝓡 n) 𝓘(ℝ, ℝ) u x →
      HasDerivAt (fun s => u (γ s)) (differential (𝓡 n) 𝓘(ℝ, ℝ) u x v) 0 := by
  set e := extChartAt (𝓡 n) x
  have hl : HasDerivAt (fun s : ℝ => e x + s • v) v 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add (e x)
  refine ⟨fun s => e.symm (e x + s • v), by simp [e], ?_, fun u hu => ?_⟩
  · refine ContinuousAt.comp_of_eq (g := e.symm) (continuousAt_extChartAt_symm (I := 𝓡 n) x)
      hl.continuousAt (by simp [e])
  · have h1 := hu.hasMFDerivAt.2
    simp only [writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_coe,
      Function.id_comp, ModelWithCorners.range_eq_univ] at h1
    exact (hasFDerivWithinAt_univ.1 h1).comp_hasDerivAt_of_eq (0 : ℝ) hl (by simp [e])

/-- A function which is not negative near a zero is critical there. -/
theorem isCriticalPoint_of_nonneg {u : M → ℝ} {x : M} (hu : MDifferentiableAt (𝓡 n) 𝓘(ℝ, ℝ) u x)
    (h0 : u x = 0) (hev : ∀ᶠ y in 𝓝 x, 0 ≤ u y) : IsCriticalPoint (𝓡 n) u x := by
  refine ⟨hu, ContinuousLinearMap.ext fun v => ?_⟩
  obtain ⟨γ, rfl, hc, hγ⟩ := exists_curve x v
  exact IsLocalMin.hasDerivAt_eq_zero (f := fun s => u (γ s))
    ((hc.eventually hev).mono fun s hs => h0.le.trans hs) (hγ u hu)

/-- If near a common zero a function is not positive where another one is negative, and has a
non-zero differential there, then it increases wherever the other one does. -/
theorem differential_pos_of_neg {f k : M → ℝ} {x : M} (hf : MDifferentiableAt (𝓡 n) 𝓘(ℝ, ℝ) f x)
    (hk : MDifferentiableAt (𝓡 n) 𝓘(ℝ, ℝ) k x) (hfx : f x = 0) (hkx : k x = 0)
    (hsign : ∀ᶠ y in 𝓝 x, f y < 0 → k y ≤ 0) {u v : EuclideanSpace ℝ (Fin n)}
    (hu : differential (𝓡 n) 𝓘(ℝ, ℝ) k x u ≠ 0) (hv : 0 < differential (𝓡 n) 𝓘(ℝ, ℝ) f x v) :
    0 < differential (𝓡 n) 𝓘(ℝ, ℝ) k x v := by
  have key : ∀ v : EuclideanSpace ℝ (Fin n), 0 < differential (𝓡 n) 𝓘(ℝ, ℝ) f x v →
      0 ≤ differential (𝓡 n) 𝓘(ℝ, ℝ) k x v := fun v hv => by
    obtain ⟨γ, rfl, hc, hγ⟩ := exists_curve x v
    have h1 := hasDerivAt_iff_tendsto_slope_zero.1 (hγ f hf)
    have h2 := hasDerivAt_iff_tendsto_slope_zero.1 (hγ k hk)
    have hle : 𝓝[<] (0 : ℝ) ≤ 𝓝[≠] 0 := nhdsWithin_mono 0 fun s (hs : s < 0) => hs.ne
    refine ge_of_tendsto (h2.mono_left hle) ?_
    filter_upwards [(h1.mono_left hle).eventually (eventually_gt_nhds hv), self_mem_nhdsWithin,
      nhdsWithin_le_nhds (hc.eventually hsign)] with s h3 (hs : s < 0) h4
    simp only [zero_add, hfx, hkx, sub_zero, smul_eq_mul] at h3 ⊢
    have hs' : s⁻¹ < 0 := inv_lt_zero.2 hs
    exact mul_nonneg_of_nonpos_of_nonpos hs'.le (h4 (by nlinarith))
  refine lt_of_le_of_ne (key v hv) fun h0 => ?_
  wlog hu' : 0 < differential (𝓡 n) 𝓘(ℝ, ℝ) k x u generalizing u
  · exact this (u := -u) (by simpa using hu) (by
      rw [map_neg]
      exact neg_pos.2 (lt_of_le_of_ne (not_lt.1 hu') hu))
  set a := differential (𝓡 n) 𝓘(ℝ, ℝ) f x u
  set b := differential (𝓡 n) 𝓘(ℝ, ℝ) f x v
  set δ : ℝ := b / (2 * (|a| + 1))
  have hδ : 0 < δ := by positivity
  have h1 : 0 < differential (𝓡 n) 𝓘(ℝ, ℝ) f x (v - δ • u) := by
    have e : differential (𝓡 n) 𝓘(ℝ, ℝ) f x (v - δ • u) = b - δ * a := by
      rw [map_sub, map_smul]
      rfl
    have h2 : δ * a ≤ b / 2 := by
      have : δ * (|a| + 1) = b / 2 := by
        simp only [δ]
        field_simp
      nlinarith [le_abs_self a]
    rw [e]
    linarith
  have h2 := key _ h1
  have e : differential (𝓡 n) 𝓘(ℝ, ℝ) k x (v - δ • u) =
      differential (𝓡 n) 𝓘(ℝ, ℝ) k x v - δ * differential (𝓡 n) 𝓘(ℝ, ℝ) k x u := by
    rw [map_sub, map_smul]
    rfl
  rw [e, ← h0] at h2
  nlinarith

/-- A convex combination of two functions increases in a direction in which both do, if its weight
does not decrease towards the larger one. -/
theorem differential_combo_pos {c t f : M → ℝ} {x : M} (hc : MDifferentiableAt (𝓡 n) 𝓘(ℝ, ℝ) c x)
    (ht : MDifferentiableAt (𝓡 n) 𝓘(ℝ, ℝ) t x) (hf : MDifferentiableAt (𝓡 n) 𝓘(ℝ, ℝ) f x)
    (hcI : c x ∈ Icc (0 : ℝ) 1) {v : EuclideanSpace ℝ (Fin n)}
    (hcv : 0 ≤ differential (𝓡 n) 𝓘(ℝ, ℝ) c x v * (f x - t x))
    (htv : 0 < differential (𝓡 n) 𝓘(ℝ, ℝ) t x v) (hfv : 0 < differential (𝓡 n) 𝓘(ℝ, ℝ) f x v) :
    0 < differential (𝓡 n) 𝓘(ℝ, ℝ) (fun z => t z + c z * (f z - t z)) x v := by
  obtain ⟨γ, rfl, -, hγ⟩ := exists_curve x v
  have h1 := (hγ t ht).add ((hγ c hc).mul ((hγ f hf).sub (hγ t ht)))
  have h2 := hγ _ (ht.add (hc.mul (hf.sub ht)))
  show 0 < differential (𝓡 n) 𝓘(ℝ, ℝ) (t + c * (f - t)) (γ 0) v
  rw [h2.unique h1]
  have h3 := convex_Ioi (0 : ℝ) htv hfv (sub_nonneg.2 hcI.2) hcI.1 (by ring)
  simp only [smul_eq_mul, mem_Ioi] at h3
  have e : ((fun s => f (γ s)) - fun s => t (γ s)) 0 = f (γ 0) - t (γ 0) := rfl
  rw [e]
  linarith

/-- The rate of a non-decreasing function of a function is a non-negative multiple of the rate. -/
theorem exists_differential_comp_eq {θ : ℝ → ℝ} (hθ : Differentiable ℝ θ) (hm : Monotone θ)
    {u : M → ℝ} {x : M} (hu : MDifferentiableAt (𝓡 n) 𝓘(ℝ, ℝ) u x) (v : EuclideanSpace ℝ (Fin n)) :
    ∃ c, 0 ≤ c ∧ differential (𝓡 n) 𝓘(ℝ, ℝ) (fun z => θ (u z)) x v =
      c * differential (𝓡 n) 𝓘(ℝ, ℝ) u x v := by
  obtain ⟨γ, rfl, -, hγ⟩ := exists_curve x v
  exact ⟨deriv θ (u (γ 0)), hm.deriv_nonneg, (hγ (fun z => θ (u z))
    ((hθ _).mdifferentiableAt.comp _ hu)).unique ((hθ _).hasDerivAt.comp (0 : ℝ) (hγ u hu))⟩

end Sign

/-- The function which is `t` where `k` is small, `f₁` where it is at least `ε` and `f₀` where it is
at most `-ε`. -/
private def layers (ε : ℝ) {M : Type*} (k f₀ t f₁ : M → ℝ) (x : M) : ℝ :=
  t x + smoothTransition (3 / ε * k x - 1) * (f₁ x - t x) +
    smoothTransition (3 / ε * -k x - 1) * (f₀ x - t x)

section Layers

variable {ε : ℝ} {M : Type*} {k f₀ t f₁ : M → ℝ} {x : M}

private theorem transition_eq_zero (hε : 0 < ε) {s : ℝ} (hs : s ≤ ε / 3) :
    smoothTransition (3 / ε * s - 1) = 0 := smoothTransition.zero_of_nonpos (by
  have : 3 / ε * s ≤ 3 / ε * (ε / 3) := by gcongr
  rw [show 3 / ε * (ε / 3) = 1 by field_simp] at this
  linarith)

private theorem transition_eq_one (hε : 0 < ε) {s : ℝ} (hs : 2 * ε / 3 ≤ s) :
    smoothTransition (3 / ε * s - 1) = 1 := smoothTransition.one_of_one_le (by
  have : 3 / ε * (2 * ε / 3) ≤ 3 / ε * s := by gcongr
  rw [show 3 / ε * (2 * ε / 3) = 2 by field_simp] at this
  linarith)

private theorem layers_of_nonneg (hε : 0 < ε) (hx : -(ε / 3) ≤ k x) :
    layers ε k f₀ t f₁ x = t x + smoothTransition (3 / ε * k x - 1) * (f₁ x - t x) := by
  rw [layers, transition_eq_zero hε (s := -k x) (by linarith), zero_mul, add_zero]

private theorem layers_of_nonpos (hε : 0 < ε) (hx : k x ≤ ε / 3) :
    layers ε k f₀ t f₁ x = t x + smoothTransition (3 / ε * -k x - 1) * (f₀ x - t x) := by
  rw [layers, transition_eq_zero hε (s := k x) hx, zero_mul, add_zero]

end Layers

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E3 M] [IsManifold (𝓡 3) ∞ M]
  [CompactSpace M]

/-- **Gluing along a level.** Two Morse functions, the first not above a third function just below a
level and the second not below it just above, are glued through the third one along the level. -/
theorem exists_glued {f₀ f₁ t k : M → ℝ} (hf₀ : IsMorseFunction (𝓡 3) f₀)
    (hf₁ : IsMorseFunction (𝓡 3) f₁) (ht : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ t)
    (hk : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ k) {X : M → E3}
    (hX : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, X x⟩ : TangentBundle (𝓡 3) M))
    (hpos : ∀ x, k x = 0 → 0 < differential (𝓡 3) 𝓘(ℝ, ℝ) k x (X x) ∧
      0 < differential (𝓡 3) 𝓘(ℝ, ℝ) t x (X x) ∧ 0 < differential (𝓡 3) 𝓘(ℝ, ℝ) f₀ x (X x) ∧
      0 < differential (𝓡 3) 𝓘(ℝ, ℝ) f₁ x (X x))
    (hord : ∀ x, k x = 0 → ∀ᶠ y in 𝓝 x, (k y ≤ 0 → f₀ y ≤ t y) ∧ (0 ≤ k y → t y ≤ f₁ y))
    {K : Set M} (hK : IsClosed K) (hKk : ∀ x ∈ K, k x ≠ 0) :
    ∃ f : M → ℝ, IsMorseFunction (𝓡 3) f ∧ (∀ x ∈ K, k x < 0 → f =ᶠ[𝓝 x] f₀) ∧
      (∀ x ∈ K, 0 < k x → f =ᶠ[𝓝 x] f₁) ∧ (∀ x, k x = 0 → f =ᶠ[𝓝 x] t) ∧
      (∀ x, f₀ =ᶠ[𝓝 x] t → f₁ =ᶠ[𝓝 x] t → f =ᶠ[𝓝 x] t) ∧
      (∀ x, (k x < 0 ∧ f =ᶠ[𝓝 x] f₀) ∨ (0 < k x ∧ f =ᶠ[𝓝 x] f₁) ∨
        0 < differential (𝓡 3) 𝓘(ℝ, ℝ) f x (X x)) ∧
      ∀ x, (k x ≤ 0 → f x ∈ segment ℝ (t x) (f₀ x)) ∧ (0 ≤ k x → f x ∈ segment ℝ (t x) (f₁ x)) := by
  have hkc := hk.continuous
  -- where everything increases and the functions are ordered
  set G : Set M := {x | ((0 < differential (𝓡 3) 𝓘(ℝ, ℝ) k x (X x) ∧
    0 < differential (𝓡 3) 𝓘(ℝ, ℝ) t x (X x)) ∧ 0 < differential (𝓡 3) 𝓘(ℝ, ℝ) f₀ x (X x) ∧
      0 < differential (𝓡 3) 𝓘(ℝ, ℝ) f₁ x (X x)) ∧
    ∀ᶠ y in 𝓝 x, (k y ≤ 0 → f₀ y ≤ t y) ∧ (0 ≤ k y → t y ≤ f₁ y)}
  have hG : IsOpen G := (((isOpen_lt continuous_const (continuous_differential_apply hX hk)).inter
    (isOpen_lt continuous_const (continuous_differential_apply hX ht))).inter
    ((isOpen_lt continuous_const (continuous_differential_apply hX hf₀.1)).inter
    (isOpen_lt continuous_const (continuous_differential_apply hX hf₁.1)))).inter
    isOpen_setOfPred_eventually_nhds
  have hQ : IsCompact (Gᶜ ∪ K) := (hG.isClosed_compl.union hK).isCompact
  obtain ⟨ε, hε, hεQ⟩ := hQ.exists_forall_le' (f := fun x => |k x|) hkc.abs.continuousOn
    fun x hx => abs_pos.2 fun h0 => hx.elim (fun hxG => hxG ⟨⟨⟨(hpos x h0).1, (hpos x h0).2.1⟩,
      (hpos x h0).2.2⟩, hord x h0⟩) fun hxK => hKk x hxK h0
  set f := layers ε k f₀ t f₁
  set A : M → ℝ := fun x => smoothTransition (3 / ε * k x - 1)
  set B : M → ℝ := fun x => smoothTransition (3 / ε * -k x - 1)
  have hA : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ A := smoothTransition.contDiff.contMDiff.comp
    ((contMDiff_const.mul hk).sub contMDiff_const)
  have hB : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ B := smoothTransition.contDiff.contMDiff.comp
    ((contMDiff_const.mul hk.neg).sub contMDiff_const)
  have hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f :=
    (ht.add (hA.mul (hf₁.1.sub ht))).add (hB.mul (hf₀.1.sub ht))
  have hI : ∀ s, smoothTransition s ∈ Icc (0 : ℝ) 1 := fun s =>
    ⟨smoothTransition.nonneg s, smoothTransition.le_one s⟩
  have hlow : ∀ x, k x ≤ -ε → f =ᶠ[𝓝 x] f₀ := fun x hx => by
    filter_upwards [hkc.continuousAt.eventually
      (eventually_lt_nhds (show k x < -(2 * ε / 3) by linarith))] with y hy
    show layers ε k f₀ t f₁ y = f₀ y
    rw [layers_of_nonpos hε (by linarith), transition_eq_one hε (by linarith)]
    ring
  have hhigh : ∀ x, ε ≤ k x → f =ᶠ[𝓝 x] f₁ := fun x hx => by
    filter_upwards [hkc.continuousAt.eventually
      (eventually_gt_nhds (show 2 * ε / 3 < k x by linarith))] with y hy
    show layers ε k f₀ t f₁ y = f₁ y
    rw [layers_of_nonneg hε (by linarith), transition_eq_one hε hy.le]
    ring
  have hnear : ∀ x, |k x| < ε → 0 < differential (𝓡 3) 𝓘(ℝ, ℝ) f x (X x) := fun x hx => by
    have hxG : x ∈ G := by_contra fun hxG => (hεQ x (.inl hxG)).not_gt hx
    obtain ⟨⟨⟨hkX, htX⟩, h0X, h1X⟩, hev⟩ := hxG
    have hθ : Differentiable ℝ fun s : ℝ => smoothTransition (3 / ε * s - 1) :=
      (smoothTransition.contDiff (n := 1)).differentiable one_ne_zero |>.comp (by fun_prop)
    have hm : Monotone fun s : ℝ => smoothTransition (3 / ε * s - 1) := fun a b hab =>
      smoothTransition.monotone (by gcongr)
    have hd : ∀ {u : M → ℝ}, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ u → MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) u x :=
      fun hu => hu.mdifferentiableAt (by simp)
    rcases le_total 0 (k x) with h0 | h0
    · obtain ⟨c, hc, e⟩ := exists_differential_comp_eq hθ hm (hd hk) (X x)
      have he : f =ᶠ[𝓝 x] fun z => t z + A z * (f₁ z - t z) := by
        filter_upwards [hkc.continuousAt.eventually
          (eventually_gt_nhds (show -(ε / 3) < k x by linarith))] with y hy
        exact layers_of_nonneg hε hy.le
      rw [show differential (𝓡 3) 𝓘(ℝ, ℝ) f x = _ from he.mfderiv_eq]
      refine differential_combo_pos (hd hA) (hd ht) (hd hf₁.1) (hI _) ?_ htX h1X
      rw [e]
      exact mul_nonneg (mul_nonneg hc hkX.le) (sub_nonneg.2 (hev.self_of_nhds.2 h0))
    · obtain ⟨c, hc, e⟩ := exists_differential_comp_eq hθ hm (u := fun z => -k z) (hd hk.neg) (X x)
      have he : f =ᶠ[𝓝 x] fun z => t z + B z * (f₀ z - t z) := by
        filter_upwards [hkc.continuousAt.eventually
          (eventually_lt_nhds (show k x < ε / 3 by linarith))] with y hy
        exact layers_of_nonpos hε hy.le
      rw [show differential (𝓡 3) 𝓘(ℝ, ℝ) f x = _ from he.mfderiv_eq]
      refine differential_combo_pos (hd hB) (hd ht) (hd hf₀.1) (hI _) ?_ htX h0X
      rw [e]
      have hneg : differential (𝓡 3) 𝓘(ℝ, ℝ) (fun z => -k z) x (X x) =
          -differential (𝓡 3) 𝓘(ℝ, ℝ) k x (X x) := by
        rw [show differential (𝓡 3) 𝓘(ℝ, ℝ) (fun z => -k z) x = -differential (𝓡 3) 𝓘(ℝ, ℝ) k x from
          mfderiv_neg]
        rfl
      rw [hneg]
      exact mul_nonneg_of_nonpos_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hc (neg_nonpos.2 hkX.le))
        (sub_nonpos.2 (hev.self_of_nhds.1 h0))
  have htri : ∀ x, (k x < 0 ∧ f =ᶠ[𝓝 x] f₀) ∨ (0 < k x ∧ f =ᶠ[𝓝 x] f₁) ∨
      0 < differential (𝓡 3) 𝓘(ℝ, ℝ) f x (X x) := fun x => by
    rcases lt_or_ge |k x| ε with h | h
    · exact .inr (.inr (hnear x h))
    rcases le_abs.1 h with h | h
    · exact .inr (.inl ⟨hε.trans_le h, hhigh x h⟩)
    · exact .inl ⟨by linarith, hlow x (by linarith)⟩
  refine ⟨f, ⟨hf, fun x hx => ?_⟩, fun x hx h0 => hlow x ?_, fun x hx h0 => hhigh x ?_,
    fun x hx => ?_, fun x h0 h1 => ?_, htri, fun x => ⟨fun h0 => ?_, fun h0 => ?_⟩⟩
  · rcases htri x with ⟨-, h⟩ | ⟨-, h⟩ | h
    · exact (hf₀.2 x ((isCriticalPoint_iff_of_eventuallyEq h).1 hx)).congr_of_eventuallyEq h
    · exact (hf₁.2 x ((isCriticalPoint_iff_of_eventuallyEq h).1 hx)).congr_of_eventuallyEq h
    · exact absurd (DFunLike.congr_fun hx.2 (X x)) h.ne'
  · have := hεQ x (.inr hx)
    rw [abs_of_neg h0] at this
    linarith
  · have := hεQ x (.inr hx)
    rwa [abs_of_pos h0] at this
  · filter_upwards [hkc.continuousAt.eventually (eventually_lt_nhds (show k x < ε / 3 by linarith)),
      hkc.continuousAt.eventually (eventually_gt_nhds (show -(ε / 3) < k x by linarith))] with y h1 h2
    show layers ε k f₀ t f₁ y = t y
    rw [layers_of_nonneg hε h2.le, transition_eq_zero hε h1.le, zero_mul, add_zero]
  · filter_upwards [h0, h1] with y h0 h1
    show layers ε k f₀ t f₁ y = t y
    simp [layers, h0, h1]
  · refine ⟨1 - B x, B x, sub_nonneg.2 (hI _).2, (hI _).1, by ring, ?_⟩
    show (1 - B x) • t x + B x • f₀ x = layers ε k f₀ t f₁ x
    rw [layers_of_nonpos hε (by linarith)]
    simp only [smul_eq_mul, B]
    ring
  · refine ⟨1 - A x, A x, sub_nonneg.2 (hI _).2, (hI _).1, by ring, ?_⟩
    show (1 - A x) • t x + A x • f₁ x = layers ε k f₀ t f₁ x
    rw [layers_of_nonneg hε (by linarith)]
    simp only [smul_eq_mul, A]
    ring

end FurtherTheory.FloerNaturality

end
