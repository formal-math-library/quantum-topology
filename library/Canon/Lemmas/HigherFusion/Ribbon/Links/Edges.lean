import Canon.Lemmas.Analysis.IntervalFamily
import Canon.Lemmas.HigherFusion.Ribbon.Links.Basic

/-!
# The edges of what rests over a wall

The first two coordinates of a framed map and a height are coordinates of its source, and on the
lines on which only the height varies the third coordinate of the map is monotone.  Over a wall,
where the map is a fibre bundle, the intervals that it sends to the wall therefore form a locally
trivial family, and their ends lie on sections of the bundle.

## Main results

* `HigherFusion.Region.IsFibreChart`: these coordinates.
* `HigherFusion.Region.IsFibreChart.exists_monotone`: the third coordinate is monotone.
* `HigherFusion.Region.IsFibreChart.exists_sign_eq`: the side of the wall on which the image of a
  point lies depends only on the side of a section on which the point lies.
-/

open Filter Set Topology
open scoped ContDiff Matrix

noncomputable section

namespace HigherFusion.Region

/-- If the first two coordinates of the image of a vector vanish, the third one is the quotient of
the determinant and the one in which a covector replaces the third row. -/
theorem det_eq_mul_det_updateRow {F : Matrix (Fin 3) (Fin 3) ℝ} {n v : Fin 3 → ℝ}
    (h0 : (F *ᵥ v) 0 = 0) (h1 : (F *ᵥ v) 1 = 0) (hn : n ⬝ᵥ v = 1) :
    F.det = (F *ᵥ v) 2 * (F.updateRow 2 n).det := by
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three] at h0 h1 hn ⊢
  have h20 : (0 : Fin 3) ≠ 2 := by decide
  have h21 : (1 : Fin 3) ≠ 2 := by decide
  simp only [Matrix.det_fin_three, Matrix.updateRow_self, Matrix.updateRow_ne h20,
    Matrix.updateRow_ne h21]
  linear_combination (-(F 0 0 * F 1 1 * F 2 2 - F 0 0 * F 1 2 * F 2 1 - F 0 1 * F 1 0 * F 2 2 +
      F 0 1 * F 1 2 * F 2 0 + F 0 2 * F 1 0 * F 2 1 - F 0 2 * F 1 1 * F 2 0)) * hn +
    (F 1 0 * F 2 1 * n 2 - F 1 0 * F 2 2 * n 1 - F 1 1 * F 2 0 * n 2 + F 1 1 * F 2 2 * n 0 +
      F 1 2 * F 2 0 * n 1 - F 1 2 * F 2 1 * n 0) * h0 -
    (F 0 0 * F 2 1 * n 2 - F 0 0 * F 2 2 * n 1 - F 0 1 * F 2 0 * n 2 + F 0 1 * F 2 2 * n 0 +
      F 0 2 * F 2 0 * n 1 - F 0 2 * F 2 1 * n 0) * h1

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {X : Set ((Fin 3 → ℝ) × V)} {B : Set V} {f κ : (Fin 3 → ℝ) × V → Fin 3 → ℝ}
  {F : (Fin 3 → ℝ) × V → Matrix (Fin 3) (Fin 3) ℝ} {x : (Fin 3 → ℝ) × V} {n : Fin 3 → ℝ}
  {m : Set ℝ}

/-- Near the point `x` of `X`, which lies over the parameters `B`, the first two coordinates of the
map `f` are coordinates of `X` together with the height `n`, whose values lie in `m`. -/
structure IsFibreChart (X : Set ((Fin 3 → ℝ) × V)) (B : Set V) (f : (Fin 3 → ℝ) × V → Fin 3 → ℝ)
    (x : (Fin 3 → ℝ) × V) (n : Fin 3 → ℝ) (m : Set ℝ) (κ : (Fin 3 → ℝ) × V → Fin 3 → ℝ) :
    Prop where
  mem : x ∈ X
  subset : ∀ y ∈ X, y.2 ∈ B
  mem_iff : ∀ᶠ y in 𝓝 x, y.2 ∈ B → (y ∈ X ↔ n ⬝ᵥ (y.1 - x.1) ∈ m)
  differentiableAt : ∀ᶠ b in 𝓝 ((![f x 0, f x 1, 0] : Fin 3 → ℝ), x.2), DifferentiableAt ℝ κ b
  left_inv : ∀ᶠ y in 𝓝[X] x, κ (![f y 0, f y 1, n ⬝ᵥ (y.1 - x.1)], y.2) = y.1
  right_inv : ∀ᶠ b in 𝓝 ((![f x 0, f x 1, 0] : Fin 3 → ℝ), x.2), n ⬝ᵥ (κ b - x.1) = b.1 2 ∧
    ((κ b, b.2) ∈ X → f (κ b, b.2) 0 = b.1 0 ∧ f (κ b, b.2) 1 = b.1 1)

namespace IsFibreChart

/-- The chart at the point. -/
theorem apply_self (h : IsFibreChart X B f x n m κ) : κ (![f x 0, f x 1, 0], x.2) = x.1 := by
  have h := h.left_inv.self_of_nhdsWithin h.mem
  rwa [sub_self, dotProduct_zero] at h

/-- The chart is continuous. -/
theorem tendsto (h : IsFibreChart X B f x n m κ) :
    Tendsto (fun b => (κ b, b.2)) (𝓝 ((![f x 0, f x 1, 0] : Fin 3 → ℝ), x.2)) (𝓝 x) := by
  have h1 := h.differentiableAt.self_of_nhds.continuousAt.tendsto
  rw [h.apply_self] at h1
  exact h1.prodMk_nhds (continuous_snd.tendsto _)

/-- Near the point the height determines what lies in `X`. -/
theorem eventually_mem_iff (h : IsFibreChart X B f x n m κ) :
    ∀ᶠ b in 𝓝 ((![f x 0, f x 1, 0] : Fin 3 → ℝ), x.2), b.2 ∈ B → ((κ b, b.2) ∈ X ↔ b.1 2 ∈ m) := by
  filter_upwards [h.tendsto.eventually h.mem_iff, h.right_inv] with b hb hb' hbB
  rw [hb hbB, hb'.1]

/-- Along the fibres of the first two coordinates the third one is monotone. -/
theorem exists_monotone (h : IsFibreChart X B f x n m κ) (hm : OrdConnected m)
    (hF : ContinuousWithinAt F X x) (hdet : ∀ y ∈ X, 0 ≤ (F y).det)
    (hn : ((F x).updateRow 2 n).det ≠ 0)
    (hd : ∀ y ∈ X, HasFDerivWithinAt (fun z => f (z, y.2))
      (Matrix.toLin' (F y)).toContinuousLinearMap {z | (z, y.2) ∈ X} y.1) :
    ∃ ε : ℝ, ε ≠ 0 ∧ ∃ N ∈ 𝓝 ((![f x 0, f x 1, 0] : Fin 3 → ℝ), x.2), ∀ (a : Fin 3 → ℝ) t t' u,
      (Function.update a 2 t, u) ∈ N → (Function.update a 2 t', u) ∈ N → u ∈ B → t ∈ m → t' ∈ m →
        t ≤ t' → ε * f (κ (Function.update a 2 t, u), u) 2 ≤
          ε * f (κ (Function.update a 2 t', u), u) 2 := by
  set ε := ((F x).updateRow 2 n).det
  have hc : ContinuousWithinAt (fun y => ε * ((F y).updateRow 2 n).det) X x := by
    refine continuousWithinAt_const.mul ?_
    have : Continuous fun M : Matrix (Fin 3) (Fin 3) ℝ => (M.updateRow 2 n).det :=
      (continuous_id.matrix_updateRow 2 continuous_const).matrix_det
    exact this.continuousAt.comp_continuousWithinAt hF
  have hpos := h.tendsto.eventually (eventually_nhdsWithin_iff.1
    (hc.eventually_const_lt (mul_self_pos.2 hn)))
  obtain ⟨r, hr, hN⟩ := Metric.eventually_nhds_iff_ball.1
    ((hpos.and h.eventually_mem_iff).and (h.differentiableAt.and h.right_inv))
  refine ⟨ε, hn, _, Metric.ball_mem_nhds _ hr, fun a t t' u ht ht' hu htm htm' hle => ?_⟩
  have hq : ∀ s ∈ Icc t t', (Function.update a 2 s, u) ∈
      Metric.ball ((![f x 0, f x 1, 0] : Fin 3 → ℝ), x.2) r := by
    intro s hs
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, dist_pi_lt_iff hr] at ht ht' ⊢
    refine ⟨fun i => ?_, ht.2⟩
    by_cases hi : i = 2
    · subst hi
      have h1 := ht.1 2
      have h2 := ht'.1 2
      simp only [Function.update_self, Real.dist_eq, abs_lt] at h1 h2 ⊢
      exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
    · simpa only [Function.update_of_ne hi] using ht.1 i
  have hX : ∀ s ∈ Icc t t', (κ (Function.update a 2 s, u), u) ∈ X := fun s hs =>
    ((hN _ (hq s hs)).1.2 hu).2 (by simpa using hm.out htm htm' hs)
  -- the derivative along the fibre
  have hκ : ∀ s ∈ Icc t t', HasDerivAt (fun s => κ (Function.update a 2 s, u))
      (fderiv ℝ κ (Function.update a 2 s, u) (Pi.single 2 1, 0)) s := fun s hs =>
    (hN _ (hq s hs)).2.1.hasFDerivAt.comp_hasDerivAt s
      ((hasDerivAt_update a 2 s).prodMk (hasDerivAt_const s u))
  have hder : ∀ s ∈ Icc t t', HasDerivWithinAt (fun s => f (κ (Function.update a 2 s, u), u))
      (F (κ (Function.update a 2 s, u), u) *ᵥ fderiv ℝ κ (Function.update a 2 s, u)
        (Pi.single 2 1, 0)) (Icc t t') s := fun s hs => by
    have h := hd _ (hX s hs)
    exact h.comp_hasDerivWithinAt s (hκ s hs).hasDerivWithinAt fun s hs => hX s hs
  refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc t t') (fun s hs =>
    continuousWithinAt_const.mul (hasDerivWithinAt_pi.1 (hder s hs) 2).continuousWithinAt)
      (fun s hs => ((hasDerivWithinAt_pi.1 (hder s (interior_subset hs)) 2).mono
        interior_subset).const_mul ε) (fun s hs => ?_) (left_mem_Icc.2 hle) (right_mem_Icc.2 hle)
          hle
  have hs' := interior_subset hs
  have hn' : Icc t t' ∈ 𝓝 s := mem_interior_iff_mem_nhds.1 hs
  have hD := fun i => (hasDerivWithinAt_pi.1 (hder s hs') i).hasDerivAt hn'
  have h0 := (hD 0).unique ((hasDerivAt_const s (a 0)).congr_of_eventuallyEq
    (Filter.mem_of_superset hn' fun s hs => ((hN _ (hq s hs)).2.2.2 (hX s hs)).1))
  have h1 := (hD 1).unique ((hasDerivAt_const s (a 1)).congr_of_eventuallyEq
    (Filter.mem_of_superset hn' fun s hs => ((hN _ (hq s hs)).2.2.2 (hX s hs)).2))
  have h2 := ((dotProductBilin ℝ ℝ n).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt s
    ((hκ s hs').sub_const x.1)).unique ((hasDerivAt_id s).congr_of_eventuallyEq
      (Filter.mem_of_superset hn' fun s hs => (hN _ (hq s hs)).2.2.1.trans (by simp)))
  have h3 := hdet _ (hX s hs')
  rw [det_eq_mul_det_updateRow h0 h1 h2] at h3
  have h4 := (hN _ (hq s hs')).1.1 (hX s hs')
  refine le_of_mul_le_mul_left ?_ h4
  rw [mul_zero]
  exact (mul_nonneg (mul_self_nonneg ε) h3).trans_eq (by ring)

/-- The point of the wall with the same first two coordinates as the image. -/
theorem tendsto_base (h : IsFibreChart X B f x n m κ) (hf : ContinuousOn f X)
    {S : Set ((Fin 3 → ℝ) × V)} (hS : ∀ᶠ b in 𝓝 (f x, x.2), b ∈ S ↔ b.2 ∈ B ∧ b.1 2 = f x 2) :
    Tendsto (fun y => ((![f y 0, f y 1, f x 2] : Fin 3 → ℝ), y.2)) (𝓝[X] x) (𝓝[S] (f x, x.2)) := by
  have h1 : Tendsto (fun y => ((![f y 0, f y 1, f x 2] : Fin 3 → ℝ), y.2)) (𝓝[X] x)
      (𝓝 (f x, x.2)) := by
    refine Tendsto.prodMk_nhds (tendsto_pi_nhds.2 fun i => ?_) continuous_snd.continuousWithinAt
    have h2 := tendsto_pi_nhds.1 (hf x h.mem).tendsto
    fin_cases i
    exacts [h2 0, h2 1, tendsto_const_nhds]
  refine tendsto_nhdsWithin_iff.2 ⟨h1, ?_⟩
  filter_upwards [h1.eventually hS, self_mem_nhdsWithin] with y hy hyX
  exact hy.2 ⟨h.subset y hyX, rfl⟩

/-- **What rests over a wall ends at a surface** if the map is a fibre bundle over the wall: the
side of the wall on which the image of a point lies depends only on the side of the surface on which
the point lies.  The surface is the section through `x`. -/
theorem exists_sign_eq (h : IsFibreChart X B f x n m κ) (hm : OrdConnected m)
    (hf : ContinuousOn f X) (hF : ContinuousWithinAt F X x) (hdet : ∀ y ∈ X, 0 ≤ (F y).det)
    (hn : ((F x).updateRow 2 n).det ≠ 0)
    (hd : ∀ y ∈ X, HasFDerivWithinAt (fun z => f (z, y.2))
      (Matrix.toLin' (F y)).toContinuousLinearMap {z | (z, y.2) ∈ X} y.1)
    {S O : Set ((Fin 3 → ℝ) × V)} {τ : (Fin 3 → ℝ) × V → Fin 3 → ℝ}
    {σ : (Fin 3 → ℝ) → (Fin 3 → ℝ) × V → Fin 3 → ℝ} (hO : O ∈ 𝓝[S] (f x, x.2))
    (hS : ∀ᶠ b in 𝓝 (f x, x.2), b ∈ S ↔ b.2 ∈ B ∧ b.1 2 = f x 2)
    (hτc : ContinuousOn τ {y ∈ X | (f y, y.2) ∈ O ∩ S})
    (hτ : ∀ y ∈ X, (f y, y.2) ∈ O ∩ S →
      (τ y, x.2) ∈ X ∧ f (τ y, x.2) = f x ∧ σ (τ y) (f y, y.2) = y.1)
    (hσ : ∀ e, (e, x.2) ∈ X → f (e, x.2) = f x → σ e (f x, x.2) = e ∧
      ContinuousWithinAt (σ e) S (f x, x.2) ∧
        ∀ c ∈ O ∩ S, (σ e c, c.2) ∈ X ∧ f (σ e c, c.2) = c.1 ∧ τ (σ e c, c.2) = e) :
    ∃ p : SignType → SignType, ∀ᶠ y in 𝓝[X] x, SignType.sign (f y 2 - f x 2) =
      p (SignType.sign (n ⬝ᵥ (y.1 - x.1) -
        n ⬝ᵥ (σ x.1 (![f y 0, f y 1, f x 2], y.2) - x.1))) := by
  obtain ⟨ε, hε, N, hN, hmono⟩ := h.exists_monotone hm hF hdet hn hd
  have hxS : (f x, x.2) ∈ S := hS.self_of_nhds.2 ⟨h.subset x h.mem, rfl⟩
  let β : ((Fin 3 → ℝ) × V) × ℝ → (Fin 3 → ℝ) × V := fun z => (![z.1.1 0, z.1.1 1, z.2], z.1.2)
  have hβc : Continuous β := by
    refine (continuous_pi fun i => ?_).prodMk (continuous_snd.comp continuous_fst)
    fin_cases i <;> dsimp <;> fun_prop
  have hle : 𝓝[S] (f x, x.2) ×ˢ 𝓝 (0 : ℝ) ≤ 𝓝 ((f x, x.2), 0) :=
    (Filter.prod_mono_left _ nhdsWithin_le_nhds).trans nhds_prod_eq.ge
  have hβ : Tendsto β (𝓝[S] (f x, x.2) ×ˢ 𝓝 0) (𝓝 (![f x 0, f x 1, 0], x.2)) :=
    (hβc.tendsto _).mono_left hle
  have hS' : ∀ᶠ b in 𝓝[S] (f x, x.2), b.2 ∈ B ∧ b.1 2 = f x 2 := by
    filter_upwards [nhdsWithin_le_nhds hS, self_mem_nhdsWithin] with b hb hbS
    exact hb.1 hbS
  have hfx : Tendsto (fun y => (f y, y.2)) (𝓝[X] x) (𝓝 (f x, x.2)) :=
    (hf x h.mem).tendsto.prodMk_nhds continuous_snd.continuousWithinAt
  -- the points of `X` whose images lie in the wall
  let R : Set ((Fin 3 → ℝ) × V) := {y ∈ X | (f y, y.2) ∈ S}
  have hR : ∀ᶠ y in 𝓝[X] x, y ∈ R ↔ f y 2 = f x 2 := by
    filter_upwards [hfx.eventually hS, self_mem_nhdsWithin] with y hy hyX
    exact (and_iff_right hyX).trans (hy.trans (and_iff_right (h.subset y hyX)))
  have hk2 : ∀ᶠ z in 𝓝[S] (f x, x.2) ×ˢ 𝓝 0, (κ (β z), z.1.2) ∈ R →
      (f (κ (β z), z.1.2), z.1.2) = z.1 ∧ n ⬝ᵥ (κ (β z) - x.1) = z.2 := by
    filter_upwards [hβ.eventually h.right_inv, hS'.prod_inl _,
      (h.tendsto.comp hβ).eventually (eventually_nhdsWithin_iff.1 hR)] with z h1 h2 h3 hz
    refine ⟨Prod.ext (funext fun i => ?_) rfl, h1.1⟩
    have h4 := h1.2 hz.1
    fin_cases i
    exacts [h4.1, h4.2, ((h3 hz.1).1 hz).trans h2.2.symm]
  have hkX : ∀ᶠ z in 𝓝[S] (f x, x.2) ×ˢ 𝓝 0, (κ (β z), z.1.2) ∈ X ↔ z.2 ∈ m := by
    filter_upwards [hβ.eventually h.eventually_mem_iff, hS'.prod_inl _] with z h1 h2
    exact h1 h2.1
  -- along every fibre the third coordinate is monotone
  have hmono : ∀ c t t', β (c, t) ∈ N → β (c, t') ∈ N → c.2 ∈ B → t ∈ m → t' ∈ m → t ≤ t' →
      ε * f (κ (β (c, t)), c.2) 2 ≤ ε * f (κ (β (c, t')), c.2) 2 := fun c t t' => by
    have hβu : ∀ t, β (c, t) = (Function.update ![c.1 0, c.1 1, 0] 2 t, c.2) := fun t =>
      Prod.ext (funext fun i => by fin_cases i <;> rfl) rfl
    rw [hβu, hβu]
    exact hmono _ _ _ _
  have hord : ∃ Q ∈ 𝓝[S] (f x, x.2) ×ˢ 𝓝 0, ∀ c t₁ t₂,
      (c, t₁) ∈ (fun z => (κ (β z), z.1.2)) ⁻¹' R ∩ Q →
        (c, t₂) ∈ (fun z => (κ (β z), z.1.2)) ⁻¹' R ∩ Q →
          ∀ t ∈ Icc t₁ t₂, (c, t) ∈ (fun z => (κ (β z), z.1.2)) ⁻¹' R := by
    obtain ⟨u, hu, v, hv, huv⟩ := mem_prod_iff.1 (((hβ.eventually hN).and (hkX.and hk2)).and
      ((hβ.eventually h.right_inv).and ((hS'.and self_mem_nhdsWithin).prod_inl _)))
    obtain ⟨δ, hδ, hv⟩ := Metric.mem_nhds_iff.1 hv
    refine ⟨u ×ˢ Metric.ball 0 δ, prod_mem_prod hu (Metric.ball_mem_nhds _ hδ),
      fun c t₁ t₂ h₁ h₂ t ht => ?_⟩
    have ht' : t ∈ Metric.ball 0 δ := (convex_ball (0 : ℝ) δ).ordConnected.out h₁.2.2 h₂.2.2 ht
    obtain ⟨⟨a1, a2, a3⟩, -⟩ := huv (mk_mem_prod h₁.2.1 (hv h₁.2.2))
    obtain ⟨⟨b1, b2, b3⟩, -⟩ := huv (mk_mem_prod h₂.2.1 (hv h₂.2.2))
    obtain ⟨⟨c1, c2, -⟩, c4, ⟨c5, c6⟩, c7⟩ := huv (mk_mem_prod h₁.2.1 (hv ht'))
    have htm : t ∈ m := hm.out (a2.1 h₁.1.1) (b2.1 h₂.1.1) ht
    have m1 := hmono c t₁ t a1 c1 c5 (a2.1 h₁.1.1) htm ht.1
    have m2 := hmono c t t₂ c1 b1 c5 htm (b2.1 h₂.1.1) ht.2
    have e₁ : f (κ (β (c, t₁)), c.2) = c.1 := congrArg Prod.fst (a3 h₁.1).1
    have e₂ : f (κ (β (c, t₂)), c.2) = c.1 := congrArg Prod.fst (b3 h₂.1).1
    rw [e₁] at m1
    rw [e₂] at m2
    have e2 := mul_left_cancel₀ hε (le_antisymm m2 m1)
    have e : f (κ (β (c, t)), c.2) = c.1 := funext fun i => by
      have h4 := c4.2 (c2.2 htm)
      fin_cases i
      exacts [h4.1, h4.2, e2]
    exact ⟨c2.2 htm, (congrArg (·, c.2) e).symm ▸ c7⟩
  have H := exists_eventually_mem_iff_of_arcs (R := R) (S := S) (O := O ∩ S) (x := x)
    (p := fun y => (f y, y.2)) (t := fun y => n ⬝ᵥ (y.1 - x.1)) (k := fun z => (κ (β z), z.1.2))
    (τ := fun y => (τ y, x.2)) (σ := fun e c => (σ e.1 c, c.2)) ⟨h.mem, hxS⟩ hxS (by simp)
    (.of_forall fun _ => (continuous_const.dotProduct
      (continuous_fst.sub continuous_const)).continuousAt) (h.tendsto.comp hβ)
    ((hβ.eventually h.differentiableAt).mono fun z hz => (hz.continuousAt.comp (x := z.2)
      (f := fun t => β (z.1, t)) (by fun_prop)).prodMk continuousAt_const)
    ((h.left_inv.filter_mono (nhdsWithin_mono x fun y hy => hy.1)).mono fun y hy => Prod.ext hy rfl)
    hk2 (inter_mem hO self_mem_nhdsWithin)
    ((hτc.mono fun y hy => ⟨hy.1.1, hy.2⟩).prodMk continuousOn_const)
    (fun y hy hyO => by
      obtain ⟨h1, h2, h3⟩ := hτ y hy.1 hyO
      exact ⟨⟨h1, h2.symm ▸ hxS⟩, congrArg (·, x.2) h2, Prod.ext h3 rfl⟩)
    (fun e he heq => by
      obtain ⟨e, u⟩ := e
      obtain rfl : u = x.2 := congrArg Prod.snd heq
      obtain ⟨h1, h2, h3⟩ := hσ e he.1 (congrArg Prod.fst heq)
      refine ⟨Prod.ext h1 rfl, h2.prodMk continuous_snd.continuousWithinAt, fun c hc => ?_⟩
      obtain ⟨h4, h5, h6⟩ := h3 c hc
      exact ⟨⟨h4, h5.symm ▸ hc.2⟩, Prod.ext h5 rfl, congrArg (·, x.2) h6⟩) hord
  obtain ⟨r, r', H⟩ := H
  obtain ⟨hσx, hσc, hσO⟩ := hσ x.1 h.mem rfl
  -- the point of the wall under the point `y`, and the point of the section over it
  let c : (Fin 3 → ℝ) × V → (Fin 3 → ℝ) × V := fun y => (![f y 0, f y 1, f x 2], y.2)
  have hc : Tendsto c (𝓝[X] x) (𝓝[S] (f x, x.2)) := h.tendsto_base hf hS
  have hσX : Tendsto (fun y => (σ x.1 (c y), y.2)) (𝓝[X] x) (𝓝[X] x) := by
    have h1 := hσc.tendsto.comp hc
    rw [hσx] at h1
    refine tendsto_nhdsWithin_iff.2 ⟨h1.prodMk_nhds continuous_snd.continuousWithinAt, ?_⟩
    exact (hc.eventually (inter_mem hO self_mem_nhdsWithin)).mono fun y hy => (hσO _ hy).1
  have ht : Tendsto (fun y : (Fin 3 → ℝ) × V => n ⬝ᵥ (y.1 - x.1)) (𝓝[X] x) (𝓝 0) :=
    ((continuous_const.dotProduct (continuous_fst.sub continuous_const)).tendsto' x 0
      (by simp)).mono_left nhdsWithin_le_nhds
  have hct := hc.prodMk ht
  have hcs := hc.prodMk (ht.comp hσX)
  simp only [Function.comp_def] at hcs
  classical
  refine ⟨fun a => if a = 1 then if r then 0 else SignType.sign ε else
    if a = -1 then if r' then 0 else -SignType.sign ε else 0, ?_⟩
  filter_upwards [hct.eventually H, (hct.eventually (hβ.eventually hN)).and (hct.eventually hkX),
    (hcs.eventually (hβ.eventually hN)).and (hcs.eventually hkX), h.left_inv,
    hσX.eventually h.left_inv, hR, self_mem_nhdsWithin,
    hc.eventually (inter_mem hO self_mem_nhdsWithin)]
    with y hy ⟨hyN, hym⟩ ⟨hsN, hsm⟩ hy1 hs1 hyR hyX hyO
  obtain ⟨q1, q2, -⟩ := hσO _ hyO
  have e1 : κ (β (c y, n ⬝ᵥ (y.1 - x.1))) = y.1 := hy1
  have e2 : κ (β (c y, n ⬝ᵥ (σ x.1 (c y) - x.1))) = σ x.1 (c y) := by
    have hs1 : κ (![f (σ x.1 (c y), y.2) 0, f (σ x.1 (c y), y.2) 1, _], y.2) = _ := hs1
    rwa [q2] at hs1
  have hys := hsm.1 (e2.symm ▸ q1)
  have hyt := hym.1 (e1.symm ▸ hyX)
  have hyR : (κ (β (c y, n ⬝ᵥ (y.1 - x.1))), y.2) ∈ R ↔ f y 2 - f x 2 = 0 := by
    rw [e1, sub_eq_zero]
    exact hyR
  have e3 : f (σ x.1 (c y), y.2) 2 = f x 2 := congrFun q2 2
  have hsign {d : ℝ} (hd : 0 ≤ ε * d) (h0 : d ≠ 0) : SignType.sign d = SignType.sign ε := by
    have h1 := sign_pos (hd.lt_of_ne (mul_ne_zero hε h0).symm)
    rw [sign_mul] at h1
    exact (by decide : ∀ a b : SignType, a * b = 1 → b = a) _ _ h1
  rcases lt_trichotomy (n ⬝ᵥ (σ x.1 (c y) - x.1)) (n ⬝ᵥ (y.1 - x.1)) with hlt | heq | hgt
  · have h1 := hmono _ _ _ hsN hyN (h.subset y hyX) hys hyt hlt.le
    rw [e1, e2, e3, ← sub_nonneg, ← mul_sub] at h1
    have h2 := hyR.symm.trans (hy.1 hlt)
    rw [sign_pos (sub_pos.2 hlt), if_pos rfl]
    split_ifs with hr
    · rw [h2.2 hr, sign_zero]
    · exact hsign h1 (mt h2.1 hr)
  · have h1 : σ x.1 (c y) = y.1 := by rw [← e2, heq, e1]
    rw [heq, sub_self, sign_zero, if_neg (by decide), if_neg (by decide), sub_eq_zero.2, sign_zero]
    rw [← e3, h1]
  · have h1 := hmono _ _ _ hyN hsN (h.subset y hyX) hyt hys hgt.le
    rw [e1, e2, e3, ← sub_nonneg, ← mul_sub] at h1
    have h2 := hyR.symm.trans (hy.2 hgt)
    rw [sign_neg (sub_neg.2 hgt), if_neg (by decide), if_pos rfl]
    split_ifs with hr
    · rw [h2.2 hr, sign_zero]
    · rw [← neg_sub, Left.sign_neg, hsign h1 fun h0 => hr (h2.1 (neg_eq_zero.1 (by rwa [neg_sub])))]

end IsFibreChart

end HigherFusion.Region

end
