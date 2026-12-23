/-
Shrinking a locally flat disc inside itself by a homeomorphism of the ambient space.
-/
import Canon.Lemmas.Schoenflies.PartialGlue
import Canon.Lemmas.Surface.DiscClassification
import Mathlib.Analysis.Complex.Basic

/-!
# Shrinking a locally flat disc

Let `h` map the closed unit disc of `ℂ` into a Hausdorff space `M`, and suppose that the disc is
locally flat: near every point of the disc there is a chart of `M` with values in `ℝ × ℂ` in which
`h` is the inclusion `w ↦ (0, w)` (`Knot.IsDiscChart`).  Then the boundary circle of the disc can
be pushed into the disc, onto the image of an arbitrarily small round circle, by a homeomorphism
of `M` (`Knot.exists_homeomorph_shrink_disc`).

The homeomorphism is a finite composition of pushes, each supported in one chart.  In cylinder
coordinates `(y, u, t) ↦ (y, exp t • u)` of `ℝ × ℂ` a push lowers the logarithmic radius `t` by
an amount which depends continuously on the height `y` and on the direction `u`, and which
vanishes outside a small box; such a fibrewise monotone map is a homeomorphism
(`Knot.fibreHomeo`), and it is carried to the ambient space by the chart and extended by the
identity (`Knot.exists_homeomorph_conj`).  A Lebesgue number of the cover of the disc by the
charts bounds the size of the boxes: the circle is lowered from the level `-k Δ` to the level
`-(k + 1) Δ` by one push for each function of a partition of unity on the circle.

## Main definitions and results

* `Knot.IsDiscChart h χ N ε`: the chart `χ` flattens the disc `h` over the open set `N` of the
  plane, and its range contains the box `[-ε, ε] × N`.
* `Knot.fibreHomeo`: a fibrewise strictly increasing and onto map of `T × ℝ` as a homeomorphism.
* `Knot.exists_homeomorph_conj`: transport of a compactly supported homeomorphism by a chart.
* `Knot.exists_homeomorph_push`: one push, realized in a chart.
* `Knot.exists_homeomorph_shrink_disc`: the shrinking theorem.
-/

open Set Metric Topology

namespace Knot

section Chart

variable {M : Type*} [TopologicalSpace M]

/-- The chart `χ` of `M`, with values in `ℝ × ℂ`, flattens the disc `h` over the open subset `N`
of the plane: the range of `χ` contains the box `[-ε, ε] × N`; a point `h w` of the disc, `w` in
the closed unit disc, lies in the domain of `χ` exactly when `w ∈ N`; and then its coordinates
are `(0, w)`.  The set `N` need not lie in the closed unit disc. -/
def IsDiscChart (h : ℂ → M) (χ : OpenPartialHomeomorph M (ℝ × ℂ)) (N : Set ℂ) (ε : ℝ) : Prop :=
  0 < ε ∧ IsOpen N ∧ Icc (-ε) ε ×ˢ N ⊆ χ.target ∧
    (∀ w ∈ closedBall (0 : ℂ) 1, h w ∈ χ.source ↔ w ∈ N) ∧
    ∀ w ∈ closedBall (0 : ℂ) 1, w ∈ N → χ (h w) = (0, w)

end Chart

/-! ### Fibrewise monotone maps -/

section Fibre

variable {T : Type*} [TopologicalSpace T]

/-- A continuous map of `T × ℝ` to `ℝ` which is strictly increasing and onto in the real variable
gives a homeomorphism `(τ, t) ↦ (τ, F (τ, t))` of `T × ℝ`. -/
noncomputable def fibreHomeo (F : T × ℝ → ℝ) (hF : Continuous F)
    (hmono : ∀ τ, StrictMono fun t => F (τ, t))
    (hsurj : ∀ τ, Function.Surjective fun t => F (τ, t)) : T × ℝ ≃ₜ T × ℝ :=
  (Equiv.ofBijective (fun p : T × ℝ => (p.1, F p))
    ⟨fun p q hpq => by
      have h1 : p.1 = q.1 := (Prod.ext_iff.mp hpq).1
      have h2 : F p = F q := (Prod.ext_iff.mp hpq).2
      refine Prod.ext h1 ((hmono p.1).injective ?_)
      rw [h2, h1],
     fun q => by
      obtain ⟨t, ht⟩ := hsurj q.1 q.2
      exact ⟨(q.1, t), Prod.ext rfl ht⟩⟩).toHomeomorphOfContinuousOpen
    (continuous_fst.prodMk hF) (by
      rw [isOpenMap_iff_nhds_le]
      rintro ⟨τ₀, t₀⟩ U hU
      rw [Filter.mem_map] at hU
      obtain ⟨O, hO, V, hV, hOV⟩ := mem_nhds_prod_iff.mp hU
      obtain ⟨ε, hε, hεV⟩ := Metric.mem_nhds_iff.mp hV
      have ha : F (τ₀, t₀ - ε / 2) < F (τ₀, t₀) := hmono τ₀ (by linarith)
      have hb : F (τ₀, t₀) < F (τ₀, t₀ + ε / 2) := hmono τ₀ (by linarith)
      have hca : Continuous fun τ : T => F (τ, t₀ - ε / 2) :=
        hF.comp (continuous_id.prodMk continuous_const)
      have hcb : Continuous fun τ : T => F (τ, t₀ + ε / 2) :=
        hF.comp (continuous_id.prodMk continuous_const)
      obtain ⟨d₁, hd₁, hd₁'⟩ := exists_between ha
      obtain ⟨d₂, hd₂, hd₂'⟩ := exists_between hb
      have h1 : ∀ᶠ τ in 𝓝 τ₀, F (τ, t₀ - ε / 2) < d₁ :=
        hca.continuousAt.eventually (gt_mem_nhds hd₁)
      have h2 : ∀ᶠ τ in 𝓝 τ₀, d₂ < F (τ, t₀ + ε / 2) :=
        hcb.continuousAt.eventually (lt_mem_nhds hd₂')
      have hnhds : {τ | F (τ, t₀ - ε / 2) < d₁ ∧ d₂ < F (τ, t₀ + ε / 2) ∧ τ ∈ O} ×ˢ Ioo d₁ d₂ ∈
          𝓝 (τ₀, F (τ₀, t₀)) :=
        prod_mem_nhds (h1.and (h2.and hO)) (Ioo_mem_nhds hd₁' hd₂)
      refine Filter.mem_of_superset hnhds ?_
      rintro ⟨τ, v⟩ ⟨⟨hτ1, hτ2, hτO⟩, hv1, hv2⟩
      obtain ⟨t, ht⟩ := hsurj τ v
      have hta : t₀ - ε / 2 < t := (hmono τ).lt_iff_lt.mp (by
        change F (τ, t₀ - ε / 2) < F (τ, t)
        rw [show F (τ, t) = v from ht]
        exact hτ1.trans hv1)
      have htb : t < t₀ + ε / 2 := (hmono τ).lt_iff_lt.mp (by
        change F (τ, t) < F (τ, t₀ + ε / 2)
        rw [show F (τ, t) = v from ht]
        exact hv2.trans hτ2)
      have hmem : (τ, t) ∈ O ×ˢ V := by
        refine ⟨hτO, hεV ?_⟩
        rw [mem_ball, Real.dist_eq, abs_lt]
        constructor <;> linarith
      have := hOV hmem
      rw [mem_preimage] at this
      have heq : ((τ, t).1, F (τ, t)) = (τ, v) := Prod.ext rfl ht
      rw [← heq]
      exact this)

/-- The fibrewise homeomorphism acts as `(τ, t) ↦ (τ, F (τ, t))`. -/
theorem fibreHomeo_apply (F : T × ℝ → ℝ) (hF : Continuous F)
    (hmono : ∀ τ, StrictMono fun t => F (τ, t))
    (hsurj : ∀ τ, Function.Surjective fun t => F (τ, t)) (p : T × ℝ) :
    fibreHomeo F hF hmono hsurj p = (p.1, F p) := rfl

end Fibre

/-! ### The radial push -/

/-- A plateau function: `1` on `[-1, 0]`, `0` outside `(-3, 2)`, with slopes `± 1 / 2`. -/
noncomputable def plateau (s : ℝ) : ℝ := max 0 (min 1 (min ((s + 3) / 2) ((2 - s) / 2)))

/-- The plateau function is nonnegative. -/
theorem plateau_nonneg (s : ℝ) : 0 ≤ plateau s := le_max_left _ _

/-- The plateau function is at most one. -/
theorem plateau_le_one (s : ℝ) : plateau s ≤ 1 := max_le zero_le_one (min_le_left _ _)

/-- The plateau function is `1` on `[-1, 0]`. -/
theorem plateau_eq_one {s : ℝ} (h1 : -1 ≤ s) (h2 : s ≤ 0) : plateau s = 1 := by
  unfold plateau
  rw [min_eq_left (le_min (by linarith) (by linarith)), max_eq_right zero_le_one]

/-- The plateau function vanishes on `(-∞, -3]`. -/
theorem plateau_eq_zero_of_le {s : ℝ} (h : s ≤ -3) : plateau s = 0 := by
  unfold plateau
  exact max_eq_left ((min_le_right _ _).trans ((min_le_left _ _).trans (by linarith)))

/-- The plateau function vanishes on `[2, ∞)`. -/
theorem plateau_eq_zero_of_ge {s : ℝ} (h : 2 ≤ s) : plateau s = 0 := by
  unfold plateau
  exact max_eq_left ((min_le_right _ _).trans ((min_le_right _ _).trans (by linarith)))

/-- The plateau function is continuous. -/
theorem continuous_plateau : Continuous plateau := by
  unfold plateau
  fun_prop

/-- The plateau function is Lipschitz with constant `1 / 2`. -/
theorem abs_plateau_sub_le (s s' : ℝ) : |plateau s - plateau s'| ≤ |s - s'| / 2 := by
  unfold plateau
  refine (abs_max_sub_max_le_max _ _ _ _).trans (max_le (by simp; positivity) ?_)
  refine (abs_min_sub_min_le_max _ _ _ _).trans (max_le (by simp; positivity) ?_)
  refine (abs_min_sub_min_le_max _ _ _ _).trans (max_le ?_ ?_)
  · rw [show (s + 3) / 2 - (s' + 3) / 2 = (s - s') / 2 by ring, abs_div, abs_two]
  · rw [show (2 - s) / 2 - (2 - s') / 2 = -((s - s') / 2) by ring, abs_neg, abs_div, abs_two]

/-- The radial push in the logarithmic radius `t`: the levels `t` with `t / Δ + k ∈ [-1, 0]` move
down by `Δ * κ`, the levels outside `(-3, 2)` stay. -/
noncomputable def push (Δ k κ t : ℝ) : ℝ := t - Δ * κ * plateau (t / Δ + k)

/-- The push is continuous in the strength and the level. -/
theorem continuous_push {X : Type*} [TopologicalSpace X] (Δ k : ℝ) {κ t : X → ℝ}
    (hκ : Continuous κ) (ht : Continuous t) : Continuous fun x => push Δ k (κ x) (t x) := by
  unfold push
  exact ht.sub ((continuous_const.mul hκ).mul
    (continuous_plateau.comp ((ht.div_const _).add continuous_const)))

/-- A push of strength `κ ∈ [0, 1]` is strictly increasing. -/
theorem strictMono_push {Δ : ℝ} (hΔ : 0 < Δ) (k : ℝ) {κ : ℝ} (h0 : 0 ≤ κ) (h1 : κ ≤ 1) :
    StrictMono (push Δ k κ) := by
  intro t t' htt
  unfold push
  have hL := abs_plateau_sub_le (t' / Δ + k) (t / Δ + k)
  rw [show t' / Δ + k - (t / Δ + k) = (t' - t) / Δ by ring, abs_div, abs_of_pos hΔ,
    abs_of_pos (sub_pos.mpr htt)] at hL
  have hL' := (abs_le.mp hL).2
  have h2 : Δ * κ * (plateau (t' / Δ + k) - plateau (t / Δ + k)) ≤ (t' - t) / 2 := by
    calc Δ * κ * (plateau (t' / Δ + k) - plateau (t / Δ + k))
        ≤ Δ * κ * ((t' - t) / Δ / 2) :=
          mul_le_mul_of_nonneg_left hL' (mul_nonneg hΔ.le h0)
      _ = κ * ((t' - t) / 2) := by
          field_simp
      _ ≤ 1 * ((t' - t) / 2) :=
          mul_le_mul_of_nonneg_right h1 (by linarith)
      _ = (t' - t) / 2 := one_mul _
  nlinarith

/-- A push does not raise levels. -/
theorem push_le {Δ : ℝ} (hΔ : 0 < Δ) (k : ℝ) {κ : ℝ} (h0 : 0 ≤ κ) (t : ℝ) :
    push Δ k κ t ≤ t := by
  unfold push
  have := mul_nonneg (mul_nonneg hΔ.le h0) (plateau_nonneg (t / Δ + k))
  linarith

/-- A push fixes the levels below its window. -/
theorem push_of_le {Δ : ℝ} (hΔ : 0 < Δ) (k κ : ℝ) {t : ℝ} (ht : t ≤ (-k - 3) * Δ) :
    push Δ k κ t = t := by
  unfold push
  rw [plateau_eq_zero_of_le, mul_zero, sub_zero]
  rw [div_add' _ _ _ hΔ.ne', div_le_iff₀ hΔ]
  linarith

/-- A push fixes the levels above its window. -/
theorem push_of_ge {Δ : ℝ} (hΔ : 0 < Δ) (k κ : ℝ) {t : ℝ} (ht : (2 - k) * Δ ≤ t) :
    push Δ k κ t = t := by
  unfold push
  rw [plateau_eq_zero_of_ge, mul_zero, sub_zero]
  rw [div_add' _ _ _ hΔ.ne', le_div_iff₀ hΔ]
  linarith

/-- A push of strength zero is the identity. -/
theorem push_zero (Δ k t : ℝ) : push Δ k 0 t = t := by
  unfold push
  ring

/-- On the plateau the push lowers the level by `Δ * κ`. -/
theorem push_of_mem (Δ k κ : ℝ) {t : ℝ} (h1 : -1 ≤ t / Δ + k)
    (h2 : t / Δ + k ≤ 0) : push Δ k κ t = t - Δ * κ := by
  unfold push
  rw [plateau_eq_one h1 h2, mul_one]

/-- A push of strength `κ ∈ [0, 1]` is onto. -/
theorem surjective_push {Δ : ℝ} (hΔ : 0 < Δ) (k : ℝ) {κ : ℝ} :
    Function.Surjective (push Δ k κ) := by
  intro v
  have hc : Continuous (push Δ k κ) := continuous_push Δ k continuous_const continuous_id
  have h1 : push Δ k κ (min v ((-k - 3) * Δ)) = min v ((-k - 3) * Δ) :=
    push_of_le hΔ k κ (min_le_right _ _)
  have h2 : push Δ k κ (max v ((2 - k) * Δ)) = max v ((2 - k) * Δ) :=
    push_of_ge hΔ k κ (le_max_right _ _)
  have hab : min v ((-k - 3) * Δ) ≤ max v ((2 - k) * Δ) :=
    (min_le_left _ _).trans (le_max_left _ _)
  obtain ⟨t, -, ht⟩ := intermediate_value_Icc hab hc.continuousOn
    (show v ∈ Icc (push Δ k κ (min v ((-k - 3) * Δ))) (push Δ k κ (max v ((2 - k) * Δ))) by
      rw [h1, h2]
      exact ⟨min_le_left _ _, le_max_left _ _⟩)
  exact ⟨t, ht⟩

/-! ### Transport of a compactly supported homeomorphism through a chart -/

section Transport

variable {X Z : Type*} [TopologicalSpace X] [TopologicalSpace Z]

/-- A bijection which fixes every point off a set maps the set into itself. -/
theorem mapsTo_of_eq_off (P : Z ≃ₜ Z) {C : Set Z} (hP : ∀ z, z ∉ C → P z = z) : MapsTo P C C := by
  intro z hz
  by_contra hPz
  have h1 : P z = z := P.injective (hP (P z) hPz)
  rw [h1] at hPz
  exact hPz hz

/-- The inverse of a homeomorphism which fixes every point off a set fixes these points too. -/
theorem symm_eq_off (P : Z ≃ₜ Z) {C : Set Z} (hP : ∀ z, z ∉ C → P z = z) :
    ∀ z, z ∉ C → P.symm z = z := fun z hz => by
  rw [Homeomorph.symm_apply_eq, hP z hz]

/-- A homeomorphism `P` of the model which fixes every point off a compact subset `C` of the
range of a chart `χ` of a Hausdorff space `X` is carried by the chart to a homeomorphism of `X`:
it is `χ⁻¹ ∘ P ∘ χ` on the domain of the chart and the identity elsewhere. -/
theorem exists_homeomorph_conj [T2Space X] (χ : OpenPartialHomeomorph X Z) (P : Z ≃ₜ Z)
    {C : Set Z} (hC : IsCompact C) (hCt : C ⊆ χ.target) (hP : ∀ z, z ∉ C → P z = z) :
    ∃ Θ : X ≃ₜ X, (∀ x ∈ χ.source, Θ x = χ.symm (P (χ x))) ∧ ∀ x, x ∉ χ.source → Θ x = x := by
  have hPC := mapsTo_of_eq_off P hP
  have hPC' := mapsTo_of_eq_off P.symm (symm_eq_off P hP)
  have hK : IsClosed (χ.symm '' C) :=
    (hC.image_of_continuousOn (χ.continuousOn_symm.mono hCt)).isClosed
  have hKχ : ∀ x ∈ χ.symm '' C, x ∈ χ.source ∧ χ x ∈ C := by
    rintro _ ⟨c, hc, rfl⟩
    exact ⟨χ.map_target (hCt hc), by rwa [χ.right_inv (hCt hc)]⟩
  have hnK : ∀ x ∈ χ.source, χ x ∉ C → x ∉ χ.symm '' C := fun x _ hx hxK => hx (hKχ x hxK).2
  obtain ⟨σ, hσ1, hσ2, -⟩ := Schoenflies.exists_homeomorph_of_eq_id_off
    (Schoenflies.conjHomeo χ P) hK
    (fun x hx => Schoenflies.mem_conjHomeo_source.mpr
      ⟨(hKχ x hx).1, hCt (hPC (hKχ x hx).2)⟩)
    (fun x hx => Schoenflies.mem_conjHomeo_target.mpr
      ⟨(hKχ x hx).1, hCt (hPC' (hKχ x hx).2)⟩)
    (fun x hx => by
      rw [Schoenflies.conjHomeo_apply]
      exact mem_image_of_mem _ (hPC (hKχ x hx).2))
    (fun x hx hxK => by
      have hxs : x ∈ χ.source := (Schoenflies.mem_conjHomeo_source.mp hx).1
      have hxC : χ x ∉ C := fun h => hxK ⟨χ x, h, χ.left_inv hxs⟩
      rw [Schoenflies.conjHomeo_apply, hP _ hxC, χ.left_inv hxs])
  refine ⟨σ, fun x hx => ?_, fun x hx => hσ2 x fun hxK => hx (hKχ x hxK).1⟩
  by_cases hxC : χ x ∈ C
  · have hxs : x ∈ (Schoenflies.conjHomeo χ P).source :=
      Schoenflies.mem_conjHomeo_source.mpr ⟨hx, hCt (hPC hxC)⟩
    rw [hσ1 x hxs, Schoenflies.conjHomeo_apply]
  · rw [hσ2 x (hnK x hx hxC), hP _ hxC, χ.left_inv hx]

end Transport

/-! ### One push, realized in a chart -/

section Elementary

variable {M : Type*} [TopologicalSpace M]

/-- Cylinder coordinates on `ℝ × ℂ` off the axis: height, direction and logarithmic radius. -/
noncomputable def cyl (x : (ℝ × sphere (0 : ℂ) 1) × ℝ) : ℝ × ℂ :=
  (x.1.1, Real.exp x.2 • (x.1.2 : ℂ))

/-- Cylinder coordinates are an open embedding. -/
theorem isOpenEmbedding_cyl : IsOpenEmbedding cyl := by
  have h1 : IsOpenEmbedding (Prod.map (id : ℝ → ℝ)
      fun q : sphere (0 : ℂ) 1 × ℝ => Real.exp q.2 • (q.1 : ℂ)) :=
    IsOpenEmbedding.id.prodMap Schoenflies.isOpenEmbedding_exp_smul
  exact h1.comp (Homeomorph.prodAssoc ℝ (sphere (0 : ℂ) 1) ℝ).isOpenEmbedding

/-- **One push.**  Let `χ` flatten the disc `h` over `N`, let `μ` be a continuous function on the
unit circle with values in `[0, 1]` which vanishes off the closed set `S`, and suppose that the
sector over `S` between the logarithmic radii `(-k - 3) Δ` and `(2 - k) Δ` lies in `N`.  Then a
homeomorphism of the ambient space moves every point `h (exp t • u)` of the disc to
`h (exp t' • u)`, where `t'` is the push of `t` of strength `μ u`. -/
theorem exists_homeomorph_push [T2Space M] {h : ℂ → M} {χ : OpenPartialHomeomorph M (ℝ × ℂ)}
    {N : Set ℂ} {ε : ℝ} (hχ : IsDiscChart h χ N ε) {μ : sphere (0 : ℂ) 1 → ℝ}
    (hμ : Continuous μ) (hμ0 : ∀ u, 0 ≤ μ u) (hμ1 : ∀ u, μ u ≤ 1)
    {S : Set (sphere (0 : ℂ) 1)} (hS : IsClosed S) (hμS : ∀ u, u ∉ S → μ u = 0) {Δ : ℝ}
    (hΔ : 0 < Δ) (k : ℝ)
    (hN : ∀ u ∈ S, ∀ t ∈ Icc ((-k - 3) * Δ) ((2 - k) * Δ), Real.exp t • (u : ℂ) ∈ N) :
    ∃ Θ : M ≃ₜ M, ∀ (u : sphere (0 : ℂ) 1) (t : ℝ), t ≤ 0 →
      Θ (h (Real.exp t • (u : ℂ))) = h (Real.exp (push Δ k (μ u) t) • (u : ℂ)) := by
  obtain ⟨hε, -, hbox, hsrc, hval⟩ := hχ
  -- the cut-off in the height
  have hlam0 : ∀ y : ℝ, 0 ≤ max 0 (1 - |y| / ε) := fun y => le_max_left _ _
  have hlam1 : ∀ y : ℝ, max 0 (1 - |y| / ε) ≤ 1 := fun y =>
    max_le zero_le_one (sub_le_self _ (div_nonneg (abs_nonneg y) hε.le))
  have hlamz : max 0 (1 - |(0 : ℝ)| / ε) = 1 := by simp
  have hlamo : ∀ y : ℝ, y ∉ Icc (-ε) ε → max 0 (1 - |y| / ε) = 0 := fun y hy => by
    refine max_eq_left ?_
    have : ε < |y| := by
      by_contra hle
      exact hy (abs_le.mp (not_lt.mp hle))
    have : 1 < |y| / ε := (one_lt_div hε).mpr this
    exact sub_nonpos.2 this.le
  -- the fibrewise push in cylinder coordinates
  let F : (ℝ × sphere (0 : ℂ) 1) × ℝ → ℝ := fun x =>
    push Δ k (μ x.1.2 * max 0 (1 - |x.1.1| / ε)) x.2
  have hF : Continuous F :=
    continuous_push Δ k ((hμ.comp (continuous_snd.comp continuous_fst)).mul (by fun_prop))
      continuous_snd
  have hmono : ∀ τ : ℝ × sphere (0 : ℂ) 1, StrictMono fun t => F (τ, t) := fun τ =>
    strictMono_push hΔ k (mul_nonneg (hμ0 τ.2) (hlam0 τ.1))
      (mul_le_one₀ (hμ1 τ.2) (hlam0 τ.1) (hlam1 τ.1))
  have hsurj : ∀ τ : ℝ × sphere (0 : ℂ) 1, Function.Surjective fun t => F (τ, t) := fun τ =>
    surjective_push hΔ k (κ := μ τ.2 * max 0 (1 - |τ.1| / ε))
  have hCW : IsCompact ((Icc (-ε) ε ×ˢ S) ×ˢ Icc ((-k - 3) * Δ) ((2 - k) * Δ) :
      Set ((ℝ × sphere (0 : ℂ) 1) × ℝ)) := (isCompact_Icc.prod hS.isCompact).prod isCompact_Icc
  have hfix : ∀ x : (ℝ × sphere (0 : ℂ) 1) × ℝ,
      x ∉ (Icc (-ε) ε ×ˢ S) ×ˢ Icc ((-k - 3) * Δ) ((2 - k) * Δ) →
      fibreHomeo F hF hmono hsurj x = x := by
    rintro ⟨⟨y, u⟩, t⟩ hx
    rw [fibreHomeo_apply]
    refine Prod.ext rfl ?_
    change push Δ k (μ u * max 0 (1 - |y| / ε)) t = t
    by_cases hy : y ∈ Icc (-ε) ε
    · by_cases hu : u ∈ S
      · have ht : t ∉ Icc ((-k - 3) * Δ) ((2 - k) * Δ) := fun ht => hx ⟨⟨hy, hu⟩, ht⟩
        rcases le_or_gt t ((-k - 3) * Δ) with h1 | h1
        · exact push_of_le hΔ k _ h1
        · refine push_of_ge hΔ k _ (le_of_lt ?_)
          by_contra h2
          exact ht ⟨h1.le, not_lt.mp h2⟩
      · rw [hμS u hu, zero_mul, push_zero]
    · rw [hlamo y hy, mul_zero, push_zero]
  -- transport to `ℝ × ℂ`
  obtain ⟨P, hP1, hP2⟩ := exists_homeomorph_conj
    (isOpenEmbedding_cyl.toOpenPartialHomeomorph cyl).symm (fibreHomeo F hF hmono hsurj) hCW
    (fun x _ => by simp) hfix
  have hPcyl : ∀ x, P (cyl x) = cyl (fibreHomeo F hF hmono hsurj x) := fun x => by
    have hx : (isOpenEmbedding_cyl.toOpenPartialHomeomorph cyl).symm (cyl x) = x :=
      (isOpenEmbedding_cyl.toOpenPartialHomeomorph cyl).left_inv (by simp)
    rw [hP1 (cyl x) (by simp), hx]
    rfl
  have hCZ : IsCompact (cyl '' ((Icc (-ε) ε ×ˢ S) ×ˢ Icc ((-k - 3) * Δ) ((2 - k) * Δ))) :=
    hCW.image isOpenEmbedding_cyl.continuous
  have hPZ : ∀ z, z ∉ cyl '' ((Icc (-ε) ε ×ˢ S) ×ˢ Icc ((-k - 3) * Δ) ((2 - k) * Δ)) →
      P z = z := by
    intro z hz
    by_cases hzr : z ∈ range cyl
    · obtain ⟨x, rfl⟩ := hzr
      rw [hPcyl, hfix x fun hx => hz (mem_image_of_mem _ hx)]
    · exact hP2 z (by simpa using hzr)
  have hCZN : cyl '' ((Icc (-ε) ε ×ˢ S) ×ˢ Icc ((-k - 3) * Δ) ((2 - k) * Δ)) ⊆
      Icc (-ε) ε ×ˢ N := by
    rintro _ ⟨⟨⟨y, u⟩, t⟩, ⟨⟨hy, hu⟩, ht⟩, rfl⟩
    exact ⟨hy, hN u hu t ht⟩
  -- transport to `M`
  obtain ⟨Θ, hΘ1, hΘ2⟩ := exists_homeomorph_conj χ P hCZ (hCZN.trans hbox) hPZ
  refine ⟨Θ, fun u t ht => ?_⟩
  have hnorm : ∀ s : ℝ, ‖Real.exp s • (u : ℂ)‖ = Real.exp s := fun s => by
    rw [norm_smul, mem_sphere_zero_iff_norm.1 u.2, mul_one, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos s)]
  have hw : Real.exp t • (u : ℂ) ∈ closedBall (0 : ℂ) 1 := by
    rw [mem_closedBall_zero_iff, hnorm]
    exact Real.exp_le_one_iff.mpr ht
  have ht' : push Δ k (μ u) t ≤ 0 := (push_le hΔ k (hμ0 u) t).trans ht
  have hw' : Real.exp (push Δ k (μ u) t) • (u : ℂ) ∈ closedBall (0 : ℂ) 1 := by
    rw [mem_closedBall_zero_iff, hnorm]
    exact Real.exp_le_one_iff.mpr ht'
  have hPw : P (0, Real.exp t • (u : ℂ)) = (0, Real.exp (push Δ k (μ u) t) • (u : ℂ)) := by
    have h1 : (0, Real.exp t • (u : ℂ)) = cyl ((0, u), t) := rfl
    rw [h1, hPcyl, fibreHomeo_apply]
    change cyl ((0, u), push Δ k (μ u * max 0 (1 - |(0 : ℝ)| / ε)) t) = _
    rw [hlamz, mul_one]
    rfl
  by_cases hwN : Real.exp t • (u : ℂ) ∈ N
  · have hw'N : Real.exp (push Δ k (μ u) t) • (u : ℂ) ∈ N := by
      by_cases hC : (0, Real.exp t • (u : ℂ)) ∈
          cyl '' ((Icc (-ε) ε ×ˢ S) ×ˢ Icc ((-k - 3) * Δ) ((2 - k) * Δ))
      · have := hCZN (mapsTo_of_eq_off P hPZ hC)
        rw [hPw] at this
        exact this.2
      · have := hPZ _ hC
        rw [hPw] at this
        have h2 : Real.exp (push Δ k (μ u) t) • (u : ℂ) = Real.exp t • (u : ℂ) :=
          congrArg Prod.snd this
        rw [h2]
        exact hwN
    rw [hΘ1 _ ((hsrc _ hw).mpr hwN), hval _ hw hwN, hPw, ← hval _ hw' hw'N,
      χ.left_inv ((hsrc _ hw').mpr hw'N)]
  · have hC : (0, Real.exp t • (u : ℂ)) ∉
        cyl '' ((Icc (-ε) ε ×ˢ S) ×ˢ Icc ((-k - 3) * Δ) ((2 - k) * Δ)) :=
      fun hC => hwN (hCZN hC).2
    have := hPZ _ hC
    rw [hPw] at this
    have h2 : Real.exp (push Δ k (μ u) t) • (u : ℂ) = Real.exp t • (u : ℂ) :=
      congrArg Prod.snd this
    rw [hΘ2 _ fun hh => hwN ((hsrc _ hw).mp hh), h2]

end Elementary

/-! ### The shrinking theorem -/

section Shrink

variable {M : Type*} [TopologicalSpace M]

/-- One push applied to a radial graph over the unit circle.  If a homeomorphism of the ambient
space carries the boundary circle of the disc `h` onto the curve `u ↦ h (exp (ℓ u) • u)`, whose
levels `ℓ u ≤ 0` lie on the plateau of a push which is realized in a chart, then another one
carries it onto the curve with the levels `ℓ u - Δ * μ u`. -/
theorem exists_homeomorph_push_graph [T2Space M] {h : ℂ → M}
    {χ : OpenPartialHomeomorph M (ℝ × ℂ)} {N : Set ℂ} {ε : ℝ} (hχ : IsDiscChart h χ N ε)
    {μ : sphere (0 : ℂ) 1 → ℝ} (hμ : Continuous μ) (hμ0 : ∀ u, 0 ≤ μ u) (hμ1 : ∀ u, μ u ≤ 1)
    {S : Set (sphere (0 : ℂ) 1)} (hS : IsClosed S) (hμS : ∀ u, u ∉ S → μ u = 0) {Δ : ℝ}
    (hΔ : 0 < Δ) (k : ℝ)
    (hN : ∀ u ∈ S, ∀ t ∈ Icc ((-k - 3) * Δ) ((2 - k) * Δ), Real.exp t • (u : ℂ) ∈ N)
    {ℓ : sphere (0 : ℂ) 1 → ℝ} (hℓ0 : ∀ u, ℓ u ≤ 0) (hℓ1 : ∀ u, -1 ≤ ℓ u / Δ + k)
    (hℓ2 : ∀ u, ℓ u / Δ + k ≤ 0)
    (hreal : ∃ Θ : M ≃ₜ M, ∀ u : sphere (0 : ℂ) 1,
      Θ (h (u : ℂ)) = h (Real.exp (ℓ u) • (u : ℂ))) :
    ∃ Θ : M ≃ₜ M, ∀ u : sphere (0 : ℂ) 1,
      Θ (h (u : ℂ)) = h (Real.exp (ℓ u - Δ * μ u) • (u : ℂ)) := by
  obtain ⟨Θ, hΘ⟩ := hreal
  obtain ⟨Θ', hΘ'⟩ := exists_homeomorph_push hχ hμ hμ0 hμ1 hS hμS hΔ k hN
  refine ⟨Θ.trans Θ', fun u => ?_⟩
  rw [Homeomorph.trans_apply, hΘ u, hΘ' u (ℓ u) (hℓ0 u), push_of_mem Δ k (μ u) (hℓ1 u) (hℓ2 u)]

/-- **Shrinking a locally flat disc.**  Let `h` map the closed unit disc of `ℂ` into a Hausdorff
space, and suppose that every point of the disc has a flattening chart.  Then for every `ε₀ > 0`
some homeomorphism of the ambient space carries the boundary circle of the disc radially onto
the image of a round circle of radius less than `ε₀`: it maps `h u` to `h (r • u)` for all `u` of
the unit circle. -/
theorem exists_homeomorph_shrink_disc [T2Space M] {h : ℂ → M}
    (hLF : ∀ z ∈ closedBall (0 : ℂ) 1, ∃ χ N ε, z ∈ N ∧ IsDiscChart h χ N ε) {ε₀ : ℝ}
    (hε₀ : 0 < ε₀) :
    ∃ r : ℝ, 0 < r ∧ r < ε₀ ∧ ∃ Θ : M ≃ₜ M, ∀ u : ℂ, ‖u‖ = 1 → Θ (h u) = h (r • u) := by
  have hLF' : ∀ z : closedBall (0 : ℂ) 1, ∃ χ N ε, (z : ℂ) ∈ N ∧ IsDiscChart h χ N ε :=
    fun z => hLF z z.2
  choose χ N ε hzN hchart using hLF'
  -- a Lebesgue number of the cover by the chart domains
  obtain ⟨δ, hδ, hleb⟩ := lebesgue_number_lemma_of_metric (isCompact_closedBall (0 : ℂ) 1)
    (c := fun z : closedBall (0 : ℂ) 1 => N z) (fun z => (hchart z).2.1)
    (fun z hz => mem_iUnion.mpr ⟨⟨z, hz⟩, hzN ⟨z, hz⟩⟩)
  -- the size of the radial steps and of the angular pieces
  obtain ⟨Δ, hΔ, hΔ3, hΔδ⟩ : ∃ Δ : ℝ, 0 < Δ ∧ Δ ≤ 1 / 3 ∧ Δ ≤ δ / 20 :=
    ⟨min (1 / 3) (δ / 20), lt_min (by norm_num) (by positivity), min_le_left _ _,
      min_le_right _ _⟩
  have hd : 0 < δ / 3 := by positivity
  obtain ⟨t, -, htfin, htcov⟩ := finite_cover_balls_of_compact
    (isCompact_univ : IsCompact (univ : Set (sphere (0 : ℂ) 1))) hd
  -- a partition of unity on the circle by tent functions
  let τ : sphere (0 : ℂ) 1 → sphere (0 : ℂ) 1 → ℝ := fun v u => max 0 (δ / 3 - dist u v)
  have hτ0 : ∀ v u, 0 ≤ τ v u := fun v u => le_max_left _ _
  have hτc : ∀ v, Continuous (τ v) := fun v =>
    continuous_const.max (continuous_const.sub (continuous_id.dist continuous_const))
  have hσpos : ∀ u, 0 < ∑ v ∈ htfin.toFinset, τ v u := fun u => by
    have hu : u ∈ ⋃ x ∈ t, ball x (δ / 3) := htcov (mem_univ u)
    simp only [mem_iUnion, exists_prop] at hu
    obtain ⟨v, hv, huv⟩ := hu
    refine Finset.sum_pos' (fun v _ => hτ0 v u) ⟨v, htfin.mem_toFinset.mpr hv, ?_⟩
    exact lt_max_of_lt_right (sub_pos.mpr (mem_ball.mp huv))
  let μ : sphere (0 : ℂ) 1 → sphere (0 : ℂ) 1 → ℝ := fun v u =>
    τ v u / ∑ v' ∈ htfin.toFinset, τ v' u
  have hμc : ∀ v, Continuous (μ v) := fun v =>
    (hτc v).div (continuous_finsetSum _ fun v' _ => hτc v') fun u => (hσpos u).ne'
  have hμ0 : ∀ v u, 0 ≤ μ v u := fun v u => div_nonneg (hτ0 v u) (hσpos u).le
  have hμ1 : ∀ v ∈ htfin.toFinset, ∀ u, μ v u ≤ 1 := fun v hv u =>
    (div_le_one (hσpos u)).mpr
      (Finset.single_le_sum (f := fun v' => τ v' u) (fun v' _ => hτ0 v' u) hv)
  have hμS : ∀ v u, u ∉ closedBall v (δ / 3) → μ v u = 0 := fun v u hu => by
    have h1 : τ v u = 0 := max_eq_left (by
      have : δ / 3 < dist u v := by
        by_contra hle
        exact hu (mem_closedBall.mpr (not_lt.mp hle))
      exact sub_nonpos.2 this.le)
    change τ v u / _ = 0
    rw [h1, zero_div]
  have hμsum : ∀ u, ∑ v ∈ htfin.toFinset, μ v u = 1 := fun u => by
    change ∑ v ∈ htfin.toFinset, τ v u / _ = 1
    rw [← Finset.sum_div, div_self (hσpos u).ne']
  have hμle : ∀ J : Finset (sphere (0 : ℂ) 1), J ⊆ htfin.toFinset → ∀ u,
      ∑ v ∈ J, μ v u ≤ 1 := fun J hJ u =>
    (Finset.sum_le_sum_of_subset_of_nonneg hJ fun v _ _ => hμ0 v u).trans (hμsum u).le
  -- every sector of a step lies in one chart
  have hbox : ∀ (k : ℕ) (v : sphere (0 : ℂ) 1), ∃ z : closedBall (0 : ℂ) 1,
      ∀ u ∈ closedBall v (δ / 3), ∀ s ∈ Icc ((-(k : ℝ) - 3) * Δ) ((2 - (k : ℝ)) * Δ),
        Real.exp s • (u : ℂ) ∈ N z := by
    intro k v
    have hv1 : ‖(v : ℂ)‖ = 1 := mem_sphere_zero_iff_norm.1 v.2
    have hk0 : Real.exp (-(k : ℝ) * Δ) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [Nat.cast_nonneg (α := ℝ) k])
    have hx : Real.exp (-(k : ℝ) * Δ) • (v : ℂ) ∈ closedBall (0 : ℂ) 1 := by
      rw [mem_closedBall_zero_iff, norm_smul, hv1, mul_one, Real.norm_eq_abs,
        abs_of_pos (Real.exp_pos _)]
      exact hk0
    obtain ⟨z, hz⟩ := hleb _ hx
    refine ⟨z, fun u hu s hs => hz ?_⟩
    have hu1 : ‖(u : ℂ)‖ = 1 := mem_sphere_zero_iff_norm.1 u.2
    have huv : ‖(u : ℂ) - (v : ℂ)‖ ≤ δ / 3 := by
      have := mem_closedBall.mp hu
      rwa [Subtype.dist_eq, dist_eq_norm] at this
    have hs1 : |s + (k : ℝ) * Δ| ≤ 3 * Δ := by
      rw [abs_le]
      constructor <;> nlinarith [hs.1, hs.2]
    have hexp : |Real.exp s - Real.exp (-(k : ℝ) * Δ)| ≤ 6 * Δ := by
      have h1 : Real.exp s - Real.exp (-(k : ℝ) * Δ) =
          Real.exp (-(k : ℝ) * Δ) * (Real.exp (s + (k : ℝ) * Δ) - 1) := by
        rw [mul_sub, ← Real.exp_add, mul_one]
        congr 2
        ring
      rw [h1, abs_mul, abs_of_pos (Real.exp_pos _)]
      have h2 := Real.abs_exp_sub_one_le (x := s + (k : ℝ) * Δ) (hs1.trans (by linarith))
      calc Real.exp (-(k : ℝ) * Δ) * |Real.exp (s + (k : ℝ) * Δ) - 1|
          ≤ 1 * (2 * |s + (k : ℝ) * Δ|) :=
            mul_le_mul hk0 h2 (abs_nonneg _) zero_le_one
        _ ≤ 6 * Δ := by linarith
    rw [mem_ball, dist_eq_norm]
    have hsplit : Real.exp s • (u : ℂ) - Real.exp (-(k : ℝ) * Δ) • (v : ℂ) =
        (Real.exp s - Real.exp (-(k : ℝ) * Δ)) • (u : ℂ) +
          Real.exp (-(k : ℝ) * Δ) • ((u : ℂ) - (v : ℂ)) := by
      rw [sub_smul, smul_sub]
      abel
    rw [hsplit]
    calc ‖(Real.exp s - Real.exp (-(k : ℝ) * Δ)) • (u : ℂ) +
          Real.exp (-(k : ℝ) * Δ) • ((u : ℂ) - (v : ℂ))‖
        ≤ ‖(Real.exp s - Real.exp (-(k : ℝ) * Δ)) • (u : ℂ)‖ +
          ‖Real.exp (-(k : ℝ) * Δ) • ((u : ℂ) - (v : ℂ))‖ := norm_add_le _ _
      _ = |Real.exp s - Real.exp (-(k : ℝ) * Δ)| +
          Real.exp (-(k : ℝ) * Δ) * ‖(u : ℂ) - (v : ℂ)‖ := by
        rw [norm_smul, norm_smul, hu1, mul_one, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_pos (Real.exp_pos _)]
      _ ≤ 6 * Δ + 1 * (δ / 3) :=
        add_le_add hexp (mul_le_mul hk0 huv (norm_nonneg _) zero_le_one)
      _ < δ := by linarith
  -- the levels `-k Δ` are reached one after the other
  have hlevel : ∀ k : ℕ, ∃ Θ : M ≃ₜ M, ∀ u : sphere (0 : ℂ) 1,
      Θ (h (u : ℂ)) = h (Real.exp (-(k : ℝ) * Δ) • (u : ℂ)) := by
    intro k
    induction k with
    | zero => exact ⟨Homeomorph.refl M, fun u => by simp⟩
    | succ k ih =>
      -- within a step, the angular pieces are pushed one after the other
      have hpieces : ∀ J : Finset (sphere (0 : ℂ) 1), J ⊆ htfin.toFinset →
          ∃ Θ : M ≃ₜ M, ∀ u : sphere (0 : ℂ) 1, Θ (h (u : ℂ)) =
            h (Real.exp (-(k : ℝ) * Δ - Δ * ∑ v ∈ J, μ v u) • (u : ℂ)) := by
        intro J
        induction J using Finset.induction_on with
        | empty =>
          intro _
          obtain ⟨Θ, hΘ⟩ := ih
          exact ⟨Θ, fun u => by simpa using hΘ u⟩
        | insert v J hvJ ihJ =>
          intro hJ
          have hv : v ∈ htfin.toFinset := hJ (Finset.mem_insert_self v J)
          have hJ' : J ⊆ htfin.toFinset := (Finset.subset_insert v J).trans hJ
          have hsum0 : ∀ u, 0 ≤ ∑ v' ∈ J, μ v' u := fun u =>
            Finset.sum_nonneg fun v' _ => hμ0 v' u
          obtain ⟨z, hz⟩ := hbox k v
          obtain ⟨Θ, hΘ⟩ := exists_homeomorph_push_graph (hchart z) (hμc v) (hμ0 v) (hμ1 v hv)
            (isClosed_closedBall (x := v) (ε := δ / 3)) (hμS v) hΔ (k : ℝ) hz
            (ℓ := fun u => -(k : ℝ) * Δ - Δ * ∑ v' ∈ J, μ v' u)
            (fun u => by nlinarith [hsum0 u, Nat.cast_nonneg (α := ℝ) k])
            (fun u => by
              have : (-(k : ℝ) * Δ - Δ * ∑ v' ∈ J, μ v' u) / Δ + k = -∑ v' ∈ J, μ v' u := by
                field_simp
                ring
              rw [this]
              exact neg_le_neg (hμle J hJ' u))
            (fun u => by
              have : (-(k : ℝ) * Δ - Δ * ∑ v' ∈ J, μ v' u) / Δ + k = -∑ v' ∈ J, μ v' u := by
                field_simp
                ring
              rw [this]
              exact neg_nonpos.2 (hsum0 u))
            (ihJ hJ')
          refine ⟨Θ, fun u => ?_⟩
          rw [hΘ u, Finset.sum_insert hvJ]
          congr 3
          ring
      obtain ⟨Θ, hΘ⟩ := hpieces htfin.toFinset (Finset.Subset.refl _)
      refine ⟨Θ, fun u => ?_⟩
      rw [hΘ u, hμsum u]
      congr 3
      push_cast
      ring
  -- a level below `log ε₀`
  obtain ⟨m, hm⟩ := exists_nat_gt (-Real.log ε₀ / Δ)
  obtain ⟨Θ, hΘ⟩ := hlevel m
  refine ⟨Real.exp (-(m : ℝ) * Δ), Real.exp_pos _, ?_, Θ, fun u hu => ?_⟩
  · rw [← Real.lt_log_iff_exp_lt hε₀]
    rw [div_lt_iff₀ hΔ] at hm
    linarith
  · exact hΘ ⟨u, mem_sphere_zero_iff_norm.2 hu⟩

end Shrink

end Knot
