/-
Uniqueness of tubular neighbourhoods of a link by homeomorphisms that are radial along the tubes.
-/
import Canon.Lemmas.Knot.TubeRadial
import Canon.Lemmas.Knot.TubeUnique

/-!
# Uniqueness of tubes by radial homeomorphisms

The three homeomorphisms that carry the solid tori of a tube `T` of a link onto those of another
tube `T'` (see `Knot.Tube.exists_homeomorph_solidTorus`) are radial along `T`, `T'` and `T'`: each
of them moves the points of a tube along the rays of its discs and fixes the points outside the
image of the tube.  This file records that fact, which is what is needed to follow the homotopy
classes of curves on the boundary tori through the comparison of two tubes.

The statements `Knot.Tube.exists_homeomorph_isRadial_radialOf`,
`Knot.Tube.exists_homeomorph_isRadial_shrink` and `Knot.Tube.exists_homeomorph_isRadial_compare`
are the statements `Knot.Tube.exists_homeomorph_radialOf`, `Knot.Tube.exists_homeomorph_shrink`
and `Knot.Tube.exists_homeomorph_compare` of `Canon.Lemmas.Knot.TubeUnique` with the clause that
the homeomorphism is radial in place of the clause that it fixes the link, which it implies
(`Knot.Tube.IsRadial.apply_link`); their proofs follow the proofs given there.

## Main statements

* `Knot.Tube.isRadial_of_eq_fibrePush_radialOf`: the fibrewise push of a tube by radial maps of
  the plane is radial along the tube.
* `Knot.Tube.exists_homeomorph_isRadial`: for two tubes `T`, `T'` of a link, radial
  homeomorphisms `A` along `T` and `B`, `C` along `T'` such that `A` and `C` shrink the solid
  tori of `T` and of `T'` and `B` carries the shrunk solid tori of `T` onto those of `T'`.
-/

open scoped Manifold ContDiff Topology
open Set Metric

namespace Knot.Tube

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {n : ℕ}
  {L : Link (𝓡 3) M n}

/-- A map of the ambient manifold that agrees with the fibrewise push of a tube by the radial
maps of the plane with profiles `P i t`, periodic in the circle coordinate `t`, vanishing at the
origin and strictly increasing along every ray, is radial along the tube. -/
theorem isRadial_of_eq_fibrePush_radialOf (T : Tube L) {P : Fin n → ℝ → ℂ → ℝ}
    (hper : ∀ i t w, P i (t + 2 * Real.pi) w = P i t w) (h0 : ∀ i t, P i t 0 = 0)
    (hmono : ∀ i t w, w ≠ 0 → StrictMonoOn (fun s : ℝ => P i t (s • w)) (Ici 0))
    {h : M → M} (hh : ∀ x, h x = T.fibrePush (fun i t => radialOf (P i t)) x) :
    T.IsRadial h := by
  have hφper : ∀ i t w, radialOf (P i (t + 2 * Real.pi)) w = radialOf (P i t) w := by
    intro i t w
    rw [radialOf, radialOf, hper]
  refine ⟨fun i t w => ?_, fun x hx => ?_⟩
  · rcases eq_or_ne w 0 with rfl | hw
    · exact ⟨1, one_pos, by rw [hh, T.fibrePush_apply hφper, radialOf_zero, smul_zero]⟩
    · exact ⟨P i t w / ‖w‖, div_pos (profile_pos (h0 i t) (hmono i t) hw) (norm_pos_iff.2 hw),
        by rw [hh, T.fibrePush_apply hφper, radialOf]⟩
  · rw [hh, T.fibrePush_of_forall_ne _ hx]

/-- **Radial homeomorphisms along a tube are radial.**  Let `P i t` be profiles of the plane,
jointly continuous and periodic in the circle coordinate `t`, that vanish at the origin, increase
strictly along every ray, and are the norm outside the disc of radius `R i`.  Then there is a
homeomorphism of the ambient manifold that is radial along the tube and carries, in the `i`-th
solid torus, the set `P i ≤ r` onto the solid torus of radius `r`. -/
theorem exists_homeomorph_isRadial_radialOf [T2Space M] (T : Tube L) {P : Fin n → ℝ → ℂ → ℝ}
    (hper : ∀ i t w, P i (t + 2 * Real.pi) w = P i t w)
    (hc : ∀ i, Continuous fun q : ℝ × ℂ => P i q.1 q.2)
    (h0 : ∀ i t, P i t 0 = 0)
    (hmono : ∀ i t w, w ≠ 0 → StrictMonoOn (fun s : ℝ => P i t (s • w)) (Ici 0))
    {R : Fin n → ℝ} (hR : ∀ i t w, R i ≤ ‖w‖ → P i t w = ‖w‖) :
    ∃ h : M ≃ₜ M, T.IsRadial h ∧
      ∀ i r, h '' (T i '' {q | P i q.1 q.2 ≤ r}) = T i '' (univ ×ˢ closedBall (0 : ℂ) r) := by
  have hnonneg : ∀ i t w, 0 ≤ P i t w := by
    intro i t w
    rcases eq_or_ne w 0 with rfl | hw
    · rw [h0]
    · exact (profile_pos (h0 i t) (hmono i t) hw).le
  have hφper : ∀ i t w, radialOf (P i (t + 2 * Real.pi)) w = radialOf (P i t) w := by
    intro i t w
    rw [radialOf, radialOf, hper]
  have hφc : ∀ i, Continuous fun q : ℝ × ℂ => radialOf (P i q.1) q.2 := fun i =>
    continuous_radialOf (hc i) (h0 i)
  have hφbij : ∀ i t, Function.Bijective (radialOf (P i t)) := fun i t =>
    bijective_radialOf ((hc i).comp (continuous_const.prodMk continuous_id)) (h0 i t)
      (hmono i t) (hR i t)
  have hφR : ∀ i t w, R i ≤ ‖w‖ → radialOf (P i t) w = w := by
    intro i t w hw
    rcases eq_or_ne w 0 with rfl | hw0
    · exact radialOf_zero _
    · rw [radialOf, hR i t w hw, div_self (norm_ne_zero_iff.2 hw0), one_smul]
  obtain ⟨h, hh⟩ := T.exists_homeomorph_fibrePush hφper hφc hφbij hφR
  refine ⟨h, T.isRadial_of_eq_fibrePush_radialOf hper h0 hmono hh, fun i r => ?_⟩
  ext y
  constructor
  · rintro ⟨_, ⟨⟨t, w⟩, hq, rfl⟩, rfl⟩
    rw [hh, T.fibrePush_apply hφper]
    refine ⟨(t, radialOf (P i t) w), ⟨mem_univ _, mem_closedBall_zero_iff.2 ?_⟩, rfl⟩
    rw [norm_radialOf (h0 i t) (hnonneg i t w)]
    exact hq
  · rintro ⟨⟨t, w'⟩, ⟨-, hw'⟩, rfl⟩
    obtain ⟨w, rfl⟩ := (hφbij i t).2 w'
    refine ⟨T i (t, w), ⟨(t, w), ?_, rfl⟩, ?_⟩
    · show P i t w ≤ r
      rw [← norm_radialOf (h0 i t) (hnonneg i t w)]
      exact mem_closedBall_zero_iff.1 hw'
    · rw [hh, T.fibrePush_apply hφper]

/-- **Shrinking a tube by a radial homeomorphism.**  For radii `0 < c i ≤ 1` there is a
homeomorphism of the ambient manifold that is radial along the tube and carries its `i`-th solid
torus onto the solid torus of radius `c i` inside it. -/
theorem exists_homeomorph_isRadial_shrink [T2Space M] (T : Tube L) {c : Fin n → ℝ}
    (hc0 : ∀ i, 0 < c i) (hc1 : ∀ i, c i ≤ 1) :
    ∃ h : M ≃ₜ M, T.IsRadial h ∧
      ∀ i, h '' (T i '' (univ ×ˢ closedBall (0 : ℂ) 1)) =
        T i '' (univ ×ˢ closedBall (0 : ℂ) (c i)) := by
  obtain ⟨h, hrad, himage⟩ := T.exists_homeomorph_isRadial_radialOf
    (P := fun i _ w => shrinkProfile (c i) ‖w‖) (R := fun _ => 2) (fun _ _ _ => rfl)
    (fun i => by
      unfold shrinkProfile
      exact (continuous_norm.comp continuous_snd).min
        ((continuous_const.mul (continuous_norm.comp continuous_snd)).max
          ((continuous_const.mul (continuous_norm.comp continuous_snd)).sub continuous_const)))
    (fun i _ => by simp [shrinkProfile])
    (fun i _ w hw => by
      intro s hs s' hs' hss'
      have h0 : (0 : ℝ) ≤ s := hs
      have h0' : (0 : ℝ) ≤ s' := hs'
      show shrinkProfile (c i) ‖s • w‖ < shrinkProfile (c i) ‖s' • w‖
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg h0,
        abs_of_nonneg h0']
      exact strictMono_shrinkProfile (hc0 i)
        (mul_lt_mul_of_pos_right hss' (norm_pos_iff.2 hw)))
    (fun i _ w hw => shrinkProfile_of_two_le hw)
  refine ⟨h, hrad, fun i => ?_⟩
  rw [← himage i (c i)]
  congr 2
  ext q
  have hiff : shrinkProfile (c i) ‖q.2‖ ≤ c i ↔ ‖q.2‖ ≤ 1 := by
    have h1 := (strictMono_shrinkProfile (hc0 i)).le_iff_le (a := ‖q.2‖) (b := 1)
    rwa [shrinkProfile_one (hc0 i) (hc1 i)] at h1
  simp only [mem_prod, mem_univ, true_and, mem_closedBall_zero_iff]
  exact hiff.symm

/-- **A small solid torus of one tube is carried onto a round solid torus of the other by a
radial homeomorphism.**  For two tubes `T` and `T'` of a link there are radii `a i` and `r i` in
`(0, 1]` and a homeomorphism of the ambient manifold that is radial along `T'` and carries the
solid torus of radius `a i` of `T` onto the solid torus of radius `r i` of `T'`, for each
component. -/
theorem exists_homeomorph_isRadial_compare [T2Space M] (T T' : Tube L) :
    ∃ (h : M ≃ₜ M) (a r : Fin n → ℝ), (∀ i, 0 < a i ∧ a i ≤ 1) ∧ (∀ i, 0 < r i ∧ r i ≤ 1) ∧
      T'.IsRadial h ∧
      ∀ i, h '' (T i '' (univ ×ˢ closedBall (0 : ℂ) (a i))) =
        T' i '' (univ ×ˢ closedBall (0 : ℂ) (r i)) := by
  choose s₁ μ K hs₁ hμ hK hV hmono hle hge using exists_transition_estimates T T'
  -- the constants of the comparison profile
  set K' : Fin n → ℝ := fun i => max (K i) 1 with hK'def
  have hK'1 : ∀ i, 1 ≤ K' i := fun i => le_max_right _ _
  have hK'0 : ∀ i, 0 < K' i := fun i => zero_lt_one.trans_le (hK'1 i)
  have hKK' : ∀ i, K i ≤ K' i := fun i => le_max_left _ _
  set c'' : Fin n → ℝ := fun i => μ i * s₁ i / K' i with hc''def
  set c' : Fin n → ℝ := fun i => c'' i / 2 with hc'def
  have hc''0 : ∀ i, 0 < c'' i := fun i => div_pos (mul_pos (hμ i) (hs₁ i)) (hK'0 i)
  have hc : ∀ i, c' i < c'' i := fun i => half_lt_self (hc''0 i)
  have hμK : ∀ i, μ i ≤ K i := by
    intro i
    have hn : ‖(s₁ i : ℂ)‖ = s₁ i := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hs₁ i)]
    have h1 := hge i 0 (s₁ i : ℂ) hn.le
    have h2 := hle i 0 (s₁ i : ℂ) hn.le
    rw [hn] at h1 h2
    exact le_of_mul_le_mul_right (h1.trans h2) (hs₁ i)
  have hcs : ∀ i, c'' i ≤ s₁ i := by
    intro i
    show μ i * s₁ i / K' i ≤ s₁ i
    rw [div_le_iff₀ (hK'0 i)]
    nlinarith [hμK i, hKK' i, hs₁ i]
  set r : Fin n → ℝ := fun i => min (c' i) (1 / K' i) with hrdef
  have hr0 : ∀ i, 0 < r i := fun i =>
    lt_min (half_pos (hc''0 i)) (one_div_pos.2 (hK'0 i))
  have hrc : ∀ i, r i ≤ c' i := fun i => min_le_left _ _
  have hrK : ∀ i, K' i * r i ≤ 1 := by
    intro i
    have h1 : r i ≤ 1 / K' i := min_le_right _ _
    calc K' i * r i ≤ K' i * (1 / K' i) := mul_le_mul_of_nonneg_left h1 (hK'0 i).le
      _ = 1 := mul_one_div_cancel (hK'0 i).ne'
  have hr1 : ∀ i, r i ≤ 1 := by
    intro i
    nlinarith [hrK i, hK'1 i, hr0 i]
  have hrμ : ∀ i, K' i * r i < μ i * s₁ i := by
    intro i
    have h1 : K' i * r i ≤ K' i * c' i := mul_le_mul_of_nonneg_left (hrc i) (hK'0 i).le
    have h2 : K' i * c' i = μ i * s₁ i / 2 := by
      show K' i * (μ i * s₁ i / K' i / 2) = μ i * s₁ i / 2
      have hne : K' i ≠ 0 := (hK'0 i).ne'
      field_simp
    have h3 : 0 < μ i * s₁ i := mul_pos (hμ i) (hs₁ i)
    linarith
  have hle' : ∀ i t (z : ℂ), ‖z‖ ≤ s₁ i → ‖transition T T' i (t, z)‖ ≤ K' i * ‖z‖ :=
    fun i t z hz =>
      (hle i t z hz).trans (mul_le_mul_of_nonneg_right (hKK' i) (norm_nonneg z))
  have hsph : ∀ i t (z : ℂ), ‖z‖ = s₁ i → c'' i ≤ ‖transition T T' i (t, z)‖ / K' i := by
    intro i t z hz
    have h1 := hge i t z hz.le
    rw [hz] at h1
    exact div_le_div_of_nonneg_right h1 (hK'0 i).le
  have hcontψ : ∀ i, ContinuousOn (transition T T' i) {q | ‖q.2‖ ≤ s₁ i} := fun i q hq =>
    (contDiffAt_transition (hV i q.1 q.2 hq)).continuousAt.continuousWithinAt
  obtain ⟨h, hrad, himage⟩ := T'.exists_homeomorph_isRadial_radialOf
    (P := fun i => compareProfile (transition T T' i) (s₁ i) (K' i) (c' i) (c'' i)) (R := s₁)
    (fun i t w => by
      have h1 := transition_add_int_mul T T' i t 1 w
      simp only [Int.cast_one, one_mul] at h1
      simp only [compareProfile, h1])
    (fun i => continuous_compareProfile (hc i) (hcontψ i) (hsph i))
    (fun i t => compareProfile_zero (hs₁ i) (transition_zero T T' i t))
    (fun i t w hw => strictMonoOn_compareProfile (hs₁ i) (hK'0 i) (hc i) hw (hmono i t w hw)
      (hle' i t) (hsph i t))
    (fun i t w hw => compareProfile_of_ge (hc i) (hsph i t w) hw)
  refine ⟨h, fun i => K' i * r i, r, fun i => ⟨mul_pos (hK'0 i) (hr0 i), hrK i⟩,
    fun i => ⟨hr0 i, hr1 i⟩, hrad, fun i => ?_⟩
  rw [← himage i (r i), ← image_transition_le T T' i (hs₁ i) (hμ i) (hV i) (hge i) (hrμ i)]
  congr 2
  ext q
  exact (compareProfile_le_iff (hK'0 i) (hc i) (hcs i) (hle' i q.1 q.2) (hrc i)).symm

/-- **Uniqueness of tubes, by radial homeomorphisms.**  For two tubes `T` and `T'` of a link
there are homeomorphisms `A`, `B`, `C` of the ambient manifold and radii `a i`, `r i` in
`(0, 1]` such that `A` is radial along `T` and shrinks its solid tori to the radii `a i`, `B` is
radial along `T'` and carries the solid tori of radii `a i` of `T` onto the solid tori of radii
`r i` of `T'`, and `C` is radial along `T'` and shrinks its solid tori to the radii `r i`. -/
theorem exists_homeomorph_isRadial [T2Space M] (T T' : Tube L) :
    ∃ (A B C : M ≃ₜ M) (a r : Fin n → ℝ), T.IsRadial A ∧ T'.IsRadial B ∧ T'.IsRadial C ∧
      (∀ i, 0 < a i ∧ a i ≤ 1) ∧ (∀ i, 0 < r i ∧ r i ≤ 1) ∧
      (∀ i, A '' (T i '' (univ ×ˢ closedBall (0 : ℂ) 1)) =
        T i '' (univ ×ˢ closedBall (0 : ℂ) (a i))) ∧
      (∀ i, B '' (T i '' (univ ×ˢ closedBall (0 : ℂ) (a i))) =
        T' i '' (univ ×ˢ closedBall (0 : ℂ) (r i))) ∧
      ∀ i, C '' (T' i '' (univ ×ˢ closedBall (0 : ℂ) 1)) =
        T' i '' (univ ×ˢ closedBall (0 : ℂ) (r i)) := by
  obtain ⟨B, a, r, ha, hr, hB, hBimage⟩ := exists_homeomorph_isRadial_compare T T'
  obtain ⟨A, hA, hAimage⟩ :=
    T.exists_homeomorph_isRadial_shrink (c := a) (fun i => (ha i).1) fun i => (ha i).2
  obtain ⟨C, hC, hCimage⟩ :=
    T'.exists_homeomorph_isRadial_shrink (c := r) (fun i => (hr i).1) fun i => (hr i).2
  exact ⟨A, B, C, a, r, hA, hB, hC, ha, hr, hAimage, hBimage, hCimage⟩

end Knot.Tube
