/-
A flow that raises the height near the edge and keeps the suture function along the band.
-/
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.CutEuler.AdaptedFlows
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Cut.Width
import Canon.Other.Proofs.Lemmas.Manifold.FlowSpeed

/-!
# The vertical flow of a piece

Near the edge of a piece a smooth flow raises the height at unit speed and keeps the suture
function wherever its absolute value is at most one.  So points of the edge lift to any small
height over themselves.

## Main definitions

* `FloerLinks.Detection.Collar.IsVertical`

## Main results

* `FloerLinks.Detection.Collar.exists_isVertical`
-/

noncomputable section

open Set Function Filter Topology Canon.Sutured
open scoped Manifold ContDiff

namespace FloerLinks.Detection.Collar

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]

/-- Between heights of absolute value less than `ρ` the flow raises the height at unit speed and
keeps the suture function along the band. -/
structure IsVertical (P : Piece N) (Φ : ℝ → N → N) (ρ : ℝ) : Prop where
  /-- The heights are positive. -/
  pos : 0 < ρ
  /-- The flow is continuous. -/
  continuous : Continuous fun p : ℝ × N => Φ p.1 p.2
  /-- It starts at the identity. -/
  zero : ∀ x, Φ 0 x = x
  /-- It is a flow. -/
  add : ∀ s t x, Φ (s + t) x = Φ s (Φ t x)
  /-- It raises the height. -/
  height : ∀ x τ, |P.height x| < ρ → |P.height x + τ| < ρ → P.height (Φ τ x) = P.height x + τ
  /-- It keeps the suture function along the band. -/
  sign : ∀ x τ, |P.height x| < ρ → |P.height x + τ| < ρ → |P.sign x| ≤ 1 →
    P.sign (Φ τ x) = P.sign x

variable [IsManifold (𝓡 3) ∞ N] [T2Space N] [CompactSpace N]

/-- Every piece has a vertical flow. -/
theorem exists_isVertical (P : Piece N) : ∃ (Φ : ℝ → N → N) (ρ : ℝ), IsVertical P Φ ρ := by
  have hh := P.isCompactSide.contMDiff
  have hσ := P.contMDiff_sign
  have hG : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ × ℝ) ∞ fun y => (P.height y, P.sign y) := hh.prodMk_space hσ
  have hd : ∀ {f : N → ℝ}, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f → ∀ y,
      MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) f y := fun hf y => (hf y).mdifferentiableAt (by simp)
  set W : Set N := interior
    {y | Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun z => (P.height z, P.sign z)) y)}
  have hW : ∀ x ∈ P.edge, |P.sign x| ≤ 1 → x ∈ W := fun x hx hs => mem_interior_iff_mem_nhds.2
    (eventually_surjective_mfderiv_prod hh hσ (P.transverse x hx hs))
  obtain ⟨b, hb1, hb⟩ : ∃ b > (1 : ℝ), ∀ x ∈ P.edge, x ∈ W ∨ b < |P.sign x| := by
    rcases (P.edge \ W).eq_empty_or_nonempty with h0 | hne
    · exact ⟨2, one_lt_two, fun x hx => .inl (not_not.1 fun h => h0.le ⟨hx, h⟩)⟩
    · obtain ⟨z, hz, hmin⟩ := (P.isCompact_edge.diff isOpen_interior).exists_isMinOn hne
        P.continuous_sign.abs.continuousOn
      have hz1 : 1 < |P.sign z| := not_le.1 fun h => hz.2 (hW z hz.1 h)
      refine ⟨(1 + |P.sign z|) / 2, by linarith, fun x hx => ?_⟩
      by_cases hxW : x ∈ W
      · exact .inl hxW
      · have : |P.sign z| ≤ |P.sign x| := hmin ⟨hx, hxW⟩
        exact .inr (by linarith)
  let Q : (y : N) → Set (TangentSpace (𝓡 3) y) := fun y =>
    {v | mvfderiv (𝓡 3) P.height y v = 1 ∧
      (|P.sign y| < b → mvfderiv (𝓡 3) P.sign y v = 0)}
  have hQ : ∀ y, Convex ℝ (Q y) := fun y v hv w hw s t _ _ hst =>
    ⟨by rw [map_add, map_smul, map_smul, hv.1, hw.1, smul_eq_mul, smul_eq_mul, mul_one, mul_one,
        hst],
      fun h => by rw [map_add, map_smul, map_smul, hv.2 h, hw.2 h, smul_zero, smul_zero,
        add_zero]⟩
  obtain ⟨Φ, X, V, hΦ, hV, hEV, hX⟩ := Canon.exists_flow_mem_of_local P.isCompact_edge Q hQ
    fun x hx => by
      by_cases hxW : x ∈ W
      · obtain ⟨U, Y, hU, hxU, -, hY, hYv⟩ := Canon.exists_local_field_mfderiv_eq isOpen_interior
          hG.contMDiffOn hxW (interior_subset hxW : _) ((1, 0) : ℝ × ℝ)
        refine ⟨U, Y, hU, hxU, hY, fun y hy => ?_⟩
        have h : HasMFDerivAt (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun z => (P.height z, P.sign z)) y
            ((mvfderiv (𝓡 3) P.height y).prod (mvfderiv (𝓡 3) P.sign y)) :=
          ⟨(hd hh y).continuousAt.prodMk (hd hσ y).continuousAt,
            (hd hh y).hasMFDerivAt.2.prodMk (hd hσ y).hasMFDerivAt.2⟩
        have h' := hYv y hy
        rw [h.mfderiv] at h'
        exact ⟨congrArg Prod.fst h', fun _ => congrArg Prod.snd h'⟩
      · have hxb : b < |P.sign x| := (hb x hx).resolve_left hxW
        have hopen : IsOpen {y : N | b < |P.sign y|} :=
          isOpen_lt continuous_const P.continuous_sign.abs
        obtain ⟨U, Y, hU, hxU, hUW, hY, hYv⟩ := Canon.exists_local_field_mfderiv_eq_one hopen
          hh.contMDiffOn hxb (P.isCompactSide.regular x hx)
        exact ⟨U, Y, hU, hxU, hY, fun y hy => ⟨hYv y hy, fun h => absurd h (hUW hy).le.not_gt⟩⟩
  obtain ⟨ρ, hρ, hρV⟩ : ∃ ρ > (0 : ℝ), ∀ y, |P.height y| < ρ → y ∈ V := by
    rcases (Vᶜ : Set N).eq_empty_or_nonempty with h0 | hne
    · exact ⟨1, one_pos, fun y _ => not_not.1 fun h => h0.le h⟩
    · obtain ⟨z, hz, hmin⟩ := hV.isClosed_compl.isCompact.exists_isMinOn hne
        P.continuous_height.abs.continuousOn
      exact ⟨|P.height z|, abs_pos.2 fun h => hz (hEV h),
        fun y hy => not_not.1 fun h => absurd (hmin h) (not_le.2 hy)⟩
  have hbetween : ∀ x τ, |P.height x| < ρ → |P.height x + τ| < ρ →
      ∀ r ∈ Icc (min 0 τ) (max 0 τ), |P.height x + r| < ρ := fun x τ h1 h2 r hr => by
    rw [abs_lt] at h1 h2 ⊢
    rcases le_total 0 τ with h | h
    · rw [min_eq_left h, max_eq_right h] at hr
      constructor <;> linarith [hr.1, hr.2]
    · rw [min_eq_right h, max_eq_left h] at hr
      constructor <;> linarith [hr.1, hr.2]
  refine ⟨Φ, ρ, hρ, hΦ.contMDiff.continuous, hΦ.map_zero, hΦ.map_add, fun x τ h1 h2 => ?_,
    fun x τ h1 h2 hs => ?_⟩
  · have h := Canon.map_curve_eq_add_smul (hΦ.isIntegralCurve x) P.continuous_height hV
      (v := (1 : ℝ)) (fun y hy => ⟨hd hh y, (hX y hy).1⟩) (t₀ := 0)
      (a := min 0 τ) (b := max 0 τ) ⟨min_le_left _ _, le_max_left _ _⟩
      (fun r hr he => hρV _ (by
        have := hbetween x τ h1 h2 r hr
        simpa [he, hΦ.map_zero] using this))
      τ ⟨min_le_right _ _, le_max_right _ _⟩
    simpa [hΦ.map_zero] using h
  · have h := Canon.map_curve_eq_add_smul (hΦ.isIntegralCurve x)
      (P.continuous_height.prodMk P.continuous_sign)
      (hV.inter (isOpen_lt P.continuous_sign.abs continuous_const : IsOpen {y | |P.sign y| < b}))
      (v := ((1, 0) : ℝ × ℝ))
      (fun y hy => by
        have h : HasMFDerivAt (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun z => (P.height z, P.sign z)) y
            ((mvfderiv (𝓡 3) P.height y).prod (mvfderiv (𝓡 3) P.sign y)) :=
          ⟨(hd hh y).continuousAt.prodMk (hd hσ y).continuousAt,
            (hd hh y).hasMFDerivAt.2.prodMk (hd hσ y).hasMFDerivAt.2⟩
        exact ⟨h.mdifferentiableAt, by
          rw [h.mfderiv]
          exact Prod.ext (hX y hy.1).1 ((hX y hy.1).2 hy.2)⟩) (t₀ := 0)
      (a := min 0 τ) (b := max 0 τ) ⟨min_le_left _ _, le_max_left _ _⟩
      (fun r hr he => by
        have h0 := congrArg Prod.fst he
        have h3 := congrArg Prod.snd he
        simp [hΦ.map_zero] at h0 h3
        exact ⟨hρV _ (by rw [h0]; exact hbetween x τ h1 h2 r hr),
          show |P.sign (Φ r x)| < b by rw [h3]; linarith⟩)
      τ ⟨min_le_right _ _, le_max_right _ _⟩
    simpa [hΦ.map_zero] using congrArg Prod.snd h

end FloerLinks.Detection.Collar

end
