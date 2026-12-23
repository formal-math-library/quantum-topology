/-
A closed curve through a side on which three maps to the circle have degree one.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Flipped.Proofs.Basic
import Canon.Lemmas.FurtherProofs.PropertyP.Surfaces.Proofs.LoopClasses
import Canon.Lemmas.FurtherProofs.PropertyP.Surfaces.Proofs.PairingClass
import Canon.Lemmas.FurtherProofs.PropertyP.Topology.Collar
import Canon.Lemmas.FurtherProofs.PropertyP.Topology.Proofs.Lines
import Canon.Lemmas.Analysis.NormedShortcuts
import Canon.Lemmas.FundamentalGroup.CircleDisplacement

/-!
# A common closed curve

Let a map `E` to the circle turn outside a side that is the product of a surface and an interval,
and let `θ` turn once across the side.  Three loops based at the fibre of `E` over `1` see these
maps and the map `b` of the context one by one: the first runs through the side and comes back
outside of it, the second follows the lines of `E`, and the third is the dual curve of the context.
So some closed curve has degree one for all of them.

## Main result

* `FurtherProofs.MonopoleKnot.Sides.exists_curve`
-/

noncomputable section

open Set Filter Function Topology Complex
open scoped Manifold ContDiff Real

namespace FurtherProofs.MonopoleKnot.Sides

open PropertyP

section Paths

variable {X : Type*} [TopologicalSpace X] {x y : X} {f : X → ℂ}

/-- The displacement along a path on which the angle is known. -/
private theorem displacement_eq_sub (v : C(X, Circle)) (γ : Path x y) {L : ℝ → ℝ}
    (hL : Continuous L) (h : ∀ t : unitInterval, (v (γ t) : ℂ) = exp (L t * I)) :
    Circle.displacement v γ = (L 1 - L 0) / (2 * π) :=
  Circle.displacement_eq v γ ⟨fun t => L t, by fun_prop⟩ fun t =>
    Circle.ext ((Circle.coe_exp _).trans (h t).symm)

/-- A path on which a map is constant has no displacement. -/
private theorem displacement_eq_zero (v : C(X, Circle)) (γ : Path x y) {z : Circle}
    (h : ∀ t, v (γ t) = z) : Circle.displacement v γ = 0 := by
  rw [displacement_eq_sub v γ (L := fun _ => arg z) continuous_const fun t => ?_]
  · simp
  · rw [h, ← Circle.coe_exp, Circle.exp_arg]

/-- The winding number of the class of a loop is its displacement. -/
private theorem loopDegree_mk (v : C(X, Circle)) (γ : Path x x) {k : ℤ}
    (h : Circle.displacement v γ = k) : Bruschlinsky.loopDegree x v
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) = Multiplicative.ofAdd k := by
  obtain ⟨L, hL⟩ := Circle.exists_angle v γ
  rw [Circle.displacement_eq v _ L hL, div_eq_iff Real.two_pi_pos.ne'] at h
  exact (Circle.fundamentalGroupEquiv_apply_eq_iff (γ.map v.continuous) L hL k).2
      (le_antisymm (sub_le_iff_le_add'.1 h.le) (le_sub_iff_add_le'.1 h.ge))

end Paths

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [T2Space N] [CompactSpace N] {h : N → ℝ} {a b E θ : N → ℂ}

/-- From a point outside the side where `E` is `-1` a path leads, either way round, to the fibre
over `1`. -/
private theorem exists_halfTurn (T : TurnsOutside h E) {x : N} (hx : h x ≤ 0) (hE : E x = -1)
    {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) : ∃ (y : N) (γ : Path x y), E y = 1 ∧
      (∀ t, γ t = x ∨ h (γ t) < 0) ∧ ∀ t, E (γ t) = -exp ((σ * π * t : ℝ) * I) := by
  obtain ⟨V, d, hd, hV, hVr⟩ := T.exists_field
  obtain ⟨Θ, L, -⟩ := exists_hasLines hd T.isCompactSide.contMDiff T.contMDiff T.norm_eq_one
    (fun x hx => T.re_neg x hx.ge) hV (fun x => (hVr x).1) fun x => (hVr x).2
  have key : ∀ t ∈ Ioc (0 : ℝ) 1, h (Θ (σ * π * t) x) < 0 ∧
      E (Θ (σ * π * t) x) = -exp ((σ * π * t : ℝ) * I) := by
    rintro t ⟨h0, h1⟩
    have h2 : 0 < π * t := by positivity
    have h3 : 0 + π * t < 3 * π / 2 := by nlinarith [Real.pi_pos]
    rcases hσ with rfl | rfl
    · simpa using L.forward x hx 0 (π * t) le_rfl h2 h3 (by simp [hE])
    · simpa using L.backward x hx 0 (π * t) le_rfl h2 h3 (by simp [hE])
  have h1 := key 1 ⟨one_pos, le_rfl⟩
  refine ⟨Θ (σ * π) x, ⟨⟨fun t => Θ (σ * π * t) x, L.continuous.comp
    (f := fun t : unitInterval => (σ * π * t, x)) (by fun_prop)⟩, by simp [L.zero], by simp⟩, ?_,
    fun t => ?_, fun t => ?_⟩
  · rw [mul_one] at h1
    rw [h1.2]
    rcases hσ with rfl | rfl <;> simp [exp_neg]
  · rcases t.2.1.eq_or_lt with h2 | h2
    · exact .inl (by simp [← h2, L.zero])
    · exact .inr (key t ⟨h2, t.2.2⟩).1
  · rcases t.2.1.eq_or_lt with h2 | h2
    · simp [← h2, L.zero, hE]
    · exact (key t ⟨h2, t.2.2⟩).2

/-- The fibre of an odd map is path connected. -/
private theorem isPathConnected_fibre (O : IsOddFibre a b E) : IsPathConnected {x | E x = 1} := by
  obtain ⟨S, _, _, _, _, _, _, J, ρ, hJ, -⟩ :=
    exists_isCollar O.contMDiff O.norm_eq_one O.mfderiv_ne_zero O.isConnected
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2)) S
  have : PathConnectedSpace S := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  obtain ⟨e⟩ := hJ.nonempty_homeomorph
  exact isPathConnected_iff_pathConnectedSpace.2 (e.surjective.pathConnectedSpace e.continuous)

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [ConnectedSpace S] {u : S × ℝ → N} {q q' : S → ℝ} {μ : ℝ → ℝ}

/-- **A common closed curve.**  If `θ` turns once across a side that is the product of a surface and
an interval, some closed curve has degree one for `θ` and for the maps `E` and `b` of the
context. -/
theorem exists_curve (H : IsProductContext u q q' h a b E) (hq : ∃ s, q s = 0)
    (hq' : ∃ s, q' s = 0) (hμ : Continuous μ) (h0 : ∀ t ≤ 1 / 2, μ t = 0) (h1 : ∀ t ≥ 1, μ t = 1)
    (hθ : ∀ s t, θ (u (s, t)) = exp (2 * π * μ t * I)) (hθ1 : ∀ y ∉ range u, θ y = 1) :
    ∃ c, IsClosedCurve univ c ∧ HasDegree θ c 1 ∧ HasDegree E c 1 ∧ HasDegree b c 1 := by
  have T := H.toTurnsOutside
  have O := H.toIsOddFibre
  have hh : Continuous h := T.isCompactSide.contMDiff.continuous
  have hu := H.isOpenEmbedding
  have hside : ∀ s t, 0 ≤ h (u (s, t)) ↔ t ∈ Icc (-1) 1 := fun s t =>
    ⟨fun h2 => by
      obtain ⟨s', t', ht, e⟩ := (H.nonneg_iff _).1 h2
      obtain ⟨-, rfl⟩ := Prod.mk.inj (hu.injective e)
      exact ht, fun ht => (H.nonneg_iff _).2 ⟨s, t, ht, rfl⟩⟩
  have hend : ∀ s t, t ∉ Ioo (-1) 1 → h (u (s, t)) ≤ 0 := fun s t ht => by
    have h2 : Continuous fun t => h (u (s, t)) := hh.comp (hu.continuous.comp (by fun_prop))
    refine closure_minimal (s := (Icc (-1) 1)ᶜ) (fun t ht => (not_le.1 fun h3 => ht
      ((hside s t).1 h3)).le) (isClosed_le h2 continuous_const) ?_
    rwa [closure_compl, interior_Icc]
  -- outside the side `θ` is `1`
  have hθ0 : ∀ y, h y < 0 → θ y = 1 := fun y hy => by
    by_cases hyu : y ∈ range u
    · obtain ⟨⟨s, t⟩, rfl⟩ := hyu
      rw [hθ]
      rcases le_or_gt t (1 / 2) with h2 | h2
      · simp [h0 t h2]
      · have h3 : 1 ≤ t := by
          by_contra! h3
          exact hy.not_ge ((hside s t).2 ⟨le_trans (by norm_num) h2.le, h3.le⟩)
        simp [h1 t h3]
    · exact hθ1 y hyu
  have hθc : Continuous θ := continuous_iff_continuousAt.2 fun y => by
    by_cases hyu : y ∈ range u
    · obtain ⟨p, rfl⟩ := hyu
      refine hu.continuousAt_iff.1 (Continuous.continuousAt ?_)
      exact (by fun_prop : Continuous fun p : S × ℝ => exp (2 * π * μ p.2 * I)).congr
        fun p => (hθ p.1 p.2).symm
    · refine continuousAt_const.congr (f := fun _ => (1 : ℂ)) ?_
      filter_upwards [(isOpen_lt hh continuous_const).mem_nhds (show h y < 0 from not_le.1 fun h2 =>
        let ⟨s, t, _, e⟩ := (H.nonneg_iff _).1 h2
        hyu ⟨_, e⟩)] with z hz using (hθ0 z hz).symm
  have hθn : ∀ y, ‖θ y‖ = 1 := fun y => by
    by_cases hyu : y ∈ range u
    · obtain ⟨⟨s, t⟩, rfl⟩ := hyu
      rw [hθ]
      simpa using norm_exp_ofReal_mul_I (2 * π * μ t)
    · rw [hθ1 y hyu, norm_one]
  have hmap : ∀ {f : N → ℂ}, Continuous f → (∀ x, ‖f x‖ = 1) → ∃ v : C(N, Circle),
      (fun x => (v x : ℂ)) = f := fun hf h2 =>
    ⟨⟨fun x => ⟨_, mem_sphere_zero_iff_norm.2 (h2 x)⟩, hf.subtype_mk _⟩, rfl⟩
  obtain ⟨vθ, rfl⟩ := hmap hθc hθn
  obtain ⟨vE, rfl⟩ := hmap T.contMDiff.continuous T.norm_eq_one
  obtain ⟨vb, rfl⟩ := hmap O.contMDiff_right.continuous O.norm_right
  obtain ⟨p, hp⟩ := O.isConnected.nonempty
  -- paths outside the side from the level `-1` to the fibre over `1`
  have hgo : ∀ {x}, h x ≤ 0 → vθ x = 1 → (vE x : ℂ) = -1 → ∀ {σ : ℝ}, (σ = 1 ∨ σ = -1) →
      ∃ γ : Path x p, Circle.displacement vθ γ = 0 ∧ Circle.displacement vE γ = σ / 2 := by
    intro x hx hxθ hxE σ hσ
    obtain ⟨y, γ, hy, hγ, hγE⟩ := exists_halfTurn T hx hxE hσ
    have hj := (isPathConnected_fibre O).joinedIn y hy p hp
    have hE1 : ∀ t, vE (hj.somePath t) = 1 := fun t => Circle.ext (hj.somePath_mem t)
    refine ⟨γ.trans hj.somePath, ?_, ?_⟩
    · rw [Circle.displacement_trans, displacement_eq_zero vθ γ (z := 1) fun t => ?_,
        displacement_eq_zero vθ hj.somePath (z := 1) fun t => Circle.ext (hθ0 _ ?_), add_zero]
      · by_contra! h2
        have h3 := T.re_neg _ h2
        simp only [hE1] at h3
        norm_num at h3
      · exact (hγ t).elim (fun h2 => (congrArg vθ h2).trans hxθ) fun h2 => Circle.ext (hθ0 _ h2)
    · rw [Circle.displacement_trans, displacement_eq_zero vE hj.somePath hE1, add_zero,
        displacement_eq_sub vE γ (L := fun t => π + σ * π * t) (by fun_prop) fun t => ?_]
      · field_simp
        ring
      · rw [hγE, ofReal_add, add_mul, Complex.exp_add, exp_pi_mul_I, neg_one_mul]
  -- the ends of the side
  obtain ⟨s₀, hs₀⟩ := hq
  obtain ⟨s₁, hs₁⟩ := hq'
  have hx₀ : (vE (u (s₀, 1)) : ℂ) = -1 := (eq_neg_one_iff (T.norm_eq_one _) (T.re_neg _
    ((hside _ _).2 (by norm_num)))).2 ((H.sign_right s₀).2.1 hs₀)
  have hx₁ : (vE (u (s₁, -1)) : ℂ) = -1 := (eq_neg_one_iff (T.norm_eq_one _) (T.re_neg _
    ((hside _ _).2 (by norm_num)))).2 ((H.sign_left s₁).2.1 hs₁)
  have hy₀ : vθ (u (s₀, 1)) = 1 := Circle.ext (by simpa [h1 1 le_rfl] using hθ s₀ 1)
  have hy₁ : vθ (u (s₁, -1)) = 1 := Circle.ext (by simpa [h0 (-1) (by norm_num)] using hθ s₁ (-1))
  obtain ⟨γ₀, hγ₀, hγ₀E⟩ := hgo (hend s₀ 1 (by simp)) hy₀ hx₀ (.inl rfl)
  obtain ⟨γ₁, hγ₁, hγ₁E⟩ := hgo (hend s₁ (-1) (by simp)) hy₁ hx₁ (.inl rfl)
  obtain ⟨γ₂, hγ₂, hγ₂E⟩ := hgo (hend s₁ (-1) (by simp)) hy₁ hx₁ (.inr rfl)
  -- a path through the side
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2)) S
  have : PathConnectedSpace S := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  let ζ : Path (u (s₁, -1)) (u (s₀, 1)) :=
    ⟨⟨fun t => u (PathConnectedSpace.somePath s₁ s₀ t, 2 * t - 1), hu.continuous.comp
      (by fun_prop)⟩, by simp, by norm_num⟩
  have hζ : Circle.displacement vθ ζ = 1 := by
    rw [displacement_eq_sub vθ ζ (L := fun t => 2 * π * μ (2 * t - 1)) (by fun_prop) fun t => ?_]
    · norm_num [h0, h1, Real.pi_ne_zero]
    · exact (hθ _ _).trans (by push_cast; rfl)
  have hζE : Circle.displacement vE ζ = 0 := by
    have h2 : Continuous fun t => arg (-(vE (ζ t) : ℂ)) := continuous_iff_continuousAt.2 fun t =>
      (continuousAt_arg (.inl (by
        have := T.re_neg (ζ t) ((hside _ _).2 ⟨by linarith [t.2.1], sub_le_iff_le_add.2
            ((two_mul _).trans_le (add_le_add t.2.2 t.2.2))⟩)
        simpa using this))).comp (f := fun t => -(vE (ζ t) : ℂ)) (by fun_prop)
    rw [Circle.displacement_eq vE ζ ⟨fun t => π + arg (-(vE (ζ t) : ℂ)), by fun_prop⟩ fun t => ?_]
    · simp [hx₀, hx₁]
    · refine Circle.ext ?_
      have h3 := norm_mul_exp_arg_mul_I (-(vE (ζ t) : ℂ))
      rw [norm_neg, Circle.norm_coe, ofReal_one, one_mul] at h3
      rw [Circle.coe_exp]
      simp only [ContinuousMap.coe_mk, ofReal_add, add_mul, Complex.exp_add, exp_pi_mul_I, h3]
      ring
  -- the dual curve
  obtain ⟨g, β, -, -, hg, -, hβ, -, -, φ, hφ, hφ1, hφb⟩ := H.exists_dual
  have hβh : ∀ t, h (β t) < 0 := fun t => by
    by_contra! h2
    have h3 := (hβ.mem t).2
    rw [(hg _ h2).self_of_nhds] at h3
    norm_num at h3
  have hβθ : ∀ t, vθ (β t) = 1 := fun t => Circle.ext (hθ0 _ (hβh t))
  obtain ⟨γ₃, -, -⟩ := hgo (hβh 0).le (hβθ 0) (hβ.mem 0).1 (.inl rfl)
  have hβc := hβ.continuous
  let l : Path (β 0) (β 0) := ⟨⟨fun t => β t, by fun_prop⟩, by simp, by simpa using hβ.periodic 0⟩
  -- the three classes
  let A := FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (γ₁.symm.trans (ζ.trans γ₀)))
  let B := FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (γ₂.symm.trans γ₁))
  let C := FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (γ₃.symm.trans (l.trans γ₃)))
  have hA : Bruschlinsky.loopDegree p vθ A = .ofAdd 1 := loopDegree_mk vθ _ (by
    simp [Circle.displacement_trans, Circle.displacement_symm, hγ₁, hζ, hγ₀])
  have hAE : Bruschlinsky.loopDegree p vE A = .ofAdd 0 := loopDegree_mk vE _ (by
    simp [Circle.displacement_trans, Circle.displacement_symm, hγ₁E, hζE, hγ₀E])
  have hB : Bruschlinsky.loopDegree p vθ B = .ofAdd 0 := loopDegree_mk vθ _ (by
    simp [Circle.displacement_trans, Circle.displacement_symm, hγ₁, hγ₂])
  have hBE : Bruschlinsky.loopDegree p vE B = .ofAdd 1 := loopDegree_mk vE _ (by
    rw [Circle.displacement_trans, Circle.displacement_symm, hγ₁E, hγ₂E]
    norm_num)
  have hC : ∀ (v : C(N, Circle)) {k : ℤ}, Circle.displacement v l = k →
      Bruschlinsky.loopDegree p v C = .ofAdd k := fun v k hv => loopDegree_mk v _ (by
    simp [Circle.displacement_trans, Circle.displacement_symm, hv])
  have hCθ := hC vθ (k := 0) ((displacement_eq_zero vθ l fun t => hβθ t).trans (by simp))
  have hCE := hC vE (k := 0) ((displacement_eq_zero vE l (z := -1) fun t =>
    Circle.ext (hβ.mem t).1).trans (by simp))
  have hCb := hC vb (k := 1) (by
    rw [displacement_eq_sub vb l (L := fun t => 2 * π * φ t) (by fun_prop) fun t => ?_]
    · have := hφ1 0
      rw [zero_add] at this
      simp [this, mul_add, Real.pi_ne_zero]
    · exact (hφb t).trans (by push_cast; rfl))
  obtain ⟨c, hc, hd⟩ := exists_hasDegree_loopDegree
    (A * B * C ^ (1 - (Bruschlinsky.loopDegree p vb (A * B)).toAdd))
  refine ⟨c, hc, ?_, ?_, ?_⟩
  · simpa only [map_mul, map_zpow, hA, hB, hCθ, ofAdd_zero, one_zpow, mul_one, toAdd_ofAdd]
      using hd vθ
  · simpa only [map_mul, map_zpow, hAE, hBE, hCE, ofAdd_zero, one_zpow, mul_one, one_mul,
      toAdd_ofAdd] using hd vE
  · have := hd vb
    rw [map_mul, map_zpow, hCb, toAdd_mul, toAdd_zpow, toAdd_ofAdd] at this
    simpa using this

end FurtherProofs.MonopoleKnot.Sides

end
