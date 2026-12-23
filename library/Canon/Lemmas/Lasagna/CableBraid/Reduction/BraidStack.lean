/-
Stacked braids give composite maps.
-/
import Canon.Lemmas.Lasagna.CableBraid.Reduction.BraidFrames
import Canon.Lemmas.Lasagna.CableBraid.Reduction.BraidValue
import Canon.Lemmas.Lasagna.CableBraid.Reduction.DiagramPush
import Canon.Lemmas.Lasagna.CableBraid.Reduction.RadialShrink

/-!
# Stacks of braids

A braid may be made flat at both ends without changing its map.  Of two flat braids the second is
drawn in the shell `1/2 ≤ ρ ≤ 1` and the first in `1/4 ≤ ρ ≤ 1/2`; drawn again in the shell they
are one braid, whose map is the composite.

## Main definitions and results

* `Lasagna.IsFlatBraid`, `Lasagna.flattenPath`: flat braids.
* `Lasagna.braidStack`: the braid of two flat ones.
* `Lasagna.Theory.sameBraidValue_flattenPath`, `Lasagna.Theory.diagramValue_braidStack`.
-/

open scoped Manifold ContDiff Topology DirectSum
open Metric Set Filter Function

noncomputable section

namespace Lasagna

universe v w

variable {R : Type w} [CommRing R] {N : ℕ} {m : ℕ}
  {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
  {k : (Fin m → ℕ) × (Fin m → ℕ)} {σ σ₁ σ₂ : CablePerm k} {γ γ₁ γ₂ : Strand k → ℝ → ℂ}

theorem CablePerm.onStrands_mul (σ τ : CablePerm k) (a : Strand k) :
    (σ * τ).onStrands a = σ.onStrands (τ.onStrands a) := by
  obtain ⟨i, j | j⟩ := a <;> rfl

theorem CablePerm.direction_onStrands (σ : CablePerm k) (a : Strand k) :
    (σ.onStrands a).direction = a.direction := by
  obtain ⟨i, j | j⟩ := a <;> rfl

/-- A braid path that rests before the first and after the last time. -/
def IsFlatBraid (σ : CablePerm k) (γ : Strand k → ℝ → ℂ) : Prop :=
  IsBraidPath σ γ ∧ ∀ a, (∀ r ≤ (1 / 2 : ℝ), γ a r = a.point) ∧
    ∀ r, (1 : ℝ) ≤ r → γ a r = (σ.onStrands a).point

/-- The time change that stops at both ends. -/
def flatTime (r : ℝ) : ℝ :=
  (1 + Real.smoothTransition (2 * r - 1)) / 2

/-- A path run with stops at both ends. -/
def flattenPath (γ : Strand k → ℝ → ℂ) (a : Strand k) (r : ℝ) : ℂ :=
  γ a (flatTime r)

theorem contDiff_flatTime : ContDiff ℝ ∞ flatTime :=
  contDiff_shrinkFactor

theorem flatTime_mem (r : ℝ) : flatTime r ∈ Icc (1 / 2 : ℝ) 1 := by
  have h := Real.smoothTransition.nonneg (2 * r - 1)
  have h' := Real.smoothTransition.le_one (2 * r - 1)
  unfold flatTime
  constructor <;> linarith

theorem IsBraidPath.isFlatBraid_flattenPath (h : IsBraidPath σ γ) :
    IsFlatBraid σ (flattenPath γ) := by
  have h0 : ∀ r ≤ (1 / 2 : ℝ), flatTime r = 1 / 2 := fun r hr => shrinkFactor_of_le hr
  have h1 : ∀ r, (1 : ℝ) ≤ r → flatTime r = 1 := fun r hr => shrinkFactor_of_ge hr
  refine ⟨isBraidPath_of_mem (fun a => (h.1 a).comp contDiff_flatTime) (fun a => ⟨?_, ?_⟩)
    (fun r _ => h.mem_strandConfigurations (flatTime_mem r)), fun a => ⟨fun r hr => ?_,
      fun r hr => ?_⟩⟩
  · rw [flattenPath, h0 _ le_rfl, (h.2.1 a).1]
  · rw [flattenPath, h1 _ le_rfl, (h.2.1 a).2]
  · rw [flattenPath, h0 r hr, (h.2.1 a).1]
  · rw [flattenPath, h1 r hr, (h.2.1 a).2]

/-- Two flat braids over the doubled shell, by the radius. -/
def stackedPath (σ₁ : CablePerm k) (γ₁ γ₂ : Strand k → ℝ → ℂ) (a : Strand k) (ρ : ℝ) : ℂ :=
  γ₁ a (2 * ρ) + (γ₂ (σ₁.onStrands a) ρ - (σ₁.onStrands a).point)

/-- The braid of two flat braids, the first one run first. -/
def braidStack (σ₁ : CablePerm k) (γ₁ γ₂ : Strand k → ℝ → ℂ) (a : Strand k) (r : ℝ) : ℂ :=
  stackedPath σ₁ γ₁ γ₂ a (shrinkRadius r)

theorem stackedPath_of_le (h₂ : IsFlatBraid σ₂ γ₂) (a : Strand k) {ρ : ℝ} (hρ : ρ ≤ 1 / 2) :
    stackedPath σ₁ γ₁ γ₂ a ρ = γ₁ a (2 * ρ) := by
  rw [stackedPath, (h₂.2 _).1 ρ hρ, sub_self, add_zero]

theorem stackedPath_of_ge (h₁ : IsFlatBraid σ₁ γ₁) (a : Strand k) {ρ : ℝ} (hρ : 1 / 2 ≤ ρ) :
    stackedPath σ₁ γ₁ γ₂ a ρ = γ₂ (σ₁.onStrands a) ρ := by
  rw [stackedPath, (h₁.2 a).2 (2 * ρ) (by linarith), add_sub_cancel]

theorem contDiff_stackedPath (h₁ : IsFlatBraid σ₁ γ₁) (h₂ : IsFlatBraid σ₂ γ₂) (a : Strand k) :
    ContDiff ℝ ∞ (stackedPath σ₁ γ₁ γ₂ a) :=
  ((h₁.1.1 a).comp (contDiff_const.mul contDiff_id)).add
    ((h₂.1.1 _).sub contDiff_const)

theorem isBraidPath_braidStack (h₁ : IsFlatBraid σ₁ γ₁) (h₂ : IsFlatBraid σ₂ γ₂) :
    IsBraidPath (σ₂ * σ₁) (braidStack σ₁ γ₁ γ₂) := by
  refine isBraidPath_of_mem (fun a => (contDiff_stackedPath h₁ h₂ a).comp contDiff_shrinkRadius)
    (fun a => ⟨?_, ?_⟩) fun r hr => ?_
  · rw [braidStack, shrinkRadius_half, stackedPath_of_le h₂ a (by norm_num)]
    exact (h₁.2 a).1 _ (by norm_num)
  · rw [braidStack, shrinkRadius_one, stackedPath_of_ge h₁ a (by norm_num),
      CablePerm.onStrands_mul]
    exact (h₂.2 _).2 1 le_rfl
  · have hρ := shrinkRadius_mem hr
    rcases le_total (shrinkRadius r) (1 / 2) with h | h
    · have e : (fun a => braidStack σ₁ γ₁ γ₂ a r) = fun a => γ₁ a (2 * shrinkRadius r) :=
        funext fun a => stackedPath_of_le h₂ a h
      rw [e]
      exact h₁.1.mem_strandConfigurations ⟨by linarith [hρ.1], by linarith⟩
    · have e : (fun a => braidStack σ₁ γ₁ γ₂ a r) =
          fun a => γ₂ (σ₁.onStrands a) (shrinkRadius r) :=
        funext fun a => stackedPath_of_ge h₁ a h
      rw [e]
      have hm := h₂.1.mem_strandConfigurations (r := shrinkRadius r) ⟨h, hρ.2⟩
      exact ⟨fun a => hm.1 _, fun a b hi he => σ₁.onStrands.injective (hm.2 _ _ hi he)⟩

namespace Theory

variable {A : Theory.{v} R N} {T : Knot.Tube L}

/-- A braid and its flattened path give equal maps. -/
theorem sameBraidValue_flattenPath (h : IsBraidPath σ γ) :
    A.SameBraidValue T γ (flattenPath γ) := by
  have hseg : ∀ s ∈ Icc (0 : ℝ) 1, ∀ r ∈ Icc (1 / 2 : ℝ) 1,
      (1 - s) * r + s * flatTime r ∈ Icc (1 / 2 : ℝ) 1 := fun s hs r hr =>
    (convex_Icc _ _) hr (flatTime_mem r) (by linarith [hs.2]) hs.1 (by ring)
  refine sameBraidValue_of_homotopy h h.isFlatBraid_flattenPath.1
    (fun s r a => γ a ((1 - s) * r + s * flatTime r))
    (continuous_pi fun a => (h.1 a).continuous.comp
      (((continuous_const.sub continuous_fst).mul continuous_snd).add
        (continuous_fst.mul (contDiff_flatTime.continuous.comp continuous_snd))))
    (fun s hs r hr => h.mem_strandConfigurations (hseg s hs r hr)) (fun s hs a => ⟨?_, ?_⟩)
    (fun r _ a => by simp) fun r _ a => by simp [flattenPath]
  · rw [show flatTime (1 / 2) = 1 / 2 from shrinkFactor_of_le le_rfl, ← add_mul, sub_add_cancel,
      one_mul, (h.2.1 a).1]
  · rw [show flatTime 1 = 1 from shrinkFactor_of_ge le_rfl, ← add_mul, sub_add_cancel, one_mul,
      (h.2.1 a).2]

/-- **The map of a stack is the composite.** -/
theorem diagramValue_braidStack (h₁ : IsFlatBraid σ₁ γ₁) (h₂ : IsFlatBraid σ₂ γ₂)
    {E₁ E₂ E : Diagram (fun _ : Unit => cable T k) (cable T k)}
    (hE₁ : IsBraidDiagram T γ₁ E₁) (hE₂ : IsBraidDiagram T γ₂ E₂)
    (hE : IsBraidDiagram T (braidStack σ₁ γ₁ γ₂) E) (d : ℤ × ℤ) (v : A.space (cable T k) d) :
    A.diagramValue T E d v =
      A.diagramValue T E₂ (E₁.surface.degree N fun _ => d)
        (A.evaluate E₁ (fun _ => d) fun _ => v) := by
  obtain ⟨f, hfun, hf, hcb, hob, hsph⟩ := exists_diffeomorph_radialShrink
  let h := Diffeomorph.refl (𝓡 4) (EuclideanSpace ℝ (Fin 4)) ∞
  have hh : (Manifold.Orientation.euclidean 4).Preserves (Manifold.Orientation.euclidean 4) h :=
    Manifold.Orientation.Preserves.id _
  have : Subsingleton (Unit ⊕ Empty) := (Equiv.sumEmpty Unit Empty).subsingleton
  let _ := sumOrder Unit Empty
  let _ := optionOrder Empty
  obtain ⟨D, hDS, hDb⟩ := E.exists_moved (ι := Unit ⊕ Empty)
    (L := Sum.elim (fun _ : Unit => cable T k) fun e : Empty => e.elim) f hf hcb hob hsph
    (Equiv.sumEmpty Unit Empty).symm (fun i => match i with | .inl _ => rfl | .inr e => e.elim)
  obtain ⟨D₂, hD₂S, hD₂b⟩ := E₂.exists_moved (ι := Option Empty)
    (L := fun i : Option Empty => i.elim (cable T k) fun e => e.elim) h hh (by simp [h]) (by simp [h])
    (fun p => ⟨rfl, fderiv_id⟩) (Equiv.ofUnique Unit (Option Empty))
    (fun i => match i with | none => rfl | some e => e.elim)
  -- the ball of the outer diagram
  have hb₂ : IsHalfBall (D₂.ball none) := fun p hp => by rw [hD₂b]; exact hE₂.1 p hp
  have htm : ∀ (x : EuclideanSpace ℝ (Fin 4)) (w : EuclideanSpace ℝ (Fin 4)), ‖x‖ ≤ 1 →
      tangentMap (𝓡 4) (𝓡 4) (D₂.ball none).toFun ⟨x, w⟩ =
        ⟨(1 / 2 : ℝ) • x, (1 / 2 : ℝ) • w⟩ := fun x w hx =>
    Bundle.TotalSpace.ext (hb₂ x (mem_closedBall_zero_iff.2 hx)) (heq_of_eq (by
      show mfderiv (𝓡 4) (𝓡 4) (D₂.ball none).toFun x w = _
      rw [mfderiv_eq_fderiv, hb₂.fderiv_eq hx]
      rfl))
  set γ := braidStack σ₁ γ₁ γ₂ with hγ
  set Γ := stackedPath σ₁ γ₁ γ₂ with hΓ
  -- the shrinking map on the sheets
  have hpt : ∀ (a : Strand k) (r θ : ℝ), 0 ≤ r →
      f (strandSheet T γ a (r, θ)) = strandSheet T Γ a (shrinkRadius r, θ) := fun a r θ hr => by
    rw [hfun]
    exact radialShrink_smul hr (norm_tubeFun T a.1 _)
  have hd : ∀ (a : Strand k), ∀ r ∈ Icc (1 / 2 : ℝ) 1, ∀ θ : ℝ, ∀ u : ℝ × ℝ,
      tangentMap (𝓡 4) (𝓡 4) f
          ⟨strandSheet T γ a (r, θ), fderiv ℝ (strandSheet T γ a) (r, θ) u⟩ =
        ⟨strandSheet T Γ a (shrinkRadius r, θ),
          fderiv ℝ (strandSheet T Γ a) (shrinkRadius r, θ) (deriv shrinkRadius r * u.1, u.2)⟩ := by
    intro a r hr θ u
    have hr0 : 0 < r := by linarith [hr.1]
    have hS := (contDiff_strandSheet T a ((contDiff_stackedPath h₁ h₂ a).comp
      contDiff_shrinkRadius) : ContDiff ℝ ∞ (strandSheet T γ a))
    have hS' : ContDiff ℝ ∞ (strandSheet T Γ a) :=
      contDiff_strandSheet T a (contDiff_stackedPath h₁ h₂ a)
    have ht : HasFDerivAt (fun q : ℝ × ℝ => (shrinkRadius q.1, q.2))
        (((deriv shrinkRadius r) • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
          (ContinuousLinearMap.snd ℝ ℝ ℝ)) (r, θ) := by
      refine HasFDerivAt.prodMk ?_ hasFDerivAt_snd
      refine ((contDiff_shrinkRadius.differentiable (by simp) r).hasDerivAt.comp_hasFDerivAt
        (r, θ) (hasFDerivAt_fst (𝕜 := ℝ) (p := (r, θ)))).congr_fderiv ?_
      rfl
    have hev : (radialShrink ∘ strandSheet T γ a) =ᶠ[𝓝 (r, θ)]
        (strandSheet T Γ a ∘ fun q : ℝ × ℝ => (shrinkRadius q.1, q.2)) := by
      filter_upwards [continuous_fst.continuousAt.eventually (lt_mem_nhds hr0)] with q hq
      exact hfun ▸ hpt a q.1 q.2 hq.le
    have e1 : fderiv ℝ (radialShrink ∘ strandSheet T γ a) (r, θ) u =
        fderiv ℝ radialShrink (strandSheet T γ a (r, θ))
          (fderiv ℝ (strandSheet T γ a) (r, θ) u) := by
      rw [fderiv_comp _ (contDiff_radialShrink.differentiable (by simp) _)
        (hS.differentiable (by simp) _)]
      rfl
    have e2 := ((hS'.differentiable (by simp) _).hasFDerivAt.comp (r, θ) ht).fderiv
    rw [hev.fderiv_eq, e2] at e1
    rw [tangentMap_euclidean_apply]
    refine Bundle.TotalSpace.ext (hpt a r θ hr0.le) (heq_of_eq ?_)
    rw [hfun]
    exact e1.symm
  have hfield : ∀ (a : Strand k), ∀ r ∈ Icc (1 / 2 : ℝ) 1, ∀ θ : ℝ,
      tangentMap (𝓡 4) (𝓡 4) f ⟨strandSheet T γ a (r, θ), strandSheetField T γ (fun _ _ => Complex.I) a (r, θ)⟩ =
        ⟨strandSheet T Γ a (shrinkRadius r, θ),
          strandSheetField T Γ (fun _ _ => Complex.I) a (shrinkRadius r, θ)⟩ := by
    intro a r hr θ
    have hr0 : 0 < r := by linarith [hr.1]
    have hn := norm_strandSheet T γ a (q := (r, θ)) hr0.le
    rw [tangentMap_euclidean_apply]
    refine Bundle.TotalSpace.ext (hpt a r θ hr0.le) (heq_of_eq ?_)
    rw [hfun]
    show fderiv ℝ radialShrink _ _ = _
    rw [fderiv_radialShrink_of_inner_eq_zero (norm_ne_zero_iff.1 (hn.trans_ne hr0.ne')) (by
      rw [strandSheet, strandSheetField, real_inner_smul_left, real_inner_smul_right,
        inner_tubeFun_fderiv, mul_zero, mul_zero]), hn]
    simp [strandSheetField, smul_smul, shrinkRadius, hγ, hΓ, braidStack]
  -- the two halves of the doubled shell
  have hlo : ∀ (a : Strand k) (ρ θ : ℝ), ρ ≤ 1 / 2 →
      strandSheet T Γ a (ρ, θ) = (1 / 2 : ℝ) • strandSheet T γ₁ a (2 * ρ, θ) := fun a ρ θ hρ => by
    simp only [strandSheet, hΓ, stackedPath_of_le h₂ a hρ, smul_smul]
    ring_nf
  have hhi : ∀ (a : Strand k) (ρ θ : ℝ), 1 / 2 ≤ ρ →
      strandSheet T Γ a (ρ, θ) = strandSheet T γ₂ (σ₁.onStrands a) (ρ, θ) := fun a ρ θ hρ => by
    simp only [strandSheet, hΓ, stackedPath_of_ge h₁ a hρ, CablePerm.direction_onStrands]
    rfl
  have hd0 : ∀ (a : Strand k) (ρ : ℝ),
      deriv (Γ a) ρ = 2 * deriv (γ₁ a) (2 * ρ) + deriv (γ₂ (σ₁.onStrands a)) ρ := fun a ρ => by
    have e1 := ((h₁.1.1 a).differentiable (by simp) (2 * ρ)).hasDerivAt.scomp ρ
      ((hasDerivAt_id ρ).const_mul (2 : ℝ))
    have e2 := ((h₂.1.1 (σ₁.onStrands a)).differentiable (by simp) ρ).hasDerivAt.sub_const
      (σ₁.onStrands a).point
    refine (e1.add e2).deriv.trans ?_
    simp [Complex.real_smul]
  have hdlo : ∀ (a : Strand k) (ρ θ : ℝ), ρ ≤ 1 / 2 → ∀ u : ℝ × ℝ,
      fderiv ℝ (strandSheet T Γ a) (ρ, θ) u =
        (1 / 2 : ℝ) • fderiv ℝ (strandSheet T γ₁ a) (2 * ρ, θ) (2 * u.1, u.2) := by
    intro a ρ θ hρ u
    have e : deriv (γ₂ (σ₁.onStrands a)) ρ = 0 := by
      have hu := uniqueDiffOn_Iic (1 / 2 : ℝ) ρ hρ
      rw [← ((h₂.1.1 _).differentiable (by simp) ρ).derivWithin hu,
        derivWithin_congr (show EqOn (γ₂ (σ₁.onStrands a)) (fun _ => (σ₁.onStrands a).point)
          (Iic (1 / 2)) from (h₂.2 _).1) ((h₂.2 _).1 ρ hρ)]
      simp
    rw [fderiv_strandSheet T a (contDiff_stackedPath h₁ h₂ a),
      fderiv_strandSheet T a (h₁.1.1 a), hd0, e, add_zero]
    simp only [stackedPath_of_le h₂ a hρ, smul_add, smul_smul]
    have e2 : u.1 • (2 * deriv (γ₁ a) (2 * ρ)) = (2 * u.1) • deriv (γ₁ a) (2 * ρ) := by
      simp [Complex.real_smul]
      ring
    rw [e2]
    congr 2 <;> ring
  have hdhi : ∀ (a : Strand k) (ρ θ : ℝ), 1 / 2 ≤ ρ → ∀ u : ℝ × ℝ,
      fderiv ℝ (strandSheet T Γ a) (ρ, θ) u =
        fderiv ℝ (strandSheet T γ₂ (σ₁.onStrands a)) (ρ, θ) u := by
    intro a ρ θ hρ u
    have e : deriv (γ₁ a) (2 * ρ) = 0 := by
      have h2ρ : (1 : ℝ) ≤ 2 * ρ := by linarith
      have hu := uniqueDiffOn_Ici (1 : ℝ) (2 * ρ) h2ρ
      rw [← ((h₁.1.1 _).differentiable (by simp) (2 * ρ)).derivWithin hu,
        derivWithin_congr (show EqOn (γ₁ a) (fun _ => (σ₁.onStrands a).point)
          (Ici 1) from (h₁.2 _).2) ((h₁.2 _).2 _ h2ρ)]
      simp
    rw [fderiv_strandSheet T a (contDiff_stackedPath h₁ h₂ a),
      fderiv_strandSheet T _ (h₂.1.1 _), hd0, e, mul_zero, zero_add]
    simp only [stackedPath_of_ge h₁ a hρ, CablePerm.direction_onStrands]
    rfl
  have hflo : ∀ (a : Strand k) (ρ θ : ℝ), ρ ≤ 1 / 2 → strandSheetField T Γ (fun _ _ => Complex.I) a (ρ, θ) =
      (1 / 2 : ℝ) • strandSheetField T γ₁ (fun _ _ => Complex.I) a (2 * ρ, θ) := fun a ρ θ hρ => by
    simp only [strandSheetField, hΓ, stackedPath_of_le h₂ a hρ, smul_smul]
    ring_nf
  have hfhi : ∀ (a : Strand k) (ρ θ : ℝ), 1 / 2 ≤ ρ → strandSheetField T Γ (fun _ _ => Complex.I) a (ρ, θ) =
      strandSheetField T γ₂ (fun _ _ => Complex.I) (σ₁.onStrands a) (ρ, θ) := fun a ρ θ hρ => by
    simp only [strandSheetField, hΓ, stackedPath_of_ge h₁ a hρ, CablePerm.direction_onStrands]
    rfl
  have hn1 : ∀ {a : Strand k} {r θ : ℝ}, r ∈ Icc (1 / 2 : ℝ) 1 →
      ‖strandSheet T γ₁ a (r, θ)‖ ≤ 1 := fun {a r θ} hr => by
    rw [norm_strandSheet T γ₁ a (show (0 : ℝ) ≤ r by linarith [hr.1])]
    exact hr.2
  have hins : IsInsertion E₁ D₂.ball D₂.surface D.ball D.surface := by
    refine ⟨fun j p hp => ?_, fun e => e.elim, ?_, ?_, ?_⟩
    · have h1 : ‖(1 / 2 : ℝ) • p‖ ≤ 1 / 2 := by
        rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
        linarith [mem_closedBall_zero_iff.1 hp]
      rw [hDb, hE₁.1 p hp, hb₂ _ (mem_closedBall_zero_iff.2 (h1.trans (by norm_num)))]
      show f ((E.ball ()).toFun p) = _
      rw [hE.1 p hp, hfun, radialShrink, shrinkFactor_of_le h1]
    · rw [hDS, hD₂S]
      show f '' E.surface.carrier =
        h '' E₂.surface.carrier ∪ (D₂.ball none).toFun '' E₁.surface.carrier
      rw [hE.2.1, hE₂.2.1, hE₁.2.1, Diffeomorph.coe_refl, image_id]
      ext x
      simp only [mem_image, mem_union, mem_strandCylinders_iff]
      constructor
      · rintro ⟨_, ⟨a, r, θ, hr, rfl⟩, rfl⟩
        rw [hpt a r θ (by linarith [hr.1])]
        have hρ := shrinkRadius_mem hr
        rcases le_total (shrinkRadius r) (1 / 2) with hc | hc
        · refine Or.inr ⟨_, ⟨a, 2 * shrinkRadius r, θ, ⟨by linarith [hρ.1], by linarith⟩, rfl⟩, ?_⟩
          rw [hlo a _ θ hc, hb₂ _ (mem_closedBall_zero_iff.2
            (hn1 ⟨by linarith [hρ.1], by linarith⟩))]
        · exact Or.inl ⟨σ₁.onStrands a, shrinkRadius r, θ, ⟨hc, hρ.2⟩, hhi a _ θ hc⟩
      · rintro (⟨b, ρ, θ, hρ, rfl⟩ | ⟨_, ⟨a, ρ, θ, hρ, rfl⟩, rfl⟩)
        · obtain ⟨r, hr, he⟩ := exists_shrinkRadius_eq ⟨by linarith [hρ.1], hρ.2⟩
          refine ⟨_, ⟨σ₁.onStrands.symm b, r, θ, hr, rfl⟩, ?_⟩
          rw [hpt _ r θ (by linarith [hr.1]), he, hhi _ ρ θ hρ.1, Equiv.apply_symm_apply]
        · obtain ⟨r, hr, he⟩ := exists_shrinkRadius_eq (ρ := ρ / 2)
            ⟨by linarith [hρ.1], by linarith [hρ.2]⟩
          refine ⟨_, ⟨a, r, θ, hr, rfl⟩, ?_⟩
          rw [hpt _ r θ (by linarith [hr.1]), he, hlo _ _ θ (by linarith [hρ.2]),
            hb₂ _ (mem_closedBall_zero_iff.2 (hn1 hρ))]
          ring_nf
    · rw [hDS, hD₂S]
      show Prod.map (tangentMap (𝓡 4) (𝓡 4) f) (tangentMap (𝓡 4) (𝓡 4) f) '' E.surface.frames =
        Prod.map (tangentMap (𝓡 4) (𝓡 4) h) (tangentMap (𝓡 4) (𝓡 4) h) '' E₂.surface.frames ∪ _
      rw [hE.2.2.1, hE₂.2.2.1, hE₁.2.2.1, Diffeomorph.coe_refl, tangentMap_id, Prod.map_id,
        image_id]
      have hmap : ∀ (a : Strand k) (ρ θ : ℝ), 2 * ρ ∈ Icc (1 / 2 : ℝ) 1 → ∀ u : ℝ × ℝ,
          tangentMap (𝓡 4) (𝓡 4) (D₂.ball none).toFun
              ⟨strandSheet T γ₁ a (2 * ρ, θ), fderiv ℝ (strandSheet T γ₁ a) (2 * ρ, θ) u⟩ =
            ⟨strandSheet T Γ a (ρ, θ),
              fderiv ℝ (strandSheet T Γ a) (ρ, θ) (u.1 / 2, u.2)⟩ := by
        intro a ρ θ hρ u
        rw [htm _ _ (hn1 hρ)]
        refine Bundle.TotalSpace.ext ?_ (heq_of_eq ?_)
        · show (1 / 2 : ℝ) • _ = _
          rw [hlo a _ θ (by linarith [hρ.2])]
        · show (1 / 2 : ℝ) • _ = _
          rw [hdlo a _ θ (by linarith [hρ.2])]
          ring_nf
          rfl
      ext x
      constructor
      · rintro ⟨_, ⟨a, r, θ, u, v, hr, huv, rfl⟩, rfl⟩
        have hρ := shrinkRadius_mem hr
        have hpos : 0 < (deriv shrinkRadius r * u.1) * v.2 - u.2 * (deriv shrinkRadius r * v.1) := by
          rw [show (deriv shrinkRadius r * u.1) * v.2 - u.2 * (deriv shrinkRadius r * v.1) =
            deriv shrinkRadius r * (u.1 * v.2 - u.2 * v.1) by ring]
          exact mul_pos (deriv_shrinkRadius_pos (by linarith [hr.1])) huv
        simp only [Prod.map_apply, hd a r hr θ]
        rcases le_total (shrinkRadius r) (1 / 2) with hc | hc
        · refine Or.inr ⟨_, ⟨a, 2 * shrinkRadius r, θ, (2 * (deriv shrinkRadius r * u.1), u.2),
            (2 * (deriv shrinkRadius r * v.1), v.2), ⟨by linarith [hρ.1], by linarith⟩, ?_, rfl⟩, ?_⟩
          · simp only
            nlinarith
          · simp only [Prod.map_apply,
              hmap a (shrinkRadius r) θ ⟨by linarith [hρ.1], by linarith⟩,
              mul_div_cancel_left₀ _ (two_ne_zero (α := ℝ))]
        · refine Or.inl ⟨σ₁.onStrands a, shrinkRadius r, θ, (deriv shrinkRadius r * u.1, u.2),
            (deriv shrinkRadius r * v.1, v.2), ⟨hc, hρ.2⟩, hpos, ?_⟩
          simp only [hdhi a _ θ hc]
          exact Prod.ext (Bundle.TotalSpace.ext (hhi a _ θ hc) (heq_of_eq rfl))
            (Bundle.TotalSpace.ext (hhi a _ θ hc) (heq_of_eq rfl))
      · rintro (⟨b, ρ, θ, u, v, hρ, huv, rfl⟩ | ⟨_, ⟨a, ρ, θ, u, v, hρ, huv, rfl⟩, rfl⟩)
        · obtain ⟨r, hr, rfl⟩ := exists_shrinkRadius_eq ⟨by linarith [hρ.1], hρ.2⟩
          obtain ⟨a, rfl⟩ := σ₁.onStrands.surjective b
          have hp := deriv_shrinkRadius_pos (show (0 : ℝ) ≤ r by linarith [hr.1])
          refine ⟨_, ⟨a, r, θ, ((deriv shrinkRadius r)⁻¹ * u.1, u.2),
            ((deriv shrinkRadius r)⁻¹ * v.1, v.2), hr, ?_, rfl⟩, ?_⟩
          · rw [show (deriv shrinkRadius r)⁻¹ * u.1 * v.2 - u.2 * ((deriv shrinkRadius r)⁻¹ * v.1) =
              (deriv shrinkRadius r)⁻¹ * (u.1 * v.2 - u.2 * v.1) by ring]
            positivity
          simp only [Prod.map_apply, hd a r hr θ, mul_inv_cancel_left₀ hp.ne',
            hdhi a _ θ hρ.1]
          exact Prod.ext (Bundle.TotalSpace.ext (hhi a _ θ hρ.1) (heq_of_eq rfl))
            (Bundle.TotalSpace.ext (hhi a _ θ hρ.1) (heq_of_eq rfl))
        · obtain ⟨r, hr, he⟩ := exists_shrinkRadius_eq (ρ := ρ / 2)
            ⟨by linarith [hρ.1], by linarith [hρ.2]⟩
          have hp := deriv_shrinkRadius_pos (show (0 : ℝ) ≤ r by linarith [hr.1])
          refine ⟨_, ⟨a, r, θ, ((deriv shrinkRadius r)⁻¹ * (u.1 / 2), u.2),
            ((deriv shrinkRadius r)⁻¹ * (v.1 / 2), v.2), hr, ?_, rfl⟩, ?_⟩
          · rw [show (deriv shrinkRadius r)⁻¹ * (u.1 / 2) * v.2 -
                u.2 * ((deriv shrinkRadius r)⁻¹ * (v.1 / 2)) =
              (deriv shrinkRadius r)⁻¹ / 2 * (u.1 * v.2 - u.2 * v.1) by ring]
            positivity
          obtain rfl : ρ = 2 * shrinkRadius r := by linarith
          simp only [Prod.map_apply, hd a r hr θ, mul_inv_cancel_left₀ hp.ne',
            hmap a _ θ hρ]
    · rw [hDS, hD₂S]
      show tangentMap (𝓡 4) (𝓡 4) f '' E.surface.normal =
        tangentMap (𝓡 4) (𝓡 4) h '' E₂.surface.normal ∪ _
      rw [hE.2.2.2, hE₂.2.2.2, hE₁.2.2.2, Diffeomorph.coe_refl, tangentMap_id, image_id]
      ext x
      simp only [mem_union, mem_image, mem_strandCylinderField_iff]
      constructor
      · rintro ⟨_, ⟨a, r, θ, hr, rfl⟩, rfl⟩
        rw [hfield a r hr θ]
        have hρ := shrinkRadius_mem hr
        rcases le_total (shrinkRadius r) (1 / 2) with hc | hc
        · refine Or.inr ⟨_, ⟨a, 2 * shrinkRadius r, θ, ⟨by linarith [hρ.1], by linarith⟩, rfl⟩, ?_⟩
          rw [htm _ _ (hn1 ⟨by linarith [hρ.1], by linarith⟩)]
          exact Bundle.TotalSpace.ext (hlo a _ θ hc).symm (heq_of_eq (hflo a _ θ hc).symm)
        · exact Or.inl ⟨σ₁.onStrands a, shrinkRadius r, θ, ⟨hc, hρ.2⟩,
            Bundle.TotalSpace.ext (hhi a _ θ hc) (heq_of_eq (hfhi a _ θ hc))⟩
      · rintro (⟨b, ρ, θ, hρ, rfl⟩ | ⟨_, ⟨a, ρ, θ, hρ, rfl⟩, rfl⟩)
        · obtain ⟨r, hr, he⟩ := exists_shrinkRadius_eq ⟨by linarith [hρ.1], hρ.2⟩
          obtain ⟨a, rfl⟩ := σ₁.onStrands.surjective b
          refine ⟨_, ⟨a, r, θ, hr, rfl⟩, ?_⟩
          rw [hfield a r hr θ, he]
          exact Bundle.TotalSpace.ext (hhi a _ θ hρ.1) (heq_of_eq (hfhi a _ θ hρ.1))
        · obtain ⟨r, hr, he⟩ := exists_shrinkRadius_eq (ρ := ρ / 2)
            ⟨by linarith [hρ.1], by linarith [hρ.2]⟩
          refine ⟨_, ⟨a, r, θ, hr, rfl⟩, ?_⟩
          rw [hfield a r hr θ, he, htm _ _ (hn1 hρ)]
          refine Bundle.TotalSpace.ext ?_ (heq_of_eq ?_)
          · show strandSheet T Γ a (ρ / 2, θ) = _
            rw [hlo a _ θ (by linarith [hρ.2])]
            ring_nf
          · show strandSheetField T Γ (fun _ _ => Complex.I) a (ρ / 2, θ) = _
            rw [hflo a _ θ (by linarith [hρ.2])]
            ring_nf
  -- the values
  have key := A.evaluate_comp' E₁ D₂ D hins (fun _ => d) (fun e : Empty => e.elim) (fun _ => v)
    fun e => e.elim
  rw [A.of_evaluate_eq_of_moved (Equiv.sumEmpty Unit Empty).symm
      (fun i => match i with | .inl _ => rfl | .inr e => e.elim) E D f hf hcb (fun p => (hsph p).1)
      hDS hDb d v _ _ (fun i => match i with | .inl _ => rfl | .inr e => e.elim)
      (fun i => match i with | .inl _ => HEq.rfl | .inr e => e.elim),
    A.of_evaluate_eq_of_moved (Equiv.ofUnique Unit (Option Empty))
      (fun i => match i with | none => rfl | some e => e.elim) E₂ D₂ h hh (by simp [h])
      (fun _ => rfl) hD₂S hD₂b (E₁.surface.degree N fun _ => d)
      (A.evaluate E₁ (fun _ => d) fun _ => v) _ _
      (fun i => match i with | none => rfl | some e => e.elim)
      (fun i => match i with | none => HEq.rfl | some e => e.elim)] at key
  exact key

end Theory

end Lasagna

end
