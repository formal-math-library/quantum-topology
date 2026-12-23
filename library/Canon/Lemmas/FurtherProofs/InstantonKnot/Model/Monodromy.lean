/-
The monodromy of a singular model connection near the points of a link with an arc.
-/
import Canon.InstantonFloer.Homology
import Canon.Lemmas.FurtherProofs.InstantonKnot.Model.Cone
import Canon.Lemmas.FurtherProofs.InstantonKnot.Model.Coordinates
import Canon.Lemmas.FurtherProofs.InstantonKnot.Model.LineMonodromy
import Canon.Lemmas.FurtherProofs.InstantonKnot.Model.Patch

/-!
# The monodromy of a singular model

A model singular connection of a link with an arc is given by its holonomies round small transverse
discs.  In coordinates in which the link is a line and the arc is a half-line that ends on it, or
the arc is a line, it is flat and has a monodromy; small flat discs in the coordinates determine it.

## Main definitions

* `FurtherProofs.InstantonKnot.Model.IsLinkPatch`: coordinates near a point of the link.
* `FurtherProofs.InstantonKnot.Model.IsArcPatch`: coordinates near an inner point of the arc.

## Main results

* `FurtherProofs.InstantonKnot.Model.exists_isLineMonodromy_link`: near the link the monodromy is
  imaginary, and it changes its sign at the arc.
* `FurtherProofs.InstantonKnot.Model.exists_isLineMonodromy_arc`: near the arc it is `-1`.
-/

open scoped ContDiff Quaternion Topology Real
open Metric Set SingularInstanton FurtherProofs.PropertyP

noncomputable section

namespace FurtherProofs.InstantonKnot.Model

variable {P : EuclideanSpace ℝ (Fin 3) → ℍ[ℝ]} {Φ : ℍ[ℝ] → EuclideanSpace ℝ (Fin 3)}
  {O : Set ℍ[ℝ]} {r ρ : ℝ} {v₀ : EuclideanSpace ℝ (Fin 3)} {k l m : Fin 3}

/-! ### Flat discs -/

/-- The disc of radius `ρ` round `v₀` in the directions `k` and `l`. -/
def flatDisc (v₀ : EuclideanSpace ℝ (Fin 3)) (ρ : ℝ) (k l : Fin 3) (y : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 3) :=
  v₀ + (y 0 • EuclideanSpace.single k ρ + y 1 • EuclideanSpace.single l ρ)

/-- The boundary of the disc. -/
def flatCircle (v₀ : EuclideanSpace ℝ (Fin 3)) (ρ : ℝ) (k l : Fin 3) (t : ℝ) :
    EuclideanSpace ℝ (Fin 3) :=
  flatDisc v₀ ρ k l !₂[Real.cos t, Real.sin t]

theorem flatDisc_zero : flatDisc v₀ ρ k l 0 = v₀ := by simp [flatDisc]

theorem contDiff_flatDisc : ContDiff ℝ ∞ (flatDisc v₀ ρ k l) := by
  unfold flatDisc
  fun_prop

theorem contDiff_flatCircle : ContDiff ℝ ∞ (flatCircle v₀ ρ k l) := by
  refine contDiff_flatDisc.comp ?_
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  exacts [Real.contDiff_cos, Real.contDiff_sin]

theorem hasDerivAt_flatCircle (t : ℝ) :
    HasDerivAt (flatCircle v₀ ρ k l) (deriv (flatCircle v₀ ρ k l) t) t :=
  (contDiff_flatCircle.differentiable (by simp) t).hasDerivAt

theorem flatDisc_mem_ball (hr : 0 < r) (h₀ : ‖v₀‖ ≤ r / 4) {y : EuclideanSpace ℝ (Fin 2)}
    (hy : y ∈ closedBall 0 1) : flatDisc v₀ (r / 4) k l y ∈ ball 0 r := by
  have hle : ∀ i (j : Fin 3), ‖y i • (EuclideanSpace.single j (r / 4) : EuclideanSpace ℝ (Fin 3))‖ ≤
      r / 4 := fun i j => by
    rw [norm_smul, PiLp.norm_single, Real.norm_of_nonneg (by positivity : 0 ≤ r / 4)]
    exact mul_le_of_le_one_left (by positivity)
      ((PiLp.norm_apply_le y i).trans (mem_closedBall_zero_iff.1 hy))
  rw [mem_ball_zero_iff, flatDisc]
  have h1 := norm_add_le v₀
    (y 0 • EuclideanSpace.single k (r / 4) + y 1 • EuclideanSpace.single l (r / 4))
  have h2 := norm_add_le (y 0 • (EuclideanSpace.single k (r / 4) : EuclideanSpace ℝ (Fin 3)))
    (y 1 • EuclideanSpace.single l (r / 4))
  linarith [hle 0 k, hle 1 l]

theorem flatCircle_mem_ball (hr : 0 < r) (h₀ : ‖v₀‖ ≤ r / 4) (t : ℝ) :
    flatCircle v₀ (r / 4) k l t ∈ ball 0 r :=
  flatDisc_mem_ball hr h₀ (mem_closedBall_zero_iff.2 (by simp [EuclideanSpace.norm_eq]))

theorem linearIndependent_single (hkl : k ≠ l) (hkm : k ≠ m) (hlm : l ≠ m) {a b c : ℝ} (ha : a ≠ 0)
    (hb : b ≠ 0) (hc : c ≠ 0) :
    LinearIndependent ℝ ![(EuclideanSpace.single k a : EuclideanSpace ℝ (Fin 3)),
      EuclideanSpace.single l b, EuclideanSpace.single m c] := by
  refine Fintype.linearIndependent_iff.2 fun g hg => ?_
  have h : ∀ j, g 0 * (if j = k then a else 0) + g 1 * (if j = l then b else 0) +
      g 2 * (if j = m then c else 0) = 0 := fun j => by
    have := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v j) hg
    simpa [Fin.sum_univ_three, PiLp.single_apply] using this
  have h0 := h k
  have h1 := h l
  have h2 := h m
  simp [hkl, hkm, hlm, hkl.symm, hkm.symm, hlm.symm, ha, hb, hc] at h0 h1 h2
  intro i
  fin_cases i
  exacts [h0, h1, h2]

/-! ### Curves and discs in the coordinates -/

/-- In the coordinates a curve on the sphere has a velocity, which `P` carries to its velocity. -/
theorem IsPatch.exists_velocity (hP : IsPatch P Φ O r) {γ : ℝ → ℍ[ℝ]} {γ' : ℍ[ℝ]} {t : ℝ}
    (hγ : HasDerivAt γ γ' t) (h1 : ∀ u, ‖γ u‖ = 1) (ht : γ t ∈ O) :
    ∃ w, HasDerivAt (fun u => Φ (γ u)) w t ∧ fderiv ℝ P (Φ (γ t)) w = γ' := by
  have hΦ := ((hP.contDiffOn.contDiffAt (hP.isOpen.mem_nhds ht)).differentiableAt
    (by simp)).hasFDerivAt
  have h2 := hΦ.comp_hasDerivAt t hγ
  refine ⟨_, h2, ?_⟩
  have h3 := ((hP.contDiff.differentiable (by simp)) (Φ (γ t))).hasFDerivAt.comp_hasDerivAt t h2
  refine h3.unique (hγ.congr_of_eventuallyEq ?_)
  filter_upwards [hγ.continuousAt.preimage_mem_nhds (hP.isOpen.mem_nhds ht)] with u hu
  simp only [Function.comp_apply]
  rw [hP.apply_apply hu, h1, inv_one, one_smul]

/-- A curve on the sphere which in the coordinates runs along an axis. -/
theorem IsPatch.exists_single (hP : IsPatch P Φ O r) {γ : ℝ → ℍ[ℝ]} {γ' : ℍ[ℝ]} {t : ℝ}
    (hγ : HasDerivAt γ γ' t) (h1 : ∀ u, ‖γ u‖ = 1) (h0 : γ' ≠ 0) (hv₀ : v₀ ∈ ball 0 r)
    (ht : P v₀ = γ t) (hm : ∀ᶠ u in 𝓝 t, ∀ v ∈ ball (0 : EuclideanSpace ℝ (Fin 3)) r,
      P v = γ u → ∀ k ≠ m, v k = 0) :
    ∃ a ≠ 0, γ' = fderiv ℝ P v₀ (EuclideanSpace.single m a) := by
  have htO : γ t ∈ O := ht ▸ hP.mem hv₀
  obtain ⟨w, hw, hwγ⟩ := hP.exists_velocity hγ h1 htO
  rw [← ht, hP.leftInverse hv₀] at hwγ
  have hk : ∀ k ≠ m, w k = 0 := fun k hk => by
    have h2 : HasDerivAt (fun u => Φ (γ u) k) (w k) t :=
      (EuclideanSpace.proj k : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt t hw
    refine h2.unique ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq ?_)
    filter_upwards [hγ.continuousAt.preimage_mem_nhds (hP.isOpen.mem_nhds htO), hm] with u hu hu'
    refine hu' _ (hP.mem_ball hu) ?_ k hk
    rw [hP.apply_apply hu, h1, inv_one, one_smul]
  have hw' : w = EuclideanSpace.single m (w m) := by
    ext k
    by_cases h : k = m
    · simp [h]
    · simp [h, hk k h]
  refine ⟨w m, fun h => h0 ?_, by rw [← hw', hwγ]⟩
  rw [← hwγ, hw', h, show EuclideanSpace.single m (0 : ℝ) = 0 by ext; simp, map_zero]

/-- The derivative of the parametrisation is injective. -/
theorem IsPatch.injective_fderiv (hP : IsPatch P Φ O r) {v : EuclideanSpace ℝ (Fin 3)}
    (hv : v ∈ ball 0 r) : Function.Injective (fderiv ℝ P v) := by
  have h1 := ((hP.contDiffOn.contDiffAt (hP.isOpen.mem_nhds (hP.mem hv))).differentiableAt
    (by simp)).hasFDerivAt.comp v ((hP.contDiff.differentiable (by simp)) v).hasFDerivAt
  have h2 := h1.unique ((hasFDerivAt_id v).congr_of_eventuallyEq
    (Filter.eventually_of_mem (isOpen_ball.mem_nhds hv) fun w hw => hP.leftInverse hw))
  exact Function.LeftInverse.injective (g := fderiv ℝ Φ (P v)) fun w => DFunLike.congr_fun h2 w

/-- The tangent vectors of the image of a disc and a transverse vector are independent. -/
theorem IsPatch.linearIndependent (hP : IsPatch P Φ O r) (hv₀ : v₀ ∈ ball 0 r) (hρ : ρ ≠ 0)
    (hkl : k ≠ l) (hkm : k ≠ m) (hlm : l ≠ m) {a : ℝ} (ha : a ≠ 0) :
    LinearIndependent ℝ ![fderiv ℝ (P ∘ flatDisc v₀ ρ k l) 0 (EuclideanSpace.single 0 1),
      fderiv ℝ (P ∘ flatDisc v₀ ρ k l) 0 (EuclideanSpace.single 1 1),
      fderiv ℝ P v₀ (EuclideanSpace.single m a)] := by
  let L := (EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).smulRight
      (EuclideanSpace.single k ρ : EuclideanSpace ℝ (Fin 3)) +
    (EuclideanSpace.proj 1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).smulRight (EuclideanSpace.single l ρ)
  have hd : HasFDerivAt (flatDisc v₀ ρ k l) L 0 := L.hasFDerivAt.const_add v₀
  have h1 : ∀ y, fderiv ℝ (P ∘ flatDisc v₀ ρ k l) 0 y = fderiv ℝ P v₀
      (y 0 • EuclideanSpace.single k ρ + y 1 • EuclideanSpace.single l ρ) := fun y => by
    rw [fderiv_comp 0 ((hP.contDiff.differentiable (by simp)) _) hd.differentiableAt, hd.fderiv,
      flatDisc_zero]
    simp [L]
  have h2 : LinearIndependent ℝ (fderiv ℝ P v₀ ∘ ![EuclideanSpace.single k ρ,
      EuclideanSpace.single l ρ, EuclideanSpace.single m a]) :=
    (linearIndependent_single hkl hkm hlm hρ hρ ha).map' (fderiv ℝ P v₀).toLinearMap
      (LinearMap.ker_eq_bot.2 (hP.injective_fderiv hv₀))
  convert h2 using 1
  funext i
  fin_cases i <;> simp [h1]

/-! ### Coordinates near link and arc -/

variable {n : ℕ} {Γ : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} {A : Form} {b : Prop}

/-- In the coordinates `P` the link is the line and the arc is the half-line, or empty. -/
structure IsLinkPatch (Γ : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) (b : Prop)
    (P : EuclideanSpace ℝ (Fin 3) → ℍ[ℝ]) (r : ℝ) : Prop where
  link {v : EuclideanSpace ℝ (Fin 3)} : v ∈ ball 0 r →
    ((∃ i t, P v = toQuaternion (Γ.link i t)) ↔ v 1 = 0 ∧ v 2 = 0)
  arc {v : EuclideanSpace ℝ (Fin 3)} : v ∈ ball 0 r →
    ((∃ s ∈ Icc (0 : ℝ) 1, P v = toQuaternion (Γ.arcCoe s)) ↔ b ∧ v 0 = 0 ∧ v 2 = 0 ∧ 0 ≤ v 1)

/-- In the coordinates `P` the arc is the line and there is no point of the link. -/
structure IsArcPatch (Γ : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n)
    (P : EuclideanSpace ℝ (Fin 3) → ℍ[ℝ]) (r : ℝ) : Prop where
  link {v : EuclideanSpace ℝ (Fin 3)} (i : Fin n) (t : ℝ) : v ∈ ball 0 r →
    P v ≠ toQuaternion (Γ.link i t)
  arc {v : EuclideanSpace ℝ (Fin 3)} : v ∈ ball 0 r →
    ((∃ s ∈ Icc (0 : ℝ) 1, P v = toQuaternion (Γ.arcCoe s)) ↔ v 1 = 0 ∧ v 2 = 0)

theorem IsLinkPatch.mem_iff (h : IsLinkPatch Γ b P r) {v : EuclideanSpace ℝ (Fin 3)}
    (hv : v ∈ ball 0 r) : P v ∈ Γ.singularSet ↔ v ∈ corner b := by
  refine (or_congr (h.link hv) (h.arc hv)).trans ?_
  simp only [corner, mem_ofPred_eq]
  tauto

theorem IsArcPatch.mem_iff (h : IsArcPatch Γ P r) {v : EuclideanSpace ℝ (Fin 3)}
    (hv : v ∈ ball 0 r) : P v ∈ Γ.singularSet ↔ v ∈ corner False := by
  refine (or_congr (iff_false_intro fun ⟨i, t, h1⟩ => h.link i t hv h1) (h.arc hv)).trans ?_
  simp only [corner, mem_ofPred_eq]
  tauto

theorem isOpen_ball_diff_corner : IsOpen (ball 0 r \ corner b) := by
  have h : ball 0 r \ corner b = slitBall r ∪ (sideBall b r 1 ∪ sideBall b r (-1)) :=
    Subset.antisymm (fun _ => ball_diff_corner_subset)
      (union_subset slitBall_subset (union_subset sideBall_subset sideBall_subset))
  rw [h]
  exact isOpen_slitBall.union (isOpen_sideBall.union isOpen_sideBall)

/-- In coordinates in which link and arc are the line and the half-line a flat connection has a
monodromy. -/
theorem IsPatch.exists_monodromy (hP : IsPatch P Φ O r) (hr : 0 < r) {U : Set ℍ[ℝ]}
    (hU : IsOpen U) (hPU : ∀ v ∈ ball 0 r, P v ∈ U)
    (hΓ : ∀ v ∈ ball 0 r, P v ∈ Γ.singularSet ↔ v ∈ corner b)
    (hs : ∀ a, SmoothOn (A a) Γ.complement) (hre : ∀ a, ∀ x ∈ Γ.complement, (A a x).re = 0)
    (hflat : ∀ a, ∀ x ∈ Γ.complement ∩ U, curvatureForm A a x = 0) :
    IsConnectionOn (pullForm A P) (ball 0 r \ corner b) ∧
      ∃ g₀ g k, IsLineMonodromy (pullForm A P) b r g₀ g k := by
  have hmaps : MapsTo P (ball 0 r \ corner b) (Γ.complement ∩ U) := fun v hv =>
    ⟨⟨hP.norm_eq_one v, fun h => hv.2 ((hΓ v hv.1).1 h)⟩, hPU v hv.1⟩
  have hcone := isOpen_cone_inter Γ hU
  have hs' : ∀ a, SmoothOn (A a) (Γ.complement ∩ U) := fun a =>
    ContDiffOn.mono (hs a) fun y hy => hy.1
  have hα : IsConnectionOn (pullForm A P) (ball 0 r \ corner b) :=
    isConnectionOn_pullForm hcone (fun x hx => hx.1.1) hs' isOpen_ball_diff_corner
      hP.contDiff.contDiffOn hmaps fun a x hx => hre a x hx.1
  exact ⟨hα, exists_isLineMonodromy hr hα fun v hv w w' => formCurvature_pullForm hcone
    (fun x hx => hx.1.1) hs' isOpen_ball_diff_corner hP.contDiff.contDiffOn hmaps hflat hv w w'⟩

/-! ### Holonomies -/

/-- The holonomy of `A` round the boundaries of transverse discs of the link and the arc, within the
distance `ε` of them, is that of a singular model. -/
def HasModelHolonomy (Γ : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) (A : Form)
    (ε : ℝ) : Prop :=
  ∀ δ : EuclideanSpace ℝ (Fin 2) → ℍ[ℝ], ContDiff ℝ ∞ δ →
    (∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1,
      ‖δ y‖ = 1 ∧ δ y ∈ thickening ε Γ.singularSet ∧ (y ≠ 0 → δ y ∉ Γ.singularSet)) →
    (∀ i t, δ 0 = toQuaternion (Γ.link i t) →
      LinearIndependent ℝ ![fderiv ℝ δ 0 (EuclideanSpace.single 0 1),
        fderiv ℝ δ 0 (EuclideanSpace.single 1 1),
        toQuaternion (deriv (fun u => (Γ.link i u : EuclideanSpace ℝ (Fin 4))) t)] →
      (holonomyAround A fun τ => δ !₂[Real.cos τ, Real.sin τ]).re = 0) ∧
    ∀ s ∈ Set.Ioo (0 : ℝ) 1, δ 0 = toQuaternion (Γ.arcCoe s) →
      LinearIndependent ℝ ![fderiv ℝ δ 0 (EuclideanSpace.single 0 1),
        fderiv ℝ δ 0 (EuclideanSpace.single 1 1), toQuaternion (deriv Γ.arcCoe s)] →
      holonomyAround A (fun τ => δ !₂[Real.cos τ, Real.sin τ]) = -1

/-- **The holonomy round small circles in the coordinates.**  For a singular model the end of the
solution of the equation of parallel transport is imaginary if the circle links the link, and `-1`
if it links the arc. -/
theorem IsPatch.exists_solution {ε : ℝ} (hP : IsPatch P Φ O r) (hr : 0 < r)
    (hδ : HasModelHolonomy Γ A ε) (hth : ∀ v ∈ ball 0 r, P v ∈ thickening ε Γ.singularSet)
    (hΓ : ∀ v ∈ ball 0 r, P v ∈ Γ.singularSet ↔ v ∈ corner b)
    (hα : IsConnectionOn (pullForm A P) (ball 0 r \ corner b)) (hkl : k ≠ l) (hkm : k ≠ m)
    (hlm : l ≠ m) (hv₀ : ‖v₀‖ ≤ r / 4) (hd : ∀ y ≠ 0, flatDisc v₀ (r / 4) k l y ∉ corner b) :
    ∃ u : ℝ → ℍ[ℝ], u 0 = 1 ∧ (∀ t, HasDerivAt u (-(pullForm A P (flatCircle v₀ (r / 4) k l t)
        (deriv (flatCircle v₀ (r / 4) k l) t)) * u t) t) ∧
      (∀ i t, P v₀ = toQuaternion (Γ.link i t) →
        (∀ᶠ u in 𝓝 t, ∀ v ∈ ball (0 : EuclideanSpace ℝ (Fin 3)) r,
          P v = toQuaternion (Γ.link i u) → ∀ j ≠ m, v j = 0) → (u (2 * π)).re = 0) ∧
      ∀ s ∈ Ioo (0 : ℝ) 1, P v₀ = toQuaternion (Γ.arcCoe s) →
        (∀ᶠ u in 𝓝 s, ∀ v ∈ ball (0 : EuclideanSpace ℝ (Fin 3)) r,
          P v = toQuaternion (Γ.arcCoe u) → ∀ j ≠ m, v j = 0) → u (2 * π) = -1 := by
  have hball : v₀ ∈ ball 0 r := mem_ball_zero_iff.2 (by linarith)
  have hn : ∀ t : ℝ, ‖(!₂[Real.cos t, Real.sin t] : EuclideanSpace ℝ (Fin 2))‖ = 1 := fun t => by
    simp [EuclideanSpace.norm_eq]
  obtain ⟨u, hu0, hu, hu1⟩ := exists_solution_pullForm hα contDiff_flatCircle
    (fun t => ⟨flatCircle_mem_ball hr hv₀ t, hd _ (norm_ne_zero_iff.1 (by simp [hn]))⟩)
    (fun t => (hP.contDiff.differentiable (by simp)) _) fun t => hP.norm_eq_one _
  obtain ⟨hL, hC⟩ := hδ _ (hP.contDiff.comp contDiff_flatDisc) fun y hy => ⟨hP.norm_eq_one _,
    hth _ (flatDisc_mem_ball hr hv₀ hy), fun hy0 h => hd y hy0 ((hΓ _ (flatDisc_mem_ball hr hv₀
      hy)).1 h)⟩
  have key : ∀ {γ : ℝ → EuclideanSpace ℝ (Fin 4)} {t : ℝ}, DifferentiableAt ℝ γ t →
      (∀ u, ‖γ u‖ = 1) → deriv γ t ≠ 0 → P v₀ = toQuaternion (γ t) →
      (∀ᶠ u in 𝓝 t, ∀ v ∈ ball (0 : EuclideanSpace ℝ (Fin 3)) r,
        P v = toQuaternion (γ u) → ∀ j ≠ m, v j = 0) → LinearIndependent ℝ
      ![fderiv ℝ (P ∘ flatDisc v₀ (r / 4) k l) 0 (EuclideanSpace.single 0 1),
        fderiv ℝ (P ∘ flatDisc v₀ (r / 4) k l) 0 (EuclideanSpace.single 1 1),
        toQuaternion (deriv γ t)] := by
    intro γ t hγ h1 hγ0 ht hm
    obtain ⟨a, ha, haγ⟩ := hP.exists_single (hasDerivAt_toQuaternion hγ.hasDerivAt)
      (fun u => by rw [norm_toQuaternion, h1]) (fun h => hγ0 (by
        rw [← norm_eq_zero, ← norm_toQuaternion, h, norm_zero])) hball ht hm
    rw [haγ]
    exact hP.linearIndependent hball (by positivity) hkl hkm hlm ha
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  refine ⟨u, hu0, hu, fun i t ht hm => ?_, fun s hs hsv hm => ?_⟩
  · rw [← hu1]
    exact hL i t (by rw [Function.comp_apply, flatDisc_zero, ht]) (key
      ((contMDiff_iff_contDiff.1 (contMDiff_coe_sphere.comp (Γ.link.contMDiff i))).differentiable
        (n := ∞) (by simp) t) (fun u => norm_eq_of_mem_sphere _)
      (Manifold.deriv_coe_ne_zero_of_mfderiv_sphere_ne_zero
        ((Γ.link.contMDiff i).mdifferentiableAt (by simp)) (Γ.link.mfderiv_ne_zero i t)) ht hm)
  · rw [← hu1]
    exact hC s hs (by rw [Function.comp_apply, flatDisc_zero, hsv]) (key
      (Γ.contDiff_arcCoe.differentiable (by simp) s) (fun u => norm_eq_of_mem_sphere _)
      (Γ.deriv_arcCoe_ne_zero (Ioo_subset_Icc_self hs)) hsv hm)

/-- A conjugate of `q` is `-1` only if `q` is. -/
theorem eq_neg_one_of_mul_mul_star {p q : ℍ[ℝ]} (hp : ‖p‖ = 1) (h : p * q * star p = -1) :
    q = -1 := by
  have h1 := star_mul_of_norm_eq_one hp
  calc q = star p * (p * q * star p) * p := by
        rw [mul_assoc p, ← mul_assoc, h1, one_mul, mul_assoc, h1, mul_one]
    _ = -1 := by rw [h, mul_neg_one, neg_mul, h1]

/-- The image of a parameter strictly between zero and one is no point of the link. -/
theorem mem_Ioo_of_ne_link {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (h : ∀ i t, toQuaternion (Γ.arcCoe s) ≠ toQuaternion (Γ.link i t)) : s ∈ Ioo (0 : ℝ) 1 := by
  obtain ⟨i, j, s₀, s₁, -, e0, e1, -⟩ := Γ.exists_ends
  exact ⟨hs.1.lt_of_ne' fun h0 => h i s₀ (by rw [h0, ArcLink.arcCoe, e0]),
    hs.2.lt_of_ne fun h1 => h j s₁ (by rw [h1, ArcLink.arcCoe, e1])⟩

/-- **The monodromy of a singular model near the link.**  In suitable coordinates the monodromy of
the connection round the link is imaginary; on the two sides of the arc it differs by a sign. -/
theorem exists_isLineMonodromy_link (hA : IsSingularModel Γ A) : ∃ ε > 0,
    ∀ {P Φ O r b}, IsPatch P Φ O r → 0 < r → IsLinkPatch Γ b P r →
      (∀ v ∈ ball 0 r, P v ∈ thickening ε Γ.singularSet) →
      IsConnectionOn (pullForm A P) (ball 0 r \ corner b) ∧
      ∃ g₀ g k, IsLineMonodromy (pullForm A P) b r g₀ g k ∧ (k 1).re = 0 ∧
        (b → k (-1) = -k 1) := by
  obtain ⟨hs, hre, ε, hε, hflat, hδ⟩ := hA
  refine ⟨ε, hε, fun {P Φ O r b} hP hr hΓ hth => ?_⟩
  have hS := fun v (hv : v ∈ ball (0 : EuclideanSpace ℝ (Fin 3)) r) => hΓ.mem_iff hv
  obtain ⟨hα, g₀, g, k, hmon⟩ := hP.exists_monodromy hr isOpen_thickening hth hS hs hre hflat
  have hr4 : 0 < r / 4 := by positivity
  have hn : ∀ j : Fin 3, ‖(EuclideanSpace.single j (r / 4) : EuclideanSpace ℝ (Fin 3))‖ ≤ r / 4 :=
    fun j => by rw [PiLp.norm_single, Real.norm_of_nonneg (by positivity)]
  have hball : ∀ j : Fin 3, EuclideanSpace.single j (r / 4) ∈
      ball (0 : EuclideanSpace ℝ (Fin 3)) r := fun j =>
    mem_ball_zero_iff.2 ((hn j).trans_lt (by linarith))
  refine ⟨hα, g₀, g, k, hmon, ?_, fun hb => ?_⟩
  · obtain ⟨i, t, hit⟩ := (hΓ.link (hball 0)).2 (by simp)
    obtain ⟨u, hu0, hu, hL, -⟩ := hP.exists_solution hr hδ hth hS hα (k := 1) (l := 2) (m := 0)
      (by decide) (by decide) (by decide) (hn 0) fun y hy h => hy (by
        simp only [corner, flatDisc, mem_ofPred_eq] at h
        simp [hr.ne'] at h
        ext j
        fin_cases j
        exacts [h.2, h.1])
    have h1 := hL i t hit (.of_forall fun u v hv h j hj => by
      have h2 := (hΓ.link hv).1 ⟨i, u, h⟩
      fin_cases j
      exacts [absurd rfl hj, h2.1, h2.2])
    obtain ⟨w, hw, he⟩ := hmon.eq_mul_of_line (s := 1) hα hasDerivAt_flatCircle hu hu0 hr4
      (c := r / 4) (fun _ => by simpa using hr) (flatCircle_mem_ball hr (hn 0))
      (fun t => by simp [flatCircle, flatDisc]) (fun t => by simp [flatCircle, flatDisc, mul_comm])
      (fun t => by simp [flatCircle, flatDisc, mul_comm])
    rwa [he, PropertyP.re_mul_comm, ← mul_assoc, star_mul_of_norm_eq_one hw, one_mul,
      Quaternion.re_star] at h1
  · obtain ⟨s, hs, hsv⟩ := (hΓ.arc (hball 1)).2 (by simp [hb, hr4.le])
    have hs' := mem_Ioo_of_ne_link hs fun i t h => by
      have := ((hΓ.link (hball 1)).1 ⟨i, t, hsv.trans h⟩).1
      simp [hr.ne'] at this
    obtain ⟨u, hu0, hu, -, hC⟩ := hP.exists_solution hr hδ hth hS hα (k := 0) (l := 2) (m := 1)
      (by decide) (by decide) (by decide) (hn 1) fun y hy h => hy (by
        simp only [corner, flatDisc, mem_ofPred_eq] at h
        simp [hr.ne'] at h
        ext j
        fin_cases j
        exacts [h.2.2.1, h.1])
    have h1 := hC s hs' hsv (by
      filter_upwards [Icc_mem_nhds hs'.1 hs'.2] with u hu v hv h j hj
      have h2 := (hΓ.arc hv).1 ⟨u, hu, h⟩
      fin_cases j
      exacts [h2.2.1, absurd rfl hj, h2.2.2.1])
    obtain ⟨w, hw, he⟩ := hmon.eq_mul_of_halfLine hα hasDerivAt_flatCircle hu hu0 hr4 (c := r / 4)
      hr4 (flatCircle_mem_ball hr (hn 1)) (fun t => by simp [flatCircle, flatDisc, mul_comm])
      (fun t => by simp [flatCircle, flatDisc]) (fun t => by simp [flatCircle, flatDisc, mul_comm])
    rw [he] at h1
    rw [← one_mul (k (-1)), ← mul_star_of_norm_eq_one (hmon.norm_eq_one 1), mul_assoc,
      eq_neg_one_of_mul_mul_star hw h1, mul_neg_one]

/-- **The monodromy of a singular model near the arc.**  In suitable coordinates the monodromy of
the connection round the arc is `-1`. -/
theorem exists_isLineMonodromy_arc (hA : IsSingularModel Γ A) : ∃ ε > 0,
    ∀ {P Φ O r}, IsPatch P Φ O r → 0 < r → IsArcPatch Γ P r →
      (∀ v ∈ ball 0 r, P v ∈ thickening ε Γ.singularSet) →
      IsConnectionOn (pullForm A P) (ball 0 r \ corner False) ∧
      ∃ g₀ g k, IsLineMonodromy (pullForm A P) False r g₀ g k ∧ k 1 = -1 := by
  obtain ⟨hs, hre, ε, hε, hflat, hδ⟩ := hA
  refine ⟨ε, hε, fun {P Φ O r} hP hr hΓ hth => ?_⟩
  have hS := fun v (hv : v ∈ ball (0 : EuclideanSpace ℝ (Fin 3)) r) => hΓ.mem_iff hv
  obtain ⟨hα, g₀, g, k, hmon⟩ := hP.exists_monodromy hr isOpen_thickening hth hS hs hre hflat
  have hr4 : 0 < r / 4 := by positivity
  have hn : ‖(0 : EuclideanSpace ℝ (Fin 3))‖ ≤ r / 4 := by simpa using hr4.le
  have hball : (0 : EuclideanSpace ℝ (Fin 3)) ∈ ball 0 r := mem_ball_self hr
  obtain ⟨s, hs, hsv⟩ := (hΓ.arc hball).2 (by simp)
  have hs' := mem_Ioo_of_ne_link hs fun i t h => hΓ.link i t hball (hsv.trans h)
  obtain ⟨u, hu0, hu, -, hC⟩ := hP.exists_solution hr hδ hth hS hα (k := 1) (l := 2) (m := 0)
    (by decide) (by decide) (by decide) hn fun y hy h => hy (by
      simp only [corner, flatDisc, mem_ofPred_eq] at h
      simp [hr.ne'] at h
      ext j
      fin_cases j
      exacts [h.2, h.1])
  have h1 := hC s hs' hsv (by
    filter_upwards [Icc_mem_nhds hs'.1 hs'.2] with u hu v hv h j hj
    have h2 := (hΓ.arc hv).1 ⟨u, hu, h⟩
    fin_cases j
    exacts [absurd rfl hj, h2.1, h2.2])
  obtain ⟨w, hw, he⟩ := hmon.eq_mul_of_line (s := 1) hα hasDerivAt_flatCircle hu hu0 hr4 (c := 0)
    (fun h => h.elim) (flatCircle_mem_ball hr hn) (fun t => by simp [flatCircle, flatDisc])
    (fun t => by simp [flatCircle, flatDisc, mul_comm])
    (fun t => by simp [flatCircle, flatDisc, mul_comm])
  rw [he] at h1
  refine ⟨hα, g₀, g, k, hmon, ?_⟩
  rw [← star_star (k 1), eq_neg_one_of_mul_mul_star hw h1, star_neg, star_one]

end FurtherProofs.InstantonKnot.Model
