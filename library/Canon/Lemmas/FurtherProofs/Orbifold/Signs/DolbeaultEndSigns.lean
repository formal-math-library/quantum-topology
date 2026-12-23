/-
The signs of trajectories over an orbifold by the operators which are moved to `∂̄ + ∂̄*`.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.ComparedTransport
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.SwitchedFamilies

/-!
# The signs of trajectories by `∂̄ + ∂̄*`

The sign of a trajectory over a closed three-orbifold compares framings along a homotopy from the
linearised equation to its complex linear part.  The homotopy to `∂̄ + ∂̄*` gives the same sign.

## Main definition

* `FurtherProofs.Orbifold.SlowOperators.HaveOneEndSign`: framings for the two complex linear ends
  of a critical connection which have the same coherent signs.

## Main results

* `FurtherProofs.Orbifold.SliceDatum.UnitForm.IsSmooth.isComplexTerm_dolbeaultTerm`: the operators
  end in complex linear ones.
* `FurtherProofs.Orbifold.SlowOperators.IsFamily.isTrajectorySign_iff`: **the signs agree.**
-/

open scoped BoundedContinuousFunction Manifold Quaternion
open Module
open FarTopology.Excision (IsPositiveFraming)
open FarTopology.Excision.TwistedFloerData (slideTime)
open SingularInstanton (Border)

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.Orbifold

open InstantonKnot (diagonal diagonal_apply switchTime)

/-- The difference of an operator which commutes with `J` and of another one. -/
private theorem sub_comm_of_comm {S : Type*} [AddCommGroup S] [Module ℝ S] {Φ : Type*}
    [FunLike Φ S S] [AddMonoidHomClass Φ S S] {J : Φ} {G H : End ℝ S}
    (h : ∀ u, G (J u) = J (G u)) (u : S) :
    (-H) (J u) - (G - H) (J u) = J ((-H) u - (G - H) u) := by
  simp only [LinearMap.neg_apply, LinearMap.sub_apply, map_neg, map_sub, h]
  abel

private theorem complexHomotopy_comm {S : Type*} [AddCommGroup S] [Module ℝ S] {J D : End ℝ S}
    (hJ : ∀ u, J (J u) = -u) (u : S) :
    complexHomotopy J D 1 (J u) = J (complexHomotopy J D 1 u) := by
  simp only [complexHomotopy, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.comp_apply,
    map_sub, map_neg, map_smul, hJ]
  module

private theorem smul_add_smul_comm {S : Type*} [AddCommGroup S] [Module ℝ S] {J : S → S}
    {D G : End ℝ S} {r : ℝ} (hr : r = 1) (h : ∀ u, G (J u) = J (G u)) (u : S) :
    ((1 - r) • D + r • G) (J u) = J (((1 - r) • D + r • G) u) := by
  simp [hr, h]

/-- Terms which are moved by a switch from one path at late, early and finite times. -/
private theorem switch_eq {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {K K' : C(EReal × EReal, Z)} {f g g' : EReal → Z}
    (h : ∀ p q, K (p, q) = (1 - switchTime p) • f q + switchTime p • g q)
    (h' : ∀ p q, K' (p, q) = (1 - switchTime p) • f q + switchTime p • g' q) (q : EReal) :
    K' (⊤, q) = K (⊤, q) ∧ ((∀ t : ℝ, (t : EReal) + q = q) → K (⊤, q) = f q ∧ K (⊥, q) = g q ∧
      K' (⊥, q) = g' q ∧ (∀ t, diagonal K 0 q t = (1 - switchTime t) • f q + switchTime t • g q) ∧
        ∀ t, diagonal K' 0 q t = (1 - switchTime t) • f q + switchTime t • g' q) := by
  simp only [diagonal_apply, add_zero, h, h', show switchTime ⊤ = 0 from rfl,
    show switchTime ⊥ = 1 from rfl, sub_zero, sub_self, one_smul, zero_smul, zero_add, true_and]
  exact fun hq => ⟨fun t => by rw [hq], fun t => by rw [hq]⟩

variable {N : SliceDatum (𝓡 3)} {v : N.UnitForm} {hv : v.IsSmooth}
  {Y Z : N.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} {a : ℝ → N.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}

private theorem isComplexTerm_trajectoryTerm (h : N.term.IsTrajectory Y Z a) (q : EReal) :
    hv.IsComplexTerm (hv.trajectoryTerm h ⊥ q) :=
  sub_comm_of_comm (complexHomotopy_comm hv.sections_sections)

/-- The operators along a trajectory which are moved to `∂̄ + ∂̄*` end in complex linear ones. -/
theorem SliceDatum.UnitForm.IsSmooth.isComplexTerm_dolbeaultTerm (h : N.term.IsTrajectory Y Z a)
    (q : EReal) : hv.IsComplexTerm (hv.dolbeaultTerm h ⊥ q) :=
  sub_comm_of_comm (smul_add_smul_comm rfl (hv.dolbeaultHessian_comm _))

namespace SlowOperators

variable {X : Type*} [AddCommGroup X] [Module ℝ X] {𝒮 : SlowOperators hv X}

variable (𝒮) in
/-- The framings `b` and `f` of the operators of a connection which end in the complex linear part
and in `∂̄ + ∂̄*` have the same coherent signs after small weights. -/
def HaveOneEndSign (hY : N.bundle.IsConnection Y) (b f : Border X X) : Prop :=
  ∀ c : ℝ →ᵇ N.ZeroTerm, (∀ t, c t = (1 - switchTime t) • N.term.limitTerm hY +
      switchTime t • v.dolbeaultPart ((0 : SliceTerm N.bundle).limitTerm hY)) →
    𝒮.HaveOneSign (v.switch (N.term.limitTerm hY)) c (N.term.limitTerm hY)
      (v.complexPart (N.term.limitTerm hY))
      (v.dolbeaultPart ((0 : SliceTerm N.bundle).limitTerm hY)) b f

variable {h : N.term.IsTrajectory Y Z a}
  {k : EReal → EReal → End ℝ (SmoothSection N.bundle.imaginaryPairs)}
  {K₁ K₂ : C(EReal × EReal, N.ZeroTerm)} {D : EReal → EReal → X → X} {O : ℝ → ℝ → X → X}
  {b b' f f' : Border X X}

private theorem haveOneSign_of_eq {c₀ c c' : ℝ →ᵇ N.ZeroTerm} {β₀ κ₀ κ₀' β κ κ' : N.ZeroTerm}
    (hc : c = c₀) (hβ : β = β₀) (hκ : κ = κ₀) (hκ' : κ' = κ₀')
    (h : 𝒮.HaveOneSign c₀ c' β₀ κ₀ κ₀' b f) : 𝒮.HaveOneSign c c' β κ κ' b f := by
  subst hc hβ hκ hκ'
  exact h

/-- The two families at late times and the framings at the ends of a trajectory. -/
private theorem eq_and_haveOneSign (hK₁ : hv.IsTrajectoryTerm h K₁)
    (hK₂ : 𝒮.IsFamily (hv.dolbeaultTerm h) k K₂ D) (q : EReal) :
    K₂ (⊤, q) = K₁ (⊤, q) ∧ ((∀ t : ℝ, (t : EReal) + q = q) → ∀ {b f : Border X X},
      𝒮.HaveOneEndSign (h.isConnection_withEnds q) b f → 𝒮.HaveOneSign (diagonal K₁ 0 q)
        (diagonal K₂ 0 q) (K₁ (⊤, q)) (K₁ (⊥, q)) (K₂ (⊥, q)) b f) := by
  refine (switch_eq hK₁.apply_eq (SliceDatum.UnitForm.IsSmooth.dolbeaultTerm_eq
    hK₂.isSlidingTerm) q).imp_right fun h1 hq _ _ h' => ?_
  obtain ⟨e1, e2, e3, e4, e5⟩ := h1 hq
  exact haveOneSign_of_eq (BoundedContinuousFunction.ext e4) e1 e2 e3 (h' _ e5)

/-- The operators along a trajectory after a change of time. -/
private theorem pathOperator_shift (T r : ℝ) (u : X) :
    𝒮.pathOperator Y Z a (2 * T * (1 - r) : ℝ) (2 * T * r : ℝ) (𝒮.shift (-T) u) =
      𝒮.shift (-T) (𝒮.operator (fun t => a (slideTime T r t))
        (fun t => Real.smoothTransition (-slideTime (-T) r t)) u) := by
  rw [pathOperator, 𝒮.operator_shift]
  simp only [← EReal.coe_add]
  refine congrArg (𝒮.shift (-T)) (congrFun (congrArg₂ 𝒮.operator (funext fun t => ?_)
    (funext fun t => ?_)) u)
  · exact congrArg a (by rw [slideTime]; ring)
  · exact congrArg (fun t => Real.smoothTransition (-t)) (by rw [slideTime]; ring)

private theorem pathOperator_top : 𝒮.pathOperator Y Z a ⊤ 0 = 𝒮.operator a fun _ => 0 := by
  simp only [pathOperator, EReal.coe_add_top, add_zero]
  rfl

private theorem pathOperator_bot : 𝒮.pathOperator Y Z a ⊥ 0 = 𝒮.operator a fun _ => 1 := by
  simp only [pathOperator, EReal.add_bot, add_zero]
  rfl

/-- **The sign of a trajectory** by the homotopy to `∂̄ + ∂̄*`. -/
theorem IsFamily.isTrajectorySign_iff (h₂ : 𝒮.IsFamily (hv.dolbeaultTerm h) k K₂ D)
    (hO : ∀ T r u, D (2 * T * (1 - r) : ℝ) (2 * T * r : ℝ) (𝒮.shift (-T) u) =
      𝒮.shift (-T) (O T r u))
    (hb : ∀ i, (fun u => b.Q u i) ∈ 𝒮.forms) (hb' : ∀ i, (fun u => b'.Q u i) ∈ 𝒮.forms)
    (hf : ∀ i, (fun u => f.Q u i) ∈ 𝒮.forms) (hf' : ∀ i, (fun u => f'.Q u i) ∈ 𝒮.forms)
    {hY : N.bundle.IsConnection Y} {hZ : N.bundle.IsConnection Z} (h1 : 𝒮.HaveOneEndSign hY b f)
    (h2 : 𝒮.HaveOneEndSign hZ b' f') {w : X} {τ : ℤ} :
    𝒮.IsTrajectorySign a w b b' τ ↔ ∃ e c : Border X X,
      IsPositiveFraming e (𝒮.operator a fun _ => 0) 𝒮.space 𝒮.forms w ∧
        c.IsComplexFraming (D ⊥ 0) 𝒮.product 𝒮.product 𝒮.space 𝒮.space 𝒮.forms ∧
          𝒮.Slides O e f c f' τ := by
  obtain ⟨K₁, hK₁⟩ := hv.exists_isTrajectoryTerm h
  have h₁ := isFamily_pathOperator 𝒮 hK₁
  have hK := eq_and_haveOneSign hK₁ h₂
  have h1 := (hK ⊥).2 (fun _ => EReal.add_bot _) h1
  have h2 := (hK ⊤).2 EReal.coe_add_top h2
  have key {e c₁ c₂ : Border X X}
      (he : IsPositiveFraming e (𝒮.operator a fun _ => 0) 𝒮.space 𝒮.forms w) hc₁ hc₂ :=
    h₁.slides_iff h₂ (pathOperator_shift (𝒮 := 𝒮)) hO (isComplexTerm_trajectoryTerm _)
      (hv.isComplexTerm_dolbeaultTerm h) (fun q => (hK q).1) (e := e) (c₁ := c₁) (c₂ := c₂)
      (pathOperator_top (𝒮 := 𝒮) ▸ he.2.2.1) (he.1 ▸ .zero) hc₁ hc₂ hb hb' hf hf' h1 h2 τ
  obtain ⟨c₁, hc₁⟩ := h₁.exists_isComplexFraming (p := ⊥) (q := 0) fun t => by
    rw [EReal.add_bot]
    exact isComplexTerm_trajectoryTerm _ _
  obtain ⟨c₂, hc₂⟩ := h₂.exists_isComplexFraming (p := ⊥) (q := 0) fun t => by
    rw [EReal.add_bot]
    exact hv.isComplexTerm_dolbeaultTerm _ _
  refine exists_congr fun e => ⟨fun ⟨c, he, hc, hT⟩ => ⟨c₂, he, hc₂, ?_⟩,
    fun ⟨c, he, hc, hT⟩ => ⟨c₁, he, pathOperator_bot (𝒮 := 𝒮) ▸ hc₁, ?_⟩⟩
  · exact (key he (pathOperator_bot (𝒮 := 𝒮) ▸ hc) hc₂).1 hT
  · exact (key he hc₁ hc).2 hT

end SlowOperators

end FurtherProofs.Orbifold
