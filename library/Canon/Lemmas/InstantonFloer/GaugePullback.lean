/-
Connections over a cobordism of links and their pull-backs under gauge transformations.
-/
import Canon.InstantonFloer.CobordismSign

/-!
# Pull-backs of connections over a cobordism

Elementary facts about connections over a cobordism of links with an arc, their pull-backs under
gauge transformations and their gauge classes.

## Main results

* `Supplements.CobordismGauge.mem_connectionClass_self`: connections lie in their gauge classes.
* `Supplements.CobordismGauge.connectionClass_subset`: gauge classes lie in orbits.
-/

open scoped Quaternion
open SingularInstanton

noncomputable section

namespace Supplements.CobordismGauge

variable {W : ℝ → Set ℍ[ℝ]} {G : Gram4} {R : Set PairPath} {P : PairPath → PairPath → Set PairPath}
  {A A' u : PairPath} {g : ℝ → ℍ[ℝ] → ℍ[ℝ]} {t : ℝ} {x : ℍ[ℝ]}

/-- The pull-back of the connection `A` under the gauge transformation `g`. -/
def gaugePullback (g : ℝ → ℍ[ℝ] → ℍ[ℝ]) (A : PairPath) : PairPath := fun t =>
  (fun x => (g t x)⁻¹ * (A t).1 x * g t x + (g t x)⁻¹ * deriv (fun s => g s x) t,
    fun k x => gaugeTransform (g t) (A t).2 k x)

/-- The gauge class of `A` among the connections of the spaces `P β₁ β₀` with `(β₁, β₀)` in `Z`: the
connections of the orbit of `A` whose difference from `A` decays and lies in the set `R` of
admissible forms. -/
def connectionClass (W : ℝ → Set ℍ[ℝ]) (G : Gram4) (R : Set PairPath)
    (P : PairPath → PairPath → Set PairPath) (Z : Set (PairPath × PairPath)) (A : PairPath) :
    Set PairPath :=
  {A' : PairPath | A' ∈ cobordismGaugeOrbit W A ∧ A' - A ∈ R ∧
    IsDecaying W (formNorm G) (A' - A) ∧
      ∃ p ∈ Z, ∃ q ∈ Z, A ∈ P p.1 p.2 ∧ A' ∈ P q.1 q.2}

/-- A connection agrees with a pull-back on a slice when the formulas of a gauge transformation hold
there. -/
theorem restrict_eq_gaugePullback_iff :
    restrict (W t) (A' t) = restrict (W t) (gaugePullback g A t) ↔ ∀ x ∈ W t,
      (A' t).1 x = (g t x)⁻¹ * (A t).1 x * g t x + (g t x)⁻¹ * deriv (fun s => g s x) t ∧
        ∀ k, (A' t).2 k x = gaugeTransform (g t) (A t).2 k x := by
  refine ⟨fun h x hx => ?_, fun h => Prod.ext (Set.indicator_congr fun x hx => (h x hx).1)
    (funext fun k => Set.indicator_congr fun x hx => (h x hx).2 k)⟩
  have h1 (k : Fin 3) := congrFun (congrFun (congrArg Prod.snd h) k) x
  have h2 := congrFun (congrArg Prod.fst h) x
  simp only [restrict, Set.indicator_of_mem hx] at h1 h2
  exact ⟨h2, h1⟩

/-- Every connection lies in its gauge class. -/
theorem mem_connectionClass_self {Z : Set (PairPath × PairPath)} {p : PairPath × PairPath}
    (hR : (0 : PairPath) ∈ R) (hp : p ∈ Z) (hA : A ∈ P p.1 p.2) :
    A ∈ connectionClass W G R P Z A := by
  have h1 (B : PairPath) : gaugePullback (fun _ _ => 1) B = B := by
    funext t
    refine Prod.ext (funext fun x => ?_) (funext fun k => funext fun x => ?_) <;>
      simp [gaugePullback, gaugeTransform, frameDeriv]
  refine ⟨⟨fun _ _ => 1, contDiffOn_const, by simp, fun t =>
    (restrict_eq_gaugePullback_iff (A' := A) (A := A) (g := fun _ _ => 1)).1 (by rw [h1])⟩,
    ?_, ?_, p, hp, p, hp, hA, hA⟩ <;> rw [sub_self]
  · exact hR
  · exact ⟨1, one_pos, 0, fun t x _ => by simp [formNorm]⟩

/-- **Gauge classes lie in orbits** under all smooth functions with values in the unit
quaternions. -/
theorem connectionClass_subset {Z : Set (PairPath × PairPath)} :
    connectionClass W G R P Z A ⊆
      {A' ∈ cobordismGaugeOrbit W A | ∃ p ∈ Z, A' ∈ P p.1 p.2} :=
  fun _ ⟨h, _, _, _, _, q, hq, _, hA'⟩ => ⟨h, q, hq, hA'⟩

/-- The norm of a form which is cut off outside the slices. -/
theorem formNorm_restrict (hx : x ∈ W t) :
    formNorm G (fun t => restrict (W t) (u t)) t x = formNorm G u t x := by
  simp only [formNorm, restrict, Set.indicator_of_mem hx]

/-- Two decaying sections have a common bound. -/
theorem exists_forall_le_exp {N : PairPath → ℝ → ℍ[ℝ] → ℝ} {v w : PairPath}
    (hv : IsDecaying W N v) (hw : IsDecaying W N w) : ∃ δ > 0, ∃ C : ℝ, ∀ t, ∀ x ∈ W t,
      N v t x ≤ C * Real.exp (-δ * |t|) ∧ N w t x ≤ C * Real.exp (-δ * |t|) := by
  obtain ⟨δ, hδ, C, hC⟩ := hv
  obtain ⟨δ', hδ', C', hC'⟩ := hw
  have key {ε K : ℝ} (hε : min δ δ' ≤ ε) (hK : K ≤ max |C| |C'|) (t : ℝ) :
      K * Real.exp (-ε * |t|) ≤ max |C| |C'| * Real.exp (-min δ δ' * |t|) := by
    refine mul_le_mul hK (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le
      ((abs_nonneg C).trans (le_max_left _ _))
    nlinarith [abs_nonneg t]
  exact ⟨min δ δ', lt_min hδ hδ', max |C| |C'|, fun t x hx =>
    ⟨(hC t x hx).trans (key (min_le_left _ _) ((le_abs_self C).trans (le_max_left _ _)) t),
      (hC' t x hx).trans (key (min_le_right _ _) ((le_abs_self C').trans (le_max_right _ _)) t)⟩⟩

end Supplements.CobordismGauge
