/-
The walk rules of a set of diagrams that is regular along a continuous family of parameters, and
the orthogonal and symplectic families on the good parameters.
-/
import Canon.Lemmas.KazhdanWenzl.BCD.Constancy.GoodParameter
import Canon.Lemmas.KazhdanWenzl.BCD.Constancy.WalkFamily
import Canon.Lemmas.KazhdanWenzl.BCD.Families
import Canon.Lemmas.KazhdanWenzl.BCD.WalkDiagram.Rule

/-!
# Families of regular sets of diagrams

* `TubaWenzl.ParamFamily.regularFamily`: the walk rules of a set of diagrams that is regular at
  every point of a family of parameters form a family of walk rules.
* `TubaWenzl.ParamFamily.orth`, `TubaWenzl.ParamFamily.symp`: the parameters of the orthogonal
  and of the symplectic groups on the good parameters.
-/

namespace TubaWenzl

universe w z

namespace ParamFamily

section Regular

variable {k : Type w} [Field k] [TopologicalSpace k] [IsTopologicalRing k] [ContinuousInv₀ k]
  {G : Type z} [TopologicalSpace G] (F : ParamFamily k G)

/-- The number `q - q⁻¹` is continuous. -/
theorem continuous_eta : Continuous fun t => (F.par t).eta :=
  F.continuous_q.sub (F.continuous_q.inv₀ fun t => (F.par t).q.ne_zero)

/-- The eigenvalue of a content is continuous. -/
theorem continuous_content (c : ℤ) : Continuous fun t => (F.par t).content c := by
  induction c using Int.induction_on with
  | zero => exact continuous_const
  | succ c ih =>
    simp only [Param.content_add_one, Param.right]
    exact F.continuous_q.add ((F.continuous_q.pow 2).mul ih)
  | pred c ih =>
    simp only [Param.content_sub_one, Param.below]
    exact (F.continuous_q.inv₀ fun t => (F.par t).q.ne_zero).neg.add
      (((F.continuous_q.pow 2).inv₀ fun t => pow_ne_zero 2 (F.par t).q.ne_zero).mul ih)

/-- The eigenvalue of a step between diagrams is continuous. -/
theorem continuous_stepValue (μ ν : YoungDiagram) :
    Continuous fun t => (F.par t).stepValue μ ν := by
  simp only [Param.stepValue]
  split_ifs
  · exact F.continuous_content _
  · have hr : Continuous fun t => ((F.par t).r : k)⁻¹ :=
      F.continuous_r.inv₀ fun t => (F.par t).r.ne_zero
    simp only [Param.conj]
    exact ((F.continuous_content _).add (hr.mul (F.continuous_d.sub continuous_const))).neg.div₀
      (continuous_const.add (F.continuous_eta.mul (F.continuous_content _)))
      fun t => (F.par t).scale_content_ne_zero _

/-- The walk rules of a set of diagrams that is regular at every point. -/
noncomputable def regularFamily {S : Set YoungDiagram} (hbot : ⊥ ∈ S)
    (h : ∀ t, (F.par t).IsRegular S) (h2 : (2 : k) ≠ 0) : WalkFamily F where
  V := {μ // μ ∈ S}
  nbr := Param.IsRegular.neighbours
  root := ⟨⊥, hbot⟩
  deg a := a.1.card
  rule t := (h t).walkRule h2
  vertex _ := Equiv.refl _
  map_nbr _ _ := Finset.map_refl
  vertex_root _ := rfl
  deg_eq _ _ := rfl
  continuous_val a b _ := F.continuous_stepValue a.1 b.1

end Regular

/-- The quantum integers are continuous on the good parameters. -/
theorem continuous_qInt (n : ℕ) : Continuous fun t : GoodParameter => qInt t.unit n := by
  induction n with
  | zero => exact continuous_const
  | succ n ih =>
    simp only [qInt]
    exact (GoodParameter.continuous_val.pow n).add
      ((GoodParameter.continuous_val.inv₀ fun t => t.unit.ne_zero).mul ih)

/-- A good parameter is `1`, `-1` or not a root of unity. -/
theorem goodParameter_cases (t : GoodParameter) :
    t.unit = 1 ∨ t.unit = -1 ∨ ¬IsOfFinOrder (t.unit : ℂ) :=
  t.2.2.imp Units.ext fun h => h.imp Units.ext id

/-- The parameters of the orthogonal group of `N × N` matrices on the good parameters. -/
noncomputable def orth (N : ℕ) (hN : 3 ≤ N) : ParamFamily ℂ GoodParameter where
  par t := Param.orth N t.unit (one_add_qInt_ne_zero hN (goodParameter_cases t))
  continuous_q := GoodParameter.continuous_val
  continuous_r := by
    simpa only [Param.orth, Units.val_pow_eq_pow_val] using GoodParameter.continuous_val.fun_pow _
  continuous_d := continuous_const.add (continuous_qInt _)

/-- The parameters of the symplectic group of `2N × 2N` matrices on the good parameters. -/
noncomputable def symp (N : ℕ) (hN : 1 ≤ N) : ParamFamily ℂ GoodParameter where
  par t := Param.symp N t.unit (one_sub_qInt_ne_zero hN (goodParameter_cases t))
  continuous_q := GoodParameter.continuous_val
  continuous_r := by
    simpa only [Param.symp, Units.val_neg, Units.val_pow_eq_pow_val] using
      (GoodParameter.continuous_val.fun_pow _).fun_neg
  continuous_d := continuous_const.sub (continuous_qInt _)

end ParamFamily

end TubaWenzl
