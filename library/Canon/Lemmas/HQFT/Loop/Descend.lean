/-
Loops and homotopies of loops descend to the circle `ℝ/ℤ` and to the annulus `ℝ/ℤ × [0, 1]`.
-/
import Canon.Lemmas.HQFT.Loop.StdParam

/-!
# Descent of loops and of their homotopies to the circle

A loop at `x` takes one value at the two ends of `[0, 1]`, so it is the loop of a map of the
circle `ℝ/ℤ`; a homotopy of loops is constant on the two ends of `[0, 1]`, so it is a map of the
annulus `ℝ/ℤ × [0, 1]`.

## Main statements

* `HQFT.Model.exists_stdLoop_eq`: every loop at `x` is the loop of a map of the circle that
  sends `0` to `x`.
* `HQFT.Model.exists_annMap_of_homotopic`: a homotopy between the loops of two maps of the
  circle descends to a map of the annulus, constant on the segment over the base point.
-/

open Set

namespace HQFT.Model

open Canon.Models.Annulus

universe v

variable {X : Type v} [TopologicalSpace X] {x : X}

/-- Every loop at `x` is the loop of a map of the circle `ℝ/ℤ` that sends `0` to `x`. -/
theorem exists_stdLoop_eq (γ : Path x x) :
    ∃ (g : C(Circ, X)) (hg : g 0 = x), stdLoop g hg = γ := by
  have hends : γ.extend 0 = γ.extend (0 + 1) := by
    rw [zero_add, γ.extend_zero, γ.extend_one]
  let g : C(Circ, X) :=
    ⟨AddCircle.liftIco 1 0 γ.extend,
      AddCircle.liftIco_continuous hends γ.continuous_extend.continuousOn⟩
  have hcoe : ∀ r : ℝ, r ∈ Ico (0 : ℝ) 1 → g (r : Circ) = γ.extend r := fun r hr =>
    AddCircle.liftIco_zero_coe_apply (f := γ.extend) hr
  have hg : g 0 = x := by
    rw [← coe_zero_circ, hcoe 0 ⟨le_rfl, one_pos⟩, γ.extend_zero]
  refine ⟨g, hg, Path.ext (funext fun s => ?_)⟩
  rw [stdLoop_apply]
  rcases s.2.2.lt_or_eq with hlt | heq
  · rw [hcoe s ⟨s.2.1, hlt⟩, γ.extend_apply s.2]
  · have hs : s = 1 := Subtype.ext heq
    rw [hs, Set.Icc.coe_one, AddCircle.coe_period, hg, γ.target]

/-- A homotopy between the loops of two maps of the circle descends to a map of the annulus
`ℝ/ℤ × [0, 1]` that restricts to the two maps on the ends and is constant on the segment over the
base point. -/
theorem exists_annMap_of_homotopic (g₀ g₁ : C(Circ, X)) (hg₀ : g₀ 0 = x) (hg₁ : g₁ 0 = x)
    (h : (stdLoop g₀ hg₀).Homotopic (stdLoop g₁ hg₁)) :
    ∃ F : C(Ann, X), (∀ θ, F (θ, 0) = g₀ θ) ∧ (∀ θ, F (θ, 1) = g₁ θ) ∧ ∀ t, F (0, t) = x := by
  obtain ⟨H⟩ := h
  -- the homotopy with its loop parameter extended to the line, curried in that parameter
  let K : C(ℝ × unitInterval, X) :=
    ⟨fun p => H (p.2, projIcc (0 : ℝ) 1 zero_le_one p.1),
      H.continuous.comp (continuous_snd.prodMk (continuous_projIcc.comp continuous_fst))⟩
  have hK : ∀ (r : ℝ) (t : unitInterval), K.curry r t = H (t, projIcc (0 : ℝ) 1 zero_le_one r) :=
    fun _ _ => rfl
  have hends : K.curry 0 = K.curry (0 + 1) := by
    ext t
    rw [zero_add, hK, hK, projIcc_left, projIcc_right]
    exact (H.source t).trans (H.target t).symm
  have hcont : Continuous (AddCircle.liftIco 1 0 K.curry) :=
    AddCircle.liftIco_continuous hends K.curry.continuous.continuousOn
  have hcoe : ∀ r : ℝ, r ∈ Ico (0 : ℝ) 1 → AddCircle.liftIco 1 0 K.curry (r : Circ) = K.curry r :=
    fun r hr => AddCircle.liftIco_zero_coe_apply hr
  let F : C(Ann, X) :=
    ⟨fun p => AddCircle.liftIco 1 0 K.curry p.1 p.2,
      ContinuousMap.continuous_uncurry_of_continuous ⟨_, hcont⟩⟩
  have hF : ∀ (r : ℝ) (hr : r ∈ Ico (0 : ℝ) 1) (t : unitInterval),
      F ((r : Circ), t) = H (t, ⟨r, hr.1, hr.2.le⟩) := by
    intro r hr t
    show AddCircle.liftIco 1 0 K.curry (r : Circ) t = _
    rw [hcoe r hr, hK, projIcc_of_mem zero_le_one ⟨hr.1, hr.2.le⟩]
  have hL : ∀ θ : Circ, L 0 θ ∈ Ico (0 : ℝ) 1 := fun θ => by simpa using L_mem 0 θ
  refine ⟨F, fun θ => ?_, fun θ => ?_, fun t => ?_⟩
  · rw [← coe_L 0 θ, hF _ (hL θ), H.apply_zero, coe_L]
    exact (stdLoop_apply g₀ hg₀ _).trans (by rw [coe_L])
  · rw [← coe_L 0 θ, hF _ (hL θ), H.apply_one, coe_L]
    exact (stdLoop_apply g₁ hg₁ _).trans (by rw [coe_L])
  · rw [← coe_zero_circ, hF 0 ⟨le_rfl, one_pos⟩]
    exact H.source t

end HQFT.Model
