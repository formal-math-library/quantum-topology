/-
Real K-theory of the circle.
-/
import Canon.Lemmas.FurtherNotions.FredholmPaths.Parity
import Canon.Lemmas.FurtherNotions.FredholmPaths.PointClasses
import Mathlib.AlgebraicTopology.FundamentalGroupoid.InducedMaps
import Mathlib.Topology.Instances.AddCircle.Real

/-!
# Real K-theory of the circle

The path of a reflection, closed by a path of invertible operators, is a loop of Fredholm operators
that no homotopy makes constant.  So `KO⁰` of the circle has a class that differs from zero although
it is zero at every point: the vectors that the operators of the loop carry into a large subspace of
finite dimension form a bundle that is not orientable.

## Main results

* `FurtherNotions.not_homotopic_of_isUnit`: the path of a reflection is not homotopic to a path of
  invertible operators with the same ends.
* `FurtherNotions.exists_ne_koClasses_circle`: two classes of the circle that agree at its points.
-/

open Topology Set KTheory unitInterval
open ContinuousLinearMap (IsFredholm)
open scoped InnerProductSpace

noncomputable section

namespace FurtherNotions

/-- A map homotopic to a constant one carries loops to loops that are homotopic to constant ones
relative to the ends. -/
theorem homotopic_refl_of_homotopic_const {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {f : C(X, Y)} {y : Y} (h : f.Homotopic (.const X y)) {x : X} {p : Path x x} {a : Y}
    {c : Path a a} (hc : ∀ t, f (p t) = c t) : c.Homotopic (.refl a) := by
  obtain rfl : f x = a := by simpa using hc 0
  obtain rfl : p.map f.continuous = c := Path.ext (funext hc)
  obtain ⟨H⟩ := h
  have h := Path.Homotopic.Quotient.eq.2 (Path.Homotopic.map_trans_evalAt H p)
  have hp : Path.Homotopic.Quotient.mk (p.map (map_continuous (ContinuousMap.const X y))) =
      .refl (ContinuousMap.const X y x) := rfl
  rw [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_trans, hp] at h
  rw [← Path.Homotopic.Quotient.eq]
  have h' := congrArg (·.trans (Path.Homotopic.Quotient.mk (H.evalAt x)).symm) h
  simpa [Path.Homotopic.Quotient.trans_assoc] using h'

/-- The path of a reflection is not homotopic, relative to its ends, to a path of invertible
operators. -/
theorem not_homotopic_of_isUnit {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {u v : {u : H →L[ℝ] H // IsFredholm u}} {ρ γ : Path u v}
    (h : ρ.Homotopic γ) (hγ : ∀ t, IsUnit (γ t).1) {e : H} (he : ‖e‖ = 1)
    (hρ : ∀ t x, (ρ t).1 x = x + ((2 * t - 2) * ⟪e, x⟫_ℝ) • e) : False := by
  let P (g : C(I, {u : H →L[ℝ] H // IsFredholm u})) : Prop := IsUnit (g 0).1 ∧ IsUnit (g 1).1
  have hu : IsUnit u.1 := by simpa using hγ 0
  have hv : IsUnit v.1 := by simpa using hγ 1
  have h₁ : ρ.toContinuousMap.HomotopicWith γ.toContinuousMap P := by
    obtain ⟨K⟩ := h
    refine ⟨K.toHomotopy, fun s ↦ ⟨?_, ?_⟩⟩
    · change IsUnit (K (s, 0)).1
      rwa [K.source]
    · change IsUnit (K (s, 1)).1
      rwa [K.target]
  have h₂ : γ.toContinuousMap.HomotopicWith (.const I v) P :=
    ⟨{  toFun := fun z ↦ γ (z.1 ⊔ z.2)
        map_zero_left := fun t ↦ congrArg γ (sup_of_le_right nonneg')
        map_one_left := fun t ↦ (congrArg γ (sup_of_le_left le_one')).trans γ.target
        prop' := fun s ↦ ⟨hγ _, hγ _⟩ }⟩
  obtain ⟨K⟩ := h₁.trans h₂
  refine not_reflection_homotopic (f := fun z ↦ (K z).1) (by fun_prop) (fun z ↦ (K z).2)
    (fun s ↦ (K.prop s).1) (fun s ↦ (K.prop s).2) he (fun t x ↦ ?_) fun t ↦ ?_
  · exact congr(($(K.apply_zero t)).1 x).trans (hρ t x)
  · refine (congrArg Subtype.val (K.apply_one t)).trans (ContinuousLinearMap.ext fun x ↦ ?_)
    simpa using hρ 1 x

/-- **`KO⁰` of the circle has two different classes that agree at all points**, one of a constant
family and one of a loop through a reflection. -/
theorem exists_ne_koClasses_circle : ∃ a b : KOClasses 0 UnitAddCircle, a ≠ b ∧
    ∀ g : C(PUnit.{1}, UnitAddCircle), a.pullback g = b.pullback g := by
  have he : ‖(lp.single 2 0 1 : RealHilbert)‖ = 1 := by simp
  obtain ⟨r, hr, hrf, hru⟩ := exists_stretch he
  have hr1 : r 1 = 1 := ContinuousLinearMap.ext fun x ↦ by simp [hr]
  -- the path of the reflection, and a path of invertible operators with the same ends
  let r' (t : ℝ) : {u : RealHilbert →L[ℝ] RealHilbert // IsFredholm u} := ⟨r t, hrf t⟩
  let ρ : Path (r' (-1)) (r' 1) := ⟨⟨fun t ↦ r' (2 * t - 1), by fun_prop⟩, by simp, by norm_num⟩
  obtain ⟨γ, hγ⟩ : ∃ γ : Path (r' (-1)) (r' 1), ∀ t, IsUnit (γ t).1 := by
    obtain ⟨γ, hγ⟩ := joinedIn_isUnit_one .id not_finiteDimensional_realHilbert
      (hru (-1) (by simp))
    exact ⟨⟨⟨fun t ↦ ⟨γ t, isFredholm_of_isUnit (hγ t)⟩, by fun_prop⟩, by simp [r'],
      by simp [r', hr1]⟩, hγ⟩
  -- the loop they form, as a map of the circle
  let c := γ.symm.trans ρ
  let f : C(UnitAddCircle, {u : RealHilbert →L[ℝ] RealHilbert // IsFredholm u}) :=
    ⟨AddCircle.liftIco 1 0 c.extend, AddCircle.liftIco_zero_continuous (by simp)
      c.continuous_extend.continuousOn⟩
  let p : Path (0 : UnitAddCircle) 0 :=
    ⟨⟨fun t ↦ ((t : ℝ) : UnitAddCircle), by fun_prop⟩, by simp, AddCircle.coe_period 1⟩
  have hfp (t : I) : f (p t) = c t := by
    have hf {t : I} (ht : (t : ℝ) < 1) : f (p t) = c t :=
      (AddCircle.liftIco_zero_coe_apply ⟨t.2.1, ht⟩).trans (c.extend_apply t.2)
    rcases t.2.2.lt_or_eq with ht | ht
    · exact hf ht
    · obtain rfl : t = 1 := Subtype.ext ht
      rw [p.target, ← p.source, hf one_pos, c.source, c.target]
  have hn (z : Metric.closedBall (0 : EuclideanSpace ℝ (Fin (koShift 0))) 1) :
      ‖(z : EuclideanSpace ℝ (Fin (koShift 0)))‖ ≠ 1 := by
    rw [show (z : EuclideanSpace ℝ (Fin (koShift 0))) = 0 from
      Subsingleton.elim (α := EuclideanSpace ℝ (Fin 0)) _ _]
    simp
  let F (g : C(UnitAddCircle, {u : RealHilbert →L[ℝ] RealHilbert // IsFredholm u})) :
      FredholmFamily (koShift 0) UnitAddCircle :=
    ⟨⟨fun z ↦ (g z.1).1, by fun_prop⟩, fun z ↦ (g z.1).2, fun z h ↦ (hn _ h).elim⟩
  refine ⟨Quot.mk _ (F f), Quot.mk _ (F (.const _ (r' 1))), fun h ↦ ?_, fun g ↦ ?_⟩
  · obtain ⟨K⟩ := homotopicWith_of_quot_eq h
    have hf : f.Homotopic (.const _ (r' 1)) :=
      ⟨{  toFun := fun z ↦ ⟨K (z.1, (z.2, ⟨0, by simp⟩)), (K.prop _ _).1⟩
          map_zero_left := fun x ↦ Subtype.ext (K.apply_zero _)
          map_one_left := fun x ↦ Subtype.ext (K.apply_one _) }⟩
    have hc := homotopic_refl_of_homotopic_const hf hfp
    refine not_homotopic_of_isUnit (ρ := ρ) (γ := γ) ?_ hγ he fun t x ↦ ?_
    · rw [← Path.Homotopic.Quotient.eq] at hc ⊢
      have := congrArg (Path.Homotopic.Quotient.mk γ).trans hc
      simpa [c, ← Path.Homotopic.Quotient.trans_assoc] using this
    · refine (hr _ x).trans ?_
      congr 3
      ring
  · obtain ⟨e, he⟩ := exists_koClasses_equiv_int.{0}
    let z : PUnit.{1} × Metric.closedBall (0 : EuclideanSpace ℝ (Fin (koShift 0))) 1 :=
      (PUnit.unit, ⟨0, by simp⟩)
    refine e.injective ((he ((F f).pullback g) z).trans
      (Eq.trans ?_ (he ((F _).pullback g) z).symm))
    have hf0 : f 0 = r' 1 := by simpa using hfp 0
    refine (FloerAnalysis.isFredholm_index_eq_of_preconnected (u := fun x ↦ (f x).1) (by fun_prop)
      (fun x ↦ ⟨(f x).2.finite_ker, (f x).2.isClosed_range⟩) (f 0).2 (g z.1)).2.trans ?_
    rw [hf0]
    rfl

end FurtherNotions
