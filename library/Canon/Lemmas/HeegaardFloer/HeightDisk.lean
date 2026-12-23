/-
Whitney disks that depend on the height alone, and two loops that do not commute.
-/
import Canon.HeegaardFloer.Holomorphic.WhitneyDisk
import Canon.Lemmas.FundamentalGroup.Heisenberg

/-!
# Disks read off a loop through the height

A loop composed with a map of the closed disk to the unit interval that sends `-i` to `0` and `i`
to `1` is a Whitney disk between the whole space and itself.  Up to homotopy it depends on the
loop alone, and the segment from `-i` to `i` gives back the homotopy class of the loop.

## Main results

* `HeegaardFloer.HeightDisk.homotopicWith_comp`: two such reparametrisations give homotopic disks.
* `HeegaardFloer.HeightDisk.homotopic_of_homotopicWith_comp`: homotopic disks come from homotopic
  loops.
* `HeisenbergNilmanifold.exists_not_homotopic_trans_comm`: two loops that do not commute.
-/

open Complex Metric Set

open scoped unitInterval

namespace HeegaardFloer

namespace HeightDisk

variable {X : Type*} [TopologicalSpace X] {x : X}

/-- A loop read through a map of the disk to the interval that sends `-i` to `0` and `i` to `1`
is a Whitney disk. -/
theorem isWhitneyDisk_comp (γ : Path x x) {f : C(closedBall (0 : ℂ) 1, I)}
    (hf : ∀ p : closedBall (0 : ℂ) 1,
      ((p : ℂ) = -Complex.I → f p = 0) ∧ ((p : ℂ) = Complex.I → f p = 1)) :
    IsWhitneyDisk (univ : Set X) univ x x (γ.toContinuousMap.comp f) :=
  ⟨fun p hp => (congrArg γ ((hf p).1 hp)).trans γ.source,
    fun p hp => (congrArg γ ((hf p).2 hp)).trans γ.target,
    fun _ _ _ => mem_univ _, fun _ _ _ => mem_univ _⟩

/-- The disk read off a loop does not depend on the map to the interval, up to homotopy. -/
theorem homotopicWith_comp (γ : Path x x) {f g : C(closedBall (0 : ℂ) 1, I)}
    (hf : ∀ p : closedBall (0 : ℂ) 1,
      ((p : ℂ) = -Complex.I → f p = 0) ∧ ((p : ℂ) = Complex.I → f p = 1))
    (hg : ∀ p : closedBall (0 : ℂ) 1,
      ((p : ℂ) = -Complex.I → g p = 0) ∧ ((p : ℂ) = Complex.I → g p = 1)) :
    ContinuousMap.HomotopicWith (γ.toContinuousMap.comp f) (γ.toContinuousMap.comp g)
      (IsWhitneyDisk (univ : Set X) univ x x) := by
  let K : C(I × closedBall (0 : ℂ) 1, I) :=
    ⟨fun q => projIcc (0 : ℝ) 1 zero_le_one
        ((1 - (q.1 : ℝ)) * (f q.2 : ℝ) + (q.1 : ℝ) * (g q.2 : ℝ)), by fun_prop⟩
  exact ⟨{
    toFun := fun q => γ (K q)
    continuous_toFun := γ.continuous.comp K.continuous
    map_zero_left := fun p => by simp [K]
    map_one_left := fun p => by simp [K]
    prop' := fun r => isWhitneyDisk_comp γ (f := ⟨fun p => K (r, p), by fun_prop⟩) fun p =>
      ⟨fun hp => by simp [K, (hf p).1 hp, (hg p).1 hp],
        fun hp => by simp [K, (hf p).2 hp, (hg p).2 hp]⟩ }⟩

/-- When the disks read off two loops are homotopic through Whitney disks, so are the loops. -/
theorem homotopic_of_homotopicWith_comp {γ δ : Path x x} {h : C(closedBall (0 : ℂ) 1, I)}
    (hh : ∀ p : closedBall (0 : ℂ) 1, (h p : ℝ) = (1 + (p : ℂ).im) / 2)
    (H : ContinuousMap.HomotopicWith (γ.toContinuousMap.comp h) (δ.toContinuousMap.comp h)
      (IsWhitneyDisk (univ : Set X) univ x x)) : γ.Homotopic δ := by
  obtain ⟨F⟩ := H
  let e : C(I, closedBall (0 : ℂ) 1) :=
    ⟨fun t => ⟨((2 * (t : ℝ) - 1 : ℝ) : ℂ) * Complex.I, by
      rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
        Real.norm_eq_abs, abs_le]
      constructor <;> linarith [t.2.1, t.2.2]⟩, by fun_prop⟩
  have he : ∀ t, h (e t) = t := fun t => Subtype.ext (by rw [hh]; simp [e])
  exact ⟨{
    toFun := fun q => F (q.1, e q.2)
    continuous_toFun := F.continuous.comp (continuous_fst.prodMk (e.continuous.comp continuous_snd))
    map_zero_left := fun t => (F.apply_zero _).trans (by simp [he])
    map_one_left := fun t => (F.apply_one _).trans (by simp [he])
    prop' := fun r t ht => by
      rcases ht with rfl | rfl
      · exact ((F.prop r).1 _ (by simp [e])).trans γ.source.symm
      · exact ((F.prop r).2.1 _ (by simp [e]; norm_num)).trans γ.target.symm }⟩

end HeightDisk

end HeegaardFloer

namespace HeisenbergNilmanifold

/-- The Heisenberg nilmanifold has two loops at the base point that do not commute up to
homotopy: they lift to paths ending at `(1, 0, 0)` and at `(0, 1, 0)`. -/
theorem exists_not_homotopic_trans_comm :
    ∃ γ δ : Path base base, ¬ (γ.trans δ).Homotopic (δ.trans γ) := by
  let δ : Path base base :=
    { toFun := fun t => proj (0, (t : ℝ), 0)
      continuous_toFun := continuous_proj.comp (by fun_prop)
      source' := rfl
      target' := by
        change proj (0, ((1 : I) : ℝ), 0) = proj 0
        rw [← proj_smul ⟨0, 1, 0⟩ 0, HeisenbergInt.smul_def]
        simp }
  have hδ : fundamentalGroupEquiv (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk δ)) =
      MulOpposite.op ⟨0, 1, 0⟩ := by
    rw [fundamentalGroupEquiv_eq_op_iff]
    have h : (⟨fun t : I => ((0 : ℝ), (t : ℝ), (0 : ℝ)), by fun_prop⟩ : C(I, ℝ × ℝ × ℝ)) =
        isQuotientCoveringMap_proj.isCoveringMap.liftPath δ 0 δ.source :=
      (isQuotientCoveringMap_proj.isCoveringMap.eq_liftPath_iff' _).2
        ⟨rfl, by
          show ((0 : ℝ), (((0 : I) : ℝ)), (0 : ℝ)) = 0
          simp⟩
    rw [← h, HeisenbergInt.smul_def]
    simp
  refine ⟨circleLoop.map continuous_subtype_val, δ, fun H => ?_⟩
  let a : FundamentalGroup HeisenbergNilmanifold base := FundamentalGroup.fromPath
    (Path.Homotopic.Quotient.mk (circleLoop.map continuous_subtype_val))
  let b : FundamentalGroup HeisenbergNilmanifold base :=
    FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk δ)
  have ha : fundamentalGroupEquiv a = MulOpposite.op ⟨1, 0, 0⟩ := fundamentalGroupEquiv_circleLoop
  have hb : fundamentalGroupEquiv b = MulOpposite.op ⟨0, 1, 0⟩ := hδ
  have h' := congrArg FundamentalGroup.fromPath (Path.Homotopic.Quotient.eq.2 H)
  simp only [Path.Homotopic.Quotient.mk_trans] at h'
  have e : a * b = b * a := by
    first
      | exact h'
      | exact h'.symm
  have e' := congrArg fundamentalGroupEquiv e
  rw [map_mul, map_mul, ha, hb] at e'
  have := congrArg (fun g => (MulOpposite.unop g).c) e'
  simp [HeisenbergInt.mul_c] at this

end HeisenbergNilmanifold
