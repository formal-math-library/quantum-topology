/-
The relator of a surface group on tuples in SU(n) near an irreducible one.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Locus.Adjoint
import Canon.Lemmas.Goldman.Symplectic.ConstantRank
import Canon.Lemmas.QuantumRep.SUnVelocity
import Mathlib.Analysis.Calculus.FDeriv.Star

/-!
# The relator near an irreducible tuple

The variation of a smooth family of tuples in `SU(n)`, written on the right of the value, is a
cocycle on the free group.  Its value at the relator is onto the Lie algebra at an irreducible
tuple, so the tuples near it with the same value at the relator form a submanifold.

## Main results

* `FurtherTheory.Faithful.exists_variation`: the variation is a cocycle.
* `FurtherTheory.Faithful.surjective_relatorMap`: the differential of the relator is onto.
* `FurtherTheory.Faithful.exists_relatorChart`: a chart that straightens the relator.
-/

open Filter Topology Matrix FlatConnection Set
open scoped ContDiff Matrix.Norms.L2Operator commutatorElement

noncomputable section

namespace FurtherTheory.Faithful

variable {g n : ℕ}

/-- The values in `SU(n)` of a homomorphism of the free group on the generators. -/
abbrev Tuple (g n : ℕ) : Type := Fin g × Fin 2 → specialUnitaryGroup (Fin n) ℂ

/-- The relator of the surface group as a product of commutators. -/
theorem mk_surfaceWord (g : ℕ) : FreeGroup.mk (surfaceWord g) =
    Goldman.commutatorPrefix (fun i : Fin g => FreeGroup.of ((i, 0) : Fin g × Fin 2))
      (fun i => FreeGroup.of (i, 1)) g := by
  rw [Goldman.commutatorPrefix_self, List.ofFn_eq_map,
    ← FreeGroup.lift_of_apply (FreeGroup.mk (surfaceWord g)), FreeGroup.lift_mk, surfaceWord]
  induction List.finRange g with
  | nil => rfl
  | cons i l ih => simp [ih, commutatorElement_def, mul_assoc]

section Family

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The value of a word along a family of tuples is as smooth as the family. -/
theorem contDiffAt_lift {k : WithTop ℕ∞} {U : E → Tuple g n} {p : E}
    (hU : ∀ x, ContDiffAt ℝ k (fun q => (U q x).1) p) (w : FreeGroup (Fin g × Fin 2)) :
    ContDiffAt ℝ k (fun q => (FreeGroup.lift (U q) w).1) p := by
  induction w using FreeGroup.induction_on with
  | C1 => simpa using contDiffAt_const
  | of i => simpa using hU i
  | inv_of i h =>
    simp only [map_inv, FreeGroup.lift_apply_of]
    exact (starL' ℝ : Matrix (Fin n) (Fin n) ℂ ≃L[ℝ]
      Matrix (Fin n) (Fin n) ℂ).contDiff.contDiffAt.comp p (hU i)
  | mul v w hv hw =>
    simp only [map_mul, Submonoid.coe_mul]
    exact hv.mul hw

/-- The derivative of a family in `SU(n)` times the inverse lies in the Lie algebra. -/
theorem fderiv_mul_star_mem {W : E → specialUnitaryGroup (Fin n) ℂ} {p : E}
    (hW : DifferentiableAt ℝ (fun q => (W q).1) p) (v : E) :
    fderiv ℝ (fun q => (W q).1) p v * star (W p).1 ∈ suAlgebra n := by
  have hline : HasDerivAt (fun t : ℝ => p + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add p
  have h := hW.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hline (by simp)
  have hent : ∀ i j, HasDerivAt (fun t : ℝ => (W (p + t • v)).1 i j)
      ((fderiv ℝ (fun q => (W q).1) p v) i j) 0 := fun i j =>
    (LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℝ ℂ i j)).hasFDerivAt.comp_hasDerivAt
      (0 : ℝ) h
  have h1 := QuantumRep.SUn.Velocity.velocity_mem (M := fun t : ℝ => (W (p + t • v)).1) hent
    (fun t => su_mul_star _) fun t => (mem_specialUnitaryGroup_iff.1 (W (p + t • v)).2).2
  simp only [zero_smul, add_zero] at h1
  exact h1

/-- **The variation of a family of tuples is a cocycle.** -/
theorem exists_variation {U : E → Tuple g n} {p : E}
    (hU : ∀ x, DifferentiableAt ℝ (fun q => (U q x).1) p) (v : E) :
    ∃ u : FreeGroup (Fin g × Fin 2) → suAlgebra n,
      (∀ w, DifferentiableAt ℝ (fun q => (FreeGroup.lift (U q) w).1) p ∧
        fderiv ℝ (fun q => (FreeGroup.lift (U q) w).1) p v =
          (u w).1 * (FreeGroup.lift (U p) w).1) ∧
      ∀ w w', u (w * w') = u w + suAd n (FreeGroup.lift (U p) w) (u w') := by
  have hd : ∀ w, DifferentiableAt ℝ (fun q => (FreeGroup.lift (U q) w).1) p := fun w => by
    induction w using FreeGroup.induction_on with
    | C1 => simp
    | of i => simpa using hU i
    | inv_of i h =>
      simp only [map_inv, FreeGroup.lift_apply_of]
      exact (starL' ℝ : Matrix (Fin n) (Fin n) ℂ ≃L[ℝ]
        Matrix (Fin n) (Fin n) ℂ).differentiableAt.comp p (hU i)
    | mul v w hv hw =>
      simp only [map_mul, Submonoid.coe_mul]
      exact hv.mul hw
  refine ⟨fun w => ⟨_, fderiv_mul_star_mem (hd w) v⟩, fun w => ⟨hd w, ?_⟩, fun w w' => ?_⟩
  · rw [mul_assoc, su_star_mul, mul_one]
  · refine Subtype.ext ?_
    rw [Submodule.coe_add, coe_suAd]
    have h1 : fderiv ℝ (fun q => (FreeGroup.lift (U q) (w * w')).1) p v =
        (FreeGroup.lift (U p) w).1 * fderiv ℝ (fun q => (FreeGroup.lift (U q) w').1) p v +
          fderiv ℝ (fun q => (FreeGroup.lift (U q) w).1) p v * (FreeGroup.lift (U p) w').1 := by
      simp only [map_mul, Submonoid.coe_mul]
      refine (congrArg (fun L : E →L[ℝ] Matrix (Fin n) (Fin n) ℂ => L v)
        ((hd w).hasFDerivAt.mul' (hd w').hasFDerivAt).fderiv).trans ?_
      simp
    show fderiv ℝ (fun q => (FreeGroup.lift (U q) (w * w')).1) p v *
      star (FreeGroup.lift (U p) (w * w')).1 = _
    rw [h1, map_mul, Submonoid.coe_mul, StarMul.star_mul, add_mul, add_comm]
    congr 1
    · rw [mul_assoc, ← mul_assoc (FreeGroup.lift (U p) w').1, su_mul_star, one_mul]
    · simp only [mul_assoc]

end Family

/-- The differential of the relator at a tuple, on the velocities of the generators. -/
def relatorMap (a : Tuple g n) : (Fin g × Fin 2 → suAlgebra n) →ₗ[ℝ] suAlgebra n :=
  Goldman.relatorDifferential ((suAd n).comp (FreeGroup.lift a))
      (fun i : Fin g => FreeGroup.of ((i, 0) : Fin g × Fin 2)) (fun i => FreeGroup.of (i, 1)) ∘ₗ
    (LinearMap.pi fun i => LinearMap.proj (i, 0)).prod (LinearMap.pi fun i => LinearMap.proj (i, 1))

/-- The value of a cocycle at the relator. -/
theorem relatorMap_apply {a : Tuple g n} {u : FreeGroup (Fin g × Fin 2) → suAlgebra n}
    (hu : ∀ w w', u (w * w') = u w + suAd n (FreeGroup.lift a w) (u w')) :
    relatorMap a (fun x => u (FreeGroup.of x)) = u (FreeGroup.mk (surfaceWord g)) := by
  rw [mk_surfaceWord]
  exact (Goldman.relatorDifferential_apply_cocycle
    (ρ := (suAd n).comp (FreeGroup.lift a)) hu).symm

/-- **The differential of the relator is onto at an irreducible tuple.** -/
theorem surjective_relatorMap {a : Tuple g n}
    (ha : ∀ X : suAlgebra n, (∀ x, suAd n (a x) X = X) → X = 0) :
    Function.Surjective (relatorMap a) := by
  have h1 := Goldman.range_relatorDifferential
    (ρ := (suAd n).comp (FreeGroup.lift a))
    (a := fun i : Fin g => FreeGroup.of ((i, 0) : Fin g × Fin 2)) (b := fun i => FreeGroup.of (i, 1))
    (B := suForm n) (fun w X Y => suForm_suAd _ X Y) suForm_nondegenerate
    fun X Y h => (suForm_comm Y X).trans h
  have h2 : Goldman.fixedSpace ((suAd n).comp (FreeGroup.lift a))
      (fun i : Fin g => FreeGroup.of ((i, 0) : Fin g × Fin 2)) (fun i => FreeGroup.of (i, 1)) = ⊥ := by
    refine (Submodule.eq_bot_iff _).2 fun X hX => ha X fun ⟨i, j⟩ => ?_
    have h := Goldman.mem_fixedSpace.1 hX i
    fin_cases j
    · simpa using h.1
    · simpa using h.2
  rw [h2] at h1
  intro Y
  have hY : Y ∈ (suForm n).orthogonal ⊥ := by
    simp
  rw [← h1] at hY
  obtain ⟨⟨Z, Z'⟩, hZ⟩ := hY
  refine ⟨fun x => ![Z x.1, Z' x.1] x.2, ?_⟩
  rw [← hZ]
  rfl

/-- A tuple moved by the exponentials of elements of the Lie algebra. -/
def moved (a : Tuple g n) (X : Fin g × Fin 2 → suAlgebra n) : Tuple g n :=
  fun x => suExp (X x) * a x

/-- Nothing is moved by zero. -/
@[simp] theorem moved_zero (a : Tuple g n) : moved a 0 = a := funext fun x => by simp [moved]

/-- The moved tuple depends smoothly on the elements of the Lie algebra. -/
theorem contDiff_moved (a : Tuple g n) (x : Fin g × Fin 2) :
    ContDiff ℝ ∞ fun X => (moved a X x).1 :=
  (contDiff_suExp.comp (contDiff_apply ℝ (suAlgebra n) x)).mul contDiff_const

/-- The derivative of the moved tuple. -/
theorem hasFDerivAt_moved (a : Tuple g n) (x : Fin g × Fin 2)
    (V : Fin g × Fin 2 → suAlgebra n) :
    fderiv ℝ (fun X => (moved a X x).1) 0 V = (V x).1 * (a x).1 := by
  let pr : (Fin g × Fin 2 → suAlgebra n) →L[ℝ] suAlgebra n := ContinuousLinearMap.proj x
  have h1 : HasFDerivAt (fun X : Fin g × Fin 2 → suAlgebra n => (suExp (pr X)).1)
      ((suAlgebra n).subtypeL ∘L pr) 0 :=
    HasFDerivAt.comp (0 : Fin g × Fin 2 → suAlgebra n)
      (g := fun X : suAlgebra n => (suExp X).1) (f := pr) (map_zero pr ▸ hasFDerivAt_suExp)
      pr.hasFDerivAt
  exact congrArg (fun L : (Fin g × Fin 2 → suAlgebra n) →L[ℝ] Matrix (Fin n) (Fin n) ℂ => L V)
    (h1.mul_const' (a x).1).fderiv

/-- **A chart that straightens the relator.** -/
theorem exists_relatorChart {a : Tuple g n}
    (ha : ∀ X : suAlgebra n, (∀ x, suAd n (a x) X = X) → X = 0) :
    ∃ e : OpenPartialHomeomorph (Fin g × Fin 2 → suAlgebra n)
        (LinearMap.range (relatorMap a) × LinearMap.ker (relatorMap a)),
      0 ∈ e.source ∧ e 0 = 0 ∧ ContDiffOn ℝ ∞ e e.source ∧ ContDiffOn ℝ ∞ e.symm e.target ∧
      (∀ X ∈ e.source, FreeGroup.lift (moved a X) (FreeGroup.mk (surfaceWord g)) =
        FreeGroup.lift a (FreeGroup.mk (surfaceWord g)) ↔ (e X).1 = 0) ∧
      HasFDerivAt (fun w : LinearMap.ker (relatorMap a) => e.symm (0, w))
        (LinearMap.ker (relatorMap a)).subtypeL 0 := by
  obtain ⟨log, hl1, hl2, hl3, hl4⟩ := exists_suLog n
  set r : FreeGroup (Fin g × Fin 2) := FreeGroup.mk (surfaceWord g)
  let B : (Fin g × Fin 2 → suAlgebra n) → specialUnitaryGroup (Fin n) ℂ := fun X =>
    FreeGroup.lift (moved a X) r * (FreeGroup.lift a r)⁻¹
  have hB0 : B 0 = 1 := by simp [B]
  have hBs : ContDiff ℝ ∞ fun X => (B X).1 := contDiff_iff_contDiffAt.2 fun X =>
    (contDiffAt_lift (fun x => (contDiff_moved a x).contDiffAt) r).mul contDiffAt_const
  have hBc : Continuous B := continuous_induced_rng.2 hBs.continuous
  let f : (Fin g × Fin 2 → suAlgebra n) → suAlgebra n := fun X => log (B X).1
  have hf0 : f 0 = 0 := by simp [f, hB0, hl1]
  have hev : ∀ᶠ X in 𝓝 (0 : Fin g × Fin 2 → suAlgebra n),
      suExp (f X) = B X ∧ ContDiffAt ℝ ∞ f X := by
    have h1 : Tendsto B (𝓝 0) (𝓝 1) := hBc.tendsto' _ _ hB0
    have h2 : Tendsto (fun X => (B X).1) (𝓝 0) (𝓝 1) :=
      hBs.continuous.tendsto' _ _ (congrArg Subtype.val hB0)
    filter_upwards [h1.eventually hl3, h2.eventually hl4] with X h3 h4
    exact ⟨h3, h4.comp X hBs.contDiffAt⟩
  have hlog : ∀ Y : suAlgebra n, fderiv ℝ log 1 Y.1 = Y := fun Y => by
    have h1 : HasFDerivAt log (fderiv ℝ log 1) (suExp (0 : suAlgebra n)).1 := by
      rw [suExp_zero]
      exact (hl4.self_of_nhds.differentiableAt (by simp)).hasFDerivAt
    have h2 := (h1.comp (0 : suAlgebra n) hasFDerivAt_suExp).unique
      ((hasFDerivAt_id (0 : suAlgebra n)).congr_of_eventuallyEq hl2)
    exact DFunLike.congr_fun h2 Y
  have hfd : (fderiv ℝ f 0).toLinearMap = relatorMap a := by
    refine LinearMap.ext fun V => ?_
    obtain ⟨u, hu, huc⟩ := exists_variation (U := moved a) (p := 0)
      (fun x => (contDiff_moved a x).differentiable (by simp) 0) V
    rw [moved_zero] at huc
    have hux : (fun x => u (FreeGroup.of x)) = V := funext fun x => Subtype.ext (by
      have h := (hu (FreeGroup.of x)).2
      simp only [FreeGroup.lift_apply_of, moved_zero, hasFDerivAt_moved] at h
      have h' := congrArg (fun M => M * star (a x).1) h
      simpa [mul_assoc, su_mul_star] using h'.symm)
    rw [← hux, relatorMap_apply huc, hux]
    have h1 : HasFDerivAt log (fderiv ℝ log 1) (B 0).1 := by
      rw [hB0]
      exact (hl4.self_of_nhds.differentiableAt (by simp)).hasFDerivAt
    have h2 := (hu r).1.hasFDerivAt.mul_const' (star (FreeGroup.lift a r).1)
    have h3 : HasFDerivAt f _ 0 := h1.comp (0 : Fin g × Fin 2 → suAlgebra n) h2
    show fderiv ℝ f 0 V = _
    rw [h3.fderiv, ← hlog (u r)]
    show fderiv ℝ log 1 (fderiv ℝ (fun X => (FreeGroup.lift (moved a X) r).1) 0 V *
      star (FreeGroup.lift a r).1) = _
    rw [(hu r).2, moved_zero, mul_assoc, su_mul_star, mul_one]
  have hchart := Goldman.exists_levelSet_chart f 0 (hev.mono fun X hX => hX.2) (by
    refine Eventually.of_forall fun X => ?_
    rw [hfd, LinearMap.range_eq_top.2 (surjective_relatorMap ha), finrank_top]
    exact Submodule.finrank_le _)
  rw [hfd, hf0] at hchart
  obtain ⟨e, h0, he0, hes, het, hlev, hed⟩ := hchart
  obtain ⟨S, hS, hSo, hS0⟩ := eventually_nhds_iff.1 hev
  refine ⟨e.restrOpen S hSo, ⟨h0, hS0⟩, he0, hes.mono inter_subset_left,
    het.mono inter_subset_left, fun X hX => ?_, hed⟩
  rw [show (e.restrOpen S hSo X).1 = (e X).1 from rfl, ← hlev X hX.1, ← mul_inv_eq_one]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · show log (B X).1 = 0
    rw [show B X = 1 from h]
    exact hl1
  · have h1 := (hS X hX.2).1
    rw [h, suExp_zero] at h1
    exact h1.symm

end FurtherTheory.Faithful
