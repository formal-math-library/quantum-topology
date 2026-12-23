import Canon.Lemmas.FloerTheory.AbsoluteGrading.Index.Reparametrise
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.AbsoluteGrading.Degree.Proofs.MovedPair

/-!
# Symmetries of a model

A symmetry of a model is a diffeomorphism that fixes the disc and permutes the standard circles,
with lifts of the changes of parameter; lifts make the changes of tether compose exactly.  The
moved stems are a tether of the standard system at the moved base angles, and the cycle that it
forms with the standard tether has an integral class `tetherVector`, additive up to the action on
classes.

## Main definitions

* `FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.GradingModel.Symmetry`: the symmetries, a
  monoid.
* `FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.GradingModel.Symmetry.tether`: the moved
  stems at the moved angles.
* `FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.GradingModel.Symmetry.tetherVector`: the
  class of the cycle.

## Main results

*
  `FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.GradingModel.Symmetry.classMap_tetherVector`:
  its characterisation.
* `FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.GradingModel.Symmetry.tetherVector_mul`:
  **the class of a product**. -/

open Set Function Module Bruschlinsky HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis
  FloerAnalysis.IND FloerAnalysis.Increment FloerAnalysis.TransverseField
  FiniteTypeFoundations.MoritaCore FurtherProofs.DInvariant.FiniteTypeFoundations.MoritaCore
  Matrix

open FurtherProofs.DInvariant.Surface.Johnson (wordStabilizer)

open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading

open _root_.FloerTheory.AbsoluteGrading

open FurtherProofs.DInvariant

/-- The angles on the circles as they are. -/
theorem signAngle_true {n : ℕ} (θ : Fin n → ℝ) : signAngle (fun _ => true) θ = θ :=
  funext fun k => by simp [signAngle]

namespace GradingModel

variable {n : ℕ} (M : GradingModel n)

/-- A diffeomorphism that fixes the disc and permutes the standard circles, with lifts of the
changes of parameter. -/
@[ext]
structure Symmetry where
  /-- The diffeomorphism. -/
  map : M.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ M.Surface
  /-- It fixes the disc. -/
  mem : map ∈ M.fixedGroup
  /-- The permutation of the circles. -/
  perm : Equiv.Perm (Fin n)
  /-- The lifts. -/
  lift : Fin n → ℝ → ℝ
  /-- It moves the circles by them. -/
  isReparametrised : IsReparametrised M.circle (fun k => map ∘ M.circle k) perm lift

variable {M}

/-- A composite of maps that fix the disc fixes it. -/
theorem trans_mem_fixedGroup {s t : M.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ M.Surface}
    (hs : s ∈ M.fixedGroup) (ht : t ∈ M.fixedGroup) : t.trans s ∈ M.fixedGroup :=
  ⟨fun p _ => det_mfderiv_trans_pos (fun q => hs.1 q (mem_univ q))
      (fun q => ht.1 q (mem_univ q)) p,
    fun p hp => by
      show s (t p) = p
      rw [show t p = p from ht.2 hp, show s p = p from hs.2 hp]⟩

/-- The identity fixes the disc. -/
theorem refl_mem_fixedGroup :
    Diffeomorph.refl 𝓘(ℝ, ℂ) M.Surface ∞ ∈ M.fixedGroup :=
  ⟨fun p _ => by
    show 0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) id p : ℂ →L[ℝ] ℂ).det
    rw [mfderiv_id]
    exact lt_of_lt_of_eq one_pos (LinearMap.det_id).symm, fun _ _ => rfl⟩

namespace Symmetry

instance : One (Symmetry M) :=
  ⟨Diffeomorph.refl _ _ _, refl_mem_fixedGroup, 1, fun _ x => x,
    ⟨fun _ => contDiff_id, fun _ x => by simp, fun _ _ => rfl⟩⟩

instance : Mul (Symmetry M) :=
  ⟨fun s t => ⟨t.map.trans s.map, trans_mem_fixedGroup s.mem t.mem, s.perm * t.perm,
    fun k => s.lift (t.perm k) ∘ t.lift k,
    ⟨fun k => (s.isReparametrised.contDiff _).comp (t.isReparametrised.contDiff k), fun k x => by
      rw [deriv_comp x ((s.isReparametrised.contDiff _).differentiable one_ne_zero _)
        ((t.isReparametrised.contDiff k).differentiable one_ne_zero x)]
      exact mul_ne_zero (s.isReparametrised.deriv_ne_zero _ _)
        (t.isReparametrised.deriv_ne_zero k x), fun k x => by
      show s.map (t.map (M.circle k (Circle.exp x))) = _
      exact (congrArg s.map (t.isReparametrised.curve k x)).trans
        (s.isReparametrised.curve (t.perm k) (t.lift k x))⟩⟩⟩

@[simp] theorem mul_map (s t : Symmetry M) : (s * t).map = t.map.trans s.map := rfl

@[simp] theorem mul_perm (s t : Symmetry M) : (s * t).perm = s.perm * t.perm := rfl

theorem mul_lift (s t : Symmetry M) (k : Fin n) :
    (s * t).lift k = s.lift (t.perm k) ∘ t.lift k := rfl

instance : Monoid (Symmetry M) where
  mul_assoc s t u :=
    Symmetry.ext (Diffeomorph.ext fun _ => rfl) (mul_assoc _ _ _) (funext fun _ => rfl)
  one_mul s := Symmetry.ext (Diffeomorph.ext fun _ => rfl) (one_mul _) (funext fun _ => rfl)
  mul_one s := Symmetry.ext (Diffeomorph.ext fun _ => rfl) (mul_one _) (funext fun _ => rfl)

/-- The base angles of the moved stems. -/
def base (s : Symmetry M) : Fin n → ℝ := reparamAngles s.perm s.lift M.baseAngle

/-- The moved angles of a product. -/
theorem base_mul (s t : Symmetry M) : (s * t).base = reparamAngles s.perm s.lift t.base := by
  funext j
  simp [base, reparamAngles, mul_lift, Equiv.Perm.mul_def]

/-- **The moved stems**, a tether of the standard system. -/
def tether (s : Symmetry M) : Tether M.Surface n :=
  ⟨s.base, ∑ k, Finsupp.single (s.map ∘ M.stem k) 1⟩

/-- The cycle of the change of tether. -/
def cycle (s : Symmetry M) : Chain M.Surface :=
  tetherCycle M.circle (M.tether fun _ => true) s.tether

/-- A moved base point. -/
theorem circle_base (s : Symmetry M) (k : Fin n) :
    M.circle (s.perm k) (Circle.exp (s.base (s.perm k))) = s.map (M.basePoint k) :=
  s.isReparametrised.apply_angles M.baseAngle k

/-- The basepoint is fixed. -/
theorem map_base (s : Symmetry M) : s.map M.base = M.base :=
  s.mem.2 (mem_of_mem_nhds M.disc_mem)

/-- The chain of moved stems has for boundary the moved base points less the basepoint. -/
theorem chainBoundary_tether (s : Symmetry M) (f : M.Surface → ℚ) :
    chainBoundary f s.tether.chain =
      ∑ k, f (M.circle k (Circle.exp (s.base k))) - n * f M.base := by
  rw [← Equiv.sum_comp s.perm fun k => f (M.circle k (Circle.exp (s.base k)))]
  simp [tether, chainBoundary_single, circle_base, map_base,
    fun k => M.stem_of_nonpos k 0 le_rfl, fun k => M.stem_of_one_le k 1 le_rfl, basePoint]

/-- The standard tether is that of the identity. -/
theorem tether_one : (1 : Symmetry M).tether = M.tether fun _ => true := by
  simp only [tether, GradingModel.tether, signAngle_true]
  rfl

/-- The cycle between the tethers of two symmetries is a cycle. -/
theorem isCycle_between (s t : Symmetry M) :
    IsCycle (tetherCycle M.circle s.tether t.tether) := by
  refine ⟨fun γ hγ => ?_, fun f => ?_⟩
  · classical
    have hstem : ∀ r : Symmetry M, ∀ γ ∈ r.tether.chain.support, Continuous γ := by
      intro r γ hγ
      obtain ⟨k, -, hk⟩ := Finset.mem_biUnion.1 (Finsupp.support_finsetSum hγ)
      rw [Finset.mem_singleton.1 (Finsupp.support_single_subset hk)]
      exact r.map.continuous.comp (M.stem_continuous k)
    rcases Finset.mem_union.1 (Finsupp.support_sub hγ) with h | h
    · rcases Finset.mem_union.1 (Finsupp.support_add h) with h | h
      · exact hstem t γ h
      · obtain ⟨k, -, hk⟩ := Finset.mem_biUnion.1 (Finsupp.support_finsetSum h)
        rw [Finset.mem_singleton.1 (Finsupp.support_single_subset hk)]
        exact (M.circle_attaching.1 k).contMDiff.continuous.comp
          (Circle.exp.continuous.comp (by fun_prop))
    · exact hstem s γ h
  · rw [tetherCycle, map_sub, map_add, chainBoundary_tether, chainBoundary_tether,
      chainBoundary_arcs]
    simp only [tether]
    ring

/-- The cycle is a cycle. -/
theorem isCycle_cycle (s : Symmetry M) : IsCycle s.cycle := by
  rw [cycle, ← tether_one]
  exact isCycle_between 1 s

end Symmetry

/-- Classes with integral values on the classes of maps are integral vectors, in one way. -/
theorem exists_classMap_eq {φ : H1 M.Surface →ₗ[ℤ] ℚ} (h : ∀ u, ∃ m : ℤ, φ u = m) :
    ∃ v : Vec n, M.classMap ℚ v = φ := by
  obtain ⟨-, -, -, -, hfin, hdim⟩ := exists_intersectionForm ℚ M.isOfType M.isDualPair
    M.circle_attaching M.dual_attaching
  obtain ⟨v, hvb, hvc⟩ := M.isDualPair.exists_dual_classes M.circle_attaching M.dual_attaching
  obtain ⟨w, hwc, hwb⟩ :=
    M.isDualPair.symm.exists_dual_classes M.dual_attaching M.circle_attaching
  choose r hr using fun l => h (Sum.elim v w l)
  refine ⟨r, ?_⟩
  set L : (H1 M.Surface →ₗ[ℤ] ℚ) →ₗ[ℚ] (H1 M.Surface →ₗ[ℤ] ℚ) :=
    ∑ l, (evalClass (Sum.elim v w l)).smulRight (circleClass ℚ (M.generatorMap l))
  have hL : L = LinearMap.id := by
    refine linearMap_ext_of_isDualPair hdim M.isDualPair M.circle_attaching M.dual_attaching
      fun e he hmem => ?_
    rcases hmem with ⟨i, rfl⟩ | ⟨i, rfl⟩ <;>
      simp [L, Fintype.sum_sum_type, generatorMap, FloerTheory.AbsoluteGrading.circleMap, hvb, hvc,
          hwb, hwc,
        apply_ite (Int.cast : ℤ → ℚ)]
  have hrl : ∀ i, φ (v i) = r (.inl i) := fun i => hr (.inl i)
  have hrr : ∀ i, φ (w i) = r (.inr i) := fun i => hr (.inr i)
  have := LinearMap.congr_fun hL φ
  simpa [L, classMap, hrl, hrr] using this

/-- The vector of a class is unique. -/
theorem classMap_injective : Injective (M.classMap ℚ) := by
  intro a b hab
  obtain ⟨v, hvb, hvc⟩ := M.isDualPair.exists_dual_classes M.circle_attaching M.dual_attaching
  obtain ⟨w, hwc, hwb⟩ :=
    M.isDualPair.symm.exists_dual_classes M.dual_attaching M.circle_attaching
  funext l
  have := LinearMap.congr_fun hab (Sum.elim v w l)
  rcases l with i | i <;>
    simpa [classMap, Fintype.sum_sum_type, generatorMap, FloerTheory.AbsoluteGrading.circleMap,
        LinearMap.sum_apply, hvb, hvc,
      hwb, hwc, apply_ite (Int.cast : ℤ → ℚ)] using this

/-- The class of a cycle reads the turns along it. -/
theorem chainClass_mul_increment {P : Chain M.Surface} (hP : IsCycle P)
    (u : C(M.Surface, Circle)) :
    (FloerTheory.AbsoluteGrading.chainClass P (cls u) : ℂ) * (2 * Real.pi * Complex.I) =
      chainIncrement (fun p => (u p : ℂ)) P := by
  rw [chainClass_mul_eq hP, chainIncrement, Finsupp.linearCombination_apply, Finsupp.sum]
  exact Finset.sum_congr rfl fun γ _ => (Rat.smul_def _ _).symm

namespace Symmetry

/-- The class of the cycle has integral values. -/
theorem exists_tetherVector (s : Symmetry M) :
    ∃ v : Vec n, M.classMap ℚ v = FloerTheory.AbsoluteGrading.chainClass s.cycle := by
  refine exists_classMap_eq fun c => ?_
  obtain ⟨u, rfl⟩ := cls_surjective c
  refine ⟨∑ k, turnsCount u (s.map ∘ M.stem k) +
    ∑ k, turnsCount u (arc (M.circle k) (s.base k) (M.baseAngle k)) -
    ∑ k, turnsCount u (M.stem k), ?_⟩
  rw [chainClass_cls s.isCycle_cycle]
  simp [cycle, tetherCycle, tether, GradingModel.tether, signAngle_true, arcs, chainTurns, map_sum]

/-- **The class of the change of tether.** -/
def tetherVector (s : Symmetry M) : Vec n := (exists_tetherVector s).choose

/-- Its class is that of the cycle. -/
theorem classMap_tetherVector (s : Symmetry M) :
    M.classMap ℚ s.tetherVector = FloerTheory.AbsoluteGrading.chainClass s.cycle :=
  (exists_tetherVector s).choose_spec

/-- **The class of a product.** -/
theorem tetherVector_mul (s t : Symmetry M) : (s * t).tetherVector =
    s.tetherVector + classMatrix (M.reading s.map : Aut n) *ᵥ t.tetherVector := by
  refine classMap_injective (M := M) (LinearMap.ext fun c => ?_)
  obtain ⟨u, rfl⟩ := cls_surjective c
  rw [M.classMap_add, LinearMap.add_apply, ← pushClass_classMap s.mem,
    show ∀ φ : H1 M.Surface →ₗ[ℤ] ℚ, M.pushClass s.map φ (cls u) =
      φ (cls (u.comp ⟨s.map, s.map.continuous⟩)) from fun _ => rfl,
    classMap_tetherVector, classMap_tetherVector, classMap_tetherVector]
  refine Rat.cast_injective (α := ℂ) (mul_right_cancel₀ Complex.two_pi_I_ne_zero ?_)
  rw [Rat.cast_add, add_mul, chainClass_mul_increment (isCycle_cycle _),
    chainClass_mul_increment (isCycle_cycle s), chainClass_mul_increment (isCycle_cycle t)]
  set f : M.Surface → ℂ := fun p => (u p : ℂ)
  have hf : Continuous f := continuous_subtype_val.comp u.continuous
  have hf0 : ∀ p, f p ≠ 0 := fun p => coe_circle_ne_zero u p
  have hc : ∀ k, Continuous (M.circle k) := fun k => (M.circle_attaching.1 k).contMDiff.continuous
  have hs : (fun p => ((u.comp (⟨s.map, s.map.continuous⟩ : C(M.Surface, M.Surface))) p : ℂ)) =
      f ∘ s.map := rfl
  rw [hs, ← chainIncrement_mapDomain, cycle, cycle, cycle, ← tetherCycle_map]
  simp only [tetherCycle, Tether.map, tether, GradingModel.tether, signAngle_true, map_add, map_sub, map_sum,
    Finsupp.mapDomain_finsetSum, Finsupp.mapDomain_single]
  rw [chainIncrement_arcs hf hf0 hc, chainIncrement_arcs hf hf0 hc,
    chainIncrement_arcs hf hf0 fun k => s.map.continuous.comp (hc k)]
  have key : ∑ k, increment (fun x => f (s.map (M.circle k (Circle.exp x)))) (t.base k)
        (M.baseAngle k) =
      ∑ k, increment (fun x => f (M.circle k (Circle.exp x))) ((s * t).base k) (s.base k) := by
    rw [← Equiv.sum_comp s.perm fun k =>
      increment (fun x => f (M.circle k (Circle.exp x))) ((s * t).base k) (s.base k)]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [base_mul]
    simp only [base, reparamAngles, Equiv.symm_apply_apply]
    have hH := s.isReparametrised.contDiff k
    obtain ⟨a, b, hab⟩ := bddBelow_bddAbove_iff_subset_Icc.1
      ⟨(isCompact_uIcc (a := reparamAngles t.perm t.lift M.baseAngle k)
          (b := M.baseAngle k)).bddBelow_image hH.continuous.continuousOn,
        (isCompact_uIcc (a := reparamAngles t.perm t.lift M.baseAngle k)
          (b := M.baseAngle k)).bddAbove_image hH.continuous.continuousOn⟩
    refine Eq.trans ?_ (increment_comp (f := fun x => f (M.circle (s.perm k) (Circle.exp x)))
      hH.continuous.continuousOn (fun x hx => hab (mem_image_of_mem _ hx))
      (hf.comp ((hc _).comp Circle.exp.continuous)).continuousOn fun x _ => hf0 _)
    exact increment_congr fun x _ => congrArg f (s.isReparametrised.curve k x)
  have split : ∀ k,
      increment (fun x => f (M.circle k (Circle.exp x))) ((s * t).base k) (s.base k) +
      increment (fun x => f (M.circle k (Circle.exp x))) (s.base k) (M.baseAngle k) =
      increment (fun x => f (M.circle k (Circle.exp x))) ((s * t).base k) (M.baseAngle k) :=
    fun k => by
      set R := |(s * t).base k| + |s.base k| + |M.baseAngle k|
      exact increment_add (p := -R) (q := R)
        (hf.comp ((hc k).comp Circle.exp.continuous)).continuousOn (fun x _ => hf0 _)
        (abs_le.1 (by linarith [abs_nonneg (s.base k), abs_nonneg (M.baseAngle k)]))
        (abs_le.1 (by linarith [abs_nonneg ((s * t).base k), abs_nonneg (M.baseAngle k)]))
        (abs_le.1 (by linarith [abs_nonneg ((s * t).base k), abs_nonneg (s.base k)]))
  have hsplit := Finset.sum_congr (rfl : (Finset.univ : Finset (Fin n)) = _) fun k _ => split k
  simp only [Finset.sum_add_distrib] at hsplit
  simp only [Function.comp_apply, key, mul_map]
  rw [← hsplit]
  have hcomp : ∀ k, (t.map.trans s.map) ∘ M.stem k = s.map ∘ t.map ∘ M.stem k := fun _ => rfl
  simp only [hcomp]
  ring

/-- The identity does not change the tether. -/
@[simp]
theorem tetherVector_one : (1 : Symmetry M).tetherVector = 0 := by
  refine classMap_injective (M := M) (LinearMap.ext fun c => ?_)
  obtain ⟨u, rfl⟩ := cls_surjective c
  refine Rat.cast_injective (α := ℂ) (mul_right_cancel₀ Complex.two_pi_I_ne_zero ?_)
  rw [classMap_tetherVector, chainClass_mul_increment (isCycle_cycle _), cycle, ← tether_one]
  simp [tetherCycle, classMap,
    chainIncrement_arcs (f := fun p => (u p : ℂ)) (continuous_subtype_val.comp u.continuous)
      (coe_circle_ne_zero u) fun k => (M.circle_attaching.1 k).contMDiff.continuous,
    increment_self]

end Symmetry

end GradingModel

end FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading
