/-
The split circle extension of the group of smooth loops in the unit quaternions.
-/
import Canon.Lemmas.Manifold.Parallelizable
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Geometry.Manifold.Algebra.SmoothFunctions
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.GroupTheory.GroupExtension.Basic
import Mathlib.Topology.ContinuousMap.Compact

/-!
# Smooth loops of unit quaternions times the circle

The product of the loop group of the unit quaternions and the circle, with the topology of uniform
convergence on the loops, as a central extension on which the circle acts by rotation of loops.

## Main results

* `UnitQuaternionLoop.exists_lift`: smooth families of loops lift continuously.
* `UnitQuaternionLoop.eq_zero_of_commutator`: its commutators on commuting loops are trivial.
-/

open Metric Filter Topology
open scoped Quaternion Manifold ContDiff

noncomputable section

attribute [local instance] Manifold.finrank_real_quaternion_fact
  Manifold.lieGroup_unitSphere_quaternion finrank_real_complex_fact'

namespace UnitQuaternionLoop

/-- The group `SU(2)` of unit quaternions. -/
abbrev UnitQuat : Type := sphere (0 : ℍ) 1

/-- The unit quaternions are a smooth Lie group. -/
theorem lieGroup_smooth : LieGroup (𝓡 3) ∞ UnitQuat :=
  Manifold.lieGroup_unitSphere_quaternion.of_le (by simp)

attribute [local instance] lieGroup_smooth

/-- The unit quaternions are a topological group. -/
theorem isTopologicalGroup_unitQuat : IsTopologicalGroup UnitQuat :=
  topologicalGroup_of_lieGroup (𝓡 3) ∞

attribute [local instance] isTopologicalGroup_unitQuat

/-- The group of smooth loops in the unit quaternions. -/
abbrev QLoop : Type := C^∞⟮𝓡 1, Circle; 𝓡 3, UnitQuat⟯

/-- A loop as a continuous map. -/
def toCont (γ : QLoop) : C(Circle, UnitQuat) := ⟨γ, γ.contMDiff.continuous⟩

/-- The split extension `LG × S¹` as a type. -/
@[ext] structure SplitLoop where
  /-- The loop. -/
  loop : QLoop
  /-- The central phase. -/
  phase : Circle

namespace SplitLoop

instance : Group SplitLoop where
  mul x y := ⟨x.loop * y.loop, x.phase * y.phase⟩
  one := ⟨1, 1⟩
  inv x := ⟨x.loop⁻¹, x.phase⁻¹⟩
  mul_assoc x y z := SplitLoop.ext (mul_assoc x.loop y.loop z.loop) (mul_assoc _ _ _)
  one_mul x := SplitLoop.ext (one_mul x.loop) (one_mul _)
  mul_one x := SplitLoop.ext (mul_one x.loop) (mul_one _)
  inv_mul_cancel x := SplitLoop.ext (inv_mul_cancel x.loop) (inv_mul_cancel _)

@[simp] theorem mul_loop (x y : SplitLoop) : (x * y).loop = x.loop * y.loop := rfl
@[simp] theorem mul_phase (x y : SplitLoop) : (x * y).phase = x.phase * y.phase := rfl
@[simp] theorem one_loop : (1 : SplitLoop).loop = 1 := rfl
@[simp] theorem one_phase : (1 : SplitLoop).phase = 1 := rfl
@[simp] theorem inv_loop (x : SplitLoop) : x⁻¹.loop = x.loop⁻¹ := rfl
@[simp] theorem inv_phase (x : SplitLoop) : x⁻¹.phase = x.phase⁻¹ := rfl

/-- The map to `C(S¹, SU(2)) × S¹` inducing the topology. -/
def toPair (x : SplitLoop) : C(Circle, UnitQuat) × Circle := (toCont x.loop, x.phase)

instance : TopologicalSpace SplitLoop := TopologicalSpace.induced toPair inferInstance

theorem continuous_toPair : Continuous toPair :=
  continuous_iff_le_induced.2 le_rfl

theorem continuous_loop : Continuous fun x : SplitLoop => toCont x.loop :=
  continuous_fst.comp continuous_toPair

theorem continuous_phase : Continuous fun x : SplitLoop => x.phase :=
  continuous_snd.comp continuous_toPair

instance : T2Space SplitLoop :=
  T2Space.of_injective_continuous (fun _ _ h => SplitLoop.ext
    (ContMDiffMap.ext fun z => DFunLike.congr_fun (congrArg Prod.fst h) z)
    (congrArg Prod.snd h)) continuous_toPair

instance : IsTopologicalGroup SplitLoop where
  continuous_mul := by
    refine continuous_induced_rng.2 (Continuous.prodMk ?_ ?_)
    · exact ((continuous_loop.comp continuous_fst).mul (continuous_loop.comp continuous_snd)).congr
        fun _ => ContinuousMap.ext fun _ => rfl
    · exact (continuous_phase.comp continuous_fst).mul (continuous_phase.comp continuous_snd)
  continuous_inv := by
    refine continuous_induced_rng.2 (Continuous.prodMk ?_ ?_)
    · exact ((ContinuousMap.continuous_postcomp ⟨fun g : UnitQuat => g⁻¹, continuous_inv⟩).comp
        continuous_loop).congr fun _ => ContinuousMap.ext fun _ => rfl
    · exact continuous_phase.inv

end SplitLoop

/-- The split extension `1 → S¹ → LG × S¹ → LG → 1`. -/
def splitExtension : GroupExtension Circle SplitLoop QLoop where
  inl :=
    { toFun := fun z => ⟨1, z⟩
      map_one' := rfl
      map_mul' := fun _ _ => SplitLoop.ext (mul_one (1 : QLoop)).symm rfl }
  rightHom :=
    { toFun := SplitLoop.loop
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  inl_injective := fun _ _ h => congrArg SplitLoop.phase h
  range_inl_eq_ker_rightHom := by
    ext x
    simp only [MonoidHom.mem_range, MonoidHom.coe_mk, OneHom.coe_mk, MonoidHom.mem_ker]
    constructor
    · rintro ⟨z, rfl⟩; rfl
    · intro h; exact ⟨x.phase, SplitLoop.ext h.symm rfl⟩
  rightHom_surjective := fun γ => ⟨⟨γ, 1⟩, rfl⟩

/-- Elements of the split extension commute as soon as their loops commute pointwise. -/
theorem commute_splitLoop {e c : SplitLoop} (h : ∀ z, Commute (e.loop z) (c.loop z)) :
    Commute e c :=
  SplitLoop.ext (ContMDiffMap.ext fun z => h z) (mul_comm _ _)

/-- The rotation `γ ↦ γ (w⁻¹ ·)` of loops. -/
def rotate (w : Circle) : QLoop ≃* QLoop where
  toFun γ := ⟨fun z => γ (w⁻¹ * z), γ.contMDiff.comp (contMDiff_mul_left (a := w⁻¹))⟩
  invFun γ := ⟨fun z => γ (w * z), γ.contMDiff.comp (contMDiff_mul_left (a := w))⟩
  left_inv γ := ContMDiffMap.ext fun z => congrArg γ (inv_mul_cancel_left w z)
  right_inv γ := ContMDiffMap.ext fun z => congrArg γ (mul_inv_cancel_left w z)
  map_mul' _ _ := rfl

/-- The rotation action `S¹ →* Aut(LG × S¹)`, on the loop factor. -/
def splitRotation : Circle →* MulAut SplitLoop where
  toFun w :=
    { toFun := fun x => ⟨rotate w x.loop, x.phase⟩
      invFun := fun x => ⟨(rotate w).symm x.loop, x.phase⟩
      left_inv := fun x => SplitLoop.ext (MulEquiv.symm_apply_apply _ _) rfl
      right_inv := fun x => SplitLoop.ext (MulEquiv.apply_symm_apply _ _) rfl
      map_mul' := fun x y => SplitLoop.ext (map_mul _ _ _) rfl }
  map_one' := MulEquiv.ext fun x => SplitLoop.ext (ContMDiffMap.ext fun z => by
    show x.loop ((1 : Circle)⁻¹ * z) = x.loop z
    rw [inv_one, one_mul]) rfl
  map_mul' v w := MulEquiv.ext fun x => SplitLoop.ext (ContMDiffMap.ext fun z => (congrArg x.loop (by rw [mul_inv_rev, mul_assoc]) : x.loop ((v * w)⁻¹ * z) = x.loop (w⁻¹ * (v⁻¹ * z)))) rfl

/-- The unit quaternions are connected. -/
theorem connectedSpace_unitQuat : ConnectedSpace UnitQuat :=
  isConnected_iff_connectedSpace.1 (isConnected_sphere (by
    rw [Quaternion.rank_eq_four]; norm_num) 0 zero_le_one)

/-- The unit quaternions do not commute. -/
theorem exists_not_commute : ∃ x y : UnitQuat, x * y ≠ y * x := by
  obtain ⟨p, p0, p1, p2, p3⟩ : ∃ p : ℍ, p.re = 0 ∧ p.imI = 1 ∧ p.imJ = 0 ∧ p.imK = 0 :=
    ⟨⟨0, 1, 0, 0⟩, rfl, rfl, rfl, rfl⟩
  obtain ⟨q, q0, q1, q2, q3⟩ : ∃ q : ℍ, q.re = 0 ∧ q.imI = 0 ∧ q.imJ = 1 ∧ q.imK = 0 :=
    ⟨⟨0, 0, 1, 0⟩, rfl, rfl, rfl, rfl⟩
  have hp : ‖p‖ * ‖p‖ = 1 := by
    rw [← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def', p0, p1, p2, p3]; norm_num
  have hq : ‖q‖ * ‖q‖ = 1 := by
    rw [← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def', q0, q1, q2, q3]; norm_num
  refine ⟨⟨p, ?_⟩, ⟨q, ?_⟩, fun h => ?_⟩
  · rw [mem_sphere_zero_iff_norm]; nlinarith [norm_nonneg p]
  · rw [mem_sphere_zero_iff_norm]; nlinarith [norm_nonneg q]
  · have e := congrArg QuaternionAlgebra.imK (congrArg Subtype.val h)
    simp [Quaternion.imK_mul, p0, p1, p2, p3, q0, q1, q2, q3] at e
    norm_num at e

/-- The central circle is central. -/
theorem range_inl_le_center : splitExtension.inl.range ≤ Subgroup.center SplitLoop := by
  rintro _ ⟨z, rfl⟩
  exact Subgroup.mem_center_iff.mpr fun g =>
    (commute_splitLoop fun _ => Commute.one_right _).eq

/-- The central circle is a closed subgroup with its own topology. -/
theorem isClosedEmbedding_inl : Topology.IsClosedEmbedding splitExtension.inl := by
  have h : Continuous ⇑splitExtension.inl := continuous_induced_rng.2
    (continuous_const.prodMk continuous_id : Continuous fun z : Circle => (toCont 1, z))
  exact h.isClosedEmbedding splitExtension.inl_injective

/-- Evaluation of the loop is continuous. -/
theorem continuous_eval : Continuous fun p : SplitLoop × Circle => splitExtension.rightHom p.1 p.2 :=
  ContinuousEval.continuous_eval.comp
    ((SplitLoop.continuous_loop.comp continuous_fst).prodMk continuous_snd)

/-- The rotation is continuous. -/
theorem continuous_rotation : Continuous fun p : Circle × SplitLoop => splitRotation p.1 p.2 := by
  refine continuous_induced_rng.2 (?_ : Continuous fun p : Circle × SplitLoop =>
    (toCont (rotate p.1 p.2.loop), p.2.phase))
  refine Continuous.prodMk ?_ (SplitLoop.continuous_phase.comp continuous_snd)
  refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
  exact ContinuousEval.continuous_eval.comp
    ((SplitLoop.continuous_loop.comp (continuous_snd.comp continuous_fst)).prodMk
      ((continuous_fst.comp continuous_fst).inv.mul continuous_snd))

/-- A smooth family of loops lifts continuously, with constant phase. -/
theorem exists_lift (m : ℕ) (h : EuclideanSpace ℝ (Fin m) × Circle → UnitQuat)
    (hh : ContMDiff ((𝓡 m).prod (𝓡 1)) (𝓡 3) ∞ h) (p : EuclideanSpace ℝ (Fin m)) :
    ∃ U ∈ 𝓝 p, ∃ σ : EuclideanSpace ℝ (Fin m) → SplitLoop,
      ContinuousOn σ U ∧ ∀ p' ∈ U, ∀ z, splitExtension.rightHom (σ p') z = h (p', z) := by
  refine ⟨Set.univ, Filter.univ_mem,
    fun q => ⟨⟨fun z => h (q, z), hh.comp (contMDiff_const.prodMk contMDiff_id)⟩, 1⟩, ?_,
    fun _ _ _ => rfl⟩
  refine Continuous.continuousOn (continuous_induced_rng.2 ?_)
  exact Continuous.prodMk (ContinuousMap.continuous_of_continuous_uncurry _ hh.continuous)
    continuous_const

/-- Lifts of loops with commuting values have trivial commutator. -/
theorem commutator_eq_inl_zero {γ δ : QLoop} (h : ∀ z, Commute (γ z) (δ z)) {e c : SplitLoop}
    (he : splitExtension.rightHom e = γ) (hc : splitExtension.rightHom c = δ) (w : Circle) :
    e * c * e⁻¹ * c⁻¹ = splitExtension.inl (w ^ (0 : ℤ)) := by
  rw [zpow_zero, map_one, (commute_splitLoop (e := e) (c := c) fun z => ?_).eq,
    mul_inv_cancel_right, mul_inv_cancel]
  change e.loop = _ at he
  change c.loop = _ at hc
  rw [he, hc]
  exact h z

/-- If the commutator of the lifts of commuting loops is `wⁿ` for every `w` then `n = 0`. -/
theorem eq_zero_of_commutator {γ : QLoop} {δ : Circle → QLoop}
    (h : ∀ w z, Commute (γ z) (δ w z)) {n : ℤ}
    (hn : ∀ w e c, splitExtension.rightHom e = γ → splitExtension.rightHom c = δ w →
      e * c * e⁻¹ * c⁻¹ = splitExtension.inl (w ^ n)) : n = 0 := by
  by_contra h0
  apply Circle.exp_pi_ne_one
  set w := Circle.exp (Real.pi / n)
  have h1 := commutator_eq_inl_zero (h w) (e := ⟨γ, 1⟩) (c := ⟨δ w, 1⟩) rfl rfl w
  rw [hn w _ _ rfl rfl, zpow_zero] at h1
  have h2 := splitExtension.inl_injective h1
  rwa [← Circle.exp_intCast_mul, mul_div_cancel₀ _ (Int.cast_ne_zero.mpr h0)] at h2

end UnitQuaternionLoop
