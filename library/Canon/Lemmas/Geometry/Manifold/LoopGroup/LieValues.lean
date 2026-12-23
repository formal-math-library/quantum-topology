/-
Functions with values in the Lie algebra of a compact group of unitary elements.
-/
import Canon.Lemmas.Geometry.Manifold.LoopGroup.GaugeAction

/-!
# The Lie algebra of a group of unitary elements

The elements of the Lie algebra of a group of unitary elements are skew-adjoint, the group acts on
it by conjugation and it is closed under commutators; a connection with values in it is a skew
connection whose transport lies in the group.

## Main results

* `LoopGauge.star_eq_neg_of_mem`, `LoopGauge.conj_mem`, `LoopGauge.commutator_mem`.
* `LoopGauge.map_star_subtype`: Lie algebra valued connections are skew.
* `LoopGauge.transport_subtype_mem`: their transport lies in the group.
-/

open Filter Function Topology NormedSpace SobolevCircle
open scoped ContDiff

noncomputable section

namespace LoopGauge

variable {A : Type*} [CStarAlgebra A] [FiniteDimensional ℝ A] {G : Type*} [Group G]
  {ι : G →* A} {𝔤 : Submodule ℝ A}

omit [FiniteDimensional ℝ A] in
/-- The star of the image of a group element is the image of its inverse. -/
theorem star_apply_eq_inv (hu : ∀ g, ι g ∈ unitary A) (g : G) : star (ι g) = ι g⁻¹ :=
  left_inv_eq_right_inv (Unitary.mem_iff.1 (hu g)).1 (by rw [← map_mul, mul_inv_cancel, map_one])

omit [FiniteDimensional ℝ A] in
/-- Vectors of the Lie algebra are skew-adjoint. -/
theorem star_eq_neg_of_mem (hu : ∀ g, ι g ∈ unitary A)
    (h𝔤 : ∀ X, X ∈ 𝔤 ↔ X ∈ Gauge.lieAlgebra (MonoidHom.mrange ι)) {X : A} (hX : X ∈ 𝔤) :
    star X = -X := by
  let +nondep : NormedAlgebra ℚ A := .restrictScalars ℚ ℝ A
  have hd : HasDerivAt (fun δ : ℝ => exp (δ • X)) X 0 := by
    simpa using hasDerivAt_exp_smul_const (𝕂 := ℝ) X (0 : ℝ)
  have hone : (fun δ : ℝ => exp (δ • X) * star (exp (δ • X))) = fun _ => 1 := funext fun δ => by
    obtain ⟨g, hg⟩ := (h𝔤 X).1 hX δ
    rw [← hg, (Unitary.mem_iff.1 (hu g)).2]
  have h := (hasDerivAt_const (0 : ℝ) (1 : A)).unique
    ((hd.mul hd.star).congr_of_eventuallyEq (EventuallyEq.of_eq hone.symm))
  simp only [zero_smul, exp_zero, star_one, one_mul, mul_one] at h
  exact eq_neg_of_add_eq_zero_right h.symm

omit [FiniteDimensional ℝ A] in
/-- The group acts on its Lie algebra by conjugation. -/
theorem conj_mem (hu : ∀ g, ι g ∈ unitary A)
    (h𝔤 : ∀ X, X ∈ 𝔤 ↔ X ∈ Gauge.lieAlgebra (MonoidHom.mrange ι)) (g : G) {X : A} (hX : X ∈ 𝔤) :
    ι g * X * star (ι g) ∈ 𝔤 := by
  let +nondep : NormedAlgebra ℚ A := .restrictScalars ℚ ℝ A
  refine (h𝔤 _).2 fun δ => ?_
  obtain ⟨k, hk⟩ := (h𝔤 X).1 hX δ
  let w : Aˣ := ⟨ι g, star (ι g), (Unitary.mem_iff.1 (hu g)).2, (Unitary.mem_iff.1 (hu g)).1⟩
  refine ⟨g * k * g⁻¹, ?_⟩
  rw [show δ • (ι g * X * star (ι g)) = (w : A) * (δ • X) * (↑w⁻¹ : A) by simp [w, mul_assoc],
    exp_units_conj, map_mul, map_mul, hk]
  simp [w, star_apply_eq_inv hu]

/-- The Lie algebra is closed under commutators. -/
theorem commutator_mem (hu : ∀ g, ι g ∈ unitary A)
    (h𝔤 : ∀ X, X ∈ 𝔤 ↔ X ∈ Gauge.lieAlgebra (MonoidHom.mrange ι)) {X Y : A} (hX : X ∈ 𝔤)
    (hY : Y ∈ 𝔤) : X * Y - Y * X ∈ 𝔤 := by
  let +nondep : NormedAlgebra ℚ A := .restrictScalars ℚ ℝ A
  have hd : HasDerivAt (fun δ : ℝ => exp (δ • X) * Y * star (exp (δ • X))) (X * Y - Y * X) 0 := by
    have h0 : HasDerivAt (fun δ : ℝ => exp (δ • X)) X 0 := by
      simpa using hasDerivAt_exp_smul_const (𝕂 := ℝ) X (0 : ℝ)
    refine ((h0.mul_const Y).mul h0.star).congr_deriv ?_
    simp [star_eq_neg_of_mem hu h𝔤 hX, sub_eq_add_neg]
  refine 𝔤.closed_of_finiteDimensional.mem_of_tendsto hd.tendsto_slope
    (Eventually.of_forall fun δ => ?_)
  rw [slope_def_module]
  refine 𝔤.smul_mem _ (𝔤.sub_mem ?_ ?_)
  · obtain ⟨g, hg⟩ := (h𝔤 X).1 hX δ
    rw [← hg]
    exact conj_mem hu h𝔤 g hY
  · simpa using hY

variable {s t : ℝ}

/-- Functions with values in the Lie algebra have skew-adjoint values. -/
theorem map_star_subtype (hu : ∀ g, ι g ∈ unitary A)
    (h𝔤 : ∀ X, X ∈ 𝔤 ↔ X ∈ Gauge.lieAlgebra (MonoidHom.mrange ι)) (a : Vec 𝔤 t) :
    Vec.map (starMap A) (Vec.map 𝔤.subtypeL a) = -Vec.map 𝔤.subtypeL a := by
  refine congrFun (Vec.eq_of_forall_incl (F := fun a => Vec.map (starMap A) (Vec.map 𝔤.subtypeL a))
    (G := fun a => -Vec.map 𝔤.subtypeL a) ((Vec.map _).continuous.comp (Vec.map _).continuous)
    (Vec.map _).continuous.neg (le_max_left t 1) fun b => ?_) a
  rw [← Vec.incl_map, ← Vec.incl_map, ← map_neg]
  refine congrArg _ (Vec.ext_vals (T := 1) (by linarith [le_max_right t 1]) fun x => ?_)
  simp only [Vec.vals_map, map_neg, ContinuousMap.neg_apply, starMap_apply,
    Submodule.subtypeL_apply]
  exact star_eq_neg_of_mem hu h𝔤 (Subtype.prop _)

variable {T : ℝ} [hT : Fact (0 < T)]

/-- The transport of a connection with values in the Lie algebra lies in the group. -/
theorem transport_subtype_mem [TopologicalSpace G] [CompactSpace G] (hι : Continuous ι)
    (hu : ∀ g, ι g ∈ unitary A)
    (h𝔤 : ∀ X, X ∈ 𝔤 ↔ X ∈ Gauge.lieAlgebra (MonoidHom.mrange ι)) (hs : 1 / 2 < s)
    (a : Vec 𝔤 (s - 1)) (x : ℝ) :
    ∃ g, transport T hs (Vec.map 𝔤.subtypeL a) x = ι g := by
  have hcl : IsClosed (MonoidHom.mrange ι : Set A) := by
    simpa using (isCompact_range hι).isClosed
  set Q : A →L[ℝ] A :=
    ContinuousLinearMap.id ℝ A - 𝔤.subtypeL.comp (WittenVolume.proj 𝔤) with hQ
  obtain ⟨g, hg⟩ := transport_mem (T := T) hs (K := MonoidHom.mrange ι) hcl
    (fun y ⟨g, hg⟩ => hg ▸ hu g) (Q := Q) (fun X hX δ => by
      rw [hQ, _root_.sub_apply, ContinuousLinearMap.id_apply, sub_eq_zero] at hX
      exact (h𝔤 X).1 (hX ▸ Subtype.prop _) δ)
    (by
      rw [Vec.map_map]
      have h : Q.comp 𝔤.subtypeL = 0 := by
        ext X
        simp [hQ, WittenVolume.proj_apply]
      rw [h]
      exact funext fun j => by simp [Vec.map_apply])
    (map_star_subtype hu h𝔤 a) x
  exact ⟨g, hg.symm⟩

end LoopGauge
