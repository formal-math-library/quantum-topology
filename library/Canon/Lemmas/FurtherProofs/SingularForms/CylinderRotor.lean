/-
The frames of the line times the three-sphere under an orbifold, as quaternions.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.CylinderMatrix
import Canon.Lemmas.FurtherProofs.PropertyP.EndTerm.Translates
import Canon.Lemmas.FurtherProofs.PropertyP.Framed.TurnDeterminant
import Canon.Lemmas.FurtherProofs.SingularForms.FormIsomorphism

/-!
# Framings of the functions and self-dual forms

The left-invariant frame of `ℝ × S³` gives a frame of an orbifold over it, and so a frame of the
functions and self-dual two-forms.

## Main definition

* `FurtherProofs.Orbifold.cylinderRotor`: this frame, as unit quaternions.

## Main results

* `FurtherProofs.Orbifold.MetricFrame.isSmoothAt_cylinderRotor`: the frame is smooth.
* `FurtherProofs.Orbifold.cylinderRotor_eq`: on a cylinder it is that of the slice.
-/

open scoped Manifold ContDiff Topology Quaternion Matrix
open Set Filter Metric

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace
open InstantonKnot (cylinderTurn cylinderTurn_mem quaternionTurn_cylinderTurn rotationPart
  rotationPart_eq rotationPart_mem)
open PropertyP (quaternionTurn selfDualTurn)

/-! ### Matrices -/

private theorem posDef_cylinderTurn {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.PosDef) :
    (cylinderTurn P).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun v hv => ?_
  · ext i j
    refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
    · simp
    · simp
    · simp
    · exact congrFun (congrFun hP.1 i) j
  · have h1 : star v ⬝ᵥ cylinderTurn P *ᵥ v =
        v 0 ^ 2 + star (v ∘ Fin.succ) ⬝ᵥ P *ᵥ (v ∘ Fin.succ) := by
      simp [dotProduct, Matrix.mulVec, Fin.sum_univ_succ, sq]
    rw [h1]
    by_cases h : v ∘ Fin.succ = 0
    · have h2 : v 0 ≠ 0 := fun h0 => hv (funext (Fin.cases h0 (congrFun h)))
      rw [h]
      simpa using (sq_nonneg _).lt_of_ne' (pow_ne_zero 2 h2)
    · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (hP.dotProduct_mulVec_pos h)

/-- The rotation in the polar decomposition on a cylinder. -/
private theorem rotationPart_cylinderTurn {n : ℕ} {B : Matrix (Fin n) (Fin n) ℝ} (hB : 0 < B.det) :
    rotationPart (cylinderTurn B) = cylinderTurn (rotationPart B) := by
  refine rotationPart_eq (cylinderTurn_mem (rotationPart_mem B)) ?_
  convert posDef_cylinderTurn (InstantonKnot.posDef_transpose_rotationPart_mul hB) using 1
  ext i j
  refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_succ]

private theorem rotationPart_self {n : ℕ} {R : Matrix (Fin n) (Fin n) ℝ}
    (hR : R ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ) : rotationPart R = R :=
  rotationPart_eq hR (by
    rw [(Matrix.mem_orthogonalGroup_iff' _ _).1 (Matrix.mem_specialOrthogonalGroup_iff.1 hR).1]
    exact .one)

private theorem selfDualTurn_mem {R : Matrix (Fin 4) (Fin 4) ℝ}
    (hR : R ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ) :
    selfDualTurn R ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  refine Matrix.mem_specialOrthogonalGroup_iff.2 ⟨PropertyP.selfDualTurn_mem_orthogonalGroup hR, ?_⟩
  obtain ⟨h1, h2⟩ := Matrix.mem_specialOrthogonalGroup_iff.1 hR
  have h3 := congrFun (congrFun ((Matrix.mem_orthogonalGroup_iff (Fin 4) ℝ).1 h1) 0) 0
  rw [PropertyP.det_selfDualTurn, h2, mul_one]
  exact h3

/-- Rotations act on the functions and self-dual two-forms by conjugations. -/
private theorem rotor_selfDualTurn {R : Matrix (Fin 4) (Fin 4) ℝ}
    (hR : R ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ) (q : ℍ[ℝ]) :
    rotor (selfDualTurn R) * q * (rotor (selfDualTurn R))⁻¹ = quaternionTurn R q := by
  have h := selfDualTurn_mem hR
  rw [rotor_conj, rotationPart_self h, quaternionTurn_cylinderTurn h]
  refine Quaternion.ext _ _ rfl ?_ ?_ ?_ <;>
    simp [quaternionTurn, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

private theorem selfDualTurn_cylinderTurn (R : Matrix (Fin 3) (Fin 3) ℝ) :
    selfDualTurn (cylinderTurn R) = R := by
  ext i j
  simp [selfDualTurn, PropertyP.minor]

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*}
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N]
  [ChartedSpace H' N] [IsManifold I' ∞ N] {n : ℕ}

/-- The derivative of a map of the slices with a translation in time. -/
private theorem derivMatrix_translate (T' : InstantonKnot.MetricFrame I' N n)
    (T : InstantonKnot.MetricFrame I M n) {r : N → M} (a : ℝ) {p : ℝ × N}
    (hr : MDifferentiableAt I' I r p.2) :
    MDifferentiableAt (𝓘(ℝ, ℝ).prod I') (𝓘(ℝ, ℝ).prod I) (fun p : ℝ × N => (p.1 + a, r p.2)) p ∧
    T'.cylinder.derivMatrix T.cylinder (fun p => (p.1 + a, r p.2)) p =
      cylinderTurn (T'.derivMatrix T r p.2) := by
  have h1 : DifferentiableAt ℝ (· + a) p.1 := differentiableAt_id.add_const a
  have h2 : MDifferentiableAt (𝓘(ℝ, ℝ).prod I) (𝓘(ℝ, ℝ).prod I)
      (Prod.map (· + a) id : ℝ × M → ℝ × M) (Prod.map id r p) :=
    h1.mdifferentiableAt.prodMap mdifferentiableAt_id
  have h3 : MDifferentiableAt (𝓘(ℝ, ℝ).prod I') (𝓘(ℝ, ℝ).prod I) (Prod.map id r) p :=
    mdifferentiableAt_id.prodMap hr
  refine ⟨h2.comp p h3, (InstantonKnot.MetricFrame.derivMatrix_comp (T' := T.cylinder) h2
    h3).trans ?_⟩
  rw [T'.derivMatrix_prodMap T hr, T.derivMatrix_prodMap_id h1, deriv_add_const, deriv_id'']
  refine (congrArg _ ?_).trans (mul_one _)
  ext i j
  refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j <;>
    simp [Matrix.one_apply, Matrix.diagonal_apply]

end

/-! ### The frame -/

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace I X]

/-- The unit quaternions by which the rotations act on the functions and self-dual two-forms that
turn the left-invariant frame of `ℝ × S³` to the frames of an orbifold over it. -/
def cylinderRotor (T : MetricFrame I X 4)
    (r : X → ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (x : X) : ℍ[ℝ] :=
  rotor (selfDualTurn (rotationPart
    (T.cover.derivMatrix sphereFrame.cylinder (r ∘ proj) (lift x))))

variable {r : X → ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}

/-- **Framings** of the functions and self-dual forms near a point where the map `r` is a local
diffeomorphism which keeps the orientation. -/
theorem MetricFrame.isSmoothAt_cylinderRotor (T : MetricFrame I X 4) {x : X}
    (hr : ∀ᶠ y in 𝓝 (lift x : Cover I X), ContMDiffAt I (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ (r ∘ proj) y ∧
      0 < (T.cover.derivMatrix sphereFrame.cylinder (r ∘ proj) y).det) (q : ℍ[ℝ]) :
    T.selfDualAlgebra.IsSmoothAt
      (fun y => cylinderRotor T r y * q * (cylinderRotor T r y)⁻¹) x := by
  have hm := T.cover.mem_source_index (lift x)
  set m := T.cover.index (lift x)
  set B := T.cover.derivMatrix sphereFrame.cylinder (r ∘ proj)
  have hR (y : Cover I X) := T.cover.turn_mem m y
  have h0 : cylinderTurn (1 : Matrix (Fin 3) (Fin 3) ℝ) = 1 := by
    ext i j
    refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j <;>
      simp [Matrix.one_apply, (Fin.succ_ne_zero _).symm]
  have h1 := InstantonKnot.contMDiffAt_rotationPart (f := fun y => T.cover.turn m y * B y)
    (contMDiffAt_turn_mul (S := sphereFrame.cylinder) (fun _ => ⟨(), mem_univ _, fun _ _ => h0⟩)
      T.cover (hr.mono fun _ h => h.1) hm) (by
        rw [Matrix.det_mul, (Matrix.mem_specialOrthogonalGroup_iff.1 (hR _)).2, one_mul]
        exact hr.self_of_nhds.2)
  refine (InstantonKnot.contMDiffAt_quaternionTurn h1 q).congr_of_eventuallyEq ?_
  filter_upwards [hr] with y hy
  have h2 : B (lift (proj y)) = B y := by
    have h := T.derivMatrix_move sphereFrame.cylinder (isMatched_base y) (by
      rw [move_base]
      exact hy.1.mdifferentiableAt (by simp))
    rwa [move_base, eq_comm] at h
  have h3 : rotationPart (T.cover.turn m y * B y) = T.cover.turn m y * rotationPart (B y) := by
    simpa using InstantonKnot.rotationPart_mul_mul hy.2 (hR y) (one_mem _)
  refine (T.cover.selfDualAlgebra_turn m y _).trans ?_
  rw [h3, InstantonKnot.quaternionTurn_mul_apply (hR y) (rotationPart_mem _),
    ← rotor_selfDualTurn (rotationPart_mem (B y)), ← h2]
  rfl

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {N : Type*}
  [TopologicalSpace N] [OrbifoldSpace I' N] {S : MetricFrame I' N 3}
  {r' : N → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} {T : MetricFrame I X 4}
  {j : OpenPartialHomeomorph (ℝ × N) X}

/-- **On a cylinder** the frame is that of the one-forms on the slice. -/
theorem cylinderRotor_eq (hr' : S.IsOverSphere r') (hj : S.cylinder.IsIdentification T j) {a : ℝ}
    (hr : ∀ p ∈ j.source, r (j p) = (p.1 + a, r' p.2)) {p : ℝ × N} (hp : p ∈ j.source)
    (hpr : (lift p.2 : Cover I' N) ∈ regular) :
    cylinderRotor T r (j p) = sphereRotor S r' p.2 := by
  obtain ⟨e, he⟩ := hj p hp
  have hs := he.symm
  have h1 : T.cover.derivMatrix S.cylinder.cover e.symm (lift (j p)) = 1 :=
    S.cylinder.cover.eq_of_sum_smul_frame_eq (x := e.symm (lift (j p))) fun i =>
      (InstantonKnot.MetricFrame.mfderiv_frame_eq_sum T.cover S.cylinder.cover e.symm _
        i).symm.trans ((hs.mfderiv_frame i hs.lift_mem_source (mem_insert _ _)).trans
          (by simp [Matrix.one_apply]))
  have h2 : e.symm (lift (j p)) = lift p := by
    have h := hs.apply_lift
    rwa [j.left_inv hp] at h
  have h3 : r ∘ proj =ᶠ[𝓝 (lift (j p))]
      (fun q : ℝ × Cover I' N => (q.1 + a, r' (proj q.2))) ∘ e.symm := by
    filter_upwards [e.open_target.mem_nhds hs.lift_mem_source] with z hz
    have h := he.proj_apply (e.map_target hz)
    rw [e.right_inv hz] at h
    rw [Function.comp_apply, h, hr _ (he.proj_mem_source (e.map_target hz))]
    rfl
  obtain ⟨h4, h5⟩ := hr' (lift p.2) hpr
  obtain ⟨h6, h7⟩ := derivMatrix_translate S.cover sphereFrame a (p := (p.1, lift p.2))
    (h4.mdifferentiableAt (by simp))
  rw [cylinderRotor, InstantonKnot.MetricFrame.derivMatrix_congr h3,
    InstantonKnot.MetricFrame.derivMatrix_comp (T' := S.cylinder.cover) (h2 ▸ h6)
      ((hs.contMDiffAt hs.lift_mem_source).mdifferentiableAt (by simp)), h1, h2, one_mul]
  refine (congrArg (fun B => rotor (selfDualTurn (rotationPart B))) h7).trans ?_
  rw [rotationPart_cylinderTurn h5, selfDualTurn_cylinderTurn]
  exact rotor_congr (rotationPart_self (rotationPart_mem _))

end FurtherProofs.Orbifold
