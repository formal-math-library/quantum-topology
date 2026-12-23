/-
The quantum moment ideal at the stable points, from the simple ones.
-/
import Canon.Lemmas.FurtherProofs.QuiverAzumaya.SimplePoints.DeterminantTrick
import Canon.Lemmas.FurtherProofs.QuiverAzumaya.SimplePoints.NearbyPoints
import Mathlib.Topology.Instances.Matrix

/-!
# The quantum moment ideal at the stable points

The reduction of `D_q(Mat(Q, d))°` at the fibre of a `θ`-stable point is not zero if it is not zero
at the fibres of the simple points, for all scalars that satisfy the constraint.

## Main results

* `FurtherProofs.QuiverAzumaya.one_notMem_of_isStablePoint`: the reduction to simple points.
-/

noncomputable section

open Matrix Filter Topology

namespace FurtherProofs.QuiverAzumaya

open QuantumGroup SourceTargetQuiver ShortProofs.QuiverStability ShortProofs.QuiverFinite
  DetLocalizedQuantumQuiverAlgebra

variable {Q : SourceTargetQuiver.{0, 0}} [DecidableEq Q.I₀] [Fintype Q.I₁] [LinearOrder Q.I₁]
  {d : Q.I₀ → ℕ} {q : ℂˣ} {ℓ : ℕ} (hℓ : Odd ℓ) (hℓ1 : 1 < ℓ) (hq : IsPrimitiveRoot (q : ℂ) ℓ)

/-- The left ideal of a point over the quantum moment ideal. -/
def pointIdeal (ξ : Q.I₀ → ℂˣ) (x : FramedCoordinateRing ℂ Q d →ₐ[ℂ] ℂ) :
    Submodule (DetLocalizedQuantumQuiverAlgebra q Q d) (DetLocalizedQuantumQuiverAlgebra q Q d) :=
  reductionIdeal q ξ ⊔ Submodule.span _ (frobeniusEmbedding Q d hℓ hℓ1 hq '' {z | x z = 0})

/-- A function outside the maximal ideal of a point, in the quantum moment ideal through the
Frobenius embedding, puts one in the left ideal of the point. -/
theorem one_mem_pointIdeal {ξ : Q.I₀ → ℂˣ} {x : FramedCoordinateRing ℂ Q d →ₐ[ℂ] ℂ}
    {w : FramedCoordinateRing ℂ Q d} (hw : frobeniusEmbedding Q d hℓ hℓ1 hq w ∈ reductionIdeal q ξ)
    (hx : x w ≠ 0) : 1 ∈ pointIdeal hℓ hℓ1 hq ξ x := by
  have h₁ : frobeniusEmbedding Q d hℓ hℓ1 hq (algebraMap ℂ _ (x w) - w) ∈
      pointIdeal hℓ hℓ1 hq ξ x :=
    Submodule.mem_sup_right (Submodule.subset_span ⟨_, by simp, rfl⟩)
  have h₂ := add_mem h₁ (Submodule.mem_sup_left hw)
  rw [← map_add, sub_add_cancel, AlgHom.commutes] at h₂
  have h₃ := Submodule.smul_mem _ (algebraMap ℂ (DetLocalizedQuantumQuiverAlgebra q Q d) (x w)⁻¹) h₂
  rwa [smul_eq_mul, ← map_mul, inv_mul_cancel₀ hx, map_one] at h₃

variable (q) in
/-- The generators of the quantum moment ideal. -/
def momentGenerator (ξ : Q.I₀ → ℂˣ) (k : Σ v, Fin (d v) × Fin (d v)) :
    DetLocalizedQuantumQuiverAlgebra q Q d :=
  (DetLocalizedQuantumQuiverAlgebra.momentMap q Q d k.1 - (ξ k.1 : ℂ) •
    (1 : Matrix (Fin (d k.1)) (Fin (d k.1)) (DetLocalizedQuantumQuiverAlgebra q Q d))) k.2.1 k.2.2

variable (q) in
/-- The entries of the identity matrices. -/
def unitEntry (k : Σ v, Fin (d v) × Fin (d v)) : DetLocalizedQuantumQuiverAlgebra q Q d :=
  (1 : Matrix (Fin (d k.1)) (Fin (d k.1)) (DetLocalizedQuantumQuiverAlgebra q Q d)) k.2.1 k.2.2

theorem reductionIdeal_eq_span (ξ : Q.I₀ → ℂˣ) :
    reductionIdeal (d := d) q ξ = Submodule.span (DetLocalizedQuantumQuiverAlgebra q Q d)
      (Set.range (momentGenerator q ξ)) := by
  refine congrArg _ (Set.ext fun z => ⟨?_, ?_⟩)
  · rintro ⟨v, i, j, rfl⟩
    exact ⟨⟨v, i, j⟩, rfl⟩
  · rintro ⟨⟨v, i, j⟩, rfl⟩
    exact ⟨v, i, j, rfl⟩

/-- The generators for other scalars. -/
theorem momentGenerator_eq_sub (ξ ξ' : Q.I₀ → ℂˣ) (k : Σ v, Fin (d v) × Fin (d v)) :
    momentGenerator q ξ' k = momentGenerator q ξ k - ((ξ' k.1 : ℂ) - ξ k.1) • unitEntry q k := by
  have h : ∀ {A : Type} [Ring A] [Algebra ℂ A] (μ u : A) (r r' : ℂ),
      μ - r' • u = μ - r • u - (r' - r) • u := fun μ u r r' => by
    rw [sub_smul]
    abel
  exact h _ _ _ _

/-- The functions of the determinant trick for the quantum moment ideals near given scalars. -/
theorem exists_det_mem_reductionIdeal [Fintype Q.I₀] {ξ : Q.I₀ → ℂˣ}
    {x : FramedCoordinateRing ℂ Q d →ₐ[ℂ] ℂ} (h : 1 ∈ pointIdeal hℓ hℓ1 hq ξ x) :
    ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι) (n : Matrix ι ι (FramedCoordinateRing ℂ Q d))
      (c : (Σ v, Fin (d v) × Fin (d v)) → Matrix ι ι (FramedCoordinateRing ℂ Q d)),
      (∀ i j, x (n i j) = 0) ∧ ∀ ξ' : Q.I₀ → ℂˣ, frobeniusEmbedding Q d hℓ hℓ1 hq
        (1 - n - ∑ k, ((ξ' k.1 : ℂ) - ξ k.1) • c k).det ∈ reductionIdeal q ξ' := by
  classical
  have hc : ∀ (z : FramedCoordinateRing ℂ Q d) (a : DetLocalizedQuantumQuiverAlgebra q Q d),
      frobeniusEmbedding Q d hℓ hℓ1 hq z * a = a * frobeniusEmbedding Q d hℓ hℓ1 hq z := fun z a =>
    (Subalgebra.mem_center_iff.1 (frobeniusEmbedding_mem_center Q d hℓ hℓ1 hq z) a).symm
  let := (frobeniusEmbedding Q d hℓ hℓ1 hq).toRingHom.toAlgebra' hc
  obtain ⟨m, hm⟩ := exists_span_frobeniusEmbedding hℓ hℓ1 hq hc
  have h' := h
  rw [pointIdeal, reductionIdeal_eq_span] at h'
  obtain ⟨n, c, hn, hdet⟩ := exists_det_mem_span hm _ (unitEntry q) (RingHom.ker x.toRingHom) h'
  refine ⟨_, inferInstance, inferInstance, n, c, hn, fun ξ' => ?_⟩
  have h₁ := hdet fun k => algebraMap ℂ _ ((ξ' k.1 : ℂ) - ξ k.1)
  have h₂ : ∀ (r : ℂ) (a : DetLocalizedQuantumQuiverAlgebra q Q d),
      algebraMap ℂ (FramedCoordinateRing ℂ Q d) r • a = r • a := fun r a => by
    rw [Algebra.smul_def, Algebra.smul_def]
    exact congrArg (· * a) ((frobeniusEmbedding Q d hℓ hℓ1 hq).commutes r)
  simp only [h₂, ← momentGenerator_eq_sub ξ ξ'] at h₁
  rw [reductionIdeal_eq_span]
  simp only [algebraMap_smul] at h₁
  exact h₁

section Determinant

variable [Fintype Q.I₀] {ι : Type} [Fintype ι] [DecidableEq ι]
  (n : Matrix ι ι (FramedCoordinateRing ℂ Q d))
  (c : (Σ v, Fin (d v) × Fin (d v)) → Matrix ι ι (FramedCoordinateRing ℂ Q d)) (ξ : Q.I₀ → ℂˣ)

/-- The determinant of the determinant trick in the coordinates of a point and of the scalars. -/
def determinantAt (p : (Q.Entry d → ℂ) × (Q.I₀ → ℂ)) : ℂ :=
  (Matrix.of fun i j => (1 : Matrix ι ι ℂ) i j - evaluation (n i j) p.1 -
    ∑ k, (p.2 k.1 - ξ k.1) * evaluation (c k i j) p.1).det

omit [LinearOrder Q.I₁] in
theorem apply_det_eq_determinantAt (x : FramedCoordinateRing ℂ Q d →ₐ[ℂ] ℂ) (ξ' : Q.I₀ → ℂˣ) :
    x (1 - n - ∑ k, ((ξ' k.1 : ℂ) - ξ k.1) • c k).det =
      determinantAt n c ξ (coordinates x, fun v => (ξ' v : ℂ)) := by
  rw [AlgHom.map_det, determinantAt]
  refine congrArg Matrix.det (Matrix.ext fun i j => ?_)
  simp only [AlgHom.mapMatrix_apply, Matrix.map_apply, Matrix.sub_apply, Matrix.sum_apply,
    Matrix.smul_apply, map_sub, map_sum, map_smul, smul_eq_mul, Matrix.of_apply,
    evaluation_coordinates, Matrix.one_apply]
  split_ifs <;> simp

omit [LinearOrder Q.I₁] in
theorem continuousAt_determinantAt (x : FramedCoordinateRing ℂ Q d →ₐ[ℂ] ℂ) (η : Q.I₀ → ℂ) :
    ContinuousAt (determinantAt n c ξ) (coordinates x, η) := by
  have h : ∀ z : FramedCoordinateRing ℂ Q d,
      ContinuousAt (fun p : (Q.Entry d → ℂ) × (Q.I₀ → ℂ) => evaluation z p.1) (coordinates x, η) :=
    fun z => ContinuousAt.comp (f := fun p : (Q.Entry d → ℂ) × (Q.I₀ → ℂ) => p.1)
      (x := (coordinates x, η)) (analyticAt_evaluation z x).continuousAt continuousAt_fst
  refine (continuous_id.matrix_det).continuousAt.comp ?_
  refine continuousAt_pi.2 fun i => continuousAt_pi.2 fun j => ?_
  refine (continuousAt_const.sub (h _)).sub (tendsto_finsetSum _ fun k _ => ?_)
  exact (((continuous_apply k.1).continuousAt.comp continuousAt_snd).sub continuousAt_const).mul
    (h _)

end Determinant

/-- **From the simple points to the stable ones**: if, for all scalars that satisfy the constraint,
the left ideals of the simple points of the fibre are proper, then so are those of the `θ`-stable
points. -/
theorem one_notMem_of_isStablePoint [Fintype Q.I₀]
    (h : ∀ ξ : Q.I₀ → ℂˣ, ∏ v, ξ v ^ d v = q ^ (2 * ∑ e, d (Q.s e) * d (Q.t e)) →
      ∀ x : FramedCoordinateRing ℂ Q d →ₐ[ℂ] ℂ, (∀ y ∈ reductionFibre ℓ ξ, x y = 0) →
        FramedCoordinateRing.IsStablePoint 0 x → 1 ∉ pointIdeal hℓ hℓ1 hq ξ x)
    {θ : Q.I₀ → ℤ} {ξ : Q.I₀ → ℂˣ}
    (hξ : ∏ v, ξ v ^ d v = q ^ (2 * ∑ e, d (Q.s e) * d (Q.t e)))
    {x : FramedCoordinateRing ℂ Q d →ₐ[ℂ] ℂ} (hx : ∀ y ∈ reductionFibre ℓ ξ, x y = 0)
    (hs : FramedCoordinateRing.IsStablePoint θ x) : 1 ∉ pointIdeal hℓ hℓ1 hq ξ x := by
  intro h₁
  obtain ⟨ι, _, _, n, c, hn, hdet⟩ := exists_det_mem_reductionIdeal hℓ hℓ1 hq h₁
  have h₂ : determinantAt n c ξ (coordinates x, fun v => (ξ v : ℂ)) ≠ 0 := by
    have : determinantAt n c ξ (coordinates x, fun v => (ξ v : ℂ)) =
        (1 : Matrix ι ι ℂ).det := congrArg Matrix.det (Matrix.ext fun i j => by
      simp [evaluation_coordinates, hn])
    simp [this]
  obtain ⟨x', ξ', hU, hprod, hx', hs'⟩ := exists_simplePoint_mem (by omega) hs hx
    ((continuousAt_determinantAt n c ξ x _).eventually_ne h₂)
  refine h ξ' (hprod.trans hξ) x' hx' hs' (one_mem_pointIdeal hℓ hℓ1 hq (hdet ξ') ?_)
  rw [apply_det_eq_determinantAt]
  exact hU

end FurtherProofs.QuiverAzumaya

end
