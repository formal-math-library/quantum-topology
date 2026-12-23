/-
Almost complex structures of bifolds as parts of two-forms on other orbifolds.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Official.EndsField
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.PulledForms

/-!
# Almost complex structures as parts of two-forms

The bifold of a cobordism is often a part of another four-orbifold.  A two-form on that orbifold
gives the almost complex structure of the cobordism if its pull-back has the same self-dual part, up
to positive factors.  Then it also gives the two-form of the orbifold with its ends.

## Main definition

* `FurtherProofs.Orbifold.Official.IsFieldFrom ho hA J T e a`: the almost complex structure `J` is
  the self-dual part of the pull-back of `a`.

## Main result

* `FurtherProofs.Orbifold.Official.BifoldEnds.Model.IsFormOf.isPartOf`
-/

open scoped Manifold ContDiff Matrix Quaternion
open Set InstantonWeb
open FarTopology.Excision (ComplexField OrbifoldField)
open FurtherProofs.InstantonKnot (fieldForm formMap formMap_apply formMap_formMap formProduct
  formProduct_formProduct mul_productMatrix productMatrix)
open FurtherProofs.PropertyP (rotated selfDual selfDual_rotated_eq valueTurn)

noncomputable section

namespace FurtherProofs.Orbifold.Official

/-- The product with the self-dual part of a two-form in another frame. -/
theorem mul_productMatrix_selfDual {M b : Matrix (Fin 4) (Fin 4) ℝ}
    (hM : M ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ) (hb : bᵀ = -b) :
    M * productMatrix (fieldForm (WithLp.toLp 2 (selfDual b))) =
      productMatrix (fieldForm (WithLp.toLp 2 (selfDual (M * b * Mᵀ)))) * M := by
  rw [mul_productMatrix hM]
  congr 2
  funext i
  refine Fin.cases ?_ (fun i => ?_) i
  · have h0 : fieldForm (WithLp.toLp 2 (selfDual b)) 0 = 0 := rfl
    show _ = (0 : ℝ)
    simp [valueTurn, Matrix.mulVec, dotProduct, Pi.single_apply, h0]
  · have h2 : rotated M b = M * b * Mᵀ := by
      funext i j
      simp only [rotated, Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul, smul_eq_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
    have h3 (i j : Fin 4) : b i j = -b j i := congrFun (congrFun hb j) i
    refine Eq.trans ?_ ((selfDual_rotated_eq hM h3 i).symm.trans (congrFun (congrArg _ h2) i))
    simp [valueTurn, Matrix.mulVec, dotProduct, Fin.sum_univ_succ (n := 3), fieldForm]

variable {W : Type} [TopologicalSpace W] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) W]
  [LindelofSpace W] [T2Space W] {R : Set W} {A : BifoldAtlas 4 (𝓡 4) W R} {g : BifoldMetric A}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {Z : Type*} [TopologicalSpace Z]
  [OrbifoldSpace I Z]

/-- The almost complex structure `J` is the self-dual part of the pull-back of the two-form `a`
along `e`, up to positive factors: its action on one-forms is the product with this part. -/
def IsFieldFrom (ho : A.IsOriented) (hA : ∀ i, Convex ℝ (A.domain i)) (J : ComplexField g)
    (T : MetricFrame I Z 4) (e : OpenPartialHomeomorph (Bifold A) Z)
    (a : Z → Matrix (Fin 4) (Fin 4) ℝ) : Prop :=
  ∀ x ∈ e.source, ∃ b, IsPulledBackAt (metricFrame g ho hA) T e a x b ∧ ∀ u : FrameOneForm A,
    toForm g hA (J.oneFormI u) x =
      -formProduct ℍ[ℝ] (fieldForm (WithLp.toLp 2 (selfDual b))) (toForm g hA u x)

variable {ho : A.IsOriented} {hA : ∀ i, Convex ℝ (A.domain i)} {J : ComplexField g}
  {T : MetricFrame I Z 4} {e : OpenPartialHomeomorph (Bifold A) Z}
  {a : Z → Matrix (Fin 4) (Fin 4) ℝ}

/-- Two-forms with the pull-back `a` give the same almost complex structure. -/
theorem IsFieldFrom.trans {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [FiniteDimensional ℝ E'] {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
    {Z' : Type*} [TopologicalSpace Z'] [OrbifoldSpace I' Z'] {T' : MetricFrame I' Z' 4}
    {i : OpenPartialHomeomorph Z Z'} {a' : Z' → Matrix (Fin 4) (Fin 4) ℝ}
    (h : IsFieldFrom ho hA J T e a) (hi : ∀ x ∈ i.source, IsPulledBackAt T T' i a' x (a x)) :
    IsFieldFrom ho hA J T' (e.trans i) a' := fun x hx => by
  obtain ⟨b, hb, hJ⟩ := h x hx.1
  exact ⟨b, hb.trans (hi _ hx.2), hJ⟩

variable {κ : Type*} {P : BifoldBundle A} {N : κ → BifoldSlice} {ε ρ : κ → ℝ}
  {D : BifoldEnds g P N ε ρ} {S : ∀ e, SliceTerm (N e).quaternions} {δ : ℝ} {m : D.Model ho hA S δ}
  {ξ : ∀ e, OrbifoldField (N e).metric} [MeasurableSpace W] [BorelSpace W] {w : m.bundle.TwoForm}

/-- **The two-form of the almost complex structure** is the self-dual part of the pull-back of
`a`. -/
theorem BifoldEnds.Model.IsFormOf.isPartOf (h : m.IsFormOf J ξ w) (hJ : IsFieldFrom ho hA J T e a)
    (ha : ∀ x, (a x)ᵀ = -a x) : w.IsPartOf T e a := by
  intro x hx
  obtain ⟨b, hb, hJ⟩ := hJ x hx
  obtain ⟨f, V, C, c, hf⟩ := m.isBundleMap.exists_lift (mem_univ x)
  have hM := m.isBundleMap.mem_specialOrthogonalGroup m.isIsometry (mem_univ x)
  have hbT : bᵀ = -b := by
    obtain ⟨d, -, r, hr, h1⟩ := hb
    have h2 : r • bᵀ = -(r • b) := by
      rw [← Matrix.transpose_smul, h1]
      simp [Matrix.transpose_mul, ha, Matrix.mul_assoc]
    rwa [← smul_neg, smul_right_inj hr.ne'] at h2
  refine ⟨m.matrix x * b * (m.matrix x)ᵀ, ?_, ?_⟩
  · have h1 : IsPulledBackAt m.frame (metricFrame g ho hA) (.refl (Bifold A)) (fun _ => b) x
        (m.matrix x * b * (m.matrix x)ᵀ) :=
      ⟨f, hf.toIsLift, 1, one_pos, by rw [one_smul, hf.derivMatrix_eq]⟩
    have h2 := h1.trans hb
    rwa [OpenPartialHomeomorph.refl_trans] at h2
  set v : PiLp 2 fun _ : Fin 3 => ℝ := WithLp.toLp 2 (selfDual (m.matrix x * b * (m.matrix x)ᵀ))
  have hv : m.matrix x * productMatrix (fieldForm (WithLp.toLp 2 (selfDual b))) =
      productMatrix (fieldForm v) * m.matrix x := mul_productMatrix_selfDual hM hbT
  obtain ⟨u, hu⟩ : ∃ u, m.read u x ≠ 0 := by
    let q : ℍ[ℝ] := ⟨0, 1, 0, 0⟩
    refine ⟨ofForm g hA P fun _ => WithLp.toLp 2 fun _ => q, fun h => ?_⟩
    have h1 := congrArg (formMap (m.matrix x)ᵀ (m.turn x : ℍ[ℝ] →L[ℝ] ℍ[ℝ])) h
    rw [BifoldEnds.Model.read, formMap_formMap, map_zero, toForm_ofForm g hA P fun _ _ => rfl,
      (Matrix.mem_orthogonalGroup_iff' (Fin 4) ℝ).1 (Matrix.mem_specialOrthogonalGroup_iff.1 hM).1]
      at h1
    simpa [formMap_apply, Matrix.one_apply, q] using congrArg (fun a => (a 0).imI) h1
  suffices h1 : fieldForm v - fieldForm (w.toFun x) = 0 from fun i =>
    sub_eq_zero.1 (congrArg (fun a : PiLp 2 fun _ : Fin 4 => ℝ => a i.succ) h1)
  have h1 : formProduct ℍ[ℝ] (fieldForm v - fieldForm (w.toFun x)) (m.read u x) = 0 := by
    rw [map_sub, LinearMap.sub_apply, sub_eq_zero, ← neg_inj, ← h.read_oneFormI]
    exact ((congrArg _ (hJ u)).trans (formMap_formProduct hv _ _)).symm
  have h2 := formProduct_formProduct (w := fieldForm v - fieldForm (w.toFun x)) (sub_self _)
    (m.read u x)
  rw [h1, map_zero, eq_comm, neg_eq_zero, smul_eq_zero] at h2
  simpa using h2.resolve_right hu

end FurtherProofs.Orbifold.Official
