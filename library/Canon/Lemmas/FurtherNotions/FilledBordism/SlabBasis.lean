import Canon.Lemmas.FurtherNotions.FilledBordism.Cylinder
import Canon.Lemmas.FurtherNotions.FilledBordism.PositiveBasis

/-!
# Bases of the tangent spaces of the product with a line

Positive bases with orthonormal images of the tangent spaces of an embedded oriented manifold, and
their extension to the product with a line.

## Main results

* `FurtherNotions.exists_orthonormal_orientation_eq`: an immersed oriented manifold has positive bases
  with orthonormal images.
* `FurtherNotions.exists_basis_cons`, `FurtherNotions.orthonormal_slabMap`: a negative vector of the line
  may be put in front.
-/

open Bundle Module Set Topology Filter CategoryTheory Opposite Simplicial HigherBord
open scoped Manifold ContDiff Matrix

noncomputable section

namespace FurtherNotions

theorem extendZero_zero (r : ℕ) : extendZero r 0 = 0 :=
  funext fun i => by simp [extendZero]

/-- The inner product of two vectors of `ℝ^r × ℝ^d`. -/
theorem inner_euclid {r d : ℕ} (v w : (Fin r → ℝ) × (Fin d → ℝ)) :
    inner ℝ (euclid r d v) (euclid r d w) = ∑ i, v.1 i * w.1 i + ∑ i, v.2 i * w.2 i := by
  rw [PiLp.inner_apply, Fintype.sum_sum_type]
  exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ => mul_comm _ _)
    (Finset.sum_congr rfl fun i _ => mul_comm _ _)

/-- A unit vector in the last direction followed by an orthonormal family of vectors of `ℝ^r` is
orthonormal. -/
theorem orthonormal_cons {r n : ℕ} {w : Fin n → Fin r → ℝ}
    (hw : Orthonormal ℝ fun i => euclid r (n + 1) (w i, 0)) :
    Orthonormal ℝ fun i => euclid r (n + 1)
      (Fin.cons (α := fun _ => (Fin r → ℝ) × (Fin (n + 1) → ℝ)) (0, Pi.single (Fin.last n) (-1))
        (fun i => (w i, 0)) i) := by
  rw [orthonormal_iff_ite] at hw ⊢
  intro i j
  induction i using Fin.cases with
  | zero =>
    induction j using Fin.cases with
    | zero =>
      rw [Fin.cons_zero, inner_euclid, if_pos rfl, Finset.sum_eq_single (Fin.last n)]
      · simp
      · intro k _ hk
        simp [Pi.single_eq_of_ne hk]
      · simp
    | succ j =>
      rw [Fin.cons_zero, Fin.cons_succ, inner_euclid, if_neg (Fin.succ_ne_zero j).symm]
      simp
  | succ i =>
    induction j using Fin.cases with
    | zero =>
      rw [Fin.cons_zero, Fin.cons_succ, inner_euclid, if_neg (Fin.succ_ne_zero i)]
      simp
    | succ j =>
      rw [Fin.cons_succ, Fin.cons_succ, hw]
      simp

section Basis

variable {n : ℕ} {H : Type} [TopologicalSpace H]
  {IM : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin n)) H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold IM ∞ M] {r : ℕ}
  {u : M → Fin r → ℝ}

/-- The tangent spaces of an immersed oriented manifold have positive bases with orthonormal
images. -/
theorem exists_orthonormal_orientation_eq [NeZero n] (o : Manifold.Orientation IM M)
    (hu : ContMDiff IM 𝓘(ℝ, Fin r → ℝ) ∞ u)
    (hd : ∀ x, Function.Injective (mfderiv IM 𝓘(ℝ, Fin r → ℝ) u x)) (d : ℕ) (x : M) :
    ∃ b : Basis (Fin n) ℝ (TangentSpace IM x),
      (b.reindex (finCongr finrank_euclideanSpace_fin.symm)).orientation = o.toFun x ∧
      Orthonormal ℝ fun i => euclid r d (mfderiv IM 𝓘(ℝ, Fin r → ℝ) u x (b i), 0) := by
  let e : (Fin r → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin r ⊕ Fin d) :=
    (euclid r d).toContinuousLinearMap.comp (ContinuousLinearMap.inl ℝ _ _)
  have he : Function.Injective e := (euclid r d).injective.comp LinearMap.inl_injective
  let L : ∀ x : M, TangentSpace IM x →ₗ[ℝ] EuclideanSpace ℝ (Fin r ⊕ Fin d) := fun x =>
    e.toLinearMap.comp (mfderiv IM 𝓘(ℝ, Fin r → ℝ) u x).toLinearMap
  obtain ⟨U, s, -, hx, -, hs⟩ := FusionFieldTheory.EmbeddedFrames.exists_continuousOn_frame (o := o)
    (L := L) (fun x => he.comp (hd x)) (e.continuous.comp
      ((continuous_snd.comp (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, Fin r → ℝ)).continuous).comp
        (hu.continuous_tangentMap (by simp)))) x
  obtain ⟨hs, b, hb, hbs⟩ := hs x hx
  exact ⟨b, hb, (congrArg (Orthonormal ℝ) (funext hbs)).mpr hs⟩

/-- A negative vector of the line followed by a positive basis of a tangent space of `M` is a
positive basis for the reversed line times `M`. -/
theorem exists_basis_cons (o : Manifold.Orientation IM M) (z : ℝ × M)
    (b : Basis (Fin n) ℝ (TangentSpace IM z.2))
    (hb : (b.reindex (finCongr finrank_euclideanSpace_fin.symm)).orientation = o.toFun z.2) :
    ∃ B : Basis (Fin (n + 1)) ℝ (TangentSpace (𝓘(ℝ, ℝ).prod IM) z),
      (B.reindex (finCongr (finrank_real_prod_euclideanSpace n).symm)).orientation =
        ((-Manifold.lineOrientation).prod o).toFun z ∧
      B 0 = ((-1 : ℝ), (0 : EuclideanSpace ℝ (Fin n))) ∧
      ∀ i : Fin n, B i.succ = ((0 : ℝ), b i) := by
  let l : Basis (Fin 1) ℝ ℝ := (Basis.singleton (Fin 1) ℝ).unitsSMul fun _ => -1
  have hl : (l.reindex (finCongr (finrank_self ℝ).symm)).orientation =
      (-Manifold.lineOrientation).toFun z.1 := by
    rw [Basis.orientation_reindex, Basis.orientation_unitsSMul, Fin.prod_univ_one, inv_neg_one,
      Module.Ray.units_smul_of_neg _ (by simp)]
    refine (Orientation.reindex_neg _ _).trans (congrArg Neg.neg ?_)
    exact (Basis.orientation_reindex _ _).symm
  obtain ⟨B, hB, h0, hs⟩ := exists_basis_cons_prod (finrank_self ℝ) finrank_euclideanSpace_fin
    (finrank_real_prod_euclideanSpace n) l (b : Basis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)))
  exact ⟨B, hB.trans (congrArg₂ Orientation.prod hl hb),
    h0.trans (Prod.ext (by simp [l, Basis.unitsSMul_apply]) rfl), hs⟩

omit [IsManifold IM ∞ M] in
/-- The image of the basis of `exists_basis_cons` is orthonormal if that of the basis of the
tangent space of `M` is. -/
theorem orthonormal_slabMap (hu : ContMDiff IM 𝓘(ℝ, Fin r → ℝ) ∞ u) {z : ℝ × M}
    {b : Basis (Fin n) ℝ (TangentSpace IM z.2)}
    (hb : Orthonormal ℝ fun i => euclid r (n + 1) (mfderiv IM 𝓘(ℝ, Fin r → ℝ) u z.2 (b i), 0))
    {B : Basis (Fin (n + 1)) ℝ (TangentSpace (𝓘(ℝ, ℝ).prod IM) z)}
    (h0 : B 0 = ((-1 : ℝ), (0 : EuclideanSpace ℝ (Fin n))))
    (hs : ∀ i : Fin n, B i.succ = ((0 : ℝ), b i)) :
    Orthonormal ℝ fun i => euclid r (n + 1) (mfderiv (𝓘(ℝ, ℝ).prod IM)
      𝓘(ℝ, (Fin r → ℝ) × (Fin (n + 1) → ℝ)) (slabMap n u) z (B i)) := by
  have e0 : mfderiv (𝓘(ℝ, ℝ).prod IM) 𝓘(ℝ, (Fin r → ℝ) × (Fin (n + 1) → ℝ)) (slabMap n u) z (B 0) =
      ((0 : Fin r → ℝ), (Pi.single (Fin.last n) (-1) : Fin (n + 1) → ℝ)) := by
    rw [mfderiv_slabMap hu, h0]
    exact Prod.ext (map_zero _) rfl
  have es : ∀ i : Fin n, mfderiv (𝓘(ℝ, ℝ).prod IM) 𝓘(ℝ, (Fin r → ℝ) × (Fin (n + 1) → ℝ))
      (slabMap n u) z (B i.succ) =
        (mfderiv IM 𝓘(ℝ, Fin r → ℝ) u z.2 (b i), (0 : Fin (n + 1) → ℝ)) := fun i => by
    rw [mfderiv_slabMap hu, hs]
    exact Prod.ext rfl (Pi.single_zero _)
  refine (congrArg (Orthonormal ℝ) (funext fun i => congrArg (euclid r (n + 1)) ?_)).mpr
    (orthonormal_cons hb)
  induction i using Fin.cases with
  | zero => exact e0
  | succ i => exact es i

end Basis

end FurtherNotions
