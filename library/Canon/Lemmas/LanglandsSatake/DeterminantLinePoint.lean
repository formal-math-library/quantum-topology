import Canon.LanglandsStatement.Satake.DeterminantClass
import Canon.Lemmas.AlgebraicGeometry.Grassmannian.ExtendChart
import Canon.Lemmas.AlgebraicGeometry.Grassmannian.Representable
import Canon.Lemmas.LanglandsSatake.Pinning.PluckerPullback
import Canon.Lemmas.LanglandsStatement.Satake.AmbientInclusion
import Canon.Lemmas.LanglandsStatement.Satake.AmbientPoints

/-!
# The determinant line at points given by matrices

At the point of a family of matrices `M` the quotient of two Plücker coordinates is that of the
two maximal minors of `M`, so the cocycle of the determinant line is pulled back to
`det M_J' / det M_J`. The inclusion of a level in the next takes the point of `M` to that of `M`
with the new top slots added.

## Main results

* `LanglandsSatake.ambientPoint_appLE_determinantCocycle`: the cocycle at a point.
* `LanglandsSatake.ambientPoint_ambientInclusion`: points in the next level.
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory Limits ClassicalLanglands LanglandsStatement

namespace LanglandsSatake

/-- At the point of a matrix the quotient of two Plücker coordinates is that of its minors. -/
theorem chartPoint_appLE_pluckerRatio {k : Type u} [CommRing k] {ι : Type u} {d : ℕ} {A : Type u}
    [CommRing A] [Algebra k A] (M : Matrix (Fin d) ι A) {J : Fin d → ι}
    (h : IsUnit (M.submatrix id J).det) (J' : Fin d → ι)
    (hle : (⊤ : (Spec (CommRingCat.of A)).Opens) ≤
      Grassmannian.chartPoint (k := k) M J h ⁻¹ᵁ pluckerChart k ι d J) :
    (Scheme.ΓSpecIso (CommRingCat.of A)).hom
        ((Grassmannian.chartPoint (k := k) M J h).appLE (pluckerChart k ι d J) ⊤ hle
          (pluckerRatio k ι d J J')) =
      (M.submatrix id J').det * Ring.inverse (M.submatrix id J).det := by
  rw [pluckerRatio, appLE_chartPoint M J h hle, Iso.inv_hom_id_apply]
  refine Eq.trans ?_ (congrArg (· * Ring.inverse (M.submatrix id J).det)
    (liftPoint_chartCoordinate_mul (k := k) M J J' h))
  rw [mul_assoc, Ring.mul_inverse_cancel _ h, mul_one]
  rfl


attribute [local instance] MatrixRealisation.isOpenImmersion_factorInjection

/-- A function moved along an open immersion and pulled back is read at a point through either
side. -/
theorem appLE_pullFun {Z P S : Scheme.{u}} (π : Z ⟶ S) (e : P ⟶ S) [IsOpenImmersion e]
    {T : Scheme.{u}} (p : T ⟶ Z) (q : T ⟶ P) (hpq : p ≫ π = q ≫ e) (D : P.Opens)
    (hp : ⊤ ≤ p ⁻¹ᵁ (π ⁻¹ᵁ (e ''ᵁ D))) (hq : ⊤ ≤ q ⁻¹ᵁ D) (s : Γ(P, D)) :
    p.appLE (π ⁻¹ᵁ (e ''ᵁ D)) ⊤ hp (pullFun π e D s) = q.appLE D ⊤ hq s := by
  obtain ⟨t, rfl⟩ := (ConcreteCategory.bijective_of_isIso (e.appIso D).hom).2 s
  show p.appLE _ ⊤ hp (π.app _ ((e.appIso D).inv ((e.appIso D).hom t))) = _
  rw [Iso.hom_inv_id_apply]
  show (π.app (e ''ᵁ D) ≫ p.appLE _ ⊤ hp) t = ((e.appIso D).hom ≫ q.appLE D ⊤ hq) t
  rw [Scheme.Hom.app_eq_appLE, Scheme.Hom.appLE_comp_appLE, Scheme.Hom.appIso_hom',
    Scheme.Hom.appLE_comp_appLE]
  congr 2
  simp only [hpq]

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] (ρ : MatrixRealisation k H)
  (j : Fin ρ.count) (N : ℕ)

/-- The point of a family of matrices lies in the chart of every invertible minor. -/
theorem ambientPoint_le_ambientChart {R : Type u} [CommRing R] [Algebra k R]
    {d : ρ.AmbientDim N} (M : ∀ i, Matrix (Fin (d i)) (ρ.Slots i N) R)
    (I : ∀ i, Fin (d i) → ρ.Slots i N) (h : ∀ i, IsUnit ((M i).submatrix id (I i)).det)
    {J : Fin (d j) → ρ.Slots j N} (hJ : IsUnit ((M j).submatrix id J).det) :
    ⊤ ≤ ρ.ambientPoint (K := k) N M I h ⁻¹ᵁ ρ.ambientChart j N ⟨ULift.up (d j), J⟩ := by
  have hpq : ρ.ambientPoint (K := k) N M I h ≫ ρ.factorProjection j N =
      Grassmannian.chartPoint (k := k) (M j) J hJ ≫ ρ.factorInjection j N (d j) :=
    (ρ.ambientPoint_factor N M I h j).trans
      (congrArg (· ≫ _) (Grassmannian.point_eq_point (M j) _ _ _ _ _ _))
  rw [MatrixRealisation.ambientChart, ← Scheme.Hom.comp_preimage, hpq, Scheme.Hom.comp_preimage,
    Scheme.Hom.preimage_image_eq, pluckerChart, Grassmannian.chartPoint_preimage_basicOpen]
  intro x _ hx
  exact x.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hx hJ)

/-- At the point of a family of matrices the cocycle of the determinant line is the quotient of
the minors. -/
theorem ambientPoint_appLE_determinantCocycle {R : Type u} [CommRing R] [Algebra k R]
    {d : ρ.AmbientDim N} (M : ∀ i, Matrix (Fin (d i)) (ρ.Slots i N) R)
    (I : ∀ i, Fin (d i) → ρ.Slots i N) (h : ∀ i, IsUnit ((M i).submatrix id (I i)).det)
    (J J' : Fin (d j) → ρ.Slots j N) (hJ : IsUnit ((M j).submatrix id J).det)
    (hle : ⊤ ≤ ρ.ambientPoint (K := k) N M I h ⁻¹ᵁ
      (ρ.ambientChart j N ⟨ULift.up (d j), J⟩ ⊓ ρ.ambientChart j N ⟨ULift.up (d j), J'⟩)) :
    (Scheme.ΓSpecIso (CommRingCat.of R)).hom ((ρ.ambientPoint (K := k) N M I h).appLE _ ⊤ hle
        (ρ.determinantCocycle j N ⟨ULift.up (d j), J⟩ ⟨ULift.up (d j), J'⟩)) =
      ((M j).submatrix id J').det * Ring.inverse ((M j).submatrix id J).det := by
  let p := ρ.ambientPoint (K := k) N M I h
  let q := Grassmannian.chartPoint (k := k) (M j) J hJ
  have hpq : p ≫ ρ.factorProjection j N = q ≫ ρ.factorInjection j N (d j) := by
    refine (ρ.ambientPoint_factor N M I h j).trans (congrArg (· ≫ _) ?_)
    exact Grassmannian.point_eq_point (M j) _ _ _ _ _ _
  have hq : ⊤ ≤ q ⁻¹ᵁ pluckerChart k (ρ.Slots j N) (d j) J := by
    rw [pluckerChart, Grassmannian.chartPoint_preimage_basicOpen]
    intro x _ hx
    exact x.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hx hJ)
  rw [← chartPoint_appLE_pluckerRatio (k := k) (M j) hJ J' hq]
  congr 1
  simp only [MatrixRealisation.determinantCocycle, dite_true]
  rw [← appLE_pullFun (ρ.factorProjection j N) (ρ.factorInjection j N (d j)) p q hpq _
    (hle.trans (p.preimage_mono inf_le_left)) hq]
  exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom
    (Scheme.Hom.map_appLE p hle (homOfLE inf_le_left).op)) _

/-- The columns of a minor of level `N` with the new top slots, as columns of level `N + 1`. -/
abbrev succColumns {i : Fin ρ.count} {d : ℕ} (J : Fin d → ρ.Slots i N) :
    Fin (d + ρ.size i) → ρ.Slots i (N + 1) :=
  ρ.slotInclusion i N ∘ Sum.map J id ∘ finSumFinEquiv.symm

/-- The minor on the old columns and the new top slots is the old minor. -/
theorem det_succColumns {R : Type u} [CommRing R] {i : Fin ρ.count} {d : ℕ}
    (M : Matrix (Fin d) (ρ.Slots i N) R) (J : Fin d → ρ.Slots i N) :
    ((Grassmannian.blockMatrix M (ρ.size i) * ρ.slotMatrix i N R).submatrix id
      (succColumns ρ N J)).det = (M.submatrix id J).det := by
  rw [show (Grassmannian.blockMatrix M (ρ.size i) * ρ.slotMatrix i N R).submatrix id
      (succColumns ρ N J) = (Grassmannian.blockMatrix M (ρ.size i)).submatrix id
        (Sum.map J id ∘ finSumFinEquiv.symm) from
    Matrix.ext fun a l => ρ.mul_slotMatrix_slotInclusion N R i _ a _,
    Grassmannian.det_blockMatrix_submatrix]

/-- The inclusion of a level in the next takes the point of `M` to that of `M` with the new top
slots added. -/
theorem ambientPoint_ambientInclusion {R : Type u} [CommRing R] [Algebra k R]
    {d : ρ.AmbientDim N} (M : ∀ i, Matrix (Fin (d i)) (ρ.Slots i N) R)
    (I : ∀ i, Fin (d i) → ρ.Slots i N) (h : ∀ i, IsUnit ((M i).submatrix id (I i)).det) :
    ρ.ambientPoint (K := k) N M I h ≫ (ρ.ambientInclusion N k).left =
      ρ.ambientPoint (K := k) (N + 1) (d := fun i => ⟨d i + ρ.size i, ρ.add_size_lt N i (d i)⟩)
        (fun i => Grassmannian.blockMatrix (M i) (ρ.size i) * ρ.slotMatrix i N R)
        (fun i => succColumns ρ N (I i))
        (fun i => (det_succColumns ρ N (M i) (I i)).symm ▸ h i) := by
  refine ρ.ambient_hom_ext (N + 1) ?_ fun i => ?_
  · rw [Category.assoc, Over.w, MatrixRealisation.ambientPoint_hom,
      MatrixRealisation.ambientPoint_hom]
  rw [Category.assoc, MatrixRealisation.ambientInclusion_factor, ← Category.assoc,
    MatrixRealisation.ambientPoint_factor, MatrixRealisation.ambientPoint_factor, Category.assoc,
    MatrixRealisation.latticeFactorι_factorInclusion, ← Category.assoc, ← Category.assoc]
  congr 1
  have hblock : IsUnit ((Grassmannian.blockMatrix (M i) (ρ.size i)).submatrix id
      (Sum.map (I i) id ∘ finSumFinEquiv.symm)).det := by
    rw [Grassmannian.det_blockMatrix_submatrix]; exact h i
  have hslot : (ρ.slotMatrix i N k).map (algebraMap k R) = ρ.slotMatrix i N R := by
    ext a b
    simp [MatrixRealisation.slotMatrix, apply_ite (algebraMap k R)]
  rw [Grassmannian.chartPoint_extend (M i) (I i) (h i) _ hblock,
    Grassmannian.chartPoint_substitution (RingHom.comp_id _) (ρ.slotMatrix i N k)
      (ρ.slotMatrix_rightInverse i N k) _ _ hblock (succColumns ρ N (I i))
      (by rw [hslot, det_succColumns]; exact h i)]
  simp only [hslot]

end LanglandsSatake

end
