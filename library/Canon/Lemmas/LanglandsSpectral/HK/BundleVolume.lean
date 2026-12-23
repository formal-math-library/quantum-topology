import Canon.Lemmas.Comodule.Dual
import Canon.Lemmas.LanglandsSpectral.HK.BundleSectionsBaseChange
import Canon.Lemmas.LanglandsSpectral.HK.Lattice.LengthDet

/-!
# Volumes of sections of an associated bundle of determinant one

For a torsor and a representation whose matrix of coefficients has determinant one the determinant
of the coordinates of `n` sections is invariant, so a function on the base.  These volumes are
alternating, satisfy Cramer's rule, generate the unit ideal over affine opens and commute with
comparisons along maps of torsors.

## Main definitions

* `LanglandsSpectral.bundleVolume`: the volume form.

## Main results

* `LanglandsSpectral.bundleVolume_smul_mem_span`: Cramer's rule.
* `LanglandsSpectral.bundleVolume_comparisonHom`
* `LanglandsSpectral.volumeIdeal_bundleVolume_eq_top`
-/

noncomputable section

universe u

open CategoryTheory Limits TensorProduct Opposite AlgebraicGeometry AlgebraicGeometry.SchemeTorsor
open ClassicalLanglands hiding associatedBundle
open ClassicalLanglands.SquareRoot (toTotal app_injective)

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LanglandsSpectral

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {Y Y' : Over (Spec (CommRingCat.of k))}
  (P : SchemeTorsor ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))) Y)
  {V : FDComod.{u, u} k H} {n : ℕ} (b : Module.Basis (Fin n) k V) {U : Y.left.Opens}

/-- The coordinates of a section in a basis of the representation, as functions on the torsor. -/
def sectionCoord (i : Fin n) :
    Γ(P.associatedBundle V, U) →+ totalSections Y.hom P.proj.left U where
  toFun s := TensorProduct.equivFinsuppOfBasisRight b
    (show equivariantSections Y.hom P.proj.left P.schemeAct P.schemeAct_proj V U from s).1 i
  map_zero' := by
    refine (congrArg (fun z => TensorProduct.equivFinsuppOfBasisRight b z i)
      (ZeroMemClass.coe_zero _)).trans ?_
    rw [map_zero, Finsupp.zero_apply]
  map_add' s t := by
    refine (congrArg (fun z => TensorProduct.equivFinsuppOfBasisRight b z i)
      (Submodule.coe_add _ _)).trans ?_
    rw [map_add, Finsupp.add_apply]

/-- Coordinates in a basis commute with multiplication by coefficients. -/
theorem coords_smul {A : Type u} [CommRing A] [Algebra k A] (a : A) (z : A ⊗[k] V) (i : Fin n) :
    TensorProduct.equivFinsuppOfBasisRight b (a • z) i =
      a * TensorProduct.equivFinsuppOfBasisRight b z i := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul x v => simp [smul_tmul']
  | add x y hx hy => simp only [smul_add, map_add, Finsupp.add_apply, hx, hy, mul_add]

/-- The coordinates are linear over the functions on the base. -/
theorem sectionCoord_smul (i : Fin n) (r : Γ(Y.left, U)) (s : Γ(P.associatedBundle V, U)) :
    sectionCoord P b i (r • s) = toTotal Y.hom P.proj.left U r * sectionCoord P b i s :=
  coords_smul b (toTotal Y.hom P.proj.left U r) _ i

/-- The coordinates of the twist of a tensor by the action. -/
theorem coords_actTwist (z : totalSections Y.hom P.proj.left U ⊗[k] V) (i : Fin n) :
    TensorProduct.equivFinsuppOfBasisRight b
        (actTwist Y.hom P.proj.left P.schemeAct P.schemeAct_proj V U z) i =
      ∑ j, actMap Y.hom P.proj.left P.schemeAct P.schemeAct_proj U
          (TensorProduct.equivFinsuppOfBasisRight b z j) *
        groupMap Y.hom P.proj.left U (FDComod.coeff V b i j) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy =>
    simp only [map_add, Finsupp.add_apply, hx, hy, ← Finset.sum_add_distrib, add_mul]
  | tmul a v =>
    conv_lhs => rw [← b.sum_repr v]
    simp only [tmul_sum, map_sum, Finsupp.finsetSum_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← smul_tmul, actTwist_tmul, coords_smul,
      TensorProduct.equivFinsuppOfBasisRight_apply_tmul_apply]
    refine congrArg (_ * ·) ?_
    simp only [evalCoact, LinearMap.comp_apply, FDComod.coact_basis, map_sum,
      LinearMap.lTensor_tmul, LinearEquiv.coe_coe, TensorProduct.comm_tmul,
      AlgHom.toLinearMap_apply, Finsupp.finsetSum_apply,
      TensorProduct.equivFinsuppOfBasisRight_apply_tmul_apply, Module.Basis.repr_self,
      Finsupp.single_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ,
      if_true]

/-- The pull back of a coordinate along the projection in those along the action. -/
theorem projMap_sectionCoord (i : Fin n) (s : Γ(P.associatedBundle V, U)) :
    projMap (H := H) Y.hom P.proj.left U (sectionCoord P b i s) =
      ∑ j, actMap Y.hom P.proj.left P.schemeAct P.schemeAct_proj U (sectionCoord P b j s) *
        groupMap Y.hom P.proj.left U (FDComod.coeff V b i j) := by
  classical
  let s' : equivariantSections Y.hom P.proj.left P.schemeAct P.schemeAct_proj V U := s
  refine Eq.trans ?_ (coords_actTwist P b s'.1 i)
  refine Eq.trans ?_ (congrArg (fun z => TensorProduct.equivFinsuppOfBasisRight b z i) s'.2)
  exact (coords_rTensor V b (projMap (H := H) Y.hom P.proj.left U).toLinearMap s'.1 i).symm

/-- The coordinates of sections as the rows of a matrix. -/
def coordMatrix (s : Fin n → Γ(P.associatedBundle V, U)) :
    Matrix (Fin n) (Fin n) (totalSections Y.hom P.proj.left U) :=
  Matrix.of fun l i => sectionCoord P b i (s l)

variable (hdet : (Matrix.of (FDComod.coeff V b)).det = 1)

include hdet in
/-- The determinant of the coordinates is invariant. -/
theorem projMap_det_coordMatrix (s : Fin n → Γ(P.associatedBundle V, U)) :
    projMap (H := H) Y.hom P.proj.left U (coordMatrix P b s).det =
      actMap Y.hom P.proj.left P.schemeAct P.schemeAct_proj U (coordMatrix P b s).det := by
  classical
  let π := P.proj.left
  have hmat : (coordMatrix P b s).map (projMap (H := H) Y.hom π U) =
      (coordMatrix P b s).map (actMap Y.hom π P.schemeAct P.schemeAct_proj U) *
        ((Matrix.of (FDComod.coeff V b)).map (groupMap Y.hom π U)).transpose := by
    ext l i
    simp only [Matrix.map_apply, Matrix.mul_apply, Matrix.transpose_apply, coordMatrix,
      Matrix.of_apply]
    exact projMap_sectionCoord P b i (s l)
  have h := congrArg Matrix.det hmat
  rwa [Matrix.det_mul, Matrix.det_transpose, ← AlgHom.mapMatrix_apply, ← AlgHom.map_det,
    ← AlgHom.mapMatrix_apply, ← AlgHom.map_det, ← AlgHom.mapMatrix_apply, ← AlgHom.map_det, hdet,
    map_one, mul_one] at h

/-- Functions on the base embed in those on the torsor. -/
theorem toTotal_injective : Function.Injective (toTotal Y.hom P.proj.left U) :=
  app_injective Y.hom P.proj.left P.schemeAct P.schemeAct_proj
    P.isTorsorAction.existsUnique_toTotal U

include hdet in
/-- The determinant of the coordinates comes from one function on the base. -/
theorem existsUnique_det_coordMatrix (s : Fin n → Γ(P.associatedBundle V, U)) :
    ∃! r, toTotal Y.hom P.proj.left U r = (coordMatrix P b s).det :=
  P.isTorsorAction.existsUnique_toTotal U _ (projMap_det_coordMatrix P b hdet s)

/-- The rows with one replaced are the updated matrix. -/
theorem coordMatrix_update (s : Fin n → Γ(P.associatedBundle V, U)) (l : Fin n)
    (x : Γ(P.associatedBundle V, U)) [DecidableEq (Fin n)] :
    coordMatrix P b (Function.update s l x) =
      (coordMatrix P b s).updateRow l fun i => sectionCoord P b i x := by
  ext a i
  rcases eq_or_ne a l with rfl | ha <;> simp [coordMatrix, *, Matrix.updateRow_apply]

/-- The determinant of the coordinates is additive in each section. -/
theorem det_coordMatrix_update_add (s : Fin n → Γ(P.associatedBundle V, U)) (l : Fin n)
    (x y : Γ(P.associatedBundle V, U)) [DecidableEq (Fin n)] :
    (coordMatrix P b (Function.update s l (x + y))).det =
      (coordMatrix P b (Function.update s l x)).det +
        (coordMatrix P b (Function.update s l y)).det := by
  simp only [coordMatrix_update, map_add]
  exact Matrix.det_updateRow_add _ l _ _

/-- The determinant of the coordinates is homogeneous in each section. -/
theorem det_coordMatrix_update_smul (s : Fin n → Γ(P.associatedBundle V, U)) (l : Fin n)
    (c : Γ(Y.left, U)) (x : Γ(P.associatedBundle V, U)) [DecidableEq (Fin n)] :
    (coordMatrix P b (Function.update s l (c • x))).det =
      toTotal Y.hom P.proj.left U c * (coordMatrix P b (Function.update s l x)).det := by
  simp only [coordMatrix_update, sectionCoord_smul]
  exact Matrix.det_updateRow_smul _ l _ _

/-- The function on the base under the determinant of the coordinates. -/
def volumeValue (s : Fin n → Γ(P.associatedBundle V, U)) : Γ(Y.left, U) :=
  (existsUnique_det_coordMatrix P b hdet s).choose

/-- The defining property of that function. -/
theorem toTotal_volumeValue (s : Fin n → Γ(P.associatedBundle V, U)) :
    toTotal Y.hom P.proj.left U (volumeValue P b hdet s) = (coordMatrix P b s).det :=
  (existsUnique_det_coordMatrix P b hdet s).choose_spec.1

/-- **The volume form** of sections of an associated bundle of determinant one. -/
def bundleVolume (U : Y.left.Opens) :
    Γ(P.associatedBundle V, U) [⋀^Fin n]→ₗ[Γ(Y.left, U)] Γ(Y.left, U) where
  toFun := volumeValue P b hdet
  map_update_add' s l x y := toTotal_injective P <| by
    rw [map_add, toTotal_volumeValue, toTotal_volumeValue, toTotal_volumeValue]
    convert det_coordMatrix_update_add P b s l x y
  map_update_smul' s l c x := toTotal_injective P <| by
    rw [smul_eq_mul, map_mul, toTotal_volumeValue, toTotal_volumeValue]
    convert det_coordMatrix_update_smul P b s l c x
  map_eq_zero_of_eq' s l l' h hne := toTotal_injective P <| by
    rw [map_zero, toTotal_volumeValue]
    exact Matrix.det_zero_of_row_eq hne (funext fun i => congrArg (sectionCoord P b i) h)

/-- The volume, on the torsor, is the determinant of the coordinates. -/
theorem toTotal_bundleVolume (s : Fin n → Γ(P.associatedBundle V, U)) :
    toTotal Y.hom P.proj.left U (bundleVolume P b hdet U s) = (coordMatrix P b s).det :=
  toTotal_volumeValue P b hdet s

/-- **Cramer's rule**: the multiple of a section by the volume of a tuple lies in its span. -/
theorem bundleVolume_smul_mem_span (s : Fin n → Γ(P.associatedBundle V, U))
    (x : Γ(P.associatedBundle V, U)) :
    bundleVolume P b hdet U s • x ∈ Submodule.span Γ(Y.left, U) (Set.range s) := by
  classical
  refine (Submodule.mem_span_range_iff_exists_fun _).2
    ⟨fun l => bundleVolume P b hdet U (Function.update s l x), ?_⟩
  refine Subtype.ext ((TensorProduct.equivFinsuppOfBasisRight b).injective
    (Finsupp.ext fun i => ?_))
  change sectionCoord P b i (∑ l, bundleVolume P b hdet U (Function.update s l x) • s l) =
    sectionCoord P b i (bundleVolume P b hdet U s • x)
  simp only [map_sum, sectionCoord_smul, toTotal_bundleVolume, coordMatrix_update]
  have h := congrFun (Matrix.mulVec_cramer (coordMatrix P b s).transpose
    fun j => sectionCoord P b j x) i
  simp only [Matrix.mulVec, dotProduct, Matrix.cramer_transpose_apply, Matrix.transpose_apply,
    Matrix.det_transpose, Pi.smul_apply, smul_eq_mul] at h
  rw [← h]
  exact Finset.sum_congr rfl fun l _ => mul_comm _ _

variable {Q : SchemeTorsor ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))) Y'}
  {f : Y' ⟶ Y}

/-- **Volumes commute with comparisons.** -/
theorem bundleVolume_comparisonHom (m : MapOver f Q P) {U' : Y'.left.Opens}
    (h : U' ≤ f.left ⁻¹ᵁ U) (s : Fin n → Γ(P.associatedBundle V, U)) :
    bundleVolume Q b hdet U' (fun l => comparisonHom m V h (s l)) =
      f.left.appLE U U' h (bundleVolume P b hdet U s) := by
  classical
  refine toTotal_injective Q ?_
  let q := totalPullback Y.hom Y'.hom P.proj.left Q.proj.left f.left (Over.w f) m.hom.left
    (congrArg CommaMorphism.left m.isPullback.w) U
  let φ := (totalRes Y'.hom Q.proj.left h).comp q
  have hcoord : ∀ (i : Fin n) (x : Γ(P.associatedBundle V, U)),
      sectionCoord Q b i (comparisonHom m V h x) = φ (sectionCoord P b i x) := fun i x =>
    (coords_rTensor V b (totalRes Y'.hom Q.proj.left h).toLinearMap _ i).trans
      (congrArg (totalRes Y'.hom Q.proj.left h) (coords_rTensor V b q.toLinearMap _ i))
  have hbase : ∀ r, φ (toTotal Y.hom P.proj.left U r) =
      toTotal Y'.hom Q.proj.left U' (f.left.appLE U U' h r) := fun r => by
    change totalRes Y'.hom Q.proj.left h (q _) = _
    refine (congrArg (totalRes Y'.hom Q.proj.left h)
      (totalPullback_app Y.hom Y'.hom P.proj.left Q.proj.left f.left (Over.w f) m.hom.left
        (congrArg CommaMorphism.left m.isPullback.w) U r)).trans ?_
    exact totalRes_app Y'.hom Q.proj.left h _
  rw [toTotal_bundleVolume, ← hbase, toTotal_bundleVolume, AlgHom.map_det]
  exact congrArg Matrix.det (Matrix.ext fun l i => hcoord i (s l))

attribute [local instance] totalAlgebra

/-- **The volumes generate the unit ideal** over an affine open. -/
theorem volumeIdeal_bundleVolume_eq_top (hU : IsAffineOpen U) :
    volumeIdeal (bundleVolume P b hdet U) ⊤ = ⊤ := by
  classical
  let π := P.proj.left
  have hT := P.isTorsorAction
  have := hT.isAffineHom
  have := hT.faithfullyFlat_totalSections hU
  let δ := comodOfFDComod V
  let ρ := coactionMap Y.hom π P.schemeAct P.schemeAct_proj hU
  have hbij := δ.bijective_liftBaseChange_equivariantElements ρ
    (hT.assoc_rTensor_coactionMap hU) (hT.rid_counit_coactionMap hU) (hT.bijective_shearMap hU)
  let I : Ideal (overSections Y.hom U) :=
    show Ideal Γ(Y.left, U) from volumeIdeal (bundleVolume P b hdet U) ⊤
  have hmem : ∀ s : Fin n → Γ(P.associatedBundle V, U),
      (coordMatrix P b s).det ∈ I.map (algebraMap _ (totalSections Y.hom π U)) := fun s => by
    rw [← toTotal_bundleVolume P b hdet s,
      show toTotal Y.hom π U (bundleVolume P b hdet U s) =
        algebraMap (overSections Y.hom U) (totalSections Y.hom π U) (bundleVolume P b hdet U s)
        from (baseMap_apply Y.hom π U _).symm]
    exact Ideal.mem_map_of_mem _
      (apply_mem_volumeIdeal (bundleVolume P b hdet U) fun _ => Submodule.mem_top)
  change I = ⊤
  rw [← Ideal.comap_map_eq_self_of_faithfullyFlat (B := totalSections Y.hom π U) I,
    Ideal.comap_eq_top_iff, Ideal.eq_top_iff_one]
  choose z hz using fun i : Fin n => hbij.2 ((1 : totalSections Y.hom π U) ⊗ₜ[k] b i)
  choose S hS using fun i => TensorProduct.exists_finset (z i)
  let e : δ.equivariantElements ρ → Γ(P.associatedBundle V, U) := fun x =>
    (⟨x.1, (mem_equivariantSections_iff Y.hom π P.schemeAct P.schemeAct_proj hU V _).2 x.2⟩ :
      equivariantSections Y.hom π P.schemeAct P.schemeAct_proj V U)
  have hone : (1 : totalSections Y.hom π U) = Matrix.detRowAlternating
      fun i => ∑ p : S i, p.1.1 • fun j => sectionCoord P b j (e p.1.2) := by
    rw [show (fun i => ∑ p : S i, p.1.1 • fun j => sectionCoord P b j (e p.1.2)) =
        (1 : Matrix (Fin n) (Fin n) (totalSections Y.hom π U)) from funext fun i => ?_]
    · exact Matrix.det_one.symm
    funext j
    have h := congrArg (fun w => TensorProduct.equivFinsuppOfBasisRight b w j) (hz i)
    rw [hS i, map_sum] at h
    simp only [LinearMap.liftBaseChange_tmul, map_sum, Finsupp.finsetSum_apply,
      TensorProduct.equivFinsuppOfBasisRight_apply_tmul_apply, Module.Basis.repr_self] at h
    rw [Finset.sum_apply]
    refine Eq.trans ?_ (h.trans ?_)
    · rw [← Finset.sum_coe_sort (S i)]
      exact Finset.sum_congr rfl fun p _ =>
        (coords_smul b p.1.1 (p.1.2.1 : totalSections Y.hom π U ⊗[k] V) j).symm
    · simp [Matrix.one_apply, Finsupp.single_apply]
  rw [hone, ← AlternatingMap.coe_multilinearMap, MultilinearMap.map_sum]
  refine Ideal.sum_mem _ fun r _ => ?_
  rw [MultilinearMap.map_smul_univ]
  exact Ideal.mul_mem_left _ _ (hmem fun i => e (r i).1.2)

end LanglandsSpectral

end
