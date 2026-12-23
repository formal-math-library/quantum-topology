import Canon.Lemmas.DefectTQFT.Gray.TensorValue
import Canon.Lemmas.FurtherNotions.BulkLines.LineEnds

/-!
# A constant theory that is not braided

Let `x` and `y` be two line labels of defect data without points. The functor that sends every
decorated surface to the field and every bordism to the identity is monoidal for the products of
scalars with a sign, which is negative when the first surface has an odd number of points labelled
`x` and the second an odd number of points labelled `y`. Exchanging two surfaces may change the
sign.

## Main definitions

* `FurtherNotions.BulkLines.lineSign x y M N`: the sign.
* `FurtherNotions.BulkLines.signedTheory k x y`: the functor with this monoidal structure.

## Main results

* `FurtherNotions.BulkLines.vec_signedTheory`, `FurtherNotions.BulkLines.bilin_signedTheory`: its vectors
  and its bilinear maps.
-/

noncomputable section

universe v u

open CategoryTheory MonoidalCategory DefectTQFT DefectTQFT.StratifiedComplex TensorProduct

namespace FurtherNotions.BulkLines

variable {D : DefectData.{u} 3}

theorem label_tensor_left {M : DefectObj D} (N : DefectObj D) {v : ℕ}
    (hv : v ∈ M.complex.vertices) :
    (M.tensor N).complex.label {2 * v} = M.complex.label {v} := by
  have h := label_map_image (P := M.complex) (f := (2 * ·)) (injOn_two_mul _)
    (subset_vertexFinset hv)
  rw [Finset.image_singleton] at h
  refine Eq.trans ?_ h
  exact (Sub.union_left (M.complex.map (2 * ·)) (N.complex.map (2 * · + 1))).label_eq _
    (by rw [mem_faces, h]; exact hv)

theorem label_tensor_right (M : DefectObj D) {N : DefectObj D} {v : ℕ}
    (hv : v ∈ N.complex.vertices) :
    (M.tensor N).complex.label {2 * v + 1} = N.complex.label {v} := by
  have h := label_map_image (P := N.complex) (f := (2 * · + 1)) (injOn_two_mul_add_one _)
    (subset_vertexFinset hv)
  rw [Finset.image_singleton] at h
  refine Eq.trans ?_ h
  exact (Sub.union_right_of_disjoint (disjoint_map_two M.complex N.complex)).label_eq _
    (by rw [mem_faces, h]; exact hv)

/-- The points of a disjoint union are those of its two parts. -/
theorem linePoints_tensor (x : D.Label 1) (M N : DefectObj D) :
    linePoints x (M.tensor N) = (2 * ·) '' linePoints x M ∪ (2 * · + 1) '' linePoints x N := by
  ext v
  constructor
  · intro hv
    rcases mem_vertices_tensor M N v (linePoints_subset x _ hv) with ⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩
    · rw [linePoints, Set.mem_ofPred_eq, label_tensor_left N hw] at hv
      exact Or.inl ⟨w, hv, rfl⟩
    · rw [linePoints, Set.mem_ofPred_eq, label_tensor_right M hw] at hv
      exact Or.inr ⟨w, hv, rfl⟩
  · rintro (⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩)
    · rw [linePoints, Set.mem_ofPred_eq, label_tensor_left N (linePoints_subset x M hw)]
      exact hw
    · rw [linePoints, Set.mem_ofPred_eq, label_tensor_right M (linePoints_subset x N hw)]
      exact hw

theorem pointCount_tensor (x : D.Label 1) (M N : DefectObj D) :
    pointCount x (M.tensor N) = pointCount x M + pointCount x N := by
  rw [pointCount, linePoints_tensor, Set.ncard_union_eq ?_ ((finite_linePoints x M).image _)
    ((finite_linePoints x N).image _), Set.ncard_image_of_injective _ fun _ _ h => by simpa using h,
    Set.ncard_image_of_injective _ fun _ _ h => by simpa using h]
  · rfl
  · refine Set.disjoint_left.2 ?_
    rintro _ ⟨a, -, rfl⟩ ⟨b, -, h⟩
    simp only at h
    omega

theorem pointCount_empty (x : D.Label 1) : pointCount x (DefectObj.empty D) = 0 := by
  rw [pointCount, Set.ncard_eq_zero (finite_linePoints x _), Set.eq_empty_iff_forall_notMem]
  intro v hv
  exact nomatch (show none = some _ from hv)

/-- The sign of two decorated surfaces, negative when the first has an odd number of points `x` and
the second an odd number of points `y`. -/
def lineSign (x y : D.Label 1) (M N : DefectObj D) : ℤˣ := (-1) ^ (pointCount x M * pointCount y N)

variable (x y : D.Label 1)

theorem lineSign_tensor_left (M M' N : DefectObj D) :
    lineSign x y (M.tensor M') N = lineSign x y M N * lineSign x y M' N := by
  simp [lineSign, pointCount_tensor, add_mul, pow_add]

theorem lineSign_tensor_right (M N N' : DefectObj D) :
    lineSign x y M (N.tensor N') = lineSign x y M N * lineSign x y M N' := by
  simp [lineSign, pointCount_tensor, mul_add, pow_add]

theorem lineSign_empty_left (M : DefectObj D) : lineSign x y (DefectObj.empty D) M = 1 := by
  simp [lineSign, pointCount_empty]

theorem lineSign_empty_right (M : DefectObj D) : lineSign x y M (DefectObj.empty D) = 1 := by
  simp [lineSign, pointCount_empty]

variable [IsEmpty (D.Label 0)]

/-- The number of points with a line label has the same parity at both ends of a morphism. -/
theorem even_pointCount_hom {M N : DefectObj D} (f : M ⟶ N) :
    Even (pointCount x M + pointCount x N) := by
  obtain ⟨W, -⟩ := DefectBordism.exists_toHom_eq f
  exact even_pointCount_add x W

theorem lineSign_congr_left {M M' : DefectObj D} (f : M ⟶ M') (N : DefectObj D) :
    lineSign x y M N = lineSign x y M' N :=
  neg_one_pow_congr (Nat.even_add.1 (by
    rw [← add_mul]; exact (even_pointCount_hom x f).mul_right _))

theorem lineSign_congr_right (M : DefectObj D) {N N' : DefectObj D} (f : N ⟶ N') :
    lineSign x y M N = lineSign x y M N' :=
  neg_one_pow_congr (Nat.even_add.1 (by
    rw [← mul_add]; exact (even_pointCount_hom y f).mul_left _))

variable (k : Type v) [Field k]

/-- The multiplication of the field with a sign. -/
def signedMul (s : ℤˣ) :
    𝟙_ (ModuleCat.{v} k) ⊗ 𝟙_ (ModuleCat.{v} k) ≅ 𝟙_ (ModuleCat.{v} k) where
  hom := s • (λ_ (𝟙_ (ModuleCat.{v} k))).hom
  inv := s • (λ_ (𝟙_ (ModuleCat.{v} k))).inv
  hom_inv_id := by
    rw [Linear.units_smul_comp, Linear.comp_units_smul, smul_smul, Int.units_mul_self, one_smul,
      Iso.hom_inv_id]
  inv_hom_id := by
    rw [Linear.units_smul_comp, Linear.comp_units_smul, smul_smul, Int.units_mul_self, one_smul,
      Iso.inv_hom_id]

/-- The functor that sends every decorated surface to the field and every bordism to the identity,
to be monoidal with the signs of the line labels `x` and `y`. -/
def signedTheory (_x _y : D.Label 1) : DefectObj D ⥤ ModuleCat.{v} k :=
  (Functor.const (DefectObj D)).obj (𝟙_ (ModuleCat.{v} k))

instance monoidal_signedTheory : (signedTheory k x y).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := Iso.refl _
      μIso := fun M N => signedMul k (lineSign x y M N)
      μIso_hom_natural_left := fun f N => by
        rw [lineSign_congr_left x y f N]
        simp [signedTheory]
      μIso_hom_natural_right := fun M f => by
        rw [lineSign_congr_right x y M f]
        simp [signedTheory]
      associativity := fun M N P => by
        refine ModuleCat.hom_ext (TensorProduct.ext_threefold fun (a b c : k) => ?_)
        have h : lineSign x y (M.tensor N) P * lineSign x y M N =
            lineSign x y M (N.tensor P) * lineSign x y N P := by
          rw [lineSign_tensor_left, lineSign_tensor_right]
          ac_rfl
        change (lineSign x y (M.tensor N) P • (lineSign x y M N • (a * b) * c) : k) =
          lineSign x y M (N.tensor P) • (a * lineSign x y N P • (b * c))
        rw [smul_mul_assoc, mul_smul_comm, smul_smul, smul_smul, h, mul_assoc]
      left_unitality := fun M => by
        refine ModuleCat.hom_ext (TensorProduct.ext' fun (a b : k) => ?_)
        change (a * b : k) = lineSign x y (DefectObj.empty D) M • (a * b)
        rw [lineSign_empty_left, one_smul]
      right_unitality := fun M => by
        refine ModuleCat.hom_ext (TensorProduct.ext' fun (a b : k) => ?_)
        change (b * a : k) = lineSign x y M (DefectObj.empty D) • (a * b)
        rw [lineSign_empty_right, one_smul, mul_comm] }

variable {k}

/-- The vector of a bordism from the empty surface is one. -/
theorem vec_signedTheory {N : DefectObj D} (f : 𝟙_ (DefectObj D) ⟶ N) :
    TensorValue.vec (signedTheory k x y) f = (1 : k) :=
  rfl

/-- The value of a bordism on two vectors is their product with the sign. -/
theorem bilin_signedTheory {A B N : DefectObj D} (f : A ⊗ B ⟶ N) (a b : k) :
    TensorValue.bilin (signedTheory k x y) f a b = (lineSign x y A B • (a * b) : k) :=
  rfl

end FurtherNotions.BulkLines

end
