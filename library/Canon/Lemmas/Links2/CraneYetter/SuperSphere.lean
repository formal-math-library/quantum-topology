import Canon.Lemmas.CraneYetter.StatePointed
import Canon.Lemmas.TensorCat.PointedSymmetric
import Canon.Lemmas.TensorCat.VecRibbon

/-!
# A colouring of the 4-sphere by super vector spaces

In the category of super vector spaces with the trivial twist the odd line has the dimension `-1`.
On the boundary of the 5-simplex with the vertices `0, …, 5` the four triangles that contain the
vertices `0` and `2` are coloured by the odd line, and the other ones by the even line.  An odd
number of tetrahedra carries the odd line, and the product of the 15j symbols is `-1`.

## Main results

* `Published2.CraneYetter.SuperSphere.finprod_dim_face`,
  `Published2.CraneYetter.SuperSphere.finprod_dim_tet`: the products of the dimensions.
* `Published2.CraneYetter.SuperSphere.finprod_fifteenJ`: the product of the 15j symbols.
* `Published2.CraneYetter.SuperSphere.exists_colouring`: the colouring exists.
-/

open CategoryTheory MonoidalCategory TensorCat TensorCat.Pointed PreAbstractSimplicialComplex
open CraneYetter simplexBoundaryB TriangulationB.simplexBoundaryB

namespace Published2.CraneYetter.SuperSphere

/-- Super vector spaces with the trivial twist are a ribbon category. -/
theorem isRibbon : IsRibbon (Iso.refl (𝟭 (Pointed (superBicharacter ℚ)))) :=
  letI := symmetricOfSymm (b := superBicharacter ℚ) fun x y =>
    (map_mul (Units.map (Int.castRingHom ℚ : ℤ →* ℚ)) _ _).symm.trans
      ((congrArg _ ((by decide : ∀ x y, superSign x y * superSign y x = 1) x y)).trans (map_one _))
  isRibbon_refl_of_symmetric (C := Pointed (superBicharacter ℚ))

/-- The even line has the dimension `1` and the odd line the dimension `-1`. -/
theorem dim_eq (x : Pointed (superBicharacter ℚ)) :
    ribbonScalarDim ℚ (Iso.refl _) x = ((superSign x.deg x.deg : ℤˣ) : ℤ) := by
  rw [ribbonScalarDim_eq, ZModModule.neg_eq_self x.deg]
  exact one_mul (((superSign x.deg x.deg : ℤˣ) : ℤ) : ℚ)

/-- The dimensions have the square `1`. -/
theorem dim_mul_self (x : Pointed (superBicharacter ℚ)) :
    ribbonScalarDim ℚ (Iso.refl _) x * ribbonScalarDim ℚ (Iso.refl _) x = 1 := by
  rw [dim_eq, ← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, Int.cast_one]

/-- The squares of the dimensions of the two lines add up to `2`. -/
theorem finsum_dim_sq : ∑ᶠ a : ZMod 2,
    ribbonScalarDim ℚ (Iso.refl _) (Pointed.mk a : Pointed (superBicharacter ℚ)) ^ 2 = 2 := by
  rw [finsum_congr fun a => (sq _).trans (dim_mul_self _), finsum_eq_sum_of_fintype,
    Finset.sum_const, Finset.card_univ, ZMod.card]
  norm_num

/-- A product of signs over a finite type, computed over an equivalent one. -/
theorem finprod_sign {α β : Type*} [Fintype β] (e : β ≃ α) (u : α → ℤˣ) :
    ∏ᶠ a, (((u a : ℤˣ) : ℤ) : ℚ) = ((∏ b, u (e b) : ℤˣ) : ℤ) := by
  rw [← finprod_comp_equiv e, finprod_eq_prod_of_fintype]
  push_cast
  rfl

/-- The label of the triangle `x < y < z`: it is odd when `0` and `2` are vertices. -/
def label (x y z : Fin 6) : ZMod 2 :=
  if x = 0 ∧ (y = 2 ∨ z = 2) then 1 else 0

variable {ι : ZMod 2 → ZMod 2 → ZMod 2 → Type*}
  (B : ∀ x y z : ZMod 2, Module.Basis (ι x y z) ℚ
    ((Pointed.mk x : Pointed (superBicharacter ℚ)) ⊗ Pointed.mk y ⟶ Pointed.mk z))
  {c : Colouring complex (ZMod 2) ι} (hc : ∀ σ, c.face σ = label σ.1.1 σ.1.2.1 σ.1.2.2)

include hc in
/-- The product of the dimensions on the triangles. -/
theorem finprod_dim_face : ∏ᶠ σ : complex.OrdTriangle, ribbonScalarDim ℚ (Iso.refl _)
    (Pointed.mk (c.face σ) : Pointed (superBicharacter ℚ)) = 1 := by
  let e : {p : Fin 6 × Fin 6 × Fin 6 // p.1 < p.2.1 ∧ p.2.1 < p.2.2} ≃ complex.OrdTriangle :=
    { toFun := fun p => tri p.1.1 p.1.2.1 p.1.2.2 p.2.1 p.2.2
      invFun := fun σ => ⟨σ.1, σ.2.1, σ.2.2.1⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have h : ∏ p : {p : Fin 6 × Fin 6 × Fin 6 // p.1 < p.2.1 ∧ p.2.1 < p.2.2},
      superSign (label p.1.1 p.1.2.1 p.1.2.2) (label p.1.1 p.1.2.1 p.1.2.2) = 1 := by decide
  simp_rw [dim_eq, hc]
  exact (finprod_sign e _).trans
    ((congrArg (fun u : ℤˣ => ((u : ℤ) : ℚ)) h).trans Int.cast_one)

include B hc in
/-- The product of the inverse dimensions on the tetrahedra. -/
theorem finprod_dim_tet : ∏ᶠ τ : complex.OrdTetrahedron, (ribbonScalarDim ℚ (Iso.refl _)
    (Pointed.mk (c.tet τ) : Pointed (superBicharacter ℚ)))⁻¹ = -1 := by
  let e : {p : Fin 6 × Fin 6 × Fin 6 × Fin 6 // p.1 < p.2.1 ∧ p.2.1 < p.2.2.1 ∧
      p.2.2.1 < p.2.2.2} ≃ complex.OrdTetrahedron :=
    { toFun := fun p => tet p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2 p.2.1 p.2.2.1 p.2.2.2
      invFun := fun τ => ⟨τ.1, τ.2.1, τ.2.2.1, τ.2.2.2.1⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have ht (τ : complex.OrdTetrahedron) : c.tet τ =
      label τ.1.2.1 τ.1.2.2.1 τ.1.2.2.2 + label τ.1.1 τ.1.2.1 τ.1.2.2.2 := by
    rw [← add_eq_of_index_pointed B (c.plus τ), hc, hc]
    rfl
  have h : ∏ p : {p : Fin 6 × Fin 6 × Fin 6 × Fin 6 // p.1 < p.2.1 ∧ p.2.1 < p.2.2.1 ∧
      p.2.2.1 < p.2.2.2}, (fun g => superSign g g)
        (label p.1.2.1 p.1.2.2.1 p.1.2.2.2 + label p.1.1 p.1.2.1 p.1.2.2.2) = -1 := by
    decide +kernel
  rw [finprod_congr fun τ => (inv_eq_of_mul_eq_one_left (dim_mul_self _)).trans
    ((dim_eq _).trans (congrArg (fun g => (((superSign g g : ℤˣ) : ℤ) : ℚ)) (ht τ)))]
  exact (finprod_sign e _).trans
    ((congrArg (fun u : ℤˣ => ((u : ℤ) : ℚ)) h).trans (by norm_num))

include hc in
/-- The product of the 15j symbols of the 4-simplices. -/
theorem finprod_fifteenJ : ∏ᶠ ξ : complex.OrdFourSimplex,
    fifteenJ ℚ (Iso.refl _) Pointed.mk B (orientation 4) c ξ = -1 := by
  have hP : ∀ ξ : complex.OrdFourSimplex,
      ξ ∈ {ξ : complex.OrdFourSimplex | ∃ s : (TriangulationB.simplexBoundaryB 4).Simplex 4,
        (∀ i, s.vertex i = ξ.toFun i) ∧ (orientation 4).sign s = 1} ↔
      ∃ s : (TriangulationB.simplexBoundaryB 4).Simplex 4,
        (∀ i, s.vertex i = ξ.toFun i) ∧ (orientation 4).sign s = 1 := fun _ => Iff.rfl
  refine (finprod_congr fun ξ => fifteenJ_eq_symbol (T := TriangulationB.simplexBoundaryB 4)
    Pointed.mk B isRibbon (orientation 4) c ξ).trans ?_
  refine (finprod_symbol_pointed B (orientation 4) _ hP c isRibbon).trans ?_
  rw [finprod_mul_distrib (Set.toFinite _) (Set.toFinite _)]
  have h1 := congrArg (Units.coeHom ℚ)
    ((finprod_crossing_pointed B (orientation 4) _ hP c).symm.trans (finprod_crossing B _ hP c))
  rw [MonoidHom.map_finprod _ (Set.toFinite _), map_one] at h1
  have hd (ξ : complex.OrdFourSimplex) :
      ((Pointed.mk (c.face ξ.face4.face3) : Pointed (superBicharacter ℚ)) ⊗
          Pointed.mk (c.face ξ.face4.face1) ⊗ Pointed.mk (c.face ξ.face2.face1)).deg =
        label (ξ.toFun 0) (ξ.toFun 1) (ξ.toFun 2) + (label (ξ.toFun 0) (ξ.toFun 2) (ξ.toFun 3) +
          label (ξ.toFun 0) (ξ.toFun 3) (ξ.toFun 4)) := by
    show c.face ξ.face4.face3 + (c.face ξ.face4.face1 + c.face ξ.face2.face1) = _
    rw [hc, hc, hc]
    rfl
  have hf (a : Fin 6) (i : Fin 5) : (fourSimplexEquiv a).toFun i = a.succAbove i := by
    fin_cases i <;> exact facet_vertex a _
  have h : ∏ a : Fin 6, (fun g => superSign g g)
      (label (a.succAbove 0) (a.succAbove 1) (a.succAbove 2) +
        (label (a.succAbove 0) (a.succAbove 2) (a.succAbove 3) +
          label (a.succAbove 0) (a.succAbove 3) (a.succAbove 4))) = -1 := by decide
  refine (congrArg (· * _) h1).trans ((one_mul _).trans ((finprod_congr fun ξ => (dim_eq _).trans
    (congrArg (fun g => (((superSign g g : ℤˣ) : ℤ) : ℚ)) (hd ξ))).trans ?_))
  rw [finprod_sign fourSimplexEquiv]
  simp_rw [hf]
  exact (congrArg (fun u : ℤˣ => ((u : ℤ) : ℚ)) h).trans (by norm_num)

/-- The colouring exists. -/
theorem exists_colouring : ∃ (ι : ZMod 2 → ZMod 2 → ZMod 2 → Type)
    (_ : ∀ x y z : ZMod 2, Module.Basis (ι x y z) ℚ
      ((Pointed.mk x : Pointed (superBicharacter ℚ)) ⊗ Pointed.mk y ⟶ Pointed.mk z))
    (c : Colouring complex (ZMod 2) ι), ∀ σ, c.face σ = label σ.1.1 σ.1.2.1 σ.1.2.2 :=
  ⟨_, fun _ _ _ => Module.Free.chooseBasis ℚ _,
    IsInvariantValue.colouringOfLabels _ (fun σ => label σ.1.1 σ.1.2.1 σ.1.2.2) fun τ => by
      have h : ∀ w x y z : Fin 6, w < x → x < y → y < z →
          label w x y + label w y z = label w x z + label x y z := by decide +kernel
      exact h _ _ _ _ τ.2.1 τ.2.2.1 τ.2.2.2.1, fun _ => rfl⟩

end Published2.CraneYetter.SuperSphere
