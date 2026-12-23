/-
The plane: its coordinates, and its place on every simplex of one tetrahedron.
-/
import Canon.CraneYetter.FifteenJ
import Canon.Lemmas.CraneYetter.Balance
import Canon.Lemmas.CraneYetter.Tetrahedron
import Canon.Lemmas.TensorCat.VecRibbon
import Canon.Lemmas.TensorCat.VecTensor
import Canon.TensorCat.Modular

/-!
# The plane as an example for the Crane–Yetter state sum

* `Published3.CSB.coordinates`, `Published3.CSB.splitting_coordinates`: the coordinates are a basis
  of the maps from the plane to the line, and their splittings are the coordinate inclusions.
* `Published3.CSB.ribbonScalarDim_plane`: the plane has dimension `2`.
* `Published3.CSB.planeBasis`: the basis by matrix units of the maps from the tensor square of the
  plane to the plane.
* `Published3.CSB.tetrahedron`, `Published3.CSB.planeColouring`: the tetrahedron, as a triangulation
  of its realisation, and a colouring of it with the plane as the only label.
* `Published3.CSB.natCard_colouring`: the number of colourings of one tetrahedron.
-/

open CategoryTheory MonoidalCategory TensorCat

namespace Published3.CSB

/-- The plane `ℚ²`. -/
abbrev plane : FGModuleCat ℚ :=
  FGModuleCat.of ℚ (Fin 2 → ℚ)

/-- The line `ℚ`. -/
abbrev line : FGModuleCat ℚ :=
  FGModuleCat.of ℚ ℚ

/-- The two coordinates of the plane, as a basis of the maps from the plane to the line. -/
noncomputable def coordinates : Module.Basis (Fin 2) ℚ (plane ⟶ line) :=
  (Pi.basisFun ℚ (Fin 2)).dualBasis.map (fgHomLinearEquiv ℚ plane line).symm

/-- The `i`-th coordinate inclusion of the line into the plane. -/
noncomputable def inclusion (i : Fin 2) : line ⟶ plane :=
  (fgHomLinearEquiv ℚ line plane).symm (LinearMap.single ℚ (fun _ => ℚ) i)

/-- The `j`-th coordinate of a map `r` of the line into the plane is the multiplication with the
`j`-th coordinate of the image of `1`. -/
theorem comp_coordinates (r : line ⟶ plane) (j : Fin 2) :
    r ≫ coordinates j = (r.hom.hom 1 j : ℚ) • 𝟙 line := by
  apply (fgHomLinearEquiv ℚ line line).injective
  apply LinearMap.ext_ring
  change (Pi.basisFun ℚ (Fin 2)).dualBasis j (r.hom.hom 1) = r.hom.hom 1 j • (1 : ℚ)
  simp

/-- The `i`-th inclusion has the `i`-th coordinate `1` and the other coordinate `0`. -/
theorem inclusion_comp_coordinates (i j : Fin 2) :
    inclusion i ≫ coordinates j = if j = i then 𝟙 line else 0 := by
  rw [comp_coordinates]
  change ((LinearMap.single ℚ (fun _ => ℚ) i 1 : Fin 2 → ℚ) j) • 𝟙 line = _
  rw [LinearMap.single_apply, Pi.single_apply]
  split_ifs <;> simp

/-- The splittings of the coordinates are the coordinate inclusions. -/
theorem splitting_coordinates (i : Fin 2) :
    CraneYetter.fifteenJ.splitting ℚ coordinates i = inclusion i := by
  have h0 : 𝟙 line ≠ 0 := fun h => one_ne_zero (congrArg (fun f => f.hom.hom (1 : ℚ)) h)
  have h1 : ∀ s : line ⟶ plane, (∀ j, s ≫ coordinates j = if j = i then 𝟙 line else 0) →
      s = inclusion i := by
    intro s hs
    apply (fgHomLinearEquiv ℚ line plane).injective
    apply LinearMap.ext_ring
    funext j
    have h := (hs j).trans (inclusion_comp_coordinates i j).symm
    rw [comp_coordinates, comp_coordinates] at h
    exact smul_left_injective ℚ h0 h
  have h : ∃! s : line ⟶ plane, ∀ j, s ≫ coordinates j =
      @ite _ (j = i) (Classical.propDecidable _) (𝟙 line) 0 := by
    refine ⟨inclusion i, fun j => ?_, fun s hs => h1 s fun j => ?_⟩
    · rw [inclusion_comp_coordinates]
      congr
    · rw [hs]
      congr
  rw [CraneYetter.fifteenJ.splitting, dif_pos h]
  exact h.unique h.choose_spec.1 fun j => by
    rw [inclusion_comp_coordinates]
    congr

/-- The plane has dimension `2`. -/
theorem ribbonScalarDim_plane :
    ribbonScalarDim ℚ (Iso.refl (𝟭 (FGModuleCat ℚ))) plane = 2 := by
  have h2 : Module.finrank ℚ plane = 2 := by simp
  rw [ribbonScalarDim, fgModuleCat_endScalar_ribbonDim_refl, h2]
  norm_num

/-- The basis by matrix units of the maps from the tensor square of the plane to the plane. -/
noncomputable def planeBasis :
    Module.Basis (Fin 2 × Fin 2 × Fin 2) ℚ (plane ⊗ plane ⟶ plane) :=
  (Module.Basis.linearMap ((Pi.basisFun ℚ (Fin 2)).tensorProduct (Pi.basisFun ℚ (Fin 2)))
    (Pi.basisFun ℚ (Fin 2))).map (fgHomLinearEquiv ℚ (plane ⊗ plane) plane).symm

/-- The tetrahedron, as a triangulation of its realisation. -/
noncomputable abbrev tetrahedron :
    TriangulationB (⊤ : AbstractSimplicialComplex (Fin 4)).stdRealization :=
  TriangulationB.ofHomeomorph ⊤ (Homeomorph.refl _)

/-- A colouring of the tetrahedron with one label and the first vector of the basis at both places.
-/
def planeColouring : CraneYetter.Colouring tetrahedron.complex.toPreAbstractSimplicialComplex Unit
    fun _ _ _ => Fin 2 × Fin 2 × Fin 2 :=
  ⟨fun _ => (), fun _ => (), fun _ => 0, fun _ => 0⟩

/-- The tetrahedron has four vertices and six edges. -/
theorem numVertices_sub_natCard_edge : (tetrahedron.numVertices : ℤ) -
    Nat.card tetrahedron.complex.toPreAbstractSimplicialComplex.OrdEdge = -2 := by
  rw [CraneYetter.tetrahedron.natCard_ordEdge]
  rfl

/-- The product of a constant over the triangles of the tetrahedron is its fourth power. -/
theorem finprod_triangle (a : ℚ) :
    ∏ᶠ _σ : tetrahedron.complex.toPreAbstractSimplicialComplex.OrdTriangle, a = a ^ 4 := by
  have := Finite.of_equiv _ CraneYetter.tetrahedron.triEquiv
  rw [CraneYetter.finprod_const_eq_pow_card, ← Nat.card_congr CraneYetter.tetrahedron.triEquiv,
    Nat.card_fin]

/-- The product over the one tetrahedron. -/
theorem finprod_tetrahedron
    (f : tetrahedron.complex.toPreAbstractSimplicialComplex.OrdTetrahedron → ℚ) :
    ∏ᶠ τ, f τ = f CraneYetter.tetrahedron.tet :=
  finprod_unique (α := CraneYetter.tetrahedron.complex.OrdTetrahedron) f

/-- The product over the 4-simplices of the tetrahedron, of which there are none. -/
theorem finprod_fourSimplex
    (f : tetrahedron.complex.toPreAbstractSimplicialComplex.OrdFourSimplex → ℚ) :
    ∏ᶠ ξ, f ξ = 1 :=
  finprod_of_isEmpty (α := CraneYetter.tetrahedron.complex.OrdFourSimplex) f

/-- The number of colourings of one tetrahedron: over the labels `t` of the tetrahedron, the sum of
the squares of the numbers of the vectors in the bases for `t` and two labels of faces. -/
theorem natCard_colouring {I : Type*} [Finite I] {ι : I → I → I → Type*}
    [∀ a b c, Finite (ι a b c)] :
    Nat.card (CraneYetter.Colouring CraneYetter.tetrahedron.complex I ι) =
      ∑ᶠ t : I, (∑ᶠ (p : I) (r : I), Nat.card (ι p r t)) ^ 2 := by
  have h := CraneYetter.tetrahedron.finsum_colouring (k := ℕ) (ι := ι) 1 1 1 1
  have : Finite (CraneYetter.Colouring CraneYetter.tetrahedron.complex I ι) := by
    unfold CraneYetter.Colouring
    infer_instance
  have := Fintype.ofFinite (CraneYetter.Colouring CraneYetter.tetrahedron.complex I ι)
  simp only [Pi.one_apply, finprod_one, mul_one, one_mul] at h
  rw [finsum_eq_sum_of_fintype, Finset.sum_const, smul_eq_mul, mul_one, Finset.card_univ,
    ← Nat.card_eq_fintype_card] at h
  exact h

end Published3.CSB
