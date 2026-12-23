import Canon.Lemmas.KhovanovRozansky.Moves.Perm
import Canon.Lemmas.KhovanovRozansky.ChiParameter

/-!
# The complex of a crossing turned over

Turning the picture of a crossing over, by a half turn about the vertical axis, exchanges the
two outgoing and the two incoming marks and keeps the sign of the crossing.  The complex of
factorizations of the crossing does not change up to equivalence
(`KhovanovRozansky.piece_crossing_swap`), so neither does the complex of a wiring in which a
crossing is turned over (`KhovanovRozansky.complexEquiv_wiringComplex_crossing_swap`).

The factorization of the resolution with a wide edge is symmetric in the two outgoing and in the
two incoming variables.  For the oriented resolution the map that changes the sign of the second
basis element of the even part and exchanges the two basis elements of the odd part is an
isomorphism onto the factorization with the variables exchanged.  These isomorphisms carry the
maps `χ₀`, `χ₁` with the parameter `0` to the maps with the parameter `1`, up to a sign for `χ₀`,
and the maps with different parameters are homotopic.

The complexes of the two crossings are complexes of factorizations of two potentials which are
equal without being the same expression.  The comparison is therefore made once for two
arbitrary equal potentials (`MatrixFactorization.complexEquiv_ofEq_double`), from linear maps
between the underlying modules, and then applied to the matrices of the crossing.

## Main results

* `MatrixFactorization.complexEquiv_map_double`,
  `MatrixFactorization.complexEquiv_ofEq_double`: complexes in two degrees with isomorphic terms
  and maps that correspond up to homotopy are equivalent.
* `KhovanovRozansky.crossingQuot_add_swap`: the quotient entering `χ₀`, `χ₁` and the same
  quotient with the variables exchanged add up to `u₂`.
* `KhovanovRozansky.piece_crossing_swap`: the complex of a crossing turned over.
* `KhovanovRozansky.complexEquiv_wiringComplex_crossing_swap`: the complex of a wiring with a
  crossing turned over.
-/

open CategoryTheory MatrixFactorization

namespace HomologicalComplex

open Limits

universe v u

variable {C₁ C₂ D : Type u} [Category.{v} C₁] [Category.{v} C₂] [Category.{v} D]
  [Preadditive C₁] [Preadditive C₂] [Preadditive D] [HasZeroObject C₁] [HasZeroObject C₂]
  {J : Type} [DecidableEq J] {c : ComplexShape J} (F : C₁ ⥤ D) (G : C₂ ⥤ D) [F.Additive]
  [G.Additive]
  {X₀ X₁ : C₁} {Y₀ Y₁ : C₂} (f : X₀ ⟶ X₁) (g : Y₀ ⟶ Y₁) {i₀ i₁ : J} (h : c.Rel i₀ i₁)
  (hne : i₀ ≠ i₁) (a : F.obj X₀ ≅ G.obj Y₀) (b : F.obj X₁ ≅ G.obj Y₁)

/-- The isomorphism in degree `k` between two complexes in two degrees, seen in a third category
through two additive functors, that is given by isomorphisms `a` and `b` of their terms. -/
noncomputable def mapDoubleXIso (k : J) :
    F.obj ((double f h).X k) ≅ G.obj ((double g h).X k) :=
  if h0 : k = i₀ then
    F.mapIso (eqToIso (by rw [h0]) ≪≫ doubleXIso₀ f h) ≪≫ a ≪≫
      G.mapIso ((doubleXIso₀ g h).symm ≪≫ eqToIso (by rw [h0]))
  else if h1 : k = i₁ then
    F.mapIso (eqToIso (by rw [h1]) ≪≫ doubleXIso₁ f h hne) ≪≫ b ≪≫
      G.mapIso ((doubleXIso₁ g h hne).symm ≪≫ eqToIso (by rw [h1]))
  else (F.map_isZero (isZero_double_X f h k h0 h1)).iso
    (G.map_isZero (isZero_double_X g h k h0 h1))

/-- The isomorphism in the first of the two degrees. -/
theorem mapDoubleXIso_hom₀ :
    (mapDoubleXIso F G f g h hne a b i₀).hom
      = F.map (doubleXIso₀ f h).hom ≫ a.hom ≫ G.map (doubleXIso₀ g h).inv := by
  unfold mapDoubleXIso
  rw [dif_pos rfl]
  simp

/-- The isomorphism in the second of the two degrees. -/
theorem mapDoubleXIso_hom₁ :
    (mapDoubleXIso F G f g h hne a b i₁).hom
      = F.map (doubleXIso₁ f h hne).hom ≫ b.hom ≫ G.map (doubleXIso₁ g h hne).inv := by
  unfold mapDoubleXIso
  rw [dif_neg hne.symm, dif_pos rfl]
  simp

/-- The isomorphisms of the terms commute with the differentials. -/
theorem mapDoubleXIso_comm (comm : F.map f ≫ b.hom = a.hom ≫ G.map g) (i j : J)
    (hij : c.Rel i j) :
    (mapDoubleXIso F G f g h hne a b i).hom ≫ G.map ((double g h).d i j)
      = F.map ((double f h).d i j) ≫ (mapDoubleXIso F G f g h hne a b j).hom := by
  by_cases hi : i = i₀
  · subst hi
    obtain rfl : j = i₁ := c.next_eq hij h
    rw [mapDoubleXIso_hom₀, mapDoubleXIso_hom₁, double_d f h hne, double_d g h hne]
    simp only [Functor.map_comp, Category.assoc, Iso.map_inv_hom_id_assoc]
    rw [reassoc_of% comm]
  · rw [double_d_eq_zero₀ f h i j hi, double_d_eq_zero₀ g h i j hi, Functor.map_zero,
      Functor.map_zero, comp_zero, zero_comp]

/-- Two complexes in two degrees, seen in a third category through two additive functors, are
isomorphic as soon as their terms are, by isomorphisms that commute with the two maps. -/
noncomputable def mapDoubleIso (comm : F.map f ≫ b.hom = a.hom ≫ G.map g) :
    (F.mapHomologicalComplex c).obj (double f h) ≅ (G.mapHomologicalComplex c).obj (double g h) :=
  Hom.isoOfComponents (mapDoubleXIso F G f g h hne a b)
    (mapDoubleXIso_comm F G f g h hne a b comm)

end HomologicalComplex

namespace MatrixFactorization

variable {ι : Type} {n : ℕ}

/-- A complex in two degrees of graded factorizations, transported along an additive functor `F`,
is equivalent to another complex in the same two degrees as soon as the terms are isomorphic by
isomorphisms that commute with the two maps up to homotopy. -/
theorem complexEquiv_map_double {w w' : MvPolynomial ι ℚ}
    (F : GradedFactorization ι n w ⥤ GradedFactorization ι n w') [F.Additive]
    {X₀ X₁ : GradedFactorization ι n w} {Y₀ Y₁ : GradedFactorization ι n w'} (f : X₀ ⟶ X₁)
    (g : Y₀ ⟶ Y₁) (a : F.obj X₀ ≅ Y₀) (b : F.obj X₁ ≅ Y₁)
    (hc : GradedFactorization.Homotopic (F.map f ≫ b.hom) (a.hom ≫ g)) {i₀ i₁ : ℤ}
    (h : (ComplexShape.up ℤ).Rel i₀ i₁) :
    ComplexEquiv
      ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj (HomologicalComplex.double f h))
      (HomologicalComplex.double g h) := by
  have hne : i₀ ≠ i₁ := by
    have h' : i₀ + 1 = i₁ := h
    omega
  refine ComplexEquiv.of_hmfIso ?_
  exact HomologicalComplex.mapDoubleIso (F ⋙ toHmfAll ι n w') (toHmfAll ι n w') f g h hne
    ((toHmfAll ι n w').mapIso a) ((toHmfAll ι n w').mapIso b) (by
      show (toHmfAll ι n w').map (F.map f) ≫ (toHmfAll ι n w').map b.hom
        = (toHmfAll ι n w').map a.hom ≫ (toHmfAll ι n w').map g
      rw [← Functor.map_comp, ← Functor.map_comp]
      exact (toHmfAll_map_eq_iff _ _).2 hc)

/-- The isomorphism from a factorization whose potential is rewritten along an equality to
another factorization that is given by two mutually inverse linear maps which preserve parity and
have degree `0`, the first commuting with the differentials. -/
noncomputable def GradedFactorization.isoOfEq {w w' : MvPolynomial ι ℚ} (e : w = w')
    {M : GradedFactorization ι n w} {N : GradedFactorization ι n w'}
    (a : M.carrier →ₗ[MvPolynomial ι ℚ] N.carrier) (a' : N.carrier →ₗ[MvPolynomial ι ℚ] M.carrier)
    (ha : IsGradedMap M.basis M.parity M.deg N.basis N.parity N.deg a 0 0)
    (ha' : IsGradedMap N.basis N.parity N.deg M.basis M.parity M.deg a' 0 0)
    (hd : a ∘ₗ M.d = N.d ∘ₗ a) (ha'a : a' ∘ₗ a = LinearMap.id) (haa' : a ∘ₗ a' = LinearMap.id) :
    (ofEqFunctor e).obj M ≅ N where
  hom := ⟨a, ha, hd⟩
  inv := ⟨a', ha', by
    show a' ∘ₗ N.d = M.d ∘ₗ a'
    refine LinearMap.ext fun x => ?_
    have h1 := LinearMap.congr_fun hd (a' x)
    have h2 := LinearMap.congr_fun haa' x
    have h3 := LinearMap.congr_fun ha'a (M.d (a' x))
    simp only [LinearMap.comp_apply, LinearMap.id_apply] at h1 h2 h3 ⊢
    rw [← h3, h1, h2]⟩
  hom_inv_id := Subtype.ext ha'a
  inv_hom_id := Subtype.ext haa'

/-- Two complexes in two degrees of graded factorizations of two equal potentials are equivalent
as soon as their terms are isomorphic by linear maps `a`, `b` that commute with maps `f'`, `g'`
homotopic to the two maps of the complexes. -/
theorem complexEquiv_ofEq_double {w w' : MvPolynomial ι ℚ} (e : w = w')
    {X₀ X₁ : GradedFactorization ι n w} {Y₀ Y₁ : GradedFactorization ι n w'}
    (f f' : X₀ ⟶ X₁) (g g' : Y₀ ⟶ Y₁)
    (a : X₀.carrier →ₗ[MvPolynomial ι ℚ] Y₀.carrier)
    (a' : Y₀.carrier →ₗ[MvPolynomial ι ℚ] X₀.carrier)
    (b : X₁.carrier →ₗ[MvPolynomial ι ℚ] Y₁.carrier)
    (b' : Y₁.carrier →ₗ[MvPolynomial ι ℚ] X₁.carrier)
    (ha : IsGradedMap X₀.basis X₀.parity X₀.deg Y₀.basis Y₀.parity Y₀.deg a 0 0)
    (ha' : IsGradedMap Y₀.basis Y₀.parity Y₀.deg X₀.basis X₀.parity X₀.deg a' 0 0)
    (hb : IsGradedMap X₁.basis X₁.parity X₁.deg Y₁.basis Y₁.parity Y₁.deg b 0 0)
    (hb' : IsGradedMap Y₁.basis Y₁.parity Y₁.deg X₁.basis X₁.parity X₁.deg b' 0 0)
    (hda : a ∘ₗ X₀.d = Y₀.d ∘ₗ a) (hdb : b ∘ₗ X₁.d = Y₁.d ∘ₗ b)
    (ha'a : a' ∘ₗ a = LinearMap.id) (haa' : a ∘ₗ a' = LinearMap.id)
    (hb'b : b' ∘ₗ b = LinearMap.id) (hbb' : b ∘ₗ b' = LinearMap.id)
    (hf : GradedFactorization.Homotopic f f') (hg : GradedFactorization.Homotopic g' g)
    (hc : b ∘ₗ f'.1 = g'.1 ∘ₗ a) {i₀ i₁ : ℤ} (h : (ComplexShape.up ℤ).Rel i₀ i₁) :
    ComplexEquiv
      (((ofEqFunctor e).mapHomologicalComplex (ComplexShape.up ℤ)).obj
        (HomologicalComplex.double f h))
      (HomologicalComplex.double g h) := by
  refine complexEquiv_map_double (ofEqFunctor e) f g
    (GradedFactorization.isoOfEq e a a' ha ha' hda ha'a haa')
    (GradedFactorization.isoOfEq e b b' hb hb' hdb hb'b hbb') ?_ h
  have key : (ofEqFunctor e).map f' ≫ (GradedFactorization.isoOfEq e b b' hb hb' hdb hb'b hbb').hom
      = (GradedFactorization.isoOfEq e a a' ha ha' hda ha'a haa').hom ≫ g' := Subtype.ext hc
  have hf' : GradedFactorization.Homotopic ((ofEqFunctor e).map f) ((ofEqFunctor e).map f') := by
    obtain ⟨s, hs, es⟩ := hf
    exact ⟨s, hs, es⟩
  have h1 := hf'.comp_right (GradedFactorization.isoOfEq e b b' hb hb' hdb hb'b hbb').hom
  rw [key] at h1
  exact h1.trans (hg.comp_left _)

end MatrixFactorization

namespace KhovanovRozansky

section polynomials

variable {A : Type*} [CommRing A]

/-- The polynomial `u₁` of a wide edge does not change when the two outgoing and the two incoming
variables are exchanged. -/
theorem wideEdgeU₁_swap (n : ℕ) (x₁ x₂ x₃ x₄ : A) :
    wideEdgeU₁ n x₂ x₁ x₄ x₃ = wideEdgeU₁ n x₁ x₂ x₃ x₄ := by
  unfold wideEdgeU₁
  rw [mul_comm x₂ x₁, add_comm x₂ x₁, add_comm x₄ x₃]

/-- The polynomial `u₂` of a wide edge does not change when the two outgoing and the two incoming
variables are exchanged. -/
theorem wideEdgeU₂_swap (n : ℕ) (x₁ x₂ x₃ x₄ : A) :
    wideEdgeU₂ n x₂ x₁ x₄ x₃ = wideEdgeU₂ n x₁ x₂ x₃ x₄ := by
  unfold wideEdgeU₂
  rw [mul_comm x₂ x₁, add_comm x₄ x₃, mul_comm x₄ x₃]

/-- The matrices of the resolution with a wide edge do not change when the two outgoing and the
two incoming variables are exchanged. -/
theorem resolutionOneMatrices_swap (n : ℕ) (x₁ x₂ x₃ x₄ : A) :
    resolutionOneMatrices n x₂ x₁ x₄ x₃ = resolutionOneMatrices n x₁ x₂ x₃ x₄ := by
  unfold resolutionOneMatrices
  rw [wideEdgeU₁_swap, wideEdgeU₂_swap, mul_comm x₂ x₁, mul_comm x₄ x₃, add_comm x₄ x₃,
    add_comm x₂ x₁]
  refine Prod.ext ?_ ?_ <;> refine Matrix.ext fun i j => ?_ <;> fin_cases i <;> fin_cases j <;>
    simp <;> ring

/-- The sum of the quotient entering `χ₀`, `χ₁` and of the same quotient with the two outgoing
and the two incoming variables exchanged is `u₂`, for four variables of a polynomial ring over
the integers: there `x₂ - x₃` may be cancelled. -/
theorem crossingQuot_add_swap_generic (n : ℕ) :
    crossingQuot n (MvPolynomial.X 0 : MvPolynomial (Fin 4) ℤ) (MvPolynomial.X 1)
        (MvPolynomial.X 2) (MvPolynomial.X 3)
      + crossingQuot n (MvPolynomial.X 1 : MvPolynomial (Fin 4) ℤ) (MvPolynomial.X 0)
        (MvPolynomial.X 3) (MvPolynomial.X 2)
      = wideEdgeU₂ n (MvPolynomial.X 0 : MvPolynomial (Fin 4) ℤ) (MvPolynomial.X 1)
        (MvPolynomial.X 2) (MvPolynomial.X 3) := by
  have hne : (MvPolynomial.X 1 - MvPolynomial.X 2 : MvPolynomial (Fin 4) ℤ) ≠ 0 := by
    intro h
    have h' := sub_eq_zero.mp h
    have := MvPolynomial.X_injective h'
    exact absurd this (by decide)
  apply mul_right_cancel₀ hne
  have h1 := crossingQuot_mul_sub n (MvPolynomial.X 1 : MvPolynomial (Fin 4) ℤ) (MvPolynomial.X 0)
    (MvPolynomial.X 3) (MvPolynomial.X 2)
  have h2 := arcPoly_eq_add_crossingQuot n (MvPolynomial.X 0 : MvPolynomial (Fin 4) ℤ)
    (MvPolynomial.X 1) (MvPolynomial.X 2) (MvPolynomial.X 3)
  rw [wideEdgeU₁_swap, wideEdgeU₂_swap] at h1
  linear_combination h1 - h2

/-- The sum of the quotient entering `χ₀`, `χ₁` and of the same quotient with the two outgoing
and the two incoming variables exchanged is `u₂`. -/
theorem crossingQuot_add_swap (n : ℕ) (x₁ x₂ x₃ x₄ : A) :
    crossingQuot n x₁ x₂ x₃ x₄ + crossingQuot n x₂ x₁ x₄ x₃ = wideEdgeU₂ n x₁ x₂ x₃ x₄ := by
  obtain ⟨φ, h0, h1, h2, h3⟩ : ∃ φ : MvPolynomial (Fin 4) ℤ →+* A,
      φ (MvPolynomial.X 0) = x₁ ∧ φ (MvPolynomial.X 1) = x₂ ∧ φ (MvPolynomial.X 2) = x₃
        ∧ φ (MvPolynomial.X 3) = x₄ :=
    ⟨MvPolynomial.eval₂Hom (Int.castRingHom A) ![x₁, x₂, x₃, x₄], by simp, by simp, by simp,
      by simp⟩
  have h := congrArg φ (crossingQuot_add_swap_generic n)
  rwa [map_add, map_wideEdgeU₂, map_crossingQuot, map_crossingQuot, h0, h1, h2, h3] at h

/-- The first matrix of the oriented resolution with the two outgoing and the two incoming
variables exchanged, through the exchange of the two basis elements of the odd part and the
change of sign of the second basis element of the even part. -/
theorem resolutionZeroMatrices_swap_fst (n : ℕ) (x₁ x₂ x₃ x₄ : A) :
    !![0, 1; 1, 0] * (resolutionZeroMatrices n x₁ x₂ x₃ x₄).1
      = (resolutionZeroMatrices n x₂ x₁ x₄ x₃).1 * !![1, 0; 0, -1] := by
  refine Matrix.ext fun i j => ?_
  fin_cases i <;> fin_cases j <;> simp [resolutionZeroMatrices]

/-- The second matrix of the oriented resolution with the two outgoing and the two incoming
variables exchanged. -/
theorem resolutionZeroMatrices_swap_snd (n : ℕ) (x₁ x₂ x₃ x₄ : A) :
    !![1, 0; 0, -1] * (resolutionZeroMatrices n x₁ x₂ x₃ x₄).2
      = (resolutionZeroMatrices n x₂ x₁ x₄ x₃).2 * !![0, 1; 1, 0] := by
  refine Matrix.ext fun i j => ?_
  fin_cases i <;> fin_cases j <;> simp [resolutionZeroMatrices]

/-- The even part of `χ₀` with the parameter `1`, through that of `χ₀` with the parameter `0`
and the variables exchanged. -/
theorem chiZeroMatrices_swap_fst (n : ℕ) (x₁ x₂ x₃ x₄ : A) :
    (chiZeroMatrices n 1 x₁ x₂ x₃ x₄).1
      = -((chiZeroMatrices n 0 x₂ x₁ x₄ x₃).1 * !![1, 0; 0, -1]) := by
  have h := crossingQuot_add_swap n x₁ x₂ x₃ x₄
  refine Matrix.ext fun i j => ?_
  fin_cases i <;> fin_cases j <;> simp [chiZeroMatrices, wideEdgeU₂_swap]
  · ring
  · linear_combination h

/-- The odd part of `χ₀` with the parameter `1`, through that of `χ₀` with the parameter `0`
and the variables exchanged. -/
theorem chiZeroMatrices_swap_snd (n : ℕ) (x₁ x₂ x₃ x₄ : A) :
    (chiZeroMatrices n 1 x₁ x₂ x₃ x₄).2
      = -((chiZeroMatrices n 0 x₂ x₁ x₄ x₃).2 * !![0, 1; 1, 0]) := by
  refine Matrix.ext fun i j => ?_
  fin_cases i <;> fin_cases j <;> simp [chiZeroMatrices]

/-- The even part of `χ₁` with the parameter `1` and the variables exchanged, through that of
`χ₁` with the parameter `0`. -/
theorem chiOneMatrices_swap_fst (n : ℕ) (x₁ x₂ x₃ x₄ : A) :
    !![1, 0; 0, -1] * (chiOneMatrices n 0 x₁ x₂ x₃ x₄).1
      = (chiOneMatrices n 1 x₂ x₁ x₄ x₃).1 := by
  have h := crossingQuot_add_swap n x₁ x₂ x₃ x₄
  refine Matrix.ext fun i j => ?_
  fin_cases i <;> fin_cases j <;> simp [chiOneMatrices, wideEdgeU₂_swap]
  · linear_combination h
  · ring

/-- The odd part of `χ₁` with the parameter `1` and the variables exchanged, through that of
`χ₁` with the parameter `0`. -/
theorem chiOneMatrices_swap_snd (n : ℕ) (x₁ x₂ x₃ x₄ : A) :
    !![0, 1; 1, 0] * (chiOneMatrices n 0 x₁ x₂ x₃ x₄).2
      = (chiOneMatrices n 1 x₂ x₁ x₄ x₃).2 := by
  refine Matrix.ext fun i j => ?_
  fin_cases i <;> fin_cases j <;> simp [chiOneMatrices]

end polynomials

section swap

variable {ι : Type}

/-- The potential of a crossing does not change when the crossing is turned over. -/
theorem crossingPotential_swap (n : ℕ) (i₁ i₂ i₃ i₄ : ι) :
    crossingPotential n i₁ i₂ i₃ i₄ = crossingPotential n i₂ i₁ i₄ i₃ := by
  unfold crossingPotential
  ring

/-- The block matrix of the map that changes the sign of the second basis element of the even
part of the oriented resolution and exchanges the two basis elements of its odd part. -/
def crossingSwapMatrix (R : Type) [CommRing R] : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) R :=
  Matrix.fromBlocks !![1, 0; 0, -1] 0 0 !![0, 1; 1, 0]

/-- The map that changes the sign of the second basis element of the even part and exchanges the
two basis elements of the odd part is its own inverse. -/
theorem toLin'_crossingSwapMatrix_comp_self (R : Type) [CommRing R] :
    Matrix.toLin' (crossingSwapMatrix R) ∘ₗ Matrix.toLin' (crossingSwapMatrix R)
      = LinearMap.id := by
  have h : crossingSwapMatrix R * crossingSwapMatrix R = 1 := by
    unfold crossingSwapMatrix
    rw [Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one]
    congr 1 <;> refine Matrix.ext fun i j => ?_ <;> fin_cases i <;> fin_cases j <;> simp
  rw [← Matrix.toLin'_mul, h, Matrix.toLin'_one]

/-- The map that changes the sign of the second basis element of the even part and exchanges the
two basis elements of the odd part preserves parity and has degree `0` for the degrees of the
oriented resolution with any shift. -/
theorem isGradedMap_crossingSwapMatrix (ι : Type) (n : ℕ) (k : ℤ) :
    IsGradedMap (Pi.basisFun (MvPolynomial ι ℚ) (Fin 2 ⊕ Fin 2))
      (Sum.elim (fun _ => 0) (fun _ => 1))
      (fun g => Sum.elim ![0, 2 - 2 * (n : ℤ)] ![1 - (n : ℤ), 1 - n] g + k)
      (Pi.basisFun (MvPolynomial ι ℚ) (Fin 2 ⊕ Fin 2)) (Sum.elim (fun _ => 0) (fun _ => 1))
      (fun g => Sum.elim ![0, 2 - 2 * (n : ℤ)] ![1 - (n : ℤ), 1 - n] g + k)
      (Matrix.toLin' (crossingSwapMatrix (MvPolynomial ι ℚ))) 0 0 := by
  refine isGradedMap_toLin'_fromBlocks _ _ _ _ (fun i j => ?_) (fun i j => ?_)
  · fin_cases i <;> fin_cases j
    · exact HasDegree.one.congr (by simp)
    · exact HasDegree.zero _
    · exact HasDegree.zero _
    · exact HasDegree.one.neg.congr (by simp)
  · fin_cases i <;> fin_cases j
    · exact HasDegree.zero _
    · exact HasDegree.one.congr (by simp)
    · exact HasDegree.one.congr (by simp)
    · exact HasDegree.zero _

/-- The map that changes the sign of the second basis element of the even part and exchanges the
two basis elements of the odd part carries the differential of the oriented resolution to that
of the oriented resolution with the two outgoing and the two incoming variables exchanged. -/
theorem toLin'_crossingSwapMatrix_comp_resolutionZero (n : ℕ) (x₁ x₂ x₃ x₄ : MvPolynomial ι ℚ) :
    Matrix.toLin' (crossingSwapMatrix (MvPolynomial ι ℚ))
        ∘ₗ Matrix.toLin' (Matrix.fromBlocks 0 (resolutionZeroMatrices n x₁ x₂ x₃ x₄).2
          (resolutionZeroMatrices n x₁ x₂ x₃ x₄).1 0)
      = Matrix.toLin' (Matrix.fromBlocks 0 (resolutionZeroMatrices n x₂ x₁ x₄ x₃).2
          (resolutionZeroMatrices n x₂ x₁ x₄ x₃).1 0)
        ∘ₗ Matrix.toLin' (crossingSwapMatrix (MvPolynomial ι ℚ)) :=
  toLin'_fromBlocks_comp (resolutionZeroMatrices_swap_fst n x₁ x₂ x₃ x₄)
    (resolutionZeroMatrices_swap_snd n x₁ x₂ x₃ x₄)

/-- The opposite of the exchange map is its own inverse. -/
theorem neg_toLin'_crossingSwapMatrix_comp_self (R : Type) [CommRing R] :
    (-Matrix.toLin' (crossingSwapMatrix R)) ∘ₗ (-Matrix.toLin' (crossingSwapMatrix R))
      = LinearMap.id := by
  rw [LinearMap.neg_comp, LinearMap.comp_neg, neg_neg, toLin'_crossingSwapMatrix_comp_self]

/-- The opposite of the exchange map carries the differential of the oriented resolution to that
of the oriented resolution with the two outgoing and the two incoming variables exchanged. -/
theorem neg_toLin'_crossingSwapMatrix_comp_resolutionZero (n : ℕ) (x₁ x₂ x₃ x₄ : MvPolynomial ι ℚ) :
    (-Matrix.toLin' (crossingSwapMatrix (MvPolynomial ι ℚ)))
        ∘ₗ Matrix.toLin' (Matrix.fromBlocks 0 (resolutionZeroMatrices n x₁ x₂ x₃ x₄).2
          (resolutionZeroMatrices n x₁ x₂ x₃ x₄).1 0)
      = Matrix.toLin' (Matrix.fromBlocks 0 (resolutionZeroMatrices n x₂ x₁ x₄ x₃).2
          (resolutionZeroMatrices n x₂ x₁ x₄ x₃).1 0)
        ∘ₗ (-Matrix.toLin' (crossingSwapMatrix (MvPolynomial ι ℚ))) := by
  rw [LinearMap.neg_comp, LinearMap.comp_neg, toLin'_crossingSwapMatrix_comp_resolutionZero]

/-- The identity map preserves parity and has degree `0` for the degrees of the resolution with
a wide edge with any shift. -/
theorem isGradedMap_id_resolutionOne (ι : Type) (n : ℕ) (k : ℤ) :
    IsGradedMap (Pi.basisFun (MvPolynomial ι ℚ) (Fin 2 ⊕ Fin 2))
      (Sum.elim (fun _ => 0) (fun _ => 1))
      (fun g => Sum.elim ![0, 4 - 2 * (n : ℤ)] ![1 - (n : ℤ), 3 - n] g + (-1) + k)
      (Pi.basisFun (MvPolynomial ι ℚ) (Fin 2 ⊕ Fin 2)) (Sum.elim (fun _ => 0) (fun _ => 1))
      (fun g => Sum.elim ![0, 4 - 2 * (n : ℤ)] ![1 - (n : ℤ), 3 - n] g + (-1) + k)
      LinearMap.id 0 0 :=
  IsGradedMap.id

/-- The identity map carries the differential of the resolution with a wide edge to that of the
resolution with the two outgoing and the two incoming variables exchanged. -/
theorem id_comp_resolutionOne (n : ℕ) (x₁ x₂ x₃ x₄ : MvPolynomial ι ℚ) :
    LinearMap.id ∘ₗ Matrix.toLin' (Matrix.fromBlocks 0 (resolutionOneMatrices n x₁ x₂ x₃ x₄).2
          (resolutionOneMatrices n x₁ x₂ x₃ x₄).1 0)
      = Matrix.toLin' (Matrix.fromBlocks 0 (resolutionOneMatrices n x₂ x₁ x₄ x₃).2
          (resolutionOneMatrices n x₂ x₁ x₄ x₃).1 0) ∘ₗ LinearMap.id := by
  rw [resolutionOneMatrices_swap, LinearMap.id_comp, LinearMap.comp_id]

/-- The map `χ₀` with the parameter `1`, followed by the identity map, is the opposite of the
exchange map followed by the map `χ₀` with the parameter `0` and the two outgoing and the two
incoming variables exchanged. -/
theorem id_comp_chiZero (n : ℕ) (x₁ x₂ x₃ x₄ : MvPolynomial ι ℚ) :
    LinearMap.id ∘ₗ Matrix.toLin' (Matrix.fromBlocks (chiZeroMatrices n 1 x₁ x₂ x₃ x₄).1 0 0
          (chiZeroMatrices n 1 x₁ x₂ x₃ x₄).2)
      = Matrix.toLin' (Matrix.fromBlocks (chiZeroMatrices n 0 x₂ x₁ x₄ x₃).1 0 0
          (chiZeroMatrices n 0 x₂ x₁ x₄ x₃).2)
        ∘ₗ (-Matrix.toLin' (crossingSwapMatrix (MvPolynomial ι ℚ))) := by
  rw [LinearMap.id_comp, LinearMap.comp_neg, ← Matrix.toLin'_mul, ← map_neg, crossingSwapMatrix,
    Matrix.fromBlocks_multiply, Matrix.fromBlocks_neg, chiZeroMatrices_swap_fst,
    chiZeroMatrices_swap_snd]
  simp

/-- The map `χ₁` with the parameter `0`, followed by the exchange map, is the map `χ₁` with the
parameter `1` and the two outgoing and the two incoming variables exchanged. -/
theorem toLin'_crossingSwapMatrix_comp_chiOne (n : ℕ) (x₁ x₂ x₃ x₄ : MvPolynomial ι ℚ) :
    Matrix.toLin' (crossingSwapMatrix (MvPolynomial ι ℚ))
        ∘ₗ Matrix.toLin' (Matrix.fromBlocks (chiOneMatrices n 0 x₁ x₂ x₃ x₄).1 0 0
          (chiOneMatrices n 0 x₁ x₂ x₃ x₄).2)
      = Matrix.toLin' (Matrix.fromBlocks (chiOneMatrices n 1 x₂ x₁ x₄ x₃).1 0 0
          (chiOneMatrices n 1 x₂ x₁ x₄ x₃).2) ∘ₗ LinearMap.id := by
  rw [LinearMap.comp_id, ← Matrix.toLin'_mul, crossingSwapMatrix, Matrix.fromBlocks_multiply,
    ← chiOneMatrices_swap_fst, ← chiOneMatrices_swap_snd]
  simp

end swap

variable {ι κ : Type}

/-- The complex in two degrees of the map `χ₁` of a crossing is equivalent to that of the
crossing turned over: the identity map on the resolution with a wide edge and the exchange map
on the oriented resolution carry `χ₁` to the map `χ₁` with the parameter `1`. -/
theorem complexEquiv_double_chiOneB_swap (n : ℕ) (i₁ i₂ i₃ i₄ : ι) {j₀ j₁ : ℤ}
    (h : (ComplexShape.up ℤ).Rel j₀ j₁) :
    ComplexEquiv
      (((ofEqFunctor (crossingPotential_swap n i₁ i₂ i₃ i₄)).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj (HomologicalComplex.double (chiOneB n 0 i₁ i₂ i₃ i₄) h))
      (HomologicalComplex.double (chiOneB n 0 i₂ i₁ i₄ i₃) h) :=
  complexEquiv_ofEq_double (crossingPotential_swap n i₁ i₂ i₃ i₄)
    (chiOneB n 0 i₁ i₂ i₃ i₄) (chiOneB n 0 i₁ i₂ i₃ i₄) (chiOneB n 0 i₂ i₁ i₄ i₃)
    (chiOneB n 1 i₂ i₁ i₄ i₃)
    (LinearMap.id : (Fin 2 ⊕ Fin 2 → MvPolynomial ι ℚ) →ₗ[MvPolynomial ι ℚ]
      (Fin 2 ⊕ Fin 2 → MvPolynomial ι ℚ))
    (LinearMap.id : (Fin 2 ⊕ Fin 2 → MvPolynomial ι ℚ) →ₗ[MvPolynomial ι ℚ]
      (Fin 2 ⊕ Fin 2 → MvPolynomial ι ℚ))
    (Matrix.toLin' (crossingSwapMatrix (MvPolynomial ι ℚ)))
    (Matrix.toLin' (crossingSwapMatrix (MvPolynomial ι ℚ)))
    (isGradedMap_id_resolutionOne ι n n) (isGradedMap_id_resolutionOne ι n n)
    (isGradedMap_crossingSwapMatrix ι n (n - 1)) (isGradedMap_crossingSwapMatrix ι n (n - 1))
    (id_comp_resolutionOne n (MvPolynomial.X i₁) (MvPolynomial.X i₂) (MvPolynomial.X i₃)
      (MvPolynomial.X i₄))
    (toLin'_crossingSwapMatrix_comp_resolutionZero n (MvPolynomial.X i₁) (MvPolynomial.X i₂)
      (MvPolynomial.X i₃) (MvPolynomial.X i₄))
    (LinearMap.id_comp (LinearMap.id : (Fin 2 ⊕ Fin 2 → MvPolynomial ι ℚ) →ₗ[MvPolynomial ι ℚ]
      (Fin 2 ⊕ Fin 2 → MvPolynomial ι ℚ)))
    (LinearMap.id_comp (LinearMap.id : (Fin 2 ⊕ Fin 2 → MvPolynomial ι ℚ) →ₗ[MvPolynomial ι ℚ]
      (Fin 2 ⊕ Fin 2 → MvPolynomial ι ℚ)))
    (toLin'_crossingSwapMatrix_comp_self (MvPolynomial ι ℚ))
    (toLin'_crossingSwapMatrix_comp_self (MvPolynomial ι ℚ))
    (GradedFactorization.Homotopic.refl (chiOneB n 0 i₁ i₂ i₃ i₄))
    (homotopic_chiOne n 1 i₂ i₁ i₄ i₃)
    (toLin'_crossingSwapMatrix_comp_chiOne n (MvPolynomial.X i₁) (MvPolynomial.X i₂)
      (MvPolynomial.X i₃) (MvPolynomial.X i₄)) h

/-- The complex in two degrees of the map `χ₀` of a crossing is equivalent to that of the
crossing turned over: the opposite of the exchange map on the oriented resolution and the
identity map on the resolution with a wide edge carry the map `χ₀` with the parameter `1` to
`χ₀`. -/
theorem complexEquiv_double_chiZeroB_swap (n : ℕ) (i₁ i₂ i₃ i₄ : ι) {j₀ j₁ : ℤ}
    (h : (ComplexShape.up ℤ).Rel j₀ j₁) :
    ComplexEquiv
      (((ofEqFunctor (crossingPotential_swap n i₁ i₂ i₃ i₄)).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj (HomologicalComplex.double (chiZeroB n 0 i₁ i₂ i₃ i₄) h))
      (HomologicalComplex.double (chiZeroB n 0 i₂ i₁ i₄ i₃) h) :=
  complexEquiv_ofEq_double (crossingPotential_swap n i₁ i₂ i₃ i₄)
    (chiZeroB n 0 i₁ i₂ i₃ i₄) (chiZeroB n 1 i₁ i₂ i₃ i₄) (chiZeroB n 0 i₂ i₁ i₄ i₃)
    (chiZeroB n 0 i₂ i₁ i₄ i₃)
    (-Matrix.toLin' (crossingSwapMatrix (MvPolynomial ι ℚ)))
    (-Matrix.toLin' (crossingSwapMatrix (MvPolynomial ι ℚ)))
    (LinearMap.id : (Fin 2 ⊕ Fin 2 → MvPolynomial ι ℚ) →ₗ[MvPolynomial ι ℚ]
      (Fin 2 ⊕ Fin 2 → MvPolynomial ι ℚ))
    (LinearMap.id : (Fin 2 ⊕ Fin 2 → MvPolynomial ι ℚ) →ₗ[MvPolynomial ι ℚ]
      (Fin 2 ⊕ Fin 2 → MvPolynomial ι ℚ))
    (isGradedMap_crossingSwapMatrix ι n (1 - n)).neg
    (isGradedMap_crossingSwapMatrix ι n (1 - n)).neg
    (isGradedMap_id_resolutionOne ι n (-n)) (isGradedMap_id_resolutionOne ι n (-n))
    (neg_toLin'_crossingSwapMatrix_comp_resolutionZero n (MvPolynomial.X i₁) (MvPolynomial.X i₂)
      (MvPolynomial.X i₃) (MvPolynomial.X i₄))
    (id_comp_resolutionOne n (MvPolynomial.X i₁) (MvPolynomial.X i₂) (MvPolynomial.X i₃)
      (MvPolynomial.X i₄))
    (neg_toLin'_crossingSwapMatrix_comp_self (MvPolynomial ι ℚ))
    (neg_toLin'_crossingSwapMatrix_comp_self (MvPolynomial ι ℚ))
    (LinearMap.id_comp (LinearMap.id : (Fin 2 ⊕ Fin 2 → MvPolynomial ι ℚ) →ₗ[MvPolynomial ι ℚ]
      (Fin 2 ⊕ Fin 2 → MvPolynomial ι ℚ)))
    (LinearMap.id_comp (LinearMap.id : (Fin 2 ⊕ Fin 2 → MvPolynomial ι ℚ) →ₗ[MvPolynomial ι ℚ]
      (Fin 2 ⊕ Fin 2 → MvPolynomial ι ℚ)))
    (homotopic_chiZero n 1 i₁ i₂ i₃ i₄).symm
    (GradedFactorization.Homotopic.refl (chiZeroB n 0 i₂ i₁ i₄ i₃))
    (id_comp_chiZero n (MvPolynomial.X i₁) (MvPolynomial.X i₂) (MvPolynomial.X i₃)
      (MvPolynomial.X i₄)) h

/-- **The complex of a crossing turned over.**  Turning a crossing over exchanges the two
outgoing and the two incoming marks and keeps the sign; the complex of the crossing does not
change up to equivalence. -/
theorem piece_crossing_swap (n : ℕ) (s : Bool) (i₁ i₂ i₃ i₄ : ι) :
    ((PieceCode.crossing s i₁ i₂ i₃ i₄).piece n).Equiv
      ((PieceCode.crossing s i₂ i₁ i₄ i₃).piece n) := by
  refine ⟨crossingPotential_swap n i₁ i₂ i₃ i₄, ?_⟩
  cases s
  · exact complexEquiv_double_chiOneB_swap n i₁ i₂ i₃ i₄
      (show (ComplexShape.up ℤ).Rel (-1) 0 by simp)
  · exact complexEquiv_double_chiZeroB_swap n i₁ i₂ i₃ i₄
      (show (ComplexShape.up ℤ).Rel 0 1 by simp)

/-- The tensor products of two lists of complexes which are equivalent factor by factor are
equivalent. -/
theorem complex.Piece.Equiv.tensorList_of_forall₂ {n : ℕ} {l l' : List (complex.Piece ι n)}
    (h : List.Forall₂ complex.Piece.Equiv l l') :
    (complex.Piece.tensorList l).Equiv (complex.Piece.tensorList l') := by
  induction h with
  | nil => exact complex.Piece.Equiv.refl _
  | cons hP hl ih =>
    cases hl with
    | nil => exact hP
    | cons hQ hl' => exact hP.tensor ih

/-- A wiring in which a crossing is turned over has an equivalent complex, over any boundary. -/
theorem complexEquiv_wiringComplex_crossing_swap (n : ℕ) (s : Bool) (i₁ i₂ i₃ i₄ : ι)
    (l₁ l₂ : List (PieceCode ι)) (f : κ → ι) (w : MvPolynomial κ ℚ) :
    ComplexEquiv (wiringComplex n (l₁ ++ PieceCode.crossing s i₁ i₂ i₃ i₄ :: l₂) f w)
      (wiringComplex n (l₁ ++ PieceCode.crossing s i₂ i₁ i₄ i₃ :: l₂) f w) := by
  refine complexEquiv_wiringComplex_of_equiv (complex.Piece.Equiv.tensorList_of_forall₂ ?_) f w
  rw [List.map_append, List.map_append, List.map_cons, List.map_cons]
  exact List.rel_append (List.forall₂_same.2 fun P _ => complex.Piece.Equiv.refl P)
    (List.Forall₂.cons (piece_crossing_swap n s i₁ i₂ i₃ i₄)
      (List.forall₂_same.2 fun P _ => complex.Piece.Equiv.refl P))

end KhovanovRozansky
