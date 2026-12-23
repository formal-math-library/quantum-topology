import Canon.Lemmas.LinkPoly.FoamEvaluation.KhovanovHomology

/-!
# Khovanov's complex as a quotient

The complex of an uncoloured diagram over the symmetric polynomials in three variables has
Khovanov's complex `F(D)` as its quotient by the symmetric polynomials without constant term, in
every degree. Two diagrams have homotopy equivalent complexes at `x₁ = x₂ = x₃ = 0` exactly when
their Khovanov complexes are homotopy equivalent.

## Main results

* `GlFoam.DrawnDiagram.exists_complex_specialComplex`,
  `GlFoam.DrawnDiagram.exists_complex_khovanovComplex`: the quotients.
* `GlFoam.DrawnDiagram.specialHomotopyEquivalent_iff_khovanovComplex`: the homotopy equivalences.
-/

set_option maxSynthPendingDepth 3

open CategoryTheory TensorProduct

namespace GlFoam.DrawnDiagram

/-- An extension of coefficients from `k` to `k` changes nothing. -/
theorem exists_of_mem_baseChange {k M : Type} [CommRing k] [AddCommGroup M] [Module k M]
    {P : Submodule k M} {y : k ⊗[k] M} (hy : y ∈ P.baseChange k) :
    ∃ x ∈ P, (1 : k) ⊗ₜ[k] x = y := by
  obtain ⟨t, rfl⟩ := hy
  refine ⟨_, (TensorProduct.lid k _ t).2, ?_⟩
  conv_rhs => rw [← (TensorProduct.lid k _).symm_apply_apply t]
  rfl

theorem one_tmul_eq_zero {k M : Type} [CommRing k] [AddCommGroup M] [Module k M] {x : M} :
    (1 : k) ⊗ₜ[k] x = 0 ↔ x = 0 :=
  (TensorProduct.lid k M).symm.map_eq_zero_iff

/-- **The complex at `x₁ = … = x_N = 0` is a quotient** of the complex over symmetric polynomials,
by the multiples of those without constant term. -/
theorem exists_complex_specialComplex (D : DrawnDiagram) (N : ℕ) (k : Type) [CommRing k] (j : ℤ) :
    ∃ π : ∀ i, (D.complex N k).2 i j →ₗ[k] (D.specialComplex N k k j).X i,
      (∀ i, Function.Surjective (π i)) ∧
        (∀ i x, π i x = 0 ↔ x.1 ∈ augmentationIdeal N k •
          (⊤ : Submodule (SymPoly N k) ((D.complex N k).1.X i))) ∧
        ∀ i x y, ((D.complex N k).1.d i (i + 1)).hom x.1 = y.1 →
          π (i + 1) y = ((D.specialComplex N k k j).d i (i + 1)).hom (π i x) := by
  let ρ (i : ℤ) : D.chainPart N k i j →ₗ[k] D.specialPart N k k i j :=
    { toFun := fun x => ⟨(1 : k) ⊗ₜ Submodule.Quotient.mk x.1,
        Submodule.tmul_mem_baseChange_of_mem 1 ⟨x.1, x.2, rfl⟩⟩
      map_add' := fun x y => Subtype.ext <| by
        simp only [Submodule.coe_add, Submodule.Quotient.mk_add, tmul_add]
      map_smul' := fun c x => Subtype.ext <| by
        simp only [SetLike.val_smul, Submodule.Quotient.mk_smul, tmul_smul, RingHom.id_apply] }
  refine ⟨ρ, fun i => ?_, fun i x => ?_, fun i x y hxy => ?_⟩
  · rintro ⟨y, hy⟩
    obtain ⟨_, ⟨x, hx, rfl⟩, hxy⟩ := exists_of_mem_baseChange hy
    exact ⟨⟨x, hx⟩, Subtype.ext hxy⟩
  · refine (Subtype.ext_iff.trans one_tmul_eq_zero).trans ?_
    exact Submodule.Quotient.mk_eq_zero _
  · simp only [complex, CochainComplex.of_d] at hxy
    simp only [specialComplex, CochainComplex.of_d]
    exact Subtype.ext (congrArg (fun z => (1 : k) ⊗ₜ[k]
      (Submodule.Quotient.mk z : D.ReducedChain N k (i + 1))) hxy.symm)

variable {D D' : DrawnDiagram} {s : Finset (Fin D.numCrossings) → Fin D.numCrossings → ℤˣ}
  {s' : Finset (Fin D'.numCrossings) → Fin D'.numCrossings → ℤˣ}

/-- **Khovanov's complex is a quotient.** For `N = 3`, `k = ℤ` and an uncoloured diagram, the part
of degree `j` of the complex of the diagram, modulo the multiples of symmetric polynomials without
constant term, is the part of degree `j` of Khovanov's complex `F(D)`. -/
theorem exists_complex_khovanovComplex (h : D.IsUncoloured) (hs : IsCubeSign s) (j : ℤ) :
    ∃ π : ∀ i, (D.complex 3 ℤ).2 i j →+ (D.khovanovComplex h hs j).X i,
      (∀ i, Function.Surjective (π i)) ∧
        (∀ i x, π i x = 0 ↔ x.1 ∈ augmentationIdeal 3 ℤ •
          (⊤ : Submodule (SymPoly 3 ℤ) ((D.complex 3 ℤ).1.X i))) ∧
        ∀ i x y, ((D.complex 3 ℤ).1.d i (i + 1)).hom x.1 = y.1 →
          π (i + 1) y = ((D.khovanovComplex h hs j).d i (i + 1)).hom (π i x) := by
  obtain ⟨e⟩ := D.nonempty_specialComplex_iso_khovanovComplex h hs j
  obtain ⟨π, h1, h2, h3⟩ := D.exists_complex_specialComplex 3 ℤ j
  have he (i : ℤ) : Function.Bijective (e.hom.f i).hom :=
    (HomologicalComplex.Hom.isoApp e i).toLinearEquiv.bijective
  refine ⟨fun i => (e.hom.f i).hom.toAddMonoidHom.comp (π i).toAddMonoidHom,
    fun i => (he i).2.comp (h1 i), fun i x => (map_eq_zero_iff _ (he i).1).trans (h2 i x),
    fun i x y hxy => ?_⟩
  refine (congrArg (e.hom.f (i + 1)).hom (h3 i x y hxy)).trans ?_
  exact congrArg (fun f => f.hom (π i x)) (e.hom.comm i (i + 1)).symm

/-- **The complexes at `x₁ = x₂ = x₃ = 0` are homotopy equivalent exactly when Khovanov's complexes
are**, for `N = 3`, `k = L = ℤ` and uncoloured diagrams. -/
theorem specialHomotopyEquivalent_iff_khovanovComplex (h : D.IsUncoloured) (hs : IsCubeSign s)
    (h' : D'.IsUncoloured) (hs' : IsCubeSign s') : SpecialHomotopyEquivalent 3 ℤ ℤ D D' ↔
      ∀ j, Nonempty (HomotopyEquiv (D.khovanovComplex h hs j) (D'.khovanovComplex h' hs' j)) := by
  refine forall_congr' fun j => ?_
  obtain ⟨e⟩ := D.nonempty_specialComplex_iso_khovanovComplex h hs j
  obtain ⟨e'⟩ := D'.nonempty_specialComplex_iso_khovanovComplex h' hs' j
  exact ⟨fun ⟨f⟩ => ⟨((HomotopyEquiv.ofIso e.symm).trans f).trans (HomotopyEquiv.ofIso e')⟩,
    fun ⟨f⟩ => ⟨((HomotopyEquiv.ofIso e).trans f).trans (HomotopyEquiv.ofIso e'.symm)⟩⟩

end GlFoam.DrawnDiagram
