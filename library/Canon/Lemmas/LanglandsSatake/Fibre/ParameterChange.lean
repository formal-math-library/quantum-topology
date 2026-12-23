/-
Changing the parameter of the maps of the family of twisted products.
-/
import Canon.Lemmas.LanglandsSatake.Fibre.FamilyMaps

/-!
# Changing the parameter of the family

A map of algebras `φ : R → R'` changes the parameter of a product with `Spec R`.  The maps of the
family of twisted products of monic `f` and `h` over `R` become those of their images over `R'`.

## Main definitions

* `LanglandsSatake.parameterChange`: `(x, s') ↦ (x, φ(s'))`.

## Main results

* `LanglandsSatake.parameterChange_familyLattice`,
  `LanglandsSatake.parameterChange_familyInclusion`.
* `LanglandsSatake.parameterChange_familyQ`, `LanglandsSatake.parameterChange_familyInclusionProd`,
  `LanglandsSatake.parameterChange_familyPair`.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry LanglandsStatement Grassmannian Polynomial

namespace LanglandsSatake

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] (ρ : MatrixRealisation k H)
  {R R' : Type u} [CommRing R] [Algebra k R] [CommRing R'] [Algebra k R'] (φ : R →ₐ[k] R')
  {N a B : ℕ}

/-- The change of the parameter of a product. -/
def parameterChange (X : Over (Spec (CommRingCat.of k))) :
    X ⨯ baseOver k R' ⟶ X ⨯ baseOver k R :=
  prod.map (𝟙 X) (baseMap k φ)

/-- The change of the parameter is natural in the other factor. -/
theorem prod_map_parameterChange {X Y : Over (Spec (CommRingCat.of k))} (g : X ⟶ Y) :
    prod.map g (𝟙 _) ≫ parameterChange φ Y = parameterChange φ X ≫ prod.map g (𝟙 _) := by
  rw [parameterChange, parameterChange, prod.map_map, prod.map_map, Category.comp_id,
    Category.id_comp, Category.id_comp, Category.comp_id]

/-- Families of graphs commute with a change of the parameter. -/
theorem parameterChange_familyActHom {A : ℕ} {r : Fin ρ.count → Type} [∀ j, Fintype (r j)]
    [∀ j, DecidableEq (r j)] (G : ∀ j, Matrix (ρ.Slots j A ⊕ r j) (ρ.Slots j B) R)
    (hG : ∀ j, ∃ D : Matrix (ρ.Slots j B) (ρ.Slots j A ⊕ r j) R, G j * D = 1)
    (G' : ∀ j, Matrix (ρ.Slots j A ⊕ r j) (ρ.Slots j B) R')
    (hG' : ∀ j, ∃ D : Matrix (ρ.Slots j B) (ρ.Slots j A ⊕ r j) R', G' j * D = 1)
    (h : ∀ j, (G j).map φ = G' j) :
    parameterChange φ _ ≫ familyActHom ρ G hG =
      familyActHom ρ G' hG' ≫ parameterChange φ _ := by
  have hg : baseMap k φ ≫ familyGraph ρ G hG = familyGraph ρ G' hG' :=
    graphAmbient_hom_ext ρ fun j => by
      rw [Category.assoc, familyGraph_proj, familyGraph_proj]
      exact baseMap_matrixGraphHom φ _ _ _ _ (h j)
  rw [familyActHom, familyActHom, parameterChange, parameterChange]
  refine Limits.prod.hom_ext ?_ ?_
  · simp only [Category.assoc, prod.lift_fst, prod.map_fst,
      Category.comp_id, prod.comp_lift_assoc, prod.map_snd_assoc, hg]
  · simp only [Category.assoc, prod.lift_snd, prod.map_snd, prod.lift_snd_assoc]

/-- The projections of graphs to lattices commute with a change of the parameter. -/
theorem parameterChange_familyLattice {f : R[X]} (hf : f.Monic) (hfa : f.natDegree = a)
    {f' : R'[X]} (hf' : f'.Monic) (hfa' : f'.natDegree = a) (h : f.map φ.toRingHom = f') :
    parameterChange φ _ ≫ familyLattice ρ B f hf hfa =
      familyLattice ρ B f' hf' hfa' ≫ parameterChange φ _ := by
  rw [familyLattice, familyLattice, parameterChange, parameterChange]
  refine Limits.prod.hom_ext ?_ ?_
  · simp only [Category.assoc, prod.lift_fst, prod.map_fst, Category.comp_id,
      prod.comp_lift_assoc, prod.map_snd_assoc, baseMap_familyOrigin ρ φ hf hfa hf' hfa' h]
  · simp only [Category.assoc, prod.lift_snd, prod.map_snd, prod.lift_snd_assoc]

omit [Algebra k R] [Algebra k R'] in
/-- The rows of the inclusion of windows commute with a change of rings. -/
theorem slotWindowInclusion_map (ψ : R →+* R') (hB : N + a = B) {h f : R[X]} (hh : h.Monic)
    (hf : f.Monic) (j : Fin ρ.count) :
    (slotWindowInclusion ρ hB h f j).map ψ =
      slotWindowInclusion ρ hB (h.map ψ) (f.map ψ) j := by
  rw [slotWindowInclusion, slotWindowInclusion, ← windowInclusion_map ψ hh hf,
    Matrix.submatrix_map]

/-- The inclusions of windows commute with a change of the parameter. -/
theorem parameterChange_familyInclusion (hB : N + a = B) {h f : R[X]} (hh : h.Monic)
    (hhN : h.natDegree = N) (hf : f.Monic) (hfa : f.natDegree = a) {h' f' : R'[X]}
    (hh' : h'.Monic) (hhN' : h'.natDegree = N) (hf' : f'.Monic) (hfa' : f'.natDegree = a)
    (eh : h.map φ.toRingHom = h') (ef : f.map φ.toRingHom = f') :
    parameterChange φ _ ≫ familyInclusion ρ hB h f hh hhN hf hfa =
      familyInclusion ρ hB h' f' hh' hhN' hf' hfa' ≫ parameterChange φ _ := by
  rw [familyInclusion, familyInclusion]
  refine parameterChange_familyActHom ρ φ _ _ _ _ fun j => ?_
  subst eh ef
  exact slotWindowInclusion_map ρ φ.toRingHom hB hh hf j

/-- The projection that keeps the parameter commutes with a change of it. -/
theorem parameterChange_lift_fst (X Z : Over (Spec (CommRingCat.of k))) :
    parameterChange φ (X ⨯ Z) ≫ prod.lift (prod.fst ≫ prod.fst) prod.snd =
      prod.lift (prod.fst ≫ prod.fst) prod.snd ≫ parameterChange φ X := by
  rw [parameterChange, parameterChange, prod.comp_lift, prod.lift_map, prod.map_fst_assoc,
    Category.id_comp, Category.comp_id, prod.map_snd]

/-- A map with a further factor inserted commutes with a change of the parameter. -/
theorem parameterChange_insertFactor {X Y Z : Over (Spec (CommRingCat.of k))}
    {e : X ⨯ baseOver k R ⟶ Y ⨯ baseOver k R} {e' : X ⨯ baseOver k R' ⟶ Y ⨯ baseOver k R'}
    (he : parameterChange φ X ≫ e = e' ≫ parameterChange φ Y) :
    parameterChange φ (X ⨯ Z) ≫ insertFactor Z e =
      insertFactor Z e' ≫ parameterChange φ (Y ⨯ Z) := by
  rw [insertFactor, insertFactor]
  refine Limits.prod.hom_ext (Limits.prod.hom_ext ?_ ?_) ?_
  · simp only [Category.assoc, prod.lift_fst]
    rw [reassoc_of% parameterChange_lift_fst φ, reassoc_of% he]
    simp only [parameterChange, prod.map_fst, prod.map_fst_assoc, prod.lift_fst,
      prod.lift_fst_assoc, Category.comp_id, Category.id_comp]
  · rw [parameterChange, parameterChange]
    simp only [Category.assoc, prod.lift_fst_assoc, prod.lift_snd, prod.map_fst_assoc,
      Category.id_comp]
  · rw [parameterChange, parameterChange]
    simp only [Category.assoc, prod.lift_snd, prod.map_snd, prod.lift_snd_assoc]

/-- The map `q` commutes with a change of the parameter. -/
theorem parameterChange_familyQ {f : R[X]} (hf : f.Monic) (hfa : f.natDegree = a) {f' : R'[X]}
    (hf' : f'.Monic) (hfa' : f'.natDegree = a) (h : f.map φ.toRingHom = f') :
    parameterChange φ _ ≫ familyQ ρ B f hf hfa =
      familyQ ρ B f' hf' hfa' ≫ parameterChange φ _ := by
  rw [familyQ, familyQ]
  exact parameterChange_insertFactor φ (parameterChange_familyLattice ρ φ hf hfa hf' hfa' h)

/-- The map `e` commutes with a change of the parameter. -/
theorem parameterChange_familyInclusionProd (hB : N + a = B) {h f : R[X]} (hh : h.Monic)
    (hhN : h.natDegree = N) (hf : f.Monic) (hfa : f.natDegree = a) {h' f' : R'[X]}
    (hh' : h'.Monic) (hhN' : h'.natDegree = N) (hf' : f'.Monic) (hfa' : f'.natDegree = a)
    (eh : h.map φ.toRingHom = h') (ef : f.map φ.toRingHom = f') :
    parameterChange φ _ ≫ familyInclusionProd ρ hB h f hh hhN hf hfa =
      familyInclusionProd ρ hB h' f' hh' hhN' hf' hfa' ≫ parameterChange φ _ := by
  rw [familyInclusionProd, familyInclusionProd]
  exact parameterChange_insertFactor φ
    (parameterChange_familyInclusion ρ φ hB hh hhN hf hfa hh' hhN' hf' hfa' eh ef)

/-- The map to pairs commutes with a change of the parameter. -/
theorem parameterChange_familyPair {f : R[X]} (hf : f.Monic) (hfa : f.natDegree = a) {f' : R'[X]}
    (hf' : f'.Monic) (hfa' : f'.natDegree = a) (h : f.map φ.toRingHom = f') :
    parameterChange φ _ ≫ familyPair ρ B f hf hfa =
      familyPair ρ B f' hf' hfa' ≫ parameterChange φ _ := by
  rw [familyPair, familyPair]
  refine Limits.prod.hom_ext (Limits.prod.hom_ext ?_ ?_) ?_
  · simp only [Category.assoc, prod.lift_fst]
    rw [reassoc_of% parameterChange_lift_fst φ, reassoc_of% parameterChange_familyLattice ρ φ hf hfa hf' hfa' h]
    simp only [parameterChange, prod.map_fst, prod.map_fst_assoc, prod.lift_fst,
      prod.lift_fst_assoc, Category.comp_id, Category.id_comp]
  · rw [parameterChange, parameterChange]
    simp only [Category.assoc, prod.lift_fst_assoc, prod.lift_snd, prod.map_fst_assoc,
      Category.id_comp]
  · rw [parameterChange, parameterChange]
    simp only [Category.assoc, prod.lift_snd, prod.map_snd, prod.lift_snd_assoc]

end LanglandsSatake

end
