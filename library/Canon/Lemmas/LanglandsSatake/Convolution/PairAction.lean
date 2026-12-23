import Canon.Lemmas.LanglandsSatake.Convolution.ProductImageLeftInvariance
import Canon.Lemmas.LanglandsSatake.Convolution.GraphShearInvariance
import Canon.LanglandsSatake.Convolution

/-!
# The jets acting on pairs of lattices

The jets of the arc group act on both lattices of a pair.  The map from graphs and lattices to pairs
commutes with them, so the twisted exterior product of modules is equivariant for the jets when its
first factor is.

## Main definitions

* `LanglandsSatake.pairJetAction`: the action on pairs of lattices.

## Main results

* `LanglandsSatake.graphPair_pairJetAction`: the map to pairs commutes with the jets.
* `LanglandsSatake.isInvariantAlong_pairJetAction_twistedProduct`: twisted products are equivariant.
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory Limits DerivedGeometry ClassicalLanglands
  ClassicalLanglands.ProperComparison LanglandsStatement

namespace LanglandsSatake

section Cartesian

variable {D : Type*} [Category* D] [HasFiniteProducts D] {A B J : D}

/-- The action on both factors of a product. -/
abbrev pairedAction (α : A ⨯ J ⟶ A) (β : B ⨯ J ⟶ B) : (A ⨯ B) ⨯ J ⟶ A ⨯ B :=
  prod.lift (prod.map prod.fst (𝟙 J) ≫ α) (prod.map prod.snd (𝟙 J) ≫ β)

/-- The action on both factors of a product is invertible with the acting object. -/
theorem isIso_lift_pairedAction (α : A ⨯ J ⟶ A) (β : B ⨯ J ⟶ B) [IsIso (prod.lift α prod.snd)]
    [IsIso (prod.lift β prod.snd)] : IsIso (prod.lift (pairedAction α β) prod.snd) := by
  have := isIso_lift_lift_prod_map_fst (B := B) α
  have := isIso_lift_associator_prod_map (A := A) β
  have h : prod.lift (pairedAction α β) prod.snd =
      prod.lift (prod.lift (prod.map prod.fst (𝟙 J) ≫ α) (prod.fst ≫ prod.snd))
          (prod.snd : (A ⨯ B) ⨯ J ⟶ J) ≫
        prod.lift ((prod.associator A B J).hom ≫ prod.map (𝟙 A) β) prod.snd := by
    have e : prod.lift (prod.lift (prod.map prod.fst (𝟙 J) ≫ α) (prod.fst ≫ prod.snd))
        (prod.snd : (A ⨯ B) ⨯ J ⟶ J) ≫ (prod.associator A B J).hom ≫ prod.snd =
          prod.map prod.snd (𝟙 J) := by
      ext <;> simp [prod.lift_fst, prod.lift_snd, prod.lift_fst_assoc]
    ext
    · simp [prod.lift_fst, prod.lift_fst_assoc]
    · simp only [prod.lift_fst, prod.lift_snd, Category.assoc, prod.map_snd]
      rw [← e, Category.assoc, Category.assoc]
    · simp [prod.lift_snd]
  rw [h]
  infer_instance

end Cartesian

section Jets

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] (ρ : MatrixRealisation k H)
  (a b : ℕ)

/-- The jets acting on the windows. -/
abbrev latticeJetAction : ρ.latticeAmbient b k ⨯ affineJetScheme k H (2 * b) ⟶
    ρ.latticeAmbient b k :=
  prod.lift (prod.snd ≫ jetGraph ρ b) prod.fst ≫ graphAct ρ b b

/-- The action of the jets on the windows is invertible with the jet. -/
theorem isIso_lift_latticeJetAction : IsIso (prod.lift (latticeJetAction ρ b) prod.snd) := by
  have h₁ := shearHom_comp (ρ := ρ) (𝟙 (affineJetScheme k H (2 * b)))
    (fun j => ρ.jetMatrix_rightInverse j b)
    (fun j => ⟨_, Matrix.nonsing_inv_mul _ (isUnit_det_jetMatrix ρ b j)⟩)
    fun j => Matrix.mul_nonsing_inv _ (isUnit_det_jetMatrix ρ b j)
  have h₂ := shearHom_comp (ρ := ρ) (𝟙 (affineJetScheme k H (2 * b)))
    (fun j => ⟨_, Matrix.nonsing_inv_mul _ (isUnit_det_jetMatrix ρ b j)⟩)
    (fun j => ρ.jetMatrix_rightInverse j b)
    fun j => Matrix.nonsing_inv_mul _ (isUnit_det_jetMatrix ρ b j)
  have : IsIso (shearHom (ρ := ρ) (𝟙 (affineJetScheme k H (2 * b))) (fun j => ρ.jetMatrix j b)
    fun j => ρ.jetMatrix_rightInverse j b) := ⟨_, h₁, h₂⟩
  have e : prod.lift (latticeJetAction ρ b) prod.snd =
      (Limits.prod.braiding _ _).hom ≫ shearHom (𝟙 (affineJetScheme k H (2 * b)))
        (fun j => ρ.jetMatrix j b) (fun j => ρ.jetMatrix_rightInverse j b) ≫
          (Limits.prod.braiding _ _).hom := by
    ext1
    · simp only [prod.lift_fst, Category.assoc, Limits.prod.braiding_hom, prod.lift_snd,
        shearHom_jet_snd, Category.id_comp, prod.comp_lift_assoc, prod.lift_fst_assoc]
    · simp only [prod.lift_snd, Category.assoc, Limits.prod.braiding_hom, prod.lift_fst,
        shearHom_jet_fst]
  rw [e]
  infer_instance

/-- The jets acting on the pairs of lattices. -/
abbrev pairJetAction : pairAmbient ρ b ⨯ affineJetScheme k H (2 * b) ⟶ pairAmbient ρ b :=
  pairedAction (latticeJetAction ρ b) (latticeJetAction ρ b)

/-- The map to pairs of lattices commutes with the jets. -/
theorem graphPair_pairJetAction :
    prod.map (graphPair ρ a b) (𝟙 (affineJetScheme k H (2 * b))) ≫ pairJetAction ρ b =
      prod.lift (prod.map prod.fst (𝟙 _) ≫ prod.lift (prod.snd ≫ jetGraph ρ b) prod.fst ≫
        graphComp ρ a b b) (prod.fst ≫ prod.snd) ≫ graphPair ρ a b := by
  have hact := map_lift_comp_of_assoc (jetGraph ρ b) _ _ _ (graphComp_act ρ a b b)
  have hlat : (prod.lift (prod.snd ≫ jetGraph ρ b) prod.fst ≫ graphComp ρ a b b) ≫
      graphLattice ρ a b = prod.map (graphLattice ρ a b) (𝟙 _) ≫ latticeJetAction ρ b := by
    rw [Category.assoc, graphComp_lattice, prod.lift_map_assoc, prod.comp_lift_assoc,
      prod.map_snd_assoc, prod.map_fst, Category.comp_id, Category.id_comp]
  ext1
  · have e : prod.map (graphPair ρ a b) (𝟙 (affineJetScheme k H (2 * b))) ≫
        prod.map prod.fst (𝟙 _) =
          prod.map prod.fst (𝟙 _) ≫ prod.map (graphLattice ρ a b) (𝟙 _) := by
      rw [prod.map_map, prod.map_map, graphPair, prod.lift_fst]
    rw [Category.assoc, prod.lift_fst, ← Category.assoc, e, Category.assoc, ← hlat, graphPair]
    simp only [Category.assoc, prod.lift_fst, prod.lift_fst_assoc]
  · have e : prod.map (graphPair ρ a b) (𝟙 (affineJetScheme k H (2 * b))) ≫
        prod.map prod.snd (𝟙 _) = prod.map (graphAct ρ a b) (𝟙 _) := by
      rw [prod.map_map, graphPair, prod.lift_snd, Category.comp_id]
    rw [Category.assoc, prod.lift_snd, ← Category.assoc, e, hact, Category.assoc, graphPair,
      prod.lift_snd]

end Jets

attribute [local instance] MatrixRealisation.smooth_latticeAmbient smooth_graphAmbient

variable {k H : Type u} [Field k] [CharZero k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  (ρ : MatrixRealisation k H) {a b : ℕ} [Algebra.Smooth k H]
  {B : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient b k))}
  {C : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient a k))}

attribute [local instance] smooth_prod

/-- **The twisted exterior product is equivariant** for the jets acting on pairs of lattices when
its first factor is. -/
theorem isInvariantAlong_pairJetAction_twistedProduct (hB : IsHolonomicDModule B)
    (hC : IsHolonomicDModule C) {d : ℕ}
    (hd : SmoothOfRelativeDimension d (affineJetScheme k H (2 * b)).hom) (hab : a ≤ b)
    (h : IsInvariantAlong (ρ.ambientAction b) (ρ.ambientProjection b (JetAlgebra k H (2 * b))) B) :
    IsInvariantAlong (pairJetAction ρ b) prod.fst (((twistedProduct ρ a b).obj B).obj C) := by
  let : ∀ Y : Over (Spec (CommRingCat.of k)),
      HasDerivedCategory.{u + 1} (SheafOfModules.{u} (differentialOperatorSheaf Y)) :=
    fun _ => HasDerivedCategory.standard _
  have := JetAlgebra.smooth k H (2 * b)
  have hJ : smoothSeparated k (affineJetScheme k H (2 * b)) :=
    smoothSeparated_baseOver (k := k) (JetAlgebra k H (2 * b))
  have hG := smoothSeparated_graphAmbient ρ a b
  have hL := smoothSeparated_latticeAmbient ρ b
  have hS := smoothSeparated_prod hG (smoothSeparated_latticeAmbient ρ a)
  have hT := smoothSeparated_prod hL hL
  have := hJ.1
  have := isIso_lift_latticeJetAction ρ b
  have := isIso_lift_pairedAction (latticeJetAction ρ b) (latticeJetAction ρ b)
  have := isIso_lift_leftTranslation ρ (a := a) (b := b)
  have := isIso_lift_lift_prod_map_fst (B := ρ.latticeAmbient a k)
    (prod.lift (prod.snd ≫ jetGraph ρ b) prod.fst ≫ graphComp ρ a b b)
  obtain ⟨eB⟩ := nonempty_transferPullback_graphLift_iso ρ hd hab hG hL hJ
    (smoothSeparated_familySource ρ (JetAlgebra k H (2 * b)) b) hB h
  obtain ⟨eP⟩ := nonempty_transferPullback_lift_externalProduct_iso
    (prod.lift (prod.snd ≫ jetGraph ρ b) prod.fst ≫ graphComp ρ a b b) (N := C) eB
  have hp : SmoothOfRelativeDimension d
      (prod.fst : pairAmbient ρ b ⨯ affineJetScheme k H (2 * b) ⟶ _).left :=
    smoothOfRelativeDimension_prod_fst b d _
  have ha : SmoothOfRelativeDimension d (pairJetAction ρ b).left := by
    have : IsIso (prod.lift (pairJetAction ρ b) prod.snd).left :=
      inferInstanceAs (IsIso ((Over.forget _).map _))
    have h : SmoothOfRelativeDimension (0 + d) ((prod.lift (pairJetAction ρ b) prod.snd).left ≫
      (prod.fst : pairAmbient ρ b ⨯ affineJetScheme k H (2 * b) ⟶ _).left) := inferInstance
    rwa [zero_add, ← Over.comp_left, prod.lift_fst] at h
  exact isInvariantAlong_homology_directImage_single hS hT (smoothSeparated_prod hS hJ)
    (smoothSeparated_prod hT hJ) (graphPair ρ a b) (prod.map (graphPair ρ a b) (𝟙 _))
    (pairJetAction ρ b) prod.fst
    (prod.lift (prod.map prod.fst (𝟙 _) ≫
      prod.lift (prod.snd ≫ jetGraph ρ b) prod.fst ≫ graphComp ρ a b b) (prod.fst ≫ prod.snd))
    prod.fst ha hp
    (isPullback_prod_map_of_isIso_lift (graphPair ρ a b) _ _ (graphPair_pairJetAction ρ a b))
    (isPullback_prod_map_left (graphPair ρ a b) _)
    (isHolonomicDModule_externalProduct hS.1 (isHolonomicDModule_graphLift ρ hB) hC) eP _

end LanglandsSatake
