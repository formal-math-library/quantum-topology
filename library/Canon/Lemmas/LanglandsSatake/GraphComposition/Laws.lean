/-
Composition of graphs is associative and compatible with the action on windows.
-/
import Canon.LanglandsSatake.GraphComposition

/-!
# The laws of the composition of graphs

Composing graphs is associative, the action of a composite is the composite of the actions, and
the lattice of a composite is the image of the lattice of the second graph under the first.

## Main results

* `LanglandsSatake.graphComp_assoc`, `LanglandsSatake.graphComp_act`,
  `LanglandsSatake.graphComp_lattice`.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry LanglandsStatement Grassmannian

namespace LanglandsSatake

section Factor

variable {K : Type u} [CommRing K] {ι κ ν ξ : Type u} [Fintype ι] [Fintype κ] [Fintype ν]
  [Fintype ξ]

/-- Every point has an affine neighbourhood on which three maps to Grassmannians are points of
submodules. -/
theorem exists_nhd_isPointOf₃ {X : Over (Spec (CommRingCat.of K))} (f : X ⟶ latticeFactor K ι)
    (f' : X ⟶ latticeFactor K κ) (f'' : X ⟶ latticeFactor K ν) (y : X.left) :
    ∃ (A : CommRingCat.{u}) (x : Spec A ⟶ X.left), IsOpenImmersion x ∧ y ∈ Set.range x ∧
      ∃ (_ : Algebra K A) (N : Submodule A (ι → A)) (N' : Submodule A (κ → A))
        (N'' : Submodule A (ν → A)),
        IsPointOf (x ≫ f.left) N ∧ IsPointOf (x ≫ f'.left) N' ∧ IsPointOf (x ≫ f''.left) N'' := by
  obtain ⟨A, a, ha, hya, i, N, N', hN, hN'⟩ := exists_nhd_isPointOf f f' y
  obtain ⟨B, b, hb, hyb, j, N'', -, hN'', -⟩ := exists_nhd_isPointOf f'' f'' y
  let W := a.opensRange ⊓ b.opensRange
  obtain ⟨C, c, hc, hyc, hcW⟩ : ∃ (C : CommRingCat.{u}) (c : Spec C ⟶ X.left),
      IsOpenImmersion c ∧ y ∈ Set.range c ∧ Set.range c ⊆ W := by
    obtain ⟨U, hU, hyU, hUW⟩ := exists_isAffineOpen_mem_and_subset (U := W) (x := y) ⟨hya, hyb⟩
    exact ⟨_, hU.fromSpec, inferInstance, by rw [hU.range_fromSpec]; exact hyU,
      by rw [hU.range_fromSpec]; exact hUW⟩
  obtain ⟨φ, hφ⟩ := Spec.map_surjective (IsOpenImmersion.lift a c fun _ h => (hcW h).1)
  obtain ⟨ψ, hψ⟩ := Spec.map_surjective (IsOpenImmersion.lift b c fun _ h => (hcW h).2)
  have ea : Spec.map φ ≫ a = c := (congrArg (· ≫ a) hφ).trans (IsOpenImmersion.lift_fac _ _ _)
  have eb : Spec.map ψ ≫ b = c := (congrArg (· ≫ b) hψ).trans (IsOpenImmersion.lift_fac _ _ _)
  let _ : Algebra K C := (φ.hom.comp (algebraMap K A)).toAlgebra
  let _ : Algebra A C := φ.hom.toAlgebra
  let _ : Algebra B C := ψ.hom.toAlgebra
  have : IsScalarTower K A C := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower K B C := IsScalarTower.of_algebraMap_eq' <| by
    refine congrArg CommRingCat.Hom.hom (Spec.map_injective (a₁ := CommRingCat.ofHom
      (φ.hom.comp (algebraMap K A))) (a₂ := CommRingCat.ofHom (algebraMap K B) ≫ ψ) ?_)
    rw [CommRingCat.ofHom_comp, Spec.map_comp, Spec.map_comp]
    refine Eq.trans ?_ ((congrArg (Spec.map ψ ≫ ·)
      (hN''.comp_hom.symm.trans (comp_left_comp_hom f'' b))).symm)
    refine ((congrArg (Spec.map φ ≫ ·)
      (hN.comp_hom.symm.trans (comp_left_comp_hom f a))).trans ?_)
    rw [← Category.assoc, ea, ← Category.assoc, eb]
  refine ⟨C, c, hc, hyc, inferInstance, extendSubmodule C N, extendSubmodule C N',
    extendSubmodule C N'', ?_, ?_, ?_⟩
  · rw [← ea, Category.assoc]
    exact hN.map C
  · rw [← ea, Category.assoc]
    exact hN'.map C
  · rw [← eb, Category.assoc]
    exact hN''.map C

variable {X : Over (Spec (CommRingCat.of K))} {A : Type u} [CommRing A] [Algebra K A]
  {x : Spec (CommRingCat.of A) ⟶ X.left}

omit [Algebra K A] in
/-- Two maps over the base compose on points. -/
theorem point_comp {Y Z : Over (Spec (CommRingCat.of K))} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (x ≫ f.left) ≫ g.left = x ≫ (f ≫ g).left :=
  Category.assoc _ _ _

/-- The value of the image of a pair of maps. -/
theorem isPointOf_lift_imageHom {g : X ⟶ graphFactor K ι κ} {h : X ⟶ latticeFactor K ι}
    {N : Submodule A (ι ⊕ κ → A)} {V : Submodule A (ι → A)}
    (hN : IsPointOf (x ≫ (g ≫ graphFactorι K ι κ).left) N) (hV : IsPointOf (x ≫ h.left) V) :
    IsPointOf (x ≫ (prod.lift g h ≫ imageHom K ι κ).left) (relationImage N V) := by
  rw [← point_comp (prod.lift g h)]
  refine isPointOf_imageHom ?_ ?_
  · rwa [point_comp, prod.lift_fst_assoc]
  · rwa [point_comp, prod.lift_snd]

/-- The value of the composite of a pair of maps. -/
theorem isPointOf_lift_compHom {g : X ⟶ graphFactor K κ ν} {h : X ⟶ graphFactor K ι κ}
    {N' : Submodule A (κ ⊕ ν → A)} {N : Submodule A (ι ⊕ κ → A)}
    (hN' : IsPointOf (x ≫ (g ≫ graphFactorι K κ ν).left) N')
    (hN : IsPointOf (x ≫ (h ≫ graphFactorι K ι κ).left) N) :
    IsPointOf (x ≫ ((prod.lift g h ≫ compHom K ι κ ν) ≫ graphFactorι K ι ν).left)
      (relationComp N' N) := by
  rw [Category.assoc, ← point_comp (prod.lift g h)]
  refine isPointOf_compHom ?_ ?_
  · rwa [point_comp, prod.lift_fst_assoc]
  · rwa [point_comp, prod.lift_snd_assoc]

/-- Composition of relations is associative on the schemes of graphs. -/
theorem compHom_assoc :
    prod.map (compHom K κ ν ξ) (𝟙 (graphFactor K ι κ)) ≫ compHom K ι κ ξ =
      (Limits.prod.associator _ _ _).hom ≫ prod.map (𝟙 (graphFactor K ν ξ)) (compHom K ι κ ν) ≫
        compHom K ι ν ξ := by
  let Y := (graphFactor K ν ξ ⨯ graphFactor K κ ν) ⨯ graphFactor K ι κ
  let g'' : Y ⟶ graphFactor K ν ξ := prod.fst ≫ prod.fst
  let g' : Y ⟶ graphFactor K κ ν := prod.fst ≫ prod.snd
  let g : Y ⟶ graphFactor K ι κ := prod.snd
  have el : prod.map (compHom K κ ν ξ) (𝟙 (graphFactor K ι κ)) =
      prod.lift (prod.lift g'' g' ≫ compHom K κ ν ξ) g := by
    ext1 <;> simp [g'', g', g, ← prod.comp_lift, prod.lift_fst, prod.lift_snd]
  have er : (Limits.prod.associator _ _ _).hom ≫
      prod.map (𝟙 (graphFactor K ν ξ)) (compHom K ι κ ν) =
      prod.lift g'' (prod.lift g' g ≫ compHom K ι κ ν) := by
    ext1 <;> simp [g'', g', g, Limits.prod.associator_hom, prod.lift_fst, prod.lift_snd]
  rw [← Category.assoc (Limits.prod.associator _ _ _).hom, el, er]
  refine over_hom_ext_of_points (fun A x => ∃ (_ : Algebra K A) (N'' : Submodule A (ν ⊕ ξ → A))
    (N' : Submodule A (κ ⊕ ν → A)) (N : Submodule A (ι ⊕ κ → A)),
      IsPointOf (x ≫ (g'' ≫ graphFactorι K ν ξ).left) N'' ∧
      IsPointOf (x ≫ (g' ≫ graphFactorι K κ ν).left) N' ∧
      IsPointOf (x ≫ (g ≫ graphFactorι K ι κ).left) N)
    (fun y => exists_nhd_isPointOf₃ _ _ _ y) ?_
  rintro A x ⟨i, N'', N', N, h'', h', h⟩
  have : IsOpenImmersion (graphFactorι K ι ξ).left := isOpenImmersion_graphFactorι K ι ξ
  refine (cancel_mono (graphFactorι K ι ξ).left).1 ?_
  rw [point_comp, point_comp]
  have hl := isPointOf_lift_compHom (isPointOf_lift_compHom h'' h') h
  rw [relationComp_assoc] at hl
  exact hl.unique (isPointOf_lift_compHom h'' (isPointOf_lift_compHom h' h))

/-- The action of a composite is the composite of the actions. -/
theorem compHom_imageHom :
    prod.map (compHom K ι κ ν) (𝟙 (latticeFactor K ι)) ≫ imageHom K ι ν =
      (Limits.prod.associator _ _ _).hom ≫ prod.map (𝟙 (graphFactor K κ ν)) (imageHom K ι κ) ≫
        imageHom K κ ν := by
  let Y := (graphFactor K κ ν ⨯ graphFactor K ι κ) ⨯ latticeFactor K ι
  let g' : Y ⟶ graphFactor K κ ν := prod.fst ≫ prod.fst
  let g : Y ⟶ graphFactor K ι κ := prod.fst ≫ prod.snd
  let v : Y ⟶ latticeFactor K ι := prod.snd
  have el : prod.map (compHom K ι κ ν) (𝟙 (latticeFactor K ι)) =
      prod.lift (prod.lift g' g ≫ compHom K ι κ ν) v := by
    ext1 <;> simp [g', g, v, ← prod.comp_lift, prod.lift_fst, prod.lift_snd]
  have er : (Limits.prod.associator _ _ _).hom ≫
      prod.map (𝟙 (graphFactor K κ ν)) (imageHom K ι κ) =
      prod.lift g' (prod.lift g v ≫ imageHom K ι κ) := by
    ext1 <;> simp [g', g, v, Limits.prod.associator_hom, prod.lift_fst, prod.lift_snd]
  rw [← Category.assoc (Limits.prod.associator _ _ _).hom, el, er]
  refine over_hom_ext_of_points (fun A x => ∃ (_ : Algebra K A) (N' : Submodule A (κ ⊕ ν → A))
    (N : Submodule A (ι ⊕ κ → A)) (V : Submodule A (ι → A)),
      IsPointOf (x ≫ (g' ≫ graphFactorι K κ ν).left) N' ∧
      IsPointOf (x ≫ (g ≫ graphFactorι K ι κ).left) N ∧ IsPointOf (x ≫ v.left) V)
    (fun y => exists_nhd_isPointOf₃ _ _ _ y) ?_
  rintro A x ⟨i, N', N, V, h', h, hV⟩
  have hl := isPointOf_lift_imageHom (isPointOf_lift_compHom h' h) hV
  rw [relationImage_comp] at hl
  exact hl.unique (isPointOf_lift_imageHom h' (isPointOf_lift_imageHom h hV))

end Factor

/-- Where an action is compatible with a composition, acting on a natural point by a composite is
acting by the first factor on the image of the point under the second. -/
theorem lift_comp_comp_act {C : Type*} [Category C] [HasBinaryProducts C] {G₁ G₂ G₃ L₁ L₂ L₃ : C}
    (m : G₂ ⨯ G₁ ⟶ G₃) (α₁ : G₁ ⨯ L₁ ⟶ L₂) (α₂ : G₂ ⨯ L₂ ⟶ L₃) (α₃ : G₃ ⨯ L₁ ⟶ L₃)
    (h : prod.map m (𝟙 L₁) ≫ α₃ =
      (Limits.prod.associator _ _ _).hom ≫ prod.map (𝟙 G₂) α₁ ≫ α₂)
    (o : ∀ X, X ⟶ L₁) (ho : ∀ {X Y : C} (f : X ⟶ Y), f ≫ o Y = o X) :
    m ≫ prod.lift (𝟙 _) (o G₃) ≫ α₃ = prod.map (𝟙 G₂) (prod.lift (𝟙 _) (o G₁) ≫ α₁) ≫ α₂ := by
  have e : m ≫ prod.lift (𝟙 _) (o G₃) = prod.lift (𝟙 _) (o _) ≫ prod.map m (𝟙 _) := by
    ext1 <;> simp [ho, prod.lift_fst, prod.lift_snd]
  have e' : prod.map (𝟙 G₂) (prod.lift (𝟙 G₁) (o G₁)) =
      prod.lift (𝟙 _) (o _) ≫ (Limits.prod.associator _ _ _).hom := by
    ext1
    · simp [Limits.prod.associator_hom, prod.lift_fst, prod.lift_fst_assoc]
    · ext1 <;> simp [Limits.prod.associator_hom, ho, prod.lift_fst, prod.lift_snd,
        prod.lift_fst_assoc]
  rw [← Category.assoc, e, Category.assoc, h, ← Category.assoc, ← e', ← Category.assoc,
    prod.map_map, Category.comp_id]

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] (ρ : MatrixRealisation k H)

/-- The projection of the graph ambient to one factor. -/
def graphProj (a b : ℕ) (j : Fin ρ.count) :
    graphAmbient ρ a b ⟶ graphFactor k (ρ.Slots j a) (ρ.Slots j b) :=
  Pi.π (fun j => graphFactor k (ρ.Slots j a) (ρ.Slots j b)) j

/-- The projection of the lattice ambient to one factor. -/
def latticeProj (a : ℕ) (j : Fin ρ.count) :
    ρ.latticeAmbient a k ⟶ latticeFactor k (ρ.Slots j a) :=
  Pi.π (fun j => latticeFactor k (ρ.Slots j a)) j

/-- Maps to the graph ambient agree if their factors do. -/
theorem graphAmbient_hom_ext {X : Over (Spec (CommRingCat.of k))} {a b : ℕ}
    {f g : X ⟶ graphAmbient ρ a b} (h : ∀ j, f ≫ graphProj ρ a b j = g ≫ graphProj ρ a b j) :
    f = g :=
  Pi.hom_ext _ _ h

/-- Maps to the lattice ambient agree if their factors do. -/
theorem latticeAmbient_hom_ext {X : Over (Spec (CommRingCat.of k))} {a : ℕ}
    {f g : X ⟶ ρ.latticeAmbient a k} (h : ∀ j, f ≫ latticeProj ρ a j = g ≫ latticeProj ρ a j) :
    f = g :=
  Pi.hom_ext _ _ h

/-- The factors of the action. -/
@[reassoc]
theorem graphAct_proj (a b : ℕ) (j : Fin ρ.count) :
    graphAct ρ a b ≫ latticeProj ρ b j = prod.map (graphProj ρ a b j) (latticeProj ρ a j) ≫
      imageHom k (ρ.Slots j a) (ρ.Slots j b) :=
  Pi.lift_π _ j

/-- The factors of the composition. -/
@[reassoc]
theorem graphComp_proj (a b c : ℕ) (j : Fin ρ.count) :
    graphComp ρ a b c ≫ graphProj ρ a c j = prod.map (graphProj ρ b c j) (graphProj ρ a b j) ≫
      compHom k (ρ.Slots j a) (ρ.Slots j b) (ρ.Slots j c) :=
  Pi.lift_π _ j

/-- The composition of graphs is associative. -/
theorem graphComp_assoc (a b c e : ℕ) :
    prod.map (graphComp ρ b c e) (𝟙 (graphAmbient ρ a b)) ≫ graphComp ρ a b e =
      (Limits.prod.associator _ _ _).hom ≫ prod.map (𝟙 (graphAmbient ρ c e)) (graphComp ρ a b c) ≫
        graphComp ρ a c e := by
  refine graphAmbient_hom_ext ρ fun j => ?_
  simp only [Category.assoc, graphComp_proj, prod.map_map_assoc, Category.id_comp]
  have := congrArg
    (prod.map (prod.map (graphProj ρ c e j) (graphProj ρ b c j)) (graphProj ρ a b j) ≫ ·)
    (compHom_assoc (K := k) (ι := ρ.Slots j a) (κ := ρ.Slots j b) (ν := ρ.Slots j c)
      (ξ := ρ.Slots j e))
  rw [prod.map_map_assoc, Category.comp_id] at this
  rw [this, ← Category.assoc (prod.map _ _), Limits.prod.associator_naturality, Category.assoc,
    prod.map_map_assoc, Category.comp_id]

/-- The action of a composite is the composite of the actions. -/
theorem graphComp_act (a b c : ℕ) :
    prod.map (graphComp ρ a b c) (𝟙 (ρ.latticeAmbient a k)) ≫ graphAct ρ a c =
      (Limits.prod.associator _ _ _).hom ≫ prod.map (𝟙 (graphAmbient ρ b c)) (graphAct ρ a b) ≫
        graphAct ρ b c := by
  refine latticeAmbient_hom_ext ρ fun j => ?_
  simp only [Category.assoc, graphComp_proj, graphAct_proj, prod.map_map_assoc, Category.id_comp]
  have := congrArg
    (prod.map (prod.map (graphProj ρ b c j) (graphProj ρ a b j)) (latticeProj ρ a j) ≫ ·)
    (compHom_imageHom (K := k) (ι := ρ.Slots j a) (κ := ρ.Slots j b) (ν := ρ.Slots j c))
  rw [prod.map_map_assoc, Category.comp_id] at this
  rw [this, ← Category.assoc (prod.map _ _), Limits.prod.associator_naturality, Category.assoc,
    prod.map_map_assoc, Category.comp_id]

/-- The constant map to the point of `Λ₀` is natural. -/
theorem comp_originMap {X Y : Over (Spec (CommRingCat.of k))} (f : X ⟶ Y) (a : ℕ) :
    f ≫ originMap ρ Y a = originMap ρ X a := by
  rw [originMap, originMap, ← Category.assoc]
  exact congrArg (· ≫ ρ.loopPoint a 1) (Over.OverMorphism.ext (Over.w f))

/-- The lattice of a composite is the image of the lattice of the second graph. -/
theorem graphComp_lattice (a b c : ℕ) :
    graphComp ρ a b c ≫ graphLattice ρ a c =
      prod.map (𝟙 (graphAmbient ρ b c)) (graphLattice ρ a b) ≫ graphAct ρ b c :=
  lift_comp_comp_act (graphComp ρ a b c) (graphAct ρ a b) (graphAct ρ b c) (graphAct ρ a c)
    (graphComp_act ρ a b c) (fun X => originMap ρ X a) fun f => comp_originMap ρ f a

end LanglandsSatake

end
