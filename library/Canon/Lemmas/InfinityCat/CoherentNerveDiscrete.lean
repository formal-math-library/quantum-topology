import Canon.InfinityCat.NerveHomotopy
import Canon.Lemmas.InfinityCat.CoherentQuasicategory
import Canon.Lemmas.InfinityCat.CoherentRetract
import Canon.Lemmas.InfinityCat.EquivalenceCalculus
import Canon.Lemmas.InfinityCat.NerveQCat
import Canon.Lemmas.InfinityCat.PrLDuality.NerveTrivialFibration
import Canon.Lemmas.InfinityCat.TrivialFibrationEquivalence
import Canon.Lemmas.InfinityCat.TrivialFibrationSpan

/-!
# Coherent nerves with discrete mapping objects

Let `G` be a functor from a simplicial category `C` to a category `D` that is constant on edges.
If `G` is essentially surjective and, on each mapping object, is a bijection on components and
every sphere of positive dimension fills, then the coherent nerve of `C` is equivalent to the
nerve of `D` (Lurie, *Higher topos theory*, 2.2.5 and 2.3.4.18).

## Main results

* `CoherentNerve.DiscreteHoms D`: a category as a simplicial category with discrete mapping
  objects, with `CoherentNerve.DiscreteHoms.nerveIso`.
* `CoherentNerve.exists_isEquivalence_nerve_of_discrete`, and
  `CoherentNerve.isEquivalence_of_toNerveApp` for the map given by the functor.
-/

universe v u

open CategoryTheory Simplicial SimplicialCategory MonoidalCategory CartesianMonoidalCategory
  Opposite SSet MorphismProperty InfinityCat

namespace CoherentNerve

/-- A category, to be read as a simplicial category with discrete mapping objects. -/
structure DiscreteHoms (D : Type u) : Type u where
  /-- The object. -/
  obj : D

namespace DiscreteHoms

variable {D : Type u} [Category.{v} D]

/-- The maps are those of the category. -/
instance category : Category.{v} (DiscreteHoms D) where
  Hom X Y := X.obj ⟶ Y.obj
  id X := 𝟙 X.obj
  comp f g := f ≫ g

/-- The constant simplicial set of the maps between two objects. -/
abbrev homSet (X Y : DiscreteHoms D) : SSet.{v} :=
  (Functor.const _).obj (X ⟶ Y)

/-- The discrete mapping objects. -/
noncomputable instance simplicialCategory : SimplicialCategory (DiscreteHoms D) where
  Hom := homSet
  id X := (SSet.unitHomEquiv (homSet X X)).symm (𝟙 X)
  comp X Y Z := { app := fun _ => ↾fun p => p.1 ≫ p.2 }
  id_comp X Y := by
    ext d p
    exact Category.id_comp _
  comp_id X Y := by
    ext d p
    exact Category.comp_id _
  assoc W X Y Z := by
    ext d p
    exact Category.assoc _ _ _
  homEquiv {X Y} := (SSet.unitHomEquiv (homSet X Y)).symm
  homEquiv_id _ := rfl
  homEquiv_comp {X Y Z} f g := by
    apply (SSet.unitHomEquiv (homSet X Z)).injective
    refine ((SSet.unitHomEquiv (homSet X Z)).apply_symm_apply _).trans ?_
    exact congrArg₂ (· ≫ ·) ((SSet.unitHomEquiv (homSet X Y)).apply_symm_apply f).symm
      ((SSet.unitHomEquiv (homSet Y Z)).apply_symm_apply g).symm

/-- Forgetting the discrete mapping objects. -/
def forget : DiscreteHoms D ⥤ D where
  obj X := X.obj
  map f := f

/-- A category with its discrete mapping objects has the same maps. -/
def equivalence : DiscreteHoms D ≌ D where
  functor := forget
  inverse := { obj := fun X => ⟨X⟩, map := fun f => f }
  unitIso := Iso.refl _
  counitIso := Iso.refl _
  functor_unitIso_comp _ := Category.comp_id _

variable (D) in
/-- The identity is constant on the edges of discrete mapping objects. -/
theorem isConstantOnEdges_id : IsConstantOnEdges (𝟭 (DiscreteHoms D)) := fun _ _ _ => rfl

variable (D) in
/-- The map to the nerve given by the identity. -/
noncomputable def toNerve : SimplicialNerve (DiscreteHoms D) ⟶ nerve (DiscreteHoms D) where
  app d := ↾fun S => toNerveApp (isConstantOnEdges_id D) d.unop.len S
  naturality d d' g := by
    ext S
    exact toNerveApp_naturality (isConstantOnEdges_id D) g.unop S

/-- A diagram with discrete mapping objects is given by its underlying chain of maps. -/
theorem ofOrderFunctor_orderFunctor {J : Type v} [LinearOrder J]
    (S : EnrichedFunctor SSet.{v} (SimplicialThickening J) (DiscreteHoms D)) :
    ofOrderFunctor (orderFunctor (isConstantOnEdges_id D) S) = S := by
  refine enrichedFunctor_ext_of_sigma fun i j d σ => ?_
  refine congrArg (fun p => (⟨S.obj i, S.obj j, p⟩ :
    Σ X Y : DiscreteHoms D, (sHom X Y).obj d)) ?_
  have hij : i.as ≤ j.as := SimplicialThickening.Path.le (σ.obj 0)
  have h₁ : (underlying S).map (edgePath i.as j.as hij) = (underlying S).map (σ.obj 0) :=
    map_underlying_eq_of_hom (isConstantOnEdges_id D) S (p := edgePath i.as j.as hij)
      (q := σ.obj 0) ⟨⟨⟨by
        rintro t (rfl | rfl)
        · exact (σ.obj 0).left
        · exact (σ.obj 0).right⟩⟩⟩
  refine h₁.trans ((underlying_map S _).trans ?_)
  refine ((homEquiv' _ _).symm_apply_eq.2 ?_)
  have h₂ : homEquiv' i j (σ.obj 0) =
      (i ⟶[SSet] j).map (SimplexCategory.const ⦋0⦌ d.unop 0).op σ := by
    exact ComposableArrows.ext₀ rfl
  rw [h₂]
  refine (NatTrans.naturality_apply (S.map i j) (SimplexCategory.const ⦋0⦌ d.unop 0).op σ).trans ?_
  exact ((SSet.unitHomEquiv (homSet (S.obj i) (S.obj j))).apply_symm_apply _).symm

variable (D) in
/-- The coherent nerve of discrete mapping objects is the nerve. -/
theorem isIso_toNerve : IsIso (toNerve D) := by
  refine ⟨ofNerve (DiscreteHoms D), ?_, ?_⟩
  · ext d S
    exact ofOrderFunctor_orderFunctor S
  · ext d x
    exact (toNerveApp_ofOrderFunctor (isConstantOnEdges_id D) _ x).trans rfl

end DiscreteHoms

/-- Isomorphic functors give naturally equivalent maps of nerves. -/
theorem areNaturallyEquivalent_nerveMap {A B : Type u} [Category.{v} A] [Category.{v} B]
    {F F' : A ⥤ B} (e : F ≅ F') : AreNaturallyEquivalent (nerveMap F) (nerveMap F') :=
  ⟨nerveHomotopy e.hom, ι₀_nerveHomotopy _, ι₁_nerveHomotopy _,
    (isInvertibleTransformation_nerveHomotopy_iff _).2 fun _ => inferInstance⟩

/-- An equivalence of categories gives an equivalence of their nerves. -/
theorem isEquivalence_nerveMap {A B : Type u} [Category.{v} A] [Category.{v} B] (e : A ≌ B) :
    IsEquivalence (nerveMap e.functor) :=
  ⟨inferInstance, inferInstance, nerveMap e.inverse, areNaturallyEquivalent_nerveMap e.unitIso,
    areNaturallyEquivalent_nerveMap e.counitIso⟩

variable {C : Type u} [Category.{v} C] [SimplicialCategory C] {D : Type u} [Category.{v} D]
  {G : C ⥤ D}

variable (G) in
/-- The value of `G` at the first vertex of a simplex of a mapping object. -/
noncomputable def firstVertexMap {X Y : C} {d : SimplexCategoryᵒᵖ} (s : (sHom X Y).obj d) :
    G.obj X ⟶ G.obj Y :=
  G.map ((homEquiv' X Y).symm ((sHom X Y).map (SimplexCategory.const ⦋0⦌ d.unop 0).op s))

/-- All vertices of a simplex of a mapping object have one image under a functor constant on
edges. -/
theorem map_vertex_eq_firstVertexMap (hG : IsConstantOnEdges G) {X Y : C}
    {d : SimplexCategoryᵒᵖ} (s : (sHom X Y).obj d) (l : Fin (d.unop.len + 1)) :
    G.map ((homEquiv' X Y).symm ((sHom X Y).map (SimplexCategory.const ⦋0⦌ d.unop l).op s)) =
      firstVertexMap G s := by
  have h := hG ((sHom X Y).map
    (SimplexCategory.mkOfLe (n := d.unop.len) 0 l (Fin.zero_le _)).op s)
  unfold SimplicialObject.δ at h
  rw [← Functor.map_comp_apply, ← Functor.map_comp_apply, ← op_comp, ← op_comp] at h
  have h1 : SimplexCategory.δ 1 ≫ SimplexCategory.mkOfLe 0 l (Fin.zero_le _) =
      SimplexCategory.const ⦋0⦌ d.unop 0 := by
    apply SimplexCategory.Hom.ext
    ext i
    fin_cases i
    rfl
  have h0 : SimplexCategory.δ 0 ≫ SimplexCategory.mkOfLe 0 l (Fin.zero_le _) =
      SimplexCategory.const ⦋0⦌ d.unop l := by
    apply SimplexCategory.Hom.ext
    ext i
    fin_cases i
    rfl
  rw [h1, h0] at h
  exact h.symm

/-- The image of the first vertex commutes with the simplicial operators. -/
theorem firstVertexMap_map (hG : IsConstantOnEdges G) {X Y : C} {d d' : SimplexCategoryᵒᵖ}
    (θ : d ⟶ d') (s : (sHom X Y).obj d) :
    firstVertexMap G ((sHom X Y).map θ s) = firstVertexMap G s := by
  refine Eq.trans ?_ (map_vertex_eq_firstVertexMap hG s (θ.unop.toOrderHom 0))
  unfold firstVertexMap
  rw [← Functor.map_comp_apply]
  rfl

/-- The simplicial functor to the discrete mapping objects of the induced category. -/
noncomputable def discretize (hG : IsConstantOnEdges G) :
    EnrichedFunctor SSet.{v} C (DiscreteHoms (InducedCategory D G.obj)) where
  obj X := ⟨X⟩
  map X Y :=
    { app := fun _ => ↾fun s => InducedCategory.homMk (firstVertexMap G s)
      naturality := fun d d' θ => by
        ext s
        exact congrArg InducedCategory.homMk (firstVertexMap_map hG θ s) }
  map_id X := by
    ext d ⟨⟩
    refine InducedCategory.Hom.ext ?_
    show firstVertexMap G (sId X d) = 𝟙 (G.obj X)
    unfold firstVertexMap
    rw [← constSimplex_id, map_constSimplex, constSimplex_zero, Equiv.symm_apply_apply, G.map_id]
  map_comp X Y Z := by
    ext d p
    refine InducedCategory.Hom.ext ?_
    show firstVertexMap G (sComp p.1 p.2) = firstVertexMap G p.1 ≫ firstVertexMap G p.2
    unfold firstVertexMap
    rw [sComp_map, ← G.map_comp]
    refine congrArg G.map ((homEquiv' X Z).symm_apply_eq.2 ?_)
    rw [homEquiv'_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    rfl

/-- A bijection on components in which the spheres of positive dimension fill is a trivial
fibration onto the discrete set of maps. -/
theorem rlp_monomorphisms_discretize (hG : IsConstantOnEdges G)
    (hsurj : ∀ X Y : C, Function.Surjective (G.map : (X ⟶ Y) → _))
    (hedge : ∀ (X Y : C) (f g : X ⟶ Y), G.map f = G.map g →
      ∃ e : (sHom X Y) _⦋1⦌, (sHom X Y).δ 1 e = homEquiv' X Y f ∧
        (sHom X Y).δ 0 e = homEquiv' X Y g)
    (hfill : ∀ (X Y : C) (n : ℕ) (β : (∂Δ[n + 2] : SSet.{v}) ⟶ sHom X Y),
      ∃ σ : Δ[n + 2] ⟶ sHom X Y, ∂Δ[n + 2].ι ≫ σ = β) (P Q : C) :
    (monomorphisms SSet.{v}).rlp ((discretize hG).map P Q) := by
  rw [SSet.rlp_monomorphisms]
  rintro _ _ _ ⟨m⟩
  refine ⟨fun {β τ} sq => ?_⟩
  suffices ∃ σ : Δ[m] ⟶ sHom P Q, ∂Δ[m].ι ≫ σ = β ∧
      ((discretize hG).map P Q).app _ (SSet.yonedaEquiv σ) = SSet.yonedaEquiv τ by
    obtain ⟨σ, h₁, h₂⟩ := this
    exact ⟨⟨{ l := σ, fac_left := h₁
              fac_right := SSet.yonedaEquiv.injective ((SSet.yonedaEquiv_comp _ _).trans h₂) }⟩⟩
  match m, β, τ, sq with
  | 0, β, τ, _ =>
    obtain ⟨f, hf⟩ := hsurj P Q (SSet.yonedaEquiv τ).hom
    refine ⟨SSet.yonedaEquiv.symm (homEquiv' P Q f), boundary.hom_ext₀,
      InducedCategory.Hom.ext ?_⟩
    rw [Equiv.apply_symm_apply]
    show firstVertexMap G (homEquiv' P Q f) = _
    unfold firstVertexMap
    rw [← constSimplex_zero, map_constSimplex, constSimplex_zero, Equiv.symm_apply_apply]
    exact hf
  | 1, β, τ, sq =>
    let v : Fin 2 → (P ⟶ Q) := fun i =>
      (homEquiv' P Q).symm (β.app (op ⦋0⦌) (boundaryVertex 0 i))
    have hv : ∀ i, G.map (v i) = (SSet.yonedaEquiv τ).hom := fun i => by
      have h := congrArg (fun φ => (φ.app (op ⦋0⦌) (boundaryVertex 0 i)).hom) sq.w
      refine Eq.trans ?_ (h.trans ?_)
      · show G.map _ = firstVertexMap G (β.app (op ⦋0⦌) (boundaryVertex 0 i))
        unfold firstVertexMap
        rw [show SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 _ from Subsingleton.elim _ _, op_id,
          Functor.map_id_apply]
      · exact congrArg InducedCategory.Hom.hom
          (app_objEquiv_symm τ (SimplexCategory.const ⦋0⦌ ⦋1⦌ i))
    obtain ⟨e, he₁, he₀⟩ := hedge P Q (v 0) (v 1) ((hv 0).trans (hv 1).symm)
    refine ⟨SSet.yonedaEquiv.symm e, (boundary_ι_comp_eq_iff _ _).2 fun i => ?_,
      InducedCategory.Hom.ext ?_⟩
    · rw [Equiv.apply_symm_apply, yonedaEquiv_zero, comp_app, ConcreteCategory.comp_apply,
        boundary_ι_app_vertex]
      fin_cases i
      · exact he₀.trans ((homEquiv' P Q).apply_symm_apply _)
      · exact he₁.trans ((homEquiv' P Q).apply_symm_apply _)
    · rw [Equiv.apply_symm_apply]
      refine ((map_vertex_eq_firstVertexMap hG e 0).symm.trans ?_).trans (hv 0)
      rw [← (homEquiv' P Q).symm_apply_apply (v 0), ← he₁]
      refine congrArg (fun θ : ⦋0⦌ ⟶ ⦋1⦌ => G.map ((homEquiv' P Q).symm ((sHom P Q).map θ.op e))) ?_
      apply SimplexCategory.Hom.ext
      ext i
      fin_cases i
      rfl
  | n + 2, β, τ, sq =>
    obtain ⟨σ, hσ⟩ := hfill P Q n β
    refine ⟨σ, hσ, ?_⟩
    have h := congrArg (fun φ => φ.app (op ⦋0⦌) (boundaryVertex (n + 1) 0))
      ((congrArg (· ≫ (discretize hG).map P Q) hσ).trans sq.w)
    refine Eq.trans ?_ (h.trans (app_objEquiv_symm τ (SimplexCategory.const ⦋0⦌ ⦋n + 2⦌ 0)))
    refine ((NatTrans.naturality_apply ((discretize hG).map P Q)
      (SimplexCategory.const ⦋0⦌ ⦋n + 2⦌ 0).op (SSet.yonedaEquiv σ)).symm.trans ?_)
    exact congrArg (((discretize hG).map P Q).app _)
      (app_objEquiv_symm σ (SimplexCategory.const ⦋0⦌ ⦋n + 2⦌ 0)).symm

/-- **A simplicial category with discrete mapping objects up to homotopy.**  If `G : C ⥤ D` is
constant on edges and essentially surjective, is surjective on maps, joins maps with one image by
edges and the spheres of positive dimension in the mapping objects fill, then the coherent nerve
of `C` is equivalent to the nerve of `D`. -/
theorem exists_isEquivalence_nerve_of_discrete [∀ X Y : C, KanComplex (sHom X Y)]
    (hG : IsConstantOnEdges G) [G.EssSurj]
    (hsurj : ∀ X Y : C, Function.Surjective (G.map : (X ⟶ Y) → _))
    (hedge : ∀ (X Y : C) (f g : X ⟶ Y), G.map f = G.map g →
      ∃ e : (sHom X Y) _⦋1⦌, (sHom X Y).δ 1 e = homEquiv' X Y f ∧
        (sHom X Y).δ 0 e = homEquiv' X Y g)
    (hfill : ∀ (X Y : C) (n : ℕ) (β : (∂Δ[n + 2] : SSet.{v}) ⟶ sHom X Y),
      ∃ σ : Δ[n + 2] ⟶ sHom X Y, ∂Δ[n + 2].ι ≫ σ = β) :
    ∃ H : SimplicialNerve C ⟶ nerve D, IsEquivalence H := by
  have hlift := rlp_monomorphisms_mapOfEnriched (discretize hG) (fun X => ⟨X.obj, rfl⟩)
    (rlp_monomorphisms_discretize hG hsurj hedge hfill)
  have := DiscreteHoms.isIso_toNerve (InducedCategory D G.obj)
  have : Quasicategory (SimplicialNerve (DiscreteHoms (InducedCategory D G.obj))) :=
    quasicategory_target_of_trivialFibrations hlift
  have h₁ : IsEquivalence (mapOfEnriched (discretize hG)) :=
    isEquivalence_of_trivialFibration _ fun n => hlift _ (monomorphisms.infer_property _)
  have h₂ : IsEquivalence (DiscreteHoms.toNerve (InducedCategory D G.obj)) :=
    isEquivalence_of_isIso _
  have : (inducedFunctor G.obj).EssSurj :=
    ⟨fun Z => ⟨G.objPreimage Z, ⟨G.objObjPreimageIso Z⟩⟩⟩
  have : (inducedFunctor G.obj).IsEquivalence := { }
  exact ⟨_, (h₁.comp h₂).comp (isEquivalence_nerveMap
    (DiscreteHoms.equivalence.trans (inducedFunctor G.obj).asEquivalence))⟩

/-- The map to the nerve given by `G` factors through the discretized simplicial category. -/
theorem toNerveApp_eq_discretize (hG : IsConstantOnEdges G) (m : ℕ)
    (S : EnrichedFunctor SSet.{v} (SimplicialThickening (ULift.{v} (Fin (m + 1)))) C) :
    toNerveApp hG m S = toNerveApp (DiscreteHoms.isConstantOnEdges_id (InducedCategory D G.obj)) m
      (S.comp SSet (discretize hG)) ⋙ DiscreteHoms.forget ⋙ inducedFunctor G.obj := by
  refine CategoryTheory.Functor.ext (fun _ => rfl) fun i j f => ?_
  refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
  show G.map ((underlying S).map (edgePath _ _ _)) =
    ((underlying (S.comp SSet (discretize hG))).map (edgePath _ _ _)).hom
  rw [underlying_comp_map, underlying_map (discretize hG)]
  generalize (underlying S).map (edgePath _ _ _) = φ
  refine Eq.trans ?_ (congrArg InducedCategory.Hom.hom
    ((SSet.unitHomEquiv (DiscreteHoms.homSet (D := InducedCategory D G.obj) _ _)).apply_symm_apply
      (InducedCategory.homMk (firstVertexMap G (homEquiv' _ _ φ))))).symm
  show G.map φ = firstVertexMap G (homEquiv' _ _ φ)
  unfold firstVertexMap
  refine congrArg G.map (Eq.symm ?_)
  rw [show (SimplexCategory.const ⦋0⦌ (op ⦋0⦌).unop 0) = 𝟙 _ from
    SimplexCategory.isTerminalZero.hom_ext _ _, op_id, CategoryTheory.Functor.map_id_apply]
  exact Equiv.symm_apply_apply _ _

/-- Under the same hypotheses the map to the nerve given by `G` itself is an equivalence. -/
theorem isEquivalence_of_toNerveApp [∀ X Y : C, KanComplex (sHom X Y)]
    (hG : IsConstantOnEdges G) [G.EssSurj]
    (hsurj : ∀ X Y : C, Function.Surjective (G.map : (X ⟶ Y) → _))
    (hedge : ∀ (X Y : C) (f g : X ⟶ Y), G.map f = G.map g →
      ∃ e : (sHom X Y) _⦋1⦌, (sHom X Y).δ 1 e = homEquiv' X Y f ∧
        (sHom X Y).δ 0 e = homEquiv' X Y g)
    (hfill : ∀ (X Y : C) (n : ℕ) (β : (∂Δ[n + 2] : SSet.{v}) ⟶ sHom X Y),
      ∃ σ : Δ[n + 2] ⟶ sHom X Y, ∂Δ[n + 2].ι ≫ σ = β)
    {H : SimplicialNerve C ⟶ nerve D}
    (hH : ∀ d S, H.app d S = toNerveApp hG d.unop.len S) : IsEquivalence H := by
  have hlift := rlp_monomorphisms_mapOfEnriched (discretize hG) (fun X => ⟨X.obj, rfl⟩)
    (rlp_monomorphisms_discretize hG hsurj hedge hfill)
  have := DiscreteHoms.isIso_toNerve (InducedCategory D G.obj)
  have : Quasicategory (SimplicialNerve (DiscreteHoms (InducedCategory D G.obj))) :=
    quasicategory_target_of_trivialFibrations hlift
  have h₁ : IsEquivalence (mapOfEnriched (discretize hG)) :=
    isEquivalence_of_trivialFibration _ fun n => hlift _ (monomorphisms.infer_property _)
  have h₂ : IsEquivalence (DiscreteHoms.toNerve (InducedCategory D G.obj)) :=
    isEquivalence_of_isIso _
  have : (inducedFunctor G.obj).EssSurj :=
    ⟨fun Z => ⟨G.objPreimage Z, ⟨G.objObjPreimageIso Z⟩⟩⟩
  have : (inducedFunctor G.obj).IsEquivalence := { }
  have hH' : H = (mapOfEnriched (discretize hG) ≫ DiscreteHoms.toNerve _) ≫
      nerveMap (DiscreteHoms.equivalence.trans (inducedFunctor G.obj).asEquivalence).functor := by
    ext d S
    exact (hH d S).trans (toNerveApp_eq_discretize hG _ S)
  rw [hH']
  exact (h₁.comp h₂).comp (isEquivalence_nerveMap
    (DiscreteHoms.equivalence.trans (inducedFunctor G.obj).asEquivalence))

end CoherentNerve
