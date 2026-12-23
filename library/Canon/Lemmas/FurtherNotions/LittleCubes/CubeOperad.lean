import Canon.Lemmas.FoundationalLemmas.LittleCubes.ProjOperad
import Canon.Lemmas.InfinityCat.OperadicNerveInvariant
import Canon.Lemmas.InfinityCat.OperadicNerveKan
import Canon.Lemmas.FurtherNotions.LittleCubes.CubeCategory

/-!
# The operadic nerve of the cube is an ∞-operad

The functor from the little `n`-cubes to pointed finite sets, on the operadic nerve of the cube,
is an ∞-operad (Lurie, *Higher Algebra*, Proposition 5.1.0.3).

## Main results

* `FurtherNotions.SingleCube.isInfinityOperad_proj`.
-/

open CategoryTheory MonoidalCategory Simplicial SimplicialCategory Opposite InfinityCat
open FoundationalLemmas FoundationalLemmas.LittleCubes

noncomputable section

namespace FurtherNotions.SingleCube

section

variable {C : Type 1} [Category.{0} C] [SimplicialCategory C] {D : Type} [Category.{0} D]
  [SimplicialCategory D] (G : EnrichedFunctor SSet.{0} C D)

/-- A simplicial functor commutes with the composition of simplices, for categories of different
sizes. -/
theorem map_app_sComp {X Y Z : C} {d : SimplexCategoryᵒᵖ} (x : (sHom X Y).obj d)
    (y : (sHom Y Z).obj d) :
    (G.map X Z).app d (CoherentNerve.sComp x y) =
      CoherentNerve.sComp ((G.map X Y).app d x) ((G.map Y Z).app d y) :=
  congrArg (fun φ : (sHom X Y ⊗ sHom Y Z : SSet.{0}) ⟶ sHom (G.obj X) (G.obj Z) =>
    φ.app d (show (sHom X Y ⊗ sHom Y Z : SSet.{0}).obj d from (x, y))) (G.map_comp X Y Z)

/-- A simplicial functor sends the constant simplex at a morphism to the constant simplex at its
image, for categories of different sizes. -/
theorem map_app_constSimplex {X Y : C} {f : X ⟶ Y} {g : G.obj X ⟶ G.obj Y}
    (h : (G.map X Y).app _ (homEquiv' X Y f) = homEquiv' _ _ g) (d : SimplexCategoryᵒᵖ) :
    (G.map X Y).app d (CoherentNerve.constSimplex f d) = CoherentNerve.constSimplex g d :=
  (NatTrans.naturality_apply (G.map X Y) (d.unop.const ⦋0⦌ 0).op (homEquiv' X Y f)).trans
    (congrArg ((sHom (G.obj X) (G.obj Y)).map (d.unop.const ⦋0⦌ 0).op) h)

end

variable {n : ℕ}

/-- The map of pointed sets of a morphism of families of copies of the cube. -/
abbrev index (n : ℕ) : Families n ⥤ FinPtd.{1} :=
  OperadicNerve.Fam.indexFunctor (points n) (continuous_comp (n := n))

/-- The functor from the operadic nerve of the cube to pointed finite sets. -/
abbrev proj (n : ℕ) : OperadicNerve (points n) (continuous_comp (n := n)) ⟶ NFin.{1} :=
  OperadicNerve.proj _ _

/-- The morphisms between two families of copies of the cube correspond, in every dimension, to the
morphisms of little cubes. -/
theorem bijective_toLittle_map (X Y : Families n) (d : SimplexCategoryᵒᵖ) :
    Function.Bijective (((toLittle n).map X Y).app d) :=
  (isIso_iff_bijective (((toLittle n).map X Y).app d)).1
    (inferInstanceAs (IsIso ((TopCat.toSSet.mapIso (homIso X Y)).hom.app d)))

/-- A simplex of morphisms of families lies over a map of pointed sets exactly when the
corresponding simplex of morphisms of little cubes does. -/
theorem over_index_iff {X Y : Families n} (γ : (index n).obj X ⟶ (index n).obj Y)
    {d : SimplexCategoryᵒᵖ} (x : (sHom X Y).obj d) :
    CoherentNerve.Over (index n) γ x ↔ CoherentNerve.Over (CubeFam.indexFunctor n)
      (X := (toLittle n).obj X) (Y := (toLittle n).obj Y) γ (((toLittle n).map X Y).app d x) := by
  refine forall_congr' fun i => Eq.congr_left ?_
  refine (congrArg (index n).map (OperadicNerve.Fam.homEquiv'_symm_eq _)).trans ?_
  refine Eq.trans ?_ (congrArg (CubeFam.indexFunctor n).map (CubeFam.homEquiv'_symm_eq _)).symm
  rfl

/-- The morphism of little cubes of a morphism of families of copies of the cube. -/
abbrev little {X Y : Families n} (F : X ⟶ Y) : (toLittle n).obj X ⟶ (toLittle n).obj Y :=
  (homIso X Y).hom F

/-- Composites of simplices of morphisms are composites of simplices of morphisms of little
cubes. -/
theorem toLittle_map_sComp {X Y Z : Families n} {d : SimplexCategoryᵒᵖ} (x : (sHom X Y).obj d)
    (y : (sHom Y Z).obj d) :
    ((toLittle n).map X Z).app d (CoherentNerve.sComp x y) = CoherentNerve.sComp
      (X := (toLittle n).obj X) (Y := (toLittle n).obj Y) (Z := (toLittle n).obj Z)
      (((toLittle n).map X Y).app d x) (((toLittle n).map Y Z).app d y) :=
  map_app_sComp (toLittle n) x y

/-- The constant simplices at a morphism correspond. -/
theorem toLittle_map_constSimplex {X Y : Families n} (F : X ⟶ Y) (d : SimplexCategoryᵒᵖ) :
    ((toLittle n).map X Y).app d (CoherentNerve.constSimplex F d) =
      CoherentNerve.constSimplex (little F) d :=
  map_app_constSimplex (toLittle n) (by
    rw [OperadicNerve.Fam.homEquiv'_eq, CubeFam.homEquiv'_eq]
    rfl) d

/-- A morphism is strictly coCartesian if the corresponding morphism of little cubes is. -/
theorem isStrictlyCoCartesian_of_little {X Y : Families n} (F : X ⟶ Y)
    (hF : CoherentNerve.IsStrictlyCoCartesian (CubeFam.indexFunctor n) (little F)) :
    CoherentNerve.IsStrictlyCoCartesian (index n) F := by
  intro Z β d x hx
  obtain ⟨y', ⟨h₁, h₂⟩, huniq⟩ := hF ((toLittle n).obj Z) β d (((toLittle n).map X Z).app d x)
    ((over_index_iff _ x).1 hx)
  obtain ⟨y, rfl⟩ := (bijective_toLittle_map Y Z d).2 y'
  have key : ∀ z : (sHom Y Z).obj d, ((toLittle n).map X Z).app d
      (CoherentNerve.sComp (CoherentNerve.constSimplex F d) z) =
      CoherentNerve.sComp (CoherentNerve.constSimplex (little F) d)
        (((toLittle n).map Y Z).app d z) := fun z => by
    rw [toLittle_map_sComp, toLittle_map_constSimplex]
  exact ⟨y, ⟨(over_index_iff β y).2 h₁, (bijective_toLittle_map X Z d).1 ((key y).trans h₂)⟩,
    fun z hz => (bijective_toLittle_map Y Z d).1 (huniq _ ⟨(over_index_iff β z).1 hz.1,
      (key z).symm.trans (congrArg _ hz.2)⟩)⟩

/-- Composition with the projections out of `m` copies of the cube identifies the simplices of
morphisms over `β` with the families of simplices over the composites of `β` with the `ρ^i`. -/
theorem existsUnique_comp_single {m : ℕ} (Z : Families n)
    (β : (index n).obj Z ⟶ (index n).obj (copies n m)) (d : SimplexCategoryᵒᵖ)
    (g : Fin m → (sHom Z (copies n 1)).obj d)
    (hg : ∀ i, CoherentNerve.Over (index n)
      (β ≫ (index n).map (ofHom (single i (RectEmb.id n)))) (g i)) :
    ∃! f : (sHom Z (copies n m)).obj d, CoherentNerve.Over (index n) β f ∧
      ∀ i, CoherentNerve.sComp f
        (CoherentNerve.constSimplex (ofHom (single i (RectEmb.id n))) d) = g i := by
  obtain ⟨f', ⟨h₁, h₂⟩, huniq⟩ := LittleCubes.existsUnique_comp_single ((toLittle n).obj Z) β d
    (fun i => ((toLittle n).map Z (copies n 1)).app d (g i))
    fun i => (over_index_iff _ (g i)).1 (hg i)
  obtain ⟨f, rfl⟩ := (bijective_toLittle_map Z (copies n m) d).2 f'
  have key : ∀ (z : (sHom Z (copies n m)).obj d) i, ((toLittle n).map Z (copies n 1)).app d
      (CoherentNerve.sComp z (CoherentNerve.constSimplex (ofHom (single i (RectEmb.id n))) d)) =
      CoherentNerve.sComp (((toLittle n).map Z (copies n m)).app d z)
        (CoherentNerve.constSimplex (single i (RectEmb.id n)) d) := fun z i => by
    rw [toLittle_map_sComp, toLittle_map_constSimplex]
    rfl
  exact ⟨f, ⟨(over_index_iff β f).2 h₁, fun i =>
      (bijective_toLittle_map Z (copies n 1) d).1 ((key f i).trans (h₂ i))⟩,
    fun z hz => (bijective_toLittle_map Z (copies n m) d).1 (huniq _
      ⟨(over_index_iff β z).1 hz.1, fun i => (key z i).symm.trans (congrArg _ (hz.2 i))⟩)⟩

/-- An edge over a projection `ρ^i` out of `m` copies of the cube keeps the copy `i`. -/
theorem exists_eq_edge_single {m : ℕ} {i : Fin m}
    {e : (OperadicNerve (points n) (continuous_comp (n := n))) _⦋1⦌}
    (he₁ : (OperadicNerve (points n) (continuous_comp (n := n))).δ 1 e =
      OperadicNerve.vertex (copies n m))
    (he₂ : (proj n).app (op ⦋1⦌) e = (NFin.rho.{1} m i).edge) :
    ∃ c, e = OperadicNerve.edge (ofHom (single i c)) := by
  obtain ⟨X, ⟨l, Y⟩, F, rfl⟩ := OperadicNerve.exists_edge_eq e
  obtain rfl : X = copies n m :=
    OperadicNerve.vertex_injective ((OperadicNerve.δ_one_edge F).symm.trans he₁)
  have h := (OperadicNerve.proj_app_edge F).symm.trans he₂
  obtain rfl : l = 1 := congrArg (fun s : ComposableArrows FinPtd.{1} 1 => (s.obj 1).card) h
  obtain ⟨c, hc⟩ := exists_eq_single (show CubeFam.Hom.index (little F) = FinPtd.rho.{0} m i from
    eq_of_heq (congr_arg_heq (fun s : ComposableArrows FinPtd.{1} 1 => s.hom) h))
  have hF : F = ofHom (single i c) := congrArg (ofHom (m := m) (l := 1)) hc
  exact ⟨c, congrArg OperadicNerve.edge hF⟩

/-- Any family of edges over the projections exhibits `m` copies of the cube as a product. -/
theorem isRelativeProduct_single (m : ℕ) (c : Fin m → RectEmb n) :
    IsRelativeProduct (proj n) (OperadicNerve.vertex (copies n m))
      fun i => OperadicNerve.edge (ofHom (single i (c i))) := by
  refine FoundationalLemmas.CoherentNerve.isRelativeProduct_ofNerve (index n)
    (OperadicNerve.Fam.isConstantOnEdges_indexFunctor _ _) (proj n) (fun _ _ => rfl)
    (X := copies n m) (Y := fun _ => copies n 1) (fun i => ofHom (single i (RectEmb.id n)))
    (fun i => ofHom (single i (c i))) (fun i => ?_) existsUnique_comp_single
  rw [OperadicNerve.Fam.homEquiv'_eq, OperadicNerve.Fam.homEquiv'_eq]
  exact (FactorizationHomology.exists_edge_toSSet_iff_joined
    (TopCat.of (copies n m ⟶ copies n 1)) _ _).2
      ((joined_single i (c i)).map (homIso (copies n m) (copies n 1)).inv.hom.continuous)

/-- The edge of an inert lift is coCartesian. -/
theorem isCoCartesianEdge_inertHom {m l : ℕ} (α : FinPtd.of.{0} m ⟶ FinPtd.of l)
    (hα : FinPtd.IsInert α) :
    IsCoCartesianEdge (proj n) (OperadicNerve.edge (ofHom (inertHom (k := n) α hα))) :=
  CoherentNerve.isCoCartesianEdge_ofNerve_app_mk₁ (index n)
    (OperadicNerve.Fam.isConstantOnEdges_indexFunctor _ _) (proj n) (fun _ _ => rfl)
    (ofHom (inertHom α hα))
    (isStrictlyCoCartesian_of_little _ (isStrictlyCoCartesian_inertHom α hα))

/-- The functor from the little `n`-cubes to pointed finite sets is an ∞-operad. -/
theorem isInfinityOperad_proj (n : ℕ) : IsInfinityOperad (proj n) := by
  refine ⟨OperadicNerve.quasicategory _ _, fun x g hi hg => ?_, fun m x e hx he => ?_,
    fun m c hc => ?_⟩
  · obtain ⟨X, rfl⟩ : ∃ X, OperadicNerve.vertex X = x := ⟨_, OperadicNerve.vertex_family x⟩
    obtain ⟨a, b, α, rfl⟩ := ComposableArrows.mk₁_surjective g
    obtain rfl : a = FinPtd.of X.1 := by
      have := hg.trans (OperadicNerve.proj_app_vertex X)
      exact congrArg (fun s : ComposableArrows FinPtd.{1} 0 => s.obj 0) this
    obtain ⟨l⟩ := b
    exact ⟨OperadicNerve.edge (ofHom (inertHom α hi)), OperadicNerve.δ_one_edge _,
      (OperadicNerve.proj_app_edge _).trans (congrArg ComposableArrows.mk₁ (index_inertHom α hi)),
      isCoCartesianEdge_inertHom α hi⟩
  · obtain ⟨⟨l, X⟩, rfl⟩ : ∃ X, OperadicNerve.vertex X = x := ⟨_, OperadicNerve.vertex_family x⟩
    obtain rfl : l = m := NFin.pt_injective ((OperadicNerve.proj_app_vertex _).symm.trans hx)
    choose c hc using fun i => exists_eq_edge_single (he i).1 (he i).2.1
    obtain rfl : e = fun i => OperadicNerve.edge (ofHom (single i (c i))) := funext hc
    exact isRelativeProduct_single l c
  · have hρ : ∀ i : Fin m, FinPtd.IsInert (FinPtd.rho.{0} m i) := fun i =>
      NFin.isInertEdge_rho m i
    refine ⟨OperadicNerve.vertex (copies n m),
      fun i => OperadicNerve.edge (ofHom (inertHom (FinPtd.rho.{0} m i) (hρ i))),
      OperadicNerve.proj_app_vertex _, fun i => ⟨OperadicNerve.δ_one_edge _, ?_,
        (OperadicNerve.proj_app_edge _).trans
          (congrArg ComposableArrows.mk₁ (index_inertHom _ (hρ i))),
        isCoCartesianEdge_inertHom _ (hρ i)⟩⟩
    obtain ⟨⟨l, X⟩, hX⟩ : ∃ X, OperadicNerve.vertex X = c i := ⟨_, OperadicNerve.vertex_family _⟩
    obtain rfl : l = 1 := NFin.pt_injective ((OperadicNerve.proj_app_vertex _).symm.trans
      ((congrArg _ hX).trans (hc i)))
    exact (OperadicNerve.δ_zero_edge _).trans hX

end FurtherNotions.SingleCube
