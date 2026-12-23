import Canon.LanglandsStatement.SatakeFunctor.GrassmannianPoint.Gerbe
import Canon.Lemmas.LanglandsStatement.TrivialGroupChain

/-!
# Base changes of the Grassmannian points of the trivial group

Where the adjoint sections vanish and all bundles are their bases, a morphism of points of the
Grassmannian is its map of algebras: the maps of bundles are forced and the map of a root is
fixed by its value on a generator.  So for the trivial group the points have base changes, and
these are all the morphisms out of them.
-/

noncomputable section

universe u w

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
  ClassicalLanglands InfinityCat
open scoped TensorProduct MonObj

namespace LanglandsStatement.TrivialGroupChain

open FactorisationOperation

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom] {n : ℕ}
  {A B C : RootedGrassmannianPoint k H X n}

/-- A point over the identity of a colour has one run of steps. -/
theorem subsingleton_rootSet (A : RootedGrassmannianPoint k H X n) :
    Subsingleton (RootSet A.point.chain.operation) := by
  have e : Subsingleton (Fin A.point.chain.operation.src.index.card) := by
    rw [A.operation_eq]
    exact inferInstanceAs (Subsingleton (Fin 1))
  refine ⟨fun D D' => RootSet.ext (Set.ext fun a => ?_)⟩
  obtain ⟨b, hb⟩ := D.nonempty
  obtain ⟨c, hc⟩ := D'.nonempty
  exact iff_of_true (Subsingleton.elim b a ▸ hb) (Subsingleton.elim c a ▸ hc)

/-- There is no split run. -/
theorem not_isSplit (A : RootedGrassmannianPoint k H X n)
    {D₁ D₂ D₃ : RootSet A.point.chain.operation} :
    ¬ RootSet.IsSplit D₁ D₂ D₃ := fun h => by
  obtain ⟨b, hb⟩ := D₁.nonempty
  have := subsingleton_rootSet A
  exact Set.disjoint_left.1 h.disjoint hb (Subsingleton.elim D₁ D₂ ▸ hb)

/-- The bundles are their bases. -/
def IsTrivialised (A : RootedGrassmannianPoint k H X n) : Prop :=
  ∀ m, IsIso (A.point.chain.torsor m).proj

/-- A point that a morphism reaches from one with such bundles has them too. -/
theorem IsTrivialised.of_hom (hA : IsTrivialised A) (φ : A ⟶ B) : IsTrivialised B := fun m => by
  have := hA (m.lift φ.hom.chain.operation)
  exact (φ.hom.chain.torsor m).isPullback.isIso_snd_of_isIso

/-- The forced map of bundles. -/
def bundleMap {G : Over (Spec (CommRingCat.of k))} [GrpObj G]
    {Y Y' : Over (Spec (CommRingCat.of k))} {Q : SchemeTorsor G Y'} {P : SchemeTorsor G Y}
    (hQ : IsIso Q.proj) (hP : IsIso P.proj) (f : Y' ⟶ Y) : SchemeTorsor.MapOver f Q P where
  hom := Q.proj ≫ f ≫ inv P.proj
  isPullback := IsPullback.of_vert_isIso ⟨by simp⟩
  act_hom := by
    rw [← cancel_mono P.proj]
    simp [SchemeTorsor.act, P.act_proj, reassoc_of% Q.act_proj]

/-- A semilinear map along the generators. -/
def rootMap {R R' : Type u} [CommRing R] [CommRing R'] (σ : R →+* R') {M M' : Type u}
    [AddCommGroup M] [Module R M] [AddCommGroup M'] [Module R' M'] {e : M} (e' : M')
    (he : Function.Bijective (LinearMap.toSpanSingleton R M e)) : M →ₛₗ[σ] M' where
  toFun x := σ ((LinearEquiv.ofBijective _ he).symm x) • e'
  map_add' x y := by rw [map_add, map_add, add_smul]
  map_smul' c x := by rw [map_smul, smul_eq_mul, map_mul, mul_smul]

theorem rootMap_smul {R R' : Type u} [CommRing R] [CommRing R'] (σ : R →+* R') {M M' : Type u}
    [AddCommGroup M] [Module R M] [AddCommGroup M'] [Module R' M'] {e : M} (e' : M')
    (he : Function.Bijective (LinearMap.toSpanSingleton R M e)) (r : R) :
    rootMap σ e' he (r • e) = σ r • e' :=
  congrArg (fun t => σ t • e') ((LinearEquiv.ofBijective _ he).symm_apply_apply r)

variable [Subsingleton (HopfAlgebra.PointDerivation k H)]

/-- Generators of the roots, the square of each of value one. -/
def IsGenerator (A : RootedGrassmannianPoint k H X n) (e : ∀ D, A.point.root D) : Prop :=
  ∀ D, Function.Bijective (LinearMap.toSpanSingleton A.point.chain.algebra (A.point.root D) (e D)) ∧
    runEquiv A.point.chain D (A.point.square D (e D ⊗ₜ e D)) = 1

variable {eA : ∀ D, A.point.root D} {eB : ∀ D, B.point.root D}

/-- A bilinear form of value one on a pair takes multiples to the product of the multiples. -/
theorem tmul_smul_smul {R M : Type u} [CommRing R] [AddCommGroup M] [Module R M]
    (f : M ⊗[R] M →ₗ[R] R) {e : M} (h : f (e ⊗ₜ e) = 1) (r s : R) :
    f ((r • e) ⊗ₜ (s • e)) = r * s := by
  rw [TensorProduct.tmul_smul, ← TensorProduct.smul_tmul', map_smul, map_smul, h, smul_eq_mul,
    smul_eq_mul, mul_one, mul_comm]

/-- The images of the multiples of a generator span. -/
theorem span_range_rootMap {R R' : Type u} [CommRing R] [CommRing R'] (σ : R →+* R') {M M' : Type u}
    [AddCommGroup M] [Module R M] [AddCommGroup M'] [Module R' M'] {e : M} {e' : M'}
    (he : Function.Bijective (LinearMap.toSpanSingleton R M e))
    (he' : Function.Surjective (LinearMap.toSpanSingleton R' M' e')) :
    Submodule.span R' (Set.range (rootMap σ e' he)) = ⊤ := by
  refine top_unique fun y _ => ?_
  obtain ⟨r, rfl⟩ := he' y
  refine Submodule.smul_mem _ r (Submodule.subset_span ⟨(1 : R) • e, ?_⟩)
  rw [rootMap_smul, map_one, one_smul]

/-- The maps along the generators keep forms of value one on them. -/
theorem form_rootMap {R R' : Type u} [CommRing R] [CommRing R'] (σ : R →+* R') {M M' : Type u}
    [AddCommGroup M] [Module R M] [AddCommGroup M'] [Module R' M'] {e : M} {e' : M'}
    (he : Function.Bijective (LinearMap.toSpanSingleton R M e))
    (f : M ⊗[R] M →ₗ[R] R) (f' : M' ⊗[R'] M' →ₗ[R'] R') (h : f (e ⊗ₜ e) = 1)
    (h' : f' (e' ⊗ₜ e') = 1) (x y : M) :
    f' (rootMap σ e' he x ⊗ₜ rootMap σ e' he y) = σ (f (x ⊗ₜ y)) := by
  obtain ⟨r, rfl⟩ := he.2 x
  obtain ⟨s, rfl⟩ := he.2 y
  rw [LinearMap.toSpanSingleton_apply, LinearMap.toSpanSingleton_apply, rootMap_smul, rootMap_smul,
    tmul_smul_smul f' h', tmul_smul_smul f h, map_mul]

/-- The value of a square, as a linear form. -/
abbrev squareForm (A : RootedGrassmannianPoint k H X n) (D : RootSet A.point.chain.operation) :
    A.point.root D ⊗[A.point.chain.algebra] A.point.root D →ₗ[A.point.chain.algebra]
      A.point.chain.algebra :=
  (runEquiv A.point.chain D).toLinearMap.comp (A.point.square D)

/-- The forced maps of chains over a map of algebras that takes the points to the points. -/
def chainMk (hA : IsTrivialised A) (hB : IsTrivialised B)
    (g : A.point.chain.algebra ⟶ B.point.chain.algebra)
    (hg : ∀ i, B.point.chain.points i = testHom g ≫ A.point.chain.points
      (labelMap (eqToHom (A.operation_eq.trans B.operation_eq.symm)) i)) :
    ChainPoint.Hom A.point.chain B.point.chain where
  operation := eqToHom (A.operation_eq.trans B.operation_eq.symm)
  map := g
  points_eq := hg
  torsor m := bundleMap (hB m) (hA _) _
  naturality {m m'} h := by
    have := hA (m.lift (eqToHom (A.operation_eq.trans B.operation_eq.symm)))
    rw [← cancel_mono (A.point.chain.torsor _).proj]
    simp only [Category.assoc]
    rw [(bundleMap (hB m) (hA _) _).isPullback.w, (A.point.chain.restrict _).isPullback.w,
      reassoc_of% (B.point.chain.restrict h).isPullback.w,
      reassoc_of% (bundleMap (hB m') (hA _) _).isPullback.w]
    refine congrArg (_ ≫ ·) ?_
    refine (ChainPoint.functionsTestHom_comp _ _ (_ ≫ _) rfl).trans
      (Eq.trans ?_ (ChainPoint.functionsTestHom_comp _ _ (_ ≫ _) rfl).symm)
    exact ChainPoint.functionsTestHom_congr ((Category.comp_id g).trans (Category.id_comp g).symm)

/-- The morphism of chains with roots of a map of algebras. -/
def rootedMk (hA : IsTrivialised A) (hB : IsTrivialised B) (he : IsGenerator A eA)
    (he' : IsGenerator B eB) (g : A.point.chain.algebra ⟶ B.point.chain.algebra)
    (hg : ∀ i, B.point.chain.points i = testHom g ≫ A.point.chain.points
      (labelMap (eqToHom (A.operation_eq.trans B.operation_eq.symm)) i)) : A.point ⟶ B.point where
  chain := chainMk hA hB g hg
  root {D D'} _ := rootMap g.hom.toRingHom (eB D') (he D).1
  span_root {D D'} _ := span_range_rootMap g.hom.toRingHom (he D).1 (he' D').1.2
  root_square {D D'} _ x y :=
    (isRunPushed_iff (chainMk hA hB g hg) _).2 (form_rootMap g.hom.toRingHom (he D).1 (squareForm A D)
      (squareForm B D') (he D).2 (he' D').2 x y)
  root_mul _ _ _ h _ _ _ := absurd h (not_isSplit A)

/-- **The morphism of a map of algebras** that takes the points to the points. -/
def homMk (hA : IsTrivialised A) (hB : IsTrivialised B) (he : IsGenerator A eA)
    (he' : IsGenerator B eB) (g : A.point.chain.algebra ⟶ B.point.chain.algebra)
    (hg : ∀ i, B.point.chain.points i = testHom g ≫ A.point.chain.points
      (labelMap (eqToHom (A.operation_eq.trans B.operation_eq.symm)) i)) : A ⟶ B where
  hom := rootedMk hA hB he he' g hg
  operation_eq := rfl
  frame_eq := by
    have := hA ((ChainPoint.startNode A.isHecke).around Set.univ)
    rw [← cancel_mono
        (A.point.chain.torsor ((ChainPoint.startNode A.isHecke).around Set.univ)).proj,
      Category.assoc, (RootedGrassmannianPoint.startMap _).isPullback.w, reassoc_of% B.frame_proj,
      Category.assoc, A.frame_proj, Category.comp_id]

/-- A morphism over a map of algebras that takes the points to the points and generators to
generators. -/
theorem exists_hom (hA : IsTrivialised A) (hB : IsTrivialised B) (he : IsGenerator A eA)
    (he' : IsGenerator B eB) (g : A.point.chain.algebra ⟶ B.point.chain.algebra)
    (hg : ∀ i, B.point.chain.points i = testHom g ≫ A.point.chain.points
      (labelMap (eqToHom (A.operation_eq.trans B.operation_eq.symm)) i)) :
    ∃ f : A ⟶ B, f.hom.chain.map = g ∧
      ∀ D D' (h : RootSet.IsComap f.hom.chain.operation D D'), f.hom.root h (eA D) = eB D' := by
  refine ⟨homMk hA hB he he' g hg, rfl, fun D D' _ => ?_⟩
  change rootMap g.hom.toRingHom (eB D') (he D).1 (eA D) = eB D'
  conv_lhs => arg 2; rw [← one_smul A.point.chain.algebra (eA D)]
  rw [rootMap_smul, map_one, one_smul]

omit [Subsingleton (HopfAlgebra.PointDerivation k H)] in
/-- A morphism is fixed by its map of algebras and its values at generators. -/
theorem hom_ext (hA : IsTrivialised A)
    (he : ∀ D, Function.Surjective
      (LinearMap.toSpanSingleton A.point.chain.algebra (A.point.root D) (eA D)))
    (f g : A ⟶ B) (hm : f.hom.chain.map = g.hom.chain.map)
    (hr : ∀ D D' (h : RootSet.IsComap f.hom.chain.operation D D')
      (h' : RootSet.IsComap g.hom.chain.operation D D'),
      f.hom.root h (eA D) = g.hom.root h' (eA D)) : f = g := by
  refine RootedGrassmannianPoint.Hom.ext ?_
  have hop : f.hom.chain.operation = g.hom.chain.operation :=
    f.operation_eq.trans g.operation_eq.symm
  refine RootedChainPoint.Hom.ext' (ChainPoint.Hom.ext' hop hm fun m => ?_) fun {D D'} h h' x => ?_
  · have := hA (m.lift g.hom.chain.operation)
    rw [← cancel_mono (A.point.chain.torsor (m.lift g.hom.chain.operation)).proj, Category.assoc,
      (A.point.chain.restrict _).isPullback.w, reassoc_of% (f.hom.chain.torsor m).isPullback.w,
      (g.hom.chain.torsor m).isPullback.w]
    refine congrArg (_ ≫ ·) ((ChainPoint.functionsTestHom_comp _ _ (_ ≫ _) rfl).trans ?_)
    exact ChainPoint.functionsTestHom_congr ((Category.id_comp _).trans hm)
  · obtain ⟨r, rfl⟩ := he D x
    rw [LinearMap.toSpanSingleton_apply, map_smulₛₗ, map_smulₛₗ, hr D D' h h']
    exact congrArg (· • _) (congrArg (fun φ => φ.hom r) hm)

/-- The image of generators under a morphism, for the one run. -/
def imageGenerator (φ : A ⟶ B) (eA : ∀ D, A.point.root D) (D' : RootSet B.point.chain.operation) :
    B.point.root D' :=
  φ.hom.root (RootSet.isComap_comap φ.hom.chain.operation D') (eA _)

omit [Subsingleton (HopfAlgebra.PointDerivation k H)] in
/-- A morphism takes a generator to its image, whatever run. -/
theorem root_eq_imageGenerator (φ : A ⟶ B) {D : RootSet A.point.chain.operation}
    {D' : RootSet B.point.chain.operation} (h : RootSet.IsComap φ.hom.chain.operation D D') :
    φ.hom.root h (eA D) = imageGenerator φ eA D' := by
  obtain rfl := h.eq_comap
  rfl

omit [Subsingleton (HopfAlgebra.PointDerivation k H)] in
/-- A composite at a generator. -/
theorem root_comp (φ : A ⟶ B) (ψ : B ⟶ C) {D : RootSet A.point.chain.operation}
    {D' : RootSet B.point.chain.operation} {D'' : RootSet C.point.chain.operation}
    (h : RootSet.IsComap (φ ≫ ψ).hom.chain.operation D D'')
    (h₂ : RootSet.IsComap ψ.hom.chain.operation D' D'') :
    (φ ≫ ψ).hom.root h (eA D) = ψ.hom.root h₂ (imageGenerator φ eA D') := by
  obtain rfl := h₂.eq_comap
  exact (RootedChainPoint.Hom.comp_root φ.hom ψ.hom h h.of_comp h₂ _).trans
    (congrArg (ψ.hom.root h₂) (root_eq_imageGenerator φ _))

omit [Subsingleton (HopfAlgebra.PointDerivation k H)] in
/-- Equal morphisms agree at a generator. -/
theorem root_congr {F G : A ⟶ B} (e : F = G) {D : RootSet A.point.chain.operation}
    {D' : RootSet B.point.chain.operation} (h : RootSet.IsComap F.hom.chain.operation D D') :
    F.hom.root h (eA D) = imageGenerator G eA D' := by
  subst e
  exact root_eq_imageGenerator F h

/-- The images of generators generate. -/
theorem isGenerator_image (he : IsGenerator A eA) (φ : A ⟶ B) :
    IsGenerator B (imageGenerator φ eA) := fun D' => by
  have := B.point.invertible D'
  have hd := RootSet.isComap_comap φ.hom.chain.operation D'
  refine ⟨Module.Invertible.bijective_of_surjective fun y => ?_, ?_⟩
  · have hy := (φ.hom.span_root hd).ge (Submodule.mem_top (x := y))
    have hle : Submodule.span B.point.chain.algebra (Set.range (φ.hom.root hd)) ≤
        LinearMap.range (LinearMap.toSpanSingleton B.point.chain.algebra (B.point.root D')
          (imageGenerator φ eA D')) := Submodule.span_le.2 fun _ ⟨x, hx⟩ => by
      obtain ⟨r, rfl⟩ := (he _).1.2 x
      refine ⟨φ.hom.chain.map.hom r, ?_⟩
      rw [← hx, LinearMap.toSpanSingleton_apply, LinearMap.toSpanSingleton_apply, map_smulₛₗ]
      rfl
    exact hle hy
  · refine ((isRunPushed_iff φ.hom.chain hd).1 (φ.hom.root_square hd _ _)).trans ?_
    rw [(he _).2, map_one]

/-- Morphisms out of a point factor uniquely through a morphism out of it. -/
theorem existsUnique_factor (hA : IsTrivialised A) (he : IsGenerator A eA) (φ : A ⟶ B)
    (g : B.point.chain.algebra ⟶ C.point.chain.algebra) (φ' : A ⟶ C)
    (hφ' : φ'.hom.chain.map = φ.hom.chain.map ≫ g) :
    ∃! χ : B ⟶ C, χ.hom.chain.map = g ∧ φ ≫ χ = φ' := by
  have hg : ∀ i, C.point.chain.points i = testHom g ≫ B.point.chain.points
      (labelMap (eqToHom (B.operation_eq.trans C.operation_eq.symm)) i) := fun i => by
    rw [φ'.hom.chain.points_eq, φ.hom.chain.points_eq, hφ', PuncturedDiscData.testHom_comp,
      Category.assoc, ← labelMap_comp]
    refine congrArg (fun o => testHom g ≫ testHom φ.hom.chain.map ≫
      A.point.chain.points (labelMap o i)) ?_
    rw [φ'.operation_eq, φ.operation_eq, eqToHom_trans]
  obtain ⟨χ, hmap, hval⟩ := exists_hom (hA.of_hom φ) (hA.of_hom φ') (isGenerator_image he φ)
    (isGenerator_image he φ') g hg
  refine ⟨χ, ⟨hmap, hom_ext hA (fun D => (he D).1.2) _ _ ?_ fun D D' h h' => ?_⟩,
    fun ψ hψ => hom_ext (hA.of_hom φ) (fun D => ((isGenerator_image he φ) D).1.2) _ _
      (hψ.1.trans hmap.symm) fun D D' h h' => ?_⟩
  · exact (congrArg (φ.hom.chain.map ≫ ·) hmap).trans hφ'.symm
  · exact (root_comp φ χ h (RootSet.isComap_comap _ D')).trans
      ((hval _ _ _).trans (root_eq_imageGenerator φ' h').symm)
  · rw [hval _ _ h']
    refine (root_comp φ ψ ((RootSet.isComap_comap _ D).comp h) h).symm.trans ?_
    exact root_congr hψ.2 ((RootSet.isComap_comap _ D).comp h)

/-- **Points with trivial bundles and generated roots have base changes**, granted a target for
every map of algebras. -/
theorem hasBaseChanges (hA : IsTrivialised A) (he : IsGenerator A eA)
    (hex : ∀ {S : CommAlgCat.{u} k} (f : A.point.chain.algebra ⟶ S),
      ∃ (B : RootedGrassmannianPoint k H X n) (φ : A ⟶ B),
        (RootedGrassmannianPoint.toAlgebra k H X n).IsHomLift f φ) :
    DerivedGeometry.ClassicalPrestack.hasBaseChanges
      (RootedGrassmannianPoint.toAlgebra k H X n) A :=
  ⟨hex, fun _ φ => DerivedGeometry.ClassicalPrestack.isStronglyCocartesian_of_unique _ φ
    fun g φ' h => existsUnique_factor hA he φ g φ' h⟩

/-- The unit is a generator of a ring. -/
theorem bijective_toSpanSingleton_one (S : Type u) [CommRing S] :
    Function.Bijective (LinearMap.toSpanSingleton S S 1) :=
  ⟨fun a b h => by simpa using h, fun a => ⟨a, by simp⟩⟩

/-- The unit generates free roots. -/
theorem isGenerator_of_rootedOf (P : ChainPoint.{u, u + 1} X (hopfGroup k H))
    (hP : P.operation = identity (FactorisationColour.whole n true))
    (frame : testScheme (PuncturedDiscData.functionsFunctor.obj (P.discOn Set.univ)) ⟶
      (P.torsor ((ChainPoint.startNode (hP ▸ rfl)).around Set.univ)).tot)
    (hframe : frame ≫ (P.torsor ((ChainPoint.startNode (hP ▸ rfl)).around Set.univ)).proj = 𝟙 _) :
    IsGenerator (⟨rootedOf P, hP, frame, hframe⟩ : RootedGrassmannianPoint k H X n)
      fun _ => (1 : P.algebra) :=
  fun D => ⟨bijective_toSpanSingleton_one P.algebra, by
    with_reducible exact runEquiv_rootedOf_square P D⟩

section TrivialGroup

attribute [local instance] subsingleton_pointDerivation

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom] {n : ℕ}
  {R : CommAlgCat.{u} k}

attribute [local instance] subsingleton_pointDerivation

/-- For the trivial group a point over every tuple, whose bundles are the discs. -/
def grassmannianPoint (x : Fin (n + 1) → (testScheme R ⟶ X)) : RootedGrassmannianPoint k k X n where
  point := rooted (identity (FactorisationColour.whole n true)) x fun _ _ h => absurd trivial h
  operation_eq := rfl
  frame := 𝟙 _
  frame_proj := Category.id_comp _

/-- Its bundles are their bases. -/
theorem isTrivialised_grassmannianPoint (x : Fin (n + 1) → (testScheme R ⟶ X)) :
    IsTrivialised (grassmannianPoint x) :=
  fun _ => IsIso.id _

/-- Its roots are generated by the unit. -/
theorem isGenerator_grassmannianPoint (x : Fin (n + 1) → (testScheme R ⟶ X)) :
    IsGenerator (grassmannianPoint x) fun _ => (1 : R) :=
  isGenerator_of_rootedOf
    (chain (identity (FactorisationColour.whole n true)) x fun _ _ h => absurd trivial h)
    rfl (𝟙 _) (Category.id_comp _)

/-- Along every map of algebras it goes to the point over the composite tuple. -/
theorem exists_lift_grassmannianPoint (x : Fin (n + 1) → (testScheme R ⟶ X))
    {S : CommAlgCat.{u} k} (f : R ⟶ S) :
    ∃ (B : RootedGrassmannianPoint k k X n) (φ : grassmannianPoint x ⟶ B),
      (RootedGrassmannianPoint.toAlgebra k k X n).IsHomLift f φ := by
  obtain ⟨φ, hφ, -⟩ := exists_hom (isTrivialised_grassmannianPoint x)
    (isTrivialised_grassmannianPoint fun i => testHom f ≫ x i) (isGenerator_grassmannianPoint x)
    (isGenerator_grassmannianPoint fun i => testHom f ≫ x i) f
    fun i => congrArg (fun j => testHom f ≫ x j) (labelMap_id i).symm
  have key : ∀ g, φ.hom.chain.map = g →
      (RootedGrassmannianPoint.toAlgebra k k X n).IsHomLift g φ := by
    rintro g rfl
    exact IsHomLift.map (RootedGrassmannianPoint.toAlgebra k k X n) φ
  exact ⟨_, φ, key f hφ⟩

/-- It has base changes. -/
theorem hasBaseChanges_grassmannianPoint (x : Fin (n + 1) → (testScheme R ⟶ X)) :
    DerivedGeometry.ClassicalPrestack.hasBaseChanges (RootedGrassmannianPoint.toAlgebra k k X n)
      (grassmannianPoint x) :=
  hasBaseChanges (isTrivialised_grassmannianPoint x) (isGenerator_grassmannianPoint x)
    fun f => exists_lift_grassmannianPoint x f

end TrivialGroup

end LanglandsStatement.TrivialGroupChain

end
