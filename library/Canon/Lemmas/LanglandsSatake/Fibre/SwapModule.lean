import Canon.LanglandsSatake.Convolution
import Canon.Lemmas.LanglandsSatake.Convolution.GraphChartCover
import Canon.Lemmas.LanglandsSatake.Fibre.FamilyOpenRestriction
import Canon.Lemmas.LanglandsSatake.Fibre.FamilyPairModule
import Canon.Lemmas.LanglandsSatake.Fibre.SwapPuncture

/-!
# The module of the family of pairs over the line

Over the line let `A` be, on the graphs and lattices of the family with roots `0` and `X`, a complex
which off an open `D` is `q^!` of the direct image by `e` of a module on pairs invariant under the
jets of the second factor, and near the origin a product with the line.  Let its fibre at the origin
be a shift of a complex whose direct image to pairs has the costalks of twisted pairs.  Then the
lowest part of the direct image of `A` gives a holonomic module on the windows of the product times
the line with no submodule or quotient at the origin, whose fibre there is the direct image of the
lowest cohomology of the twisted product and which off the origin is the direct image by the sum of
lattices of the inverse image of the module on pairs.

## Main results

* `LanglandsSatake.exists_swap_module_of_lowest`, `LanglandsSatake.exists_swap_module`
-/

noncomputable section

universe w u

open CategoryTheory Limits Pretriangulated Opposite AlgebraicGeometry LanglandsStatement
  ClassicalLanglands DerivedGeometry ClassicalLanglands.ProperComparison DerivedCategory
open scoped Polynomial
open Polynomial (X C monic_X_pow natDegree_X_pow)

namespace LanglandsSatake

attribute [local instance] smooth_line smooth_ambientPair smooth_prod
  MatrixRealisation.smooth_latticeAmbient

variable {k : Type u} [Field k]

/-- The spectrum of a smooth algebra is smooth. -/
theorem smooth_baseOver (R : Type u) [CommRing R] [Algebra k R] [Algebra.Smooth k R] :
    Smooth (baseOver k R).hom :=
  (parameterVariety k R).property.1

attribute [local instance] smooth_baseOver

/-- A rational point of a parameter scheme lies over the point. -/
theorem baseMap_left_hom {R : Type u} [CommRing R] [Algebra k R] (φ : R →ₐ[k] k) :
    Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ (baseOver k R).hom = (point (k := k)).obj.hom := by
  change Spec.map _ ≫ Spec.map _ = 𝟙 _
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp,
    show φ.toRingHom.comp (algebraMap k R) = RingHom.id k from φ.comp_algebraMap,
    CommRingCat.ofHom_id, Spec.map_id]

/-- The slice at a rational point, followed by the parameter, goes through the point. -/
theorem toBaseOver_comp_baseMap {R : Type u} [CommRing R] [Algebra k R] [Algebra.Smooth k R]
    (φ : R →ₐ[k] k) (p : point (k := k) ⟶ parameterVariety k R)
    (hp : p.hom.left = Spec.map (CommRingCat.ofHom φ.toRingHom)) (A : SmoothVariety k) :
    toBaseOver A.obj ≫ baseMap k φ = (toPoint A ≫ p).hom :=
  Over.OverMorphism.ext (congrArg (A.obj.hom ≫ ·) hp).symm

/-- The origin of the line. -/
abbrev lineOriginPoint : point (k := k) ⟶ parameterVariety k k[X] :=
  ObjectProperty.homMk (Over.homMk
    (Spec.map (CommRingCat.ofHom (Polynomial.aeval (R := k) (0 : k)).toRingHom))
    (baseMap_left_hom (Polynomial.aeval (R := k) (0 : k))))

/-- The fibre at the origin. -/
abbrev originSlice (A : SmoothVariety k) : A ⟶ prodVariety A (parameterVariety k k[X]) :=
  ObjectProperty.homMk (rationalSlice (Polynomial.aeval (R := k) (0 : k)) A.obj)

/-- The fibre at the origin keeps the point. -/
theorem originSlice_fst (A : SmoothVariety k) :
    originSlice A ≫ prodVarietyFst A (parameterVariety k k[X]) = 𝟙 A :=
  ObjectProperty.hom_ext _ (prod.lift_fst _ _)

/-- The fibre at the origin lies over the origin. -/
theorem originSlice_snd (A : SmoothVariety k) :
    originSlice A ≫ prodVarietySnd A (parameterVariety k k[X]) = toPoint A ≫ lineOriginPoint :=
  ObjectProperty.hom_ext _ ((prod.lift_snd _ _).trans
    (toBaseOver_comp_baseMap (Polynomial.aeval (R := k) (0 : k)) lineOriginPoint rfl A))

/-- **The projection of a product with an affine factor** as a square over the point. -/
theorem isPullback_forget_factor (A C B : SmoothVariety k) :
    IsPullback (toSchemeHom (prodVarietyMap (prodVarietyFst A C) B))
      (toSchemeHom (prodVarietyFst (prodVariety A C) B ≫ prodVarietySnd A C))
      (prodVariety A B).obj.hom C.obj.hom := by
  have h := (isPullback_prodVarietyFst (prodVariety A C) A B (prodVarietyFst A C)).flip.paste_vert
    (isPullback_prodVariety A C)
  have e : toSchemeHom (prodVarietyFst A B) ≫ toSchemeHom (toPoint A) = (prodVariety A B).obj.hom :=
    (congrArg toSchemeHom (hom_ext_point (prodVarietyFst A B ≫ toPoint A) (toPoint _))).trans
      rfl
  rw [e] at h
  exact h

/-- A complex in degree zero, shifted. -/
theorem nonempty_shift_single_iso {k : Type u} [Field k] [CharZero k]
    [∀ Y : Over (Spec (CommRingCat.of k)),
      HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf Y))]
    {S : SmoothVariety k} [Smooth S.obj.hom] {M : Hol.{w} S}
    {N : SheafOfModules.{u} (differentialOperatorSheaf S.obj)}
    (e : M.obj ≅ (singleFunctor _ 0).obj N) (n : ℤ) :
    Nonempty ((M⟦n⟧).obj ≅ ((singleFunctor _ 0).obj N)⟦n⟧) :=
  ⟨((holonomicComplexes S.obj).ι.commShiftIso n).app M ≪≫ (shiftFunctor _ n).mapIso e⟩

/-- The same, shifted twice. -/
theorem nonempty_shift_shift_single_iso {k : Type u} [Field k] [CharZero k]
    [∀ Y : Over (Spec (CommRingCat.of k)),
      HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf Y))]
    {S : SmoothVariety k} [Smooth S.obj.hom] {M : Hol.{w} S}
    {N : SheafOfModules.{u} (differentialOperatorSheaf S.obj)}
    (e : M.obj ≅ (singleFunctor _ 0).obj N) (n m l : ℤ) (h : n + m = l) :
    Nonempty (((M⟦n⟧)⟦m⟧).obj ≅ ((singleFunctor _ 0).obj N)⟦l⟧) := by
  obtain ⟨e'⟩ := nonempty_shift_single_iso e n
  exact ⟨((holonomicComplexes S.obj).ι.commShiftIso m).app _ ≪≫ (shiftFunctor _ m).mapIso e' ≪≫
    ((shiftFunctorAdd' _ n m l h).app _).symm⟩

variable {H : Type u} [CommRing H] [HopfAlgebra k H] (ρ : MatrixRealisation k H) (N a : ℕ)

/-- The map to pairs of the family over the line. -/
abbrev linePairMap : familyGraphs (R := k[X]) ρ a (N + a) ⟶
    prodVariety (ambientPair ρ (N + a) (N + a)) (parameterVariety k k[X]) :=
  familyRootPairMap ρ (X : k[X]) (N + a) (rootPolynomial X a) (monic_rootPolynomial _ _)
    (natDegree_rootPolynomial _ _)

/-- The map of graphs to pairs. -/
abbrev graphPairMap : prodVariety (graphVariety ρ a (N + a)) (ambientVariety ρ a) ⟶
    ambientPair ρ (N + a) (N + a) :=
  ObjectProperty.homMk (graphPair ρ a (N + a))

/-- The fibre at the origin of the map to pairs. -/
theorem isPullback_originSlice_linePairMap :
    IsPullback (toSchemeHom (originSlice (prodVariety (graphVariety ρ a (N + a))
        (ambientVariety ρ a))))
      (toSchemeHom (graphPairMap ρ N a)) (toSchemeHom (linePairMap ρ N a))
      (toSchemeHom (originSlice (ambientPair ρ (N + a) (N + a)))) :=
  isPullback_rationalSlice _ _
    (familyRootPair_snd ρ (N + a) (X : k[X]) (monic_rootPolynomial _ _)
      (natDegree_rootPolynomial _ _)) _
    (rationalSlice_familyRootPair ρ (X : k[X]) (N + a) _ (by simp) (monic_rootPolynomial _ _)
      (natDegree_rootPolynomial _ _) (map_lineOrigin_root k))

variable [IsAlgClosed k] [CharZero k] [Algebra.Smooth k (JetAlgebra k H (2 * a))]

/-- **Forgetting the jets** is smooth of the dimension of the jets. -/
theorem smoothOfRelativeDimension_forgetJets [ConnectedSpace (PrimeSpectrum H)]
    (hG : HopfAlgebra.IsReductive k H) :
    SmoothOfRelativeDimension (jetsDimension k H (2 * a)) (toSchemeHom (forgetJets ρ N a)) :=
  (smoothOfRelativeDimension_isStableUnderBaseChange (n := jetsDimension k H (2 * a))).of_isPullback
    (isPullback_forget_factor (ambientVariety ρ N) (jetVariety k H a)
      (ambientVariety ρ a)).flip (smoothOfRelativeDimension_jets hG (2 * a))

omit [IsAlgClosed k] [CharZero k] [Algebra.Smooth k (JetAlgebra k H (2 * a))] in
/-- The line without the origin is smooth of relative dimension one under every factor. -/
theorem smoothOfRelativeDimension_fst_away (A : SmoothVariety k) {R' : Type u} [CommRing R']
    [Algebra k R'] [Algebra k[X] R'] [IsScalarTower k k[X] R']
    [IsLocalization.Away (X : k[X]) R'] [Algebra.Smooth k R'] :
    SmoothOfRelativeDimension 1 (toSchemeHom (prodVarietyFst A (parameterVariety k R'))) := by
  have hbm : IsOpenImmersion (baseMap k (IsScalarTower.toAlgHom k k[X] R')).left :=
    IsOpenImmersion.of_isLocalization (S := R') (X : k[X])
  have : SmoothOfRelativeDimension 1 (baseOver k k[X]).hom := smoothOfRelativeDimension_line k
  have h : SmoothOfRelativeDimension (0 + 1)
      ((baseMap k (IsScalarTower.toAlgHom k k[X] R')).left ≫ (baseOver k k[X]).hom) := inferInstance
  rw [Over.w] at h
  exact (smoothOfRelativeDimension_isStableUnderBaseChange (n := 1)).of_isPullback
    (isPullback_prodVariety A (parameterVariety k R')).flip h

variable [ConnectedSpace (PrimeSpectrum H)]
  [∀ Y : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf Y))]
  {P : HolonomicPreservation.{w} k} (I : HolonomicInputs P)
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  (B : HopfAlgebra.BorelTorus k H Λ) (hG : HopfAlgebra.IsReductive k H)
  {S : Finset ((Λ →+ ℤ) × (Λ →+ ℤ))} (hS : ∀ p ∈ S, B.IsDominant p.1 ∧ B.IsDominant p.2)
  {R' : Type u} [CommRing R'] [Algebra k R'] [Algebra k[X] R'] [IsScalarTower k k[X] R']
  [IsLocalization.Away (X : k[X]) R'] [Algebra.Smooth k R'] [Nontrivial R']
  (hs : IsUnit (IsScalarTower.toAlgHom k k[X] R' X)) {r q : R'[X]}
  (hq : IsRootMultiplier N a (IsScalarTower.toAlgHom k k[X] R' X) r q)
  {off : (prodVariety (ambientVariety ρ N) (ambientVariety ρ a)).obj.left.Opens}
  {X₀ : Hol.{w} (prodVariety (ambientVariety ρ N) (ambientVariety ρ a))}
  {N₁ : SheafOfModules.{u}
    (differentialOperatorSheaf (prodVariety (ambientVariety ρ N) (ambientVariety ρ a)).obj)}
  (hN₁ : haveI := (prodVariety (ambientVariety ρ N) (ambientVariety ρ a)).property.1
    IsHolonomicDModule N₁)
  (eX : X₀.obj ≅ (singleFunctor _ 0).obj N₁)
  (hX : I.operations.vanishesOn _ off X₀)
  {D : (familyGraphs (R := k[X]) ρ a (N + a)).obj.left.Opens}
  {A : Hol.{w} (familyGraphs (R := k[X]) ρ a (N + a))}
  (α : A ⟶ (P.holPull (familyQMap ρ a (N + a) (rootPolynomial (X : k[X]) a)
      (monic_rootPolynomial _ _) (natDegree_rootPolynomial _ _))).obj
    ((P.holPush (familyEMap ρ (monic_rootPolynomial (X : k[X]) a) (natDegree_rootPolynomial _ _)
      (rfl : N + a = N + a) (X ^ N) (monic_X_pow N) (natDegree_X_pow N))).obj
        ((P.holPull (prodVarietyFst _ _)).obj X₀)))
  (hA : I.operations.vanishesOn _ D A)
  (hα : ∀ x : point (k := k) ⟶ familyGraphs (R := k[X]) ρ a (N + a), pointImage x ∉ D →
    IsIso ((P.holPull x).map α))
  (hoff : ∀ x : point (k := k) ⟶ _,
    pointImage (x ≫ coprimeTorsorMap ρ (IsScalarTower.toAlgHom k k[X] R') X hs hq ≫
        familyChange (IsScalarTower.toAlgHom k k[X] R') _) ∈ D →
      pointImage (x ≫ prodVarietyFst _ _ ≫ forgetJets ρ N a) ∈ off)
  (hcover : ∀ o, toSchemeHom (familyChange (IsScalarTower.toAlgHom k k[X] R')
      (prodVariety (graphVariety ρ a (N + a)) (ambientVariety ρ a))) o ∈ D ∨
    o ∈ Set.range (toSchemeHom (coprimeTorsorMap ρ (IsScalarTower.toAlgHom k k[X] R') X hs hq)))
  (hjet : Nonempty ((P.holPull (ObjectProperty.homMk
      (prod.map (𝟙 (ambientVariety ρ N).obj) (jetActMap ρ a).hom) :
        prodVariety (ambientVariety ρ N) (prodVariety (jetVariety k H a) (ambientVariety ρ a)) ⟶
          prodVariety (ambientVariety ρ N) (ambientVariety ρ a))).obj X₀ ≅
    (P.holPull (ObjectProperty.homMk (prod.map (𝟙 (ambientVariety ρ N).obj)
      (prodVarietySnd (jetVariety k H a) (ambientVariety ρ a)).hom) :
        prodVariety (ambientVariety ρ N) (prodVariety (jetVariety k H a) (ambientVariety ρ a)) ⟶
          prodVariety (ambientVariety ρ N) (ambientVariety ρ a))).obj X₀))
  (E : Hol.{w} (prodVariety (graphVariety ρ a (N + a)) (ambientVariety ρ a)))
  (eA : (P.holPull (originSlice _)).obj A ≅ E⟦(jetsDimension k H (2 * a) : ℤ)⟧)
  (hE : ((P.holPush (graphPairMap ρ N a)).obj E).obj.IsGE (-(jetsDimension k H (2 * a) : ℤ)))
  (hprof : ∀ n : ℤ,
    HasPairCostalks ρ B P S (pushHomology (P := P) (graphPairMap ρ N a) E n) ∧
      HasPairCostalks ρ B P S
        ((P.holDual _).obj (op (pushHomology (P := P) (graphPairMap ρ N a) E n))))

/-- The direct image to pairs, in the degrees of its lowest part. -/
abbrev linePairs :
    Hol.{w} (prodVariety (ambientPair ρ (N + a) (N + a)) (parameterVariety k k[X])) :=
  ((P.holPush (linePairMap ρ N a)).obj A)⟦-(2 * (jetsDimension k H (2 * a)) + 1 : ℤ)⟧

include I in
/-- Base change of a shifted direct image. -/
theorem nonempty_pull_push_shift_iso_of_iso {T₀ T O₀ O : SmoothVariety k} {i'' : O₀ ⟶ O}
    {π₀ : O₀ ⟶ T₀} {π : O ⟶ T} {i' : T₀ ⟶ T}
    (hsq : IsPullback (toSchemeHom i'') (toSchemeHom π₀) (toSchemeHom π) (toSchemeHom i'))
    {M : Hol.{w} O} {M₀ : Hol.{w} O₀} {d n m : ℤ} (e : (P.holPull i'').obj M ≅ M₀⟦d⟧)
    (h : d + n = m) :
    Nonempty ((P.holPull i').obj (((P.holPush π).obj M)⟦n⟧) ≅ ((P.holPush π₀).obj M₀)⟦m⟧) := by
  obtain ⟨bc⟩ := I.operations.baseChange i'' π₀ π i' hsq
  let N := (P.holPush π₀).obj M₀
  have c₁ : (P.holPull i').obj (((P.holPush π).obj M)⟦n⟧) ≅
      ((P.holPull i').obj ((P.holPush π).obj M))⟦n⟧ :=
    ((P.holPull i').commShiftIso n).app _
  have c₂ : (P.holPush π₀).obj (M₀⟦d⟧) ≅ N⟦d⟧ := ((P.holPush π₀).commShiftIso d).app M₀
  have c₃ : N⟦m⟧ ≅ (N⟦d⟧)⟦n⟧ := (shiftFunctorAdd' (Hol.{w} T₀) d n m h).app N
  have c₄ : (P.holPull i').obj ((P.holPush π).obj M) ≅ N⟦d⟧ :=
    bc.app M ≪≫ (P.holPush π₀).mapIso e ≪≫ c₂
  exact ⟨c₁ ≪≫ (shiftFunctor (Hol.{w} T₀) n).mapIso c₄ ≪≫ c₃.symm⟩

include I eA in
omit [Algebra.Smooth k (JetAlgebra k H (2 * a))] [ConnectedSpace (PrimeSpectrum H)] in
/-- The direct image to pairs at the origin. -/
theorem nonempty_pull_originSlice_linePairs_iso :
    Nonempty ((P.holPull (originSlice _)).obj (linePairs ρ N a (P := P) (A := A)) ≅
      ((P.holPush (graphPairMap ρ N a)).obj E)⟦-(jetsDimension k H (2 * a) : ℤ) - 1⟧) := by
  exact nonempty_pull_push_shift_iso_of_iso I (isPullback_originSlice_linePairMap ρ N a) eA
    (m := -(jetsDimension k H (2 * a) : ℤ) - 1) (by omega)

omit [IsAlgClosed k] [Algebra.Smooth k (JetAlgebra k H (2 * a))]
  [ConnectedSpace (PrimeSpectrum H)] in
/-- An inverse image of a direct image that is a direct image of an inverse image after a smooth
one, shifted, at varieties and maps equal to the given ones. -/
theorem nonempty_pull_push_shift_transport {O W U V Z Z' S₀ S₀' : SmoothVariety k} {π : O ⟶ Z}
    {j : S₀ ⟶ Z} {σ : W ⟶ S₀} {g : W ⟶ U} {h : V ⟶ U} {K : Hol.{w} O} {M : Hol.{w} U}
    (e : (P.holPull j).obj ((P.holPush π).obj K) ≅
      (P.holPush σ).obj ((P.holPull g).obj ((P.holPush h).obj ((P.holPull h).obj M))))
    (hS : S₀ = S₀') (hZ : Z = Z') {π' : O ⟶ Z'} (hπ : HEq π π') {j' : S₀' ⟶ Z'} (hj : HEq j j')
    {σ' : W ⟶ S₀'} (hσ : HEq σ σ') (n : ℤ) :
    Nonempty ((P.holPull j').obj (((P.holPush π').obj K)⟦n⟧) ≅
      (P.holPush σ').obj ((P.holPull g).obj ((P.holPush h).obj ((P.holPull h).obj (M⟦n⟧))))) := by
  subst hS hZ
  cases hπ
  cases hj
  cases hσ
  exact ⟨((P.holPull j).commShiftIso n).app _ ≪≫ (shiftFunctor _ n).mapIso e ≪≫
    (((P.holPush σ).commShiftIso n).app _).symm ≪≫ (P.holPush σ).mapIso
      ((((P.holPull g).commShiftIso n).app _).symm ≪≫ (P.holPull g).mapIso
        ((((P.holPush h).commShiftIso n).app _).symm ≪≫ (P.holPush h).mapIso
          (((P.holPull h).commShiftIso n).app M).symm))⟩

include I hX α hA hα hoff hcover hjet in
omit [ConnectedSpace (PrimeSpectrum H)] in
/-- The direct image to pairs where the roots differ. -/
theorem nonempty_pull_away_linePairs_iso :
    Nonempty ((P.holPull (familyChange (IsScalarTower.toAlgHom k k[X] R')
        (ambientPair ρ (N + a) (N + a)))).obj (linePairs ρ N a (P := P) (A := A)) ≅
      (P.holPush (Y := prodVariety (ambientPair ρ (N + a) (N + a)) (parameterVariety k R'))
          (coprimeInclusionMap ρ (IsScalarTower.toAlgHom k k[X] R') X hs hq)).obj
        ((P.holPull (prodVarietyFst _ _)).obj ((P.holPush (forgetJets ρ N a)).obj
          ((P.holPull (forgetJets ρ N a)).obj
            (X₀⟦-(2 * (jetsDimension k H (2 * a)) + 1 : ℤ)⟧))))) := by
  have : IsOpenImmersion (baseMap k (IsScalarTower.toAlgHom k k[X] R')).left :=
    IsOpenImmersion.of_isLocalization (S := R') (X : k[X])
  obtain ⟨c₀⟩ := nonempty_pull_familyRootPair_coprime_iso ρ (IsScalarTower.toAlgHom k k[X] R')
    (X : k[X]) hs hq (monic_rootPolynomial _ _) (natDegree_rootPolynomial _ _) P I hX α hA hα hoff
    hcover hjet
  obtain ⟨c₁⟩ := nonempty_pull_push_shift_transport c₀
    (S₀' := prodVariety (ambientPair ρ (N + a) (N + a)) (parameterVariety k R'))
    (Z' := prodVariety (ambientPair ρ (N + a) (N + a)) (parameterVariety k k[X])) rfl rfl
    (π' := linePairMap ρ N a) HEq.rfl
    (j' := familyChange (IsScalarTower.toAlgHom k k[X] R') (ambientPair ρ (N + a) (N + a))) HEq.rfl
    (σ' := coprimeInclusionMap ρ (IsScalarTower.toAlgHom k k[X] R') (X : k[X]) hs hq) HEq.rfl
    (-(2 * (jetsDimension k H (2 * a)) + 1 : ℤ))
  exact ⟨c₁⟩

include hG hN₁ eX in
/-- The jets forgotten, the module is in degrees at least one. -/
theorem isGE_push_pull_forgetJets :
    ((P.holPush (forgetJets ρ N a)).obj ((P.holPull (forgetJets ρ N a)).obj
      (X₀⟦-(2 * (jetsDimension k H (2 * a)) + 1 : ℤ)⟧))).obj.IsGE 1 := by
  let n : ℤ := -(2 * (jetsDimension k H (2 * a)) + 1)
  let X₁ : Hol.{w} (prodVariety (ambientVariety ρ N) (ambientVariety ρ a)) := X₀⟦n⟧
  let eX₁ : X₁.obj ≅ ((singleFunctor _ 0).obj N₁)⟦-(2 * (jetsDimension k H (2 * a)) + 1 : ℤ)⟧ :=
    ((holonomicComplexes _).ι.commShiftIso n).app X₀ ≪≫ (shiftFunctor _ n).mapIso eX
  have := hG.1
  have : IsDomain H := HopfAlgebra.isDomain_of_connectedSpace k H
  have : IsDomain (JetAlgebra k H (2 * a)) := JetAlgebra.isDomain_of_smooth k H (2 * a)
  have := smoothOfRelativeDimension_forgetJets ρ N a hG
  obtain ⟨L₁, G₁, a₁, b₁, t₁, hd₁, -, hG₁, ⟨eL₁⟩⟩ :=
    exists_lowest_push_pull P (forgetJets ρ N a) (jetsDimension k H (2 * a))
      (ArcGroup.jetPoint (1 : ArcGroup k H k) (2 * a)) _
      (isPullback_forget_factor (ambientVariety ρ N) (jetVariety k H a) (ambientVariety ρ a))
      hN₁ eX₁
  have h₁ : L₁.obj.IsGE 1 := by
    have : TStructure.t.IsGE ((singleFunctor _ 0).obj N₁) 0 :=
      inferInstanceAs (((singleFunctor _ 0).obj N₁).IsGE 0)
    have := TStructure.t.isGE_shift ((singleFunctor _ 0).obj N₁) 0 (-1) 1 (by omega)
    exact TStructure.t.isGE_of_iso ((holonomicComplexes _).ι.mapIso eL₁ ≪≫
      ((holonomicComplexes _).ι.commShiftIso (2 * jetsDimension k H (2 * a) : ℤ)).app X₁ ≪≫
      (shiftFunctor _ (2 * (jetsDimension k H (2 * a)) : ℤ)).mapIso eX₁ ≪≫
        ((shiftFunctorAdd' _ (-(2 * (jetsDimension k H (2 * a)) + 1 : ℤ))
          (2 * jetsDimension k H (2 * a) : ℤ) (-1) (by omega)).app _).symm).symm 1
  have h₃ : G₁.obj.IsGE 1 :=
    haveI : TStructure.t.IsGE G₁.obj
        (2 * jetsDimension k H (2 * a) + 1 - 2 * jetsDimension k H (2 * a) + 1) := hG₁
    TStructure.t.isGE_of_ge G₁.obj 1
      (2 * jetsDimension k H (2 * a) + 1 - 2 * jetsDimension k H (2 * a) + 1) (by omega)
  exact isGE_obj₂ ((holonomicComplexes _).ι.map_distinguished _ hd₁) 1 h₁ h₃

include I hG hN₁ eX hX α hA hα hoff hcover hjet eA hE in
/-- **The direct image to pairs is in degrees at least zero.** -/
theorem isGE_linePairs : (linePairs ρ N a (P := P) (A := A)).obj.IsGE 0 := by
  let K := linePairs ρ N a (P := P) (A := A)
  let i' := originSlice (ambientPair ρ (N + a) (N + a))
  obtain ⟨e₀⟩ := nonempty_pull_originSlice_linePairs_iso ρ N a I E eA
  obtain ⟨c₁⟩ := nonempty_pull_away_linePairs_iso ρ N a I hs hq hX α hA hα hoff hcover hjet
  let j' := familyChange (IsScalarTower.toAlgHom k k[X] R') (ambientPair ρ (N + a) (N + a))
  let σ₂ : prodVariety (prodVariety (ambientVariety ρ N) (ambientVariety ρ a))
      (parameterVariety k R') ⟶
      prodVariety (ambientPair ρ (N + a) (N + a)) (parameterVariety k R') :=
    coprimeInclusionMap ρ (IsScalarTower.toAlgHom k k[X] R') (X : k[X]) hs hq
  have : IsClosedImmersion (toSchemeHom σ₂) := isClosedImmersion_coprimeInclusion ρ rfl hs hq
  have : IsOpenImmersion (toSchemeHom j') :=
    isOpenImmersion_parameterChange_away (R' := R') (X : k[X]) (ambientPair ρ (N + a) (N + a)).obj
  let q₁ := prodVarietyFst (prodVariety (ambientVariety ρ N) (ambientVariety ρ a))
    (parameterVariety k R')
  have : SmoothOfRelativeDimension 1 q₁.hom.left := smoothOfRelativeDimension_fst_away _
  have hU' : ((P.holPull j').obj K).obj.IsGE 0 := by
    have h := isGE_holPush_of_closedImmersion P σ₂ _ _
      (isGE_holPull_of_smooth P q₁ 1 _ 1 (isGE_push_pull_forgetJets ρ N a hG hN₁ eX (P := P)))
    simp only [Nat.cast_one, add_neg_cancel, add_zero] at h
    exact @Triangulated.TStructure.isGE_of_iso _ _ _ _ _ _ _ TStructure.t _ _
      ((holonomicComplexes _).ι.mapIso c₁).symm _ h
  have := isAffineHom_puncture (ambientPair ρ (N + a) (N + a)) (X : k[X])
  have : IsClosedImmersion (toSchemeHom i') :=
    isClosedImmersion_slice (originSlice_fst _) (originSlice_snd _)
  refine isGE_of_closed_and_open P I i' (puncture (ambientPair ρ (N + a) (N + a)) (X : k[X]))
    (mem_puncture_or_mem_range _ _ (ker_lineOrigin k) rfl (originSlice_fst _) (originSlice_snd _))
    (notMem_puncture _ _ (ker_lineOrigin k) rfl (originSlice_snd _)) K 0 ?_
    (isGE_pull_openInclusion_of_range j' _
      (haveI := isOpenImmersion_parameterChange_away (R' := R') (X : k[X])
        (ambientPair ρ (N + a) (N + a)).obj
       opensRange_parameterChange_away (R' := R') (X : k[X]) _) K 0 hU')
  have : TStructure.t.IsGE ((P.holPush (graphPairMap ρ N a)).obj E).obj
      (-(jetsDimension k H (2 * a) : ℤ)) := hE
  have := TStructure.t.isGE_shift ((P.holPush (graphPairMap ρ N a)).obj E).obj
    (-(jetsDimension k H (2 * a) : ℤ))
    (-(jetsDimension k H (2 * a) : ℤ) - 1) 1 (by omega)
  have : TStructure.t.IsGE ((P.holPull i').obj K).obj 1 :=
    @Triangulated.TStructure.isGE_of_iso _ _ _ _ _ _ _ TStructure.t _ _
      ((holonomicComplexes _).ι.mapIso e₀ ≪≫
        ((holonomicComplexes _).ι.commShiftIso (-(jetsDimension k H (2 * a) : ℤ) - 1)).app _).symm 1
      ‹TStructure.t.IsGE
        ((((P.holPush (graphPairMap ρ N a)).obj E).obj)⟦-(jetsDimension k H (2 * a) : ℤ) - 1⟧) 1›
  exact TStructure.t.isGE_of_ge ((P.holPull i').obj K).obj 0 1 (by omega)

/-- The sum of lattices where the roots differ, as a map of varieties. -/
abbrev coprimeSumMap :
    prodVariety (prodVariety (ambientVariety ρ N) (ambientVariety ρ a)) (parameterVariety k R') ⟶
      prodVariety (ambientVariety ρ (N + a)) (parameterVariety k R') :=
  ObjectProperty.homMk (familySumAmbient ρ
    (slotRootSplit ρ N a (N + a) (IsScalarTower.toAlgHom k k[X] R' X) r q)
    fun j => (exists_inverse_slotRootSplit ρ hs hq rfl j).imp fun _ e => e.1)

include I hG hN₁ eX hX α hA hα hoff hcover hjet in
/-- **The lowest part of the family where the roots differ.** -/
theorem nonempty_pull_push_lowest_linePairs_iso
    {L G : Hol.{w} (prodVariety (ambientPair ρ (N + a) (N + a)) (parameterVariety k k[X]))}
    {aL : L ⟶ linePairs ρ N a (P := P) (A := A)} {bK : linePairs ρ N a (P := P) (A := A) ⟶ G}
    {cK : G ⟶ L⟦(1 : ℤ)⟧} (hd : Triangle.mk aL bK cK ∈ distTriang _) (hL : L.obj.IsLE 0)
    (hG' : G.obj.IsGE 1) :
    Nonempty ((P.holPull (familyChange (IsScalarTower.toAlgHom k k[X] R')
        (ambientVariety ρ (N + a)))).obj
          ((P.holPush (prodVarietyMap (pairSnd ρ (N + a) (N + a)) _)).obj L) ≅
      (P.holPush (coprimeSumMap ρ N a hs hq)).obj ((P.holPull (prodVarietyFst _ _)).obj
        ((X₀⟦-(2 * (jetsDimension k H (2 * a)) + 1 : ℤ)⟧)⟦(2 * jetsDimension k H (2 * a) : ℤ)⟧)))
    := by
  obtain ⟨eX₁⟩ := nonempty_shift_single_iso eX (-(2 * (jetsDimension k H (2 * a)) + 1 : ℤ))
  have := hG.1
  have : IsDomain H := HopfAlgebra.isDomain_of_connectedSpace k H
  have : IsDomain (JetAlgebra k H (2 * a)) := JetAlgebra.isDomain_of_smooth k H (2 * a)
  have := smoothOfRelativeDimension_forgetJets ρ N a hG
  obtain ⟨c₁⟩ := nonempty_pull_away_linePairs_iso ρ N a I hs hq hX α hA hα hoff hcover hjet
  let j' := familyChange (IsScalarTower.toAlgHom k k[X] R') (ambientPair ρ (N + a) (N + a))
  let σ₂ := coprimeInclusionMap ρ (IsScalarTower.toAlgHom k k[X] R') (X : k[X]) hs hq
  have : IsClosedImmersion (toSchemeHom σ₂) := isClosedImmersion_coprimeInclusion ρ rfl hs hq
  have : IsOpenImmersion j'.hom.left :=
    isOpenImmersion_parameterChange_away (R' := R') (X : k[X]) (ambientPair ρ (N + a) (N + a)).obj
  have : SmoothOfRelativeDimension 0 (toSchemeHom j') :=
    inferInstanceAs (SmoothOfRelativeDimension 0 j'.hom.left)
  have := smoothOfRelativeDimension_fst_away (R' := R')
    (prodVariety (ambientVariety ρ N) (ambientVariety ρ a))
  let π' : prodVariety (ambientPair ρ (N + a) (N + a)) (parameterVariety k R') ⟶
      prodVariety (ambientVariety ρ (N + a)) (parameterVariety k R') :=
    prodVarietyMap (pairSnd ρ (N + a) (N + a)) (parameterVariety k R')
  have hsq : IsPullback (toSchemeHom j') (toSchemeHom π')
      (toSchemeHom (prodVarietyMap (pairSnd ρ (N + a) (N + a)) (parameterVariety k k[X])))
      (toSchemeHom (familyChange (IsScalarTower.toAlgHom k k[X] R') (ambientVariety ρ (N + a)))) :=
    isPullback_parameterChange (IsScalarTower.toAlgHom k k[X] R')
      ((prod.map_snd _ _).trans (Category.comp_id _))
      ((prod.map_snd _ _).trans (Category.comp_id _))
      (prod_map_parameterChange (IsScalarTower.toAlgHom k k[X] R')
        (prod.snd : ρ.latticeAmbient (N + a) k ⨯ ρ.latticeAmbient (N + a) k ⟶ _)).symm
  obtain ⟨c₂⟩ := nonempty_pull_push_lowest_iso_of_openChart P j' σ₂
    (prodVarietyFst (prodVariety (ambientVariety ρ N) (ambientVariety ρ a))
      (parameterVariety k R')) 1 hd hL
    hG' (prodVarietyMap (pairSnd ρ (N + a) (N + a)) (parameterVariety k k[X]))
    (familyChange (IsScalarTower.toAlgHom k k[X] R') (ambientVariety ρ (N + a))) π' hsq
    (forgetJets ρ N a) (jetsDimension k H (2 * a))
    (ArcGroup.jetPoint (1 : ArcGroup k H k) (2 * a)) _
    (isPullback_forget_factor (ambientVariety ρ N) (jetVariety k H a) (ambientVariety ρ a))
    hN₁ eX₁ (by omega) c₁
  have hσ : σ₂ ≫ π' = coprimeSumMap ρ N a hs hq := by
    refine ObjectProperty.hom_ext _ (Limits.prod.hom_ext ?_ ?_)
    · show (coprimeInclusion ρ rfl hs r q hq ≫ prod.map prod.snd (𝟙 _)) ≫ prod.fst =
        familySumAmbient ρ (slotRootSplit ρ N a (N + a) ((IsScalarTower.toAlgHom k k[X] R') X) r q)
          (fun j => (exists_inverse_slotRootSplit ρ hs hq rfl j).imp fun _ e => e.1) ≫ prod.fst
      rw [Category.assoc, prod.map_fst, coprimeInclusion, prod.lift_fst_assoc, prod.lift_snd]
    · show (coprimeInclusion ρ rfl hs r q hq ≫ prod.map prod.snd (𝟙 _)) ≫ prod.snd =
        familySumAmbient ρ (slotRootSplit ρ N a (N + a) ((IsScalarTower.toAlgHom k k[X] R') X) r q)
          (fun j => (exists_inverse_slotRootSplit ρ hs hq rfl j).imp fun _ e => e.1) ≫ prod.snd
      rw [Category.assoc, prod.map_snd, Category.comp_id, coprimeInclusion, prod.lift_snd,
        familySumAmbient_snd]
  exact ⟨c₂ ≪≫ (eqToIso (congrArg P.holPush hσ)).app _⟩

variable (hloc :
    ∀ t : point ⟶ prodVariety (ambientPair ρ (N + a) (N + a)) (parameterVariety k k[X]),
    ∃ W : (prodVariety (ambientPair ρ (N + a) (N + a)) (parameterVariety k k[X])).obj.left.Opens,
      pointImage t ∈ W ∧
      (IsZero ((P.holPull (openInclusion _ W)).obj
          (((P.holPush (linePairMap ρ N a)).obj A)⟦-(2 * (jetsDimension k H (2 * a)) + 1 : ℤ)⟧)) ∨
        ∃ (T₁ V₁ : SmoothVariety k) (ι : T₁ ⟶ restrictOpen _ W) (f : T₁ ⟶ V₁)
          (K₁ : Hol.{w} V₁), IsClosedImmersion (toSchemeHom ι) ∧
          IsPullback (toSchemeHom f)
            (toSchemeHom (ι ≫ openInclusion _ W ≫ prodVarietySnd _ _))
            (toSchemeHom (toPoint V₁)) (toSchemeHom (toPoint (parameterVariety k k[X]))) ∧
          Nonempty ((P.holPull (openInclusion _ W)).obj
              (((P.holPush (linePairMap ρ N a)).obj A)⟦-(2 * (jetsDimension k H (2 * a)) + 1 : ℤ)⟧)
            ≅
            (P.holPush ι).obj ((P.holPull f).obj K₁))))

include I hG hS hN₁ eX hX hA hα hoff hcover hjet eA hE hprof hloc in
/-- **The module of a given lowest part of the family of pairs**: its direct image to the windows
is a holonomic module with no submodule or quotient at the origin. -/
theorem exists_swap_module_of_lowest
    {L₂ G : Hol.{w} (prodVariety (ambientPair ρ (N + a) (N + a)) (parameterVariety k k[X]))}
    {bK : L₂ ⟶ linePairs ρ N a (P := P) (A := A)} {cK : linePairs ρ N a (P := P) (A := A) ⟶ G}
    {dK : G ⟶ L₂⟦(1 : ℤ)⟧} (hd : Triangle.mk bK cK dK ∈ distTriang _) (hLle : L₂.obj.IsLE 0)
    (hG' : G.obj.IsGE 1) :
    ∃ (L : SheafOfModules.{u} (differentialOperatorSheaf
        (prodVariety (ambientVariety ρ (N + a)) (parameterVariety k k[X])).obj))
      (N₀ : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient (N + a) k))),
      Nonempty (((P.holPush (prodVarietyMap (pairSnd ρ (N + a) (N + a)) _)).obj L₂).obj ≅
        (singleFunctor _ 0).obj L) ∧
      IsHolonomicDModule L ∧ IsHolonomicDModule N₀ ∧
      (∀ (Q : SheafOfModules.{u} (differentialOperatorSheaf _)) (f : Q ⟶ L), Mono f →
        isQuasicoherentDModule (prodVariety (ambientVariety ρ (N + a))
          (parameterVariety k k[X])).obj Q →
        IsZero (Q.over (puncture (ambientVariety ρ (N + a)) (X : k[X]))) → IsZero Q) ∧
      (∀ (Q : SheafOfModules.{u} (differentialOperatorSheaf _)) (p : L ⟶ Q), Epi p →
        isQuasicoherentDModule (prodVariety (ambientVariety ρ (N + a))
          (parameterVariety k k[X])).obj Q →
        IsZero (Q.over (puncture (ambientVariety ρ (N + a)) (X : k[X]))) → IsZero Q) ∧
      Nonempty ((shriekPullback (originSlice (ambientVariety ρ (N + a))).hom).obj
        ((singleFunctor _ 0).obj L) ≅ (singleFunctor _ (1 : ℤ)).obj N₀) ∧
      Nonempty (((P.holPush (pairSnd ρ (N + a) (N + a))).obj
          (pushHomology (P := P) (graphPairMap ρ N a) E
            (-(jetsDimension k H (2 * a) : ℤ)))).obj ≅ (singleFunctor _ 0).obj N₀) ∧
      haveI : IsOpenImmersion (familyChange (IsScalarTower.toAlgHom k k[X] R')
          (ambientVariety ρ (N + a))).hom.left :=
        isOpenImmersion_parameterChange_away (R' := R') (X : k[X]) _
      Nonempty ((restrictDModules
          (familyChange (IsScalarTower.toAlgHom k k[X] R') (ambientVariety ρ (N + a))).hom).obj L ≅
        (pushforwardDModule (familySumAmbient ρ
            (slotRootSplit ρ N a (N + a) (IsScalarTower.toAlgHom k k[X] R' X) r q)
            fun j => (exists_inverse_slotRootSplit ρ hs hq rfl j).imp fun _ e => e.1)).obj
          ((modulePullback (prod.fst : (ρ.latticeAmbient N k ⨯ ρ.latticeAmbient a k) ⨯
            baseOver k R' ⟶ _)).obj N₁)) := by
  let i' := originSlice (ambientPair ρ (N + a) (N + a))
  let i := originSlice (ambientVariety ρ (N + a))
  let π : prodVariety (ambientPair ρ (N + a) (N + a)) (parameterVariety k k[X]) ⟶
      prodVariety (ambientVariety ρ (N + a)) (parameterVariety k k[X]) :=
    prodVarietyMap (pairSnd ρ (N + a) (N + a)) (parameterVariety k k[X])
  have : SmoothOfRelativeDimension 1 (toSchemeHom (toPoint (parameterVariety k k[X]))) :=
    smoothOfRelativeDimension_line k
  obtain ⟨e₀⟩ := nonempty_pull_originSlice_linePairs_iso ρ N a I E eA
  have hK := isGE_linePairs ρ N a I hG hs hq hN₁ eX hX α hA hα hoff hcover hjet E eA hE
  obtain ⟨e₁⟩ := nonempty_pull_push_lowest_linePairs_iso ρ N a I hG hs hq hN₁ eX hX α hA hα hoff
    hcover hjet hd hLle hG'
  obtain ⟨eK₁⟩ := nonempty_shift_shift_single_iso eX (-(2 * (jetsDimension k H (2 * a)) + 1 : ℤ))
    (2 * (jetsDimension k H (2 * a)) : ℤ) (-((1 : ℕ) : ℤ)) (by omega)
  have : IsOpenImmersion (toSchemeHom
      (familyChange (IsScalarTower.toAlgHom k k[X] R') (ambientVariety ρ (N + a)))) :=
    isOpenImmersion_parameterChange_away (R' := R') (X : k[X]) _
  have := isAffineHom_puncture (ambientVariety ρ (N + a)) (X : k[X])
  have : IsClosedImmersion (toSchemeHom i) :=
    isClosedImmersion_slice (originSlice_fst _) (originSlice_snd _)
  have : IsProper (toSchemeHom π) :=
    MorphismProperty.of_isPullback (P := @IsProper)
      (isPullback_prodVarietyFst (ambientPair ρ (N + a) (N + a)) (ambientVariety ρ (N + a))
        (parameterVariety k k[X]) (pairSnd ρ (N + a) (N + a)))
      inferInstance
  have : IsClosedImmersion (toSchemeHom (coprimeSumMap ρ N a hs hq)) :=
    isClosedImmersion_familySumAmbient ρ
      (slotRootSplit ρ N a (N + a) (IsScalarTower.toAlgHom k k[X] R' X) r q)
      fun j => (exists_inverse_slotRootSplit ρ hs hq rfl j).imp fun _ e => e.1
  have := smoothOfRelativeDimension_fst_away (R' := R')
    (prodVariety (ambientVariety ρ N) (ambientVariety ρ a))
  have hbase :=
    isPullback_slice (originSlice_fst (ambientPair ρ (N + a) (N + a))) (originSlice_snd _)
  have hloc' := fun x : point ⟶ ambientPair ρ (N + a) (N + a) => hloc (x ≫ i')
  obtain ⟨L, N₀, hLh, hN₀, eL, hsub, hquot, h₁, h₂, h₃⟩ :=
    exists_minimal_module_of_family B ρ hG hS π (prodVarietySnd _ (parameterVariety k k[X])) i
      (mem_puncture_or_mem_range _ _ (ker_lineOrigin k) rfl (originSlice_fst _) (originSlice_snd _))
      (notMem_puncture _ _ (ker_lineOrigin k) rfl (originSlice_snd _)) i'
      (isPullback_slice_map (originSlice_fst _) (originSlice_snd _) (originSlice_fst _)
        (originSlice_snd _) (pairSnd ρ (N + a) (N + a)))
      (toPoint _) lineOriginPoint hbase hK hd hLle hG' hloc' (graphPairMap ρ N a) E hprof _ e₀
      (familyChange (IsScalarTower.toAlgHom k k[X] R') (ambientVariety ρ (N + a)))
      (haveI := isOpenImmersion_parameterChange_away (R' := R') (X : k[X])
        (ambientVariety ρ (N + a)).obj
       opensRange_parameterChange_away (R' := R') (X : k[X]) (ambientVariety ρ (N + a)).obj)
      (coprimeSumMap ρ N a hs hq)
      (prodVarietyFst (prodVariety (ambientVariety ρ N) (ambientVariety ρ a)) _) 1 eK₁ e₁
  rw [show -((jetsDimension k H (2 * a)) : ℤ) - 1 + 1 = -((jetsDimension k H (2 * a)) : ℤ) by
    omega] at h₁
  exact ⟨L, N₀, eL, hLh, hN₀, hsub, hquot, h₂, h₁, h₃⟩

include I hG hS hN₁ eX hX hA hα hoff hcover hjet eA hE hprof hloc in
/-- **The module of the family of pairs over the line.** -/
theorem exists_swap_module :
    ∃ (L : SheafOfModules.{u} (differentialOperatorSheaf
        (prodVariety (ambientVariety ρ (N + a)) (parameterVariety k k[X])).obj))
      (N₀ : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient (N + a) k))),
      IsHolonomicDModule L ∧ IsHolonomicDModule N₀ ∧
      (∀ (Q : SheafOfModules.{u} (differentialOperatorSheaf _)) (f : Q ⟶ L), Mono f →
        isQuasicoherentDModule (prodVariety (ambientVariety ρ (N + a))
          (parameterVariety k k[X])).obj Q →
        IsZero (Q.over (puncture (ambientVariety ρ (N + a)) (X : k[X]))) → IsZero Q) ∧
      (∀ (Q : SheafOfModules.{u} (differentialOperatorSheaf _)) (p : L ⟶ Q), Epi p →
        isQuasicoherentDModule (prodVariety (ambientVariety ρ (N + a))
          (parameterVariety k k[X])).obj Q →
        IsZero (Q.over (puncture (ambientVariety ρ (N + a)) (X : k[X]))) → IsZero Q) ∧
      Nonempty ((shriekPullback (originSlice (ambientVariety ρ (N + a))).hom).obj
        ((singleFunctor _ 0).obj L) ≅ (singleFunctor _ (1 : ℤ)).obj N₀) ∧
      Nonempty (((P.holPush (pairSnd ρ (N + a) (N + a))).obj
          (pushHomology (P := P) (graphPairMap ρ N a) E
            (-(jetsDimension k H (2 * a) : ℤ)))).obj ≅ (singleFunctor _ 0).obj N₀) ∧
      haveI : IsOpenImmersion (familyChange (IsScalarTower.toAlgHom k k[X] R')
          (ambientVariety ρ (N + a))).hom.left :=
        isOpenImmersion_parameterChange_away (R' := R') (X : k[X]) _
      Nonempty ((restrictDModules
          (familyChange (IsScalarTower.toAlgHom k k[X] R') (ambientVariety ρ (N + a))).hom).obj L ≅
        (pushforwardDModule (familySumAmbient ρ
            (slotRootSplit ρ N a (N + a) (IsScalarTower.toAlgHom k k[X] R' X) r q)
            fun j => (exists_inverse_slotRootSplit ρ hs hq rfl j).imp fun _ e => e.1)).obj
          ((modulePullback (prod.fst : (ρ.latticeAmbient N k ⨯ ρ.latticeAmbient a k) ⨯
            baseOver k R' ⟶ _)).obj N₁)) := by
  obtain ⟨hL, G, bK, cK, hd, hG'⟩ := exists_lowestTruncation_triangle _ 0
    (isGE_linePairs ρ N a I hG hs hq hN₁ eX hX α hA hα hoff hcover hjet E eA hE)
  obtain ⟨L, N₀, -, h⟩ := exists_swap_module_of_lowest ρ N a I B hG hS hs hq hN₁ eX hX α hA hα
    hoff hcover hjet E eA hE hprof hloc (L₂ := ⟨_, hL⟩) hd
    (TStructure.t.isLE_truncLE_obj (linePairs ρ N a (P := P) (A := A)).obj 0 0 le_rfl) hG'
  exact ⟨L, N₀, h⟩

end LanglandsSatake

end
