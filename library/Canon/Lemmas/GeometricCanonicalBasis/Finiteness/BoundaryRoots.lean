import Canon.Lemmas.GeometricCanonicalBasis.Comparison.AdicUnits
import Canon.Lemmas.GeometricCanonicalBasis.Comparison.AlgebraComplex
import Canon.Lemmas.GeometricCanonicalBasis.Comparison.SpecFunctions
import Canon.Lemmas.GeometricCanonicalBasis.Finiteness.BoundaryResolution
import Canon.Lemmas.GeometricCanonicalBasis.Finiteness.VanishingFunctions
import Canon.Lemmas.StatementNotions.EtaleCohomology.LocalEquiv

/-!
# Functions that vanish over a closed subscheme

Let `R → R'` be a surjective homomorphism of rings over a field that contains the `N`-th roots of
unity, and let `J` be a flasque resolution of the functor of units. The locally constant functions
on the spectrum of an `R`-algebra `D` with values in the `N`-th roots of unity are the `N`-th roots
of unity of `D`, and the functions that vanish over the spectrum of `R'` are those that are `1` in
`D ⊗ R'`. So the mapping cones of `J[N](D) → J[N](D ⊗ R')` are a resolution of the sheaf of these
functions on the pro-étale site of the spectrum of `R`.

## Main definitions

* `boundaryComplex`: the mapping cones.
* `boundaryRoots`: the `N`-th roots of unity of `D` that are `1` in `D ⊗ R'`.
* `rootFunction`: the functions that belong to these roots of unity.

## Main results

* `bijective_rootFunction_app`: over affine objects these are all functions that vanish over the
  spectrum of `R'`.
* `exists_isClassMapAt_boundaryComplex`: the cohomology of the sheaf of these functions.
-/

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry MonoidalCategory TensorProduct StatementNotions
  StatementNotions.EtaleCohomology

noncomputable section

namespace ComparisonTheorems.GeometricCanonicalBasis

section Values

variable {k A B M : Type*} [Field k] {N : ℕ} [NeZero N] (hk : (primitiveRoots N k).Nonempty)
  [CommRing A] [CommRing B] (ι : k →+* A) [AddCommGroup M] (l : Additive (rootsOfUnity N k) ≃+ M)

/-- The locally constant function on the spectrum that belongs to a root of unity. -/
def rootValues : (nsmulAddMonoidHom (α := Additive Aˣ) N).ker →+
    LocallyConstant (PrimeSpectrum A) M where
  toFun u := (WebsterWilliamson.rootsOfUnity.toFunction hk ι (.ofMul ⟨u.1.toMul, u.2⟩)).map l
  map_zero' := LocallyConstant.ext fun P ↦ (congr_arg l (congr_arg (fun f ↦ f P)
    (map_zero (WebsterWilliamson.rootsOfUnity.toFunction hk ι)))).trans (map_zero l)
  map_add' u v := LocallyConstant.ext fun P ↦ (congr_arg l (congr_arg (fun f ↦ f P)
    (map_add (WebsterWilliamson.rootsOfUnity.toFunction hk ι)
      (.ofMul ⟨u.1.toMul, u.2⟩) (.ofMul ⟨v.1.toMul, v.2⟩)))).trans (map_add l _ _)

/-- Homomorphisms of rings and the functions that belong to roots of unity. -/
theorem rootValues_map (f : A →+* B) {ι' : k →+* B} (hι : f.comp ι = ι') {u : Additive Aˣ}
    (hu : N • u = 0) (hu' : N • unitsMap f u = 0) (P : PrimeSpectrum B) :
    rootValues hk ι' l ⟨unitsMap f u, hu'⟩ P = rootValues hk ι l ⟨u, hu⟩ (P.comap f) := by
  subst hι
  refine congr_arg l ((WebsterWilliamson.rootsOfUnity.toFunction_apply_eq_iff _ _).2 ?_)
  exact (map_sub f _ _) ▸ (WebsterWilliamson.rootsOfUnity.toFunction_apply_eq_iff hk ι
    (P := P.comap f) (u := .ofMul ⟨u.toMul, hu⟩)).1 rfl

/-- The function that belongs to a root of unity vanishes where the root of unity is `1`. -/
theorem rootValues_comap_eq_zero (f : A →+* B) {u : Additive Aˣ} (hu : N • u = 0)
    (h : unitsMap f u = 0) (P : PrimeSpectrum B) :
    rootValues hk ι l ⟨u, hu⟩ (P.comap f) = 0 := by
  have h' : N • unitsMap f u = 0 := by rw [h, smul_zero]
  have h₀ : (⟨unitsMap f u, h'⟩ : (nsmulAddMonoidHom (α := Additive Bˣ) N).ker) = 0 := Subtype.ext h
  rw [← rootValues_map hk ι l f rfl hu h', h₀, map_zero, LocallyConstant.zero_apply]

/-- The roots of unity are the locally constant functions. -/
theorem bijective_rootValues : Function.Bijective (rootValues hk ι l) := by
  have h := WebsterWilliamson.rootsOfUnity.bijective_toFunction hk ι
  refine ⟨fun u v huv ↦ ?_, fun f ↦ ?_⟩
  · have := h.1 (a₁ := .ofMul ⟨u.1.toMul, u.2⟩) (a₂ := .ofMul ⟨v.1.toMul, v.2⟩)
      (LocallyConstant.ext fun P ↦ l.injective (congr_arg (fun f ↦ f P) huv))
    exact Subtype.ext
      (congr_arg (fun w : Additive (rootsOfUnity N A) ↦ Additive.ofMul w.toMul.1) this)
  · obtain ⟨u, hu⟩ := h.2 (f.map l.symm)
    refine ⟨⟨.ofMul u.toMul.1, u.toMul.2⟩, LocallyConstant.ext fun P ↦ ?_⟩
    exact (congr_arg l (congr_arg (fun f ↦ f P) hu)).trans (l.apply_symm_apply _)

end Values

section Boundary

variable {R D R' : Type*} [CommRing R] [CommRing D] [CommRing R'] [Algebra R D] [Algebra R R']

/-- The points of `D` over a closed subscheme are the points of the base change. -/
theorem exists_comap_includeLeft_eq (h : Function.Surjective (algebraMap R R'))
    {P : PrimeSpectrum D} (hP : P.comap (algebraMap R D) ∈
      Set.range (PrimeSpectrum.comap (algebraMap R R'))) :
    ∃ Q : PrimeSpectrum (D ⊗[R] R'), Q.comap (Algebra.TensorProduct.includeLeftRingHom) = P := by
  obtain ⟨q, hq⟩ := hP
  have hker : RingHom.ker (Algebra.ofId R R') ≤ RingHom.ker (Algebra.ofId R (D ⧸ P.asIdeal)) := by
    intro r hr
    have h₁ : r ∈ (P.comap (algebraMap R D)).asIdeal := by
      rw [← hq]
      exact (congr_arg (· ∈ q.asIdeal) hr).mpr (zero_mem _)
    exact Ideal.Quotient.eq_zero_iff_mem.2 h₁
  let g : R' →ₐ[R] D ⧸ P.asIdeal := AlgHom.liftOfSurjective (Algebra.ofId R R') h _ hker
  let f : D ⊗[R] R' →ₐ[R] D ⧸ P.asIdeal :=
    Algebra.TensorProduct.lift (Ideal.Quotient.mkₐ R P.asIdeal) g fun _ _ ↦ .all _ _
  refine ⟨⟨RingHom.ker f, RingHom.ker_isPrime _⟩, PrimeSpectrum.ext (Ideal.ext fun d ↦ ?_)⟩
  change f (d ⊗ₜ 1) = 0 ↔ _
  simp [f, Ideal.Quotient.eq_zero_iff_mem]

end Boundary

section Functor

variable {V : Type u} [CommRing V] (J : UnitsResolution.{u, u} V) (N : ℕ) (R : Type u) [CommRing R]
  [Algebra V R] (R' : CommAlgCat.{u} R)

/-- The mapping cones of the maps `J[N](D) → J[N](D ⊗ R')` for `R`-algebras `D`. -/
abbrev boundaryComplex : FunctorComplex.{u} (CommAlgCat.{u} R) :=
  ((J.torsionComplex N).restrictScalars R).cone (FunctorComplex.toTensorRight R')

variable {R}

/-- The `N`-th roots of unity of `D` that are `1` in `D ⊗ R'`. -/
def boundaryRoots (D : CommAlgCat.{u} R) : AddSubgroup (Additive Dˣ) :=
  (nsmulAddMonoidHom N).ker ⊓ (unitsMap ((FunctorComplex.toTensorRight R').app D).hom.toRingHom).ker

variable {N R'}

/-- The element of the resolution that a root of unity gives. -/
def rootElement {D : CommAlgCat.{u} R} (u : boundaryRoots N R' D) :
    (boundaryComplex J N R R').obj (-1) D :=
  let ε := J.ε ((restrictScalars V R).obj D)
  ((⟨ε u.1, (map_nsmul ε N u.1).symm.trans ((congr_arg ε u.2.1).trans (map_zero ε))⟩ :
    (J.torsionComplex N).obj 0 _), PUnit.unit)

/-- The element is a cocycle. -/
theorem d_rootElement {D : CommAlgCat.{u} R} (u : boundaryRoots N R' D) :
    (boundaryComplex J N R R').d (-1) D (rootElement J u) = 0 := by
  refine Prod.ext (Subtype.ext
    ((J.d_eq_zero_iff (R := (restrictScalars V R).obj D) _).2 ⟨_, rfl⟩)) ?_
  refine (sub_eq_self.2 (map_zero ((J.torsionComplex N).d (-1) _))).trans (Subtype.ext ?_)
  refine (J.map_ε
    ((restrictScalars V R).map ((FunctorComplex.toTensorRight R').app D)).hom _).trans ?_
  let ε := J.ε ((restrictScalars V R).obj (D ⊗ R'))
  exact (congr_arg ε u.2.2).trans (map_zero ε)

variable (N R') in
/-- The functor of the `N`-th roots of unity of `D` that are `1` in `D ⊗ R'`. -/
def boundaryRootsFunctor : CommAlgCat.{u} R ⥤ AddCommGrpCat.{u} where
  obj D := .of (boundaryRoots N R' D)
  map {D D'} f := AddCommGrpCat.ofHom (((unitsMap f.hom.toRingHom).comp
    (boundaryRoots N R' D).subtype).codRestrict _ fun u ↦
      ⟨(map_nsmul (unitsMap f.hom.toRingHom) N u.1).symm.trans
        ((congr_arg (unitsMap f.hom.toRingHom) u.2.1).trans (map_zero _)), by
        refine Eq.trans ?_ ((congr_arg (unitsMap ((tensorRight R').map f).hom.toRingHom)
          u.2.2).trans (map_zero _))
        exact Additive.toMul.injective (Units.ext (ConcreteCategory.congr_hom
          ((FunctorComplex.toTensorRight R').naturality f) (u.1.toMul : D)))⟩)
  map_id D := AddCommGrpCat.hom_ext <| AddMonoidHom.ext fun u ↦ rfl
  map_comp f g := AddCommGrpCat.hom_ext <| AddMonoidHom.ext fun u ↦ rfl

/-- The roots of unity are the cocycles. -/
def rootCocycle : boundaryRootsFunctor N R' ⟶ cocycles (boundaryComplex J N R R') (-1) where
  app D := AddCommGrpCat.ofHom
    { toFun u := ⟨rootElement J u, d_rootElement J u⟩
      map_zero' := Subtype.ext (Prod.ext
        (Subtype.ext (map_zero (J.ε ((restrictScalars V R).obj D)))) rfl)
      map_add' u v := Subtype.ext (Prod.ext
        (Subtype.ext (map_add (J.ε ((restrictScalars V R).obj D)) u.1 v.1)) rfl) }
  naturality _ _ f := AddCommGrpCat.hom_ext <| AddMonoidHom.ext fun _ ↦ Subtype.ext <| Prod.ext
    (Subtype.ext (J.map_ε ((restrictScalars V R).map f).hom _).symm) rfl

/-- Every cocycle in the lowest degree comes from a root of unity. -/
instance : IsIso (rootCocycle J (N := N) (R' := R')) := by
  have (D : CommAlgCat.{u} R) : IsIso ((rootCocycle J (N := N) (R' := R')).app D) := by
    refine (ConcreteCategory.isIso_iff_bijective _).2 ⟨fun u v h ↦ Subtype.ext ?_, fun z ↦ ?_⟩
    · exact J.ε_injective ((restrictScalars V R).obj D)
        (congr_arg (fun z ↦ z.1.1.1) h)
    · obtain ⟨⟨⟨x, hx⟩, y⟩, h⟩ := z
      have h₁ : J.d 0 ((restrictScalars V R).obj D) x = 0 :=
        congr_arg Subtype.val (congr_arg Prod.fst h)
      obtain ⟨a, rfl⟩ := (J.d_eq_zero_iff (show J.obj 0 ((restrictScalars V R).obj D) from x)).1 h₁
      have h₂ := (sub_eq_self.2 (map_zero ((J.torsionComplex N).d (-1) _))).symm.trans
        (congr_arg Prod.snd h)
      refine ⟨⟨a, ?_, ?_⟩, rfl⟩
      · refine J.ε_injective ((restrictScalars V R).obj D) ?_
        exact (map_nsmul _ _ _).trans (hx.trans (map_zero _).symm)
      · refine J.ε_injective ((restrictScalars V R).obj (D ⊗ R')) ?_
        refine (J.map_ε ((restrictScalars V R).map
          ((FunctorComplex.toTensorRight R').app D)).hom _).symm.trans ?_
        exact (congr_arg Subtype.val h₂).trans (map_zero _).symm
  exact NatIso.isIso_of_isIso_app _

end Functor

section Site

variable {R : Type u} [CommRing R]

variable {k : Type*} [Field k] {N : ℕ} [NeZero N] (hk : (primitiveRoots N k).Nonempty)
  (κ : k →+* R) {M : Type} [AddCommGroup M] (l : Additive (rootsOfUnity N k) ≃+ M)
  {R' : CommAlgCat.{u} R} (hR' : Function.Surjective (algebraMap R R'))

include hR' in
/-- The function that belongs to a root of unity that is `1` in `D ⊗ R'` vanishes over the spectrum
of `R'`. -/
theorem rootValues_eq_zero {D : CommAlgCat.{u} R} (u : boundaryRoots N R' D) {P : PrimeSpectrum D}
    (hP : P.comap (algebraMap R D) ∈ Set.range (PrimeSpectrum.comap (algebraMap R R'))) :
    rootValues hk ((algebraMap R D).comp κ) l ⟨u.1, u.2.1⟩ P = 0 := by
  obtain ⟨Q, rfl⟩ := exists_comap_includeLeft_eq hR' hP
  exact rootValues_comap_eq_zero hk _ l _ u.2.1 u.2.2 Q

variable [TopologicalSpace M] [IsTopologicalAddGroup M]

/-- The functions that belong to the roots of unity that are `1` over the spectrum of `R'`. -/
def rootFunction : specFunctions R ⋙ boundaryRootsFunctor N R' ⋙
    AddCommGrpCat.uliftFunctor.{u + 1, u} ⟶ (vanishingSheaf (X := Spec (.of R))
      (Set.range (PrimeSpectrum.comap (algebraMap R R'))) M).obj where
  app U := AddCommGrpCat.ofHom
    { toFun u := ULift.up ⟨ContinuousMap.comp
        ⟨rootValues hk ((algebraMap R ((specFunctions R).obj U)).comp κ) l ⟨u.down.1, u.down.2.1⟩,
          (rootValues hk _ l _).continuous⟩ U.unop.left.toSpecΓ.base.hom, fun x hx ↦
            rootValues_eq_zero hk κ l hR' u.down
              ((congr_arg (· ∈ _) (comap_algebraMap_toSpecΓ U.unop x)).mpr hx)⟩
      map_zero' := ULift.down_injective <| Subtype.ext <| ContinuousMap.ext fun x ↦
        congr_arg (fun f ↦ f (U.unop.left.toSpecΓ x)) (map_zero (rootValues hk _ l))
      map_add' u v := ULift.down_injective <| Subtype.ext <| ContinuousMap.ext fun x ↦
        congr_arg (fun f ↦ f (U.unop.left.toSpecΓ x)) (map_add (rootValues hk _ l)
          ⟨u.down.1, u.down.2.1⟩ ⟨v.down.1, v.down.2.1⟩) }
  naturality U U' f := by
    ext u
    refine ULift.down_injective <| Subtype.ext <| ContinuousMap.ext fun x ↦ ?_
    refine (rootValues_map hk ((algebraMap R ((specFunctions R).obj U)).comp κ) l
      ((specFunctions R).map f).hom.toRingHom
      (RingHom.ext fun r ↦ ((specFunctions R).map f).hom.commutes (κ r)) u.down.2.1 _ _).trans ?_
    exact congr_arg (rootValues hk ((algebraMap R ((specFunctions R).obj U)).comp κ) l
      ⟨u.down.1, u.down.2.1⟩) (congr_arg (fun g : U'.unop.left ⟶ Spec Γ(U.unop.left, ⊤) ↦ g x)
        (Scheme.toSpecΓ_naturality f.unop.left).symm)

/-- Over affine objects these are all functions that vanish over the spectrum of `R'`. -/
theorem bijective_rootFunction_app [DiscreteTopology M] {U : (Spec (.of R)).ProEt}
    (hU : IsAffine U.left) : Function.Bijective ((rootFunction hk κ l hR').app (op U)) := by
  let D := (specFunctions R).obj (op U)
  let ι := (algebraMap R D).comp κ
  have hs (P : PrimeSpectrum D) : U.left.toSpecΓ (U.left.isoSpec.inv P) = P :=
    congr_arg (fun g : Spec Γ(U.left, ⊤) ⟶ Spec Γ(U.left, ⊤) ↦ g P) U.left.isoSpec.inv_hom_id
  refine ⟨fun u v h ↦ ULift.down_injective (Subtype.ext ?_), fun f ↦ ?_⟩
  · have h₁ : (⟨u.down.1, u.down.2.1⟩ : (nsmulAddMonoidHom (α := Additive Dˣ) N).ker) =
        ⟨v.down.1, v.down.2.1⟩ := (bijective_rootValues hk ι l).1 (LocallyConstant.ext fun P ↦ by
      rw [← hs P]
      exact congr_arg (fun f ↦ f.down.1 (U.left.isoSpec.inv P)) h)
    exact congr_arg (fun w : (nsmulAddMonoidHom (α := Additive Dˣ) N).ker ↦ w.1) h₁
  · let f' : C(U.left, M) := f.down.1
    obtain ⟨u, hu⟩ := (bijective_rootValues hk ι l).2 ⟨fun P ↦ f' (U.left.isoSpec.inv P),
      IsLocallyConstant.iff_continuous _ |>.2 (f'.continuous.comp U.left.isoSpec.inv.continuous)⟩
    let α := ((FunctorComplex.toTensorRight R').app D).hom.toRingHom
    have h₀ : N • unitsMap α u.1 = 0 :=
      (map_nsmul (unitsMap α) N u.1).symm.trans ((congr_arg (unitsMap α) u.2).trans (map_zero _))
    have h₁ : (⟨unitsMap α u.1, h₀⟩ :
        (nsmulAddMonoidHom (α := Additive (D ⊗[R] R')ˣ) N).ker) = 0 := by
      refine (bijective_rootValues hk (α.comp ι) l).1 (LocallyConstant.ext fun Q ↦ ?_)
      refine (rootValues_map hk ι l α rfl u.2 h₀ Q).trans
        (Eq.trans ?_ (congr_arg (fun f ↦ f Q) (map_zero (rootValues hk (α.comp ι) l))).symm)
      refine (congr_arg (fun f ↦ f (Q.comap α)) hu).trans (f.down.2 _ ?_)
      refine (congr_arg (· ∈ _) ((comap_algebraMap_toSpecΓ U _).symm.trans
        (congr_arg (PrimeSpectrum.comap (algebraMap R D)) (hs (Q.comap α))))).mpr
          ⟨Q.comap Algebra.TensorProduct.includeRight.toRingHom, PrimeSpectrum.ext <|
            Ideal.ext fun r ↦ iff_of_eq <| congr_arg (· ∈ Q.asIdeal) <|
              (Algebra.TensorProduct.includeRight.commutes r).trans
                (((FunctorComplex.toTensorRight R').app D).hom.commutes r).symm⟩
    refine ⟨ULift.up ⟨u.1, u.2, Subtype.ext_iff.1 h₁⟩, ULift.down_injective <| Subtype.ext <|
      ContinuousMap.ext fun x ↦ ?_⟩
    refine (congr_arg (fun f ↦ f (U.left.toSpecΓ x)) hu).trans (congr_arg f' ?_)
    exact congr_arg (fun g : U.left ⟶ U.left ↦ g x) U.left.isoSpec.hom_inv_id

end Site

section Cohomology

open DerivedCategory

attribute [local instance] HasDerivedCategory.standard

variable {V : Type u} [CommRing V] (J : UnitsResolution.{u, u} V) {N : ℕ} {R : Type u} [CommRing R]
  [Algebra V R] {R' : CommAlgCat.{u} R}

/-- The mapping cones vanish below the degree `-1`. -/
theorem isZero_boundaryComplex {n : ℤ} (hn : n < -1) : IsZero ((boundaryComplex J N R R').X n) :=
  Functor.isZero _ fun D ↦
    have : Subsingleton ((boundaryComplex J N R R').obj n D) := subsingleton_of_forall_eq 0 fun x ↦
      Prod.ext (FlasqueComplex.torsionComplex_eq_zero (by omega) _ x.1)
        (FlasqueComplex.torsionComplex_eq_zero (by omega) _ x.2)
    AddCommGrpCat.isZero_of_subsingleton _

variable [NeZero N] {k : Type*} [Field k] (hk : (primitiveRoots N k).Nonempty) (κ : k →+* R)
  {M : Type} [AddCommGroup M] [TopologicalSpace M] [IsTopologicalAddGroup M] [DiscreteTopology M]
  (l : Additive (rootsOfUnity N k) ≃+ M)
  (hR' : Function.Surjective (algebraMap R R'))

include hk κ l hR' in
/-- The sheaf of the cocycles in the lowest degree. -/
theorem nonempty_iso_vanishingSheaf :
    Nonempty ((algebraSheaf (specFunctions R)).obj (cocycles (boundaryComplex J N R R') (-1) ⋙
      AddCommGrpCat.uliftFunctor.{u + 1, u}) ≅
        vanishingSheaf (Set.range (PrimeSpectrum.comap (algebraMap R R'))) M) :=
  have h := isIso_sheafifyLift (φ := rootFunction hk κ l hR') fun _ ↦
    bijective_rootFunction_app hk κ l hR'
  ⟨(algebraSheaf (specFunctions R)).mapIso (Functor.isoWhiskerRight
    (asIso (rootCocycle J (N := N) (R' := R'))) _).symm ≪≫ @asIso _ _ _ _ _ h⟩

include hR' in
/-- The mapping cones are exact above the degree `-1` at the algebras for which étale covers
split. -/
theorem isExactAt_boundaryComplex (hN : IsUnit (N : R)) (D : CommAlgCat.{u} R) [HasEtaleSections D]
    {n : ℤ} (hn : -1 ≤ n) : (boundaryComplex J N R R').IsExactAt n D := by
  refine (FunctorComplex.isExactAt_cone_iff _).2 ?_
  have hs : Function.Surjective (Algebra.TensorProduct.includeLeft : D →ₐ[R] D ⊗[R] R') :=
    Algebra.TensorProduct.includeLeft_surjective R D hR'
  let _ : Algebra D (D ⊗ R' : CommAlgCat.{u} R) := inferInstanceAs (Algebra D (D ⊗[R] R'))
  have : Algebra.IsIntegral D (D ⊗ R' : CommAlgCat.{u} R) := Algebra.isIntegral_of_surjective hs
  have hN' : IsUnit (N : D) := by simpa using hN.map (algebraMap R D)
  have : HasEtaleSections ((restrictScalars V R).obj D) := ‹_›
  have : HasEtaleSections ((restrictScalars V R).obj ((tensorRight R').obj D)) :=
    hasEtaleSections_of_isIntegral (C := D) (D ⊗ R' : CommAlgCat.{u} R)
  exact isEquivAt_torsionComplex J (S := (restrictScalars V R).obj D) (NeZero.ne N) hN'
    (g := (restrictScalars V R).map ((FunctorComplex.toTensorRight R').app D)) hs hn

include hk κ l hR' in
/-- The cohomology of the functions that vanish over the spectrum of `R'`. -/
theorem exists_isClassMapAt_boundaryComplex (hN : IsUnit (N : R)) {n m : ℤ} (h : 1 + (n + 1) = m) :
    ∃ γ : specFunctions R ⋙ cocycles (boundaryComplex J N R R') (n + 1) ⋙
      AddCommGrpCat.uliftFunctor.{u + 1, u} ⟶ (abelianCohomology (Spec (.of R)) m).obj
        ((Plus.singleFunctor _ 0).obj
          (vanishingSheaf (Set.range (PrimeSpectrum.comap (algebraMap R R'))) M)),
      ∀ U : (Spec (.of R)).ProEt, IsAffine U.left → IsClassMapAt γ (op U) := by
  obtain ⟨e⟩ := nonempty_iso_vanishingSheaf J hk κ l hR'
  obtain ⟨γ, hγ⟩ := exists_isClassMapAt (G := boundaryComplex J N R R') (a := -1)
    (specFunctionsIso R) (FunctorComplex.isFlasque_cone
      (fun n ↦ (J.isFlasque_torsionComplex N n).restrictScalars R) R')
    (fun n ↦ isZero_boundaryComplex J) (fun n hn U hU hU' ↦
      have : HasEtaleSections ((specFunctions R).obj (op U)) := hU'
      isExactAt_boundaryComplex J hR' hN _ hn) h
  exact ⟨γ ≫ (abelianCohomology _ m).map ((Plus.singleFunctor _ 0).map e.hom), fun U hU ↦
    (hγ U hU).comp ((ConcreteCategory.isIso_iff_bijective _).1 inferInstance)⟩

end Cohomology

end ComparisonTheorems.GeometricCanonicalBasis
