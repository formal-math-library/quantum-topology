import Canon.Lemmas.GeometricCanonicalBasis.Fourier.Coordinates
import Canon.Lemmas.GeometricCanonicalBasis.Fourier.Coreflection
import Canon.Lemmas.GeometricCanonicalBasis.Fourier.SupportLine
import Canon.Lemmas.GeometricCanonicalBasis.Fourier.Transform

/-!
# The Fourier transform in one variable

Let `X` be an affine space with a coordinate `x_j` and let `T` be the affine line over `X` with the
coordinate `t`. The Fourier transform in the variable `x_j` takes the inverse image of a complex on
`T` along `(s; x, t) ↦ (y, t + c s x_j)`, where `y` is `x` with the coordinate `s` at the place `j`,
and then the direct image with compact support along `s`. It is invertible, and exact up to a shift,
on the complexes whose direct image with compact support to `X` is zero.

## Main definitions

* `ConstructibleComplex.fourier`: the transform.
* `ConstructibleComplex.zeroIntegral`: the complexes with zero integral along the lines over `X`.

## Main results

* `lowerShriekFourierIso`: the transform of a direct image with compact support.
* `bijective_map_fourier`: the transform is fully faithful.
* `isStoutIn_fourier_iff`: the transform preserves stout complexes.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry TopologicalSpace

noncomputable section

namespace ComparisonTheorems.GeometricCanonicalBasis

attribute [local instance] HasDerivedCategory.standard

/-- The components of a natural transformation and of its compositions with isomorphisms. -/
theorem isIso_app_comp {C D : Type*} [Category* C] [Category* D] {F F' G G' : C ⥤ D}
    (α : F' ≅ F) (β : F ⟶ G) (γ : G ≅ G') (K : C) [IsIso (β.app K)] :
    IsIso ((α.hom ≫ β ≫ γ.hom).app K) := by
  rw [NatTrans.comp_app, NatTrans.comp_app]
  infer_instance

namespace ConstructibleComplex

variable (ℓ : ℕ) [Fact ℓ.Prime] (k : Type u) [Field k] {X Y Z T T' U V X' Y' : Scheme.{u}}

/-- `f^*` depends only on `f`. -/
def pullbackCongr {f g : Y ⟶ X} (h : f = g) : pullback ℓ f ≅ pullback ℓ g :=
  eqToIso (by subst h; rfl)

/-- `f_!` depends only on `f`. -/
def lowerShriekCongr {f g : Y ⟶ X} [IsCompactifiable ℓ k f] [IsCompactifiable ℓ k g]
    (h : f = g) : lowerShriek ℓ k f ≅ lowerShriek ℓ k g :=
  eqToIso (by subst h; rfl)

/-- The restriction of the correspondence `v_! w^*` to a closed subscheme. -/
def restrictClosed (w : V ⟶ T) (v : V ⟶ T') [IsCompactifiable ℓ k v] (i : Z ⟶ V)
    [IsClosedImmersion i] [IsCompactifiable ℓ k i] : pullback ℓ w ⋙ lowerShriek ℓ k v ⟶
      pullback ℓ (i ≫ w) ⋙ lowerShriek ℓ k (i ≫ v) :=
  Functor.whiskerLeft (pullback ℓ w) ((Functor.leftUnitor _).inv ≫
    Functor.whiskerRight (closedUnit ℓ k i) (lowerShriek ℓ k v) ≫ (Functor.associator _ _ _).hom ≫
    Functor.whiskerLeft _ (lowerShriekComp ℓ k i v).hom) ≫ (Functor.associator _ _ _).inv ≫
    Functor.whiskerRight (pullbackComp ℓ i w).hom _

/-- The restriction of `v_! w^* K` to a closed subscheme is an isomorphism if the part of the open
complement is zero. -/
theorem isIso_restrictClosed_app (w : V ⟶ T) (v : V ⟶ T') [IsCompactifiable ℓ k v] (i : Z ⟶ V)
    [IsClosedImmersion i] [IsCompactifiable ℓ k i] (j : U ⟶ V) [IsOpenImmersion j]
    [IsCompactifiable ℓ k (j ≫ v)] (h : IsCompl (Set.range i) (Set.range j))
    {K : ConstructibleComplex ℓ T}
    (hK : IsZero ((pullback ℓ (j ≫ w) ⋙ lowerShriek ℓ k (j ≫ v)).obj K)) :
    IsIso ((restrictClosed ℓ k w v i).app K) := by
  have : IsIso ((lowerShriek ℓ k v).map ((closedUnit ℓ k i).app ((pullback ℓ w).obj K))) :=
    isIso_map_closedUnit h v (hK.of_iso ((Functor.isoWhiskerRight (pullbackComp ℓ j w)
      (lowerShriek ℓ k (j ≫ v))).app K))
  dsimp [restrictClosed]
  infer_instance

/-- If the direct image of `K` with compact support is zero, then so is the direct image after a
base change. -/
theorem isZero_of_isPullback {f : Y ⟶ X} {g : X' ⟶ X} {g' : Y' ⟶ Y} {f' : Y' ⟶ X'}
    (sq : IsPullback g' f' f g) [LocallyOfFiniteType g] [QuasiCompact g] [IsCompactifiable ℓ k f]
    {a : X' ⟶ T} [IsCompactifiable ℓ k a] {b : Y' ⟶ T} [IsCompactifiable ℓ k b] (w : f' ≫ a = b)
    {K : ConstructibleComplex ℓ Y} (hK : IsZero ((lowerShriek ℓ k f).obj K)) :
    IsZero ((pullback ℓ g' ⋙ lowerShriek ℓ k b).obj K) := by
  subst w
  have := IsCompactifiable.of_isPullback (ℓ := ℓ) (k := k) sq
  exact (Functor.map_isZero (pullback ℓ g ⋙ lowerShriek ℓ k a) hK).of_iso
    ((Functor.isoWhiskerLeft (pullback ℓ g') (lowerShriekComp ℓ k f' a)).symm.app K ≪≫
      (Functor.isoWhiskerRight (baseChange ℓ k sq) (lowerShriek ℓ k a)).symm.app K)

variable [IsAlgClosed k] [NeZero (ℓ : k)] {J : Type u} [Finite J] [DecidableEq J] {S : Scheme.{u}}
  [IsOfFiniteType k S] (j : J)

/-- The Fourier transform in the variable `x_j`. -/
def fourier (c : ℤ) : ConstructibleComplex ℓ (AffineLine 𝔸(J; S)) ⥤
    ConstructibleComplex ℓ (AffineLine 𝔸(J; S)) :=
  pullback ℓ (twist j c ≫ AffineLine (AffineLine 𝔸(J; S)) ↘ AffineLine 𝔸(J; S)) ⋙
    lowerShriek ℓ k (AffineLine (AffineLine 𝔸(J; S)) ↘ AffineLine 𝔸(J; S))

/-- The transform keeps the complexes with zero integral along the lines over `X`. -/
theorem isZero_lowerShriek_fourier (c : ℤ) {K : ConstructibleComplex ℓ (AffineLine 𝔸(J; S))}
    (hK : IsZero ((lowerShriek ℓ k (AffineLine 𝔸(J; S) ↘ 𝔸(J; S))).obj K)) :
    IsZero ((lowerShriek ℓ k (AffineLine 𝔸(J; S) ↘ 𝔸(J; S))).obj ((fourier ℓ k j c).obj K)) :=
  (isZero_of_isPullback ℓ k (isPullback_twist j c) (a := AffineLine 𝔸(J; S) ↘ 𝔸(J; S))
    (AffineSpace.map_over _) hK).of_iso ((Functor.isoWhiskerLeft
      (pullback ℓ (twist j c ≫ AffineLine (AffineLine 𝔸(J; S)) ↘ AffineLine 𝔸(J; S)))
      (lowerShriekComp ℓ k (AffineLine (AffineLine 𝔸(J; S)) ↘ AffineLine 𝔸(J; S))
        (AffineLine 𝔸(J; S) ↘ 𝔸(J; S)))).app K)

/-- The composition of two transforms as an integral over a plane. -/
def fourierCompIso (c : ℤ) : pullback ℓ (twist (S := S) j c) ⋙
    lowerShriek ℓ k (AffineLine (AffineLine 𝔸(J; S)) ↘ AffineLine 𝔸(J; S)) ⋙ fourier ℓ k j (-c) ≅
    pullback ℓ (doubleTwist j c) ⋙
      lowerShriek ℓ k (AffineLine (AffineLine (AffineLine 𝔸(J; S))) ↘
        AffineLine (AffineLine 𝔸(J; S)) ≫
          AffineLine (AffineLine 𝔸(J; S)) ↘ AffineLine 𝔸(J; S)) :=
  Functor.isoWhiskerLeft (pullback ℓ (twist (S := S) j c)) ((Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (baseChange ℓ k (AffineSpace.isPullback_map
      (twist j (-c) ≫ AffineLine (AffineLine 𝔸(J; S)) ↘ AffineLine 𝔸(J; S)))) _ ≪≫
    Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ (lowerShriekComp ℓ k
      (AffineLine (AffineLine (AffineLine 𝔸(J; S))) ↘ AffineLine (AffineLine 𝔸(J; S)))
      (AffineLine (AffineLine 𝔸(J; S)) ↘ AffineLine 𝔸(J; S)))) ≪≫
    (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight (pullbackComp ℓ _ (twist j c)) _

/-- The diagonal `s' = x_j`. -/
abbrev coordSection :
    AffineLine (AffineLine 𝔸(J; S)) ⟶ AffineLine (AffineLine (AffineLine 𝔸(J; S))) :=
  affinePoint (𝟙 (AffineLine (AffineLine 𝔸(J; S))))
    ((AffineLine (AffineLine 𝔸(J; S)) ↘ AffineLine 𝔸(J; S) ≫ AffineLine 𝔸(J; S) ↘ 𝔸(J; S)).appTop
      (AffineSpace.coord S j))

omit [Finite J] [DecidableEq J] in
instance : IsClosedImmersion (coordSection (S := S) j) := isClosedImmersion_affinePoint _

/-- The inversion of the Fourier transform. -/
def fourierHom (c : ℤ) : pullback ℓ (twist (S := S) j c) ⋙
    lowerShriek ℓ k (AffineLine (AffineLine 𝔸(J; S)) ↘ AffineLine 𝔸(J; S)) ⋙ fourier ℓ k j (-c) ⟶
      lowerShriek ℓ k (AffineLine (AffineLine 𝔸(J; S)) ↘ AffineLine 𝔸(J; S)) :=
  (fourierCompIso ℓ k j c).hom ≫ restrictClosed ℓ k _ _ (coordSection j) ≫
    (Functor.isoWhiskerRight
      (pullbackCongr ℓ (affinePoint_comp_doubleTwist j c) ≪≫ pullbackId ℓ) _ ≪≫
      Functor.isoWhiskerLeft _ (lowerShriekCongr ℓ k (by
        rw [AffineSpace.homOfVector_over_assoc, Category.id_comp])) ≪≫ Functor.leftUnitor _).hom

/-- The inversion of the transform is an isomorphism for complexes with zero integral along the
lines over `X`. -/
theorem isIso_fourierHom_app {c : ℤ} (hc : IsUnit c)
    {K : ConstructibleComplex ℓ (AffineLine 𝔸(J; S))}
    (hK : IsZero ((lowerShriek ℓ k (AffineLine 𝔸(J; S) ↘ 𝔸(J; S))).obj K))
    {N : ConstructibleComplex ℓ (AffineLine (AffineLine 𝔸(J; S)))}
    (e : N ≅ (pullback ℓ (AffineLine (AffineLine 𝔸(J; S)) ↘ AffineLine 𝔸(J; S))).obj K) :
    IsIso ((fourierHom ℓ k j c).app N) := by
  let p := AffineSpace.map PUnit.{u + 1} (AffineLine (AffineLine 𝔸(J; S)) ↘ AffineLine 𝔸(J; S))
  let U := Scheme.basicOpen _ (coordDiff (S := S) j)
  have : IsIso ((restrictClosed ℓ k (doubleTwist j c)
      (AffineLine (AffineLine (AffineLine 𝔸(J; S))) ↘ AffineLine (AffineLine 𝔸(J; S)) ≫
        AffineLine (AffineLine 𝔸(J; S)) ↘ AffineLine 𝔸(J; S)) (coordSection j)).app N) := by
    refine isIso_restrictClosed_app ℓ k _ _ _ (p ⁻¹ᵁ U).ι ?_ ?_
    · rw [Scheme.Opens.range_ι]
      exact isCompl_range_coordDiff j
    · have e' : (p ∣_ U) ≫ U.ι ≫ AffineLine (AffineLine 𝔸(J; S)) ↘ AffineLine 𝔸(J; S) =
          (p ⁻¹ᵁ U).ι ≫ AffineLine (AffineLine (AffineLine 𝔸(J; S))) ↘
            AffineLine (AffineLine 𝔸(J; S)) ≫
              AffineLine (AffineLine 𝔸(J; S)) ↘ AffineLine 𝔸(J; S) := by
        rw [morphismRestrict_ι_assoc, AffineSpace.map_over]
      let F := lowerShriek ℓ k ((p ⁻¹ᵁ U).ι ≫ AffineLine (AffineLine (AffineLine 𝔸(J; S))) ↘
        AffineLine (AffineLine 𝔸(J; S)) ≫ AffineLine (AffineLine 𝔸(J; S)) ↘ AffineLine 𝔸(J; S))
      exact (isZero_of_isPullback ℓ k (isPullback_doubleTwist j hc)
        (a := U.ι ≫ AffineLine (AffineLine 𝔸(J; S)) ↘ AffineLine 𝔸(J; S)) e' hK).of_iso
          (F.mapIso ((pullback ℓ ((p ⁻¹ᵁ U).ι ≫ doubleTwist j c)).mapIso e ≪≫
            (pullbackComp ℓ ((p ⁻¹ᵁ U).ι ≫ doubleTwist j c)
              (AffineLine (AffineLine 𝔸(J; S)) ↘ AffineLine 𝔸(J; S)) ≪≫
                pullbackCongr ℓ (Category.assoc _ _ _)).app K))
  exact isIso_app_comp _ _ _ _

/-! ### Formulas -/

section

variable (c : ℤ)

/-- The transform of a direct image with compact support. -/
def lowerShriekFourierIso (g : T ⟶ AffineLine 𝔸(J; S)) [IsCompactifiable ℓ k g]
    [IsCompactifiable ℓ k (AffineSpace.map PUnit.{u + 1} g ≫ twist j (-c) ≫
        AffineLine (AffineLine 𝔸(J; S)) ↘ AffineLine 𝔸(J; S))] :
    lowerShriek ℓ k g ⋙ fourier ℓ k j c ≅ pullback ℓ (AffineLine T ↘ T) ⋙ lowerShriek ℓ k
      (AffineSpace.map PUnit.{u + 1} g ≫ twist j (-c) ≫
        AffineLine (AffineLine 𝔸(J; S)) ↘ AffineLine 𝔸(J; S)) :=
  have : IsCompactifiable ℓ k ((AffineSpace.map PUnit.{u + 1} g ≫ twist j (-c)) ≫
      AffineLine (AffineLine 𝔸(J; S)) ↘ AffineLine 𝔸(J; S)) := by rwa [Category.assoc]
  have : IsCompactifiable ℓ k (AffineSpace.map PUnit.{u + 1} g ≫ twist j (-c)) :=
    .of_comp _ (AffineLine (AffineLine 𝔸(J; S)) ↘ AffineLine 𝔸(J; S))
  (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (baseChange ℓ k (isPullback_map_comp_twist j c g)) _ ≪≫
      Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ (lowerShriekComp ℓ k
        (AffineSpace.map PUnit.{u + 1} g ≫ twist j (-c))
          (AffineLine (AffineLine 𝔸(J; S)) ↘ AffineLine 𝔸(J; S)) ≪≫
        lowerShriekCongr ℓ k (Category.assoc _ _ _))

/-- The inverse image along the twist of a complex that comes from `X`. -/
def pullbackTwistIso : pullback ℓ (AffineLine 𝔸(J; S) ↘ 𝔸(J; S)) ⋙
    pullback ℓ (twist j c ≫ AffineLine (AffineLine 𝔸(J; S)) ↘ AffineLine 𝔸(J; S)) ≅
      pullback ℓ (replaceCoord j (AffineLine 𝔸(J; S) ↘ 𝔸(J; S)) (AffineSpace.coord _ PUnit.unit)) ⋙
        pullback ℓ (AffineSpace.map _ (AffineLine 𝔸(J; S) ↘ 𝔸(J; S))) :=
  pullbackComp ℓ _ _ ≪≫ pullbackCongr ℓ (isPullback_twist j c).w ≪≫ (pullbackComp ℓ _ _).symm

/-- The transform of an inverse image from `X`. -/
def pullbackFourierIso : pullback ℓ (AffineLine 𝔸(J; S) ↘ 𝔸(J; S)) ⋙ fourier ℓ k j c ≅
    (pullback ℓ (replaceCoord j (AffineLine 𝔸(J; S) ↘ 𝔸(J; S)) (AffineSpace.coord _ PUnit.unit)) ⋙
      lowerShriek ℓ k (AffineLine 𝔸(J; S) ↘ 𝔸(J; S))) ⋙ pullback ℓ (AffineLine 𝔸(J; S) ↘ 𝔸(J; S)) :=
  (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight (pullbackTwistIso ℓ j c) _ ≪≫
      Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ (baseChange ℓ k
        (AffineSpace.isPullback_map (AffineLine 𝔸(J; S) ↘ 𝔸(J; S)))).symm ≪≫
          (Functor.associator _ _ _).symm

end

/-! ### The inverse transform -/

/-- The inverse images along the twists for `c` and `-c` are inverse to each other. -/
def twistCompIso {c d : ℤ} (h : c + d = 0) :
    pullback ℓ (twist (S := S) j c) ⋙ pullback ℓ (twist j d) ≅ 𝟭 _ :=
  pullbackComp ℓ _ _ ≪≫ pullbackCongr ℓ (by
    obtain rfl : c = -d := by omega
    exact twist_comp_twist j d) ≪≫ pullbackId ℓ

instance (c : ℤ) : (fourier (S := S) ℓ k j c).Linear (PadicAlgCl ℓ) := by
  unfold fourier
  infer_instance

variable [NoetherianSpace 𝔸(J; S)] [NoetherianSpace (AffineLine 𝔸(J; S))]
  [NoetherianSpace (AffineLine (AffineLine 𝔸(J; S)))]

instance (c : ℤ) : (fourier (S := S) ℓ k j c).CommShift ℤ := by
  unfold fourier
  infer_instance

instance (c : ℤ) : (fourier (S := S) ℓ k j c).IsTriangulated := by
  unfold fourier
  infer_instance

/-- The transform in terms of the right adjoint. -/
def fourierIso (c : ℤ) : lineUpper ℓ k (AffineLine 𝔸(J; S)) ⋙ pullback ℓ (twist j c) ⋙
    lowerShriek ℓ k (AffineLine (AffineLine 𝔸(J; S)) ↘ AffineLine 𝔸(J; S)) ≅
      fourier ℓ k j c ⋙ shiftFunctor _ (2 : ℤ) :=
  Functor.isoWhiskerRight (lineIso ℓ k (AffineLine 𝔸(J; S))) _ ≪≫ Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft _ ((pullback ℓ (twist j c) ⋙ lowerShriek ℓ k
      (AffineLine (AffineLine 𝔸(J; S)) ↘ AffineLine 𝔸(J; S))).commShiftIso (2 : ℤ)) ≪≫
    Functor.isoWhiskerRight (pullbackComp ℓ (twist j c)
      (AffineLine (AffineLine 𝔸(J; S)) ↘ AffineLine 𝔸(J; S)))
      (lowerShriek ℓ k (AffineLine (AffineLine 𝔸(J; S)) ↘ AffineLine 𝔸(J; S)) ⋙
        shiftFunctor _ (2 : ℤ))

/-- The transform keeps the complexes that come from `X`. -/
def lineUpperFourierIso (c : ℤ) : lineUpper ℓ k 𝔸(J; S) ⋙ fourier ℓ k j c ≅
    (pullback ℓ (replaceCoord j (AffineLine 𝔸(J; S) ↘ 𝔸(J; S)) (AffineSpace.coord _ PUnit.unit)) ⋙
      lowerShriek ℓ k (AffineLine 𝔸(J; S) ↘ 𝔸(J; S))) ⋙ lineUpper ℓ k 𝔸(J; S) :=
  Functor.isoWhiskerRight (lineIso ℓ k 𝔸(J; S)) _ ≪≫ Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft _ ((fourier ℓ k j c).commShiftIso (2 : ℤ)) ≪≫
    (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight (pullbackFourierIso ℓ k j c) _ ≪≫
    Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ (lineIso ℓ k 𝔸(J; S)).symm

/-! ### Complexes with zero integral -/

/-- The complexes on the affine line over `X` whose direct image with compact support is zero. -/
abbrev zeroIntegral (X : Scheme.{u}) [IsOfFiniteType k X] :
    ObjectProperty (ConstructibleComplex ℓ (AffineLine X)) :=
  (lowerShriek ℓ k (AffineLine X ↘ X)).kernel

/-- The inversion of the transform. -/
theorem exists_fourierHom {c d : ℤ} (h : c + d = 0) (hc : IsUnit c) :
    ∃ a : pullback ℓ (twist (S := S) j c) ⋙
      lowerShriek ℓ k (AffineLine (AffineLine 𝔸(J; S)) ↘ AffineLine 𝔸(J; S)) ⋙ fourier ℓ k j d ⟶
        lowerShriek ℓ k (AffineLine (AffineLine 𝔸(J; S)) ↘ AffineLine 𝔸(J; S)),
      ∀ K, zeroIntegral ℓ k 𝔸(J; S) K →
        IsIso (a.app ((lineUpper ℓ k (AffineLine 𝔸(J; S))).obj K)) := by
  obtain rfl : d = -c := by omega
  refine ⟨fourierHom ℓ k j c, fun K hK ↦ isIso_fourierHom_app ℓ k j hc
    ((zeroIntegral ℓ k 𝔸(J; S)).le_shift (2 : ℤ) _ hK) ?_⟩
  exact (lineIso ℓ k (AffineLine 𝔸(J; S)) ≪≫ ((pullback ℓ _).commShiftIso (2 : ℤ)).symm).app K

/-- The transform is fully faithful on the complexes with zero integral along the lines. -/
theorem bijective_map_fourier {c : ℤ} (hc : IsUnit c)
    {K K' : ConstructibleComplex ℓ (AffineLine 𝔸(J; S))} (hK : zeroIntegral ℓ k 𝔸(J; S) K)
    (hK' : zeroIntegral ℓ k 𝔸(J; S) K') :
    Function.Bijective ((fourier ℓ k j c).map : (K ⟶ K') → _) := by
  obtain ⟨a, ha⟩ := exists_fourierHom ℓ k (S := S) j (add_neg_cancel c) hc
  obtain ⟨a', ha'⟩ := exists_fourierHom ℓ k (S := S) j (neg_add_cancel c) hc.neg
  exact bijective_map_transform (lineAdj ℓ k _) (fourierIso ℓ k j c) a (fourierIso ℓ k j (-c)) a' ha
    ha' (fun _ ↦ isZero_lowerShriek_fourier ℓ k j c) hK hK'

/-- The transform preserves stout complexes up to a shift. -/
theorem isStoutIn_fourier_iff {c : ℤ} (hc : IsUnit c)
    {K : ConstructibleComplex ℓ (AffineLine 𝔸(J; S))} (hK : zeroIntegral ℓ k 𝔸(J; S) K) :
    IsStoutIn (zeroIntegral ℓ k 𝔸(J; S)) (supportLE ℓ _) (((fourier ℓ k j c).obj K)⟦(1 : ℤ)⟧) ↔
      IsStoutIn (zeroIntegral ℓ k 𝔸(J; S)) (supportLE ℓ _) K := by
  obtain ⟨σ, _, _⟩ := IsOfFiniteType.exists_locallyOfFiniteType (k := k)
    (S := AffineLine (AffineLine 𝔸(J; S)))
  have := isTriangulatedClosed₂_supportLE (ℓ := ℓ) σ
  obtain ⟨a, ha⟩ := exists_fourierHom ℓ k (S := S) j (add_neg_cancel c) hc
  obtain ⟨a', ha'⟩ := exists_fourierHom ℓ k (S := S) j (neg_add_cancel c) hc.neg
  exact isStoutIn_transform_iff (lineAdj ℓ k _) (twistCompIso ℓ j (add_neg_cancel c))
    (twistCompIso ℓ j (neg_add_cancel c)) (S := supportLE ℓ _)
    (fun _ _ _ _ ↦ supportLE_of_distTriang_lineAdj k (X := AffineLine 𝔸(J; S)))
    (fun _ ↦ supportLE_pullback_of_isIso σ _) (fun _ ↦ supportLE_pullback_of_isIso σ _)
    (fun _ ↦ supportLE_shift) (fourierIso ℓ k j c) (fourierIso ℓ k j (-c)) a a' ha ha'
    (fun _ ↦ isZero_lowerShriek_fourier ℓ k j c) (fun _ ↦ isZero_lowerShriek_fourier ℓ k j (-c))
    (fun _ ↦ supportLE_lineUpper_iff k) hK

end ConstructibleComplex

end ComparisonTheorems.GeometricCanonicalBasis
