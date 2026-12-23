import Canon.Lemmas.GeometricCanonicalBasis.SupportDimension

/-!
# The degrees of a complex at a point

We say that a complex of `ℓ`-adic sheaves lies in degrees at most `m` at a point if its inverse
image at the point does. This notion is stable under inverse images, and it detects the degrees of a
constructible complex and the support condition of the middle perversity.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry DerivedCategory TopologicalSpace

namespace ComparisonTheorems.GeometricCanonicalBasis

attribute [local instance] HasDerivedCategory.standard

variable {ℓ : ℕ} [Fact ℓ.Prime] {X Y : Scheme.{u}} {K : AdicComplex ℓ X} {m : ℤ}

/-- The fibre of a complex at a point lies in degrees at most `m`. -/
def AdicComplex.IsLEAt (K : AdicComplex ℓ X) (x : X) (m : ℤ) : Prop :=
  ((AdicComplex.pullback ℓ (X.fromSpecResidueField x)).obj K).IsLE m

/-- An inverse image lies in degrees at most `m` exactly if the inverse images of the higher
cohomology sheaves vanish. -/
theorem isLE_pullback_iff (f : Y ⟶ X) : ((AdicComplex.pullback ℓ f).obj K).IsLE m ↔
    ∀ i, m < i → IsZero ((AdicSheaf.pullback ℓ f).obj ((Plus.homologyFunctor _ i).obj K)) :=
  (plus_isLE_iff _ m).trans (forall₂_congr fun i _ ↦
    ((AdicComplex.pullbackHomologyIso ℓ f i).app K).isZero_iff)

/-- Inverse images keep upper bounds of the degrees. -/
theorem isLE_pullback (f : Y ⟶ X) (h : K.IsLE m) : ((AdicComplex.pullback ℓ f).obj K).IsLE m :=
  (isLE_pullback_iff f).2 fun i hi ↦ Functor.map_isZero _ ((plus_isLE_iff _ m).1 h i hi)

/-- The degrees of an inverse image at a point are those of the complex at the image. -/
theorem isLEAt_pullback_iff (f : Y ⟶ X) (y : Y) :
    ((AdicComplex.pullback ℓ f).obj K).IsLEAt y m ↔ K.IsLEAt (f y) m := by
  refine (isLE_pullback_iff _).trans (Iff.trans (forall₂_congr fun i _ ↦ ?_)
    (isLE_pullback_iff _).symm)
  rw [← isZero_pullback_pullback_iff f y]
  exact ((AdicSheaf.pullback ℓ _).mapIso ((AdicComplex.pullbackHomologyIso ℓ f i).app K)).isZero_iff

/-- The degrees of an inverse image bound those of the complex at the points in the image. -/
theorem isLEAt_of_isLE_pullback (f : Y ⟶ X) (y : Y)
    (h : ((AdicComplex.pullback ℓ f).obj K).IsLE m) : K.IsLEAt (f y) m :=
  (isLEAt_pullback_iff f y).1 (isLE_pullback _ h)

/-- The degrees of a constructible complex can be determined at the points. -/
theorem isLE_iff_forall_isLEAt [NoetherianSpace X] (hK : K.IsConstructible) :
    K.IsLE m ↔ ∀ x, K.IsLEAt x m := by
  refine ⟨fun h x ↦ isLE_pullback _ h, fun h ↦ (plus_isLE_iff _ m).2 fun i hi ↦
    support_eq_empty_iff.1 (Set.eq_empty_of_forall_notMem fun x hx ↦ ?_)⟩
  obtain ⟨y, -, hy⟩ := (mem_support_iff (hK.2 i)).1 hx
  exact hy ((isLE_pullback_iff _).1 (h y) i hi)

/-- The degrees of the inverse image of a constructible complex. -/
theorem isLE_pullback_iff_forall_isLEAt [NoetherianSpace Y] (hK : K.IsConstructible) (f : Y ⟶ X) :
    ((AdicComplex.pullback ℓ f).obj K).IsLE m ↔ ∀ y, K.IsLEAt (f y) m :=
  (isLE_iff_forall_isLEAt (hK.pullback f)).trans (forall_congr' fun y ↦ isLEAt_pullback_iff f y)

/-- An upper bound of the degrees at a point may be raised. -/
theorem AdicComplex.IsLEAt.mono {x : X} {m' : ℤ} (h : K.IsLEAt x m) (hm : m ≤ m') : K.IsLEAt x m' :=
  (isLE_pullback_iff _).2 fun i hi ↦ (isLE_pullback_iff _).1 h i (by lia)

variable {k : Type u} [Field k] (s : X ⟶ Spec (.of k)) [LocallyOfFiniteType s]
include s

/-- The support condition bounds the degrees at every point. -/
theorem isLEAt_of_supportLE {n : ℤ} (h : K.SupportLE n) (x : X) : K.IsLEAt x (n - pointDim x) :=
  (isLE_pullback_iff _).2 fun _ _ ↦ isZero_of_supportLE s h (by lia)

/-- The support condition in terms of the degrees of the complex at the points. -/
theorem supportLE_iff_forall_isLEAt [NoetherianSpace X] (hK : K.IsConstructible) {n : ℤ} :
    K.SupportLE n ↔ ∀ x, K.IsLEAt x (n - pointDim x) :=
  ⟨isLEAt_of_supportLE s, fun h ↦ (supportLE_iff_forall s hK).2 fun i x hx ↦
    (isLE_pullback_iff _).1 (h x) i (by lia)⟩

end ComparisonTheorems.GeometricCanonicalBasis
