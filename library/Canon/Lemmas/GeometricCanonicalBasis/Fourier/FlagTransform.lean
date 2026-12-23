import Canon.Lemmas.GeometricCanonicalBasis.FlagCompactifiable
import Canon.Lemmas.GeometricCanonicalBasis.FlagReverseDimension
import Canon.Lemmas.GeometricCanonicalBasis.Fourier.CoreflectionFunctor
import Canon.Lemmas.GeometricCanonicalBasis.Fourier.FlagTriangle
import Canon.Lemmas.GeometricCanonicalBasis.Fourier.SeveralVariables
import Canon.Lemmas.GeometricCanonicalBasis.LusztigInduction

/-!
# The Fourier transform of the complexes of flags

The Fourier transform in the matrices of the arrows in `S` takes the complex `L_ν` to the complex
`L_ν` for the graph in which the arrows in `S` are turned round. Both complexes are replaced by
complexes with zero integral on the affine line over the space of representations.

## Main results

* `nonempty_iso_coreflection_flagComplex`: the isomorphism.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry Pretriangulated TopologicalSpace

namespace ComparisonTheorems.GeometricCanonicalBasis

attribute [local instance] HasDerivedCategory.standard

section

variable {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] {P : ObjectProperty C}
  [P.IsTriangulated]

/-- A distinguished triangle between objects of a triangulated subcategory. -/
theorem exists_distTriang_fullSubcategory {T : Triangle C} (hT : T ∈ distTriang C)
    {X Y Z : P.FullSubcategory} (e₁ : T.obj₁ ≅ X.obj) (e₂ : T.obj₂ ≅ Y.obj) (e₃ : T.obj₃ ≅ Z.obj) :
    ∃ (f : X ⟶ Y) (g : Y ⟶ Z) (h : Z ⟶ X⟦(1 : ℤ)⟧), Triangle.mk f g h ∈ distTriang _ := by
  refine ⟨P.homMk (e₁.inv ≫ T.mor₁ ≫ e₂.hom), P.homMk (e₂.inv ≫ T.mor₂ ≫ e₃.hom),
    P.homMk (e₃.inv ≫ T.mor₃ ≫ e₁.hom⟦(1 : ℤ)⟧' ≫ (P.ι.commShiftIso (1 : ℤ)).inv.app X), ?_⟩
  refine isomorphic_distinguished _ hT _ (Triangle.isoMk _ _ e₁.symm e₂.symm e₃.symm ?_ ?_ ?_)
  · change (e₁.inv ≫ T.mor₁ ≫ e₂.hom) ≫ e₂.inv = e₁.inv ≫ T.mor₁
    simp
  · change (e₂.inv ≫ T.mor₂ ≫ e₃.hom) ≫ e₃.inv = e₂.inv ≫ T.mor₂
    simp
  · change ((e₃.inv ≫ T.mor₃ ≫ e₁.hom⟦(1 : ℤ)⟧' ≫ (P.ι.commShiftIso (1 : ℤ)).inv.app X) ≫
      (P.ι.commShiftIso (1 : ℤ)).hom.app X) ≫ e₁.inv⟦(1 : ℤ)⟧' = e₃.inv ≫ T.mor₃
    simp

end

open ConstructibleComplex

/-- The space of representations is of finite type. -/
private instance {I Ω : Type u} [Finite I] [Finite Ω] {k : Type u} [Field k] [IsAlgClosed k]
    {out inn : Ω → I} {d : I → ℕ} : IsOfFiniteType k (repSpace out inn k d) :=
  ⟨repSpace out inn k d ↘ Spec (.of k), inferInstance, inferInstance⟩

variable {I Ω : Type u} [Finite I] [Finite Ω] {k : Type u} [Field k] [IsAlgClosed k] {ℓ : ℕ}
  [Fact ℓ.Prime] [NeZero (ℓ : k)] {out inn : Ω → I} {S : Set Ω} [∀ h, Decidable (h ∈ S)]
  {d : I → ℕ} {m n : ℕ} [Fintype S] [NoetherianSpace (repSpace out inn k d)]
  [NoetherianSpace (AffineLine (repSpace out inn k d))]
  {R : ConstructibleComplex ℓ (AffineLine (repSpace out inn k d)) ⥤
    (zeroIntegral ℓ k (repSpace out inn k d)).FullSubcategory}
  (adj : (zeroIntegral ℓ k (repSpace out inn k d)).ι ⊣ R)
  {G : ConstructibleComplex ℓ (AffineLine (repSpace out inn k d)) ⥤
    ConstructibleComplex ℓ (AffineLine (repSpace out inn k d))} (hG : IsTransform k n G)
  (hG' : ∀ {T T' : Scheme.{u}} (g : T ⟶ AffineLine (repSpace out inn k d)) (p : T' ⟶ T)
    (ξ : ArrowEntry out inn d S → Γ(T', ⊤)), IsIso (AffineSpace.homOfVector p ξ) →
      IsCompactifiable ℓ k (g ≫ AffineLine (repSpace out inn k d) ↘ (repSpace out inn k d) ≫
        repSpace out inn k d ↘ Spec (.of k)) → ∀ K, IsConstantImage ℓ k g K.obj →
          IsConstantImage ℓ k
            (twistPoint (fun b : ArrowEntry out inn d S => ⟨b.1, b.2⟩) 1 (p ≫ g) ξ) (G.obj K).obj)

include adj hG hG'

/-- Let `G` be a composition of Fourier transforms that twists the coordinates of the arrows in `S`.
Then `G` takes the coreflection of the direct image of the constant sheaf on the variety of stable
flags to the coreflection of the one for the other orientation. -/
theorem nonempty_iso_coreflection_flagMap {ν : Fin m → I → ℕ} (hν : ∀ i, ∑ r, ν r i = d i)
    (hS : ∀ a ∈ S, ∀ r, ν r (inn a) = 0 ∨ ν r (out a) = 0)
    {K L : ConstructibleComplex ℓ (AffineLine (repSpace out inn k d))}
    (hK : K.obj ≅ (AdicComplex.pushforward ℓ (lineZero _)).obj
      ((AdicComplex.pushforward ℓ (flagMap out inn k d ν)).obj (AdicComplex.constant ℓ _)))
    (hL : L.obj ≅ (AdicComplex.pushforward ℓ (lineZero _)).obj
        (((AdicComplex.pushforward ℓ (flagMap (S.piecewise inn out) (S.piecewise out inn) k d ν ≫
          (repReverse out inn k d S).hom)).obj (AdicComplex.constant ℓ _))⟦
            (-2 * Fintype.card (ArrowIndex out inn ν S) : ℤ)⟧)) :
    Nonempty (G.obj (R.obj K).obj ≅ (R.obj L).obj) := by
  let X := repSpace out inn k d
  let F := flagScheme out inn k d ν
  have h₀ : lineZero X ≫ AffineLine X ↘ X = 𝟙 X := AffineSpace.homOfVector_over _ _
  have : IsProper (flagMap out inn k d ν) := isProper_flagMap ..
  have : IsOfFiniteType k F := ⟨flagMap out inn k d ν ≫ X ↘ Spec (.of k), inferInstance,
    inferInstance⟩
  have hK' : IsConstantImage ℓ k (flagMap out inn k d ν ≫ lineZero X) K.obj := by
    have := ((isConstantImage_id (ℓ := ℓ) (k := k) (S := F)).comp_of_isGood
      (isGood_flagMap (NeZero.ne _) ν) (X ↘ Spec (.of k))).comp_of_isGood
        (.of_isClosedImmersion (lineZero X)) (AffineLine X ↘ X ≫ X ↘ Spec (.of k))
    rw [Category.id_comp] at this
    exact this.of_iso hK.symm
  have hc : IsCompactifiable ℓ k ((flagMap out inn k d ν ≫ lineZero X) ≫ AffineLine X ↘ X ≫
      X ↘ Spec (.of k)) := by
    rw [Category.assoc, reassoc_of% h₀]
    exact isCompactifiable_flagMap_over
  have h₁ : IsIso (AffineSpace.homOfVector (𝔸(ArrowEntry out inn d S; F) ↘ F)
      (AffineSpace.coord F)) := by
    rw [homOfVector_coord]
    infer_instance
  obtain ⟨N, T, hT, hN, ⟨e₁⟩, ⟨e₂⟩, ⟨e₃⟩⟩ :=
    exists_triangle_flagMap hν hS (hG' _ _ _ h₁ hc K hK')
  obtain ⟨_, _⟩ := hG.exists_commShift
  let N' : ConstructibleComplex ℓ (AffineLine X) := (pullback ℓ (AffineLine X ↘ X)).obj ⟨N, hN⟩
  obtain ⟨f, g, δ, hδ⟩ := exists_distTriang_fullSubcategory (P := AdicComplex.IsConstructible) hT
    (X := N') (Y := G.obj K) (Z := L) e₁ e₂ (e₃ ≪≫ hL.symm)
  exact nonempty_iso_coreflection_obj (lineAdj ℓ k X) adj (fun _ ↦ hG.zeroIntegral_obj)
    hG.essImage_obj hδ ⟨(⟨N, hN⟩ : ConstructibleComplex ℓ X)⟦(-2 : ℤ)⟧, ⟨(lineIso ℓ k X).app _ ≪≫
      (shiftFunctor _ (2 : ℤ)).mapIso
        (((pullback ℓ (AffineLine X ↘ X)).commShiftIso (-2 : ℤ)).app _) ≪≫
          (shiftFunctorCompIsoId _ (-2 : ℤ) 2 (by simp)).app _⟩⟩ (Iso.refl _) (Iso.refl _)

/-- The functor `G` takes the coreflection of `L_ν` to the coreflection of the complex `L_ν` for the
other orientation, up to the shift by the number of coordinates of the arrows in `S`. -/
theorem nonempty_iso_coreflection_flagComplex [R.CommShift ℤ] (hloop : ∀ h, out h ≠ inn h)
    (ν : Fin m → I × ℕ) (hν : ∑ r, flagType ν r = d) :
    Nonempty ((G.obj (R.obj ((restrictConstructible (AdicComplex.pushforward ℓ (lineZero _))).obj
        ⟨flagComplex out inn k ℓ d ν, isConstructible_flagComplex (NeZero.ne _)⟩)).obj)⟦
          (Fintype.card (ArrowEntry out inn d S) : ℤ)⟧ ≅
      (R.obj ((restrictConstructible (AdicComplex.pushforward ℓ (lineZero _))).obj
        ((restrictConstructible (AdicComplex.pushforward ℓ (repReverse out inn k d S).hom)).obj
          ⟨flagComplex _ _ k ℓ d ν, isConstructible_flagComplex (NeZero.ne _)⟩))).obj) := by
  classical
  have hℓ : (ℓ : k) ≠ 0 := NeZero.ne _
  have : NoetherianSpace (repSpace (S.piecewise inn out) (S.piecewise out inn) k d) :=
    IsOfFiniteType.noetherianSpace k _
  obtain ⟨_, _⟩ := hG.exists_commShift
  let κ := flagType ν
  have hd (i : I) : ∑ r, κ r i = d i := by rw [← hν, Finset.sum_apply]
  have hS (a) (_ : a ∈ S) (r : Fin m) : κ r (inn a) = 0 ∨ κ r (out a) = 0 := by
    by_cases h : inn a = (ν r).1
    · exact .inr (Pi.single_eq_of_ne (h ▸ hloop a) _)
    · exact .inl (Pi.single_eq_of_ne h _)
  have hc {I Ω : Type u} [Finite I] [Finite Ω] (out inn : Ω → I) (d : I → ℕ)
      (κ : Fin m → I → ℕ) : ((AdicComplex.pushforward ℓ (flagMap out inn k d κ)).obj
        (AdicComplex.constant ℓ _)).IsConstructible :=
    ((isGood_flagMap hℓ κ).keepsConstructible
      (repSpace out inn k d ↘ Spec (.of k))).isConstructible isConstructible_constant
  let L₀ : ConstructibleComplex ℓ (repSpace out inn k d) := ⟨_, hc out inn d κ⟩
  let L₁ : ConstructibleComplex ℓ (repSpace (S.piecewise inn out) (S.piecewise out inn) k d) :=
    ⟨_, hc _ _ d κ⟩
  let i := restrictConstructible (AdicComplex.pushforward ℓ (lineZero (repSpace out inn k d)))
  let H := restrictConstructible (AdicComplex.pushforward ℓ (repReverse out inn k d S).hom)
  let F := (i ⋙ R ⋙ ObjectProperty.ι _) ⋙ G
  let J := H ⋙ i ⋙ R ⋙ ObjectProperty.ι _
  let s : ℤ := -2 * Fintype.card (ArrowIndex out inn κ S)
  obtain ⟨c⟩ := nonempty_iso_coreflection_flagMap (K := i.obj L₀) (L := i.obj (H.obj (L₁⟦s⟧)))
    adj hG hG' hd hS (Iso.refl _) ((AdicComplex.pushforward ℓ (lineZero _)).mapIso
      ((ObjectProperty.ι _).mapIso ((H.commShiftIso s).app L₁) ≪≫
        ((ObjectProperty.ι _).commShiftIso s).app _ ≪≫
          (shiftFunctor _ s).mapIso ((AdicComplex.pushforwardComp ℓ _ _).app _)))
  let n : ℤ := Nat.card (ChartIndex out inn κ)
  let n' : ℤ := Nat.card (ChartIndex (S.piecewise inn out) (S.piecewise out inn) κ)
  let t : ℤ := Fintype.card (ArrowEntry out inn d S)
  have hn : s + (n + t) = n' := by
    have := card_chartIndex_piecewise out inn hd hS
    rw [Nat.card_eq_fintype_card (α := ArrowEntry out inn d S),
      Nat.card_eq_fintype_card (α := ArrowIndex out inn κ S)] at this
    lia
  obtain ⟨a⟩ := nonempty_iso_flagComplex out inn k ℓ d ν hν rfl
  obtain ⟨b⟩ := nonempty_iso_flagComplex (S.piecewise inn out) (S.piecewise out inn) k ℓ d ν hν rfl
  exact ⟨(F ⋙ shiftFunctor _ t).mapIso (ObjectProperty.isoMk _
    (a ≪≫ ((ObjectProperty.ι _).commShiftIso n).symm.app L₀)) ≪≫
      (shiftFunctor _ t).mapIso ((F.commShiftIso n).app L₀) ≪≫
      (shiftFunctorAdd' _ n t (n + t) rfl).symm.app _ ≪≫
      (shiftFunctor _ (n + t)).mapIso (c ≪≫ (J.commShiftIso s).app L₁) ≪≫
      (shiftFunctorAdd' _ s (n + t) n' hn).symm.app _ ≪≫ (J.commShiftIso n').symm.app L₁ ≪≫
      J.mapIso (ObjectProperty.isoMk _ (((ObjectProperty.ι _).commShiftIso n').app L₁ ≪≫ b.symm))⟩

end ComparisonTheorems.GeometricCanonicalBasis
