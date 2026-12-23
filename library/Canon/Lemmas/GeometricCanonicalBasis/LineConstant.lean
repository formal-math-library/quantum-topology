import Canon.Lemmas.GeometricCanonicalBasis.ProjectiveLineClass
import Canon.Lemmas.GeometricCanonicalBasis.ZeroSectionComplement

/-!
# Lines and the constant sheaf

Let `X` be a scheme over an algebraically closed field in which `ℓ` is invertible. The constant
sheaf of `X` is the direct image of the constant sheaf of the affine line over `X`, and the right
adjoint of the direct image along the zero section takes the constant sheaf of the line to the
constant sheaf of `X` in degree two.

## Main results

* `hasLineInvariance_constant`: the direct image.
* `hasLinePurity_constant`: the right adjoint, purity.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry LaurentPolynomial Pretriangulated

namespace ComparisonTheorems.GeometricCanonicalBasis

section Triangulated

variable {D : Type*} [Category* D] [Preadditive D] [HasShift D ℤ] [HasZeroObject D]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]

/-- Let `u : L ⟶ N` be the second morphism of an exact triangle. If `N` is the sum of `L` and
`M⟦-1⟧`, then `M` is the first object of the triangle, shifted by two. -/
theorem isIso_comp_shift_of_distTriang {F L N M : D} {f : F ⟶ L} {u : L ⟶ N} {δ : N ⟶ F⟦(1 : ℤ)⟧}
    (hT : Triangle.mk f u δ ∈ distTriang D) {d : M ⟶ N⟦(1 : ℤ)⟧}
    (hd : IsIso (biprod.desc (u⟦(1 : ℤ)⟧' ) d)) : IsIso (d ≫ δ⟦(1 : ℤ)⟧' ) := by
  have h₁ := rot_of_distTriang _ (rot_of_distTriang _ hT)
  have h₁ := rot_of_distTriang _ (rot_of_distTriang _ h₁)
  let e := asIso (biprod.desc (u⟦(1 : ℤ)⟧' ) d)
  have he : u⟦(1 : ℤ)⟧' ≫ e.inv = biprod.inl := by simp [e]
  have he' : d ≫ e.inv = biprod.inr := by simp [e]
  have h₂ : Triangle.mk d (e.inv ≫ biprod.fst) 0 ∈ distTriang D := by
    refine isomorphic_distinguished _ (binaryBiproductTriangle_distinguished M (L⟦(1 : ℤ)⟧)) _
      (Triangle.isoMk _ _ (Iso.refl _) (e.symm ≪≫ biprod.braiding _ _) (Iso.refl _) ?_ ?_ ?_)
    · change d ≫ e.inv ≫ (biprod.braiding _ _).hom = 𝟙 _ ≫ biprod.inl
      rw [reassoc_of% he', Category.id_comp]
      exact biprod.hom_ext _ _ (by simp) (by simp)
    · change (e.inv ≫ biprod.fst) ≫ 𝟙 _ = (e.inv ≫ (biprod.braiding _ _).hom) ≫ biprod.snd
      simp
    · exact zero_comp.trans comp_zero.symm
  have h₃ : IsIso (d ≫ (-δ⟦(1 : ℤ)⟧' )) := isIso_comp_of_distTriang h₁ h₂ (by
    change IsIso ((-u⟦(1 : ℤ)⟧' ) ≫ e.inv ≫ biprod.fst)
    rw [Preadditive.neg_comp, reassoc_of% he, biprod.inl_fst]
    exact ⟨-𝟙 _, by simp, by simp⟩)
  have : d ≫ δ⟦(1 : ℤ)⟧' = (d ≫ (-δ⟦(1 : ℤ)⟧' )) ≫ (-𝟙 _) := by simp
  rw [this]
  have : IsIso (-𝟙 (F⟦(1 : ℤ)⟧⟦(1 : ℤ)⟧)) := ⟨-𝟙 _, by simp, by simp⟩
  infer_instance

/-- The image of the first object `F` of an exact triangle, if the images of the other two objects
are `L` and the sum of `L` and `M⟦-1⟧`. -/
theorem nonempty_iso_of_distTriang {D₁ : Type*} [Category* D₁] [Preadditive D₁] [HasShift D₁ ℤ]
    [HasZeroObject D₁] [∀ n : ℤ, (shiftFunctor D₁ n).Additive] [Pretriangulated D₁] (P : D ⥤ D₁)
    [P.CommShift ℤ] [P.IsTriangulated] {F A N : D} {f : F ⟶ A} {v : A ⟶ N} {δ : N ⟶ F⟦(1 : ℤ)⟧}
    (hT : Triangle.mk f v δ ∈ distTriang D) {L M N' : D₁} (a : L ≅ P.obj A)
    (e : P.obj N ≅ N') {u : L ⟶ N'} (hu : a.hom ≫ P.map v ≫ e.hom = u) {d : M ⟶ N'⟦(1 : ℤ)⟧}
    (hd : IsIso (biprod.desc (u⟦(1 : ℤ)⟧' ) d)) : Nonempty (P.obj F ≅ M⟦(-2 : ℤ)⟧) := by
  have h₂ : Triangle.mk (P.map f ≫ a.inv) u
      (e.inv ≫ P.map δ ≫ (P.commShiftIso (1 : ℤ)).hom.app F) ∈ distTriang D₁ := by
    refine isomorphic_distinguished _ (P.map_distinguished _ hT) _
      (Triangle.isoMk _ _ (Iso.refl _) a e.symm ?_ ?_ ?_)
    · change (P.map f ≫ a.inv) ≫ a.hom = 𝟙 _ ≫ P.map f
      simp
    · change u ≫ e.inv = a.hom ≫ P.map v
      rw [Iso.comp_inv_eq, Category.assoc, hu]
    · exact (congrArg (_ ≫ ·) ((shiftFunctor _ (1 : ℤ)).map_id _)).trans (Category.comp_id _)
  have h₃ := isIso_comp_shift_of_distTriang h₂ hd
  exact ⟨((shiftFunctorCompIsoId D₁ (2 : ℤ) (-2) (by norm_num)).app _).symm ≪≫
    (shiftFunctor D₁ (-2 : ℤ)).mapIso ((shiftFunctorAdd' D₁ (1 : ℤ) 1 2 rfl).app _ ≪≫
      (asIso (d ≫ (e.inv ≫ P.map δ ≫ (P.commShiftIso (1 : ℤ)).hom.app F)⟦(1 : ℤ)⟧' )).symm)⟩

end Triangulated

/-- The unit of an adjunction is invertible at an object if this is so for a shift of it. -/
theorem isIso_unit_app_of_iso_shift {C D : Type*} [Category* C] [Category* D] [HasShift C ℤ]
    [HasShift D ℤ] {F : C ⥤ D} {G : D ⥤ C} (adj : F ⊣ G) [F.CommShift ℤ] [G.CommShift ℤ]
    [adj.CommShift ℤ] {A A' : C} {B : D} {φ : F.obj A ⟶ B} [IsIso φ]
    (h : IsIso (adj.homEquiv A B φ)) {n : ℤ} (e : A' ≅ A⟦n⟧) : IsIso (adj.unit.app A') := by
  rw [NatTrans.isIso_app_iff_of_iso _ e]
  rw [Adjunction.homEquiv_unit, isIso_comp_right_iff] at h
  have h₁ : IsIso ((adj.unit.app A)⟦n⟧' ) := inferInstance
  rw [adj.shift_unit_app, isIso_comp_right_iff] at h₁
  exact h₁

attribute [local instance] HasDerivedCategory.standard

open AdicComplex

variable {ℓ : ℕ} [Fact ℓ.Prime] {k : Type u} [Field k] [IsAlgClosed k] (hℓ : (ℓ : k) ≠ 0)
  {X S : Scheme.{u}}

/-- The punctured line. -/
theorem exists_isOpenImmersion_punctured (X : Scheme.{u}) :
    ∃ (W : Scheme.{u}) (j : W ⟶ 𝔸(PUnit.{u + 1}; X)), IsOpenImmersion j ∧ QuasiCompact j ∧
      Set.range j = (Scheme.basicOpen _ (AffineSpace.coord X PUnit.unit) : Set _) := by
  obtain ⟨P, f, ⟨L⟩⟩ := exists_projectiveLine X
  have : QuasiCompact L.w := L.symm.quasiCompact_z
  refine ⟨_, pullback.fst L.z L.w, inferInstance, inferInstance, ?_⟩
  rw [range_eq_preimage_of_isPullback (IsPullback.of_hasPullback L.z L.w).flip,
    ← L.preimage_opensRange]
  rfl

include hℓ

/-- Purity for the zero section of a line. -/
theorem exists_adjunction_zero [IsLocallyNoetherian X] (x : X ⟶ Spec (.of k)) :
    ∃ (G : AdicComplex ℓ 𝔸(PUnit.{u + 1}; X) ⥤ AdicComplex ℓ X)
      (_ : pushforward ℓ (affinePoint (𝟙 X) 0) ⊣ G),
      Nonempty (G.obj (constant ℓ _) ≅ (constant ℓ X)⟦(-2 : ℤ)⟧) := by
  let r := 𝔸(PUnit.{u + 1}; X) ↘ X
  have hi : affinePoint (𝟙 X) 0 ≫ r = 𝟙 X := AffineSpace.homOfVector_over _ _
  have : IsClosedImmersion (affinePoint (𝟙 X) 0 ≫ r) := by
    rw [hi]
    infer_instance
  have : IsClosedImmersion (affinePoint (𝟙 X) 0) := .of_comp _ r
  have : IsLocallyNoetherian 𝔸(PUnit.{u + 1}; X) := LocallyOfFiniteType.isLocallyNoetherian r
  obtain ⟨W, j, _, _, hj⟩ := exists_isOpenImmersion_punctured X
  obtain ⟨y, sq⟩ := exists_isPullback_laurent x j hj
  obtain ⟨c, hc⟩ := exists_kummerClass (k := k) hℓ
  obtain ⟨δ, hδ⟩ := exists_triangle_upperShriek (isCompl_range_zero j hj) (constant ℓ _)
  have : IsIso (constantUnit ℓ r) := isIso_constantUnit_line hℓ x
  have hj : constantUnit ℓ j = (pullbackPushforwardAdjunction ℓ j).unit.app (constant ℓ _) ≫
    (pushforward ℓ j).map (pullbackConstantIso ℓ j).hom := Adjunction.homEquiv_unit _ _ _ _
  have hu := constantUnit_comp' (ℓ := ℓ) (rfl : j ≫ r = _)
  rw [hj, Functor.map_comp, Category.assoc] at hu
  obtain ⟨e⟩ := nonempty_iso_of_distTriang (pushforward ℓ r) hδ (asIso (constantUnit ℓ r))
    ((pushforward ℓ r).mapIso ((pushforward ℓ j).mapIso (pullbackConstantIso ℓ j)) ≪≫
      (pushforwardComp' rfl).app _) hu (hc sq)
  exact ⟨_, upperShriekAdjunction ℓ _, ⟨((pushforwardComp' hi ≪≫ pushforwardId ℓ).app _).symm ≪≫ e⟩⟩

/-- **Purity** for the zero sections of lines and the constant sheaf. -/
theorem hasLinePurity_constant [IsLocallyNoetherian S] (s : S ⟶ Spec (.of k)) :
    HasLinePurity (constant ℓ S) := by
  intro B _
  have : IsLocallyNoetherian 𝔸(B; S) := LocallyOfFiniteType.isLocallyNoetherian (𝔸(B; S) ↘ S)
  obtain ⟨G, adj, ⟨e⟩⟩ := exists_adjunction_zero (ℓ := ℓ) hℓ (𝔸(B; S) ↘ S ≫ s)
  exact ⟨G, adj, ⟨G.mapIso (pullbackConstantIso ℓ _) ≪≫ e ≪≫
    (shiftFunctor _ (-2 : ℤ)).mapIso (pullbackConstantIso ℓ _).symm⟩⟩

/-- Lines do not change the constant sheaf. -/
theorem hasLineInvariance_constant (s : S ⟶ Spec (.of k)) (n : ℤ) :
    HasLineInvariance ((constant ℓ S)⟦n⟧) := by
  intro B _
  exact isIso_unit_app_of_iso_shift (pullbackPushforwardAdjunction ℓ _)
    (isIso_constantUnit_line hℓ (𝔸(B; S) ↘ S ≫ s)) (((pullback ℓ _).commShiftIso n).app _ ≪≫
      (shiftFunctor _ n).mapIso (pullbackConstantIso ℓ _))

end ComparisonTheorems.GeometricCanonicalBasis
