import Canon.Lemmas.GeometricCanonicalBasis.Comparison.ConstantSheaf

/-!
# A resolution of the constant sheaf

On a scheme over an algebraically closed field the constant sheaf `ℚ̄_ℓ` has a resolution by the
sheaves that the Tate modules of a resolution of the units give. The sections of these sheaves over
an affine object `U` are the values of the functors at the ring of functions on `U`.

## Main definitions

* `tateSheafComplex`: the resolution.
* `constantToTate`: the map from the constant sheaf.

## Main results

* `hasWeaklyEtaleDescent_tateFunctor`: the functors on rings satisfy weakly étale descent.
* `quasiIso_constantToTate`: the complex is a resolution.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry AddCommGroup StatementNotions
  StatementNotions.EtaleCohomology

noncomputable section

namespace ComparisonTheorems.GeometricCanonicalBasis

section Single

variable {C : Type*} [Category* C] [Abelian C] {A : C} {K : CochainComplex C ℤ} {φ : A ⟶ K.X 0}
  (hφ : φ ≫ K.d 0 1 = 0)

/-- The map from an object in degree zero to a complex. -/
abbrev fromSingle : (HomologicalComplex.single C (.up ℤ) 0).obj A ⟶ K :=
  HomologicalComplex.mkHomFromSingle φ fun k hk ↦ by
    obtain rfl : 1 = k := hk
    exact hφ

/-- A resolution of an object gives a quasi-isomorphism. -/
theorem quasiIso_fromSingle [Mono φ] (h₀ : (ShortComplex.mk φ _ hφ).Exact)
    (h : ∀ n : ℕ, (ShortComplex.mk _ _ (K.d_comp_d n (n + 1) (n + 1 + 1))).Exact)
    (h' : ∀ n < 0, IsZero (K.X n)) : QuasiIso (fromSingle hφ) where
  quasiIsoAt n := by
    have hf : (fromSingle hφ).f 0 = (HomologicalComplex.singleObjXSelf (.up ℤ) 0 A).hom ≫ φ :=
      HomologicalComplex.mkHomFromSingle_f φ _
    rcases lt_trichotomy n 0 with hn | rfl | hn
    · exact (quasiIsoAt_iff_exactAt _ n (HomologicalComplex.exactAt_single_obj _ _ _ _ hn.ne)).2
        (ShortComplex.exact_of_isZero_X₂ _ (h' n hn))
    · refine (quasiIsoAt_iff' (fromSingle hφ) (-1) 0 1 (by simp) (by simp)).2 ?_
      refine (ShortComplex.quasiIso_iff_of_zeros _ rfl rfl ?_).2 ⟨?_, ?_⟩
      · exact (h' (-1) (by decide)).eq_of_src _ _
      · refine ShortComplex.exact_of_iso (S₁ := .mk φ _ hφ) (ShortComplex.isoMk
          (HomologicalComplex.singleObjXSelf (.up ℤ) 0 A).symm (Iso.refl _) (Iso.refl _) ?_ ?_) h₀
        · refine (congr_arg ((HomologicalComplex.singleObjXSelf (.up ℤ) 0 A).inv ≫ ·) hf).trans ?_
          rw [Iso.inv_hom_id_assoc]
          exact (Category.comp_id _).symm
        · exact (Category.id_comp _).trans (Category.comp_id _).symm
      · change Mono ((fromSingle hφ).f 0)
        rw [hf]
        infer_instance
    · obtain ⟨n, rfl⟩ := Int.eq_succ_of_zero_lt hn
      exact (quasiIsoAt_iff_exactAt _ _ (HomologicalComplex.exactAt_single_obj _ _ _ _ hn.ne')).2
        ((HomologicalComplex.exactAt_iff' _ (n : ℤ) _ (n + 1 + 1) (by simp)
          (by simp [add_assoc])).2 (h n))

end Single

variable (ℓ : ℕ) [Fact ℓ.Prime] (J : UnitsResolution.{u, u} (ULift.{u} ℤ))

/-- The Tate modules of a resolution of the units as functors to groups in a larger universe. -/
abbrev tateFunctor (n : ℤ) : CommAlgCat.{u} (ULift.{u} ℤ) ⥤ AddCommGrpCat.{u + 1} :=
  (tateComplex ℓ J.toFlasqueComplex).X n ⋙ AddCommGrpCat.uliftFunctor.{u + 1, u}

/-- Each term of the complex of Tate modules satisfies descent along weakly étale covers. -/
theorem hasWeaklyEtaleDescent_tateFunctor (n : ℤ) : HasWeaklyEtaleDescent (tateFunctor ℓ J n) := by
  have h : HasWeaklyEtaleDescent (extendedX J.toFlasqueComplex n) := by
    match n with
    | .ofNat n => exact hasWeaklyEtaleDescent_of_isFlasque (J.isFlasque n)
    | .negSucc n => exact
      { bijective_prod _ _ _ _ _ _ := Function.bijective_iff_has_inverse.2
          ⟨fun _ ↦ PUnit.unit, fun _ ↦ rfl, fun _ ↦ rfl⟩
        isAmitsurExact _ _ _ _ _ _ _ _ :=
          { injective _ _ _ := rfl
            exists_eq _ _ _ := ⟨PUnit.unit, rfl⟩ } }
  refine HasWeaklyEtaleDescent.ulift (h.rationalTate ℓ fun A x ↦ ?_)
  match n with
  | .ofNat n => exact J.exists_nsmul_eq (R := A) (Fact.out : ℓ.Prime).ne_zero x
  | .negSucc n => exact ⟨PUnit.unit, rfl⟩

/-- The differential of the complex of functors. -/
abbrev tateDifferential (n : ℤ) : tateFunctor ℓ J n ⟶ tateFunctor ℓ J (n + 1) :=
  Functor.whiskerRight ((tateComplex ℓ J.toFlasqueComplex).differential n) _

/-- Two differentials in a row compose to zero. -/
lemma tateDifferential_comp (n : ℤ) :
    tateDifferential ℓ J n ≫ tateDifferential ℓ J (n + 1) = 0 := by
  rw [← Functor.whiskerRight_comp, (tateComplex ℓ J.toFlasqueComplex).differential_comp,
    Functor.whiskerRight_zero]

variable (X : Scheme.{u})

/-- The complex of sheaves of the Tate modules of a resolution of the units. -/
def tateSheafComplex : CochainComplex (Sheaf (Scheme.ProEt.topology X) AddCommGrpCat.{u + 1}) ℤ :=
  .of (fun n ↦ (functionSheaf X).obj (tateFunctor ℓ J n))
    (fun n ↦ (functionSheaf X).map (tateDifferential ℓ J n)) fun n ↦ by
      rw [← Functor.map_comp, tateDifferential_comp, Functor.map_zero]

/-- The differentials of the complex of sheaves are those that the differentials of the Tate modules
induce. -/
lemma tateSheafComplex_d (n : ℤ) : (tateSheafComplex ℓ J X).d n (n + 1) =
    (functionSheaf X).map (tateDifferential ℓ J n) :=
  CochainComplex.of_d (fun n ↦ (functionSheaf X).obj (tateFunctor ℓ J n))
    (fun n ↦ (functionSheaf X).map (tateDifferential ℓ J n)) n

/-- The complex of sheaves is zero in negative degrees. -/
lemma isZero_tateSheafComplex_X {n : ℤ} (hn : n < 0) : IsZero ((tateSheafComplex ℓ J X).X n) := by
  obtain ⟨n, rfl⟩ := Int.eq_negSucc_of_lt_zero hn
  exact (functionSheaf X).map_isZero (Functor.isZero _ fun _ ↦
    (rationalTate ℓ ⋙ AddCommGrpCat.uliftFunctor.{u + 1, u}).map_isZero
      (AddCommGrpCat.isZero_of_subsingleton (.of PUnit.{u + 1})))

variable {ℓ J X}

/-- Exactness of a sequence of groups does not depend on the universe. -/
lemma exact_uliftFunctor_map {A B C : AddCommGrpCat.{u}} {f : A ⟶ B} {g : B ⟶ C}
    (h : Function.Exact f g) : Function.Exact (AddCommGrpCat.uliftFunctor.{u + 1, u}.map f)
      (AddCommGrpCat.uliftFunctor.{u + 1, u}.map g) := fun y ↦ by
  refine ⟨fun hy ↦ ?_, ?_⟩
  · obtain ⟨x, hx⟩ := (h (ULift.down y)).1 (congr_arg ULift.down hy)
    exact ⟨ULift.up x, ULift.down_injective hx⟩
  · rintro ⟨x, rfl⟩
    exact ULift.down_injective ((h _).2 ⟨ULift.down x, rfl⟩)

variable {k : Type u} [Field k] [NeZero (ℓ : k)] (p : X ⟶ Spec (.of k))

omit [Fact ℓ.Prime] in
include p in
/-- The prime number `ℓ` is invertible on schemes over `k`. -/
lemma isUnit_natCast_functions (U : X.ProEt) : IsUnit (ℓ : Γ(U.left, ⊤)) := by
  let f := ((Scheme.ΓSpecIso (.of k)).inv ≫ Scheme.Hom.appTop (X := U.left) (U.hom ≫ p)).hom
  simpa using (IsUnit.mk0 _ (NeZero.ne (ℓ : k))).map f

include p in
/-- The complex of sheaves is exact in positive degrees. -/
theorem exact_tateSheafComplex (n : ℕ) :
    (ShortComplex.mk _ _ ((tateSheafComplex ℓ J X).d_comp_d n (n + 1) (n + 1 + 1))).Exact := by
  have h := exact_functionSheaf (X := X) (tateDifferential_comp ℓ J n)
    (hasWeaklyEtaleDescent_tateFunctor ℓ J _) (hasWeaklyEtaleDescent_tateFunctor ℓ J _)
    fun U hU hU' ↦
      have : HasEtaleSections (intAlgebra.obj Γ(U.left, ⊤)) := hU'
      exact_uliftFunctor_map (exact_tateComplex J (isUnit_natCast_functions p U) n)
  simp only [tateSheafComplex_d]
  exact h

variable (ℓ J) in
/-- The augmentation of the complex of functors. -/
abbrev tateUnitsToTateFunctor : tateUnits ℓ ⟶ tateFunctor ℓ J 0 :=
  Functor.whiskerRight (tateAugmentation ℓ J) AddCommGrpCat.uliftFunctor.{u + 1, u}

/-- The first differential kills the augmentation. -/
lemma tateUnitsToTateFunctor_comp :
    tateUnitsToTateFunctor ℓ J ≫ tateDifferential ℓ J 0 = 0 := by
  ext A t
  exact ULift.down_injective ((exact_tateAugmentation J A _).2 ⟨ULift.down t, rfl⟩)

instance : (functionSheaf X).PreservesMonomorphisms := by
  unfold functionSheaf
  infer_instance

instance : Mono (tateUnitsToTateFunctor ℓ J) :=
  have (A : CommAlgCat.{u} (ULift.{u} ℤ)) : Mono ((tateUnitsToTateFunctor ℓ J).app A) :=
    (AddCommGrpCat.mono_iff_injective _).2 fun _ _ h ↦
      ULift.down_injective (injective_tateAugmentation J A (congr_arg ULift.down h))
  NatTrans.mono_of_mono_app _

/-- The augmentation of the complex of sheaves, followed by the first differential, is zero. -/
lemma map_tateUnitsToTateFunctor_comp : (functionSheaf X).map (tateUnitsToTateFunctor ℓ J) ≫
    (functionSheaf X).map (tateDifferential ℓ J 0) = 0 := by
  rw [← Functor.map_comp, tateUnitsToTateFunctor_comp, Functor.map_zero]

/-- The beginning of the complex of sheaves. -/
theorem exact_tateUnitsToTateFunctor :
    (ShortComplex.mk _ _ (map_tateUnitsToTateFunctor_comp (X := X) (ℓ := ℓ) (J := J))).Exact :=
  exact_functionSheaf tateUnitsToTateFunctor_comp (hasWeaklyEtaleDescent_tateFunctor ℓ J _)
    (hasWeaklyEtaleDescent_tateFunctor ℓ J _)
    fun U _ _ ↦ exact_uliftFunctor_map (exact_tateAugmentation J (intAlgebra.obj Γ(U.left, ⊤)))

variable (J) {x : tateModule (Additive kˣ) (ℓ : ℤ)} (hx : ∀ n, addOrderOf (x.1 n) = ℓ ^ n)

/-- The augmentation of the complex of sheaves. -/
def constantToTate : (SheafOfModules.toSheaf _).obj (SheafOfModules.unit (coefficientSheaf ℓ X)) ⟶
    (tateSheafComplex ℓ J X).X 0 :=
  inv (constantSheafHom hx p) ≫ (functionSheaf X).map (tateUnitsToTateFunctor ℓ J)

instance : Mono (constantToTate J p hx) :=
  mono_comp' inferInstance ((functionSheaf X).map_mono (tateUnitsToTateFunctor ℓ J))

omit [NeZero (ℓ : k)] in
/-- The first differential kills the map from the constant sheaf to the complex of sheaves. -/
lemma constantToTate_comp_d : constantToTate J p hx ≫ (tateSheafComplex ℓ J X).d 0 1 = 0 := by
  have h : (tateSheafComplex ℓ J X).d 0 1 = (functionSheaf X).map (tateDifferential ℓ J 0) :=
    tateSheafComplex_d ℓ J X 0
  refine (Category.assoc _ _ _).trans ?_
  rw [h]
  exact (congr_arg (inv (constantSheafHom hx p) ≫ ·) map_tateUnitsToTateFunctor_comp).trans
    comp_zero

/-- The constant sheaf is quasi-isomorphic to the complex of sheaves of Tate modules. -/
theorem quasiIso_constantToTate : QuasiIso (fromSingle (constantToTate_comp_d J p hx)) := by
  let e := ShortComplex.isoMk
    (S₁ := .mk _ _ (map_tateUnitsToTateFunctor_comp (X := X) (ℓ := ℓ) (J := J)))
    (S₂ := .mk _ _ (constantToTate_comp_d J p hx)) (asIso (constantSheafHom hx p)) (Iso.refl _)
    (Iso.refl _) ((IsIso.hom_inv_id_assoc _ _).trans (Category.comp_id _).symm)
    ((Category.id_comp _).trans ((tateSheafComplex_d ℓ J X 0).trans (Category.comp_id _).symm))
  exact quasiIso_fromSingle _ (ShortComplex.exact_of_iso e exact_tateUnitsToTateFunctor)
    (exact_tateSheafComplex p) fun _ ↦ isZero_tateSheafComplex_X ℓ J X

end ComparisonTheorems.GeometricCanonicalBasis
