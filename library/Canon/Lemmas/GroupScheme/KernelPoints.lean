import Canon.Lemmas.GroupScheme.MultiplicativeGroupField
import Canon.Lemmas.GrpObject.Pullback
import Mathlib.AlgebraicGeometry.Pullbacks
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Points of the kernel of a homomorphism of affine group schemes

For a homomorphism `f` of group objects, the `T`-points of the fibre product of `f` and the unit
section are the kernel of the homomorphism of groups induced by `f` on `T`-points.  For the
homomorphism `Spec φ` of affine group schemes over `Spec R` given by a homomorphism `φ : A → A'`
of commutative Hopf algebras, and for an `R`-algebra `B`, the points of that kernel with values
in `B` are the homomorphisms of algebras `σ : A' → B` with `σ ∘ φ` the counit of `A`.

For the `n`-th power map of the multiplicative group over a field `K` this gives the `n`-th roots
of unity: the points with values in a `K`-algebra `B` of the fibre product of the `n`-th power map
and the unit section are the units `u` of `B` with `uⁿ = 1`.  The file ends with the number of
square and cube roots of unity in `ℚ` and of cube roots of unity in `ℂ`.
-/

universe u

open CategoryTheory AlgebraicGeometry Opposite MonoidalCategory CartesianMonoidalCategory Limits
open scoped MonObj LaurentPolynomial

noncomputable section

namespace CategoryTheory.Grp

section Points

variable {C : Type*} [Category C] [CartesianMonoidalCategory C] [HasPullbacks C]
  {G H : Grp C} (f : G ⟶ H)

/-- The `T`-points of the fibre product of `f` and the unit section are the kernel of the
homomorphism of groups induced by `f` on `T`-points. -/
def pointsPullbackUnitHomEquiv (T : C) :
    (T ⟶ (pullback f (unitHom H)).X) ≃ (IsMonHom.monoidHom f.hom.hom T).ker :=
  (Equiv.ofInjective _ (injective_fst_unitHom_points f T)).trans
    (Equiv.setCongr (by rw [← range_fst_unitHom_points f T]; rfl))

end Points

section Affine

variable {R : Type u} [CommRing R] {A A' : Type u} [CommRing A] [CommRing A'] [HopfAlgebra R A]
  [HopfAlgebra R A'] (φ : A →ₐc[R] A') (B : Type u) [CommRing B] [Algebra R B]

/-- The point `Spec σ` of `Spec A'` followed by `Spec φ` is the point `Spec (σ ∘ φ)` of
`Spec A`. -/
theorem mapMulEquiv_comp_hopfSpec_map (σ : A' →ₐ[R] B) :
    Spec.mapMulEquiv (R := R) (S := A') (T := B) (WithConv.toConv σ) ≫
        ((hopfSpec (.of R)).map (CommHopfAlgCat.ofHom φ).op).hom.hom =
      Spec.mapMulEquiv (R := R) (S := A) (T := B)
        (WithConv.toConv (σ.comp (φ : A →ₐ[R] A'))) := by
  ext1
  change Spec.map (CommRingCat.ofHom σ.toRingHom) ≫
      Spec.map (CommRingCat.ofHom ((φ : A →ₐ[R] A') : A →+* A')) =
    Spec.map (CommRingCat.ofHom (σ.comp (φ : A →ₐ[R] A')).toRingHom)
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
  rfl

/-- For a homomorphism `φ : A → A'` of commutative Hopf algebras over `R` and an `R`-algebra `B`:
the points of `Spec A'` with values in `B` that the homomorphism `Spec φ` of group schemes over
`Spec R` sends to the unit are the homomorphisms of algebras `σ : A' → B` with `σ ∘ φ` the
counit of `A`. -/
def kerPointsHopfSpecEquiv :
    (IsMonHom.monoidHom ((hopfSpec (.of R)).map (CommHopfAlgCat.ofHom φ).op).hom.hom
        ((Spec (.of B)).asOver (Spec (.of R)))).ker ≃
      {σ : A' →ₐ[R] B // σ.comp (φ : A →ₐ[R] A') =
        (Algebra.ofId R B).comp (Bialgebra.counitAlgHom R A)} :=
  Equiv.subtypeEquiv
    ((Spec.mapMulEquiv (R := R) (S := A') (T := B)).symm.toEquiv.trans (WithConv.equiv _))
    fun x => by
      obtain ⟨σ, rfl⟩ := (Spec.mapMulEquiv (R := R) (S := A') (T := B)).surjective x
      have key := mapMulEquiv_comp_hopfSpec_map φ B σ.ofConv
      have hσ : ((Spec.mapMulEquiv (R := R) (S := A') (T := B)).symm.toEquiv.trans
          (WithConv.equiv _)) (Spec.mapMulEquiv σ) = σ.ofConv := by simp
      refine MonoidHom.mem_ker.trans ⟨fun h => ?_, fun h => ?_⟩
      · have h' : Spec.mapMulEquiv (R := R) (S := A) (T := B)
            (WithConv.toConv (σ.ofConv.comp (φ : A →ₐ[R] A'))) =
            Spec.mapMulEquiv (R := R) (S := A) (T := B) 1 :=
          key.symm.trans (h.trans (map_one _).symm)
        exact (congrArg (fun τ : A' →ₐ[R] B => τ.comp (φ : A →ₐ[R] A')) hσ).trans
          (WithConv.toConv_injective
            ((Spec.mapMulEquiv (R := R) (S := A) (T := B)).injective h'))
      · have h2 : σ.ofConv.comp (φ : A →ₐ[R] A') =
            (Algebra.ofId R B).comp (Bialgebra.counitAlgHom R A) :=
          (congrArg (fun τ : A' →ₐ[R] B => τ.comp (φ : A →ₐ[R] A')) hσ).symm.trans h
        exact key.trans ((congrArg (fun τ : A →ₐ[R] B =>
          Spec.mapMulEquiv (R := R) (S := A) (T := B) (WithConv.toConv τ)) h2).trans (map_one _))

end Affine

end CategoryTheory.Grp

namespace AlgebraicGeometry.GroupScheme

open CategoryTheory.Grp

variable (K : Type u) [Field K] (n : ℤ) (B : Type u) [CommRing B] [Algebra K B]

/-- The homomorphisms of algebras `σ : K[T, T⁻¹] → B` with `σ ∘ (T ↦ Tⁿ)` the counit are the
units `u` of `B` with `uⁿ = 1`: such a `σ` is given by the unit `σ T`. -/
def algHomPowEquiv :
    {σ : K[T;T⁻¹] →ₐ[K] B // σ.comp (powBialgHom K n : K[T;T⁻¹] →ₐ[K] K[T;T⁻¹]) =
        (Algebra.ofId K B).comp (Bialgebra.counitAlgHom K K[T;T⁻¹])} ≃
      {u : Bˣ // u ^ n = 1} where
  toFun σ := ⟨((AddMonoidAlgebra.lift K B ℤ).symm σ.1).toHomUnits (Multiplicative.ofAdd 1), by
    have h := DFunLike.congr_fun σ.2 (LaurentPolynomial.T 1)
    have h' : σ.1 (LaurentPolynomial.T (n * 1)) = 1 := by
      rw [← powBialgHom_T]
      simpa using h
    apply Units.ext
    rw [← map_zpow]
    simp only [MonoidHom.coe_toHomUnits, AddMonoidAlgebra.lift_symm_apply]
    have hn : Multiplicative.toAdd (Multiplicative.ofAdd (1 : ℤ) ^ n) = n * 1 := by simp
    rw [hn]
    exact h'⟩
  invFun u := ⟨AddMonoidAlgebra.lift K B ℤ ((Units.coeHom B).comp (zpowersHom Bˣ u.1)), by
    refine (AddMonoidAlgebra.lift K B ℤ).symm.injective (MonoidHom.ext fun m => ?_)
    have hu : u.1 ^ (n * Multiplicative.toAdd m) = 1 := by
      rw [zpow_mul, u.2, one_zpow]
    simp only [AddMonoidAlgebra.lift_symm_apply]
    have h1 : ((AddMonoidAlgebra.lift K B ℤ ((Units.coeHom B).comp (zpowersHom Bˣ u.1))).comp
        (powBialgHom K n : K[T;T⁻¹] →ₐ[K] K[T;T⁻¹]))
          (AddMonoidAlgebra.single (Multiplicative.toAdd m) 1) =
        (u.1 ^ (n * Multiplicative.toAdd m) : Bˣ) := by
      rw [AlgHom.comp_apply]
      refine (congrArg _ (powBialgHom_T K n (Multiplicative.toAdd m))).trans ?_
      refine (AddMonoidAlgebra.lift_single _ _ _).trans ?_
      simp
    rw [h1, hu]
    simp⟩
  left_inv σ := by
    refine Subtype.ext ((AddMonoidAlgebra.lift K B ℤ).symm.injective (MonoidHom.ext_mint ?_))
    simp
  right_inv u := by
    refine Subtype.ext (Units.ext ?_)
    simp

/-- The roots of unity as points: the points with values in a `K`-algebra `B` of the fibre
product of the `n`-th power map of the multiplicative group over `K` and the unit section are
the units `u` of `B` with `uⁿ = 1`. -/
def pointsPullbackPowEquiv :
    ((Spec (.of B)).asOver (Spec (.of K)) ⟶
        (pullback (multiplicativeGroupPow K n) (unitHom (multiplicativeGroupOver K))).X) ≃
      {u : Bˣ // u ^ n = 1} :=
  (pointsPullbackUnitHomEquiv (multiplicativeGroupPow K n) _).trans
    ((kerPointsHopfSpecEquiv (powBialgHom K n) B).trans (algHomPowEquiv K n B))

end AlgebraicGeometry.GroupScheme

/-- The rational square roots of unity are `1` and `-1`. -/
theorem Rat.natCard_units_zpow_two : Nat.card {u : ℚˣ // u ^ (2 : ℤ) = 1} = 2 := by
  have h : {u : ℚˣ | u ^ (2 : ℤ) = 1} = {1, -1} := by
    ext u
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    rw [zpow_ofNat, ← Units.val_inj, ← Units.val_inj, ← Units.val_inj (b := -1)]
    push_cast
    exact sq_eq_one_iff
  change Nat.card {u : ℚˣ | u ^ (2 : ℤ) = 1} = 2
  rw [h, Nat.card_coe_set_eq, Set.ncard_pair]
  decide

/-- The only rational cube root of unity is `1`. -/
theorem Rat.natCard_units_zpow_three : Nat.card {u : ℚˣ // u ^ (3 : ℤ) = 1} = 1 := by
  rw [Nat.card_eq_one_iff_unique]
  refine ⟨⟨fun a b => Subtype.ext (Units.ext ?_)⟩, ⟨⟨1, one_zpow 3⟩⟩⟩
  have ha : (a.1 : ℚ) ^ 3 = 1 := by
    have := congrArg Units.val a.2
    simpa using this
  have hb : (b.1 : ℚ) ^ 3 = 1 := by
    have := congrArg Units.val b.2
    simpa using this
  exact (Odd.strictMono_pow (by decide : Odd 3)).injective (ha.trans hb.symm)

/-- There are three complex cube roots of unity. -/
theorem Complex.natCard_units_zpow_three : Nat.card {u : ℂˣ // u ^ (3 : ℤ) = 1} = 3 := by
  have e : {u : ℂˣ // u ^ (3 : ℤ) = 1} ≃ rootsOfUnity 3 ℂ :=
    Equiv.subtypeEquivRight fun u => by rw [_root_.mem_rootsOfUnity, zpow_ofNat]
  rw [Nat.card_congr e]
  exact Complex.card_rootsOfUnity 3
