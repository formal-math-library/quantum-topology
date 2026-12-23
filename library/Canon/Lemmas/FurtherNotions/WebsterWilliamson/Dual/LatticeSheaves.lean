import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Adic.LatticeSheaves
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Dual.PureExtensions
import Mathlib.CategoryTheory.Monoidal.Linear
import Mathlib.LinearAlgebra.Charpoly.BaseChange

/-!
# The weights of constant sheaves of any finite rank

Let `N` be a free module of finite rank over the ring of integers of an `ℓ`-adic field, with an
automorphism `A`. If the eigenvalues of `A` lie in the ring, then the constant `ℓ`-adic sheaf with
stalk `N` and geometric Frobenius automorphism `A` is built from constant sheaves of rank one by
finite sums and extensions.

## Main results

* `FurtherNotions.WebsterWilliamson.latticeSheaf_induction`: a property of sheaves that is stable under
  finite sums and extensions.
* `FurtherNotions.WebsterWilliamson.hasPointwiseWeights_lattice`: the weights of the sheaf, if the
  eigenvalues of `A` have the same weight.
* `FurtherNotions.WebsterWilliamson.hasDualEigenvalues_lattice`: the weights of its dual.
-/

open CategoryTheory DerivedCategory Limits MonoidalCategory Polynomial WebsterWilliamson
  WebsterWilliamson.QuotientStack StatementNotions.WebsterWilliamson

noncomputable section

namespace FurtherNotions.WebsterWilliamson

/-- The product of the differences of an endomorphism and some scalars. -/
abbrev productSub {R N : Type*} [CommRing R] [AddCommGroup N] [Module R N] (A : Module.End R N)
    (l : List Rˣ) : Module.End R N :=
  (l.map fun u : Rˣ ↦ A - algebraMap R (Module.End R N) u).prod

/-- If the characteristic polynomial of an automorphism splits, then such a product vanishes. -/
theorem exists_productSub_eq_zero {R : Type*} [CommRing R] [IsDomain R] {N : ModuleCat R}
    [Module.Free R N] [Module.Finite R N] {A : Aut N} (h : A.hom.hom.charpoly.Splits) :
    ∃ l : List Rˣ, productSub A.hom.hom l = 0 ∧ ∀ u ∈ l, A.hom.hom.charpoly.IsRoot u := by
  have h₀ (a : R) (ha : A.hom.hom.charpoly.IsRoot a) : IsUnit a := by
    have h₁ : IsUnit (LinearMap.det A.hom.hom) := A.toLinearEquiv.isUnit_det'
    rw [LinearMap.det_eq_sign_charpoly_coeff] at h₁
    refine isUnit_of_dvd_unit ?_ (isUnit_of_mul_isUnit_right h₁)
    simpa [ha.eq_zero, coeff_zero_eq_eval_zero] using sub_dvd_eval_sub a 0 A.hom.hom.charpoly
  obtain ⟨l, hl⟩ := Quot.exists_rep A.hom.hom.charpoly.roots
  have hl' (a) (ha : a ∈ l) : A.hom.hom.charpoly.IsRoot a :=
    isRoot_of_mem_roots (hl ▸ Multiset.mem_coe.2 ha)
  lift l to List Rˣ using fun a ha ↦ h₀ a (hl' a ha)
  refine ⟨l, ?_, fun u hu ↦ hl' _ (List.mem_map_of_mem hu)⟩
  have h₂ := LinearMap.aeval_self_charpoly A.hom.hom
  rw [h.eq_prod_roots_of_monic (LinearMap.charpoly_monic _), ← hl] at h₂
  rw [← h₂]
  change _ = aeval A.hom.hom (Multiset.map _ (l.map Units.val : Multiset R)).prod
  simp [productSub, map_list_prod, Function.comp_def]

/-- On the range of one factor, the product of the others vanishes. -/
theorem productSub_apply_range {R N : Type*} [CommRing R] [AddCommGroup N] [Module R N]
    {A : Module.End R N} {u : Rˣ} {l : List Rˣ} (h : productSub A (u :: l) = 0) (x : N) :
    productSub A l ((A - algebraMap R (Module.End R N) u) x) = 0 := by
  have hc : Commute (productSub A l) (A - algebraMap R (Module.End R N) u) :=
    .list_prod_left _ _ fun _ h ↦ by
      obtain ⟨w, -, rfl⟩ := List.mem_map.1 h
      exact ((Commute.refl A).sub_right (Algebra.commute_algebraMap_right _ _)).sub_left
        (Algebra.commute_algebraMap_left _ _)
  exact congr($(hc.eq.trans h) x)

/-- The kernel and the range of one factor are lattices as well, and they split. -/
theorem exists_splitting {R : Type} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
    {N : ModuleCat.{0} R} [Module.Free R N] [Module.Finite R N] {A : Aut N} {u : Rˣ} {l : List Rˣ}
    (hA : productSub A.hom.hom (u :: l) = 0) :
    ∃ (N₁ N₃ : ModuleCat.{0} R) (A₃ : Aut N₃) (f : N₁ ⟶ N) (g : N ⟶ N₃) (w : f ≫ g = 0),
      (Module.Free R N₁ ∧ Module.Finite R N₁) ∧ (Module.Free R N₃ ∧ Module.Finite R N₃) ∧
        productSub A₃.hom.hom l = 0 ∧ (scalarAut N₁ u).hom ≫ f = f ≫ A.hom ∧
          A.hom ≫ g = g ≫ A₃.hom ∧ Nonempty (ShortComplex.mk f g w).Splitting := by
  let B : Module.End R N := A.hom.hom - algebraMap R (Module.End R N) u
  have hAB (x : N) : A.hom (B x) = B (A.hom x) := by simp [B]
  have hB : (LinearMap.range B).map A.toLinearEquiv.toLinearMap = LinearMap.range B := by
    refine le_antisymm ?_ fun y ↦ ?_
    · rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
      exact ⟨_, (hAB x).symm⟩
    · rintro ⟨x, rfl⟩
      exact ⟨_, ⟨A.toLinearEquiv.symm x, rfl⟩,
        (hAB _).trans (congrArg B (A.toLinearEquiv.apply_symm_apply x))⟩
  let A₃ := A.toLinearEquiv.ofSubmodules _ _ hB
  have h₃ (l : List Rˣ) (y : LinearMap.range B) :
      (productSub A₃.toLinearMap l y).1 = productSub A.hom.hom l y := by
    induction l with
    | nil => rfl
    | cons u l ih => exact congrArg (A.hom.hom - algebraMap R (Module.End R N) u) ih
  let T : ShortComplex (ModuleCat.{0} R) :=
    .mk (ModuleCat.ofHom (LinearMap.ker B).subtype) (ModuleCat.ofHom B.rangeRestrict)
      (ModuleCat.hom_ext (LinearMap.ext fun x ↦ Subtype.ext x.2))
  have hT : T.Exact := by
    refine (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact T).2 fun x ↦
      ⟨fun h ↦ ⟨⟨x, congrArg Subtype.val h⟩, rfl⟩, ?_⟩
    rintro ⟨y, rfl⟩
    exact Subtype.ext y.2
  have : Mono T.f := (ModuleCat.mono_iff_injective _).2 Subtype.val_injective
  have : Epi T.g := (ModuleCat.epi_iff_surjective _).2 B.surjective_rangeRestrict
  refine ⟨_, _, A₃.toModuleIso, T.f, T.g, T.zero, ⟨inferInstance, inferInstance⟩,
    ⟨inferInstance, inferInstance⟩, LinearMap.ext ?_, ?_, ?_,
      ⟨(ShortComplex.ShortExact.mk hT).splittingOfProjective⟩⟩
  · rintro ⟨_, x, rfl⟩
    exact Subtype.ext ((h₃ l _).trans (productSub_apply_range hA x))
  · exact ModuleCat.hom_ext (LinearMap.ext fun x ↦ (sub_eq_zero.1 x.2).symm)
  · exact ModuleCat.hom_ext (LinearMap.ext fun x ↦ Subtype.ext (hAB x).symm)

section

variable {ℓ : ℕ} {R : Type} [CommRing R]

instance : (Weil.adicSystem (R := R) ℓ).Additive where
  map_add := NatTrans.ext (funext fun _ ↦ MonoidalPreadditive.whiskerLeft_add ..)

variable (ℓ R) in
/-- The quotients of the ring itself. -/
def adicSystemUnitIso : (Weil.adicSystem ℓ).obj (𝟙_ _) ≅ adicQuotients ℓ R :=
  Functor.isoWhiskerLeft (adicQuotients ℓ R) (rightUnitorNatIso _)

end

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] {ℓ : ℕ} {R : Type} [CommRing R]

theorem mapIso_hom_comp {C D : Type*} [Category* C] [Category* D] (G : C ⥤ D) {N M : C} {A : Aut N}
    {B : Aut M} {f : N ⟶ M} (h : A.hom ≫ f = f ≫ B.hom) :
    (G.mapIso A : Aut (G.obj N)).hom ≫ G.map f = G.map f ≫ (G.mapIso B : Aut (G.obj M)).hom :=
  (G.map_comp _ _).symm.trans ((congrArg G.map h).trans (G.map_comp _ _))

/-- An extension of lattices gives an extension of sheaves. -/
theorem exists_shortExact_latticeSheaf {T : ShortComplex (ModuleCat.{0} R)} (s : T.Splitting)
    {A₁ : Aut T.X₁} {A₂ : Aut T.X₂} {A₃ : Aut T.X₃} (hf : A₁.hom ≫ T.f = T.f ≫ A₂.hom)
    (hg : A₂.hom ≫ T.g = T.g ≫ A₃.hom) (Z : Set (SemiInvariant S)) :
    ∃ (f : latticeSheaf F ℓ A₁ Z ⟶ latticeSheaf F ℓ A₂ Z)
      (g : latticeSheaf F ℓ A₂ Z ⟶ latticeSheaf F ℓ A₃ Z) (w : f ≫ g = 0),
        (ShortComplex.mk f g w).ShortExact := by
  have h (m) := (s.map (Weil.adicSystem ℓ ⋙ (evaluation _ _).obj m)).shortExact
  exact ⟨_, _, shortExact_locallyConstantMap (mapIso_hom_comp _ hf) (mapIso_hom_comp _ hg)
    (fun m ↦ (h m).moduleCat_injective_f)
      (fun m ↦ (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1 (h m).exact)
        (fun m ↦ (h m).moduleCat_surjective_g) Z⟩

section

variable [IsDomain R] {P : ObjectProperty (WeilSystem S F R)} {Z : Set (SemiInvariant S)}
  (hs : ∀ {V : WeilSystem S F R} {ι : Type} [Fintype ι] {Y : ι → WeilSystem S F R}
    (p : ∀ i, V ⟶ Y i) (q : ∀ i, Y i ⟶ V), ∑ i, p i ≫ q i = 𝟙 V → (∀ i, P (Y i)) → P V)

include hs

/-- The case where the geometric Frobenius automorphism is a scalar. Then the sheaf is a sum of
sheaves of rank one. -/
theorem prop_latticeSheaf_of_scalar {N : ModuleCat.{0} R} [Module.Free R N] [Module.Finite R N]
    {A : Aut N} {u : Rˣ} (hA : A.hom = (u : R) • 𝟙 N) (hu : Nontrivial N → P ((toSystem S F R).obj
      (locallyConstantSheaf F (adicQuotients ℓ R) (scalarAut _ u) Z))) :
    P ((toSystem S F R).obj (latticeSheaf F ℓ A Z)) := by
  let Q := Weil.adicSystem (R := R) ℓ
  let e := adicSystemUnitIso ℓ R
  let G := toSystem S F R
  let b := Module.Free.chooseBasis R N
  let f (i) : N ⟶ 𝟙_ _ := ModuleCat.ofHom (b.coord i)
  let g (i) : 𝟙_ _ ⟶ N := ModuleCat.ofHom (LinearMap.toSpanSingleton _ N (b i))
  have hfg : ∑ i, f i ≫ g i = 𝟙 N := ModuleCat.hom_ext (LinearMap.ext fun x ↦ by
    simp only [ModuleCat.hom_sum, LinearMap.sum_apply]
    exact b.sum_repr x)
  have hθ : Q.mapIso A = scalarAut _ u := Iso.ext ((congrArg Q.map hA).trans
    (NatTrans.ext (funext fun _ ↦ (MonoidalLinear.whiskerLeft_smul ..).trans
      (congrArg ((u : R) • ·) (whiskerLeft_id ..)))))
  rw [latticeSheaf, hθ]
  refine hs (fun i ↦ G.map (locallyConstantMap F
    (scalarAut_hom_comp u (Q.map (f i) ≫ e.hom)) Z)) (fun i ↦ G.map (locallyConstantMap F
      (scalarAut_hom_comp u (e.inv ≫ Q.map (g i))) Z)) ?_ fun i ↦ hu ⟨b i, 0, b.ne_zero i⟩
  have h : ∑ i, (Q.map (f i) ≫ e.hom) ≫ e.inv ≫ Q.map (g i) = 𝟙 (Q.obj N) := by
    simp only [Category.assoc, e.hom_inv_id_assoc, ← Q.map_comp, ← Q.map_sum, hfg, Q.map_id]
  have h' : locallyConstantMap F (scalarAut_hom_comp u (𝟙 (Q.obj N))) Z = 𝟙 _ :=
    ObjectProperty.hom_ext _ (NatTrans.ext (funext fun _ ↦ rfl))
  simp only [← G.map_comp, ← G.map_sum]
  rw [locallyConstantMap_comp_eq_sum Z _ _ h (scalarAut_hom_comp u _), h', G.map_id]

/-- A property that is stable under finite sums and extensions holds for a constant sheaf of any
finite rank, if it holds for those of rank one for the eigenvalues of the geometric Frobenius
automorphism. -/
theorem latticeSheaf_induction [IsPrincipalIdealRing R]
    (hT : ∀ {T : ShortComplex (WeilSystem S F R)}, T.ShortExact → P T.X₁ → P T.X₃ → P T.X₂)
    {l : List Rˣ} (hl : ∀ u ∈ l, P ((toSystem S F R).obj
      (locallyConstantSheaf F (adicQuotients ℓ R) (scalarAut _ u) Z)))
    {N : ModuleCat.{0} R} [Module.Free R N] [Module.Finite R N] {A : Aut N}
    (hA : productSub A.hom.hom l = 0) : P ((toSystem S F R).obj (latticeSheaf F ℓ A Z)) := by
  induction l generalizing N with
  | nil =>
    have : Subsingleton N := ⟨fun x y ↦ sub_eq_zero.1 congr($hA (x - y))⟩
    exact prop_latticeSheaf_of_scalar hs (u := 1) (ModuleCat.hom_ext (LinearMap.ext fun _ ↦
      Subsingleton.elim _ _)) fun h ↦ (not_subsingleton N this).elim
  | cons u l ih =>
    obtain ⟨N₁, N₃, A₃, f, g, w, ⟨_, _⟩, ⟨_, _⟩, h₃, hf, hg, ⟨s⟩⟩ := exists_splitting hA
    obtain ⟨f, g, w, h⟩ := exists_shortExact_latticeSheaf (F := F) (ℓ := ℓ) s hf hg Z
    have h₁ : P ((toSystem S F R).obj (latticeSheaf F ℓ (scalarAut N₁ u : Aut N₁) Z)) :=
      prop_latticeSheaf_of_scalar hs rfl fun _ ↦ hl u (List.mem_cons_self ..)
    have h₂ : P ((toSystem S F R).obj (latticeSheaf F ℓ A₃ Z)) :=
      ih (fun u hu ↦ hl u (List.mem_cons_of_mem _ hu)) h₃
    exact hT (h.map_of_exact (toSystem S F R)) h₁ h₂

end

variable {F : Type} [Field F] [Algebra k F] [IsAlgClosure k F] {ℓ : ℕ} [Fact ℓ.Prime]
  {E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])} [FiniteDimensional ℚ_[ℓ] E] {v : ℤ}
  {Z : Set (SemiInvariant S)} {l : List (IntegerRing E)ˣ}
  (hl : ∀ u ∈ l, IsWeilNumber (Nat.card k) v
    (algebraMap (IntegerRing E) (AlgebraicClosure (FractionRing (IntegerRing E))) u))
  {N : ModuleCat.{0} (IntegerRing E)} [Module.Free (IntegerRing E) N]
  [Module.Finite (IntegerRing E) N] {A : Aut N} (hA : productSub A.hom.hom l = 0)

include hl hA

/-- **The weights of a constant sheaf of any finite rank** are those of the eigenvalues of the
geometric Frobenius automorphism. -/
theorem hasPointwiseWeights_lattice (hZ : Z.Finite) :
    HasPointwiseWeights ((toSystem S F _).obj (latticeSheaf F ℓ A Z)) {v} :=
  latticeSheaf_induction (P := fun V ↦ HasPointwiseWeights V {v}) HasPointwiseWeights.of_total
    hasPointwiseWeights_of_shortExact (fun u hu ↦ by
      have h := hasStalkWeights_constant (F := F) hZ (hl u hu) 0 0
      rw [add_zero, add_zero] at h
      let G := toSystem S F (IntegerRing E)
      exact (h.hasPointwiseWeights (Set.mem_singleton _)).of_iso
        ((singleFunctorCompHomologyFunctorIso _ 0).symm.app _ ≪≫ (Plus.homologyFunctor _ 0).mapIso
          ((singlePlusIso G).symm.app _ ≪≫ G.mapDerivedPlus.mapIso
            ((shiftFunctorZero _ ℤ).symm.app _)))) hA

/-- **The dual of a constant sheaf of any finite rank**, if the eigenvalues of the geometric
Frobenius automorphism have the same weight. -/
theorem hasDualEigenvalues_lattice [NeZero (ℓ : k)] (hZ : HasSmoothZeros Z) :
    HasDualEigenvalues v ((toSystem S F _).obj (latticeSheaf F ℓ A Z)) :=
  latticeSheaf_induction (P := HasDualEigenvalues v) HasDualEigenvalues.of_total
    HasDualEigenvalues.of_shortExact (fun u hu ↦ hasDualEigenvalues_constant hZ (hl u hu)) hA

end FurtherNotions.WebsterWilliamson
