import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Strata.StalkBasis
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Dual.ConstantGerms
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.ConstantPresheaf
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Smooth.ConstantStalks

/-!
# The weights of sheaves whose stalks have a basis of global classes

If the stalks of an `ℓ`-adic sheaf have a basis of global sections, up to twists, then the sections
of a basis are eigenvectors of the Frobenius automorphisms of the stalk. So the weights of the sheaf
are those of the twists.

## Main results

* `FurtherNotions.WebsterWilliamson.IsStalkBasis.hasStalkWeights`
-/

open CategoryTheory Limits Opposite WebsterWilliamson QuotientStack TensorProduct
open _root_.StatementNotions.WebsterWilliamson

noncomputable section

namespace FurtherNotions.WebsterWilliamson

variable {R : Type} [CommRing R] {J : Type}

variable (R J) in
/-- The automorphisms of a free module that multiply the coordinates by units. -/
def coordinateAut : (J → Rˣ) →* Aut (ModuleCat.of R (J → R)) where
  toFun u := (LinearEquiv.piCongrRight fun i ↦ LinearEquiv.smulOfUnit (u i)).toModuleIso
  map_one' := by
    ext x i
    exact one_mul (x i)
  map_mul' u v := by
    ext x i
    exact mul_assoc _ _ (x i)

/-- The eigenvalues are the units. -/
theorem exists_eq_of_hasEigenvalue_coordinateAut [Fintype J] {K : Type} [Field K] [Algebra R K]
    {u : J → Rˣ} {α : K}
    (h : Module.End.HasEigenvalue (LinearMap.baseChange K (coordinateAut R J u).hom.hom) α) :
    ∃ i, algebraMap R K (u i) = α := by
  classical
  obtain ⟨i, hi⟩ := exists_withEigenvalue_of_total (α := α) (X := ⟨_, (coordinateAut R J u).hom⟩)
    (Y := fun i : J ↦ ⟨ModuleCat.of R R, (scalarAut (ModuleCat.of R R) (u i)).hom⟩)
    (fun i ↦ ⟨ModuleCat.ofHom (LinearMap.proj i), ModuleCat.hom_ext (LinearMap.ext fun x ↦ rfl)⟩)
    (fun i ↦ ModuleCat.ofHom (LinearMap.single R (fun _ ↦ R) i))
    (ModuleCat.hom_ext (LinearMap.ext fun x ↦ by
      rw [ModuleCat.hom_sum, LinearMap.sum_apply]
      exact Finset.univ_sum_single (M := fun _ : J ↦ R) x)) h
  exact ⟨i, hasEigenvalue_scalarAut_iff.1 hi⟩

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  {ℓ : ℕ} {ι : Type} {u : ι → Rˣ}

variable (R ℓ) in
/-- The automorphism of the quotients of a free module that multiplies the coordinates by units. -/
def adicAut (u : J → Rˣ) : Aut ((Weil.adicSystem ℓ).obj (ModuleCat.of R (J → R))) :=
  (Weil.adicSystem ℓ).mapIso (coordinateAut R J u)

theorem adicAut_zpow (u : J → Rˣ) (n : ℤ) : adicAut R ℓ u ^ n = adicAut R ℓ (u ^ n) :=
  (map_zpow ((Weil.adicSystem ℓ).mapAut _) _ _).symm.trans
    (congrArg _ (map_zpow (coordinateAut R J) _ _).symm)

/-- The combinations of the sections are a map of a constant sheaf. -/
theorem IsStalkBasis.exists_constantHom [Algebra.IsAlgebraic k F] {G : Charts.WeilSheaf S F R}
    {s : ι → ∀ p : Chart S F, G.obj.obj (op p)}
    {N : ∀ {p : Chart S F}, PrimeSpectrum p.ring → Finset ι}
    (h : IsStalkBasis ℓ G u s N) (J : Finset ι) :
    ∃ g : locallyConstantSheaf F _ (adicAut R ℓ fun i : J ↦ u i) ∅ ⟶ G,
      ∀ (p : Chart S F) (x : J → R), g.hom.app (op p)
        (LocallyConstant.const (p.locus ∅) ((1 : R ⧸ Ideal.span {(ℓ : R)} ^ p.level) ⊗ₜ[R] x)) =
          ∑ i, x i • s i p := by
  let a (p : Chart S F) :
      (R ⧸ Ideal.span {(ℓ : R)} ^ p.level) ⊗[R] (J → R) →ₗ[R] G.obj.obj (op p) :=
    TensorProduct.lift (Submodule.liftQ _ (LinearMap.toSpanSingleton R _
      (Fintype.linearCombination R fun i : J ↦ s i p)) fun x hx ↦ by
        rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hx
        obtain ⟨y, rfl⟩ := hx
        refine LinearMap.ext fun v ↦ ?_
        rw [mul_comm]
        exact (mul_smul _ _ _).trans ((congrArg (y • ·) (h.smul_eq_zero _)).trans (smul_zero y)))
  let b : constantPresheaf S F _ (adicAut R ℓ fun i : J ↦ u i) ⟶ G.obj :=
    { app p := ModuleCat.ofHom (a p.unop)
      naturality p q f := by
        refine ModuleCat.hom_ext (TensorProduct.ext' fun x y ↦ ?_)
        obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
        let t (p : (Chart S F)ᵒᵖ) := Ideal.Quotient.mk (Ideal.span {(ℓ : R)} ^ p.unop.level) x
        have h₁ : valueMap _ (adicAut R ℓ fun i : J ↦ u i) f.unop (t p ⊗ₜ[R] y) =
            t q ⊗ₜ[R] fun i : J ↦ ((u i ^ f.unop.power : Rˣ) : R) * y i :=
          congr(($(adicAut_zpow (ℓ := ℓ) (fun i : J ↦ u i) f.unop.power)).hom.app _ (t q ⊗ₜ[R] y))
        refine (congrArg (a q.unop) h₁).trans ?_
        change x • ∑ i : J, (((u i ^ f.unop.power : Rˣ) : R) * y i) • s i q.unop =
          G.obj.map f (x • ∑ i : J, y i • s i p.unop)
        rw [map_smul, _root_.map_sum]
        refine congrArg (x • ·) (Finset.sum_congr rfl fun i _ ↦ ?_)
        rw [map_smul, mul_comm, mul_smul]
        exact congrArg (y i • ·) (h.map_eq f.unop i).symm }
  obtain ⟨g, hg⟩ := (bijective_constantHom _ _ _).2 b
  exact ⟨g, fun p x ↦ congr(($hg).app (op p)
    ((1 : R ⧸ Ideal.span {(ℓ : R)} ^ p.level) ⊗ₜ[R] x)).trans (one_smul R (∑ i, x i • s i p))⟩

/-- The stalks at a point are those of a constant sheaf. -/
theorem IsStalkBasis.exists_isIso_memberStalk [IsAlgClosure k F] {G : Charts.WeilSheaf S F R}
    {s : ι → ∀ p : Chart S F, G.obj.obj (op p)}
    {N : ∀ {p : Chart S F}, PrimeSpectrum p.ring → Finset ι} (h : IsStalkBasis ℓ G u s N)
    (P : GeometricPoint S F) :
    ∃ g : Weil.constantSystem S F (adicAut R ℓ fun i : N (p := P.scheme.toChart 0) P.prime ↦ u i) ⟶
      (toSystem S F R).obj G, ∀ m, IsIso ((memberStalk P.toPoint m).map g) := by
  let J := N (p := P.scheme.toChart 0) P.prime
  obtain ⟨g, hg⟩ := h.exists_constantHom J
  refine ⟨(toSystemConstantIso _).inv ≫ (toSystem S F R).map g, fun m ↦ ?_⟩
  let K := levelSheaf G m.unop
  have hN {Q : GeometricPoint S F} (f : Q ⟶ P) : N (p := Q.scheme.toChart m.unop) Q.prime = J :=
    (h.comap_eq (LisseEtale.chartMap (𝟙 Q.scheme) (Nat.zero_le m.unop)) Q.prime).trans
      ((h.comap_eq (LisseEtale.chartMap f.1 (le_refl 0)) Q.prime).symm.trans
        (congrArg (N (p := P.scheme.toChart 0)) (GeometricPoint.comap_prime f)))
  let γ := constantGerms (adicAut R ℓ fun i : J ↦ u i) ∅ P
  let δ := (memberStalk P.toPoint m).map ((toSystem S F R).map g)
  let t (p : Chart S F) (a : ι → R) : G.obj.obj (op p) := ∑ i ∈ J, a i • s i p
  have key (a : ι → R) :
      δ (γ.app m ((1 : R ⧸ Ideal.span {(ℓ : R)} ^ m.unop) ⊗ₜ[R] fun i : J ↦ a i)) =
        germ K (𝟙 P) (t (P.scheme.toChart m.unop) a) :=
    (germ_app (((toSystem S F R).map g).hom.f.app m) (𝟙 P) _).symm.trans
      (congrArg (germ K (𝟙 P)) ((hg (P.scheme.toChart m.unop) _).trans
        (Finset.sum_coe_sort J fun i ↦ a i • s i (P.scheme.toChart m.unop))))
  have h₁ : IsIso γ := isIso_constantGerms _ fun _ h ↦ h.elim
  have h₂ : IsIso (γ.app m ≫ δ) := by
    refine (ConcreteCategory.isIso_iff_bijective _).2
      ⟨(injective_iff_map_eq_zero _).2 fun v hv ↦ ?_, fun x ↦ ?_⟩
    · obtain ⟨x, rfl⟩ : ∃ x : J → R, (1 : R ⧸ Ideal.span {(ℓ : R)} ^ m.unop) ⊗ₜ[R] x = v :=
        ((quotTensorEquivQuotSMul (J → R) _).symm.surjective.comp (Submodule.mkQ_surjective _)) v
      obtain ⟨a, rfl⟩ : ∃ a : ι → R, (fun i : J ↦ a i) = x :=
        ⟨_, funext (Subtype.val_injective.extend_apply x 0)⟩
      have h₂ := h.vanishesAt_iff (p := P.scheme.toChart m.unop) a P.prime
      rw [hN (𝟙 P)] at h₂
      choose! b hb using h₂.1 ((vanishesAt_levelSheaf_iff _ _).1
        ((germ_eq_zero_iff K (𝟙 P) _).1 ((key a).symm.trans hv)))
      have h₃ : (ℓ : R) ^ m.unop • (1 : R ⧸ Ideal.span {(ℓ : R)} ^ m.unop) = 0 := by
        rw [Ideal.span_singleton_pow, Algebra.smul_def, mul_one]
        exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _)
      rw [show (fun i : J ↦ a i) = (ℓ : R) ^ m.unop • fun i : J ↦ b i from
        funext fun i ↦ hb i i.2, ← smul_tmul, h₃]
      exact zero_tmul _ _
    · obtain ⟨Q, f, x, rfl⟩ := exists_germ_eq x
      have h₂ := h.exists_vanishesAt (p := Q.scheme.toChart m.unop) x Q.prime
      rw [hN f] at h₂
      obtain ⟨a, ha⟩ := h₂
      have h₃ := (germ_eq_zero_iff K f _).2 ((vanishesAt_levelSheaf_iff _ _).2 ha)
      have h₄ : G.obj.map ((LisseEtale.charts S F m.unop).map f.1).op
          (t (P.scheme.toChart m.unop) a) = t (Q.scheme.toChart m.unop) a :=
        (h.map_sum ((LisseEtale.charts S F m.unop).map f.1) a J).trans (Finset.sum_congr rfl
          fun i _ ↦ congrArg (· • s i _)
            ((congrArg (a i * Units.val ·) (zpow_zero (u i))).trans (mul_one _)))
      have h₅ := (congrArg (germ K (f ≫ 𝟙 P)) h₄).symm.trans
        (germ_map K f (𝟙 P) (t (P.scheme.toChart m.unop) a))
      rw [Category.comp_id] at h₅
      exact ⟨_, (key a).trans (h₅.symm.trans
        (sub_eq_zero.1 (((germ K f).hom.map_sub x _).symm.trans h₃)).symm)⟩
  have : IsIso δ := .of_isIso_comp_left (γ.app m) δ
  rw [Functor.map_comp]
  infer_instance

variable [Fact ℓ.Prime] {E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])}
  [FiniteDimensional ℚ_[ℓ] E] {U : Set ℤ}

/-- The weights of the sheaf are those of the twists of the sections of its bases. -/
theorem IsStalkBasis.hasStalkWeights [IsAlgClosure k F] {G : Charts.WeilSheaf S F (IntegerRing E)}
    {u : ι → (IntegerRing E)ˣ} {s : ι → ∀ p : Chart S F, G.obj.obj (op p)}
    {N : ∀ {p : Chart S F}, PrimeSpectrum p.ring → Finset ι} (h : IsStalkBasis ℓ G u s N)
    (hu : ∀ {p : Chart S F} (T : PrimeSpectrum p.ring), ∀ i ∈ N T, ∃ v ∈ U,
      IsWeilNumber (Nat.card k) v
        (algebraMap (IntegerRing E) (AlgebraicClosure (FractionRing (IntegerRing E))) (u i))) :
    HasStalkWeights ((toSystem S F _).obj G) U := by
  intro P n f hn α hα
  obtain ⟨g, hg⟩ := h.exists_isIso_memberStalk P
  have := isIso_systemStalk_map f g hg
  let e := (mapEndomorphism lim).mapIso (asIso ((systemStalk f).map g))
  have := isAdicComplete_integerRing E (N (p := P.scheme.toChart 0) P.prime → IntegerRing E)
  refine hasStalkWeights_constantSystem (ℓ := ℓ) (coordinateAut _ _ _) (fun β hβ ↦ ?_) P n f hn α
    (((withEigenvalue α).prop_iff_of_iso e).2 hα)
  obtain ⟨i, rfl⟩ := exists_eq_of_hasEigenvalue_coordinateAut hβ
  exact hu _ i i.2

end FurtherNotions.WebsterWilliamson
