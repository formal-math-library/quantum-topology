import Canon.LanglandsStatement.SatakeFunctor.AutomorphicFamily
import Canon.Lemmas.LanglandsTheory.Hecke.RootedTransport.Proofs.RootFamily
import Canon.Lemmas.LanglandsTheory.Hecke.RootedTransport.RunMaps
import Canon.Lemmas.LanglandsSpectral.HK.Family.OperationFibre
import Canon.Lemmas.LanglandsSpectral.HK.Proofs.SliceCriterion

/-!
# Forgetting roots commutes with transport

Chains with roots and chains form cofibred categories over operations and algebras.  Forgetting
roots commutes with transport along a map of operations up to a unique isomorphism, so it maps
slices of the one transport to slices of the other.

## Main definitions

* `LanglandsTheory.Hecke.chainBase`: the operation and the algebra of a chain;
* `LanglandsTheory.Hecke.forgetRoots`: forgetting roots over an operation;
* `LanglandsTheory.Hecke.forgetTransportIso`, `LanglandsTheory.Hecke.sliceForget`.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands LanglandsStatement LanglandsSpectral
  DerivedGeometry

namespace LanglandsTheory.Hecke

variable (k H : Type u) [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  (X : Over (Spec (CommRingCat.of k))) [IsProper X.hom]

/-- The operation and the algebra of a chain. -/
abbrev chainBase : ChainPoint.{u, u + 1} X (hopfGroup k H) ⥤ OperationWithAlgebra k :=
  ChainPoint.toOperation.prod' ChainPoint.toAlgebra

/-- Chains over an operation. -/
abbrev ChainFibre (ρ : FactorisationOperation.{u + 1}) : Type (u + 1) :=
  (chainBase k H X ⋙ CategoryTheory.Prod.fst _ _).Fiber ρ

/-- Chains with roots over an operation. -/
abbrev RootedFibre (ρ : FactorisationOperation.{u + 1}) : Type (u + 1) :=
  (RootedChainPoint.toBase k H X ⋙ CategoryTheory.Prod.fst _ _).Fiber ρ

variable {k H X}

/-- Transports of a morphism along equalities of objects compose. -/
theorem eqToHom_conj_comp {C : Type*} [Category C] {a a' b b₁ b₂ : C} (f : a' ⟶ b) (e : a = a')
    (e' : a = a') (h₁ : b = b₁) (h : b₁ = b₂) (h₂ : b = b₂) :
    (eqToHom e ≫ f ≫ eqToHom h₁) ≫ eqToHom h = eqToHom e' ≫ f ≫ eqToHom h₂ := by
  subst e h₁ h
  simp

/-- Transports there and back cancel. -/
theorem eqToHom_comp_back {C : Type*} [Category C] {a b : C} (h : a = b) (h' : b = a) :
    eqToHom h ≫ eqToHom h' = 𝟙 a :=
  (eqToHom_trans h h').trans (eqToHom_refl _ _)

omit [Algebra.FiniteType k H] in
/-- Morphisms over an operation lie over the identity of the operations. -/
theorem chainFibre_hom_operation {ρ : FactorisationOperation.{u + 1}} {a b : ChainFibre k H X ρ}
    (φ : a ⟶ b) : ChainPoint.Hom.operation φ.1 = eqToHom (a.2.trans b.2.symm) :=
  fiber_map_fst (chainBase k H X) φ

/-- The chain of a chain with roots over an operation. -/
abbrev forgetObj {ρ : FactorisationOperation.{u + 1}} (a : RootedFibre k H X ρ) :
    ChainFibre k H X ρ :=
  ⟨a.1.chain, a.2⟩

/-- The morphism of chains of a morphism over an operation. -/
def forgetMap {ρ : FactorisationOperation.{u + 1}} {a b : RootedFibre k H X ρ} (φ : a ⟶ b) :
    forgetObj a ⟶ forgetObj b :=
  ⟨(RootedChainPoint.toChain k H X).map φ.1, IsHomLift.of_fac' _ _ _ a.2 b.2
    ((fiber_map_fst (RootedChainPoint.toBase k H X) φ).trans
      (by simp; exact (eqToHom_trans _ _).symm))⟩

section Runs

variable {ρ : FactorisationOperation.{u + 1}}

/-- A run of the operation on a chain over it. -/
def runAt (c : ChainFibre k H X ρ) (D : RootSet ρ) : RootSet c.1.operation :=
  cast (congrArg RootSet c.2.symm) D

omit [Algebra.FiniteType k H] in
/-- Runs of one operation lie over each other along morphisms over it. -/
theorem isComap_runAt {a b : ChainFibre k H X ρ} (φ : a ⟶ b) (D : RootSet ρ) :
    RootSet.IsComap (ChainPoint.Hom.operation φ.1) (runAt a D) (runAt b D) := by
  have key : ∀ {σ τ : FactorisationOperation.{u + 1}} (e : σ = τ) (ha : ρ = σ) (hb : ρ = τ)
      (o : σ ⟶ τ), o = eqToHom e →
        RootSet.IsComap o (cast (congrArg RootSet ha) D) (cast (congrArg RootSet hb) D) := by
    rintro σ τ rfl rfl hb o rfl
    exact RootSet.isComap_id_iff.2 rfl
  exact key (a.2.trans b.2.symm) a.2.symm b.2.symm _ (chainFibre_hom_operation φ)

omit [Algebra.FiniteType k H] in
/-- A morphism over one operation has an invertible operation. -/
theorem isIso_operation {a b : ChainFibre k H X ρ} (φ : a ⟶ b) :
    IsIso (ChainPoint.Hom.operation φ.1) :=
  have key : ∀ {σ τ : FactorisationOperation.{u + 1}} {o : σ ⟶ τ} (e : σ = τ),
      o = eqToHom e → IsIso o := by
    rintro σ τ o rfl rfl
    exact inferInstanceAs (IsIso (𝟙 σ))
  key _ (chainFibre_hom_operation φ)

omit [Algebra.FiniteType k H] in
/-- A run over a run of the operation is that run. -/
theorem eq_runAt {a b : ChainFibre k H X ρ} (φ : a ⟶ b) (D : RootSet ρ)
    {E : RootSet b.1.operation}
    (h : RootSet.IsComap (ChainPoint.Hom.operation φ.1) (runAt a D) E) : E = runAt b D :=
  have := isIso_operation φ
  (eq_of_isComap h).trans (eq_of_isComap (isComap_runAt φ D)).symm

end Runs

variable
  (hR : ∀ (a : RootedChainPoint.{u, u + 1} k H X) {d : OperationWithAlgebra k}
    (f : (RootedChainPoint.toBase k H X).obj a ⟶ d),
    ∃ (b : RootedChainPoint.{u, u + 1} k H X) (φ : a ⟶ b),
      (RootedChainPoint.toBase k H X).IsHomLift f φ)
  (hR' : ∀ {a b c : RootedChainPoint.{u, u + 1} k H X} (φ : a ⟶ b) (g : a ⟶ c)
    (w : (RootedChainPoint.toBase k H X).obj b ⟶ (RootedChainPoint.toBase k H X).obj c),
    (RootedChainPoint.toBase k H X).map φ ≫ w = (RootedChainPoint.toBase k H X).map g →
      ∃! χ : b ⟶ c, (RootedChainPoint.toBase k H X).map χ = w ∧ φ ≫ χ = g)
  (hC : ∀ (a : ChainPoint.{u, u + 1} X (hopfGroup k H)) {d : OperationWithAlgebra k}
    (f : (chainBase k H X).obj a ⟶ d),
    ∃ (b : ChainPoint.{u, u + 1} X (hopfGroup k H)) (φ : a ⟶ b),
      (chainBase k H X).IsHomLift f φ)
  (hC' : ∀ {a b c : ChainPoint.{u, u + 1} X (hopfGroup k H)} (φ : a ⟶ b) (g : a ⟶ c)
    (w : (chainBase k H X).obj b ⟶ (chainBase k H X).obj c),
    (chainBase k H X).map φ ≫ w = (chainBase k H X).map g →
      ∃! χ : b ⟶ c, (chainBase k H X).map χ = w ∧ φ ≫ χ = g)

/-- **Forgetting roots over an operation.** -/
def forgetRoots (ρ : FactorisationOperation.{u + 1}) :
    (operationFibre (RootedChainPoint.toBase k H X) hR hR' ρ).toBasedCategory ⥤ᵇ
      (operationFibre (chainBase k H X) hC hC' ρ).toBasedCategory where
  obj a := forgetObj a
  map φ := forgetMap φ
  map_id _ := Subtype.ext rfl
  map_comp _ _ := Subtype.ext rfl
  w := rfl

section Comparison

variable {ρ σ : FactorisationOperation.{u + 1}} (f : ρ ⟶ σ)

/-- The map to the image of the chain with roots, on chains. -/
abbrev rootedTransportChain (a : RootedFibre k H X ρ) :
    a.1.chain ⟶ (transportObj (RootedChainPoint.toBase k H X) hR f a).1.chain :=
  (RootedChainPoint.toChain k H X).map (transportHom (RootedChainPoint.toBase k H X) hR f a)

/-- The map to the image lies over the map of operations. -/
theorem chainBase_map_rootedTransportChain (a : RootedFibre k H X ρ) :
    (chainBase k H X).map (rootedTransportChain hR f a) =
      (RootedChainPoint.toBase k H X).map (transportHom (RootedChainPoint.toBase k H X) hR f a) :=
  rfl

include hC' in
/-- The chain of the image is the image of the chain. -/
theorem exists_forgetTransportIso (a : RootedFibre k H X ρ) :
    ∃ e : forgetObj (transportObj (RootedChainPoint.toBase k H X) hR f a) ≅
        transportObj (chainBase k H X) hC f (forgetObj a),
      rootedTransportChain hR f a ≫ e.hom.1 = transportHom (chainBase k H X) hC f (forgetObj a) ∧
      (chainBase k H X).map e.hom.1 = Prod.mkHom
        (eqToHom ((transportObj (RootedChainPoint.toBase k H X) hR f a).2.trans
          (transportObj (chainBase k H X) hC f (forgetObj a)).2.symm))
        (eqToHom ((transportObj_snd (RootedChainPoint.toBase k H X) hR f a).symm.trans
          (transportObj_snd (chainBase k H X) hC f (forgetObj a)))) := by
  let R := transportObj (RootedChainPoint.toBase k H X) hR f a
  let C := transportObj (chainBase k H X) hC f (forgetObj a)
  let m := rootedTransportChain hR f a
  let l := transportHom (chainBase k H X) hC f (forgetObj a)
  have hm : (chainBase k H X).map m = _ := map_transportHom (RootedChainPoint.toBase k H X) hR f a
  have hl : (chainBase k H X).map l = _ := map_transportHom (chainBase k H X) hC f (forgetObj a)
  have hcancel : ∀ {x y z : ChainPoint.{u, u + 1} X (hopfGroup k H)} (φ : x ⟶ y) (χ χ' : y ⟶ z),
      (chainBase k H X).map χ = (chainBase k H X).map χ' → φ ≫ χ = φ ≫ χ' → χ = χ' :=
    fun {x y z} φ χ χ' h h' => (hC' φ (φ ≫ χ') ((chainBase k H X).map χ')
      ((chainBase k H X).map_comp _ _).symm).unique ⟨h, h'⟩ ⟨rfl, rfl⟩
  let w : (chainBase k H X).obj R.1.chain ⟶ (chainBase k H X).obj C.1 := Prod.mkHom
    (eqToHom (R.2.trans C.2.symm))
    (eqToHom ((transportObj_snd (RootedChainPoint.toBase k H X) hR f a).symm.trans
      (transportObj_snd (chainBase k H X) hC f (forgetObj a))))
  let w' : (chainBase k H X).obj C.1 ⟶ (chainBase k H X).obj R.1.chain := Prod.mkHom
    (eqToHom (C.2.trans R.2.symm))
    (eqToHom ((transportObj_snd (chainBase k H X) hC f (forgetObj a)).symm.trans
      (transportObj_snd (RootedChainPoint.toBase k H X) hR f a)))
  obtain ⟨χ, ⟨hχ, hmχ⟩, -⟩ := hC' m l w (by
    refine (congrArg (· ≫ w) hm).trans (Eq.trans ?_ hl.symm)
    exact (Prod.ext
      (eqToHom_conj_comp f a.2 a.2 R.2.symm (R.2.trans C.2.symm) C.2.symm)
      (eqToHom_trans (transportObj_snd (RootedChainPoint.toBase k H X) hR f a)
        ((transportObj_snd (RootedChainPoint.toBase k H X) hR f a).symm.trans
          (transportObj_snd (chainBase k H X) hC f (forgetObj a))))))
  obtain ⟨χ', ⟨hχ', hlχ⟩, -⟩ := hC' l m w' (by
    refine (congrArg (· ≫ w') hl).trans (Eq.trans ?_ hm.symm)
    exact (Prod.ext
      (eqToHom_conj_comp f a.2 a.2 C.2.symm (C.2.trans R.2.symm) R.2.symm)
      (eqToHom_trans (transportObj_snd (chainBase k H X) hC f (forgetObj a))
        ((transportObj_snd (chainBase k H X) hC f (forgetObj a)).symm.trans
          (transportObj_snd (RootedChainPoint.toBase k H X) hR f a)))))
  refine ⟨⟨⟨χ, IsHomLift.of_fac' _ _ _ R.2 C.2 ((congrArg Prod.fst hχ).trans
      ((eqToHom_trans R.2 C.2.symm).symm.trans
        (congrArg (eqToHom R.2 ≫ ·) (Category.id_comp (eqToHom C.2.symm)).symm)))⟩,
    ⟨χ', IsHomLift.of_fac' _ _ _ C.2 R.2 ((congrArg Prod.fst hχ').trans
      ((eqToHom_trans C.2 R.2.symm).symm.trans
        (congrArg (eqToHom C.2 ≫ ·) (Category.id_comp (eqToHom R.2.symm)).symm)))⟩,
    Subtype.ext ?_, Subtype.ext ?_⟩, hmχ, hχ⟩
  · change χ ≫ χ' = 𝟙 _
    refine hcancel m _ _ ?_ ?_
    · refine (((chainBase k H X).map_comp χ χ').trans (congrArg₂ (· ≫ ·) hχ hχ')).trans
        (Eq.trans ?_ ((chainBase k H X).map_id _).symm)
      exact Prod.ext (eqToHom_comp_back (R.2.trans C.2.symm) (C.2.trans R.2.symm))
        (eqToHom_comp_back ((transportObj_snd (RootedChainPoint.toBase k H X) hR f a).symm.trans
          (transportObj_snd (chainBase k H X) hC f (forgetObj a)))
          ((transportObj_snd (chainBase k H X) hC f (forgetObj a)).symm.trans
          (transportObj_snd (RootedChainPoint.toBase k H X) hR f a)))
    · exact ((Category.assoc m χ χ').symm.trans ((congrArg (· ≫ χ') hmχ).trans hlχ)).trans
        (Category.comp_id m).symm
  · change χ' ≫ χ = 𝟙 _
    refine hcancel l _ _ ?_ ?_
    · refine (((chainBase k H X).map_comp χ' χ).trans (congrArg₂ (· ≫ ·) hχ' hχ)).trans
        (Eq.trans ?_ ((chainBase k H X).map_id _).symm)
      exact Prod.ext (eqToHom_comp_back (C.2.trans R.2.symm) (R.2.trans C.2.symm))
        (eqToHom_comp_back ((transportObj_snd (chainBase k H X) hC f (forgetObj a)).symm.trans
          (transportObj_snd (RootedChainPoint.toBase k H X) hR f a))
          ((transportObj_snd (RootedChainPoint.toBase k H X) hR f a).symm.trans
          (transportObj_snd (chainBase k H X) hC f (forgetObj a))))
    · exact ((Category.assoc l χ' χ).symm.trans ((congrArg (· ≫ χ) hlχ).trans hmχ)).trans
        (Category.comp_id l).symm

/-- The comparison of the chain of the image with the image of the chain. -/
def forgetTransportIso (a : RootedFibre k H X ρ) :
    forgetObj (transportObj (RootedChainPoint.toBase k H X) hR f a) ≅
      transportObj (chainBase k H X) hC f (forgetObj a) :=
  (exists_forgetTransportIso hR hC hC' f a).choose

/-- The comparison is under the chain. -/
theorem transportHom_comp_forgetTransportIso (a : RootedFibre k H X ρ) :
    rootedTransportChain hR f a ≫ (forgetTransportIso hR hC hC' f a).hom.1 =
      transportHom (chainBase k H X) hC f (forgetObj a) :=
  (exists_forgetTransportIso hR hC hC' f a).choose_spec.1

/-- The comparison is natural. -/
theorem forgetTransportIso_naturality {a b : RootedFibre k H X ρ} (φ : a ⟶ b) :
    forgetMap ((operationTransport (RootedChainPoint.toBase k H X) hR hR' f).map φ) ≫
        (forgetTransportIso hR hC hC' f b).hom =
      (forgetTransportIso hR hC hC' f a).hom ≫
        (operationTransport (chainBase k H X) hC hC' f).map (forgetMap φ) := by
  refine Subtype.ext ?_
  let TR := operationTransport (RootedChainPoint.toBase k H X) hR hR' f
  let TC := operationTransport (chainBase k H X) hC hC' f
  have nR := (existsUnique_transportMap (RootedChainPoint.toBase k H X) hR hR' f φ).choose_spec.1
  have nC := (existsUnique_transportMap (chainBase k H X) hC hC' f (forgetMap φ)).choose_spec.1
  have sa := (exists_forgetTransportIso hR hC hC' f a).choose_spec
  have sb := (exists_forgetTransportIso hR hC hC' f b).choose_spec
  change (RootedChainPoint.toChain k H X).map (TR.map φ).1 ≫
      (forgetTransportIso hR hC hC' f b).hom.1 =
    (forgetTransportIso hR hC hC' f a).hom.1 ≫ (TC.map (forgetMap φ)).1
  have key : ∀ {x x₁ y₁ x₂ y₂ z : ChainPoint.{u, u + 1} X (hopfGroup k H)} (ta : x ⟶ x₁)
      (φ₁ : x₁ ⟶ y₁) (hb : y₁ ⟶ y₂) (ha : x₁ ⟶ x₂) (φ₂ : x₂ ⟶ y₂) (ta' : x ⟶ x₂)
      (ψ : x ⟶ z) (tb : z ⟶ y₁) (tb' : z ⟶ y₂),
      ta ≫ φ₁ = ψ ≫ tb → ta' ≫ φ₂ = ψ ≫ tb' → ta ≫ ha = ta' → tb ≫ hb = tb' →
      (chainBase k H X).map (φ₁ ≫ hb) = (chainBase k H X).map (ha ≫ φ₂) →
      φ₁ ≫ hb = ha ≫ φ₂ := by
    intro x x₁ y₁ x₂ y₂ z ta φ₁ hb ha φ₂ ta' ψ tb tb' e₁ e₂ e₃ e₄ e
    refine (hC' ta (ta ≫ ha ≫ φ₂) ((chainBase k H X).map (ha ≫ φ₂))
      ((chainBase k H X).map_comp _ _).symm).unique ⟨e, ?_⟩ ⟨rfl, rfl⟩
    rw [← Category.assoc, e₁, Category.assoc, e₄, ← e₂, ← e₃, Category.assoc]
  refine key (rootedTransportChain hR f a) _ _ _ _
    (transportHom (chainBase k H X) hC f (forgetObj a)) (forgetMap φ).1
    (rootedTransportChain hR f b) (transportHom (chainBase k H X) hC f (forgetObj b))
    (congrArg (fun m => (RootedChainPoint.toChain k H X).map m) nR.2) nC.2 sa.1 sb.1 ?_
  refine ((chainBase k H X).map_comp _ _).trans
    (Eq.trans (Prod.ext ?_ ?_) ((chainBase k H X).map_comp _ _).symm)
  · refine (congrArg₂ (· ≫ ·) (fiber_map_fst (RootedChainPoint.toBase k H X) (TR.map φ))
      (congrArg Prod.fst sb.2)).trans (Eq.trans ?_ (congrArg₂ (· ≫ ·) (congrArg Prod.fst sa.2)
        (fiber_map_fst (chainBase k H X) (TC.map (forgetMap φ)))).symm)
    exact (eqToHom_trans _
        ((TR.obj b).2.trans (TC.obj (forgetObj b)).2.symm)).trans
      (eqToHom_trans ((TR.obj a).2.trans (TC.obj (forgetObj a)).2.symm) _).symm
  · refine (congrArg₂ (· ≫ ·) (congrArg Prod.snd nR.1) (congrArg Prod.snd sb.2)).trans
      (Eq.trans ?_ (congrArg₂ (· ≫ ·) (congrArg Prod.snd sa.2) (congrArg Prod.snd nC.1)).symm)
    have conj : ∀ {A B A₁ B₁ A₂ B₂ : CommAlgCat.{u} k} (m : A ⟶ B) (ea : A = A₁) (eb : B = B₁)
        (ea' : A = A₂) (eb' : B = B₂) (ha : A₁ = A₂) (hb : B₁ = B₂),
        (eqToHom ea.symm ≫ m ≫ eqToHom eb) ≫ eqToHom hb =
          eqToHom ha ≫ eqToHom ea'.symm ≫ m ≫ eqToHom eb' := by
      intros
      subst_vars
      simp
    exact conj ((chainBase k H X).map (forgetMap φ).1).2
      (transportObj_snd (RootedChainPoint.toBase k H X) hR f a)
      (transportObj_snd (RootedChainPoint.toBase k H X) hR f b)
      (transportObj_snd (chainBase k H X) hC f (forgetObj a))
      (transportObj_snd (chainBase k H X) hC f (forgetObj b))
      ((transportObj_snd (RootedChainPoint.toBase k H X) hR f a).symm.trans
        (transportObj_snd (chainBase k H X) hC f (forgetObj a)))
      ((transportObj_snd (RootedChainPoint.toBase k H X) hR f b).symm.trans
        (transportObj_snd (chainBase k H X) hC f (forgetObj b)))

/-- **Forgetting roots on a slice of the transport.** -/
def sliceForget (v : RootedFibre k H X σ) :
    (sliceTotal (operationTransport (RootedChainPoint.toBase k H X) hR hR' f) v).toBasedCategory ⥤ᵇ
      (sliceTotal (operationTransport (chainBase k H X) hC hC' f)
        (forgetObj v)).toBasedCategory where
  obj z := (⟨forgetObj z.1, forgetMap z.2 ≫ (forgetTransportIso hR hC hC' f z.1).hom⟩ :
    ((operationTransport (chainBase k H X) hC hC' f).toFunctor ⋙
      coyoneda.obj (Opposite.op (forgetObj v))).Elements)
  map {z z'} χ := CategoryOfElements.homMk _ _ (forgetMap χ.1) (by
    change (forgetMap z.2 ≫ (forgetTransportIso hR hC hC' f z.1).hom) ≫
        (operationTransport (chainBase k H X) hC hC' f).map (forgetMap χ.1) =
      forgetMap z'.2 ≫ (forgetTransportIso hR hC hC' f z'.1).hom
    refine (Category.assoc _ _ _).trans (((congrArg (forgetMap z.2 ≫ ·)
      (forgetTransportIso_naturality hR hR' hC hC' f χ.1).symm).trans
        (Category.assoc _ _ _).symm).trans ?_)
    exact congrArg (· ≫ _) (Eq.trans (Subtype.ext rfl) (congrArg forgetMap χ.2)))
  map_id _ := Subtype.ext rfl
  map_comp _ _ := Subtype.ext rfl
  w := rfl

end Comparison

end LanglandsTheory.Hecke
