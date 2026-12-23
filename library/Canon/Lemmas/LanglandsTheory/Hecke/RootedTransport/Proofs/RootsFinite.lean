import Canon.Lemmas.LanglandsTheory.Hecke.RootedTransport.Proofs.RunLines
import Canon.Lemmas.LanglandsTheory.Hecke.RootedTransport.SliceSolutions

/-!
# Chains with given roots on a slice have an initial one

On a slice of the transport of chains with roots, the points whose runs have given roots of their
relative determinants have an initial one, finite over the point of the slice of chains.

## Main results

* `LanglandsTheory.Hecke.isFiniteAt_sliceRoots`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands LanglandsStatement LanglandsSpectral
  DerivedGeometry
open scoped TensorProduct

namespace LanglandsTheory.Hecke

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]

/-- A morphism of chains over the identity of the operation. -/
def fibreHom {ρ : FactorisationOperation.{u + 1}} {a b : ChainFibre k H X ρ} (φ : a.1 ⟶ b.1)
    (h : ChainPoint.Hom.operation φ = eqToHom (a.2.trans b.2.symm)) : a ⟶ b :=
  ⟨φ, IsHomLift.of_fac' _ _ _ a.2 b.2 (h.trans ((eqToHom_trans a.2 b.2.symm).symm.trans
    (congrArg (eqToHom a.2 ≫ ·) (Category.id_comp (eqToHom b.2.symm)).symm)))⟩

/-- A morphism of chains with roots over the identity of the operation. -/
def rootedFibreHom {ρ : FactorisationOperation.{u + 1}} {a b : RootedFibre k H X ρ}
    (φ : a.1 ⟶ b.1)
    (h : (RootedChainPoint.Hom.chain φ).operation = eqToHom (a.2.trans b.2.symm)) : a ⟶ b :=
  ⟨φ, IsHomLift.of_fac' _ _ _ a.2 b.2 (h.trans ((eqToHom_trans a.2 b.2.symm).symm.trans
    (congrArg (eqToHom a.2 ≫ ·) (Category.id_comp (eqToHom b.2.symm)).symm)))⟩

/-- A map that is a transport along an equality is invertible. -/
theorem isIso_of_hom_eq_eqToHom {C : Type*} [Category C] {a b : C} {o : a ⟶ b} {e : a = b}
    (h : o = eqToHom e) : IsIso o := by
  subst e h
  exact inferInstanceAs (IsIso (𝟙 a))

/-- A second factor over an equality lies over one. -/
theorem eq_eqToHom_of_comp {C : Type*} [Category C] {a b c : C} {f : a ⟶ b} {g : b ⟶ c}
    {h : a ⟶ c} (e : f ≫ g = h) {p : a = b} {q : a = c} (r : b = c) (hf : f = eqToHom p)
    (hh : h = eqToHom q) : g = eqToHom r := by
  subst p r hf hh
  simpa using e

/-- The square of a pairing. -/
def liftPairing {A : ChainPoint.{u, u + 1} X (hopfGroup k H)} {D : RootSet A.operation}
    (M : ModuleCat.{u} A.algebra) (s : M →ₗ[A.algebra] M →ₗ[A.algebra] A.RunDet D) :
    A.SquareMap D M :=
  TensorProduct.lift s

variable
  (hinv : ∀ (A : ChainPoint.{u, u + 1} X (hopfGroup k H)) (D : RootSet A.operation),
    Module.Invertible A.algebra (A.RunDet D))
  (hpush : ∀ {A B : ChainPoint.{u, u + 1} X (hopfGroup k H)} (f : ChainPoint.Hom A B)
    {D : RootSet A.operation} {E : RootSet B.operation}
    (h : RootSet.IsComap f.operation D E),
    ∃ p : A.RunDet D →ₛₗ[f.map.hom.toRingHom] B.RunDet E,
      Submodule.span B.algebra (Set.range p) = ⊤ ∧
        ∀ x y, ChainPoint.IsRunPushed f h x y ↔ y = p x)

include hinv in
/-- The square of a surjective pairing of lines is bijective. -/
theorem bijective_liftPairing {A : ChainPoint.{u, u + 1} X (hopfGroup k H)}
    {D : RootSet A.operation} (M : ModuleCat.{u} A.algebra) (hM : Module.Invertible A.algebra M)
    {s : M →ₗ[A.algebra] M →ₗ[A.algebra] A.RunDet D}
    (hs : Function.Surjective (TensorProduct.lift s)) :
    Function.Bijective (liftPairing M s) :=
  have := hinv A D
  Module.Invertible.bijective_of_surjective hs

/-- A map of roots squaring to images, to an equal run. -/
theorem isRootSquare_rootCast {A : ChainPoint.{u, u + 1} X (hopfGroup k H)}
    {B : RootedChainPoint.{u, u + 1} k H X} (g : ChainPoint.Hom A B.chain)
    {D : RootSet A.operation} {E E' : RootSet B.chain.operation} (e : E' = E)
    (h : RootSet.IsComap g.operation D E) (h' : RootSet.IsComap g.operation D E')
    {M : ModuleCat.{u} A.algebra} (sq : A.SquareMap D M)
    (φ : M →ₛₗ[g.map.hom.toRingHom] B.root E')
    (hφ : ∀ x z, B.square E' (φ x ⊗ₜ φ z) = runPush hpush g h' (sq (x ⊗ₜ z))) :
    ∀ x z, ChainPoint.IsRunPushed g h (sq (x ⊗ₜ z))
      (B.square E (B.rootCast e (φ x) ⊗ₜ B.rootCast e (φ z))) := by
  subst e
  exact fun x z => (isRunPushed_iff hpush g h).2 (hφ x z)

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
  {ρ σ : FactorisationOperation.{u + 1}} (f : ρ ⟶ σ)

/-- The map of images of a morphism to the chain of a chain with roots. -/
def imageHom {a : ChainFibre k H X ρ} {w : RootedFibre k H X ρ} (g : a ⟶ forgetObj w) :
    transportObj (chainBase k H X) hC f a ⟶
      forgetObj (transportObj (RootedChainPoint.toBase k H X) hR f w) :=
  (operationTransport (chainBase k H X) hC hC' f).map g ≫
    (forgetTransportIso hR hC hC' f w).inv

/-- It is under the morphism. -/
theorem transportHom_comp_imageHom {a : ChainFibre k H X ρ} {w : RootedFibre k H X ρ}
    (g : a ⟶ forgetObj w) :
    transportHom (chainBase k H X) hC f a ≫ (imageHom hR hC hC' f g).1 =
      g.1 ≫ rootedTransportChain hR f w := by
  have n := (existsUnique_transportMap (chainBase k H X) hC hC' f g).choose_spec.1.2
  have e : (forgetTransportIso hR hC hC' f w).hom.1 ≫ (forgetTransportIso hR hC hC' f w).inv.1 =
      𝟙 _ :=
    congrArg Subtype.val (forgetTransportIso hR hC hC' f w).hom_inv_id
  change transportHom (chainBase k H X) hC f a ≫
    ((operationTransport (chainBase k H X) hC hC' f).map g).1 ≫
      (forgetTransportIso hR hC hC' f w).inv.1 = _
  refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) n)).trans ?_
  refine (Category.assoc _ _ _).trans (congrArg (g.1 ≫ ·) ?_)
  rw [← transportHom_comp_forgetTransportIso hR hC hC' f w]
  exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) e).trans (Category.comp_id _))

/-- Images of composites. -/
theorem imageHom_comp {a : ChainFibre k H X ρ} {w w' : RootedFibre k H X ρ}
    (g : a ⟶ forgetObj w) (χ : w ⟶ w') :
    imageHom hR hC hC' f g ≫
        forgetMap ((operationTransport (RootedChainPoint.toBase k H X) hR hR' f).map χ) =
      imageHom hR hC hC' f (g ≫ forgetMap χ) := by
  let TC := operationTransport (chainBase k H X) hC hC' f
  let φ := forgetMap ((operationTransport (RootedChainPoint.toBase k H X) hR hR' f).map χ)
  let e := forgetTransportIso hR hC hC' f w
  let e' := forgetTransportIso hR hC hC' f w'
  have n : φ ≫ e'.hom = e.hom ≫ TC.map (forgetMap χ) :=
    forgetTransportIso_naturality hR hR' hC hC' f χ
  change (TC.map g ≫ e.inv) ≫ φ = TC.map (g ≫ forgetMap χ) ≫ e'.inv
  refine (Iso.eq_comp_inv e').2 ?_
  refine Eq.trans ?_ (TC.map_comp g (forgetMap χ)).symm
  exact (Category.assoc _ _ _).trans ((congrArg ((TC.map g ≫ e.inv) ≫ ·) n).trans
    ((Category.assoc _ _ _).trans (congrArg (TC.map g ≫ ·) (Iso.inv_hom_id_assoc e _))))

/-- A chain over its own operation. -/
abbrev selfFibre (c : ChainPoint.{u, u + 1} X (hopfGroup k H)) : ChainFibre k H X c.operation :=
  ⟨c, rfl⟩

/-- A chain with roots over an operation equal to that of a chain. -/
abbrev pointOver {c : ChainPoint.{u, u + 1} X (hopfGroup k H)}
    (A : RootedChainPoint.{u, u + 1} k H X) (h : c.operation = A.chain.operation) :
    RootedFibre k H X c.operation :=
  ⟨A, h.symm⟩

/-- The map to the image keeps the algebra. -/
instance isIso_map_transportHom {c : ChainPoint.{u, u + 1} X (hopfGroup k H)}
    (f : c.operation ⟶ σ) :
    IsIso (ChainPoint.Hom.map (transportHom (chainBase k H X) hC f (selfFibre c))) :=
  isIso_of_hom_eq_eqToHom (e := transportObj_snd (chainBase k H X) hC f (selfFibre c))
    (congrArg Prod.snd (map_transportHom (chainBase k H X) hC f (selfFibre c)))

/-- The map to the image with roots keeps the algebra. -/
instance isIso_map_rootedTransportHom (w : RootedFibre k H X ρ) :
    IsIso (RootedChainPoint.Hom.chain (transportHom (RootedChainPoint.toBase k H X) hR f w)).map :=
  isIso_of_hom_eq_eqToHom (e := transportObj_snd (RootedChainPoint.toBase k H X) hR f w)
    (congrArg Prod.snd (map_transportHom (RootedChainPoint.toBase k H X) hR f w))

/-- The morphism over an operation has an invertible operation. -/
instance isIso_operation_val {τ : FactorisationOperation.{u + 1}} {a b : ChainFibre k H X τ}
    (φ : a ⟶ b) : IsIso (ChainPoint.Hom.operation φ.1) :=
  isIso_operation φ

include hinv hpush in
/-- **The initial morphism of roots.**  Morphisms from a universal solution are the morphisms
under the roots and the morphism from `v`. -/
theorem existsUnique_hom_of_roots {c : ChainPoint.{u, u + 1} X (hopfGroup k H)}
    (f : c.operation ⟶ σ) {v : RootedFibre k H X σ}
    (μ : forgetObj v ⟶ transportObj (chainBase k H X) hC f (selfFibre c)) {Q : RunRoots c}
    (s : SliceSolution hinv hpush (transportHom (chainBase k H X) hC f (selfFibre c))
      (μ.1 : v.1.chain ⟶ _) Q)
    (hop : c.operation = s.point.chain.operation) (hhom : s.hom.operation = eqToHom hop)
    (huniv : ∀ s', ∃! χ : s.point ⟶ s'.point, s.Carries s' χ)
    (mf : v ⟶ transportObj (RootedChainPoint.toBase k H X) hR f (pointOver s.point hop))
    (hmf : forgetMap mf = μ ≫ imageHom hR hC hC' f (fibreHom (a := selfFibre c)
      (b := forgetObj (pointOver s.point hop)) s.hom hhom))
    (hs : ∀ {p E₀ E} (h₀ : RootSet.IsComap s.hom.operation
        (RootSet.comap (ChainPoint.Hom.operation
          (transportHom (chainBase k H X) hC f (selfFibre c))) p) E₀)
        (hE : RootSet.IsComap (RootedChainPoint.Hom.chain (transportHom
          (RootedChainPoint.toBase k H X) hR f (pointOver s.point hop))).operation E₀ E)
        (hm : RootSet.IsComap (RootedChainPoint.Hom.chain mf.1).operation
          (RootSet.comap (ChainPoint.Hom.operation μ.1) p) E)
        (x : v.1.root (RootSet.comap (ChainPoint.Hom.operation μ.1) p)),
        mf.1.root hm x = RootedChainPoint.Hom.root
          (transportHom (RootedChainPoint.toBase k H X) hR f (pointOver s.point hop)) hE
          (s.extra h₀ x))
    {w₂ : RootedFibre k H X c.operation} (g' : selfFibre c ⟶ forgetObj w₂)
    (mf' : v ⟶ transportObj (RootedChainPoint.toBase k H X) hR f w₂)
    (hmf' : forgetMap mf' = μ ≫ imageHom hR hC hC' f g')
    (r₀ : ∀ D, Q.root D →ₛₗ[(ChainPoint.Hom.map g'.1).hom.toRingHom]
      w₂.1.root (runAt (forgetObj w₂) D))
    (hr₀ : ∀ D x z, w₂.1.square _ (r₀ D x ⊗ₜ r₀ D z) =
      runPush hpush g'.1 (isComap_runAt g' D) (Q.square D (x ⊗ₜ z))) :
    ∃! χ : (pointOver s.point hop) ⟶ w₂,
      fibreHom (a := selfFibre c) (b := forgetObj (pointOver s.point hop)) s.hom hhom ≫
          forgetMap χ =
          g' ∧
        mf ≫ (operationTransport (RootedChainPoint.toBase k H X) hR hR' f).map χ = mf' ∧
        ∀ (D : RootSet c.operation) (x : Q.root D),
          χ.1.root (isComap_runAt (forgetMap χ) D) (s.root (isComap_runAt (fibreHom
            (a := selfFibre c) (b := forgetObj (pointOver s.point hop)) s.hom hhom) D) x) =
              r₀ D x := by
  let w₁ : RootedFibre k H X c.operation := (pointOver s.point hop)
  let g₀ : selfFibre c ⟶ forgetObj w₁ := fibreHom s.hom hhom
  let t := transportHom (chainBase k H X) hC f (selfFibre c)
  let μ₁ : v.1.chain ⟶ _ := μ.1
  have : IsIso (ChainPoint.Hom.operation μ₁) := isIso_operation μ
  let r : ∀ {D : RootSet c.operation} {E : RootSet w₂.1.chain.operation},
      RootSet.IsComap (ChainPoint.Hom.operation g'.1) D E →
        Q.root D →ₛₗ[(ChainPoint.Hom.map g'.1).hom.toRingHom] w₂.1.root E := fun {D E} h =>
    semilinearComp (w₂.1.rootCast (eq_runAt g' D h).symm) (r₀ D) (fun _ => rfl)
  have hr : ∀ {D E} (h : RootSet.IsComap (ChainPoint.Hom.operation g'.1) D E),
      ∀ x z, ChainPoint.IsRunPushed (A := c) (B := w₂.1.chain) g'.1 h (Q.square D (x ⊗ₜ z))
        (w₂.1.square E (r h x ⊗ₜ r h z)) := fun {D E} h =>
    isRootSquare_rootCast (A := c) (B := w₂.1) hpush g'.1 (eq_runAt g' D h).symm h
      (isComap_runAt g' D) (M := Q.root D) (Q.square D) (r₀ D) (hr₀ D)
  have hνg' := transportHom_comp_imageHom hR hC hC' f g'
  let s' := solutionOfHom hinv hpush t μ₁ g'.1
    (transportHom (RootedChainPoint.toBase k H X) hR f w₂) (imageHom hR hC hC' f g').1 hνg' mf'.1
    (congrArg Subtype.val hmf') r hr
  have hiff : ∀ χ : w₁ ⟶ w₂, g₀ ≫ forgetMap χ = g' →
      (s.Carries s' χ.1 ↔
        (mf ≫ (operationTransport (RootedChainPoint.toBase k H X) hR hR' f).map χ = mf' ∧
          ∀ (D : RootSet c.operation) (x : Q.root D),
            χ.1.root (isComap_runAt (forgetMap χ) D) (s.root (isComap_runAt g₀ D) x) =
              r₀ D x)) := by
    intro χ hc
    refine (carries_iff_comp_eq hinv hpush t μ₁ g'.1
      (transportHom (RootedChainPoint.toBase k H X) hR f w₂) (imageHom hR hC hC' f g').1 hνg'
      mf'.1 (congrArg Subtype.val hmf') r hr s
      (transportHom (RootedChainPoint.toBase k H X) hR f w₁) (imageHom hR hC hC' f g₀).1 mf.1
      (congrArg Subtype.val hmf) hs χ.1
      ((operationTransport (RootedChainPoint.toBase k H X) hR hR' f).map χ).1
      (existsUnique_transportMap (RootedChainPoint.toBase k H X) hR hR' f χ).choose_spec.1.2
      (congrArg Subtype.val hc)
      (congrArg Subtype.val ((imageHom_comp hR hR' hC hC' f g₀ χ).trans
        (congrArg (imageHom hR hC hC' f) hc)))).trans ?_
    refine and_congr ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩
      ⟨fun h D x => h (isComap_runAt g₀ D) (isComap_runAt g' D)
        (isComap_runAt (forgetMap χ) D) x, fun h {D E E'} e e' d x => ?_⟩
    obtain rfl := eq_runAt g₀ D e
    obtain rfl := eq_runAt g' D e'
    exact h D x
  obtain ⟨χ, hχ, hχu⟩ := huniv s'
  let χf : w₁ ⟶ w₂ := rootedFibreHom χ (eq_eqToHom_of_comp
    (congrArg ChainPoint.Hom.operation hχ.1) (p := hop) (q := w₂.2.symm) _ hhom
    (chainFibre_hom_operation g'))
  have hcf : g₀ ≫ forgetMap χf = g' := Subtype.ext hχ.1
  exact ⟨χf, ⟨hcf, (hiff χf hcf).1 hχ⟩, fun χ' h' =>
    Subtype.ext (hχu χ'.1 ((hiff χ' h'.1).2 h'.2))⟩

include hinv hpush in
/-- Roots of all runs and prescribed ones have a chain with roots initial among those under
them. -/
theorem exists_universal_sliceSolution
    (hmul : ∀ (A : ChainPoint.{u, u + 1} X (hopfGroup k H)) {D₁ D₂ D₃ : RootSet A.operation}
      (h : RootSet.IsSplit D₁ D₂ D₃),
      ∃ m : A.RunDet D₁ ⊗[A.algebra] A.RunDet D₂ →ₗ[A.algebra] A.RunDet D₃,
        Function.Bijective m ∧ ∀ x₁ x₂ x₃, A.IsRunComposite h x₁ x₂ x₃ ↔ x₃ = m (x₁ ⊗ₜ x₂))
    (hcomp : ∀ {A B : ChainPoint.{u, u + 1} X (hopfGroup k H)} (f : ChainPoint.Hom A B)
      {D₁ D₂ D₃ : RootSet A.operation} {E₁ E₂ E₃ : RootSet B.operation}
      (h₁ : RootSet.IsComap f.operation D₁ E₁) (h₂ : RootSet.IsComap f.operation D₂ E₂)
      (h₃ : RootSet.IsComap f.operation D₃ E₃) (h : RootSet.IsSplit D₁ D₂ D₃)
      (h' : RootSet.IsSplit E₁ E₂ E₃) {x₁ x₂ x₃ y₁ y₂ y₃},
      ChainPoint.IsRunPushed f h₁ x₁ y₁ → ChainPoint.IsRunPushed f h₂ x₂ y₂ →
        ChainPoint.IsRunPushed f h₃ x₃ y₃ → A.IsRunComposite h x₁ x₂ x₃ →
          B.IsRunComposite h' y₁ y₂ y₃)
    {c c' : ChainPoint.{u, u + 1} X (hopfGroup k H)} (t : c ⟶ c')
    [IsIso (ChainPoint.Hom.map t)] {v : RootedChainPoint.{u, u + 1} k H X} (μ : v.chain ⟶ c')
    (Q : RunRoots c) :
    ∃ (s : SliceSolution hinv hpush t μ Q) (h : c.operation = s.point.chain.operation),
      s.hom.operation = eqToHom h ∧ s.hom.map.hom.toRingHom.Finite ∧
      ∀ s', ∃! χ : s.point ⟶ s'.point, s.Carries s' χ :=
  have := finite_rootSet c'.operation
  exists_universal_rootSolution (Q := Q) (v := v) (P := RootSet c'.operation)
    (a := RootSet.comap (ChainPoint.Hom.operation μ))
    (b := RootSet.comap (ChainPoint.Hom.operation t))
    (σ₀ := transferMap t μ) (θ₀ := transferDet hinv hpush t μ) hinv hpush hmul hcomp

include hpush in
/-- The roots of a solution square to images. -/
theorem RootSolution.square_root {c : ChainPoint.{u, u + 1} X (hopfGroup k H)} {Q : RunRoots c}
    {v : RootedChainPoint.{u, u + 1} k H X} {P : Type} {a : P → RootSet v.chain.operation}
    {b : P → RootSet c.operation} {σ₀ : v.chain.algebra ⟶ c.algebra}
    {θ₀ : ∀ p, v.chain.RunDet (a p) →ₛₗ[σ₀.hom.toRingHom] c.RunDet (b p)}
    (s : RootSolution Q v a b σ₀ θ₀) {D : RootSet c.operation} {E : RootSet s.point.chain.operation}
    (h : RootSet.IsComap s.hom.operation D E) (x z : Q.root D) :
    s.point.square E (s.root h x ⊗ₜ s.root h z) = runPush hpush s.hom h (Q.square D (x ⊗ₜ z)) :=
  (isRunPushed_iff hpush s.hom h).1 (s.root_square h x z)

include hinv hpush in
/-- Chains with given roots and a morphism from a chain with roots have an initial one. -/
theorem exists_initial_roots
    (hmul : ∀ (A : ChainPoint.{u, u + 1} X (hopfGroup k H)) {D₁ D₂ D₃ : RootSet A.operation}
      (h : RootSet.IsSplit D₁ D₂ D₃),
      ∃ m : A.RunDet D₁ ⊗[A.algebra] A.RunDet D₂ →ₗ[A.algebra] A.RunDet D₃,
        Function.Bijective m ∧ ∀ x₁ x₂ x₃, A.IsRunComposite h x₁ x₂ x₃ ↔ x₃ = m (x₁ ⊗ₜ x₂))
    (hcomp : ∀ {A B : ChainPoint.{u, u + 1} X (hopfGroup k H)} (f : ChainPoint.Hom A B)
      {D₁ D₂ D₃ : RootSet A.operation} {E₁ E₂ E₃ : RootSet B.operation}
      (h₁ : RootSet.IsComap f.operation D₁ E₁) (h₂ : RootSet.IsComap f.operation D₂ E₂)
      (h₃ : RootSet.IsComap f.operation D₃ E₃) (h : RootSet.IsSplit D₁ D₂ D₃)
      (h' : RootSet.IsSplit E₁ E₂ E₃) {x₁ x₂ x₃ y₁ y₂ y₃},
      ChainPoint.IsRunPushed f h₁ x₁ y₁ → ChainPoint.IsRunPushed f h₂ x₂ y₂ →
        ChainPoint.IsRunPushed f h₃ x₃ y₃ → A.IsRunComposite h x₁ x₂ x₃ →
          B.IsRunComposite h' y₁ y₂ y₃)
    {c : ChainPoint.{u, u + 1} X (hopfGroup k H)} (f : c.operation ⟶ σ)
    {v : RootedFibre k H X σ}
    (μ : forgetObj v ⟶ transportObj (chainBase k H X) hC f (selfFibre c)) (Q : RunRoots c) :
    ∃ (w₁ : RootedFibre k H X c.operation) (g₀ : selfFibre c ⟶ forgetObj w₁)
      (mf : v ⟶ transportObj (RootedChainPoint.toBase k H X) hR f w₁)
      (r₁ : ∀ D, Q.root D →ₛₗ[(ChainPoint.Hom.map g₀.1).hom.toRingHom]
        w₁.1.root (runAt (forgetObj w₁) D)),
      forgetMap mf = μ ≫ imageHom hR hC hC' f g₀ ∧
      (ChainPoint.Hom.map g₀.1).hom.toRingHom.Finite ∧
      (∀ D x z, w₁.1.square _ (r₁ D x ⊗ₜ r₁ D z) =
        runPush hpush g₀.1 (isComap_runAt g₀ D) (Q.square D (x ⊗ₜ z))) ∧
      ∀ {w₂ : RootedFibre k H X c.operation} (g' : selfFibre c ⟶ forgetObj w₂)
        (mf' : v ⟶ transportObj (RootedChainPoint.toBase k H X) hR f w₂),
        forgetMap mf' = μ ≫ imageHom hR hC hC' f g' →
        ∀ r₀ : ∀ D, Q.root D →ₛₗ[(ChainPoint.Hom.map g'.1).hom.toRingHom]
          w₂.1.root (runAt (forgetObj w₂) D),
        (∀ D x z, w₂.1.square _ (r₀ D x ⊗ₜ r₀ D z) =
          runPush hpush g'.1 (isComap_runAt g' D) (Q.square D (x ⊗ₜ z))) →
        ∃! χ : w₁ ⟶ w₂, g₀ ≫ forgetMap χ = g' ∧
          mf ≫ (operationTransport (RootedChainPoint.toBase k H X) hR hR' f).map χ = mf' ∧
          ∀ (D : RootSet c.operation) (x : Q.root D),
            χ.1.root (isComap_runAt (forgetMap χ) D) (r₁ D x) = r₀ D x := by
  let t := transportHom (chainBase k H X) hC f (selfFibre c)
  let μ₁ : v.1.chain ⟶ _ := μ.1
  have : IsIso (ChainPoint.Hom.operation μ₁) := isIso_operation μ
  have hh := exists_universal_sliceSolution hinv hpush hmul hcomp t μ₁ Q
  -- Destructuring the nested existential at once is slow.
  obtain ⟨s, hh⟩ := hh
  obtain ⟨hop, hh⟩ := hh
  obtain ⟨hhom, hh⟩ := hh
  obtain ⟨hfin, huniv⟩ := hh
  let w₁ : RootedFibre k H X c.operation := (pointOver s.point hop)
  let g₀ : selfFibre c ⟶ forgetObj w₁ := fibreHom s.hom hhom
  obtain ⟨m, hm, hs⟩ := exists_hom_of_solution hinv hpush t μ₁ s
    (transportHom (RootedChainPoint.toBase k H X) hR f w₁) (imageHom hR hC hC' f g₀).1
    (transportHom_comp_imageHom hR hC hC' f g₀)
  let mf : v ⟶ transportObj (RootedChainPoint.toBase k H X) hR f w₁ := rootedFibreHom m
    ((congrArg ChainPoint.Hom.operation hm).trans
      (chainFibre_hom_operation (μ ≫ imageHom hR hC hC' f g₀)))
  exact ⟨w₁, g₀, mf, fun D => s.root (isComap_runAt g₀ D), Subtype.ext hm, hfin,
    fun D x z => s.square_root hpush (isComap_runAt g₀ D) x z,
    fun g' mf' hmf' r₀ hr₀ => existsUnique_hom_of_roots hinv hpush hR hR' hC hC' f μ s hop hhom
      huniv mf (Subtype.ext hm) hs g' mf' hmf' r₀ hr₀⟩

section SliceLine

variable {M : ∀ A : ChainPoint.{u, u + 1} X (hopfGroup k H),
    RootSet A.operation → ModuleCat.{u} A.algebra}
  {hM : ∀ A D, Module.Invertible A.algebra (M A D)}
  {m : ∀ {A B : ChainPoint.{u, u + 1} X (hopfGroup k H)} (g : ChainPoint.Hom A B)
    {D : RootSet A.operation} {E : RootSet B.operation},
    RootSet.IsComap g.operation D E → (M A D →ₛₗ[g.map.hom.toRingHom] M B E)}
  {hspan : ∀ {A B : ChainPoint.{u, u + 1} X (hopfGroup k H)} (g : ChainPoint.Hom A B)
    {D : RootSet A.operation} {E : RootSet B.operation} (h : RootSet.IsComap g.operation D E),
    Submodule.span B.algebra (Set.range (m g h)) = ⊤}
  {hid : ∀ {A : ChainPoint.{u, u + 1} X (hopfGroup k H)} {D : RootSet A.operation}
    (h : RootSet.IsComap (ChainPoint.Hom.id A).operation D D) (x : M A D),
    m (ChainPoint.Hom.id A) h x = x}
  {hcomp' : ∀ {A B C : ChainPoint.{u, u + 1} X (hopfGroup k H)} (g : ChainPoint.Hom A B)
    (g' : ChainPoint.Hom B C) {D : RootSet A.operation} {E : RootSet B.operation}
    {F : RootSet C.operation} (h : RootSet.IsComap g.operation D E)
    (h' : RootSet.IsComap g'.operation E F)
    (h'' : RootSet.IsComap (ChainPoint.Hom.comp g g').operation D F) (x : M A D),
    m (ChainPoint.Hom.comp g g') h'' x = m g' h' (m g h x)}
  {c : ChainPoint.{u, u + 1} X (hopfGroup k H)} {f : c.operation ⟶ σ} {v : ChainFibre k H X σ}
  {μ : v ⟶ transportObj (chainBase k H X) hC f (selfFibre c)} {D : RootSet c.operation}

/-- The point of a slice at a chain. -/
abbrev sliceSelf (μ : v ⟶ transportObj (chainBase k H X) hC f (selfFibre c)) :
    (sliceTotal (operationTransport (chainBase k H X) hC hC' f) v).obj :=
  (⟨selfFibre c, μ⟩ : ((operationTransport (chainBase k H X) hC hC' f).toFunctor ⋙
    coyoneda.obj (Opposite.op v)).Elements)

/-- The module of a root of a line on a slice. -/
def rootModule (R : RootAt (sliceLine hC hC' f hM m hspan hid hcomp' v D) (sliceSelf hC hC' μ)) :
    ModuleCat.{u} c.algebra :=
  R.root

/-- The pairing of a root of a line on a slice. -/
def rootPairing (R : RootAt (sliceLine hC hC' f hM m hspan hid hcomp' v D) (sliceSelf hC hC' μ)) :
    rootModule hC hC' R →ₗ[c.algebra] rootModule hC hC' R →ₗ[c.algebra] M c D :=
  R.square

omit [Algebra.FiniteType k H] in
/-- It is surjective. -/
theorem surjective_rootPairing
    (R : RootAt (sliceLine hC hC' f hM m hspan hid hcomp' v D) (sliceSelf hC hC' μ)) :
    Function.Surjective (TensorProduct.lift (rootPairing hC hC' R)) :=
  R.square_surjective

omit [Algebra.FiniteType k H] in
/-- It is a line. -/
theorem invertible_rootModule
    (R : RootAt (sliceLine hC hC' f hM m hspan hid hcomp' v D) (sliceSelf hC hC' μ)) :
    Module.Invertible c.algebra (rootModule hC hC' R) :=
  R.invertible

end SliceLine

/-- Square roots of the lines of all runs at a point of a slice, as roots of its runs. -/
def runRootsAt {c : ChainPoint.{u, u + 1} X (hopfGroup k H)} {f : c.operation ⟶ σ}
    {v : ChainFibre k H X σ} {μ : v ⟶ transportObj (chainBase k H X) hC f (selfFibre c)}
    (Q : ∀ D, RootAt (runLineOn hinv hpush hC hC' f v D) (sliceSelf hC hC' μ)) : RunRoots c where
  root D := rootModule hC hC'
      (hspan := fun {_ _} g {_ _} h => span_runPush hpush g h)
      (hid := fun {_ _} h x => runPush_id hpush h x)
      (hcomp' := fun {_ _ _} _ g' {_ _ _} _ h' h'' x => (runPush_comp hpush g' h' rfl h'' x).symm)
      (Q D)
  invertible D := invertible_rootModule hC hC'
      (hspan := fun {_ _} g {_ _} h => span_runPush hpush g h)
      (hid := fun {_ _} h x => runPush_id hpush h x)
      (hcomp' := fun {_ _ _} _ g' {_ _ _} _ h' h'' x => (runPush_comp hpush g' h' rfl h'' x).symm)
      (Q D)
  square D := liftPairing _ (rootPairing hC hC'
      (hspan := fun {_ _} g {_ _} h => span_runPush hpush g h)
      (hid := fun {_ _} h x => runPush_id hpush h x)
      (hcomp' := fun {_ _ _} _ g' {_ _ _} _ h' h'' x => (runPush_comp hpush g' h' rfl h'' x).symm)
      (Q D))
  square_bijective D := bijective_liftPairing hinv _ (invertible_rootModule hC hC'
      (hspan := fun {_ _} g {_ _} h => span_runPush hpush g h)
      (hid := fun {_ _} h x => runPush_id hpush h x)
      (hcomp' := fun {_ _ _} _ g' {_ _ _} _ h' h'' x => (runPush_comp hpush g' h' rfl h'' x).symm)
      (Q D)) (surjective_rootPairing hC hC'
      (hspan := fun {_ _} g {_ _} h => span_runPush hpush g h)
      (hid := fun {_ _} h x => runPush_id hpush h x)
      (hcomp' := fun {_ _ _} _ g' {_ _ _} _ h' h'' x => (runPush_comp hpush g' h' rfl h'' x).symm)
      (Q D))

/-- A map of square roots over a morphism is semilinear over it. -/
theorem root_smul_of_point {W : ClassicalPrestack k} {L : StackLine W} {P Q : SquareRootPoint L}
    (ν : P ⟶ Q) {g : P.point ⟶ Q.point} (h : ν.point = g) (r : W.p.obj P.point) (x : P.root) :
    ν.root (r • x) = (W.p.map g).hom r • ν.root x :=
  h ▸ ν.root_smul r x

/-- A map of square roots over a morphism squares to the map of lines. -/
theorem map_square_of_point {W : ClassicalPrestack k} {L : StackLine W} {P Q : SquareRootPoint L}
    (ν : P ⟶ Q) {g : P.point ⟶ Q.point} (h : ν.point = g) (x y : P.root) :
    L.map g (P.square x y) = Q.square (ν.root x) (ν.root y) :=
  h ▸ ν.map_square x y

include hinv hpush in
/-- **Points with given roots have an initial one**, finite over the point of the slice of
chains. -/
theorem isFiniteAt_sliceRoots
    (hmul : ∀ (A : ChainPoint.{u, u + 1} X (hopfGroup k H)) {D₁ D₂ D₃ : RootSet A.operation}
      (h : RootSet.IsSplit D₁ D₂ D₃),
      ∃ m : A.RunDet D₁ ⊗[A.algebra] A.RunDet D₂ →ₗ[A.algebra] A.RunDet D₃,
        Function.Bijective m ∧ ∀ x₁ x₂ x₃, A.IsRunComposite h x₁ x₂ x₃ ↔ x₃ = m (x₁ ⊗ₜ x₂))
    (hcomp : ∀ {A B : ChainPoint.{u, u + 1} X (hopfGroup k H)} (f : ChainPoint.Hom A B)
      {D₁ D₂ D₃ : RootSet A.operation} {E₁ E₂ E₃ : RootSet B.operation}
      (h₁ : RootSet.IsComap f.operation D₁ E₁) (h₂ : RootSet.IsComap f.operation D₂ E₂)
      (h₃ : RootSet.IsComap f.operation D₃ E₃) (h : RootSet.IsSplit D₁ D₂ D₃)
      (h' : RootSet.IsSplit E₁ E₂ E₃) {x₁ x₂ x₃ y₁ y₂ y₃},
      ChainPoint.IsRunPushed f h₁ x₁ y₁ → ChainPoint.IsRunPushed f h₂ x₂ y₂ →
        ChainPoint.IsRunPushed f h₃ x₃ y₃ → A.IsRunComposite h x₁ x₂ x₃ →
          B.IsRunComposite h' y₁ y₂ y₃)
    (v : RootedFibre k H X σ)
    (y : (sliceTotal (operationTransport (chainBase k H X) hC hC' f) (forgetObj v)).obj)
    (Q : ∀ D, RootAt (runLineOn hinv hpush hC hC' f (forgetObj v) D) y) :
    (sliceRoots hinv hpush hR hR' hC hC' f v).IsFiniteAt y Q := by
  obtain ⟨⟨c, hc⟩, μ⟩ := y
  subst hc
  let Q' : RunRoots c := runRootsAt hinv hpush hC hC' Q
  obtain ⟨w₁, g₀, mf, r₁, hmf, hfin, hr₁, huniv⟩ :=
    exists_initial_roots hinv hpush hR hR' hC hC' hmul hcomp f μ Q'
  let w : (sliceTotal (operationTransport (RootedChainPoint.toBase k H X) hR hR' f) v).obj :=
    (⟨w₁, mf⟩ : ((operationTransport (RootedChainPoint.toBase k H X) hR hR' f).toFunctor ⋙
      coyoneda.obj (Opposite.op v)).Elements)
  have hcond : μ ≫ (operationTransport (chainBase k H X) hC hC' f).map g₀ =
      forgetMap mf ≫ (forgetTransportIso hR hC hC' f w₁).hom := by
    rw [hmf]
    exact ((Category.assoc _ _ _).trans (congrArg (μ ≫ ·) ((Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) (forgetTransportIso hR hC hC' f w₁).inv_hom_id).trans
        (Category.comp_id _))))).symm
  let y₀ : (sliceTotal (operationTransport (chainBase k H X) hC hC' f) (forgetObj v)).obj :=
    (⟨selfFibre c, μ⟩ : ((operationTransport (chainBase k H X) hC hC' f).toFunctor ⋙
      coyoneda.obj (Opposite.op (forgetObj v))).Elements)
  let g : y₀ ⟶ (sliceForget hR hR' hC hC' f v).obj w :=
    CategoryOfElements.homMk _ _ g₀ hcond
  have hν : ∀ D, ∃ ν : (Q D).point ⟶ ((sliceRoots hinv hpush hR hR' hC hC' f v).root D w).point,
      ν.point = g ∧ ν.root = (r₁ D).toAddMonoidHom := fun D =>
    exists_squareRootPoint_hom (P := (Q D).point)
      (Q := ((sliceRoots hinv hpush hR hR' hC hC' f v).root D w).point) g
      (r₁ D).toAddMonoidHom (fun r x => (r₁ D).map_smulₛₗ r x) fun x z => (hr₁ D x z).symm
  choose ν hνg hνr using hν
  refine ⟨w, g, ν, hνg, hfin, fun w' _ g' ν' hν' => ?_⟩
  obtain ⟨w₂, mf'⟩ := w'
  let g₁ : selfFibre c ⟶ forgetObj w₂ := g'.1
  have hmf' : forgetMap mf' = μ ≫ imageHom hR hC hC' f g₁ := by
    refine ((Iso.eq_comp_inv (forgetTransportIso hR hC hC' f w₂)).2 g'.2.symm).trans ?_
    exact Category.assoc _ _ _
  let r₀ : ∀ D, Q'.root D →ₛₗ[(ChainPoint.Hom.map g₁.1).hom.toRingHom]
      w₂.1.root (runAt (forgetObj w₂) D) := fun D =>
    { toFun := (ν' D).root
      map_add' := (ν' D).root.map_add
      map_smul' := fun r x => root_smul_of_point (ν' D) (hν' D) r x }
  obtain ⟨χ, ⟨hcf, hmm, hroot⟩, hχu⟩ := huniv g₁ mf' hmf' r₀
    fun D x z => (map_square_of_point (ν' D) (hν' D) x z).symm
  refine ⟨CategoryOfElements.homMk _ _ χ hmm, ⟨CategoryOfElements.ext _ _ _ hcf, fun D =>
    SquareRootPoint.Hom.ext ?_ ?_⟩, fun χ' hχ' => CategoryOfElements.ext _ _ _ ?_⟩
  · refine Eq.trans ?_ (hν' D).symm
    exact (congrArg (· ≫ _) (hνg D)).trans (CategoryOfElements.ext _ _ _ hcf)
  · refine AddMonoidHom.ext fun x => ?_
    exact (congrArg (χ.1.root _) (DFunLike.congr_fun (hνr D) x)).trans (hroot D x)
  · refine hχu χ'.1 ⟨congrArg Subtype.val hχ'.1, χ'.2, fun D x => ?_⟩
    have e := DFunLike.congr_fun (congrArg SquareRootPoint.Hom.root (hχ'.2 D)) x
    exact (congrArg (χ'.1.1.root (isComap_runAt (forgetMap χ'.1) D))
      (DFunLike.congr_fun (hνr D) x)).symm.trans e

end LanglandsTheory.Hecke
