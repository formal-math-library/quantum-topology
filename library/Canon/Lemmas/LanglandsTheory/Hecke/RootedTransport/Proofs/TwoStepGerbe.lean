import Canon.Lemmas.LanglandsTheory.Hecke.RootedTransport.Proofs.RootsFinite
import Canon.Lemmas.LanglandsTheory.Hecke.RootedTransport.StepRoots

/-!
# The slice of two steps with roots is the gerbe of the first step

Let the runs of an operation be two steps and their union and those of the target of a map one
run under the union.  On a slice of the transport of chains with roots along the map the root of
the second step is the quotient of the root of the union, prescribed by the chain with roots of the
slice, by that of the first step.  So the slice is the gerbe of square roots of the line of the
first step over the slice of chains.

## Main results

* `LanglandsTheory.Hecke.existsUnique_sliceHom`: morphisms of the slice;
* `LanglandsTheory.Hecke.faithful_firstRootGerbe`, `LanglandsTheory.Hecke.full_firstRootGerbe`.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands LanglandsStatement LanglandsSpectral
  DerivedGeometry
open scoped TensorProduct

namespace LanglandsTheory.Hecke

/-- A square with the image of a triangle gives the triangle under the composite of the square. -/
theorem comp_eq_of_square {C : Type*} [Category C] {a b b' c c' : C} {p : a ⟶ b} {p' : a ⟶ b'}
    {e : b ⟶ c} {e' : b' ≅ c'} {T : c ⟶ c'} (h : (p ≫ e) ≫ T = p' ≫ e'.hom) :
    p ≫ e ≫ T ≫ e'.inv = p' := by
  rw [← Category.assoc, ← Category.assoc, h, Category.assoc, Iso.hom_inv_id, Category.comp_id]

/-- Runs over each other along a map stay so along a transport of it. -/
theorem isComap_cast {ρ σ a b : FactorisationOperation.{u + 1}} {f : ρ ⟶ σ} {D : RootSet ρ}
    {E : RootSet σ} (h : RootSet.IsComap f D E) (ha : a = ρ) (hb : b = σ) {o : a ⟶ b}
    (ho : o = eqToHom ha ≫ f ≫ eqToHom hb.symm) :
    RootSet.IsComap o (cast (congrArg RootSet ha.symm) D) (cast (congrArg RootSet hb.symm) E) := by
  subst ha hb
  simpa [ho] using h

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]

section Runs

variable {ρ : FactorisationOperation.{u + 1}} {D₁ D₂ D₃ : RootSet ρ} (c : ChainFibre k H X ρ)

omit [Algebra.FiniteType k H] in
/-- The runs of a chain over an operation with runs two steps and their union. -/
theorem step_runs (hD : RootSet.IsSplit D₁ D₂ D₃) (hall : ∀ D, D = D₁ ∨ D = D₂ ∨ D = D₃)
    (honly : ∀ {a b c : RootSet ρ}, RootSet.IsSplit a b c → a = D₁ ∧ b = D₂ ∧ c = D₃) :
    RootSet.IsSplit (runAt c D₁) (runAt c D₂) (runAt c D₃) ∧
      (∀ D, D = runAt c D₁ ∨ D = runAt c D₂ ∨ D = runAt c D₃) ∧
      ∀ {a b d : RootSet c.1.operation}, RootSet.IsSplit a b d →
        a = runAt c D₁ ∧ b = runAt c D₂ ∧ d = runAt c D₃ := by
  obtain ⟨c, rfl⟩ := c
  exact ⟨hD, hall, fun h => honly h⟩

omit [Algebra.FiniteType k H] in
/-- A chain over an operation with one run has one run. -/
theorem eq_runAt_of_forall {E : RootSet ρ} (hone : ∀ p, p = E) (p : RootSet c.1.operation) :
    p = runAt c E := by
  obtain ⟨c, rfl⟩ := c
  exact hone p

end Runs

variable
  (hinv : ∀ (A : ChainPoint.{u, u + 1} X (hopfGroup k H)) (D : RootSet A.operation),
    Module.Invertible A.algebra (A.RunDet D))
  (hpush : ∀ {A B : ChainPoint.{u, u + 1} X (hopfGroup k H)} (f : ChainPoint.Hom A B)
    {D : RootSet A.operation} {E : RootSet B.operation}
    (h : RootSet.IsComap f.operation D E),
    ∃ p : A.RunDet D →ₛₗ[f.map.hom.toRingHom] B.RunDet E,
      Submodule.span B.algebra (Set.range p) = ⊤ ∧
        ∀ x y, ChainPoint.IsRunPushed f h x y ↔ y = p x)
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
  {ρ σ : FactorisationOperation.{u + 1}} (f : ρ ⟶ σ) {D₁ D₂ D₃ : RootSet ρ} {E : RootSet σ}

/-- The run of the image over the union. -/
theorem isComap_transport_run (hE : RootSet.IsComap f D₃ E) (a : RootedFibre k H X ρ) :
    RootSet.IsComap
      (RootedChainPoint.Hom.chain (transportHom (RootedChainPoint.toBase k H X) hR f a)).operation
      (runAt (forgetObj a) D₃)
      (runAt (forgetObj (transportObj (RootedChainPoint.toBase k H X) hR f a)) E) :=
  isComap_cast hE a.2 (transportObj (RootedChainPoint.toBase k H X) hR f a).2
    (congrArg Prod.fst (map_transportHom (RootedChainPoint.toBase k H X) hR f a))

variable (hD : RootSet.IsSplit D₁ D₂ D₃) (hall : ∀ D, D = D₁ ∨ D = D₂ ∨ D = D₃)
  (honly : ∀ {a b c : RootSet ρ}, RootSet.IsSplit a b c → a = D₁ ∧ b = D₂ ∧ c = D₃)
  (hE : RootSet.IsComap f D₃ E) (hone : ∀ p : RootSet σ, p = E)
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

include hinv hpush hmul hcomp hD hall honly hE hone in
/-- **Morphisms of the slice** are morphisms of the slice of chains with maps of the roots of the
first step. -/
theorem existsUnique_sliceHom
    (w w' : (sliceTotal (operationTransport (RootedChainPoint.toBase k H X) hR hR' f) v).obj)
    (g : forgetObj w.1 ⟶ forgetObj w'.1)
    (hg : (forgetMap w.2 ≫ (forgetTransportIso hR hC hC' f w.1).hom) ≫
        (operationTransport (chainBase k H X) hC hC' f).map g =
      forgetMap w'.2 ≫ (forgetTransportIso hR hC hC' f w'.1).hom)
    (r : w.1.1.root (runAt (forgetObj w.1) D₁) →ₛₗ[(ChainPoint.Hom.map g.1).hom.toRingHom]
      w'.1.1.root (runAt (forgetObj w'.1) D₁))
    (hr : ∀ x y, w'.1.1.square _ (r x ⊗ₜ r y) =
      runPush hpush g.1 (isComap_runAt g D₁) (w.1.1.square _ (x ⊗ₜ y))) :
    ∃! χ : w.1 ⟶ w'.1, forgetMap χ = g ∧
      w.2 ≫ (operationTransport (RootedChainPoint.toBase k H X) hR hR' f).map χ = w'.2 ∧
      ∀ x, χ.1.root (isComap_runAt (forgetMap χ) D₁) x = r x := by
  let TR := operationTransport (RootedChainPoint.toBase k H X) hR hR' f
  let t := transportHom (RootedChainPoint.toBase k H X) hR f w.1
  let t' := transportHom (RootedChainPoint.toBase k H X) hR f w'.1
  let G : forgetObj (transportObj (RootedChainPoint.toBase k H X) hR f w.1) ⟶
      forgetObj (transportObj (RootedChainPoint.toBase k H X) hR f w'.1) :=
    (forgetTransportIso hR hC hC' f w.1).hom ≫ imageHom hR hC hC' f g
  let F := runAt (forgetObj (transportObj (RootedChainPoint.toBase k H X) hR f w'.1)) E
  obtain ⟨hs, hall', honly'⟩ := step_runs (forgetObj w'.1) hD hall @honly
  have hE' := isComap_transport_run hR f hE w'.1
  have hone' : ∀ p, p = F :=
    eq_runAt_of_forall (forgetObj (transportObj (RootedChainPoint.toBase k H X) hR f w'.1)) hone
  have hm : ChainPoint.Hom.comp (RootedChainPoint.Hom.chain w.2.1) G.1 =
      RootedChainPoint.Hom.chain w'.2.1 :=
    congrArg Subtype.val (comp_eq_of_square hg :)
  have hG : ChainPoint.Hom.comp (RootedChainPoint.Hom.chain t) G.1 =
      ChainPoint.Hom.comp g.1 (RootedChainPoint.Hom.chain t') :=
    ((Category.assoc (rootedTransportChain hR f w.1) _ _).symm.trans (congrArg (· ≫ _)
      (transportHom_comp_forgetTransportIso hR hC @hC' f w.1))).trans
        (transportHom_comp_imageHom hR hC @hC' f g)
  have : IsIso (RootedChainPoint.Hom.chain t).map := isIso_map_rootedTransportHom hR f w.1
  have : IsIso (RootedChainPoint.Hom.chain t').map := isIso_map_rootedTransportHom hR f w'.1
  obtain ⟨χ₀, ⟨hχ, h₁, h₃⟩, hu⟩ := existsUnique_hom_over_step hinv @hpush hmul @hcomp g.1 t t' G.1
    hG w.2.1 w'.2.1 hm hs hall' honly' F hE' (isComap_runAt g D₁) r hr
  have hnat : ∀ χ : w.1 ⟶ w'.1, forgetMap χ = g → forgetMap (TR.map χ) = G := fun χ hc =>
    ((Iso.eq_comp_inv (forgetTransportIso hR hC hC' f w'.1)).2
      (forgetTransportIso_naturality hR @hR' hC @hC' f χ)).trans
        ((Category.assoc _ _ _).trans (by rw [hc]; rfl))
  have hiff := fun (χ : w.1 ⟶ w'.1) (hc : forgetMap χ = g) =>
    comp_eq_iff_root_eq g.1 t t' G.1 hG w.2.1 w'.2.1 hm (congrArg Subtype.val hc) (TR.map χ).1
      (congrArg Subtype.val (hnat χ hc))
      (existsUnique_transportMap (RootedChainPoint.toBase k H X) hR @hR' f χ).choose_spec.1.2
      F hone' hE'
  let χ : w.1 ⟶ w'.1 := rootedFibreHom χ₀
    ((congrArg ChainPoint.Hom.operation hχ).trans (chainFibre_hom_operation g))
  have hc : forgetMap χ = g := Subtype.ext hχ
  refine ⟨χ, ⟨hc, Subtype.ext ((hiff χ hc).2 h₃), h₁ _⟩, fun χ' ⟨hc', hm', hr'⟩ => Subtype.ext ?_⟩
  exact hu χ'.1 ⟨congrArg Subtype.val hc', fun _ => hr', (hiff χ' hc').1 (congrArg Subtype.val hm')⟩

/-- The roots of the first step of the slice, as a morphism to their gerbe. -/
abbrev firstRootGerbe (D : RootSet ρ) :=
  (sliceRoots hinv hpush hR hR' hC hC' f v).toGerbe D

/-- The morphism of the slice of chains under a morphism between roots of the first step. -/
abbrev chainsHom
    {w w' : (sliceTotal (operationTransport (RootedChainPoint.toBase k H X) hR hR' f) v).obj}
    (n : (firstRootGerbe hinv hpush hR hR' hC hC' f v D₁).obj w ⟶
      (firstRootGerbe hinv hpush hR hR' hC hC' f v D₁).obj w') :
    (sliceForget hR hR' hC hC' f v).obj w ⟶ (sliceForget hR hR' hC hC' f v).obj w' :=
  SquareRootPoint.Hom.point (P := (firstRootGerbe hinv hpush hR hR' hC hC' f v D₁).obj w)
    (Q := (firstRootGerbe hinv hpush hR hR' hC hC' f v D₁).obj w') n

/-- A morphism between roots of the first step, as data for a morphism of the slice. -/
theorem exists_sliceHom_data
    {w w' : (sliceTotal (operationTransport (RootedChainPoint.toBase k H X) hR hR' f) v).obj}
    (n : (firstRootGerbe hinv hpush hR hR' hC hC' f v D₁).obj w ⟶
      (firstRootGerbe hinv hpush hR hR' hC hC' f v D₁).obj w') :
    ∃ (g : forgetObj w.1 ⟶ forgetObj w'.1)
      (r : w.1.1.root (runAt (forgetObj w.1) D₁) →ₛₗ[(ChainPoint.Hom.map g.1).hom.toRingHom]
        w'.1.1.root (runAt (forgetObj w'.1) D₁)),
      (forgetMap w.2 ≫ (forgetTransportIso hR hC hC' f w.1).hom) ≫
          (operationTransport (chainBase k H X) hC hC' f).map g =
        forgetMap w'.2 ≫ (forgetTransportIso hR hC hC' f w'.1).hom ∧
      (∀ x y, w'.1.1.square _ (r x ⊗ₜ r y) =
        runPush hpush g.1 (isComap_runAt g D₁) (w.1.1.square _ (x ⊗ₜ y))) ∧
      (chainsHom hinv hpush hR hR' hC hC' f v n).1 = g ∧
      ∀ x, SquareRootPoint.Hom.root (P := (firstRootGerbe hinv hpush hR hR' hC hC' f v D₁).obj w)
        (Q := (firstRootGerbe hinv hpush hR hR' hC hC' f v D₁).obj w') n x = r x :=
  ⟨(chainsHom hinv hpush hR hR' hC hC' f v n).1,
    { toFun := SquareRootPoint.Hom.root (P := (firstRootGerbe hinv hpush hR hR' hC hC' f v D₁).obj w)
        (Q := (firstRootGerbe hinv hpush hR hR' hC hC' f v D₁).obj w') n
      map_add' := map_add _
      map_smul' := n.root_smul },
    (chainsHom hinv hpush hR hR' hC hC' f v n).2, fun x y => (n.map_square x y).symm, rfl,
    fun _ => rfl⟩

include hD hall honly hE hone hmul hcomp in
/-- Morphisms of the slice are seen on the first step. -/
theorem faithful_firstRootGerbe :
    (firstRootGerbe hinv hpush hR hR' hC hC' f v D₁).toFunctor.Faithful where
  map_injective {w w'} χ χ' h := by
    obtain ⟨g, r, hg, hr, hng, hnr⟩ := exists_sliceHom_data hinv @hpush hR @hR' hC @hC' f v
      ((firstRootGerbe hinv hpush hR hR' hC hC' f v D₁).map χ)
    refine CategoryOfElements.ext _ _ _ ((existsUnique_sliceHom hinv @hpush hR @hR' hC @hC' f hD
      hall @honly hE hone hmul @hcomp v w w' g hg r hr).unique ⟨hng, χ.2, hnr⟩
        ⟨?_, χ'.2, fun x => ?_⟩)
    · exact (congrArg (fun n => (chainsHom hinv hpush hR hR' hC hC' f v n).1) h).symm.trans hng
    · exact (congrArg (fun n => SquareRootPoint.Hom.root
        (P := (firstRootGerbe hinv hpush hR hR' hC hC' f v D₁).obj w)
        (Q := (firstRootGerbe hinv hpush hR hR' hC hC' f v D₁).obj w') n x) h).symm.trans (hnr x)

include hD hall honly hE hone hmul hcomp in
/-- Maps of the roots of the first step come from the slice. -/
theorem full_firstRootGerbe :
    (firstRootGerbe hinv hpush hR hR' hC hC' f v D₁).toFunctor.Full where
  map_surjective {w w'} n := by
    obtain ⟨g, r, hg, hr, hng, hnr⟩ := exists_sliceHom_data hinv @hpush hR @hR' hC @hC' f v n
    obtain ⟨χ, ⟨hc, hm, hx⟩, -⟩ := existsUnique_sliceHom hinv @hpush hR @hR' hC @hC' f hD hall
      @honly hE hone hmul @hcomp v w w' g hg r hr
    exact ⟨CategoryOfElements.homMk _ _ χ hm,
      SquareRootPoint.Hom.ext (CategoryOfElements.ext _ _ _ (hc.trans hng.symm))
        (AddMonoidHom.ext fun x => (hx x).trans (hnr x).symm)⟩

end LanglandsTheory.Hecke
