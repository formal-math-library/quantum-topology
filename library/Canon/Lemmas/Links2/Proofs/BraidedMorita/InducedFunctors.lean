/-
Functors induced on composites and on products of centred bimodule categories.
-/
import Canon.BraidedDualizability.RigidBrTens.Proofs.HInduced
import Canon.BraidedDualizability.RigidBrTens.Proofs.ProductFunctor
import Canon.PrTensor.InducedFunctor

/-!
# Functors induced on composites and products of centred bimodule categories

Let `k` be a field in the universe `u`, and let all categories have objects in `Type (u + 1)` and
morphisms in `Type u`.  Two functors of centred bimodule categories induce functors between
composites along a 1-morphism, between composites along an object and between products.  The proofs
and the official definitions say that a functor is induced by the same isomorphisms on pure tensors,
the first with the lineators of the functors, the second with their inverses.

## Main statements

* `Published2.Links.BraidedMorita.isInducedFunctor_iff`: composites along a 1-morphism.
* `Published2.Links.BraidedMorita.isHInducedFunctor_iff`: composites along an object.
* `Published2.Links.BraidedMorita.isProductFunctor_iff`: products.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory PrTensor Canon.Bridge.PrTensorCells
  BraidedDualizability
open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LaxRightLinear Functor.OplaxRightLinear

open scoped MonoidalLeftAction MonoidalRightAction CategoryTheory.Prod

universe u

namespace Published2.Links.BraidedMorita

attribute [local instance] endofunctorMonoidalCategory PrTensor.sectLMonoidal
  PrTensor.sectRMonoidal brBraided bimoduleCategory carrier_monoidalPreadditive
  carrier_monoidalLinear leftFunctorMonoidal rightFunctorMonoidal algLeftMonoidal algRightMonoidal

/-- An equation between two composites of three isomorphisms, read through the inverses. -/
theorem comp_eq_comp_iff {K : Type*} [Category K] {a b c d e s : K} (y : a ≅ b) (x : b ≅ c)
    (f : c ≅ d) (z : a ≅ e) (l : e ≅ s) (g : s ≅ d) :
    y.hom ≫ x.hom ≫ f.hom = z.hom ≫ l.hom ≫ g.hom ↔
      x.inv ≫ y.inv ≫ z.hom = f.hom ≫ g.inv ≫ l.inv := by
  constructor
  · intro h
    have := congrArg (fun q => x.inv ≫ y.inv ≫ q ≫ g.inv ≫ l.inv) h
    simpa using this.symm
  · intro h
    have := congrArg (fun q => y.hom ≫ x.hom ≫ q ≫ l.hom ≫ g.hom) h
    simpa using this.symm

/-- The same for an equation whose last morphism comes from isomorphisms in the two variables of a
functor of two variables. -/
theorem comp_eq_comp_pair_iff {K L V : Type*} [Category K] [Category L] [Category V]
    (T : K ⥤ L ⥤ V) {m m' : K} (i : m ≅ m') {n n' : L} (j : n ≅ n') {a b c e : V} (y : a ≅ b)
    (x : b ≅ c) (f : c ≅ (T.obj m').obj n') (z : a ≅ e) (l : e ≅ (T.obj m).obj n) :
    y.hom ≫ x.hom ≫ f.hom = z.hom ≫ l.hom ≫ (T.map i.hom).app n ≫ (T.obj m').map j.hom ↔
      x.inv ≫ y.inv ≫ z.hom =
        f.hom ≫ (T.map i.inv).app n' ≫ (T.obj m).map j.inv ≫ l.inv := by
  refine (comp_eq_comp_iff y x f z l ((T.mapIso i).app n ≪≫ (T.obj m').mapIso j)).trans ?_
  simp

variable {k : Type u} [Field k]

section Vertical

variable {A B : BrTensCat k} {C D E : CentralAlg A B} {M M' : CenteredBimod C D}
  {N N' : CenteredBimod D E} {Q Q' : CenteredBimod C E}

/-- **Composites along a 1-morphism.**  A functor between official composites of centred bimodule
categories is induced by two functors exactly when it is so in the sense of the proofs. -/
theorem isInducedFunctor_iff (c : CenteredBimod.Composite M N Q)
    (c' : CenteredBimod.Composite M' N' Q') (F : M ⟶ M') (G : N ⟶ N') (H : Q ⟶ Q') :
    CenteredBimod.IsInducedFunctor c c' F G H ↔
      Canon.IsVerticallyInduced (bimodComposite c.toComposite) (bimodComposite c'.toComposite)
        (centeredHom F) (centeredHom G) (centeredHom H) := by
  let F₀ := F.toHom.toBimoduleFunctor.toFunctor
  let G₀ := G.toHom.toBimoduleFunctor.toFunctor
  let H₀ := H.toHom.toBimoduleFunctor.toFunctor
  have hl := fun (e : ∀ (m : M.carrier) (n : N.carrier), _) (a : C.carrier) (m : M.carrier)
      (n : N.carrier) => comp_eq_comp_iff
    (Functor.LeftLinear.μₗIso H₀ a ((c.toComposite.functor.functor.obj m).obj n))
    (H₀.mapIso (Functor.LeftLinear.μₗIso (c.toComposite.functor.functor.flip.obj n) a m))
    (e (a ⊙ₗ m) n) ((MonoidalLeftAction.actionLeft Q'.carrier a).mapIso (e m n))
    (Functor.LeftLinear.μₗIso (c'.toComposite.functor.functor.flip.obj (G₀.obj n)) a (F₀.obj m))
    ((c'.toComposite.functor.functor.mapIso (Functor.LeftLinear.μₗIso F₀ a m)).app (G₀.obj n))
  have hr := fun (e : ∀ (m : M.carrier) (n : N.carrier), _) (m : M.carrier) (n : N.carrier)
      (x : E.carrier) => comp_eq_comp_iff
    (Functor.RightLinear.μᵣIso H₀ ((c.toComposite.functor.functor.obj m).obj n) x)
    (H₀.mapIso (Functor.RightLinear.μᵣIso (c.toComposite.functor.functor.obj m) n x))
    (e m (n ⊙ᵣ x)) ((MonoidalRightAction.actionRight Q'.carrier x).mapIso (e m n))
    (Functor.RightLinear.μᵣIso (c'.toComposite.functor.functor.obj (F₀.obj m)) (G₀.obj n) x)
    ((c'.toComposite.functor.functor.obj (F₀.obj m)).mapIso (Functor.RightLinear.μᵣIso G₀ n x))
  constructor
  · rintro ⟨e, h₁, h₂, h₃, h₄⟩
    exact ⟨⟨e, fun f _ _ g => h₁ f g, h₂, fun a m n => (hl e a m n).2 (h₃ a m n),
      fun m n x => (hr e m n x).2 (h₄ m n x)⟩⟩
  · rintro ⟨φ⟩
    exact ⟨φ.iso, fun f g => φ.naturality f g, φ.balance,
      fun a m n => (hl φ.iso a m n).1 (φ.leftAction a m n),
      fun m n x => (hr φ.iso m n x).1 (φ.rightAction m n x)⟩

end Vertical

section Horizontal

attribute [local instance] PrTensor.CentralAlg.leftAction PrTensor.CentralAlg.rightAction
  PrTensor.CenteredBimod.leftAction PrTensor.CenteredBimod.rightAction
  PrTensor.CentralAlg.Composite.monoidal

variable {A₁ A₂ A₃ : BrTensCat k} {C₁ D₁ : CentralAlg A₁ A₂} {C₂ D₂ : CentralAlg A₂ A₃}
  {CC DD : CentralAlg A₁ A₃} {M M' : CenteredBimod C₁ D₁} {N N' : CenteredBimod C₂ D₂}
  {cC : CentralAlg.Composite C₁ C₂ CC} {cD : CentralAlg.Composite D₁ D₂ DD}
  {Q Q' : CenteredBimod CC DD}

/-- **Composites along an object.**  A functor between official composites of centred bimodule
categories along the middle braided tensor category is induced by two functors exactly when it is so
in the sense of the proofs. -/
theorem isHInducedFunctor_iff (c : CenteredBimod.HComposite M N cC cD Q)
    (c' : CenteredBimod.HComposite M' N' cC cD Q') (F : M ⟶ M') (G : N ⟶ N') (H : Q ⟶ Q') :
    CenteredBimod.IsHInducedFunctor c c' F G H ↔
      Canon.IsHorizontallyInduced (hcompositeForward c) (hcompositeForward c') (centeredHom F)
        (centeredHom G) (centeredHom H) := by
  let F₀ := F.toHom.toBimoduleFunctor.toFunctor
  let G₀ := G.toHom.toBimoduleFunctor.toFunctor
  let H₀ := H.toHom.toBimoduleFunctor.toFunctor
  have hl := fun (e : ∀ (m : M.carrier) (n : N.carrier), _) (c₁ : C₁.carrier) (c₂ : C₂.carrier)
      (m : M.carrier) (n : N.carrier) => comp_eq_comp_pair_iff c'.functor.functor
    (Functor.LeftLinear.μₗIso F₀ c₁ m) (Functor.LeftLinear.μₗIso G₀ c₂ n)
    (Functor.LeftLinear.μₗIso H₀ ((cC.balanced.functor.obj c₁).obj c₂)
      ((c.functor.functor.obj m).obj n))
    (H₀.mapIso (c.leftIso c₁ c₂ m n).symm) (e (c₁ ⊙ₗ m) (c₂ ⊙ₗ n))
    ((MonoidalLeftAction.actionLeft Q'.carrier _).mapIso (e m n))
    (c'.leftIso c₁ c₂ (F₀.obj m) (G₀.obj n)).symm
  have hr := fun (e : ∀ (m : M.carrier) (n : N.carrier), _) (m : M.carrier) (n : N.carrier)
      (d₁ : D₁.carrier) (d₂ : D₂.carrier) => comp_eq_comp_pair_iff c'.functor.functor
    (Functor.RightLinear.μᵣIso F₀ m d₁) (Functor.RightLinear.μᵣIso G₀ n d₂)
    (Functor.RightLinear.μᵣIso H₀ ((c.functor.functor.obj m).obj n)
      ((cD.balanced.functor.obj d₁).obj d₂))
    (H₀.mapIso (c.rightIso m n d₁ d₂).symm) (e (m ⊙ᵣ d₁) (n ⊙ᵣ d₂))
    ((MonoidalRightAction.actionRight Q'.carrier _).mapIso (e m n))
    (c'.rightIso (F₀.obj m) (G₀.obj n) d₁ d₂).symm
  constructor
  · rintro ⟨e, h₁, h₂, h₃, h₄⟩
    exact ⟨⟨e, fun f _ _ g => h₁ f g, h₂, fun p m n => (hl e p.1 p.2 m n).2 (h₃ p.1 p.2 m n),
      fun m n q => (hr e m n q.1 q.2).2 (h₄ m n q.1 q.2)⟩⟩
  · rintro ⟨φ⟩
    exact ⟨φ.iso, fun f g => φ.naturality f g, φ.balance,
      fun c₁ c₂ m n => (hl φ.iso c₁ c₂ m n).1 (φ.leftAction (c₁, c₂) m n),
      fun m n d₁ d₂ => (hr φ.iso m n d₁ d₂).1 (φ.rightAction m n (d₁, d₂))⟩

end Horizontal

section Product

variable {X X' XX Y Y' YY : BrTensCat k} {C D : CentralAlg X Y} {C' D' : CentralAlg X' Y'}
  {CC DD : CentralAlg XX YY} {PX : BrTensCat.Product X X' XX} {PY : BrTensCat.Product Y Y' YY}
  {PC : CentralAlg.Product C C' PX PY CC} {PD : CentralAlg.Product D D' PX PY DD}
  {M N : CenteredBimod C D} {M' N' : CenteredBimod C' D'} {Q R : CenteredBimod CC DD}

/-- **Products.**  A functor between official products of centred bimodule categories is the product
of two functors exactly when it is so in the sense of the proofs. -/
theorem isProductFunctor_iff (E : CenteredBimod.Product M M' PC PD Q)
    (E' : CenteredBimod.Product N N' PC PD R) (F : M ⟶ N) (G : M' ⟶ N') (H : Q ⟶ R) :
    BimodCatB.IsProductFunctor E.toExternalProduct E'.toExternalProduct F.toHom G.toHom H.toHom ↔
      Canon.IsProductFunctor (centeredProduct E) (centeredProduct E') (centeredHom F)
        (centeredHom G) (centeredHom H) := by
  let F₀ := F.toHom.toBimoduleFunctor.toFunctor
  let G₀ := G.toHom.toBimoduleFunctor.toFunctor
  let H₀ := H.toHom.toBimoduleFunctor.toFunctor
  have hl := fun (e : ∀ (m : M.carrier) (n : M'.carrier), _) (a₁ : C.carrier) (a₂ : C'.carrier)
      (m : M.carrier) (n : M'.carrier) => comp_eq_comp_pair_iff E'.toExternalProduct.functor
    (Functor.LeftLinear.μₗIso F₀ a₁ m) (Functor.LeftLinear.μₗIso G₀ a₂ n)
    (Functor.LeftLinear.μₗIso H₀ (PC.toProduct.functor.obj (a₁, a₂))
      ((E.toExternalProduct.functor.obj m).obj n))
    (H₀.mapIso (E.toExternalProduct.leftIso a₁ a₂ m n).symm) (e (a₁ ⊙ₗ m) (a₂ ⊙ₗ n))
    ((MonoidalLeftAction.actionLeft R.carrier _).mapIso (e m n))
    (E'.toExternalProduct.leftIso a₁ a₂ (F₀.obj m) (G₀.obj n)).symm
  have hr := fun (e : ∀ (m : M.carrier) (n : M'.carrier), _) (m : M.carrier) (n : M'.carrier)
      (b₁ : D.carrier) (b₂ : D'.carrier) => comp_eq_comp_pair_iff E'.toExternalProduct.functor
    (Functor.RightLinear.μᵣIso F₀ m b₁) (Functor.RightLinear.μᵣIso G₀ n b₂)
    (Functor.RightLinear.μᵣIso H₀ ((E.toExternalProduct.functor.obj m).obj n)
      (PD.toProduct.functor.obj (b₁, b₂)))
    (H₀.mapIso (E.toExternalProduct.rightIso m n b₁ b₂).symm) (e (m ⊙ᵣ b₁) (n ⊙ᵣ b₂))
    ((MonoidalRightAction.actionRight R.carrier _).mapIso (e m n))
    (E'.toExternalProduct.rightIso (F₀.obj m) (G₀.obj n) b₁ b₂).symm
  constructor
  · rintro ⟨e, h₁, h₃, h₄⟩
    exact ⟨⟨e, fun f _ _ g => h₁ f g, fun p m n => (hl e p.1 p.2 m n).2 (h₃ p.1 p.2 m n),
      fun m n q => (hr e m n q.1 q.2).2 (h₄ m n q.1 q.2)⟩⟩
  · rintro ⟨φ⟩
    exact ⟨φ.iso, fun f g => φ.naturality f g,
      fun a₁ a₂ m n => (hl φ.iso a₁ a₂ m n).1 (φ.leftAction (a₁, a₂) m n),
      fun m n b₁ b₂ => (hr φ.iso m n b₁ b₂).1 (φ.rightAction m n (b₁, b₂))⟩

end Product

end Published2.Links.BraidedMorita
