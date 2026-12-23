/-
An associator of relative Deligne–Kelly products of bimodule categories is unique up to
isomorphism.
-/
import Canon.Lemmas.HigherFusion.GappedBoundary.InducedFunctorKelly
import Canon.TensorCat.BimoduleAssociator

/-!
# Uniqueness of associators of relative Deligne–Kelly products

The proof of `TensorCat.IsAssociator.nonempty_iso`, with finitely cocomplete categories in place
of abelian ones.

* `HigherFusion.nonempty_iso_of_isAssociator`
-/

namespace HigherFusion

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat


open scoped MonoidalLeftAction MonoidalRightAction

open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LaxRightLinear
  Functor.OplaxRightLinear

universe w v u

variable {k : Type w} [Field k]

section Associator

variable {A B C D : Type u} [Category.{v} A] [MonoidalCategory A] [Category.{v} B]
  [MonoidalCategory B] [Category.{v} C] [MonoidalCategory C] [Category.{v} D]
  [MonoidalCategory D]
variable {M : Type u} [Category.{v} M] [Preadditive M] [Linear k M]
  [MonoidalLeftAction A M] [MonoidalRightAction B M]
variable {N : Type u} [Category.{v} N] [Preadditive N] [Linear k N]
  [MonoidalLeftAction B N] [MonoidalRightAction C N]
variable {K : Type u} [Category.{v} K] [Preadditive K] [Linear k K]
  [MonoidalLeftAction C K] [MonoidalRightAction D K]
variable {P : Type u} [Category.{v} P] [Preadditive P] [Linear k P]
  [MonoidalLeftAction A P] [MonoidalRightAction C P]
variable {Q : Type u} [Category.{v} Q] [Preadditive Q] [Linear k Q]
  [MonoidalLeftAction B Q] [MonoidalRightAction D Q]
variable {X : Type u} [Category.{v} X] [Preadditive X] [Linear k X]
  [MonoidalLeftAction A X] [MonoidalRightAction D X] [BimoduleCategory A D X]
variable {Y : Type u} [Category.{v} Y] [Preadditive Y] [Linear k Y]
  [MonoidalLeftAction A Y] [MonoidalRightAction D Y] [BimoduleCategory A D Y]

/-- An associator is unique up to isomorphism of bimodule functors: when `bP : M × N → P` and
`bX : P × K → X` are relative Deligne–Kelly products, the right action of `C` on `P` and the
outer actions on `X` and `Y` are right exact linear in the module variable and the target
`Y` has finite colimits, two bimodule functors `X → Y` that are associators for the same four
balanced functors are isomorphic. -/
theorem nonempty_iso_of_isAssociator [BimoduleCategory A B M] [BimoduleCategory B C N]
    [BimoduleCategory C D K] [BimoduleCategory A C P] [BimoduleCategory B D Q]
    {bP : BalancedFunctor k B M N P}
    [∀ n : N, Functor.LeftLinear (bP.functor.flip.obj n) A]
    [∀ m : M, Functor.RightLinear (bP.functor.obj m) C]
    {bX : BalancedFunctor k C P K X}
    [∀ x : K, Functor.LeftLinear (bX.functor.flip.obj x) A]
    [∀ p : P, Functor.RightLinear (bX.functor.obj p) D]
    {bQ : BalancedFunctor k C N K Q}
    [∀ x : K, Functor.LeftLinear (bQ.functor.flip.obj x) B]
    [∀ n : N, Functor.RightLinear (bQ.functor.obj n) D]
    {bY : BalancedFunctor k B M Q Y}
    [∀ q : Q, Functor.LeftLinear (bY.functor.flip.obj q) A]
    [∀ m : M, Functor.RightLinear (bY.functor.obj m) D]
    {a a' : BimoduleFunctor k A D X Y} [HasFiniteColimits Y]
    (hP : IsRelativeDeligneKellyProduct k bP)
    (hX : IsRelativeDeligneKellyProduct k bX)
    (hact : ∀ γ : C, IsRightExactLinear k ((MonoidalRightAction.curriedAction C P).obj γ))
    (hXl : ∀ α : A, IsRightExactLinear k ((MonoidalLeftAction.curriedAction A X).obj α))
    (hXr : ∀ d : D, IsRightExactLinear k ((MonoidalRightAction.curriedAction D X).obj d))
    (hYl : ∀ α : A, IsRightExactLinear k ((MonoidalLeftAction.curriedAction A Y).obj α))
    (hYr : ∀ d : D, IsRightExactLinear k ((MonoidalRightAction.curriedAction D Y).obj d))
    (h : IsAssociator bP bX bQ bY a) (h' : IsAssociator bP bX bQ bY a') :
    Nonempty (a ≅ a') := by
  obtain ⟨-, -, -, -, e, hnat, hB, hC, hl, hr⟩ := h
  obtain ⟨-, -, -, -, e', hnat', hB', hC', hl', hr'⟩ := h'
  -- the comparison on the objects `(m ⊠ n) ⊠ x` is natural
  have hη : ∀ {m m' : M} {n n' : N} {x x' : K} (f : m ⟶ m') (g : n ⟶ n') (u : x ⟶ x'),
      a.toFunctor.map ((bX.functor.map ((bP.functor.map f).app n ≫
            (bP.functor.obj m').map g)).app x ≫
          (bX.functor.obj ((bP.functor.obj m').obj n')).map u) ≫
          (e m' n' x').hom ≫ (e' m' n' x').inv =
        (e m n x).hom ≫ (e' m n x).inv ≫
          a'.toFunctor.map ((bX.functor.map ((bP.functor.map f).app n ≫
              (bP.functor.obj m').map g)).app x ≫
            (bX.functor.obj ((bP.functor.obj m').obj n')).map u) := by
    intro m m' n n' x x' f g u
    rw [← Category.assoc, hnat f g u, Category.assoc, Category.assoc]
    congr 1
    rw [Iso.eq_inv_comp, ← Category.assoc, ← Category.assoc, Iso.comp_inv_eq, Category.assoc]
    exact (hnat' f g u).symm
  -- first step: for every `x`, an isomorphism of functors of the variable `p` of `P`
  have step : ∀ x : K, ∃ φ : bX.functor.flip.obj x ⋙ a.toFunctor ≅
      bX.functor.flip.obj x ⋙ a'.toFunctor, ∀ (m : M) (n : N),
        φ.hom.app ((bP.functor.obj m).obj n) = (e m n x).hom ≫ (e' m n x).inv := by
    intro x
    refine exists_iso_of_kelly hP ((bX.isRightExactBilinear.2 x).comp a.isRightExactLinear)
      ((bX.isRightExactBilinear.2 x).comp a'.isRightExactLinear)
      (fun m n => e m n x ≪≫ (e' m n x).symm) ?_ ?_
    · intro m m' n n' f g
      have h1 := hη f g (𝟙 x)
      simpa using h1
    · intro m β n
      change a.toFunctor.map ((bX.functor.map (bP.balancing m β n).hom).app x) ≫
          (e m (β ⊙ₗ n) x).hom ≫ (e' m (β ⊙ₗ n) x).inv =
        ((e (m ⊙ᵣ β) n x).hom ≫ (e' (m ⊙ᵣ β) n x).inv) ≫
          a'.toFunctor.map ((bX.functor.map (bP.balancing m β n).hom).app x)
      rw [← cancel_mono ((e' m (β ⊙ₗ n) x).hom ≫
        (bY.functor.obj m).map (δₗ (bQ.functor.flip.obj x) β n))]
      simp only [Category.assoc, Iso.inv_hom_id_assoc]
      rw [hB, hB', Iso.inv_hom_id_assoc]
  choose θ hθ using step
  -- the isomorphisms of the first step are natural in `x`
  have hθx : ∀ {x x' : K} (u : x ⟶ x') (p : P),
      a.toFunctor.map ((bX.functor.obj p).map u) ≫ (θ x').hom.app p =
        (θ x).hom.app p ≫ a'.toFunctor.map ((bX.functor.obj p).map u) := by
    intro x x' u p
    have key : Functor.whiskerRight (bX.functor.flip.map u) a.toFunctor ≫ (θ x').hom =
        (θ x).hom ≫ Functor.whiskerRight (bX.functor.flip.map u) a'.toFunctor := by
      refine detectsNatTrans_of_kelly hP ((bX.isRightExactBilinear.2 x).comp a.isRightExactLinear)
        ((bX.isRightExactBilinear.2 x').comp a'.isRightExactLinear) _ _ (fun m n => ?_)
      have h1 := hη (𝟙 m) (𝟙 n) u
      simp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.flip_map_app, hθ]
      simpa using h1
    simpa using congrArg (fun t => t.app p) key
  -- and compatible with the balancing of `bX`
  have hθbal : ∀ (p : P) (γ : C) (x : K),
      a.toFunctor.map (bX.balancing p γ x).hom ≫ (θ (γ ⊙ₗ x)).hom.app p =
        (θ x).hom.app (p ⊙ᵣ γ) ≫ a'.toFunctor.map (bX.balancing p γ x).hom := by
    intro p γ x
    have hbn : ∀ {p p' : P} (f : p ⟶ p'),
        (bX.functor.map (f ⊵ᵣ γ)).app x ≫ (bX.balancing p' γ x).hom =
          (bX.balancing p γ x).hom ≫ (bX.functor.map f).app (γ ⊙ₗ x) := by
      intro p p' f
      simpa using bX.balancing_naturality f (𝟙 γ) (𝟙 x)
    let τ₁ : (MonoidalRightAction.curriedAction C P).obj γ ⋙ bX.functor.flip.obj x ⋙
        a.toFunctor ⟶ bX.functor.flip.obj (γ ⊙ₗ x) ⋙ a'.toFunctor :=
      { app := fun p => a.toFunctor.map (bX.balancing p γ x).hom ≫ (θ (γ ⊙ₗ x)).hom.app p
        naturality := fun p p' f => by
          change a.toFunctor.map ((bX.functor.map (f ⊵ᵣ γ)).app x) ≫
              a.toFunctor.map (bX.balancing p' γ x).hom ≫ (θ (γ ⊙ₗ x)).hom.app p' =
            (a.toFunctor.map (bX.balancing p γ x).hom ≫ (θ (γ ⊙ₗ x)).hom.app p) ≫
              a'.toFunctor.map ((bX.functor.map f).app (γ ⊙ₗ x))
          have h1 := (θ (γ ⊙ₗ x)).hom.naturality f
          change a.toFunctor.map ((bX.functor.map f).app (γ ⊙ₗ x)) ≫
              (θ (γ ⊙ₗ x)).hom.app p' =
            (θ (γ ⊙ₗ x)).hom.app p ≫ a'.toFunctor.map ((bX.functor.map f).app (γ ⊙ₗ x)) at h1
          rw [← Category.assoc, ← Functor.map_comp, hbn f, Functor.map_comp, Category.assoc,
            Category.assoc, h1] }
    let τ₂ : (MonoidalRightAction.curriedAction C P).obj γ ⋙ bX.functor.flip.obj x ⋙
        a.toFunctor ⟶ bX.functor.flip.obj (γ ⊙ₗ x) ⋙ a'.toFunctor :=
      { app := fun p => (θ x).hom.app (p ⊙ᵣ γ) ≫ a'.toFunctor.map (bX.balancing p γ x).hom
        naturality := fun p p' f => by
          change a.toFunctor.map ((bX.functor.map (f ⊵ᵣ γ)).app x) ≫
              (θ x).hom.app (p' ⊙ᵣ γ) ≫ a'.toFunctor.map (bX.balancing p' γ x).hom =
            ((θ x).hom.app (p ⊙ᵣ γ) ≫ a'.toFunctor.map (bX.balancing p γ x).hom) ≫
              a'.toFunctor.map ((bX.functor.map f).app (γ ⊙ₗ x))
          have h1 := (θ x).hom.naturality (f ⊵ᵣ γ)
          change a.toFunctor.map ((bX.functor.map (f ⊵ᵣ γ)).app x) ≫
              (θ x).hom.app (p' ⊙ᵣ γ) =
            (θ x).hom.app (p ⊙ᵣ γ) ≫ a'.toFunctor.map ((bX.functor.map (f ⊵ᵣ γ)).app x) at h1
          rw [← Category.assoc, h1, Category.assoc, Category.assoc, ← Functor.map_comp,
            ← Functor.map_comp, hbn f] }
    have key : τ₁ = τ₂ := by
      refine detectsNatTrans_of_kelly hP
        ((hact γ).comp ((bX.isRightExactBilinear.2 x).comp a.isRightExactLinear))
        ((bX.isRightExactBilinear.2 (γ ⊙ₗ x)).comp a'.isRightExactLinear) _ _ (fun m n => ?_)
      change a.toFunctor.map (bX.balancing ((bP.functor.obj m).obj n) γ x).hom ≫
          (θ (γ ⊙ₗ x)).hom.app ((bP.functor.obj m).obj n) =
        (θ x).hom.app ((bP.functor.obj m).obj n ⊙ᵣ γ) ≫
          a'.toFunctor.map (bX.balancing ((bP.functor.obj m).obj n) γ x).hom
      have h1 := (θ x).hom.naturality (δᵣ (bP.functor.obj m) n γ)
      change a.toFunctor.map ((bX.functor.map (δᵣ (bP.functor.obj m) n γ)).app x) ≫
          (θ x).hom.app ((bP.functor.obj m).obj n ⊙ᵣ γ) =
        (θ x).hom.app ((bP.functor.obj m).obj (n ⊙ᵣ γ)) ≫
          a'.toFunctor.map ((bX.functor.map (δᵣ (bP.functor.obj m) n γ)).app x) at h1
      have hl : a.toFunctor.map ((bX.functor.map (δᵣ (bP.functor.obj m) n γ)).app x) ≫
          a.toFunctor.map (bX.balancing ((bP.functor.obj m).obj n) γ x).hom ≫
            (θ (γ ⊙ₗ x)).hom.app ((bP.functor.obj m).obj n) =
          (e m (n ⊙ᵣ γ) x).hom ≫ (bY.functor.obj m).map (bQ.balancing n γ x).hom ≫
            (e' m n (γ ⊙ₗ x)).inv := by
        rw [hθ, ← Category.assoc, ← Functor.map_comp, ← Category.assoc, hC, Category.assoc]
      have hr : a.toFunctor.map ((bX.functor.map (δᵣ (bP.functor.obj m) n γ)).app x) ≫
          (θ x).hom.app ((bP.functor.obj m).obj n ⊙ᵣ γ) ≫
            a'.toFunctor.map (bX.balancing ((bP.functor.obj m).obj n) γ x).hom =
          (e m (n ⊙ᵣ γ) x).hom ≫ (bY.functor.obj m).map (bQ.balancing n γ x).hom ≫
            (e' m n (γ ⊙ₗ x)).inv := by
        rw [reassoc_of% h1, hθ, Category.assoc, ← Functor.map_comp]
        congr 1
        rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
        exact hC' m n γ x
      rw [← cancel_epi (a.toFunctor.map ((bX.functor.map (δᵣ (bP.functor.obj m) n γ)).app x)),
        hl, hr]
    exact congrArg (fun t => t.app p) key
  -- second step: the isomorphisms of the first step extend to an isomorphism on `X`
  obtain ⟨φ, hφ⟩ := exists_iso_of_kelly hX a.isRightExactLinear a'.isRightExactLinear
    (fun p x => (θ x).app p)
    (fun {p p' x x'} f u => by
      have h1 := (θ x).hom.naturality f
      change a.toFunctor.map ((bX.functor.map f).app x) ≫ (θ x).hom.app p' =
        (θ x).hom.app p ≫ a'.toFunctor.map ((bX.functor.map f).app x) at h1
      change a.toFunctor.map ((bX.functor.map f).app x ≫ (bX.functor.obj p').map u) ≫
          (θ x').hom.app p' =
        (θ x).hom.app p ≫
          a'.toFunctor.map ((bX.functor.map f).app x ≫ (bX.functor.obj p').map u)
      rw [Functor.map_comp, Functor.map_comp, Category.assoc, hθx u p', reassoc_of% h1])
    (fun p γ x => hθbal p γ x)
  have hφe : ∀ (m : M) (n : N) (x : K),
      φ.hom.app ((bX.functor.obj ((bP.functor.obj m).obj n)).obj x) =
        (e m n x).hom ≫ (e' m n x).inv := fun m n x => (hφ _ x).trans (hθ x m n)
  -- the isomorphism is compatible with the left lineators
  have hleft : ∀ (α : A) (p : X),
      δₗ a.toFunctor α p ≫ (α ⊴ₗ φ.hom.app p) = φ.hom.app (α ⊙ₗ p) ≫ δₗ a'.toFunctor α p := by
    intro α p
    let τ₁ : (MonoidalLeftAction.curriedAction A X).obj α ⋙ a.toFunctor ⟶
        a'.toFunctor ⋙ (MonoidalLeftAction.curriedAction A Y).obj α :=
      { app := fun p => δₗ a.toFunctor α p ≫ (α ⊴ₗ φ.hom.app p)
        naturality := fun p p' f => by
          change a.toFunctor.map (α ⊴ₗ f) ≫ δₗ a.toFunctor α p' ≫ (α ⊴ₗ φ.hom.app p') =
            (δₗ a.toFunctor α p ≫ (α ⊴ₗ φ.hom.app p)) ≫ (α ⊴ₗ a'.toFunctor.map f)
          rw [δₗ_naturality_right_assoc, Category.assoc,
            ← MonoidalLeftAction.actionHomRight_comp, ← MonoidalLeftAction.actionHomRight_comp,
            φ.hom.naturality] }
    let τ₂ : (MonoidalLeftAction.curriedAction A X).obj α ⋙ a.toFunctor ⟶
        a'.toFunctor ⋙ (MonoidalLeftAction.curriedAction A Y).obj α :=
      { app := fun p => φ.hom.app (α ⊙ₗ p) ≫ δₗ a'.toFunctor α p
        naturality := fun p p' f => by
          change a.toFunctor.map (α ⊴ₗ f) ≫ φ.hom.app (α ⊙ₗ p') ≫ δₗ a'.toFunctor α p' =
            (φ.hom.app (α ⊙ₗ p) ≫ δₗ a'.toFunctor α p) ≫ (α ⊴ₗ a'.toFunctor.map f)
          rw [← Category.assoc, φ.hom.naturality, Category.assoc, Category.assoc,
            δₗ_naturality_right] }
    have key : τ₁ = τ₂ := by
      refine detectsNatTrans_of_kelly hX ((hXl α).comp a.isRightExactLinear)
        (a'.isRightExactLinear.comp (hYl α)) _ _ (fun q x => ?_)
      have key' : Functor.whiskerLeft (bX.functor.flip.obj x) τ₁ =
          Functor.whiskerLeft (bX.functor.flip.obj x) τ₂ := by
        refine detectsNatTrans_of_kelly hP
          ((bX.isRightExactBilinear.2 x).comp ((hXl α).comp a.isRightExactLinear))
          ((bX.isRightExactBilinear.2 x).comp (a'.isRightExactLinear.comp (hYl α)))
          _ _ (fun m n => ?_)
        change δₗ a.toFunctor α ((bX.functor.obj ((bP.functor.obj m).obj n)).obj x) ≫
            (α ⊴ₗ φ.hom.app ((bX.functor.obj ((bP.functor.obj m).obj n)).obj x)) =
          φ.hom.app (α ⊙ₗ (bX.functor.obj ((bP.functor.obj m).obj n)).obj x) ≫
            δₗ a'.toFunctor α ((bX.functor.obj ((bP.functor.obj m).obj n)).obj x)
        have h1 := φ.hom.naturality ((bX.functor.map (δₗ (bP.functor.flip.obj n) α m)).app x ≫
          δₗ (bX.functor.flip.obj x) α ((bP.functor.obj m).obj n))
        change a.toFunctor.map ((bX.functor.map (δₗ (bP.functor.flip.obj n) α m)).app x ≫
              δₗ (bX.functor.flip.obj x) α ((bP.functor.obj m).obj n)) ≫
            φ.hom.app (α ⊙ₗ (bX.functor.obj ((bP.functor.obj m).obj n)).obj x) =
          φ.hom.app ((bX.functor.obj ((bP.functor.obj (α ⊙ₗ m)).obj n)).obj x) ≫
            a'.toFunctor.map ((bX.functor.map (δₗ (bP.functor.flip.obj n) α m)).app x ≫
              δₗ (bX.functor.flip.obj x) α ((bP.functor.obj m).obj n)) at h1
        have h2 := hl α m n x
        have h3 := hl' α m n x
        rw [← cancel_epi (a.toFunctor.map
          ((bX.functor.map (δₗ (bP.functor.flip.obj n) α m)).app x ≫
            δₗ (bX.functor.flip.obj x) α ((bP.functor.obj m).obj n))), reassoc_of% h1, hφe,
          hφe, MonoidalLeftAction.actionHomRight_comp, reassoc_of% h2, Category.assoc]
        congr 1
        rw [Iso.eq_inv_comp, ← reassoc_of% h3, ← MonoidalLeftAction.actionHomRight_comp,
          Iso.hom_inv_id, MonoidalLeftAction.actionHomRight_id, Category.comp_id]
      exact congrArg (fun t => t.app q) key'
    exact congrArg (fun t => t.app p) key
  -- and with the right lineators
  have hright : ∀ (p : X) (d : D),
      δᵣ a.toFunctor p d ≫ (φ.hom.app p ⊵ᵣ d) = φ.hom.app (p ⊙ᵣ d) ≫ δᵣ a'.toFunctor p d := by
    intro p d
    let τ₁ : (MonoidalRightAction.curriedAction D X).obj d ⋙ a.toFunctor ⟶
        a'.toFunctor ⋙ (MonoidalRightAction.curriedAction D Y).obj d :=
      { app := fun p => δᵣ a.toFunctor p d ≫ (φ.hom.app p ⊵ᵣ d)
        naturality := fun p p' f => by
          change a.toFunctor.map (f ⊵ᵣ d) ≫ δᵣ a.toFunctor p' d ≫ (φ.hom.app p' ⊵ᵣ d) =
            (δᵣ a.toFunctor p d ≫ (φ.hom.app p ⊵ᵣ d)) ≫ (a'.toFunctor.map f ⊵ᵣ d)
          rw [δᵣ_naturality_left_assoc, Category.assoc,
            ← MonoidalRightAction.comp_actionHomLeft, ← MonoidalRightAction.comp_actionHomLeft,
            φ.hom.naturality] }
    let τ₂ : (MonoidalRightAction.curriedAction D X).obj d ⋙ a.toFunctor ⟶
        a'.toFunctor ⋙ (MonoidalRightAction.curriedAction D Y).obj d :=
      { app := fun p => φ.hom.app (p ⊙ᵣ d) ≫ δᵣ a'.toFunctor p d
        naturality := fun p p' f => by
          change a.toFunctor.map (f ⊵ᵣ d) ≫ φ.hom.app (p' ⊙ᵣ d) ≫ δᵣ a'.toFunctor p' d =
            (φ.hom.app (p ⊙ᵣ d) ≫ δᵣ a'.toFunctor p d) ≫ (a'.toFunctor.map f ⊵ᵣ d)
          rw [← Category.assoc, φ.hom.naturality, Category.assoc, Category.assoc,
            δᵣ_naturality_left] }
    have key : τ₁ = τ₂ := by
      refine detectsNatTrans_of_kelly hX ((hXr d).comp a.isRightExactLinear)
        (a'.isRightExactLinear.comp (hYr d)) _ _ (fun q x => ?_)
      have key' : Functor.whiskerLeft (bX.functor.flip.obj x) τ₁ =
          Functor.whiskerLeft (bX.functor.flip.obj x) τ₂ := by
        refine detectsNatTrans_of_kelly hP
          ((bX.isRightExactBilinear.2 x).comp ((hXr d).comp a.isRightExactLinear))
          ((bX.isRightExactBilinear.2 x).comp (a'.isRightExactLinear.comp (hYr d)))
          _ _ (fun m n => ?_)
        change δᵣ a.toFunctor ((bX.functor.obj ((bP.functor.obj m).obj n)).obj x) d ≫
            (φ.hom.app ((bX.functor.obj ((bP.functor.obj m).obj n)).obj x) ⊵ᵣ d) =
          φ.hom.app ((bX.functor.obj ((bP.functor.obj m).obj n)).obj x ⊙ᵣ d) ≫
            δᵣ a'.toFunctor ((bX.functor.obj ((bP.functor.obj m).obj n)).obj x) d
        have h1 := φ.hom.naturality (δᵣ (bX.functor.obj ((bP.functor.obj m).obj n)) x d)
        have h2 := hr m n x d
        have h3 := hr' m n x d
        rw [← cancel_epi (a.toFunctor.map
          (δᵣ (bX.functor.obj ((bP.functor.obj m).obj n)) x d)), reassoc_of% h1, hφe, hφe,
          MonoidalRightAction.comp_actionHomLeft, reassoc_of% h2, Category.assoc]
        congr 1
        rw [Iso.eq_inv_comp, ← reassoc_of% h3, ← MonoidalRightAction.comp_actionHomLeft,
          Iso.hom_inv_id, MonoidalRightAction.id_actionHomLeft, Category.comp_id]
      exact congrArg (fun t => t.app q) key'
    exact congrArg (fun t => t.app p) key
  let η : a ⟶ a' := ⟨φ.hom, hleft, hright⟩
  have hη : IsIso η := BimoduleFunctor.isIso_of_isIso_val η (inferInstanceAs (IsIso φ.hom))
  exact ⟨asIso η⟩

end Associator

end HigherFusion
