/-
Lineators of the re-bracketing functor of a triple relative Deligne–Kelly tensor product of
finitely cocomplete categories.
-/
import Canon.Lemmas.HigherFusion.GappedBoundary.AssociatorExistsKelly.Generation
import Canon.Lemmas.PrTensor.BalancedCentering
import Canon.Lemmas.TensorCat.Dual.Bracketing
import Canon.Lemmas.TensorCat.Dual.BracketingLeftLinear
import Canon.Lemmas.TensorCat.Dual.BracketingRightLinear

/-!
# The re-bracketing functor as a balanced functor of bimodule categories

For a re-bracketing functor `R (m ⊠ n, x) ≅ m ⊠ (n ⊠ x)` out of a relative Deligne–Kelly product:

* `HigherFusion.exists_leftLinear_of_kelly`, `HigherFusion.exists_rightLinear_of_kelly`: the
  functors of one variable of `R` are linear for the outer actions;
* `HigherFusion.exists_isBimoduleBalanced_of_kelly`: with these lineators `R` is a balanced
  functor of bimodule categories.
-/

namespace HigherFusion

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat

open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LaxRightLinear
  Functor.OplaxRightLinear

open scoped MonoidalLeftAction MonoidalRightAction

open PrTensorLemmas (IsBalancedComparison pureLeftLineator pureLeftLineator_hom
  pureLeftLineator_naturality_left)

universe u

variable {k : Type u} [Field k]
variable {A B C D : Type (u + 1)} [Category.{u} A] [MonoidalCategory A] [Category.{u} B]
  [MonoidalCategory B] [Category.{u} C] [MonoidalCategory C] [Category.{u} D]
  [MonoidalCategory D]

section LeftLinear

variable {M : Type (u + 1)} [Category.{u} M] [Preadditive M] [Linear k M]
  [MonoidalRightAction B M]
variable {N : Type (u + 1)} [Category.{u} N] [Preadditive N] [Linear k N]
  [MonoidalLeftAction B N]
variable {P : Type (u + 1)} [Category.{u} P] [Preadditive P] [Linear k P]

variable [MonoidalLeftAction A M] [BimoduleCategory A B M]
variable [MonoidalRightAction C N] [BimoduleCategory B C N]
variable [MonoidalLeftAction A P] [MonoidalRightAction C P] [BimoduleCategory A C P]

section OneSided

variable {L : Type (u + 1)} [Category.{u} L] [Preadditive L] [Linear k L]
  [MonoidalLeftAction A L] [HasFiniteColimits L]
variable {b : BalancedFunctor k B M N P}
  [∀ n : N, Functor.LeftLinear (b.functor.flip.obj n) A]
  [∀ m : M, Functor.RightLinear (b.functor.obj m) C]
  {S : BalancedFunctor k B M N L} [∀ n : N, Functor.LeftLinear (S.functor.flip.obj n) A]
  {H₀ : P ⥤ L}
  {e : ∀ (m : M) (n : N), H₀.obj ((b.functor.obj m).obj n) ≅ (S.functor.obj m).obj n}

/-- A right exact linear functor out of a relative Deligne–Kelly tensor product with a
comparison to a balanced functor whose lineators are natural in the second variable and
commute with the balancing is left linear, with the prescribed lineators at the objects
`b (m, n)`. -/
theorem exists_leftLinear_of_isBalancedComparison_of_kelly (hU : IsRelativeDeligneKellyProduct k b)
    (hb : b.IsBimoduleBalanced A C)
    (hS₁ : ∀ (a : A) (m : M) {n n' : N} (g : n ⟶ n'),
      (S.functor.obj (a ⊙ₗ m)).map g ≫ δₗ (S.functor.flip.obj n') a m =
        δₗ (S.functor.flip.obj n) a m ≫ a ⊴ₗ (S.functor.obj m).map g)
    (hS₂ : ∀ (a : A) (m : M) (β : B) (n : N),
      (S.balancing (a ⊙ₗ m) β n).hom ≫ δₗ (S.functor.flip.obj (β ⊙ₗ n)) a m =
        (S.functor.map (BimoduleCategory.middleAssocIso a m β).hom).app n ≫
          δₗ (S.functor.flip.obj n) a (m ⊙ᵣ β) ≫ a ⊴ₗ (S.balancing m β n).hom)
    (hH : IsRightExactLinear k H₀)
    (hPl : ∀ a : A, IsRightExactLinear k ((MonoidalLeftAction.curriedAction A P).obj a))
    (hLl : ∀ a : A, IsRightExactLinear k ((MonoidalLeftAction.curriedAction A L).obj a))
    (he : IsBalancedComparison b S H₀ e) :
    ∃ _ : Functor.LeftLinear H₀ A, ∀ (a : A) (m : M) (n : N),
      H₀.map (δₗ (b.functor.flip.obj n) a m) ≫ δₗ H₀ a ((b.functor.obj m).obj n) ≫
          (a ⊴ₗ (e m n).hom) =
        (e (a ⊙ₗ m) n).hom ≫ δₗ (S.functor.flip.obj n) a m := by
  have key : ∀ a : A, ∃ t : ∀ q : P, H₀.obj (a ⊙ₗ q) ≅ a ⊙ₗ H₀.obj q,
      (∀ {q q' : P} (f : q ⟶ q'),
        H₀.map (a ⊴ₗ f) ≫ (t q').hom = (t q).hom ≫ (a ⊴ₗ H₀.map f)) ∧
      ∀ (m : M) (n : N),
        (t ((b.functor.obj m).obj n)).hom = (pureLeftLineator e a m n).hom := by
    intro a
    obtain ⟨φ, hφ⟩ := exists_natIso_of_kelly hU
      ((hPl a).comp hH) (hH.comp (hLl a)) (fun m n => pureLeftLineator e a m n)
      (fun m _ _ g => pureLeftLineator_naturality_right_of_left hb hS₁ he a m g)
      (fun f n => pureLeftLineator_naturality_left he a f n)
      (fun m β n => pureLeftLineator_balancing_of_left hb hS₂ he a m β n)
    exact ⟨fun q => φ.app q, fun f => φ.hom.naturality f, hφ⟩
  choose tl hn hp using key
  refine ⟨leftLinearOfLineator H₀ tl
    (fun {a a'} f q => leftLineator_naturality_obj he f
      (detectsNatTrans_of_kelly hU ((hPl a).comp hH) (hH.comp (hLl a')))
      (fun q => (tl a q).hom) (hn a) (hp a) (fun q => (tl a' q).hom) (hn a') (hp a') q)
    (fun a _ _ g => hn a g)
    (fun a a' q => leftLineator_associativity he a a'
      (detectsNatTrans_of_kelly hU ((hPl (a ⊗ a')).comp hH)
        (hH.comp ((hLl a').comp (hLl a))))
      (fun q => (tl a q).hom) (hn a) (hp a) (fun q => (tl a' q).hom) (hn a') (hp a')
      (fun q => (tl (a ⊗ a') q).hom) (hn (a ⊗ a')) (hp (a ⊗ a')) q)
    (fun q => leftLineator_unitality he (detectsNatTrans_of_kelly hU ((hPl (𝟙_ A)).comp hH) hH)
      (fun q => (tl (𝟙_ A) q).hom) (hn (𝟙_ A)) (hp (𝟙_ A)) q), fun a m n => ?_⟩
  have h1 : H₀.map (δₗ (b.functor.flip.obj n) a m) ≫ H₀.map (μₗ (b.functor.flip.obj n) a m) =
      𝟙 _ := by
    rw [← H₀.map_comp, Functor.LeftLinear.δₗ_comp_μₗ, H₀.map_id]
  have h2 : (a ⊴ₗ (e m n).inv) ≫ (a ⊴ₗ (e m n).hom) = 𝟙 _ := by
    rw [← MonoidalLeftAction.actionHomRight_comp, Iso.inv_hom_id,
      MonoidalLeftAction.actionHomRight_id]
  change H₀.map (δₗ (b.functor.flip.obj n) a m) ≫ (tl a ((b.functor.obj m).obj n)).hom ≫
    (a ⊴ₗ (e m n).hom) = (e (a ⊙ₗ m) n).hom ≫ δₗ (S.functor.flip.obj n) a m
  rw [hp, pureLeftLineator_hom]
  simp only [Category.assoc]
  rw [reassoc_of% h1, h2]
  exact (Category.assoc _ _ _).symm.trans (Category.comp_id _)

end OneSided

section Bracketing

variable {K : Type (u + 1)} [Category.{u} K] [Preadditive K] [Linear k K]
  [MonoidalLeftAction C K]
variable {Q : Type (u + 1)} [Category.{u} Q] [Preadditive Q] [Linear k Q]
  [MonoidalLeftAction B Q] [MonoidalRightAction D Q] [BimoduleCategory B D Q]
variable {Y : Type (u + 1)} [Category.{u} Y] [Preadditive Y] [Linear k Y]
  [HasFiniteColimits Y] [MonoidalLeftAction A Y] [MonoidalRightAction D Y]
  [BimoduleCategory A D Y]
variable {bP : BalancedFunctor k B M N P}
  [∀ n : N, Functor.LeftLinear (bP.functor.flip.obj n) A]
  [∀ m : M, Functor.RightLinear (bP.functor.obj m) C]
  {bQ : BalancedFunctor k C N K Q}
  [∀ x : K, Functor.LeftLinear (bQ.functor.flip.obj x) B]
  {bY : BalancedFunctor k B M Q Y}
  [∀ q : Q, Functor.LeftLinear (bY.functor.flip.obj q) A]
  [∀ m : M, Functor.RightLinear (bY.functor.obj m) D]
  {R : BalancedFunctor k C P K Y}
  {ψ : ∀ (m : M) (n : N) (x : K), (R.functor.obj ((bP.functor.obj m).obj n)).obj x ≅
    (bY.functor.obj m).obj ((bQ.functor.obj n).obj x)}

/-- The functors `R (-, x)` of a re-bracketing functor
`R (bP (m, n), x) ≅ bY (m, bQ (n, x))` are left linear, the lineators at the objects
`bP (m, n)` being those of `bP` and of `bY` conjugated by `ψ`. -/
theorem exists_leftLinear_of_kelly (hψ : IsRightBracketing bP bQ bY R ψ)
    (hP : IsRelativeDeligneKellyProduct k bP)
    (hbP : bP.IsBimoduleBalanced A C) (hbY : bY.IsBimoduleBalanced A D)
    (hPl : ∀ a : A, IsRightExactLinear k ((MonoidalLeftAction.curriedAction A P).obj a))
    (hYl : ∀ a : A, IsRightExactLinear k ((MonoidalLeftAction.curriedAction A Y).obj a)) :
    ∃ _ : ∀ x : K, Functor.LeftLinear (R.functor.flip.obj x) A,
      ∀ (α : A) (m : M) (n : N) (x : K),
        (R.functor.map (δₗ (bP.functor.flip.obj n) α m)).app x ≫
            δₗ (R.functor.flip.obj x) α ((bP.functor.obj m).obj n) ≫ α ⊴ₗ (ψ m n x).hom =
          (ψ (α ⊙ₗ m) n x).hom ≫ δₗ (bY.functor.flip.obj ((bQ.functor.obj n).obj x)) α m := by
  have key : ∀ x : K, ∃ _ : Functor.LeftLinear (R.functor.flip.obj x) A,
      ∀ (α : A) (m : M) (n : N),
        (R.functor.map (δₗ (bP.functor.flip.obj n) α m)).app x ≫
            δₗ (R.functor.flip.obj x) α ((bP.functor.obj m).obj n) ≫ α ⊴ₗ (ψ m n x).hom =
          (ψ (α ⊙ₗ m) n x).hom ≫
            δₗ (bY.functor.flip.obj ((bQ.functor.obj n).obj x)) α m := by
    intro x
    have he : IsBalancedComparison bP
        (bY.restrictRight (bQ.functor.flip.obj x) (bQ.isRightExactBilinear.2 x))
        (R.functor.flip.obj x) (fun m n => ψ m n x) :=
      ⟨fun f n => hψ.1 f n x, fun m _ _ g => hψ.2.1 m g x, fun m β n =>
        ((Iso.comp_inv_eq ((bY.functor.obj m).mapIso
          (Functor.LeftLinear.μₗIso (bQ.functor.flip.obj x) β n))).1
            ((Category.assoc _ _ _).trans (hψ.2.2.2.1 m β n x))).trans (Category.assoc _ _ _)⟩
    exact exists_leftLinear_of_isBalancedComparison_of_kelly hP hbP
      (fun a m _ _ g => hbY.1 a m ((bQ.functor.flip.obj x).map g))
      (bY.restrictRight_balancing_δₗ (bQ.functor.flip.obj x) (bQ.isRightExactBilinear.2 x)
        (fun a m _ _ g => hbY.1 a m g) (fun a m β q => hbY.2.2.2.1 a m β q))
      (R.isRightExactBilinear.2 x) hPl hYl he
  choose ll hll using key
  exact ⟨ll, fun α m n x => hll x α m n⟩

end Bracketing

end LeftLinear

section RightLinear

variable {M : Type (u + 1)} [Category.{u} M] [Preadditive M] [Linear k M]
  [MonoidalLeftAction A M] [MonoidalRightAction B M] [BimoduleCategory A B M]
variable {N : Type (u + 1)} [Category.{u} N] [Preadditive N] [Linear k N]
  [MonoidalLeftAction B N] [MonoidalRightAction C N] [BimoduleCategory B C N]
variable {K : Type (u + 1)} [Category.{u} K] [Preadditive K] [Linear k K]
  [MonoidalLeftAction C K] [MonoidalRightAction D K] [BimoduleCategory C D K]
variable {P : Type (u + 1)} [Category.{u} P] [Preadditive P] [Linear k P]
  [MonoidalRightAction C P]
variable {Q : Type (u + 1)} [Category.{u} Q] [Preadditive Q] [Linear k Q]
  [MonoidalLeftAction B Q] [MonoidalRightAction D Q] [BimoduleCategory B D Q]
variable {Y : Type (u + 1)} [Category.{u} Y] [Preadditive Y] [Linear k Y]
  [HasFiniteColimits Y] [MonoidalLeftAction A Y] [MonoidalRightAction D Y]
  [BimoduleCategory A D Y]
variable {bP : BalancedFunctor k B M N P} [∀ m : M, Functor.RightLinear (bP.functor.obj m) C]
  {bQ : BalancedFunctor k C N K Q} [∀ x : K, Functor.LeftLinear (bQ.functor.flip.obj x) B]
  [∀ n : N, Functor.RightLinear (bQ.functor.obj n) D]
  {bY : BalancedFunctor k B M Q Y} [∀ q : Q, Functor.LeftLinear (bY.functor.flip.obj q) A]
  [∀ m : M, Functor.RightLinear (bY.functor.obj m) D]
variable {R : BalancedFunctor k C P K Y}
  {ψ : ∀ (m : M) (n : N) (x : K), (R.functor.obj ((bP.functor.obj m).obj n)).obj x ≅
    (bY.functor.obj m).obj ((bQ.functor.obj n).obj x)}

/-- The functors `R (p, -)` of a re-bracketing functor
`R (bP (m, n), x) ≅ bY (m, bQ (n, x))` are right linear, with lineators natural in `p` whose
values at `p = bP (m, n)` are those of `bQ` and of `bY` conjugated by `ψ`. -/
theorem exists_rightLinear_of_kelly (hψ : IsRightBracketing bP bQ bY R ψ)
    (hP : IsRelativeDeligneKellyProduct k bP)
    (hbQ : bQ.IsBimoduleBalanced B D) (hbY : bY.IsBimoduleBalanced A D)
    (hYr : ∀ d : D, IsRightExactLinear k ((MonoidalRightAction.curriedAction D Y).obj d)) :
    ∃ (_ : ∀ p : P, Functor.RightLinear (R.functor.obj p) D),
      (∀ {p p' : P} (f : p ⟶ p') (x : K) (d : D),
        (R.functor.map f).app (x ⊙ᵣ d) ≫ δᵣ (R.functor.obj p') x d =
          δᵣ (R.functor.obj p) x d ≫ (R.functor.map f).app x ⊵ᵣ d) ∧
      ∀ (m : M) (n : N) (x : K) (d : D),
        δᵣ (R.functor.obj ((bP.functor.obj m).obj n)) x d ≫ (ψ m n x).hom ⊵ᵣ d =
          (ψ m n (x ⊙ᵣ d)).hom ≫ (bY.functor.obj m).map (δᵣ (bQ.functor.obj n) x d) ≫
            δᵣ (bY.functor.obj m) ((bQ.functor.obj n).obj x) d := by
  have key : ∀ (x : K) (d : D),
      ∃ t : ∀ p : P, (R.functor.obj p).obj (x ⊙ᵣ d) ≅ (R.functor.obj p).obj x ⊙ᵣ d,
        (∀ {p p' : P} (g : p ⟶ p'),
          (R.functor.map g).app (x ⊙ᵣ d) ≫ (t p').hom =
            (t p).hom ≫ ((R.functor.map g).app x ⊵ᵣ d)) ∧
        ∀ (m : M) (n : N), (t ((bP.functor.obj m).obj n)).hom =
          (bracketingRightLineator ψ m n x d).hom := by
    intro x d
    obtain ⟨φ, hφ⟩ := exists_natIso_of_kelly hP (R.isRightExactBilinear.2 (x ⊙ᵣ d))
      ((R.isRightExactBilinear.2 x).comp (hYr d)) (fun m n => bracketingRightLineator ψ m n x d)
      (fun m _ _ g => hψ.rightLineator_naturality_middle hbQ m g x d)
      (fun f n => hψ.rightLineator_naturality_left hbY f n x d)
      (fun m β n => hψ.rightLineator_balancing hbQ hbY m β n x d)
    exact ⟨fun p => φ.app p, fun g => φ.hom.naturality g, hφ⟩
  choose t htn ht using key
  refine ⟨fun p => rightLinearOfLineator (R.functor.obj p) (fun x d => t x d p)
    (fun x d d' f => ?_) (fun {x x'} f d => ?_) (fun x d d' => ?_) (fun x => ?_),
    fun f x d => htn x d f, fun m n x d => ?_⟩
  · refine eq_of_naturality_of_kelly hP (H := R.functor.flip.obj (x ⊙ᵣ d))
      (H' := R.functor.flip.obj x ⋙ (MonoidalRightAction.curriedAction D Y).obj d')
      (R.isRightExactBilinear.2 _) ((R.isRightExactBilinear.2 x).comp (hYr d'))
      (f := fun p => (R.functor.obj p).map (x ⊴ᵣ f) ≫ (t x d' p).hom)
      (g := fun p => (t x d p).hom ≫ ((R.functor.obj p).obj x ⊴ᵣ f)) ?_ ?_ (fun m n => ?_) p
    · intro p p' g
      change (R.functor.map g).app (x ⊙ᵣ d) ≫ (R.functor.obj p').map (x ⊴ᵣ f) ≫ _ =
        ((R.functor.obj p).map (x ⊴ᵣ f) ≫ _) ≫ ((R.functor.map g).app x ⊵ᵣ d')
      rw [← NatTrans.naturality_assoc, htn x d' g, Category.assoc]
    · intro p p' g
      change (R.functor.map g).app (x ⊙ᵣ d) ≫ _ ≫ ((R.functor.obj p').obj x ⊴ᵣ f) =
        (_ ≫ ((R.functor.obj p).obj x ⊴ᵣ f)) ≫ ((R.functor.map g).app x ⊵ᵣ d')
      rw [reassoc_of% htn x d g,
        ← MonoidalRightAction.action_exchange ((R.functor.map g).app x) f, Category.assoc]
    · have h1 := hψ.2.2.1 m n (x ⊴ᵣ f)
      have h2 := congrArg (bY.functor.obj m).map (δᵣ_naturality_right (bQ.functor.obj n) x f)
      have h3 := δᵣ_naturality_right (bY.functor.obj m) ((bQ.functor.obj n).obj x) f
      have h4 := MonoidalRightAction.action_exchange (ψ m n x).inv f
      simp only [Functor.map_comp] at h2
      change (R.functor.obj _).map (x ⊴ᵣ f) ≫ (t x d' _).hom = (t x d _).hom ≫ (_ ⊴ᵣ f)
      rw [ht, ht, bracketingRightLineator_hom, bracketingRightLineator_hom]
      simp only [Category.assoc]
      rw [reassoc_of% h1, reassoc_of% h2, reassoc_of% h3, h4]
  · refine eq_of_naturality_of_kelly hP (H := R.functor.flip.obj (x ⊙ᵣ d))
      (H' := R.functor.flip.obj x' ⋙ (MonoidalRightAction.curriedAction D Y).obj d)
      (R.isRightExactBilinear.2 _) ((R.isRightExactBilinear.2 x').comp (hYr d))
      (f := fun p => (R.functor.obj p).map (f ⊵ᵣ d) ≫ (t x' d p).hom)
      (g := fun p => (t x d p).hom ≫ ((R.functor.obj p).map f ⊵ᵣ d)) ?_ ?_ (fun m n => ?_) p
    · intro p p' g
      change (R.functor.map g).app (x ⊙ᵣ d) ≫ (R.functor.obj p').map (f ⊵ᵣ d) ≫ _ =
        ((R.functor.obj p).map (f ⊵ᵣ d) ≫ _) ≫ ((R.functor.map g).app x' ⊵ᵣ d)
      rw [← NatTrans.naturality_assoc, htn x' d g, Category.assoc]
    · intro p p' g
      change (R.functor.map g).app (x ⊙ᵣ d) ≫ _ ≫ ((R.functor.obj p').map f ⊵ᵣ d) =
        (_ ≫ ((R.functor.obj p).map f ⊵ᵣ d)) ≫ ((R.functor.map g).app x' ⊵ᵣ d)
      have n1 : ((R.functor.map g).app x ⊵ᵣ d) ≫ ((R.functor.obj p').map f ⊵ᵣ d) =
          ((R.functor.obj p).map f ⊵ᵣ d) ≫ ((R.functor.map g).app x' ⊵ᵣ d) := by
        rw [← MonoidalRightAction.comp_actionHomLeft,
          ← MonoidalRightAction.comp_actionHomLeft, NatTrans.naturality]
      rw [reassoc_of% htn x d g, n1, Category.assoc]
    · have h1 := hψ.2.2.1 m n (f ⊵ᵣ d)
      have h2 := congrArg (bY.functor.obj m).map (δᵣ_naturality_left (bQ.functor.obj n) f d)
      have h3 := δᵣ_naturality_left (bY.functor.obj m) ((bQ.functor.obj n).map f) d
      have h4 : ((bY.functor.obj m).map ((bQ.functor.obj n).map f) ⊵ᵣ d) ≫
          ((ψ m n x').inv ⊵ᵣ d) =
          ((ψ m n x).inv ⊵ᵣ d) ≫
            ((R.functor.obj ((bP.functor.obj m).obj n)).map f ⊵ᵣ d) := by
        rw [← MonoidalRightAction.comp_actionHomLeft, ← MonoidalRightAction.comp_actionHomLeft]
        congr 1
        rw [Iso.comp_inv_eq, Category.assoc, hψ.2.2.1 m n f, Iso.inv_hom_id_assoc]
      simp only [Functor.map_comp] at h2
      change (R.functor.obj _).map (f ⊵ᵣ d) ≫ (t x' d _).hom =
        (t x d _).hom ≫ ((R.functor.obj _).map f ⊵ᵣ d)
      rw [ht, ht, bracketingRightLineator_hom, bracketingRightLineator_hom]
      simp only [Category.assoc]
      rw [reassoc_of% h1, reassoc_of% h2, reassoc_of% h3, h4]
  · refine eq_of_naturality_of_kelly hP (H := R.functor.flip.obj (x ⊙ᵣ (d ⊗ d')))
      (H' := R.functor.flip.obj x ⋙ (MonoidalRightAction.curriedAction D Y).obj d ⋙
        (MonoidalRightAction.curriedAction D Y).obj d')
      (R.isRightExactBilinear.2 _) ((R.isRightExactBilinear.2 x).comp ((hYr d).comp (hYr d')))
      (f := fun p => (t x (d ⊗ d') p).hom ≫ (αᵣ ((R.functor.obj p).obj x) d d').hom)
      (g := fun p => (R.functor.obj p).map (αᵣ x d d').hom ≫ (t (x ⊙ᵣ d) d' p).hom ≫
        ((t x d p).hom ⊵ᵣ d')) ?_ ?_ (fun m n => ?_) p
    · intro p p' g
      change (R.functor.map g).app (x ⊙ᵣ (d ⊗ d')) ≫ _ ≫
          (αᵣ ((R.functor.obj p').obj x) d d').hom =
        (_ ≫ (αᵣ ((R.functor.obj p).obj x) d d').hom) ≫
          (((R.functor.map g).app x ⊵ᵣ d) ⊵ᵣ d')
      rw [reassoc_of% htn x (d ⊗ d') g]
      simp
    · intro p p' g
      change (R.functor.map g).app (x ⊙ᵣ (d ⊗ d')) ≫
          (R.functor.obj p').map (αᵣ x d d').hom ≫ _ ≫ ((t x d p').hom ⊵ᵣ d') =
        ((R.functor.obj p).map (αᵣ x d d').hom ≫ _ ≫ ((t x d p).hom ⊵ᵣ d')) ≫
          (((R.functor.map g).app x ⊵ᵣ d) ⊵ᵣ d')
      have n3 : ((R.functor.map g).app (x ⊙ᵣ d) ⊵ᵣ d') ≫ ((t x d p').hom ⊵ᵣ d') =
          ((t x d p).hom ⊵ᵣ d') ≫ (((R.functor.map g).app x ⊵ᵣ d) ⊵ᵣ d') := by
        rw [← MonoidalRightAction.comp_actionHomLeft,
          ← MonoidalRightAction.comp_actionHomLeft, htn x d g]
      rw [← NatTrans.naturality_assoc, reassoc_of% htn (x ⊙ᵣ d) d' g, n3]
      simp only [Category.assoc]
    · have h1 := hψ.2.2.1 m n (αᵣ x d d').hom
      have h2 : ((ψ m n (x ⊙ᵣ d)).inv ⊵ᵣ d') ≫ ((ψ m n (x ⊙ᵣ d)).hom ⊵ᵣ d') = 𝟙 _ := by
        rw [← MonoidalRightAction.comp_actionHomLeft, Iso.inv_hom_id,
          MonoidalRightAction.id_actionHomLeft]
      have h3 := δᵣ_naturality_left (bY.functor.obj m) (δᵣ (bQ.functor.obj n) x d) d'
      have h4 := congrArg (bY.functor.obj m).map (δᵣ_associativity (bQ.functor.obj n) x d d')
      have h5 := δᵣ_associativity (bY.functor.obj m) ((bQ.functor.obj n).obj x) d d'
      have h6 : ((ψ m n x).inv ⊵ᵣ (d ⊗ d')) ≫
          (αᵣ ((R.functor.obj ((bP.functor.obj m).obj n)).obj x) d d').hom =
          (αᵣ ((bY.functor.obj m).obj ((bQ.functor.obj n).obj x)) d d').hom ≫
            (((ψ m n x).inv ⊵ᵣ d) ⊵ᵣ d') := by
        simp
      simp only [Functor.map_comp] at h4
      change (t x (d ⊗ d') _).hom ≫ (αᵣ _ d d').hom =
        (R.functor.obj _).map (αᵣ x d d').hom ≫ (t (x ⊙ᵣ d) d' _).hom ≫ ((t x d _).hom ⊵ᵣ d')
      rw [ht, ht, ht, bracketingRightLineator_hom, bracketingRightLineator_hom,
        bracketingRightLineator_hom]
      simp only [Category.assoc, MonoidalRightAction.comp_actionHomLeft]
      rw [h6, reassoc_of% h5, reassoc_of% h4, reassoc_of% h1, reassoc_of% h2,
        ← reassoc_of% h3]
  · refine eq_of_naturality_of_kelly hP (H := R.functor.flip.obj (x ⊙ᵣ 𝟙_ D))
      (H' := R.functor.flip.obj x) (R.isRightExactBilinear.2 _) (R.isRightExactBilinear.2 x)
      (f := fun p => (t x (𝟙_ D) p).hom ≫ (ρᵣ ((R.functor.obj p).obj x)).hom)
      (g := fun p => (R.functor.obj p).map (ρᵣ x).hom) ?_ ?_ (fun m n => ?_) p
    · intro p p' g
      change (R.functor.map g).app (x ⊙ᵣ 𝟙_ D) ≫ _ ≫ (ρᵣ ((R.functor.obj p').obj x)).hom =
        (_ ≫ (ρᵣ ((R.functor.obj p).obj x)).hom) ≫ (R.functor.map g).app x
      rw [reassoc_of% htn x (𝟙_ D) g]
      simp
    · intro p p' g
      exact ((R.functor.map g).naturality (ρᵣ x).hom).symm
    · have h1 := hψ.2.2.1 m n (ρᵣ[D] x).hom
      have h2 := congrArg (bY.functor.obj m).map
        (δᵣ_unitality_hom (C := D) (bQ.functor.obj n) x)
      have h3 := δᵣ_unitality_hom (C := D) (bY.functor.obj m) ((bQ.functor.obj n).obj x)
      have h4 : ((ψ m n x).inv ⊵ᵣ 𝟙_ D) ≫
          (ρᵣ ((R.functor.obj ((bP.functor.obj m).obj n)).obj x)).hom =
          (ρᵣ ((bY.functor.obj m).obj ((bQ.functor.obj n).obj x))).hom ≫ (ψ m n x).inv := by
        simp
      simp only [Functor.map_comp] at h2
      change (t x (𝟙_ D) _).hom ≫ (ρᵣ _).hom = (R.functor.obj _).map (ρᵣ x).hom
      rw [ht, bracketingRightLineator_hom]
      simp only [Category.assoc]
      rw [h4, reassoc_of% h3, reassoc_of% h2, ← reassoc_of% h1, Iso.hom_inv_id,
        Category.comp_id]
  · change (t x d ((bP.functor.obj m).obj n)).hom ≫ ((ψ m n x).hom ⊵ᵣ d) = _
    rw [ht, bracketingRightLineator_hom]
    simp only [Category.assoc]
    rw [← MonoidalRightAction.comp_actionHomLeft, Iso.inv_hom_id,
      MonoidalRightAction.id_actionHomLeft, Category.comp_id]

end RightLinear

section Bimodule

variable {M : Type (u + 1)} [Category.{u} M] [Preadditive M] [Linear k M]
  [MonoidalLeftAction A M] [MonoidalRightAction B M] [BimoduleCategory A B M]
variable {N : Type (u + 1)} [Category.{u} N] [Preadditive N] [Linear k N]
  [MonoidalLeftAction B N] [MonoidalRightAction C N] [BimoduleCategory B C N]
variable {K : Type (u + 1)} [Category.{u} K] [Preadditive K] [Linear k K]
  [MonoidalLeftAction C K] [MonoidalRightAction D K] [BimoduleCategory C D K]
variable {P : Type (u + 1)} [Category.{u} P] [Preadditive P] [Linear k P]
  [MonoidalLeftAction A P] [MonoidalRightAction C P] [BimoduleCategory A C P]
variable {Q : Type (u + 1)} [Category.{u} Q] [Preadditive Q] [Linear k Q]
  [MonoidalLeftAction B Q] [MonoidalRightAction D Q] [BimoduleCategory B D Q]
variable {Y : Type (u + 1)} [Category.{u} Y] [Preadditive Y] [Linear k Y]
  [HasFiniteColimits Y] [MonoidalLeftAction A Y] [MonoidalRightAction D Y]
  [BimoduleCategory A D Y]
variable {bP : BalancedFunctor k B M N P}
  [∀ n : N, Functor.LeftLinear (bP.functor.flip.obj n) A]
  [∀ m : M, Functor.RightLinear (bP.functor.obj m) C]
  {bQ : BalancedFunctor k C N K Q}
  [∀ x : K, Functor.LeftLinear (bQ.functor.flip.obj x) B]
  [∀ n : N, Functor.RightLinear (bQ.functor.obj n) D]
  {bY : BalancedFunctor k B M Q Y}
  [∀ q : Q, Functor.LeftLinear (bY.functor.flip.obj q) A]
  [∀ m : M, Functor.RightLinear (bY.functor.obj m) D]
variable {R : BalancedFunctor k C P K Y}
  {ψ : ∀ (m : M) (n : N) (x : K), (R.functor.obj ((bP.functor.obj m).obj n)).obj x ≅
    (bY.functor.obj m).obj ((bQ.functor.obj n).obj x)}

/-- A re-bracketing functor is a balanced functor of bimodule categories for
lineators that at the objects `bP (m, n)` are those of `bP`, `bQ` and `bY` conjugated by `ψ`,
the right ones being natural in `p`. -/
theorem isBimoduleBalanced_of_kelly (hψ : IsRightBracketing bP bQ bY R ψ)
    (hP : IsRelativeDeligneKellyProduct k bP)
    (hbP : bP.IsBimoduleBalanced A C) (hbQ : bQ.IsBimoduleBalanced B D)
    (hbY : bY.IsBimoduleBalanced A D)
    (hPl : ∀ a : A, IsRightExactLinear k ((MonoidalLeftAction.curriedAction A P).obj a))
    (hPr : ∀ c : C, IsRightExactLinear k ((MonoidalRightAction.curriedAction C P).obj c))
    (hYl : ∀ a : A, IsRightExactLinear k ((MonoidalLeftAction.curriedAction A Y).obj a))
    (hYr : ∀ d : D, IsRightExactLinear k ((MonoidalRightAction.curriedAction D Y).obj d))
    [∀ x : K, Functor.LeftLinear (R.functor.flip.obj x) A]
    [∀ p : P, Functor.RightLinear (R.functor.obj p) D]
    (hl : ∀ (α : A) (m : M) (n : N) (x : K),
      (R.functor.map (δₗ (bP.functor.flip.obj n) α m)).app x ≫
          δₗ (R.functor.flip.obj x) α ((bP.functor.obj m).obj n) ≫ α ⊴ₗ (ψ m n x).hom =
        (ψ (α ⊙ₗ m) n x).hom ≫ δₗ (bY.functor.flip.obj ((bQ.functor.obj n).obj x)) α m)
    (hr₂ : ∀ {p p' : P} (f : p ⟶ p') (x : K) (d : D),
      (R.functor.map f).app (x ⊙ᵣ d) ≫ δᵣ (R.functor.obj p') x d =
        δᵣ (R.functor.obj p) x d ≫ (R.functor.map f).app x ⊵ᵣ d)
    (hr : ∀ (m : M) (n : N) (x : K) (d : D),
      δᵣ (R.functor.obj ((bP.functor.obj m).obj n)) x d ≫ (ψ m n x).hom ⊵ᵣ d =
        (ψ m n (x ⊙ᵣ d)).hom ≫ (bY.functor.obj m).map (δᵣ (bQ.functor.obj n) x d) ≫
          δᵣ (bY.functor.obj m) ((bQ.functor.obj n).obj x) d) :
    R.IsBimoduleBalanced A D := by
  refine ⟨fun a p x x' g => ?_, fun f x d => hr₂ f x d, fun a p x d => ?_,
    fun a p γ x => ?_, fun p γ x d => ?_⟩
  · refine eq_of_naturality_of_kelly hP
      (H := (MonoidalLeftAction.curriedAction A P).obj a ⋙ R.functor.flip.obj x)
      (H' := R.functor.flip.obj x' ⋙ (MonoidalLeftAction.curriedAction A Y).obj a)
      ((hPl a).comp (R.isRightExactBilinear.2 x)) ((R.isRightExactBilinear.2 x').comp (hYl a))
      (f := fun p => (R.functor.obj (a ⊙ₗ p)).map g ≫ δₗ (R.functor.flip.obj x') a p)
      (g := fun p => δₗ (R.functor.flip.obj x) a p ≫ a ⊴ₗ (R.functor.obj p).map g) ?_ ?_ ?_ p
    · intro p p' f
      have h1 := (R.functor.map (a ⊴ₗ f)).naturality g
      have h2 := δₗ_naturality_right (R.functor.flip.obj x') a f
      dsimp only [Functor.flip_obj_map, Functor.flip_obj_obj] at h2
      change (R.functor.map (a ⊴ₗ f)).app x ≫ (R.functor.obj (a ⊙ₗ p')).map g ≫
          δₗ (R.functor.flip.obj x') a p' =
        ((R.functor.obj (a ⊙ₗ p)).map g ≫ δₗ (R.functor.flip.obj x') a p) ≫
          a ⊴ₗ (R.functor.map f).app x'
      rw [← reassoc_of% h1, h2, Category.assoc]
    · intro p p' f
      have h1 := (R.functor.map f).naturality g
      have h2 := δₗ_naturality_right (R.functor.flip.obj x) a f
      dsimp only [Functor.flip_obj_map, Functor.flip_obj_obj] at h2
      change (R.functor.map (a ⊴ₗ f)).app x ≫ δₗ (R.functor.flip.obj x) a p' ≫
          a ⊴ₗ (R.functor.obj p').map g =
        (δₗ (R.functor.flip.obj x) a p ≫ a ⊴ₗ (R.functor.obj p).map g) ≫
          a ⊴ₗ (R.functor.map f).app x'
      rw [reassoc_of% h2, Category.assoc, ← MonoidalLeftAction.actionHomRight_comp,
        ← MonoidalLeftAction.actionHomRight_comp, h1]
    · intro m n
      have h1 := (R.functor.map (δₗ (bP.functor.flip.obj n) a m)).naturality g
      have h2 := hl a m n x'
      have h3 := hψ.2.2.1 (a ⊙ₗ m) n g
      have h4 := hbY.1 a m ((bQ.functor.obj n).map g)
      have h5 := hψ.2.2.1 m n g
      have h6 := hl a m n x
      dsimp only [Functor.flip_obj_obj] at h1
      change (R.functor.obj (a ⊙ₗ (bP.functor.obj m).obj n)).map g ≫
          δₗ (R.functor.flip.obj x') a ((bP.functor.obj m).obj n) =
        δₗ (R.functor.flip.obj x) a ((bP.functor.obj m).obj n) ≫
          a ⊴ₗ (R.functor.obj ((bP.functor.obj m).obj n)).map g
      rw [← cancel_epi ((R.functor.map (δₗ (bP.functor.flip.obj n) a m)).app x),
        ← cancel_mono (a ⊴ₗ (ψ m n x').hom)]
      simp only [Category.assoc]
      rw [← reassoc_of% h1, h2, reassoc_of% h3, h4,
        ← MonoidalLeftAction.actionHomRight_comp, h5,
        MonoidalLeftAction.actionHomRight_comp, reassoc_of% h6]
  · refine eq_of_naturality_of_kelly hP
      (H := (MonoidalLeftAction.curriedAction A P).obj a ⋙ R.functor.flip.obj (x ⊙ᵣ d))
      (H' := R.functor.flip.obj x ⋙ (MonoidalRightAction.curriedAction D Y).obj d ⋙
        (MonoidalLeftAction.curriedAction A Y).obj a)
      ((hPl a).comp (R.isRightExactBilinear.2 (x ⊙ᵣ d)))
      ((R.isRightExactBilinear.2 x).comp ((hYr d).comp (hYl a)))
      (f := fun p => δₗ (R.functor.flip.obj (x ⊙ᵣ d)) a p ≫ a ⊴ₗ δᵣ (R.functor.obj p) x d)
      (g := fun p => δᵣ (R.functor.obj (a ⊙ₗ p)) x d ≫ δₗ (R.functor.flip.obj x) a p ⊵ᵣ d ≫
        (BimoduleCategory.middleAssocIso a ((R.functor.obj p).obj x) d).hom) ?_ ?_ ?_ p
    · intro p p' f
      have h1 := δₗ_naturality_right (R.functor.flip.obj (x ⊙ᵣ d)) a f
      have h2 := hr₂ f x d
      dsimp only [Functor.flip_obj_map, Functor.flip_obj_obj] at h1
      change (R.functor.map (a ⊴ₗ f)).app (x ⊙ᵣ d) ≫ δₗ (R.functor.flip.obj (x ⊙ᵣ d)) a p' ≫
          a ⊴ₗ δᵣ (R.functor.obj p') x d =
        (δₗ (R.functor.flip.obj (x ⊙ᵣ d)) a p ≫ a ⊴ₗ δᵣ (R.functor.obj p) x d) ≫
          a ⊴ₗ ((R.functor.map f).app x ⊵ᵣ d)
      rw [reassoc_of% h1, Category.assoc, ← MonoidalLeftAction.actionHomRight_comp,
        ← MonoidalLeftAction.actionHomRight_comp, h2]
    · intro p p' f
      have h1 := hr₂ (a ⊴ₗ f) x d
      have h2 := δₗ_naturality_right (R.functor.flip.obj x) a f
      have h3 := PrTensorLemmas.actionHomRight_actionHomLeft_middleAssocIso_hom a
        ((R.functor.map f).app x) d
      dsimp only [Functor.flip_obj_map, Functor.flip_obj_obj] at h2
      change (R.functor.map (a ⊴ₗ f)).app (x ⊙ᵣ d) ≫ δᵣ (R.functor.obj (a ⊙ₗ p')) x d ≫
          δₗ (R.functor.flip.obj x) a p' ⊵ᵣ d ≫
            (BimoduleCategory.middleAssocIso a ((R.functor.obj p').obj x) d).hom =
        (δᵣ (R.functor.obj (a ⊙ₗ p)) x d ≫ δₗ (R.functor.flip.obj x) a p ⊵ᵣ d ≫
            (BimoduleCategory.middleAssocIso a ((R.functor.obj p).obj x) d).hom) ≫
          a ⊴ₗ ((R.functor.map f).app x ⊵ᵣ d)
      simp only [Category.assoc]
      rw [reassoc_of% h1, ← MonoidalRightAction.comp_actionHomLeft_assoc, h2,
        MonoidalRightAction.comp_actionHomLeft_assoc, h3]
    · intro m n
      have h1 := hr m n x d
      have h2 := hl a m n (x ⊙ᵣ d)
      have h3 := hbY.1 a m (δᵣ (bQ.functor.obj n) x d)
      have h4 := hbY.2.2.1 a m ((bQ.functor.obj n).obj x) d
      have h5 := hr₂ (δₗ (bP.functor.flip.obj n) a m) x d
      have h6 := PrTensorLemmas.actionHomRight_actionHomLeft_middleAssocIso_hom a
        (ψ m n x).hom d
      have h7 := hl a m n x
      have h8 := hr (a ⊙ₗ m) n x d
      dsimp only [Functor.flip_obj_obj] at h5
      change δₗ (R.functor.flip.obj (x ⊙ᵣ d)) a ((bP.functor.obj m).obj n) ≫
          a ⊴ₗ δᵣ (R.functor.obj ((bP.functor.obj m).obj n)) x d =
        δᵣ (R.functor.obj (a ⊙ₗ (bP.functor.obj m).obj n)) x d ≫
          δₗ (R.functor.flip.obj x) a ((bP.functor.obj m).obj n) ⊵ᵣ d ≫
            (BimoduleCategory.middleAssocIso a
              ((R.functor.obj ((bP.functor.obj m).obj n)).obj x) d).hom
      rw [← cancel_epi ((R.functor.map (δₗ (bP.functor.flip.obj n) a m)).app (x ⊙ᵣ d)),
        ← cancel_mono (a ⊴ₗ ((ψ m n x).hom ⊵ᵣ d))]
      simp only [Category.assoc]
      rw [← MonoidalLeftAction.actionHomRight_comp, h1,
        MonoidalLeftAction.actionHomRight_comp, MonoidalLeftAction.actionHomRight_comp,
        reassoc_of% h2, ← reassoc_of% h3, h4, reassoc_of% h5, ← h6,
        ← MonoidalRightAction.comp_actionHomLeft_assoc,
        ← MonoidalRightAction.comp_actionHomLeft_assoc, Category.assoc, h7,
        MonoidalRightAction.comp_actionHomLeft_assoc, reassoc_of% h8]
  · refine eq_of_naturality_of_kelly hP
      (H := (MonoidalLeftAction.curriedAction A P).obj a ⋙
        (MonoidalRightAction.curriedAction C P).obj γ ⋙ R.functor.flip.obj x)
      (H' := R.functor.flip.obj (γ ⊙ₗ x) ⋙ (MonoidalLeftAction.curriedAction A Y).obj a)
      ((hPl a).comp ((hPr γ).comp (R.isRightExactBilinear.2 x)))
      ((R.isRightExactBilinear.2 (γ ⊙ₗ x)).comp (hYl a))
      (f := fun p => (R.balancing (a ⊙ₗ p) γ x).hom ≫ δₗ (R.functor.flip.obj (γ ⊙ₗ x)) a p)
      (g := fun p => (R.functor.map (BimoduleCategory.middleAssocIso a p γ).hom).app x ≫
        δₗ (R.functor.flip.obj x) a (p ⊙ᵣ γ) ≫ a ⊴ₗ (R.balancing p γ x).hom) ?_ ?_ ?_ p
    · intro p p' f
      have h1 := PrTensorLemmas.balancing_hom_naturality_left R (a ⊴ₗ f) γ x
      have h2 := δₗ_naturality_right (R.functor.flip.obj (γ ⊙ₗ x)) a f
      dsimp only [Functor.flip_obj_map, Functor.flip_obj_obj] at h2
      change (R.functor.map ((a ⊴ₗ f) ⊵ᵣ γ)).app x ≫ (R.balancing (a ⊙ₗ p') γ x).hom ≫
          δₗ (R.functor.flip.obj (γ ⊙ₗ x)) a p' =
        ((R.balancing (a ⊙ₗ p) γ x).hom ≫ δₗ (R.functor.flip.obj (γ ⊙ₗ x)) a p) ≫
          a ⊴ₗ (R.functor.map f).app (γ ⊙ₗ x)
      rw [reassoc_of% h1, h2, Category.assoc]
    · intro p p' f
      have h1 : (R.functor.map ((a ⊴ₗ f) ⊵ᵣ γ)).app x ≫
          (R.functor.map (BimoduleCategory.middleAssocIso a p' γ).hom).app x =
          (R.functor.map (BimoduleCategory.middleAssocIso a p γ).hom).app x ≫
            (R.functor.map (a ⊴ₗ (f ⊵ᵣ γ))).app x := by
        simp only [← NatTrans.comp_app, ← Functor.map_comp]
        rw [PrTensorLemmas.actionHomRight_actionHomLeft_middleAssocIso_hom a f γ]
      have h2 := δₗ_naturality_right (R.functor.flip.obj x) a (f ⊵ᵣ γ)
      have h3 := PrTensorLemmas.balancing_hom_naturality_left R f γ x
      dsimp only [Functor.flip_obj_map, Functor.flip_obj_obj] at h2
      change (R.functor.map ((a ⊴ₗ f) ⊵ᵣ γ)).app x ≫
          (R.functor.map (BimoduleCategory.middleAssocIso a p' γ).hom).app x ≫
            δₗ (R.functor.flip.obj x) a (p' ⊙ᵣ γ) ≫ a ⊴ₗ (R.balancing p' γ x).hom =
        ((R.functor.map (BimoduleCategory.middleAssocIso a p γ).hom).app x ≫
            δₗ (R.functor.flip.obj x) a (p ⊙ᵣ γ) ≫ a ⊴ₗ (R.balancing p γ x).hom) ≫
          a ⊴ₗ (R.functor.map f).app (γ ⊙ₗ x)
      simp only [Category.assoc]
      rw [reassoc_of% h1, reassoc_of% h2, ← MonoidalLeftAction.actionHomRight_comp,
        ← MonoidalLeftAction.actionHomRight_comp, h3]
    · intro m n
      have k1 := PrTensorLemmas.balancing_hom_naturality_left R
        (δₗ (bP.functor.flip.obj n) a m) γ x
      have k2 := hl a m n (γ ⊙ₗ x)
      have k3 := hψ.2.2.2.2 (a ⊙ₗ m) n γ x
      have k4 := hbY.1 a m (bQ.balancing n γ x).hom
      have k5 : (R.functor.map (δᵣ (bP.functor.obj (a ⊙ₗ m)) n γ)).app x ≫
          (R.functor.map (δₗ (bP.functor.flip.obj n) a m ⊵ᵣ γ)).app x ≫
            (R.functor.map (BimoduleCategory.middleAssocIso a
              ((bP.functor.obj m).obj n) γ).hom).app x =
          (R.functor.map (δₗ (bP.functor.flip.obj (n ⊙ᵣ γ)) a m)).app x ≫
            (R.functor.map (a ⊴ₗ δᵣ (bP.functor.obj m) n γ)).app x := by
        simp only [← NatTrans.comp_app, ← Functor.map_comp]
        rw [hbP.2.2.1 a m n γ]
      have k6 := δₗ_naturality_right (R.functor.flip.obj x) a (δᵣ (bP.functor.obj m) n γ)
      have k7 := hψ.2.2.2.2 m n γ x
      have k8 := hl a m (n ⊙ᵣ γ) x
      dsimp only [Functor.flip_obj_map, Functor.flip_obj_obj] at k1 k6
      change (R.balancing (a ⊙ₗ (bP.functor.obj m).obj n) γ x).hom ≫
          δₗ (R.functor.flip.obj (γ ⊙ₗ x)) a ((bP.functor.obj m).obj n) =
        (R.functor.map (BimoduleCategory.middleAssocIso a
            ((bP.functor.obj m).obj n) γ).hom).app x ≫
          δₗ (R.functor.flip.obj x) a ((bP.functor.obj m).obj n ⊙ᵣ γ) ≫
            a ⊴ₗ (R.balancing ((bP.functor.obj m).obj n) γ x).hom
      rw [← cancel_epi ((R.functor.map (δₗ (bP.functor.flip.obj n) a m ⊵ᵣ γ)).app x),
        ← cancel_epi ((R.functor.map (δᵣ (bP.functor.obj (a ⊙ₗ m)) n γ)).app x),
        ← cancel_mono (a ⊴ₗ (ψ m n (γ ⊙ₗ x)).hom)]
      simp only [Category.assoc]
      rw [reassoc_of% k1, k2, reassoc_of% k3, k4, reassoc_of% k5, reassoc_of% k6,
        ← MonoidalLeftAction.actionHomRight_comp, ← MonoidalLeftAction.actionHomRight_comp,
        k7, MonoidalLeftAction.actionHomRight_comp, reassoc_of% k8]
  · refine eq_of_naturality_of_kelly hP
      (H := (MonoidalRightAction.curriedAction C P).obj γ ⋙ R.functor.flip.obj (x ⊙ᵣ d))
      (H' := R.functor.flip.obj (γ ⊙ₗ x) ⋙ (MonoidalRightAction.curriedAction D Y).obj d)
      ((hPr γ).comp (R.isRightExactBilinear.2 (x ⊙ᵣ d)))
      ((R.isRightExactBilinear.2 (γ ⊙ₗ x)).comp (hYr d))
      (f := fun p => (R.balancing p γ (x ⊙ᵣ d)).hom ≫
        (R.functor.obj p).map (BimoduleCategory.middleAssocIso γ x d).inv ≫
          δᵣ (R.functor.obj p) (γ ⊙ₗ x) d)
      (g := fun p => δᵣ (R.functor.obj (p ⊙ᵣ γ)) x d ≫ (R.balancing p γ x).hom ⊵ᵣ d) ?_ ?_ ?_ p
    · intro p p' f
      have h1 := PrTensorLemmas.balancing_hom_naturality_left R f γ (x ⊙ᵣ d)
      have h2 := (R.functor.map f).naturality (BimoduleCategory.middleAssocIso γ x d).inv
      have h3 := hr₂ f (γ ⊙ₗ x) d
      change (R.functor.map (f ⊵ᵣ γ)).app (x ⊙ᵣ d) ≫ (R.balancing p' γ (x ⊙ᵣ d)).hom ≫
          (R.functor.obj p').map (BimoduleCategory.middleAssocIso γ x d).inv ≫
            δᵣ (R.functor.obj p') (γ ⊙ₗ x) d =
        ((R.balancing p γ (x ⊙ᵣ d)).hom ≫
            (R.functor.obj p).map (BimoduleCategory.middleAssocIso γ x d).inv ≫
              δᵣ (R.functor.obj p) (γ ⊙ₗ x) d) ≫
          (R.functor.map f).app (γ ⊙ₗ x) ⊵ᵣ d
      simp only [Category.assoc]
      rw [reassoc_of% h1, ← reassoc_of% h2, h3]
    · intro p p' f
      have h1 := hr₂ (f ⊵ᵣ γ) x d
      have h2 := PrTensorLemmas.balancing_hom_naturality_left R f γ x
      change (R.functor.map (f ⊵ᵣ γ)).app (x ⊙ᵣ d) ≫ δᵣ (R.functor.obj (p' ⊙ᵣ γ)) x d ≫
          (R.balancing p' γ x).hom ⊵ᵣ d =
        (δᵣ (R.functor.obj (p ⊙ᵣ γ)) x d ≫ (R.balancing p γ x).hom ⊵ᵣ d) ≫
          (R.functor.map f).app (γ ⊙ₗ x) ⊵ᵣ d
      rw [reassoc_of% h1, Category.assoc, ← MonoidalRightAction.comp_actionHomLeft,
        ← MonoidalRightAction.comp_actionHomLeft, h2]
    · intro m n
      have j1 := hr m n (γ ⊙ₗ x) d
      have j2 := hψ.2.2.1 m n (BimoduleCategory.middleAssocIso γ x d).inv
      have j3 := hψ.2.2.2.2 m n γ (x ⊙ᵣ d)
      have j4 : (bY.functor.obj m).map (bQ.balancing n γ (x ⊙ᵣ d)).hom ≫
          (bY.functor.obj m).map
              ((bQ.functor.obj n).map (BimoduleCategory.middleAssocIso γ x d).inv) ≫
            (bY.functor.obj m).map (δᵣ (bQ.functor.obj n) (γ ⊙ₗ x) d) =
          (bY.functor.obj m).map (δᵣ (bQ.functor.obj (n ⊙ᵣ γ)) x d) ≫
            (bY.functor.obj m).map ((bQ.balancing n γ x).hom ⊵ᵣ d) := by
        simp only [← Functor.map_comp]
        rw [hbQ.2.2.2.2 n γ x d]
      have j5 := δᵣ_naturality_left (bY.functor.obj m) (bQ.balancing n γ x).hom d
      have j6 := hr₂ (δᵣ (bP.functor.obj m) n γ) x d
      have j7 := hψ.2.2.2.2 m n γ x
      have j8 := hr m (n ⊙ᵣ γ) x d
      change (R.balancing ((bP.functor.obj m).obj n) γ (x ⊙ᵣ d)).hom ≫
          (R.functor.obj ((bP.functor.obj m).obj n)).map
              (BimoduleCategory.middleAssocIso γ x d).inv ≫
            δᵣ (R.functor.obj ((bP.functor.obj m).obj n)) (γ ⊙ₗ x) d =
        δᵣ (R.functor.obj ((bP.functor.obj m).obj n ⊙ᵣ γ)) x d ≫
          (R.balancing ((bP.functor.obj m).obj n) γ x).hom ⊵ᵣ d
      rw [← cancel_epi ((R.functor.map (δᵣ (bP.functor.obj m) n γ)).app (x ⊙ᵣ d)),
        ← cancel_mono ((ψ m n (γ ⊙ₗ x)).hom ⊵ᵣ d)]
      simp only [Category.assoc]
      rw [j1, reassoc_of% j2, reassoc_of% j3, reassoc_of% j4, j5, reassoc_of% j6,
        ← MonoidalRightAction.comp_actionHomLeft, ← MonoidalRightAction.comp_actionHomLeft,
        j7, MonoidalRightAction.comp_actionHomLeft, reassoc_of% j8]

/-- A re-bracketing functor carries lineators with which it is a balanced functor
of bimodule categories, equal at the objects `bP (m, n)` to those of `bP`, `bQ` and `bY`
conjugated by `ψ`. -/
theorem exists_isBimoduleBalanced_of_kelly (hψ : IsRightBracketing bP bQ bY R ψ)
    (hP : IsRelativeDeligneKellyProduct k bP)
    (hbP : bP.IsBimoduleBalanced A C) (hbQ : bQ.IsBimoduleBalanced B D)
    (hbY : bY.IsBimoduleBalanced A D)
    (hPl : ∀ a : A, IsRightExactLinear k ((MonoidalLeftAction.curriedAction A P).obj a))
    (hPr : ∀ c : C, IsRightExactLinear k ((MonoidalRightAction.curriedAction C P).obj c))
    (hYl : ∀ a : A, IsRightExactLinear k ((MonoidalLeftAction.curriedAction A Y).obj a))
    (hYr : ∀ d : D, IsRightExactLinear k ((MonoidalRightAction.curriedAction D Y).obj d)) :
    ∃ (_ : ∀ x : K, Functor.LeftLinear (R.functor.flip.obj x) A)
      (_ : ∀ p : P, Functor.RightLinear (R.functor.obj p) D),
      R.IsBimoduleBalanced A D ∧
        (∀ (α : A) (m : M) (n : N) (x : K),
          (R.functor.map (δₗ (bP.functor.flip.obj n) α m)).app x ≫
              δₗ (R.functor.flip.obj x) α ((bP.functor.obj m).obj n) ≫ α ⊴ₗ (ψ m n x).hom =
            (ψ (α ⊙ₗ m) n x).hom ≫
              δₗ (bY.functor.flip.obj ((bQ.functor.obj n).obj x)) α m) ∧
        ∀ (m : M) (n : N) (x : K) (d : D),
          δᵣ (R.functor.obj ((bP.functor.obj m).obj n)) x d ≫ (ψ m n x).hom ⊵ᵣ d =
            (ψ m n (x ⊙ᵣ d)).hom ≫ (bY.functor.obj m).map (δᵣ (bQ.functor.obj n) x d) ≫
              δᵣ (bY.functor.obj m) ((bQ.functor.obj n).obj x) d := by
  obtain ⟨ll, hl⟩ := exists_leftLinear_of_kelly hψ hP hbP hbY hPl hYl
  obtain ⟨rl, hr₂, hr⟩ := exists_rightLinear_of_kelly hψ hP hbQ hbY hYr
  exact ⟨ll, rl, isBimoduleBalanced_of_kelly hψ hP hbP hbQ hbY hPl hPr hYl hYr hl hr₂ hr, hl, hr⟩

end Bimodule

end HigherFusion
