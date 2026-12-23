import Canon.Lemmas.TensorCat.Dual.AssociatorComp
import Canon.Lemmas.TensorCat.Dual.AssociatorTriangle
import Canon.Lemmas.TensorCat.Dual.InducedComparison
import Canon.Lemmas.TensorCat.InducedFunctor
import Canon.TensorCat.BimoduleFunctorCategory

/-!
# Balanced functors of three variables that agree

For balanced functors `bP : M × N → P`, `bX : P × K → Y`, `bQ : N × K → Q` and `bY : M × Q → Y` of
bimodule categories, isomorphisms `bX (bP (m, n), x) ≅ bY (m, bQ (n, x))` that respect all the
structure. They exhibit the identity of `Y` as an associator in the sense of
`TensorCat.IsAssociator`.

## Main definitions

* `Published2.Links.TensorMorita.IsRebracketing`: the isomorphisms respect the structure.

## Main results

* `Published2.Links.TensorMorita.exists_isAssociatorIso_iff`: associators into `Y` are given by such
  isomorphisms.
* `Published2.Links.TensorMorita.isAssociator_comp`: an associator followed by an induced functor.
-/

universe u

namespace Published2.Links.TensorMorita

open CategoryTheory MonoidalCategory TensorCat

open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LaxRightLinear
  Functor.OplaxRightLinear

open scoped MonoidalLeftAction MonoidalRightAction

variable {k : Type u} [Field k]
variable {A B C D : Type (u + 1)} [Category.{u} A] [MonoidalCategory A] [Category.{u} B]
  [MonoidalCategory B] [Category.{u} C] [MonoidalCategory C] [Category.{u} D]
  [MonoidalCategory D]
variable {M : Type (u + 1)} [Category.{u} M] [Preadditive M] [Linear k M]
  [MonoidalLeftAction A M] [MonoidalRightAction B M] [BimoduleCategory A B M]
variable {N : Type (u + 1)} [Category.{u} N] [Preadditive N] [Linear k N]
  [MonoidalLeftAction B N] [MonoidalRightAction C N] [BimoduleCategory B C N]
variable {K : Type (u + 1)} [Category.{u} K] [Preadditive K] [Linear k K]
  [MonoidalLeftAction C K] [MonoidalRightAction D K] [BimoduleCategory C D K]
variable {P : Type (u + 1)} [Category.{u} P] [Preadditive P] [Linear k P]
  [MonoidalLeftAction A P] [MonoidalRightAction C P] [BimoduleCategory A C P]
variable {P₂ : Type (u + 1)} [Category.{u} P₂] [Preadditive P₂] [Linear k P₂]
  [MonoidalLeftAction A P₂] [MonoidalRightAction C P₂] [BimoduleCategory A C P₂]
variable {Q : Type (u + 1)} [Category.{u} Q] [Preadditive Q] [Linear k Q]
  [MonoidalLeftAction B Q] [MonoidalRightAction D Q] [BimoduleCategory B D Q]
variable {X : Type (u + 1)} [Category.{u} X] [Preadditive X] [Linear k X]
  [MonoidalLeftAction A X] [MonoidalRightAction D X] [BimoduleCategory A D X]
variable {Y : Type (u + 1)} [Category.{u} Y] [Preadditive Y] [Linear k Y]
  [MonoidalLeftAction A Y] [MonoidalRightAction D Y] [BimoduleCategory A D Y]

variable (A D) in
/-- The isomorphisms `e m n x : bX (bP (m, n), x) ≅ bY (m, bQ (n, x))` are natural in the three
variables and take the two balancings and the left and right lineators of one side to those of the
other. -/
structure IsRebracketing (bP : BalancedFunctor k B M N P)
    [∀ n : N, Functor.LeftLinear (bP.functor.flip.obj n) A]
    [∀ m : M, Functor.RightLinear (bP.functor.obj m) C]
    (bX : BalancedFunctor k C P K Y)
    [∀ x : K, Functor.LeftLinear (bX.functor.flip.obj x) A]
    [∀ p : P, Functor.RightLinear (bX.functor.obj p) D]
    (bQ : BalancedFunctor k C N K Q)
    [∀ x : K, Functor.LeftLinear (bQ.functor.flip.obj x) B]
    [∀ n : N, Functor.RightLinear (bQ.functor.obj n) D]
    (bY : BalancedFunctor k B M Q Y)
    [∀ q : Q, Functor.LeftLinear (bY.functor.flip.obj q) A]
    [∀ m : M, Functor.RightLinear (bY.functor.obj m) D]
    (e : ∀ (m : M) (n : N) (x : K),
      (bX.functor.obj ((bP.functor.obj m).obj n)).obj x ≅
        (bY.functor.obj m).obj ((bQ.functor.obj n).obj x)) : Prop where
  /-- Naturality in the first variable. -/
  naturality_fst {m m' : M} (f : m ⟶ m') (n : N) (x : K) :
    (bX.functor.map ((bP.functor.map f).app n)).app x ≫ (e m' n x).hom =
      (e m n x).hom ≫ (bY.functor.map f).app ((bQ.functor.obj n).obj x)
  /-- Naturality in the second variable. -/
  naturality_snd (m : M) {n n' : N} (g : n ⟶ n') (x : K) :
    (bX.functor.map ((bP.functor.obj m).map g)).app x ≫ (e m n' x).hom =
      (e m n x).hom ≫ (bY.functor.obj m).map ((bQ.functor.map g).app x)
  /-- Naturality in the third variable. -/
  naturality_trd (m : M) (n : N) {x x' : K} (h : x ⟶ x') :
    (bX.functor.obj ((bP.functor.obj m).obj n)).map h ≫ (e m n x').hom =
      (e m n x).hom ≫ (bY.functor.obj m).map ((bQ.functor.obj n).map h)
  /-- Compatibility with the first balancing. -/
  balancing_fst (m : M) (β : B) (n : N) (x : K) :
    (bX.functor.map (bP.balancing m β n).hom).app x ≫ (e m (β ⊙ₗ n) x).hom ≫
        (bY.functor.obj m).map (δₗ (bQ.functor.flip.obj x) β n) =
      (e (m ⊙ᵣ β) n x).hom ≫ (bY.balancing m β ((bQ.functor.obj n).obj x)).hom
  /-- Compatibility with the second balancing. -/
  balancing_snd (m : M) (n : N) (γ : C) (x : K) :
    (bX.functor.map (δᵣ (bP.functor.obj m) n γ)).app x ≫
        (bX.balancing ((bP.functor.obj m).obj n) γ x).hom ≫ (e m n (γ ⊙ₗ x)).hom =
      (e m (n ⊙ᵣ γ) x).hom ≫ (bY.functor.obj m).map (bQ.balancing n γ x).hom
  /-- Compatibility with the left actions. -/
  left (α : A) (m : M) (n : N) (x : K) :
    (bX.functor.map (δₗ (bP.functor.flip.obj n) α m)).app x ≫
        δₗ (bX.functor.flip.obj x) α ((bP.functor.obj m).obj n) ≫ α ⊴ₗ (e m n x).hom =
      (e (α ⊙ₗ m) n x).hom ≫ δₗ (bY.functor.flip.obj ((bQ.functor.obj n).obj x)) α m
  /-- Compatibility with the right actions. -/
  right (m : M) (n : N) (x : K) (d : D) :
    δᵣ (bX.functor.obj ((bP.functor.obj m).obj n)) x d ≫ (e m n x).hom ⊵ᵣ d =
      (e m n (x ⊙ᵣ d)).hom ≫ (bY.functor.obj m).map (δᵣ (bQ.functor.obj n) x d) ≫
        δᵣ (bY.functor.obj m) ((bQ.functor.obj n).obj x) d

variable {bP : BalancedFunctor k B M N P}
  [∀ n : N, Functor.LeftLinear (bP.functor.flip.obj n) A]
  [∀ m : M, Functor.RightLinear (bP.functor.obj m) C]
  {bX : BalancedFunctor k C P K X}
  [∀ x : K, Functor.LeftLinear (bX.functor.flip.obj x) A]
  [∀ p : P, Functor.RightLinear (bX.functor.obj p) D]
  {bP₂ : BalancedFunctor k B M N P₂}
  [∀ n : N, Functor.LeftLinear (bP₂.functor.flip.obj n) A]
  [∀ m : M, Functor.RightLinear (bP₂.functor.obj m) C]
  {bX₂ : BalancedFunctor k C P₂ K Y}
  [∀ x : K, Functor.LeftLinear (bX₂.functor.flip.obj x) A]
  [∀ p : P₂, Functor.RightLinear (bX₂.functor.obj p) D]
  {bQ : BalancedFunctor k C N K Q}
  [∀ x : K, Functor.LeftLinear (bQ.functor.flip.obj x) B]
  [∀ n : N, Functor.RightLinear (bQ.functor.obj n) D]
  {bY : BalancedFunctor k B M Q Y}
  [∀ q : Q, Functor.LeftLinear (bY.functor.flip.obj q) A]
  [∀ m : M, Functor.RightLinear (bY.functor.obj m) D]

omit [BimoduleCategory B D Q] in
/-- Let a bimodule functor `π : P → P₂` be induced by identities, and let it induce `q : X → Y` from
`bX` to `bX₂`. Then isomorphisms `q (bX (bP (m, n), x)) ≅ bY (m, bQ (n, x))` exhibiting `q` as an
associator are the same as isomorphisms `bX₂ (bP₂ (m, n), x) ≅ bY (m, bQ (n, x))` respecting the
structure. -/
theorem exists_isAssociatorIso_iff (hX₂ : bX₂.IsBimoduleBalanced A D)
    {π : BimoduleFunctor k A C P P₂}
    (hπ : IsInducedFunctor bP bP₂ (BimoduleFunctor.id k A B M) (BimoduleFunctor.id k B C N) π)
    {q : BimoduleFunctor k A D X Y}
    (hq : IsInducedFunctor bX bX₂ π (BimoduleFunctor.id k C D K) q) :
    (∃ e, IsAssociatorIso bP bX bQ bY q e) ↔ ∃ e, IsRebracketing A D bP₂ bX₂ bQ bY e := by
  obtain ⟨eπ, hπ⟩ := hπ
  obtain ⟨hπ, hπl, hπr⟩ := hπ.isBalancedComparison_id
  obtain ⟨eq, hq₁, hq₂, hq₃, hq₄⟩ := hq
  obtain ⟨θ, -, -, h₁, h₂, h₃, h₄, h₅⟩ := exists_iso_of_comparison (q := q) (eq := eq) hX₂ hπ hπl
    hπr hq₁ (fun p γ x => by simpa using hq₂ p γ x) (fun α p x => hq₃ α p x)
    (fun p x d => by simpa using hq₄ p x d)
  have key : ∀ e : ∀ (m : M) (n : N) (x : K), (bX₂.functor.obj ((bP₂.functor.obj m).obj n)).obj x ≅
      (bY.functor.obj m).obj ((bQ.functor.obj n).obj x),
      IsAssociatorIso bP bX bQ bY q (fun m n x => θ m n x ≪≫ e m n x) ↔
        IsRebracketing A D bP₂ bX₂ bQ bY e := by
    intro e
    constructor
    · rintro ⟨h, hB, hC, hl, hr⟩
      have h' : ∀ {m m' : M} {n n' : N} {x x' : K} (f : m ⟶ m') (g : n ⟶ n') (u : x ⟶ x'),
          ((bX₂.functor.map ((bP₂.functor.map f).app n ≫ (bP₂.functor.obj m').map g)).app x ≫
              (bX₂.functor.obj ((bP₂.functor.obj m').obj n')).map u) ≫ (e m' n' x').hom =
            (e m n x).hom ≫ (bY.functor.map f).app ((bQ.functor.obj n).obj x) ≫
              (bY.functor.obj m').map ((bQ.functor.map g).app x ≫ (bQ.functor.obj n').map u) := by
        intro m m' n n' x x' f g u
        have := h f g u
        rw [Iso.trans_hom, reassoc_of% h₁ f g u, Iso.trans_hom, Category.assoc, cancel_epi] at this
        rw [← this, Category.assoc]
      refine ⟨fun {m m'} f n x => ?_, fun m {n n'} g x => ?_, fun m n {x x'} u => ?_,
        fun m β n x => ?_, fun m n γ x => ?_, fun α m n x => ?_, fun m n x d => ?_⟩
      · simpa using h' f (𝟙 n) (𝟙 x)
      · simpa using h' (𝟙 m) g (𝟙 x)
      · simpa using h' (𝟙 m) (𝟙 n) u
      · have := hB m β n x
        rw [Iso.trans_hom, Category.assoc, reassoc_of% h₂ m β n x, Iso.trans_hom, Category.assoc,
          cancel_epi] at this
        exact this
      · have := hC m n γ x
        rw [Iso.trans_hom, reassoc_of% h₃ m n γ x, Iso.trans_hom, Category.assoc,
          cancel_epi] at this
        exact this
      · have := hl α m n x
        rw [Iso.trans_hom, MonoidalLeftAction.actionHomRight_comp, reassoc_of% h₄ α m n x,
          Iso.trans_hom, Category.assoc, cancel_epi] at this
        exact this
      · have := hr m n x d
        rw [Iso.trans_hom, MonoidalRightAction.comp_actionHomLeft, reassoc_of% h₅ m n x d,
          Iso.trans_hom, Category.assoc, cancel_epi] at this
        exact this
    · intro h
      refine ⟨fun {m m' n n' x x'} f g u => ?_, fun m β n x => ?_, fun m n γ x => ?_,
        fun α m n x => ?_, fun m n x d => ?_⟩
      · rw [Iso.trans_hom, reassoc_of% h₁ f g u, Iso.trans_hom, Category.assoc]
        congr 1
        simp only [Functor.map_comp, NatTrans.comp_app, Category.assoc]
        rw [h.naturality_trd, reassoc_of% h.naturality_snd, reassoc_of% h.naturality_fst]
      · rw [Iso.trans_hom, Category.assoc, reassoc_of% h₂ m β n x, h.balancing_fst, Iso.trans_hom,
          Category.assoc]
      · rw [Iso.trans_hom, reassoc_of% h₃ m n γ x, h.balancing_snd, Iso.trans_hom, Category.assoc]
      · rw [Iso.trans_hom, MonoidalLeftAction.actionHomRight_comp, reassoc_of% h₄ α m n x, h.left,
          Iso.trans_hom, Category.assoc]
      · rw [Iso.trans_hom, MonoidalRightAction.comp_actionHomLeft, reassoc_of% h₅ m n x d, h.right,
          Iso.trans_hom, Category.assoc]
  refine ⟨fun ⟨e, he⟩ => ⟨fun m n x => (θ m n x).symm ≪≫ e m n x, (key _).1 ?_⟩,
    fun ⟨e, he⟩ => ⟨_, (key e).2 he⟩⟩
  simpa only [Iso.self_symm_id_assoc] using he

variable {Q' : Type (u + 1)} [Category.{u} Q'] [Preadditive Q'] [Linear k Q']
  [MonoidalLeftAction B Q'] [MonoidalRightAction D Q'] [BimoduleCategory B D Q']
  {Y' : Type (u + 1)} [Category.{u} Y'] [Preadditive Y'] [Linear k Y']
  [MonoidalLeftAction A Y'] [MonoidalRightAction D Y'] [BimoduleCategory A D Y']
  {bQ' : BalancedFunctor k C N K Q'}
  [∀ x : K, Functor.LeftLinear (bQ'.functor.flip.obj x) B]
  [∀ n : N, Functor.RightLinear (bQ'.functor.obj n) D]
  {bY' : BalancedFunctor k B M Q' Y'}
  [∀ q : Q', Functor.LeftLinear (bY'.functor.flip.obj q) A]
  [∀ m : M, Functor.RightLinear (bY'.functor.obj m) D]

/-- Let a bimodule functor `G : Q → Q'` be induced by identities, and let it induce `h : Y → Y'`
from `bY` to `bY'`. Then an associator into `Y` followed by `h` is an associator into `Y'`. -/
theorem isAssociator_comp {a : BimoduleFunctor k A D X Y} (ha : IsAssociator bP bX bQ bY a)
    (hQ' : bQ'.IsBimoduleBalanced B D) (hY' : bY'.IsBimoduleBalanced A D)
    {G : BimoduleFunctor k B D Q Q'}
    (hG : IsInducedFunctor bQ bQ' (BimoduleFunctor.id k B C N) (BimoduleFunctor.id k C D K) G)
    {h : BimoduleFunctor k A D Y Y'}
    (hh : IsInducedFunctor bY bY' (BimoduleFunctor.id k A B M) G h) :
    IsAssociator bP bX bQ' bY' (a.comp h) := by
  obtain ⟨hbP, hbX, -, -, e, he⟩ := ha
  obtain ⟨eG, hG⟩ := hG
  obtain ⟨e₂, he₂⟩ := hh
  obtain ⟨hG, hGl, hGr⟩ := hG.isBalancedComparison_id
  exact ⟨hbP, hbX, hQ', hY', _, IsAssociatorIso.comp he hY' hG hGl hGr he₂⟩

end Published2.Links.TensorMorita
