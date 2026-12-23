/-
Bimodule categories free of rank one over a pointed category have both adjoints in every reading.
-/
import Canon.Lemmas.FusionFieldTheory.Dualizable.FreeComposite
import Canon.Lemmas.FusionFieldTheory.Dualizable.FreeMiddle
import Canon.Lemmas.FusionFieldTheory.Dualizable.FreeZigzag
import Canon.Lemmas.FusionFieldTheory.Dualizable.ReadingAdjunction
import Canon.Lemmas.FusionFieldTheory.Dualizable.SplitPureTensors
import Canon.Lemmas.TensorCat.DeligneFlip
import Canon.Lemmas.TensorCat.InvertibleIso

/-!
# Both adjoints of a free bimodule category of rank one

Let `M` be free of rank one on the right over a pointed category `B` whose simple objects have
scalar endomorphisms, `N` an adjoint of it and `R` a reading of bimodule categories. The unit is
one pure tensor `m ⊠ n`, with `N` free on the left on `n`. A composite `(N ⊠ M)` with a free
bimodule category in place of one factor has the pairs of simple objects of `B` as its simple
objects, so the associator of `R`, which takes simple objects to simple objects, makes each zigzag
act on the generator as a product of two simple, hence invertible, objects.

## Main results

* `FusionFieldTheory.Dualizable.exists_swap_adjunctions_of_free`: both adjunctions in a reading.
-/

namespace FusionFieldTheory.Dualizable

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat TensorCat.FinBimodCat

open scoped MonoidalLeftAction MonoidalRightAction

noncomputable section

universe w w₁ v₁ u₁

variable {k : Type w} [Field k] {A B : FinTensorCat.{w, w, w + 1} k}

/-- A bimodule functor with an inverse up to isomorphism is an equivalence of categories. -/
theorem isEquivalence_toFunctor {X Y : FinBimodCat k A B} {f : X ⟶ Y} {g : Y ⟶ X}
    (h : Nonempty (f ≫ g ≅ 𝟙 X)) (h' : Nonempty (g ≫ f ≅ 𝟙 Y)) :
    f.toFunctor.IsEquivalence :=
  isEquivalence_of_equivalence
    (Bicategory.Equivalence.mkOfAdjointifyCounit h.some.symm h'.some)

/-- A functor of a bimodule category free on the right that moves its generator by an invertible
object is an equivalence. -/
theorem isEquivalence_of_obj_actionLeft {M : FinBimodCat k A B} (z : M ⟶ M) (m : M.carrier)
    [(MonoidalRightAction.actionLeft B.carrier m).IsEquivalence] {g : B.carrier}
    (hg : IsInvertible g) (e : z.toFunctor.obj m ≅ m ⊙ᵣ g) : z.toFunctor.IsEquivalence := by
  obtain ⟨g', ⟨e₁⟩, ⟨e₂⟩⟩ := (exists_exactPairing_isIso_iff g).1 hg
  have := isEquivalence_tensorLeft_of_tensorIso e₁ e₂
  have i : MonoidalRightAction.actionLeft B.carrier m ⋙ z.toFunctor ≅
      tensorLeft g ⋙ MonoidalRightAction.actionLeft B.carrier m :=
    (actionLeftImageIso z.toFunctor m).symm ≪≫
      (MonoidalRightAction.curriedAction B.carrier M.carrier).flip.mapIso e ≪≫
      NatIso.ofComponents (fun d => (αᵣ m g d).symm) fun f => by
        change (m ⊙ᵣ g) ⊴ᵣ f ≫ (αᵣ m g _).inv = (αᵣ m g _).inv ≫ m ⊴ᵣ (g ◁ f)
        simp
  have := Functor.isEquivalence_of_iso i.symm
  exact Functor.isEquivalence_of_comp_left (MonoidalRightAction.actionLeft B.carrier m) _

/-- A functor of a bimodule category free on the left that moves its generator by an invertible
object is an equivalence. -/
theorem isEquivalence_of_obj_actionRight {N : FinBimodCat k B A} (z : N ⟶ N) (n : N.carrier)
    [(MonoidalLeftAction.actionRight B.carrier n).IsEquivalence] {g : B.carrier}
    (hg : IsInvertible g) (e : z.toFunctor.obj n ≅ g ⊙ₗ n) : z.toFunctor.IsEquivalence := by
  obtain ⟨g', ⟨e₁⟩, ⟨e₂⟩⟩ := (exists_exactPairing_isIso_iff g).1 hg
  have : (tensorRight g).IsEquivalence := Functor.IsEquivalence.mk' (tensorRight g')
    ((rightUnitorNatIso _).symm ≪≫ (tensoringRight _).mapIso e₁.symm ≪≫ tensorRightTensor g g')
    ((tensorRightTensor g' g).symm ≪≫ (tensoringRight _).mapIso e₂ ≪≫ rightUnitorNatIso _)
  have i : MonoidalLeftAction.actionRight B.carrier n ⋙ z.toFunctor ≅
      tensorRight g ⋙ MonoidalLeftAction.actionRight B.carrier n :=
    (actionRightImageIso z.toFunctor n).symm ≪≫
      (MonoidalLeftAction.curriedAction B.carrier N.carrier).flip.mapIso e ≪≫
      NatIso.ofComponents (fun d => (αₗ d g n).symm) fun f => by
        change f ⊵ₗ (g ⊙ₗ n) ≫ (αₗ _ g n).inv = (αₗ _ g n).inv ≫ (f ▷ g) ⊵ₗ n
        simp
  have := Functor.isEquivalence_of_iso i.symm
  exact Functor.isEquivalence_of_comp_left (MonoidalLeftAction.actionRight B.carrier n) _

/-- For `N₀` free of rank one from `B` to `A` and `M` free on the right on `m` from `A` to `B`, the
product of the generators in `N₀ ⊠ M` is simple and every simple object is that of a simple
object on either side of it. -/
theorem simple_pure_and_exists_iso_left [Simple (𝟙_ B.carrier)]
    (hs : ∀ S : B.carrier, Simple S → ∀ x : S ⟶ S, ∃ a : k, x = a • 𝟙 S)
    {N₀ : FinBimodCat k B A} (c₀ : Composite (regularVect B) (vectRegular A) N₀)
    {M : FinBimodCat k A B} (m : M.carrier)
    [(MonoidalRightAction.actionLeft B.carrier m).IsEquivalence]
    {Q : FinBimodCat k B B} (cQ : Composite N₀ M Q) :
    Simple (pureTensor cQ (pureTensor c₀ (𝟙_ B.carrier) (𝟙_ A.carrier)) m) ∧
      ∀ X : Q.carrier, Simple X → ∃ p q : B.carrier, Simple p ∧ Simple q ∧
        Nonempty (X ≅ pureTensor cQ (pureTensor c₀ p (𝟙_ A.carrier)) (m ⊙ᵣ q)) := by
  obtain ⟨Z, ⟨cZ⟩⟩ := exists_composite (vectRegular A) M
  obtain ⟨Y, ⟨cY⟩⟩ := exists_composite (regularVect B) Z
  obtain ⟨a, a', ⟨-, -, -, -, ia, -⟩, χ, χ'⟩ := Composite.exists_isAssociator c₀ cQ cZ cY
  have : a.toFunctor.IsEquivalence := isEquivalence_toFunctor χ χ'
  let o : (vectRegular A).carrier := (𝟙_ A.carrier : A.carrier)
  have : (MonoidalRightAction.actionLeft A.carrier o).IsEquivalence :=
    isEquivalence_actionLeft_regular A
  let F := cZ.functor.functor.obj o
  have : F.IsEquivalence := isEquivalence_obj_of_free cZ.isRelativeDeligneProduct
    M.isFiniteAbelian.abelian (vectRegular A).rightAction_bilinear M.leftAction_bilinear o
  have hT : IsDeligneTensorProduct k cY.functor.functor := cY.isDeligneTensorProduct_vect
  have hm : Simple m :=
    @Simple.of_iso _ _ _ _ _ (simple_obj (MonoidalRightAction.actionLeft B.carrier m)
      (𝟙_ B.carrier)) (ρᵣ m).symm
  refine ⟨?_, fun X _ => ?_⟩
  · have h₁ : Simple (pureTensor cY (𝟙_ B.carrier) (F.obj m)) :=
      have : Simple (C := (regularVect B).carrier) (𝟙_ B.carrier : B.carrier) :=
        ‹Simple (𝟙_ B.carrier)›
      have := simple_obj F m
      simple_obj_obj_of_scalar_endomorphisms hT.flip (F.obj m) (𝟙_ B.carrier : B.carrier)
        (hs _ ‹Simple (𝟙_ B.carrier)›)
    have h₂ : Simple (a.toFunctor.obj
        (pureTensor cQ (pureTensor c₀ (𝟙_ B.carrier) (𝟙_ A.carrier)) m)) :=
      @Simple.of_iso _ _ _ _ _ h₁ (ia _ _ m)
    exact @Simple.of_iso _ _ _ _ _ (@simple_obj _ _ _ _ _ _ a.toFunctor.inv _ _ h₂)
      (a.toFunctor.asEquivalence.unitIso.app _)
  · have := simple_obj a.toFunctor X
    obtain ⟨z, p, hz, hp, ⟨e⟩⟩ :=
      exists_simple_iso_of_scalar_endomorphisms hT.flip hs (a.toFunctor.obj X)
    have := simple_obj F.inv z
    let x : M.carrier := F.inv.obj z
    have := simple_obj (MonoidalRightAction.actionLeft B.carrier m).inv x
    let q : B.carrier := (MonoidalRightAction.actionLeft B.carrier m).inv.obj x
    let ex : x ≅ m ⊙ᵣ q :=
      ((MonoidalRightAction.actionLeft B.carrier m).asEquivalence.counitIso.app x).symm
    exact ⟨p, q, hp, inferInstance, ⟨a.toFunctor.preimageIso (e.symm ≪≫
      pureTensorIso cY (Iso.refl p) ((F.asEquivalence.counitIso.app z).symm ≪≫ F.mapIso ex) ≪≫
      (ia p _ (m ⊙ᵣ q)).symm)⟩⟩

/-- For `M₀` free of rank one from `A` to `B` and `N` free on the left on `n` from `B` to `A`, the
product of the generators in `N ⊠ M₀` is simple and every simple object is that of a simple
object on either side of it. -/
theorem simple_pure_and_exists_iso_right [Simple (𝟙_ B.carrier)]
    (hs : ∀ S : B.carrier, Simple S → ∀ x : S ⟶ S, ∃ a : k, x = a • 𝟙 S)
    {M₀ : FinBimodCat k A B} (c₀ : Composite (regularVect A) (vectRegular B) M₀)
    {N : FinBimodCat k B A} (n : N.carrier)
    [(MonoidalLeftAction.actionRight B.carrier n).IsEquivalence]
    {Q : FinBimodCat k B B} (cQ : Composite N M₀ Q) :
    Simple (pureTensor cQ n (pureTensor c₀ (𝟙_ A.carrier) (𝟙_ B.carrier))) ∧
      ∀ X : Q.carrier, Simple X → ∃ p q : B.carrier, Simple p ∧ Simple q ∧
        Nonempty (X ≅ pureTensor cQ (p ⊙ₗ n) (pureTensor c₀ (𝟙_ A.carrier) q)) := by
  obtain ⟨Z, ⟨cZ⟩⟩ := exists_composite N (regularVect A)
  obtain ⟨Y, ⟨cY⟩⟩ := exists_composite Z (vectRegular B)
  obtain ⟨a, a', ⟨-, -, -, -, ia, -⟩, χ, χ'⟩ := Composite.exists_isAssociator cZ cY c₀ cQ
  have : a.toFunctor.IsEquivalence := isEquivalence_toFunctor χ χ'
  let o : (regularVect A).carrier := (𝟙_ A.carrier : A.carrier)
  have : (MonoidalLeftAction.actionRight A.carrier o).IsEquivalence :=
    @Functor.isEquivalence_of_iso _ _ _ _ _ _ (regularActionIso A).symm
      (isEquivalence_actionLeft_regular A)
  let F := cZ.functor.functor.flip.obj o
  have : F.IsEquivalence := isEquivalence_flip_obj_of_free cZ.isRelativeDeligneProduct
    N.isFiniteAbelian.abelian N.rightAction_bilinear (regularVect A).leftAction_bilinear o
  have hT : IsDeligneTensorProduct k cY.functor.functor := cY.isDeligneTensorProduct_vect
  have hn : Simple n :=
    @Simple.of_iso _ _ _ _ _ (simple_obj (MonoidalLeftAction.actionRight B.carrier n)
      (𝟙_ B.carrier)) (λₗ n).symm
  refine ⟨?_, fun X _ => ?_⟩
  · have h₁ : Simple (pureTensor cY (F.obj n) (𝟙_ B.carrier)) :=
      have : Simple (C := (vectRegular B).carrier) (𝟙_ B.carrier : B.carrier) :=
        ‹Simple (𝟙_ B.carrier)›
      have := simple_obj F n
      simple_obj_obj_of_scalar_endomorphisms hT (F.obj n) (𝟙_ B.carrier : B.carrier)
        (hs _ ‹Simple (𝟙_ B.carrier)›)
    exact @Simple.of_iso _ _ _ _ _ (@simple_obj _ _ _ _ _ _ a.toFunctor _ _ h₁) (ia n _ _).symm
  · have := simple_obj a.toFunctor.inv X
    obtain ⟨z, q, hz, hq, ⟨e⟩⟩ :=
      exists_simple_iso_of_scalar_endomorphisms hT hs (a.toFunctor.inv.obj X)
    have := simple_obj F.inv z
    let x : N.carrier := F.inv.obj z
    have := simple_obj (MonoidalLeftAction.actionRight B.carrier n).inv x
    let p : B.carrier := (MonoidalLeftAction.actionRight B.carrier n).inv.obj x
    let ex : x ≅ p ⊙ₗ n :=
      ((MonoidalLeftAction.actionRight B.carrier n).asEquivalence.counitIso.app x).symm
    exact ⟨p, q, inferInstance, hq, ⟨(a.toFunctor.asEquivalence.counitIso.app X).symm ≪≫
      a.toFunctor.mapIso (e.symm ≪≫ pureTensorIso cY
        ((F.asEquivalence.counitIso.app z).symm ≪≫ F.mapIso ex) (Iso.refl q)) ≪≫
      ia (p ⊙ₗ n) _ q⟩⟩

variable {M : FinBimodCat k A B} (m : M.carrier)
  [(MonoidalRightAction.actionLeft B.carrier m).IsEquivalence] {N : FinBimodCat k B A}
  (adj : TensorCat.FinBimodCat.Adjunction M N) {n : N.carrier}

/-- The counit of a free bimodule category takes the pair of generators to the unit. -/
theorem nonempty_counit_iso_of_free
    (eW : adj.unit.toFunctor.obj (𝟙_ A.carrier) ≅ pureTensor adj.compGF m n) :
    Nonempty (adj.counit.toFunctor.obj (pureTensor adj.compFG n m) ≅ 𝟙_ B.carrier) := by
  obtain ⟨X, Y, cX, cY, h₁, a, h₂, ⟨i₁, -⟩, ⟨-, -, -, -, ia, -⟩, ⟨i₂, -⟩, ⟨φ⟩⟩ := adj.left_zigzag
  exact ⟨(MonoidalRightAction.actionLeft B.carrier m).preimageIso
    ((i₂ m _).symm ≪≫ h₂.toFunctor.mapIso ((ia m n m).symm ≪≫ a.toFunctor.mapIso
      (pureTensorIso cX eW.symm (Iso.refl m) ≪≫ (i₁ (𝟙_ A.carrier) m).symm ≪≫
        h₁.toFunctor.mapIso (λₗ m))) ≪≫ objIso φ m ≪≫ (ρᵣ m).symm)⟩

/-- An adjoint of a free bimodule category is free on the left on the second factor of the unit. -/
theorem isEquivalence_actionRight_of_free [IsSemisimple B.carrier] [IsSemisimple N.carrier]
    (eW : adj.unit.toFunctor.obj (𝟙_ A.carrier) ≅ pureTensor adj.compGF m n) :
    (MonoidalLeftAction.actionRight B.carrier n).IsEquivalence := by
  obtain ⟨X, Y, cX, cY, k₁, b, b', k₂, ⟨i₁, -⟩, ⟨-, -, -, -, ib, -⟩, -, ⟨χ⟩, ⟨i₂, -⟩, ⟨φ⟩⟩ :=
    adj.right_zigzag
  obtain ⟨eε⟩ := nonempty_counit_iso_of_free m adj eW
  let E : N.carrier ⥤ B.carrier :=
    adj.compFG.functor.functor.flip.obj m ⋙ adj.counit.toFunctor
  obtain ⟨_, _, -⟩ : IsRightExactLinear k E :=
    (adj.compFG.functor.isRightExactBilinear.2 m).comp adj.counit.isRightExactLinear
  obtain ⟨_, _, -⟩ := N.leftAction_bilinear.2 n
  refine isEquivalence_of_obj_iso (k := k) (MonoidalLeftAction.actionRight B.carrier n) E
    (fun d => ⟨adj.counit.toFunctor.mapIso (pureTensorLeftIso adj.compFG d n m).symm ≪≫
      (Functor.LeftLinear.μₗIso adj.counit.toFunctor d _).symm ≪≫
        whiskerLeftIso d eε ≪≫ ρ_ d⟩)
    fun x => ⟨(i₂ _ n).symm ≪≫ k₂.toFunctor.mapIso ((objIso χ _).symm ≪≫ b'.toFunctor.mapIso
      (ib x m n ≪≫ pureTensorIso cX (Iso.refl x) eW.symm ≪≫ (i₁ x (𝟙_ A.carrier)).symm ≪≫
        k₁.toFunctor.mapIso (ρᵣ x))) ≪≫ objIso φ x⟩

omit [(MonoidalRightAction.actionLeft B.carrier m).IsEquivalence] in
/-- The counit takes the translates of a pair that it takes to the unit to their product. -/
theorem nonempty_counit_obj_iso {m : M.carrier} (eε : adj.counit.toFunctor.obj
      (pureTensor adj.compFG n m) ≅ (𝟙_ B.carrier : B.carrier)) (p q : B.carrier) :
    Nonempty (adj.counit.toFunctor.obj (pureTensor adj.compFG (p ⊙ₗ n) (m ⊙ᵣ q)) ≅
      (p ⊗ q : B.carrier)) := by
  let x : B.carrier := adj.counit.toFunctor.obj (pureTensor adj.compFG (p ⊙ₗ n) m)
  let e : x ≅ p := adj.counit.toFunctor.mapIso (pureTensorLeftIso adj.compFG p n m).symm ≪≫
    (Functor.LeftLinear.μₗIso adj.counit.toFunctor p _).symm ≪≫
      actionRightIso (C := B.carrier) (D := (regular B).carrier) p eε ≪≫ ρ_ p
  exact ⟨adj.counit.toFunctor.mapIso (pureTensorRightIso adj.compFG (p ⊙ₗ n) m q).symm ≪≫
    (Functor.RightLinear.μᵣIso adj.counit.toFunctor _ q).symm ≪≫
      (whiskerRightIso e q : x ⊗ q ≅ p ⊗ q)⟩

variable {B' : Type u₁} [Bicategory.{w₁, v₁} B'] (R : TCReading k B')
  [Simple (𝟙_ B.carrier)] (hp : TensorCat.IsPointed B.carrier)
  (hs : ∀ S : B.carrier, Simple S → ∀ x : S ⟶ S, ∃ a : k, x = a • 𝟙 S)

include hp hs in
/-- The left zigzag of a free bimodule category, formed with the associator of a reading, is
invertible. -/
theorem isIso_leftZigzag_of_free [PerfectField k] (hB : IsSeparable k B.carrier)
    (eW : adj.unit.toFunctor.obj (𝟙_ A.carrier) ≅ pureTensor adj.compGF m n)
    {X Y : FinBimodCat k A B} {cX : Composite adj.GF M X} {cY : Composite M adj.FG Y}
    {h₁ : M ⟶ X} {h₂ : Y ⟶ M}
    (e₁ : (Composite.leftUnit M).IsInduced cX adj.unit (𝟙 M) h₁)
    (e₂ : cY.IsInduced (Composite.rightUnit M) (𝟙 M) adj.counit h₂) :
    IsIso (R.two h₁ ≫ (R.assocIso adj.compGF cX adj.compFG cY).hom ≫ R.two h₂) := by
  obtain ⟨i₁, -⟩ := e₁
  obtain ⟨i₂, -⟩ := e₂
  obtain ⟨eε⟩ := nonempty_counit_iso_of_free m adj eW
  obtain ⟨N₀, ⟨c₀⟩⟩ := exists_composite (regularVect B) (vectRegular A)
  obtain ⟨g, ⟨eg⟩⟩ := exists_hom_pure_unit hB c₀ n
  obtain ⟨P₀, ⟨cP₀⟩⟩ := exists_composite M N₀
  obtain ⟨X₀, ⟨cX₀⟩⟩ := exists_composite P₀ M
  obtain ⟨Q₀, ⟨cQ₀⟩⟩ := exists_composite N₀ M
  obtain ⟨Y₀, ⟨cY₀⟩⟩ := exists_composite M Q₀
  let u : N₀.carrier := pureTensor c₀ (𝟙_ B.carrier) (𝟙_ A.carrier)
  obtain ⟨hu, hQ₀⟩ := simple_pure_and_exists_iso_left hs c₀ m cQ₀
  -- the generator of the triple composite is simple
  let F := cY₀.functor.functor.obj m
  have : F.IsEquivalence := isEquivalence_obj_of_free cY₀.isRelativeDeligneProduct
    Q₀.isFiniteAbelian.abelian M.rightAction_bilinear Q₀.leftAction_bilinear m
  obtain ⟨a, a', ⟨-, -, -, -, ia, -⟩, χ, χ'⟩ := Composite.exists_isAssociator cP₀ cX₀ cQ₀ cY₀
  have : a'.toFunctor.IsEquivalence := isEquivalence_toFunctor χ' χ
  let gen : X₀.carrier := pureTensor cX₀ (pureTensor cP₀ m u) m
  have : Simple gen :=
    have := simple_obj F (pureTensor cQ₀ u m)
    have := simple_obj a'.toFunctor (F.obj (pureTensor cQ₀ u m))
    Simple.of_iso ((objIso χ.some gen).symm ≪≫ a'.toFunctor.mapIso (ia m u m))
  obtain ⟨θ₀, θi₀, hθ₀, -, hi, hi'⟩ := R.exists_assocFunctor cP₀ cX₀ cQ₀ cY₀
  have : θ₀.toFunctor.IsEquivalence := isEquivalence_toFunctor hi hi'
  have := simple_obj θ₀.toFunctor gen
  have := simple_obj F.inv (θ₀.toFunctor.obj gen)
  obtain ⟨p, q, hp', hq', ⟨e⟩⟩ := hQ₀ (F.inv.obj (θ₀.toFunctor.obj gen)) inferInstance
  have := IsLocallyFinite.hasFiniteBiproducts (k := k) (C := Y₀.carrier)
  have := IsLocallyFinite.hasFiniteBiproducts (k := k) (C := Y.carrier)
  obtain ⟨θ, -, hθ, -⟩ := R.exists_assocFunctor adj.compGF cX adj.compFG cY
  -- its image under the associator, carried to the given factors
  obtain ⟨ψ⟩ := TCReading.nonempty_assoc_pure_iso R (J := Unit) (𝟙 M) g (𝟙 M)
    (s := fun _ => m) (t := fun _ => pureTensor c₀ p (𝟙_ A.carrier)) (u := fun _ => m ⊙ᵣ q)
    hθ₀ hθ ((F.asEquivalence.counitIso.app _).symm ≪≫ F.mapIso e ≪≫
      (biproductUniqueIso (fun _ : Unit => F.obj _)).symm)
  let ep : g.toFunctor.obj (pureTensor c₀ p (𝟙_ A.carrier)) ≅ p ⊙ₗ n :=
    g.toFunctor.mapIso (pureTensorIso c₀ (ρ_ p).symm (Iso.refl _) ≪≫
      (pureTensorLeftIso c₀ p (𝟙_ B.carrier) (𝟙_ A.carrier)).symm) ≪≫
      (Functor.LeftLinear.μₗIso g.toFunctor p u).symm ≪≫ actionRightIso p eg
  obtain ⟨eq⟩ := nonempty_counit_obj_iso adj eε p q
  rw [← hθ, ← R.two_comp, ← R.two_comp]
  refine (R.isIso_two_iff _).2 (exists_inverse_of_isEquivalence _
    (isEquivalence_of_obj_actionLeft _ m (g := p ⊗ q) ((hp p hp').tensor (hp q hq')) ?_))
  exact h₂.toFunctor.mapIso (θ.toFunctor.mapIso (h₁.toFunctor.mapIso (λₗ m).symm ≪≫
      i₁ (𝟙_ A.carrier) m ≪≫
      pureTensorIso cX (eW ≪≫ pureTensorIso adj.compGF (Iso.refl m) eg.symm) (Iso.refl m)) ≪≫
        ψ ≪≫ biproductUniqueIso _ ≪≫
          pureTensorIso cY (Iso.refl m) (pureTensorIso adj.compFG ep (Iso.refl _))) ≪≫
    i₂ m _ ≪≫ (MonoidalRightAction.actionLeft B.carrier m).mapIso eq

include hp hs in
/-- The right zigzag of a free bimodule category, formed with the associator of a reading, is
invertible. -/
theorem isIso_rightZigzag_of_free [PerfectField k] (hA : IsSeparable k A.carrier)
    [IsSemisimple B.carrier] [IsSemisimple N.carrier]
    (eW : adj.unit.toFunctor.obj (𝟙_ A.carrier) ≅ pureTensor adj.compGF m n)
    {X Y : FinBimodCat k B A} {cX : Composite N adj.GF X} {cY : Composite adj.FG N Y}
    {k₁ : N ⟶ X} {k₂ : Y ⟶ N}
    (e₁ : (Composite.rightUnit N).IsInduced cX (𝟙 N) adj.unit k₁)
    (e₂ : cY.IsInduced (Composite.leftUnit N) adj.counit (𝟙 N) k₂) :
    IsIso (R.two k₁ ≫ (R.assocIso adj.compFG cY adj.compGF cX).inv ≫ R.two k₂) := by
  obtain ⟨i₁, -⟩ := e₁
  obtain ⟨i₂, -⟩ := e₂
  obtain ⟨eε⟩ := nonempty_counit_iso_of_free m adj eW
  have := isEquivalence_actionRight_of_free m adj eW
  obtain ⟨M₀, ⟨c₀⟩⟩ := exists_composite (regularVect A) (vectRegular B)
  obtain ⟨g, ⟨eg⟩⟩ := exists_hom_pure_unit hA c₀ m
  obtain ⟨Q₀, ⟨cQ₀⟩⟩ := exists_composite N M₀
  obtain ⟨Y₀, ⟨cY₀⟩⟩ := exists_composite Q₀ N
  obtain ⟨P₀, ⟨cP₀⟩⟩ := exists_composite M₀ N
  obtain ⟨X₀, ⟨cX₀⟩⟩ := exists_composite N P₀
  let u : M₀.carrier := pureTensor c₀ (𝟙_ A.carrier) (𝟙_ B.carrier)
  obtain ⟨hu, hQ₀⟩ := simple_pure_and_exists_iso_right hs c₀ n cQ₀
  -- the generator of the triple composite is simple
  let F := cY₀.functor.functor.flip.obj n
  have : F.IsEquivalence := isEquivalence_flip_obj_of_free cY₀.isRelativeDeligneProduct
    Q₀.isFiniteAbelian.abelian Q₀.rightAction_bilinear N.leftAction_bilinear n
  obtain ⟨a, a', ⟨-, -, -, -, ia, -⟩, χ, χ'⟩ := Composite.exists_isAssociator cQ₀ cY₀ cP₀ cX₀
  have : a.toFunctor.IsEquivalence := isEquivalence_toFunctor χ χ'
  let gen : X₀.carrier := pureTensor cX₀ n (pureTensor cP₀ u n)
  have : Simple gen :=
    have := simple_obj F (pureTensor cQ₀ n u)
    have : Simple (a.toFunctor.obj (pureTensor cY₀ (pureTensor cQ₀ n u) n)) :=
      simple_obj a.toFunctor (F.obj (pureTensor cQ₀ n u))
    Simple.of_iso (ia n u n).symm
  obtain ⟨θ₀, θi₀, -, hθi₀, hi, hi'⟩ := R.exists_assocFunctor cQ₀ cY₀ cP₀ cX₀
  have : θi₀.toFunctor.IsEquivalence := isEquivalence_toFunctor hi' hi
  have := simple_obj θi₀.toFunctor gen
  have := simple_obj F.inv (θi₀.toFunctor.obj gen)
  obtain ⟨p, q, hp', hq', ⟨e⟩⟩ := hQ₀ (F.inv.obj (θi₀.toFunctor.obj gen)) inferInstance
  have := IsLocallyFinite.hasFiniteBiproducts (k := k) (C := Y₀.carrier)
  have := IsLocallyFinite.hasFiniteBiproducts (k := k) (C := Y.carrier)
  obtain ⟨-, θi, -, hθi, -⟩ := R.exists_assocFunctor adj.compFG cY adj.compGF cX
  -- its image under the inverse associator, carried to the given factors
  obtain ⟨ψ⟩ := TCReading.nonempty_assocInv_pure_iso R (J := Unit) (𝟙 N) g (𝟙 N)
    (s := fun _ => p ⊙ₗ n) (t := fun _ => pureTensor c₀ (𝟙_ A.carrier) q) (u := fun _ => n)
    hθi₀ hθi ((F.asEquivalence.counitIso.app _).symm ≪≫ F.mapIso e ≪≫
      (biproductUniqueIso (fun _ : Unit => F.obj _)).symm)
  let eq' : g.toFunctor.obj (pureTensor c₀ (𝟙_ A.carrier) q) ≅ m ⊙ᵣ q :=
    g.toFunctor.mapIso (pureTensorIso c₀ (Iso.refl _) (λ_ q).symm ≪≫
      (pureTensorRightIso c₀ (𝟙_ A.carrier) (𝟙_ B.carrier) q).symm) ≪≫
      (Functor.RightLinear.μᵣIso g.toFunctor u q).symm ≪≫ actionLeftIso eg q
  obtain ⟨eq⟩ := nonempty_counit_obj_iso adj eε p q
  rw [← hθi, ← R.two_comp, ← R.two_comp]
  refine (R.isIso_two_iff _).2 (exists_inverse_of_isEquivalence _
    (isEquivalence_of_obj_actionRight _ n (g := p ⊗ q) ((hp p hp').tensor (hp q hq')) ?_))
  exact k₂.toFunctor.mapIso (θi.toFunctor.mapIso (k₁.toFunctor.mapIso (ρᵣ n).symm ≪≫
      i₁ n (𝟙_ A.carrier) ≪≫
      pureTensorIso cX (Iso.refl n) (eW ≪≫ pureTensorIso adj.compGF eg.symm (Iso.refl n))) ≪≫
        ψ ≪≫ biproductUniqueIso _ ≪≫
          pureTensorIso cY (pureTensorIso adj.compFG (Iso.refl _) eq') (Iso.refl n)) ≪≫
    i₂ _ n ≪≫ (MonoidalLeftAction.actionRight B.carrier n).mapIso eq

include hp hs in
omit [(MonoidalRightAction.actionLeft B.carrier m).IsEquivalence] in
/-- A semisimple bimodule category free of rank one on the right over a pointed separable category
with scalar simples has a semisimple partner that is its left and right adjoint in every
reading. -/
theorem exists_swap_adjunctions_of_free [PerfectField k] (hA : IsSeparable k A.carrier)
    (hB : IsSeparable k B.carrier) [IsSemisimple M.carrier]
    [(MonoidalRightAction.actionLeft B.carrier m).IsEquivalence] :
    ∃ N : FinBimodCat k B A, IsSemisimple N.carrier ∧
      Nonempty (Bicategory.Adjunction (R.one M) (R.one N)) ∧
      Nonempty (Bicategory.Adjunction (R.one N) (R.one M)) := by
  obtain ⟨N, adj, hN⟩ := (Separable.exists_adjunction hA hB M).1
  have : IsSemisimple B.carrier := hB.2.1.toIsSemisimple
  let F := adj.compGF.functor.functor.obj m
  have : F.IsEquivalence := isEquivalence_obj_of_free adj.compGF.isRelativeDeligneProduct
    N.isFiniteAbelian.abelian M.rightAction_bilinear N.leftAction_bilinear m
  let eW : adj.unit.toFunctor.obj (𝟙_ A.carrier) ≅
      pureTensor adj.compGF m (F.objPreimage (adj.unit.toFunctor.obj (𝟙_ A.carrier))) :=
    (F.objObjPreimageIso _).symm
  obtain ⟨X, Y, cX, cY, h₁, a, h₂, e₁, -, e₂, -⟩ := adj.left_zigzag
  obtain ⟨X', Y', cX', cY', k₁, b, b', k₂, f₁, -, -, -, f₂, -⟩ := adj.right_zigzag
  have : IsSemisimple adj.GF.carrier := Separable.isSemisimple_composite hB adj.compGF
  have : IsSemisimple X.carrier := Separable.isSemisimple_composite hA cX
  have : IsSemisimple X'.carrier := Separable.isSemisimple_composite hA cX'
  exact ⟨N, hN, R.nonempty_adjunction_and_swap e₁ e₂
    (isIso_leftZigzag_of_free m adj R hp hs hB eW e₁ e₂) f₁ f₂
    (isIso_rightZigzag_of_free m adj R hp hs hA eW f₁ f₂)⟩

end

end FusionFieldTheory.Dualizable
