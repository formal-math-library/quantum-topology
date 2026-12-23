/-
The sub-4-category of the proofs that corresponds to an official one.
-/
import Canon.Lemmas.Links2.Proofs.BraidedMorita.InducedFunctors
import Canon.Lemmas.Links2.Proofs.BraidedMorita.Products
import Canon.Lemmas.Links2.Proofs.BraidedMorita.VerticalComposite
import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.BraidedFusion.IsClosed
import Canon.PrTensor.SubBrTens

/-!
# The sub-4-category of the proofs that corresponds to an official one

Let `k` be a field in the universe `u`, and let all categories have objects in `Type (u + 1)` and
morphisms in `Type u`, as in the official definitions. The cells of the Morita 4-category of braided
tensor categories of the proofs, `Canon.BraidedMoritaCells`, are translated to official ones by
`Published2.Links.BraidedMorita.centeredEquiv` and its companions. The cells of the proofs whose
translations belong to an official sub-4-category form a sub-4-category of the proofs: they are
closed under units, identities, compositions and products, and the composites and products exist.

## Main definitions and statements

* `Published2.Links.BraidedMorita.moritaSubcategory S`: the sub-4-category of the proofs.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open BraidedDualizability Canon.Bridge.PrTensorCells

universe u

namespace Published2.Links.BraidedMorita

variable {k : Type u} [Field k]

section Hom

variable {A B : PrTensor.BrTensCat k} {C D : PrTensor.CentralAlg A B}

/-- The centred structure for the first braided category does not change when a centred bimodule
category of the proofs is translated forth and back. -/
theorem centeredLeft_centeredBack (U : Canon.CenteredBimodule (alg C) (alg D)) :
    (centered (centeredBack U)).centeredLeft = U.centeredLeft :=
  eq_of_heq (congr_arg_heq (fun X => X.centeredLeft) (centered_centeredBack U))

/-- The centred structure for the second braided category does not change when a centred bimodule
category of the proofs is translated forth and back. -/
theorem centeredRight_centeredBack (U : Canon.CenteredBimodule (alg C) (alg D)) :
    (centered (centeredBack U)).centeredRight = U.centeredRight :=
  eq_of_heq (congr_arg_heq (fun X => X.centeredRight) (centered_centeredBack U))

/-- A functor of centred bimodule categories of the proofs, as a functor of the corresponding
official ones. -/
noncomputable def homBack {U V : Canon.CenteredBimodule (alg C) (alg D)}
    (F : Canon.CenteredBimodule.Hom U V) : centeredBack U ⟶ centeredBack V :=
  centeredHomBack (M := centeredBack U) (N := centeredBack V)
    { functor := F.functor
      preservesColimits := F.preservesColimits
      centered_left := by
        rw [centeredLeft_centeredBack, centeredLeft_centeredBack]
        exact F.centered_left
      centered_right := by
        rw [centeredRight_centeredBack, centeredRight_centeredBack]
        exact F.centered_right }

variable (S : PrTensor.SubBrTens k)

/-- An official centred bimodule category belongs to a sub-4-category exactly when the one that is
translated forth and back does. -/
theorem two_centered_iff (P : PrTensor.CenteredBimod C D) :
    S.two (centeredBack (centered P)) ↔ S.two P := by
  rw [centeredBack_centered]

/-- Membership of an official functor in a sub-4-category depends only on its source, its target and
the underlying bimodule functor. -/
theorem three_congr {P P' Q Q' : PrTensor.CenteredBimod C D} (hP : P' = P) (hQ : Q' = Q)
    {f : P' ⟶ Q'} {g : P ⟶ Q} (h : HEq f.toHom g.toHom) : S.three f ↔ S.three g := by
  subst hP hQ
  obtain ⟨f, hf⟩ := f
  obtain ⟨g, hg⟩ := g
  obtain rfl : f = g := eq_of_heq h
  rfl

/-- A functor between official centred bimodule categories belongs to a sub-4-category exactly when
the one between the categories that are translated forth and back does. -/
theorem three_homBack_iff {P Q : PrTensor.CenteredBimod C D}
    (F : Canon.CenteredBimodule.Hom (centered P) (centered Q)) :
    S.three (homBack F) ↔ S.three (centeredHomBack F) :=
  three_congr S (centeredBack_centered P) (centeredBack_centered Q) HEq.rfl

end Hom

section Closure

variable {S : PrTensor.SubBrTens k}

section Horizontal

variable {A₁ A₂ A₃ : PrTensor.BrTensCat k} {C₁ D₁ : PrTensor.CentralAlg A₁ A₂}
  {C₂ D₂ : PrTensor.CentralAlg A₂ A₃} {X Y : PrTensor.CentralAlg A₁ A₃}
  {g : Canon.CentralAlgebraComposition (alg C₁) (alg C₂) (alg X)}
  {g' : Canon.CentralAlgebraComposition (alg D₁) (alg D₂) (alg Y)}
  {M M' : Canon.CenteredBimodule (alg C₁) (alg D₁)}
  {N N' : Canon.CenteredBimodule (alg C₂) (alg D₂)} {Z Z' : Canon.CenteredBimodule (alg X) (alg Y)}

/-- An official sub-4-category is closed under the horizontal composites of the proofs. -/
theorem two_horizontal (h : Canon.HorizontalComposition g g' M N Z) (hM : S.two (centeredBack M))
    (hN : S.two (centeredBack N)) : S.two (centeredBack Z) := by
  obtain ⟨c, rfl⟩ := compositeEquiv.surjective g
  obtain ⟨d, rfl⟩ := compositeEquiv.surjective g'
  obtain ⟨M, rfl⟩ := (officialEquiv _ _).symm.surjective M
  obtain ⟨N, rfl⟩ := (officialEquiv _ _).symm.surjective N
  obtain ⟨Z, rfl⟩ := (officialEquiv _ _).symm.surjective Z
  exact (two_centered_iff S Z).2 (S.two_hcomposite (hcompositeOf h) ((two_centered_iff S M).1 hM)
    ((two_centered_iff S N).1 hN))

/-- An official sub-4-category is closed under the functors that are induced on horizontal
composites in the sense of the proofs. -/
theorem three_horizontal {h : Canon.HorizontalComposition g g' M N Z}
    {h' : Canon.HorizontalComposition g g' M' N' Z'} {F : Canon.CenteredBimodule.Hom M M'}
    {G : Canon.CenteredBimodule.Hom N N'} {H : Canon.CenteredBimodule.Hom Z Z'}
    (φ : Canon.IsHorizontallyInduced h h' F G H) (hF : S.three (homBack F))
    (hG : S.three (homBack G)) : S.three (homBack H) := by
  obtain ⟨c, rfl⟩ := compositeEquiv.surjective g
  obtain ⟨d, rfl⟩ := compositeEquiv.surjective g'
  obtain ⟨M, rfl⟩ := (officialEquiv _ _).symm.surjective M
  obtain ⟨N, rfl⟩ := (officialEquiv _ _).symm.surjective N
  obtain ⟨Z, rfl⟩ := (officialEquiv _ _).symm.surjective Z
  obtain ⟨M', rfl⟩ := (officialEquiv _ _).symm.surjective M'
  obtain ⟨N', rfl⟩ := (officialEquiv _ _).symm.surjective N'
  obtain ⟨Z', rfl⟩ := (officialEquiv _ _).symm.surjective Z'
  exact (three_homBack_iff S H).2 (S.three_hinduced (hcompositeOf h) (hcompositeOf h')
    ((isHInducedFunctor_iff (hcompositeOf h) (hcompositeOf h') (centeredHomBack F)
      (centeredHomBack G) (centeredHomBack H)).2 φ) ((three_homBack_iff S F).1 hF)
        ((three_homBack_iff S G).1 hG))

end Horizontal

section Product

variable {A A' AA B B' BB : PrTensor.BrTensCat k} {C D : PrTensor.CentralAlg A B}
  {C' D' : PrTensor.CentralAlg A' B'} {E F : PrTensor.CentralAlg AA BB}
  {πA : Canon.BraidedTensorCatProduct (br A) (br A') (br AA)}
  {πB : Canon.BraidedTensorCatProduct (br B) (br B') (br BB)}

/-- Products of official central algebras in the sense of the proofs come from official ones, over
any products of their sources and of their targets. -/
theorem exists_algProduct_eq (π : Canon.CentralAlgebraProduct πA πB (alg C) (alg C') (alg E)) :
    ∃ P : PrTensor.CentralAlg.Product C C' (brProductBack πA) (brProductBack πB) E,
      algProduct P = π :=
  ⟨algebraProductOf (PA := brProductBack πA) (PB := brProductBack πB) π,
    algProduct_algebraProductOf (PA := brProductBack πA) (PB := brProductBack πB) π⟩

/-- An official sub-4-category is closed under the products of central algebras of the proofs. -/
theorem one_product (π : Canon.CentralAlgebraProduct πA πB (alg C) (alg C') (alg E))
    (hC : S.one C) (hC' : S.one C') : S.one E := by
  obtain ⟨P, -⟩ := exists_algProduct_eq π
  exact S.one_product P hC hC'

variable {π : Canon.CentralAlgebraProduct πA πB (alg C) (alg C') (alg E)}
  {π₁ : Canon.CentralAlgebraProduct πA πB (alg D) (alg D') (alg F)}
  {M M₁ : Canon.CenteredBimodule (alg C) (alg D)} {N N₁ : Canon.CenteredBimodule (alg C') (alg D')}
  {Z Z₁ : Canon.CenteredBimodule (alg E) (alg F)}

/-- An official sub-4-category is closed under the products of centred bimodule categories of the
proofs. -/
theorem two_product (b : Canon.CenteredBimoduleProduct π π₁ M N Z) (hM : S.two (centeredBack M))
    (hN : S.two (centeredBack N)) : S.two (centeredBack Z) := by
  obtain ⟨P, rfl⟩ := exists_algProduct_eq π
  obtain ⟨P', rfl⟩ := exists_algProduct_eq π₁
  obtain ⟨M, rfl⟩ := (officialEquiv _ _).symm.surjective M
  obtain ⟨N, rfl⟩ := (officialEquiv _ _).symm.surjective N
  obtain ⟨Z, rfl⟩ := (officialEquiv _ _).symm.surjective Z
  exact (two_centered_iff S Z).2 (S.two_product (centeredProductOf b) ((two_centered_iff S M).1 hM)
    ((two_centered_iff S N).1 hN))

/-- An official sub-4-category is closed under the products of functors of the proofs. -/
theorem three_product {b : Canon.CenteredBimoduleProduct π π₁ M N Z}
    {b' : Canon.CenteredBimoduleProduct π π₁ M₁ N₁ Z₁} {F : Canon.CenteredBimodule.Hom M M₁}
    {G : Canon.CenteredBimodule.Hom N N₁} {H : Canon.CenteredBimodule.Hom Z Z₁}
    (φ : Canon.IsProductFunctor b b' F G H) (hF : S.three (homBack F))
    (hG : S.three (homBack G)) : S.three (homBack H) := by
  obtain ⟨P, rfl⟩ := exists_algProduct_eq π
  obtain ⟨P', rfl⟩ := exists_algProduct_eq π₁
  obtain ⟨M, rfl⟩ := (officialEquiv _ _).symm.surjective M
  obtain ⟨N, rfl⟩ := (officialEquiv _ _).symm.surjective N
  obtain ⟨Z, rfl⟩ := (officialEquiv _ _).symm.surjective Z
  obtain ⟨M₁, rfl⟩ := (officialEquiv _ _).symm.surjective M₁
  obtain ⟨N₁, rfl⟩ := (officialEquiv _ _).symm.surjective N₁
  obtain ⟨Z₁, rfl⟩ := (officialEquiv _ _).symm.surjective Z₁
  obtain ⟨c, rfl⟩ : ∃ c : PrTensor.CenteredBimod.Product M N P P' Z, centeredProduct c = b :=
    ⟨_, centeredProduct_centeredProductOf b⟩
  obtain ⟨c', rfl⟩ : ∃ c : PrTensor.CenteredBimod.Product M₁ N₁ P P' Z₁, centeredProduct c = b' :=
    ⟨_, centeredProduct_centeredProductOf b'⟩
  exact (three_homBack_iff S H).2 (S.three_product c c' ((isProductFunctor_iff c c'
    (centeredHomBack F) (centeredHomBack G) (centeredHomBack H)).2 φ)
      ((three_homBack_iff S F).1 hF) ((three_homBack_iff S G).1 hG))

end Product

section Vertical

variable {A B : PrTensor.BrTensCat k} {Z W V : Canon.CentralAlgebra (br A) (br B)}
  {M M' : Canon.CenteredBimodule Z W} {N N' : Canon.CenteredBimodule W V}
  {P P' : Canon.CenteredBimodule Z V}

/-- An official sub-4-category is closed under the functors that are induced on vertical composites
in the sense of the proofs. -/
theorem three_vertical (T : Canon.VerticalComposition M N P)
    (T' : Canon.VerticalComposition M' N' P') {F : Canon.CenteredBimodule.Hom M M'}
    {G : Canon.CenteredBimodule.Hom N N'} {H : Canon.CenteredBimodule.Hom P P'}
    (φ : Canon.IsVerticallyInduced T.toBimoduleBalancedFunctor T'.toBimoduleBalancedFunctor F G H)
    (hF : S.three (homBack (moveHom F))) (hG : S.three (homBack (moveHom G))) :
    S.three (homBack (moveHom H)) :=
  S.three_induced (verticalEquiv M N P T) (verticalEquiv M' N' P' T')
    ((isInducedFunctor_iff _ _ (homBack (moveHom F)) (homBack (moveHom G))
      (homBack (moveHom H))).2 (φ.map fun φ =>
        ⟨φ.iso, φ.naturality, φ.balance, φ.leftAction, φ.rightAction⟩)) hF hG

end Vertical

end Closure

variable (S : PrTensor.SubBrTens k)

/-- The cells of the proofs whose translations belong to an official sub-4-category. -/
noncomputable def moritaCells : Canon.BraidedMoritaCells k where
  object A := S.obj (brBack A)
  algebra {A B} Z := S.one (algBack (A := brBack A) (B := brBack B) Z)
  bimodule {A B _ _} M := S.two (centeredBack (move (A := brBack A) (B := brBack B) M))
  functor {A B _ _ _ _} F := S.three (homBack (moveHom (A := brBack A) (B := brBack B) F))

/-- The cells of the proofs whose translations belong to an official sub-4-category are closed under
units, identities, compositions and products. -/
theorem isClosed_moritaCells : (moritaCells S).IsClosed where
  unit := S.obj_vect
  id_algebra A hA := S.one_regular hA
  id_bimodule {A B} _ _ C hC := by
    let Z : Canon.CentralAlgebra (br (brBack A)) (br (brBack B)) := C
    have h : centeredBack (move Z.identityBimodule) =
        PrTensor.CenteredBimod.regular (algBack Z) :=
      (congrArg centeredBack (algBackIso Z).symm.target_source_identityBimodule).trans
        centeredBack_identityBimodule
    exact (congrArg (fun X => S.two X) h).mpr (S.two_regular hC)
  id_functor _ _ C D _ _ M hM :=
    ⟨{ functor := Canon.BimoduleFunctor.id k C.carrier D.carrier M.carrier
       preservesColimits := inferInstanceAs (PreservesColimitsOfSize.{u, u} (𝟭 M.carrier))
       centered_left := Canon.BimoduleFunctor.IsCentered.id M.centeredLeft
       centered_right := Canon.BimoduleFunctor.IsCentered.id M.centeredRight }, rfl, S.three_id hM⟩
  product A B hA hB := by
    have h : ∀ P, Nonempty (Canon.BraidedTensorCatProduct A B P) → S.obj (brBack P) :=
      fun P ⟨π⟩ => S.obj_product
        (brProductBack (A := brBack A) (B := brBack B) (P := brBack P) π) hA hB
    obtain ⟨P, hP⟩ := Canon.BraidedTensorCat.exists_product A B
    exact ⟨⟨P, hP, h P hP⟩, h⟩
  algebra_comp {A B E} _ _ _ C D hC hD := by
    have h : ∀ T, Nonempty (Canon.CentralAlgebraComposition C D T) →
        S.one (algBack (A := brBack A) (B := brBack E) T) := fun T ⟨γ⟩ => S.one_composite
      (compositionEquiv (A := brBack A) (B := brBack B) (E := brBack E) C D T γ) hC hD
    obtain ⟨T, hT⟩ := Canon.CentralAlgebraComposition.exists_composition C D
    exact ⟨⟨T, hT, h T hT⟩, h⟩
  algebra_product {A A' B B' PA PB} _ _ _ _ πA πB C D hC hD := by
    have h : ∀ E, Nonempty (Canon.CentralAlgebraProduct πA πB C D E) →
        S.one (algBack (A := brBack PA) (B := brBack PB) E) := fun E ⟨π⟩ =>
      one_product (A := brBack A) (A' := brBack A') (B := brBack B) (B' := brBack B')
        (AA := brBack PA) (BB := brBack PB) (moveProduct π) hC hD
    obtain ⟨P, box, hP⟩ := C.toPresentableLinearCategory.exists_deligneKellyProduct
      D.toPresentableLinearCategory
    obtain ⟨E, -, hE⟩ := hP.exists_centralAlgebraProduct πA πB C D
    exact ⟨⟨E, hE, h E hE⟩, h⟩
  bimodule_comp {A B} _ _ C D E _ _ _ M N hM hN := by
    have h : ∀ P, M.IsComposite N P →
        S.two (centeredBack (move (A := brBack A) (B := brBack B) P)) := fun P ⟨T, h₁, h₂, h₃⟩ =>
      S.two_composite (verticalEquiv (A := brBack A) (B := brBack B) M N P ⟨T, h₁, h₂, h₃⟩) hM hN
    obtain ⟨P, hP⟩ := M.exists_isComposite N
    exact ⟨⟨P, hP, h P hP⟩, h⟩
  bimodule_hcomp {A₁ A₂ A₃} _ _ _ C₁ D₁ C₂ D₂ X Y γ γ' _ _ _ _ M N hM hN := by
    have h : ∀ Z, Nonempty (Canon.HorizontalComposition γ γ' M N Z) →
        S.two (centeredBack (move (A := brBack A₁) (B := brBack A₃) Z)) := fun Z ⟨t⟩ =>
      two_horizontal (horizontalMove (A₁ := brBack A₁) (A₂ := brBack A₂) (A₃ := brBack A₃) t) hM hN
    obtain ⟨Z, hZ⟩ := Canon.CenteredBimodule.exists_horizontalComposition γ γ' M N
    exact ⟨⟨Z, hZ, h Z hZ⟩, h⟩
  bimodule_product {A A' B B' PA PB} _ _ _ _ πA πB C C₁ D D₁ E E₁ π π₁ _ _ _ _ M N hM hN := by
    have h : ∀ Z, Nonempty (Canon.CenteredBimoduleProduct π π₁ M N Z) →
        S.two (centeredBack (move (A := brBack PA) (B := brBack PB) Z)) := fun Z ⟨b⟩ =>
      two_product (bimoduleProductMove (A := brBack A) (A' := brBack A') (B := brBack B)
        (B' := brBack B') (AA := brBack PA) (BB := brBack PB) b) hM hN
    obtain ⟨P, box, hP⟩ :=
      M.toPresentableLinearCategory.exists_deligneKellyProduct N.toPresentableLinearCategory
    obtain ⟨Z, -, hZ⟩ := hP.exists_centeredBimoduleProduct π π₁ M N
    exact ⟨⟨Z, hZ, h Z hZ⟩, h⟩
  functor_comp _ _ C D _ _ M N L _ _ _ F G hF hG := by
    have := F.preservesColimits
    have := G.preservesColimits
    exact ⟨⟨F.functor.comp G.functor, inferInstanceAs
      (PreservesColimitsOfSize.{u, u} (F.functor.toFunctor ⋙ G.functor.toFunctor)),
      F.centered_left.comp G.centered_left, F.centered_right.comp G.centered_right⟩, rfl,
      S.three_comp hF hG⟩
  functor_vcomp {A B} _ _ C D E _ _ _ M M' N N' P P' T T' hT hTl hTr hT' hTl' hTr' _ _ _ _ F G hF
      hG := by
    have h : ∀ H, Canon.IsVerticallyInduced T T' F G H →
        S.three (homBack (moveHom (A := brBack A) (B := brBack B) H)) := fun H φ =>
      three_vertical (A := brBack A) (B := brBack B) ⟨T, hT, hTl, hTr⟩ ⟨T', hT', hTl', hTr'⟩ φ hF hG
    obtain ⟨H, hH⟩ := Canon.exists_isVerticallyInduced T T' hT hTl hTr hT'.isCocontinuousBilinear
      hTl' hTr' F G
    exact ⟨⟨H, hH, h H hH⟩, h⟩
  functor_hcomp {A₁ A₂ A₃} _ _ _ C₁ D₁ C₂ D₂ X Y γ γ' _ _ _ _ M M' N N' Z Z' t t' _ _ _ _ F G hF
      hG := by
    have h : ∀ H, Canon.IsHorizontallyInduced t t' F G H →
        S.three (homBack (moveHom (A := brBack A₁) (B := brBack A₃) H)) := fun H φ =>
      three_horizontal (isHorizontallyInduced_move (A₁ := brBack A₁) (A₂ := brBack A₂)
        (A₃ := brBack A₃) φ) hF hG
    obtain ⟨H, hH⟩ := Canon.exists_isHorizontallyInduced t t' F G
    exact ⟨⟨H, hH, h H hH⟩, h⟩
  functor_product {A A' B B' PA PB} _ _ _ _ πA πB C C₁ D D₁ E E₁ π π₁ _ _ _ _ M M' N N' Z Z' b b'
      _ _ _ _ F G hF hG := by
    have h : ∀ H, Canon.IsProductFunctor b b' F G H →
        S.three (homBack (moveHom (A := brBack PA) (B := brBack PB) H)) := fun H φ =>
      three_product
        (b := bimoduleProductMove (A := brBack A) (A' := brBack A') (B := brBack B)
          (B' := brBack B') (AA := brBack PA) (BB := brBack PB) b)
        (b' := bimoduleProductMove (A := brBack A) (A' := brBack A') (B := brBack B)
          (B' := brBack B') (AA := brBack PA) (BB := brBack PB) b')
        (φ.map fun φ => ⟨φ.iso, φ.naturality, φ.leftAction, φ.rightAction⟩) hF hG
    obtain ⟨H, hH⟩ := Canon.exists_isProductFunctor b b' F G
    exact ⟨⟨H, hH, h H hH⟩, h⟩

/-- **The sub-4-category of the proofs of an official one**: the cells whose translations belong to
it. -/
noncomputable def moritaSubcategory : Canon.BraidedMoritaSubcategory k where
  toBraidedMoritaCells := moritaCells S
  isClosed := isClosed_moritaCells S

end Published2.Links.BraidedMorita
