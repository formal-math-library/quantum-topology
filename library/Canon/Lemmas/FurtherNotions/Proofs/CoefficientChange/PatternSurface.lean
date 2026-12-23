/-
A change of coefficients on the surface of a gluing pattern.
-/
import Canon.Lemmas.FurtherNotions.Proofs.CoefficientChange.FreeModules
import Canon.Lemmas.FurtherNotions.Proofs.CoefficientChange.InducedFunctor

/-!
# A change of coefficients on the surface of a gluing pattern

The factorisation homology of the surface of a gluing pattern is the category of modules over the
algebra of the pattern, and the value of a disc is the free module on its label.  Let `H : A ⥤ B` be
a braided functor which respects the twists, and let `Φ` be the functor that it induces, from the
modules over the algebra `a` of the pattern in `A` to those over the algebra `b` of the pattern in
`B`.  It gives a map of algebras `H a ⟶ b`.  A disc which goes round a handle multiplies the free
modules by the entries of that handle, so the map takes these entries to each other.

## Main definitions

* `FurtherNotions.CoefficientChange.freeIso`: `Φ` takes free modules to free modules.
* `FurtherNotions.CoefficientChange.patternMap`: the map of algebras.

## Main results

* `FurtherNotions.CoefficientChange.freeIso_eq`: the disc does not matter.
* `FurtherNotions.CoefficientChange.map_mul_patternMap`: the values of the map.
-/

open CategoryTheory Limits MonoidalCategory Canon GluingPattern
open Functor.OplaxMonoidal (δ)
open scoped MonObj

noncomputable section

namespace FurtherNotions.CoefficientChange

universe w v u

section OneDisc

variable {A : Type u} [Category.{v} A] [MonoidalCategory A] [BraidedCategory A] [BalancedBraided A]
  {a : Mon A} {n : ℕ} {P : GluingPattern n} {J : Fin n → (freeModule a ≅ freeModule a)}

variable (P) in
/-- A motion of one disc to another which crosses no handle. -/
def discMotion (e₁ e₂ : DiscEmbeddings P.orientation 1) :
    (FundamentalGroupoid.mk e₁ : FundamentalGroupoid (DiscEmbeddings P.orientation 1)) ⟶ ⟨e₂⟩ :=
  (FundamentalGroupoid.map (P.shadow 1)).preimage
    (show FundamentalGroupoid.mk (P.shadow 1 e₁) ⟶ FundamentalGroupoid.mk (P.shadow 1 e₂) from
      P.canonicalHom _ (Subsingleton.elim _ 1) ≫ inv (P.canonicalHom _ (Subsingleton.elim _ 1)))

/-- The motion preserves the label. -/
theorem map_discMotion (hJ : P.JumpsExchange J) (e₁ e₂ : DiscEmbeddings P.orientation 1) :
    (P.patternDiscValue hJ 1).map (discMotion P e₁ e₂) ≫ (oneDiscValueIso hJ e₂).hom =
      (oneDiscValueIso hJ e₁).hom := by
  have hc (c : P.PointFamily 1) : ∀ {ν} (h : P.order c = ν),
      ∃ q, (patternValue J hJ 1).map (P.canonicalHom c h) = eqToHom q := by
    rintro _ rfl
    exact ⟨_, patternValue_map_canonicalPath hJ c⟩
  obtain ⟨q₁, h₁⟩ := hc (P.shadow 1 e₁) (Subsingleton.elim _ 1)
  obtain ⟨q₂, h₂⟩ := hc (P.shadow 1 e₂) (Subsingleton.elim _ 1)
  have hG : ∀ {C D : Type _} [Category C] [Category D] (G : C ⥤ D) {X Y Z : C}
      (f : X ⟶ Z) (f' : Y ⟶ Z) [IsIso f'] {p : G.obj X = G.obj Z} {p' : G.obj Y = G.obj Z},
      G.map f = eqToHom p → G.map f' = eqToHom p' →
        G.map (f ≫ inv f') = eqToHom (p.trans p'.symm) := by
    intro C D _ _ G X Y Z f f' _ p p' h h'
    rw [← cancel_mono (G.map f'), ← G.map_comp, Category.assoc, IsIso.inv_hom_id, Category.comp_id,
      h, h', eqToHom_trans]
  have key : ∀ {D : Type _} [Category D] {X Y Z W : D} {m : X ⟶ Y} {p : X = Y} {p₁ : X = Z}
      {p₂ : Y = Z} (r : Z ⟶ W), m = eqToHom p → m ≫ eqToHom p₂ ≫ r = eqToHom p₁ ≫ r := by
    rintro D _ X _ _ W m rfl rfl _ r rfl
    simp
  exact key (p₁ := congrArg (ListedMove.value a) (keyList_fin_one _))
    (p₂ := congrArg (ListedMove.value a) (keyList_fin_one _)) _ ((congrArg (patternValue J hJ 1).map
    ((FundamentalGroupoid.map (P.shadow 1)).map_preimage _)).trans
      (@hG _ _ _ _ (patternValue J hJ 1) _ _ _ _ _ (IsIso.of_groupoid _) _ _ h₁ h₂))

/-- Readings of the values at two families of one disc which a motion preserves, at one label. -/
theorem map_comp_oneDiscIso {k : Type w} [CommRing k] [Preadditive A] [Linear k A] {E : Type*}
    [Category.{v} E] [Preadditive E] [Linear k E] {σ : DiscCocone k A E P.orientation}
    {e₁ e₂ : DiscEmbeddings P.orientation 1} {T : A ⥤ E}
    (q : (FundamentalGroupoid.mk e₁ : FundamentalGroupoid (DiscEmbeddings P.orientation 1)) ⟶ ⟨e₂⟩)
    {ψ : (σ.value 1).obj ⟨e₁⟩ ≅ Pi.eval (fun _ : Fin 1 => A) 0 ⋙ T}
    {ψ' : (σ.value 1).obj ⟨e₂⟩ ≅ Pi.eval (fun _ : Fin 1 => A) 0 ⋙ T}
    (h : (σ.value 1).map q ≫ ψ'.hom = ψ.hom) (x : A) :
    ((σ.value 1).map q).app ((DiscTuple.update (fun _ => 𝟙_ A) (0 : Fin 1)).obj x) ≫
      (DiscCocone.oneDiscIso ψ').hom.app x = (DiscCocone.oneDiscIso ψ).hom.app x :=
  (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (congr_app h _))

omit [BalancedBraided A] in
/-- The loop of the first of two discs round a handle, where its label has a dual. -/
theorem freeJumpLoop_jumpIso [IsLocallyFinitelyPresentable.{v} A] {F : Canon.CoendAlgebra A}
    (g : F.toMon ⟶ a) (hd : ∀ x : A, IsFinitelyPresentable.{v} x → Nonempty (HasLeftDual x))
    (V x y : A) [ExactPairing V x] :
    freeJumpLoop a (fun x => freeModuleValue a ((CoendAlgebra.jumpIso g hd).hom.app x)) x y =
      freeModuleExtend a (tensorRightHomEquiv x V x a.X (F.ιPair V x ≫ g.hom) ▷ y ≫
        (α_ a.X x y).hom) := by
  refine (Monad.Algebra.Hom.ext (freeDesc_f _) :
    _ = freeModuleExtend a (freeModuleValue a ((CoendAlgebra.jumpIso g hd).hom.app x) ▷ y ≫
      (α_ a.X x y).hom)).trans ?_
  rw [CoendAlgebra.jumpIso_app _ hd V, CoendAlgebra.freeJump, freeModuleValue_extend,
    tensorRightHomEquiv_naturality]
  rfl

end OneDisc

open CoendAlgebra

variable {A : Type u} [Category.{v} A] [MonoidalCategory A] [BraidedCategory A] [BalancedBraided A]
  {B : Type u} [Category.{v} B] [MonoidalCategory B] [BraidedCategory B] [BalancedBraided B]
  {k : Type w} [CommRing k] [Preadditive A] [Linear k A] [MonoidalPreadditive A]
  [MonoidalLinear k A] [IsLocallyFinitelyPresentable.{v} A] [IsLocallyPresentable.{v} A]
  [∀ X : A, PreservesColimitsOfSize.{v, v} (tensorLeft X)]
  [Preadditive B] [Linear k B] [MonoidalPreadditive B]
  [MonoidalLinear k B] [IsLocallyFinitelyPresentable.{v} B] [IsLocallyPresentable.{v} B]
  [∀ X : B, PreservesColimitsOfSize.{v, v} (tensorLeft X)]
  {H : A ⥤ B} [H.Braided] [H.Additive] [H.Linear k] [PreservesColimitsOfSize.{v, v} H]
  (hH : ∀ a : A, H.map (BalancedBraided.twist a).hom = (BalancedBraided.twist (H.obj a)).hom)
  {n : ℕ} {P : GluingPattern n} {a : Mon A} {b : Mon B}
  {F : Canon.CoendAlgebra A} {e : Fin n → (F.toMon ⟶ a)}
  {hd : ∀ x : A, IsFinitelyPresentable.{v} x → Nonempty (HasLeftDual x)}
  {ha : IsPatternAlgebra P F a e} {F' : Canon.CoendAlgebra B} {e' : Fin n → (F'.toMon ⟶ b)}
  {hd' : ∀ x : B, IsFinitelyPresentable.{v} x → Nonempty (HasLeftDual x)}
  {hb : IsPatternAlgebra P F' b e'} {Φ : modPresentable a k ⟶ modPresentable b k}
  (ω : ((jumpCocone k hd ha).postcompFunctor (modPresentable b k)).obj Φ ⟶
    restrict hH (jumpCocone k hd' hb))

/-- The induced functor takes the free module on a label to the free module on its image, as the
value of a disc. -/
def freeIso (e₁ : DiscEmbeddings P.orientation 1) : freeModule a ⋙ Φ.functor ≅ H ⋙ freeModule b :=
  discIso hH ω (jumpCoconeOneDiscIso k hd ha e₁)
    (restrictOneDisc hH (oneDiscValueIso (jumpsExchange_jumpIso hd' hb.exchange) e₁))

/-- All discs give the same comparison of the free modules. -/
theorem freeIso_eq (e₁ e₂ : DiscEmbeddings P.orientation 1) : freeIso hH ω e₁ = freeIso hH ω e₂ :=
  discIso_eq hH ω _ _ (discMotion P e₁ e₂)
    (map_comp_oneDiscIso _ (map_discMotion (jumpsExchange_jumpIso hd ha.exchange) e₁ e₂))
    (map_comp_oneDiscIso (σ := restrict hH (jumpCocone k hd' hb)) _
      (congrArg (Functor.whiskerLeft _)
        (map_discMotion (jumpsExchange_jumpIso hd' hb.exchange) e₁ e₂)))

/-- The induced functor takes the jump of a label round a handle to the jump of its image round the
same handle. -/
theorem map_jump (i : Fin n) (V x y : A) [ExactPairing V x] :
    letI := H.mapExactPairing V x
    Φ.functor.map (freeModuleExtend a (tensorRightHomEquiv x V x a.X
        (F.ιPair V x ≫ (e i).hom) ▷ y ≫ (α_ a.X x y).hom)) ≫
        (freeIso hH ω P.frontDisc).hom.app (x ⊗ y) =
      (freeIso hH ω P.frontDisc).hom.app (x ⊗ y) ≫ (freeModule b).map (δ H x y) ≫
        freeModuleExtend b (tensorRightHomEquiv (H.obj x) (H.obj V) (H.obj x) b.X
          (F'.ιPair (H.obj V) (H.obj x) ≫ (e' i).hom) ▷ H.obj y ≫
            (α_ b.X (H.obj x) (H.obj y)).hom) ≫
          (freeModule b).map (Functor.LaxMonoidal.μ H x y) := by
  let _ := H.mapExactPairing V x
  rw [← freeJumpLoop_jumpIso (e i) hd, ← freeJumpLoop_jumpIso (e' i) hd']
  exact map_loop hH ω _ _ (P.discFrontLoop i) x y (loopMap_jumpCocone k hd ha i x y)
    (loopMap_restrict hH _ (P.discFrontLoop i) x y
      (discFrontLoop_freeJumpLoop (jumpsExchange_jumpIso hd' hb.exchange) _ i _))

/-- **The map of the algebras of a gluing pattern that a change of coefficients induces**, from the
induced functor on the values of a disc. -/
def patternMap (e₁ : DiscEmbeddings P.orientation 1) : H.obj a.X ⟶ b.X :=
  inducedMap (freeIso hH ω e₁)

/-- The map takes the unit to the unit. -/
theorem one_patternMap (e₁ : DiscEmbeddings P.orientation 1) :
    Functor.LaxMonoidal.ε H ≫ H.map η[a.X] ≫ patternMap hH ω e₁ = η[b.X] :=
  one_inducedMap _

/-- **The map of the algebras of a gluing pattern** takes the product of an entry of a handle and `q`
to the product of the same entry of the same handle and the image of `q`. -/
theorem map_mul_patternMap (e₁ : DiscEmbeddings P.orientation 1) (i : Fin n) (V x : A)
    [ExactPairing V x] {y : A} (q : y ⟶ a.X) :
    letI := H.mapExactPairing V x
    H.map ((α_ x V y).inv ≫ (F.ιPair V x ≫ (e i).hom ⊗ₘ q) ≫ μ[a.X]) ≫ patternMap hH ω e₁ =
      δ H x (V ⊗ y) ≫ H.obj x ◁ δ H V y ≫ (α_ (H.obj x) (H.obj V) (H.obj y)).inv ≫
        (F'.ιPair (H.obj V) (H.obj x) ≫ (e' i).hom ⊗ₘ H.map q ≫ patternMap hH ω e₁) ≫ μ[b.X] := by
  rw [patternMap, freeIso_eq hH ω e₁ P.frontDisc]
  exact map_mul_inducedMap _ (map_jump hH ω i V x (V ⊗ y)) q

end FurtherNotions.CoefficientChange

end
