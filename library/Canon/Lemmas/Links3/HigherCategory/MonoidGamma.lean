import Canon.HigherCat.GammaComplete
import Canon.Lemmas.FurtherTheory.GammaClassifyingSegal
import Canon.Lemmas.HigherCat.GammaMonoid
import Canon.Lemmas.Links3.HigherCategory.CategoryNerve
import Canon.Lemmas.Links3.HigherCategory.NerveProduct

/-!
# The Γ-diagram of a commutative monoid

The powers of a commutative monoid are the values of a functor from Segal's category to
quasicategories, whose classifying diagrams form a symmetric monoidal complete Segal space.  For the
integers modulo two its two maps from the pairs to the elements are different, and there are more
pairs than elements.

## Main results

* `Published3.isSymmetricMonoidalComplete_gammaSet`
* `Published3.exists_gammaDiagram_segal_ne`
-/

open CategoryTheory Simplicial Opposite Limits InfinityCat HigherCat

namespace Published3

/-- Maps that together are a bijection to a product of sets are together an equivalence of discrete
categories. -/
theorem isEquivalence_pi'_discrete {ι A : Type} {H : ι → Type} (f : ∀ i, A → H i)
    (hf : Function.Bijective fun x i => f i x) :
    (Functor.pi' fun i => Discrete.functor fun x => Discrete.mk (f i x)).IsEquivalence where
  faithful := ⟨fun _ => Subsingleton.elim _ _⟩
  full := ⟨fun {x y} g => ⟨Discrete.eqToHom (hf.1 (funext fun i => Discrete.eq_of_hom (g i))),
    funext fun _ => Subsingleton.elim _ _⟩⟩
  essSurj := ⟨fun z => by
    obtain ⟨x, hx⟩ := hf.2 fun i => (z i).as
    exact ⟨⟨x⟩, ⟨Pi.isoMk fun i => eqToIso (Discrete.ext (congrFun hx i))⟩⟩⟩

/-- A Segal morphism sends a tuple of elements of a commutative monoid to one of its entries. -/
theorem gammaSet_map_segalMorphism (M : Type) [AddCommMonoid M] (m : ℕ) (β : Fin m) (a : Fin m → M)
    (j : Fin 1) :
    (gammaSet.obj (AddCommMonCat.of M)).map (SegalGamma.segalMorphism m β) a j = a β :=
  congrFun (gammaConst_map_segalMorphism (M := M) (n := 0) m β a (op (zeroIndex 0)) (op ⦋0⦌)) j

/-- **The Γ-diagram of a commutative monoid.** The classifying diagrams of the powers of a
commutative monoid, as discrete categories, form a symmetric monoidal complete Segal space. -/
theorem isSymmetricMonoidalComplete_gammaSet (M : Type) [AddCommMonoid M] :
    IsSymmetricMonoidalComplete ((gammaSet.obj (AddCommMonCat.of M) ⋙ typeToCat ⋙ nerveFunctor ⋙
      Functor.const _) ⋙ (Functor.whiskeringRight _ _ _).obj classifyingSegalSpace ⋙
        Functor.uncurry ⋙ (Functor.whiskeringLeft _ _ _).obj
          ((Functor.pi' fun j : Fin 0 ↦ Pi.eval (fun _ ↦ SimplexCategory) j.succ).op.prod'
            (Functor.pi' fun _ : Fin 1 ↦ Pi.eval (fun _ ↦ SimplexCategory) 0).op)) := by
  let G := gammaSet.obj (AddCommMonCat.of M)
  have hG := gammaSet_map_segalMorphism M
  have hc (m : SegalGamma) := (isCompleteNFoldSegal_classifyingSegalSpace_nerve
    (Discrete (G.obj m))).of_iso (NatIso.ofComponents (fun k => Iso.refl _) fun f => by
      simp : _ ≅ ((G ⋙ typeToCat ⋙ nerveFunctor ⋙ Functor.const _) ⋙
        (Functor.whiskeringRight _ _ _).obj classifyingSegalSpace ⋙
        Functor.uncurry ⋙ (Functor.whiskeringLeft _ _ _).obj
          ((Functor.pi' fun j : Fin 0 ↦ Pi.eval (fun _ ↦ SimplexCategory) j.succ).op.prod'
            (Functor.pi' fun _ : Fin 1 ↦ Pi.eval (fun _ ↦ SimplexCategory) 0).op)).obj m)
  refine ⟨⟨fun m => (hc m).1, fun m k => ?_⟩, hc⟩
  refine FurtherTheory.isWeakEquivalence_piLift_classifyingSegalSpace _
    (isEquivalence_lift_nerveMap _ (isEquivalence_pi'_discrete
      (fun β => G.map (SegalGamma.segalMorphism m β)) ⟨fun a b h => ?_, fun a => ?_⟩))
    (op fun _ => k.unop 0)
  · funext β
    exact (hG m β a 0).symm.trans ((congrFun (congrFun h β) 0).trans (hG m β b 0))
  · exact ⟨fun β => a β 0, funext fun β => funext fun j =>
      (hG m β _ j).trans (congrArg (a β) (Subsingleton.elim 0 j))⟩

/-- **The Γ-diagram of the integers modulo two.** There is a functor from Segal's category to
quasicategories whose classifying diagrams form a symmetric monoidal complete Segal space, whose two
maps from the value at `⟨2⟩` to the value at `⟨1⟩` that Segal morphisms induce are different, and
whose values at `⟨2⟩` and at `⟨1⟩` are different. -/
theorem exists_gammaDiagram_segal_ne :
    ∃ D : SegalGamma ⥤ (Fin 0 → SimplexCategory)ᵒᵖ ⥤ SSet.{0},
      (∀ k l, SSet.Quasicategory ((D.obj k).obj l)) ∧
      IsSymmetricMonoidalComplete (D ⋙ (Functor.whiskeringRight _ _ _).obj classifyingSegalSpace ⋙
        Functor.uncurry ⋙ (Functor.whiskeringLeft _ _ _).obj
          ((Functor.pi' fun j : Fin 0 ↦ Pi.eval (fun _ ↦ SimplexCategory) j.succ).op.prod'
            (Functor.pi' fun _ : Fin 1 ↦ Pi.eval (fun _ ↦ SimplexCategory) 0).op)) ∧
      D.map (SegalGamma.segalMorphism 2 0) ≠ D.map (SegalGamma.segalMorphism 2 1) ∧
      (D.obj (2 : ℕ)).obj (op (zeroIndex 0)) ≠ (D.obj (1 : ℕ)).obj (op (zeroIndex 0)) := by
  let G := gammaSet.obj (AddCommMonCat.of (ZMod 2))
  have hG := gammaSet_map_segalMorphism (ZMod 2) 2
  refine ⟨G ⋙ typeToCat ⋙ nerveFunctor ⋙ Functor.const _, fun k l => ?_,
    isSymmetricMonoidalComplete_gammaSet _, fun h => ?_, fun h => ?_⟩
  · exact inferInstanceAs (SSet.Quasicategory (nerve (Discrete (G.obj k))))
  · have h' := congrArg (fun φ => nerveEquiv (((φ.app (op (zeroIndex 0))).app (op ⦋0⦌))
      (nerveEquiv.symm (Discrete.mk (![0, 1] : Fin 2 → ZMod 2))))) h
    have h₀ := (hG 0 ![0, 1] 0).symm.trans
      ((congrFun (congrArg Discrete.as h') 0).trans (hG 1 ![0, 1] 0))
    exact absurd h₀ (by decide)
  · have e (k : ℕ) : Nat.card ((nerve (Discrete (Fin k → ZMod 2))) _⦋0⦌) = 2 ^ k :=
      (Nat.card_congr (nerveEquiv.trans discreteEquiv)).trans (by simp)
    exact absurd ((e 2).symm.trans ((congrArg (fun X : SSet.{0} => Nat.card (X _⦋0⦌)) h).trans
      (e 1))) (by decide)

end Published3
