import Canon.HigherCat.GammaComplete
import Canon.Lemmas.HigherCat.HoPullbackPi
import Canon.Lemmas.HigherCat.TensorComplete
import Canon.Lemmas.HigherCat.ToConstGamma
import Canon.Lemmas.FurtherProofs.RelativeLoops.Basic

/-!
# The arrows between two families of objects form a complete fold Segal space

## Main results

* `FurtherProofs.RelativeLoops.isCompleteNFoldSegal_hoPullbackFunctor`: a levelwise homotopy
  fibre product of complete fold Segal spaces is complete.
* `FurtherProofs.RelativeLoops.isCompleteNFoldSegal_arrowsOver`: the arrows between two families
  of objects form a complete fold Segal space.
* `FurtherProofs.RelativeLoops.isSymmetricMonoidalComplete_arrowsGamma`: the relative loops of a
  symmetric monoidal complete fold Segal space are symmetric monoidal.
-/

universe u

open CategoryTheory Simplicial Opposite Limits MonoidalCategory CartesianMonoidalCategory

namespace FurtherProofs.RelativeLoops

open HigherCat NUpleSimplicialSpace WittPowers

variable {n : ℕ}

/-- A levelwise homotopy fibre product of complete fold Segal spaces is complete. -/
theorem isCompleteNFoldSegal_hoPullbackFunctor {F G H : NUpleSimplicialSpace.{u} n} (f : F ⟶ H)
    (g : G ⟶ H) (hF : IsCompleteNFoldSegal F) (hH : IsCompleteNFoldSegal H)
    (hG : IsCompleteNFoldSegal G) : IsCompleteNFoldSegal (hoPullbackFunctor f g) := by
  refine ⟨isNFoldSegal_hoPullbackFunctor f g hF.1 hH.1 hG.1, fun k => ?_,
    fun i => SatisfiesCSS.hoPullbackFunctor f g (hF.2.2 i) (hH.2.2 i) (hG.2.2 i)⟩
  have := hF.2.1 k
  have := hH.2.1 k
  have := hG.2.1 k
  exact kanComplex_hoPullback _ _

/-- The arrows between two families of objects of a complete fold Segal space form a complete fold
Segal space. -/
theorem isCompleteNFoldSegal_arrowsOver {X : NUpleSimplicialSpace.{u} (n + 1)}
    (hX : IsCompleteNFoldSegal X) {S : SSet.{u}} [SSet.KanComplex S]
    (σ τ : S ⟶ X.obj (op (zeroIndex (n + 1)))) : IsCompleteNFoldSegal (arrowsOver σ τ) := by
  have h (a : SimplexCategory) : IsCompleteNFoldSegal (X.curry.obj (op a)) :=
    ⟨hX.1.curry_obj a, fun _ => hX.2.1 _, fun i => (hX.2.2 i.succ).curry_obj a⟩
  exact isCompleteNFoldSegal_hoPullbackFunctor _ _ (h ⦋1⦌) ((h ⦋0⦌).tensor (h ⦋0⦌))
    (isCompleteNFoldSegal_const_of_kanComplex n S)

/-- The arrows between two families of objects of a symmetric monoidal complete fold Segal space
form a symmetric monoidal complete fold Segal space, if the sources of the families form a special
`Γ`-space. -/
theorem isSymmetricMonoidalComplete_arrowsGamma {D : SegalGamma ⥤ NUpleSimplicialSpace.{0} (n + 1)}
    {Q : SegalGamma ⥤ SSet.{0}} (hD : IsSymmetricMonoidalComplete D)
    (kQ : ∀ m, SSet.KanComplex (Q.obj m))
    (hQ : ∀ m : ℕ, IsWeakEquivalence
      (Pi.lift fun β : Fin m => Q.map (SegalGamma.segalMorphism m β)))
    (σ τ : Q ⟶ coreGamma D) : IsSymmetricMonoidalComplete (arrowsGamma σ τ) := by
  have hc (m : SegalGamma) : IsCompleteNFoldSegal ((arrowsGamma σ τ).obj m) :=
    isCompleteNFoldSegal_arrowsOver (X := D.obj m) (hD.2 m) (σ.app m) (τ.app m)
  refine ⟨⟨fun m => (hc m).1, fun m K => ?_⟩, hc⟩
  have k (m : SegalGamma) (M : (Fin (n + 1) → SimplexCategory)ᵒᵖ) :
      SSet.KanComplex ((D.obj m).obj M) := (hD.2 m).2.1 M.unop
  have k₁ (m : SegalGamma) : SSet.KanComplex (((D.obj m).curry _⦋1⦌).obj K) := k m _
  have k₀ (m : SegalGamma) : SSet.KanComplex (((D.obj m).curry _⦋0⦌).obj K) := k m _
  have k₂ (m : SegalGamma) :
      SSet.KanComplex (((D.obj m).curry _⦋0⦌ ⊗ (D.obj m).curry _⦋0⦌).obj K) :=
    kanComplex_tensor (((D.obj m).curry _⦋0⦌).obj K) (((D.obj m).curry _⦋0⦌).obj K)
  have k₃ (m : SegalGamma) : SSet.KanComplex
      (((Functor.const (Fin n → SimplexCategory)ᵒᵖ).obj (Q.obj m)).obj K) := kQ m
  let f (i : Fin m) := D.map (SegalGamma.segalMorphism m i)
  have e₁ (i : Fin m) : lift ((D.obj m).curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
        ((D.obj m).curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op) ≫
        ((curryMap (f i)).app (op ⦋0⦌) ⊗ₘ (curryMap (f i)).app (op ⦋0⦌)) =
      (curryMap (f i)).app (op ⦋1⦌) ≫
        lift ((D.obj (1 : ℕ)).curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
          ((D.obj (1 : ℕ)).curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op) := by
    ext : 1 <;> simp
  have e₂ (i : Fin m) : lift (family (X := D.obj m) (σ.app m)) (family (X := D.obj m) (τ.app m)) ≫
        ((curryMap (f i)).app (op ⦋0⦌) ⊗ₘ (curryMap (f i)).app (op ⦋0⦌)) =
      (Functor.const _).map (Q.map (SegalGamma.segalMorphism m i)) ≫
        lift (family (X := D.obj (1 : ℕ)) (σ.app (1 : ℕ)))
          (family (X := D.obj (1 : ℕ)) (τ.app (1 : ℕ))) := by
    ext : 1
    · simp [family_comp_curryMap (f i) _ (σ.naturality (SegalGamma.segalMorphism m i)).symm]
    · simp [family_comp_curryMap (f i) _ (τ.naturality (SegalGamma.segalMorphism m i)).symm]
  exact isWeakEquivalence_pi_lift_hoPullback_map _ _ _
    (fun i => congrArg (fun t => t.app K) (e₁ i)) (fun i => congrArg (fun t => t.app K) (e₂ i))
    (hD.1.2 m (op ((consFunctor n).obj (⦋1⦌, K.unop)))) (hQ m)
    (isWeakEquivalence_pi_lift_tensorHom _ _ (hD.1.2 m (op ((consFunctor n).obj (⦋0⦌, K.unop))))
      (hD.1.2 m (op ((consFunctor n).obj (⦋0⦌, K.unop)))))

end FurtherProofs.RelativeLoops
