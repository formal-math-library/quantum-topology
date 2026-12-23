import Canon.CobordismLurie.AnyUniverse.Proofs.Reflect.Gamma
import Canon.Lemmas.Links3.Proofs.HigherCat.Gamma
import Canon.Lemmas.Links3.Proofs.HigherCat.NFold
import Canon.Lemmas.Links3.Proofs.InfinityCat.ClassifyingDiagram
import Canon.Other.Proofs.HigherCategory.Quasicategory.HigherMonoidal
import Canon.Published3.HigherCategory.Monoidal

/-!
# Symmetric monoidal higher categories presented by quasicategories

Some proofs present a symmetric monoidal `(∞, m + 1)`-category by one diagram of quasicategories on
`Γ × (Δ^op)^m`. The official structure has a functor from Segal's category `Γ` to such diagrams on
`(Δ^op)^m`. The two structures are the same, with the same underlying category, tensor product and
units.

## Main results

* `Published3.Links.MonoidalHigherCategory.equiv`: the symmetric monoidal higher categories agree.
* `Published3.Links.MonoidalHigherCategory.underlying_equiv`, `tensor_equiv`, `unit_equiv`: so do
  their underlying categories, tensor products and units.
-/

universe u

open CategoryTheory Opposite Simplicial Limits HigherCat HigherCat.Bridge

noncomputable section

namespace Published3.Links.MonoidalHigherCategory

variable {m n : ℕ}

/-! ### The complete Segal spaces -/

/-- The two notions of a symmetric monoidal complete n-fold Segal space agree. -/
theorem isSymmetricMonoidalComplete_iff (A : Canon.GammaSpace.{u} n) :
    A.IsSymmetricMonoidalCompleteNFoldSegalSpace ↔ IsSymmetricMonoidalComplete (ofGammaSpace A) :=
  ⟨isSymmetricMonoidalComplete_ofGammaSpace, fun h =>
    ⟨(Gamma.isSymmetricMonoidal_iff A).2 ⟨h.1, fun m K => (h.2 m).2.1 K.unop⟩,
      fun m => (NFoldSegal.isCompleteNFoldSegalSpace_iff _).2 (h.2 m)⟩⟩

/-- Renaming the directions keeps symmetric monoidal complete n-fold Segal spaces. -/
theorem isSymmetricMonoidalComplete_comp_castIndex {a b : ℕ} (h : a = b)
    (A : SegalGamma ⥤ NUpleSimplicialSpace.{u} a) :
    IsSymmetricMonoidalComplete (A ⋙ castIndex h) ↔ IsSymmetricMonoidalComplete A := by
  subst h
  exact Iff.rfl

/-- The diagrams on `Γ × (Δ^op)^m` are the functors from Segal's category to diagrams on
`(Δ^op)^m`. -/
def diagramEquiv : (Canon.SegalGamma × (Canon.MultiSimplex m)ᵒᵖ ⥤ SSet.{u}) ≃
    (SegalGamma ⥤ (Fin m → SimplexCategory)ᵒᵖ ⥤ SSet.{u}) where
  toFun D := toCanonGamma ⋙ Functor.curry.obj D
  invFun E := Functor.uncurry.obj (fromCanonGamma ⋙ E)
  left_inv D := by
    beta_reduce
    rw [← Functor.assoc, Gamma.segalGamma_agreement.2.1, Functor.id_comp,
      Functor.uncurry_obj_curry_obj]
  right_inv E := by
    beta_reduce
    rw [Functor.curry_obj_uncurry_obj, ← Functor.assoc, Gamma.segalGamma_agreement.1,
      Functor.id_comp]

variable (D : Canon.SegalGamma × (Canon.MultiSimplex m)ᵒᵖ ⥤ SSet.{u})

/-- The classifying diagrams of the values of `D`, the index of `D` being read off `m + 1` indices
by the functor `J`, and the index of the classifying diagrams being the first one. -/
def classifyingAlong (J : (Fin (m + 1) → SimplexCategory) ⥤ (Fin m → SimplexCategory)) :
    SegalGamma ⥤ NUpleSimplicialSpace.{u} (m + 1) :=
  toCanonGamma ⋙ Functor.curry.obj
    (Functor.prod'
        (Functor.prod' (CategoryTheory.Prod.fst _ _) (CategoryTheory.Prod.snd _ _ ⋙ J.op))
      (CategoryTheory.Prod.snd _ _ ⋙
        (Functor.pi' fun _ : Fin 1 => Pi.eval (fun _ => SimplexCategory) 0).op) ⋙
      Functor.uncurry.obj (D ⋙ Canon.classifyingDiagramFunctor))

/-- The classifying diagrams agree, up to the names of the directions. -/
def classifyingGammaIso (hD : ∀ p, SSet.Quasicategory (D.obj p)) :
    ofGammaSpace (Canon.classifyingGamma D) ⋙ castIndex (Nat.add_comm 1 m) ≅
      diagramEquiv D ⋙ classifyingSpaces m :=
  (NatIso.ofComponents (fun _ => NatIso.ofComponents (fun _ => Iso.refl _) fun _ => rfl) fun _ =>
      rfl : _ ≅ classifyingAlong D
        (Functor.pi' fun j => Pi.eval _ (Fin.cast (Nat.add_comm 1 m) (Fin.natAdd 1 j)))) ≪≫
    eqToIso (congrArg (fun a : Fin m → Fin (m + 1) => classifyingAlong D
      (Functor.pi' fun j => Pi.eval _ (a j))) (show (fun j => Fin.cast (Nat.add_comm 1 m)
        (Fin.natAdd 1 j)) = Fin.succ from funext fun j => Fin.ext (Nat.add_comm 1 j))) ≪≫
    NatIso.ofComponents (fun k => NatIso.ofComponents (fun K =>
      (HigherBord.classifyingDiagramIso (D.obj (⟨k⟩, op fun j => K.unop j.succ))).app
        (op fun _ => K.unop 0)) fun _ => rfl) fun {_ l} _ => NatTrans.ext (funext fun K =>
          congrArg (· ≫ _) ((congrArg (_ ≫ ·)
            ((Canon.classifyingDiagramFunctor.obj (D.obj (⟨l⟩, op fun j => K.unop j.succ))).map_id
              (op fun _ => K.unop 0))).trans (Category.comp_id _)))

/-- The classifying diagrams of a diagram of quasicategories form a symmetric monoidal complete
Segal space of the one kind exactly when they form one of the other kind. -/
theorem isSymmetricMonoidalComplete_classifyingGamma_iff
    (hD : ∀ p, SSet.Quasicategory (D.obj p)) :
    (Canon.classifyingGamma D).IsSymmetricMonoidalCompleteNFoldSegalSpace ↔
      IsSymmetricMonoidalComplete (diagramEquiv D ⋙ classifyingSpaces m) := by
  rw [isSymmetricMonoidalComplete_iff,
    ← isSymmetricMonoidalComplete_comp_castIndex (Nat.add_comm 1 m)]
  exact ⟨CobordismLurie.AnyUniverse.isSymmetricMonoidalComplete_of_iso (classifyingGammaIso D hD),
    CobordismLurie.AnyUniverse.isSymmetricMonoidalComplete_of_iso (classifyingGammaIso D hD).symm⟩

/-! ### The symmetric monoidal higher categories -/

/-- **Symmetric monoidal higher categories.** The two structures are the same: their diagrams of
quasicategories correspond, and the two conditions agree. -/
def equiv :
    Canon.SymmetricMonoidalHigherCategory.{u} m ≃ Published3.MonoidalHigherCategory.{u} m where
  toFun C := ⟨diagramEquiv C.diagram, fun k l => C.isQuasicategory (⟨k⟩, l),
    (isSymmetricMonoidalComplete_classifyingGamma_iff _ C.isQuasicategory).1 C.isSymmetricMonoidal⟩
  invFun C :=
    have h : ∀ p, SSet.Quasicategory ((diagramEquiv.symm C.diagram).obj p) :=
      fun p => C.quasicategory p.1.card p.2
    ⟨diagramEquiv.symm C.diagram, h, (isSymmetricMonoidalComplete_classifyingGamma_iff _ h).2
      (by rw [Equiv.apply_symm_apply]; exact C.isSymmetricMonoidalComplete)⟩
  left_inv C := by
    rcases C with ⟨D, h, h'⟩
    simp
  right_inv C := by
    rcases C with ⟨D, h, h'⟩
    simp

variable (C : Canon.SymmetricMonoidalHigherCategory.{u} m)

/-- **Underlying categories.** The two structures have the same underlying `(∞, 1)`-category. -/
theorem underlying_equiv : (equiv C).underlying = C.underlying :=
  rfl

/-- **Tensor products.** The tensor product of the underlying category is the second leg of the
official tensor product at the multi-index `(0, …, 0)`. -/
theorem tensor_equiv :
    ((equiv C).tensor.map WalkingSpan.Hom.snd).app (op (zeroIndex m)) = C.tensor :=
  congrArg (fun f : Canon.SegalGamma.mk 2 ⟶ Canon.SegalGamma.mk 1 =>
    C.diagram.map ((f, 𝟙 _) : (Canon.SegalGamma.mk 2, op (Canon.MultiSimplex.zero m)) ⟶
      (Canon.SegalGamma.mk 1, op (Canon.MultiSimplex.zero m))))
    (Canon.SegalGamma.hom_ext fun _ => rfl)

/-- **Units.** The unit at every index is the official unit. -/
theorem unit_equiv (e : (equiv C).UnitPoint) (k : SegalGamma)
    (l : (Fin m → SimplexCategory)ᵒᵖ) :
    (C.unitPointing e).app (⟨k⟩, l) = SSet.const ((equiv C).unit e k l) := by
  have h : Canon.SymmetricMonoidalHigherCategory.fromInitial (⟨k⟩, l) =
      ((𝟙 _, (toZero l.unop).op) : (Canon.SegalGamma.mk 0, op (zeroIndex m)) ⟶ (⟨0⟩, l)) ≫
        (toCanonGamma.map (SegalGamma.unitHom k), 𝟙 l) :=
    Prod.ext (Canon.SegalGamma.hom_ext fun i => i.elim0) (Category.comp_id _).symm
  exact congrArg SSet.const ((congrArg (fun f => (C.diagram.map f).app (op ⦋0⦌) e) h).trans
    (ConcreteCategory.congr_hom (congr_app (C.diagram.map_comp _ _) (op ⦋0⦌)) e))

end Published3.Links.MonoidalHigherCategory
