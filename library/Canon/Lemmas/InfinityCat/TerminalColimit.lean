import Canon.Lemmas.FoundationalLemmas.SiftedComplete.CofinalRestriction
import Canon.Lemmas.InfinityCat.CofinalAdjoint
import Canon.Lemmas.InfinityCat.EdgeColimit
import Canon.Lemmas.InfinityCat.Stable.SquareDuality

/-!
# Diagrams with a terminal index

The inclusion of a terminal object is the nerve of a right adjoint, hence cofinal, so a diagram
indexed by a category with a terminal object has its value there as colimit.

See more: Lurie, *Higher topos theory*, Proposition 4.1.1.8.

## Main results

* `InfinityCat.isColimitCocone_nerveHomotopy_of_isTerminal`
* `InfinityCat.isColimitCocone_precomp_of_adjunction_of_isTerminal`
-/

universe v u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat

/-- A constant cocone on a terminal simplicial set is a colimit cocone. -/
theorem isColimitCocone_const_of_isTerminal {K X : SSet.{u}} [SSet.Quasicategory X]
    (hK : IsTerminal K) (x : X _⦋0⦌) :
    IsColimitCocone (SSet.const x : K ⊗ Δ[1] ⟶ X) x := by
  have h := (isColimitCocone_whiskerRight_iff (hK.uniqueUpToIso stdSimplex.isTerminalObj₀)
    (SSet.const x : (Δ[0] : SSet.{u}) ⊗ Δ[1] ⟶ X) x (comp_const _ _)).2
    (isColimitCocone_const_stdSimplex_zero x)
  rwa [comp_const] at h

section Nerve

variable {I J : Type (max u v)} [Category.{v} I] [Category.{v} J]

/-- The nerve of a category with one object and one morphism is terminal. -/
noncomputable def isTerminalNerve [Unique I] [∀ a b : I, Subsingleton (a ⟶ b)]
    [∀ a b : I, Nonempty (a ⟶ b)] : IsTerminal (nerve I) :=
  IsTerminal.ofUniqueHom
    (fun S => SSet.const (nerveEquiv.symm (default : I)))
    (fun S f => by
      refine SSet.hom_ext fun n => ConcreteCategory.hom_ext _ _ fun s => ?_
      exact CategoryTheory.Functor.ext (fun _ => Subsingleton.elim (α := I) _ _)
        (fun _ _ _ => Subsingleton.elim _ _))

/-- Every natural transformation from the identity of a category to the constant functor at a
terminal object gives, followed by a diagram in a quasicategory, a colimit cocone with the value
at the terminal object as vertex. -/
theorem isColimitCocone_nerveHomotopy_of_isTerminal {X : SSet.{max u v}} [SSet.Quasicategory X]
    {t : J} (ht : IsTerminal t) (α : 𝟭 J ⟶ (Functor.const J).obj t) (D : nerve J ⟶ X) :
    IsColimitCocone (nerveHomotopy α ≫ D) (D.app _ (nerveEquiv.symm t)) := by
  let P := InducedCategory J (fun _ : PUnit.{max u v + 1} => t)
  let G : P ⥤ J := inducedFunctor _
  have hsub : ∀ a b : P, Subsingleton (a ⟶ b) := fun a b =>
    ⟨fun f g => G.map_injective (ht.hom_ext _ _)⟩
  have hne : ∀ a b : P, Nonempty (a ⟶ b) := fun a b => ⟨InducedCategory.homMk (𝟙 t)⟩
  let pt : P := (PUnit.unit : PUnit.{max u v + 1})
  let : Unique P := ⟨⟨pt⟩, fun _ => Subsingleton.elim (α := PUnit.{max u v + 1}) _ _⟩
  let L : J ⥤ P := (Functor.const J).obj pt
  let adj : L ⊣ G := Adjunction.mkOfHomEquiv
    { homEquiv := fun a b =>
        { toFun := fun _ => ht.from a
          invFun := fun _ => Classical.choice (hne _ _)
          left_inv := fun _ => Subsingleton.elim _ _
          right_inv := fun _ => ht.hom_ext _ _ }
      homEquiv_naturality_left_symm := fun _ _ => Subsingleton.elim _ _
      homEquiv_naturality_right := fun _ _ => ht.hom_ext _ _ }
  have hk : ι₁ ≫ nerveHomotopy α ≫ D = SSet.const (D.app _ (nerveEquiv.symm t)) := by
    rw [← Category.assoc, ι₁_nerveHomotopy, nerveMap_const]
    exact SSet.const_comp _ _
  refine (FoundationalLemmas.isColimitCocone_whiskerRight_iff_of_isCofinal
    (isCofinal_nerveMap_of_adjunction adj) hk).1 ?_
  have hα : nerveHomotopy (Functor.whiskerLeft G α) =
      fst _ _ ≫ nerveMap ((Functor.const P).obj t) := by
    have key : ∀ {F F' : P ⥤ J} (β : F ⟶ F') (hF : F = (Functor.const P).obj t)
        (_ : F' = (Functor.const P).obj t),
        nerveHomotopy β = fst _ _ ≫ nerveMap ((Functor.const P).obj t) := by
      intro F F' β hF hF'
      subst hF hF'
      rw [← nerveHomotopy_id, show β = 𝟙 _ from NatTrans.ext (funext fun a => ht.hom_ext _ _)]
    exact key _ (CategoryTheory.Functor.ext (fun _ => rfl) fun _ _ _ => ht.hom_ext _ _)
      (CategoryTheory.Functor.ext (fun _ => rfl) fun _ _ _ => ht.hom_ext _ _)
  have e : nerveMap G ▷ Δ[1] ≫ nerveHomotopy α ≫ D =
      SSet.const (D.app _ (nerveEquiv.symm t)) := by
    rw [← Category.assoc, whiskerRight_nerveMap_comp_nerveHomotopy, hα, nerveMap_const]
    exact (congrArg (· ≫ D) (SSet.comp_const _ _)).trans (SSet.const_comp _ _)
  rw [e]
  exact isColimitCocone_const_of_isTerminal isTerminalNerve _

/-- If `Φ` has a left adjoint and its target has a terminal object `t`, the value of a diagram
at `t` is the colimit of its restriction along `Φ`. -/
theorem isColimitCocone_precomp_of_adjunction_of_isTerminal {X : SSet.{max u v}}
    [SSet.Quasicategory X] {Φ : I ⥤ J} {L : J ⥤ I} (adj : L ⊣ Φ) {t : J} (ht : IsTerminal t)
    (α : 𝟭 J ⟶ (Functor.const J).obj t) (D : nerve J ⟶ X) :
    IsColimitCocone (nerveMap Φ ▷ Δ[1] ≫ nerveHomotopy α ≫ D)
      (D.app _ (nerveEquiv.symm t)) := by
  have hk : ι₁ ≫ nerveHomotopy α ≫ D = SSet.const (D.app _ (nerveEquiv.symm t)) := by
    rw [← Category.assoc, ι₁_nerveHomotopy, nerveMap_const]
    exact SSet.const_comp _ _
  exact (FoundationalLemmas.isColimitCocone_whiskerRight_iff_of_isCofinal
    (isCofinal_nerveMap_of_adjunction adj) hk).2
    (isColimitCocone_nerveHomotopy_of_isTerminal ht α D)

end Nerve

end InfinityCat
