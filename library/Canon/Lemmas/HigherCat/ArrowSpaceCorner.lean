/-
The spaces of arrows of a simplicial space, from a homotopy pullback square.
-/
import Canon.HigherCat.ArrowSpace
import Canon.Lemmas.HigherCat.Contractible
import Canon.Lemmas.HigherCat.HomotopyPullbackCorner
import Canon.Lemmas.HigherCat.MonoWeakEquivalence

/-!
# The spaces of arrows of a simplicial space

Let `B` be a simplicial space, and let `Y` be a weakly equivalent one whose levels are Kan
complexes.  The space of arrows of `Y` between two objects of `B` is the corner of any homotopy
pullback square over the ends of the arrows and the two objects.

## Main results

* `HigherCat.NUpleSimplicialSpace.exists_isWeakEquivalence_homSpace`
-/

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory

noncomputable section

namespace HigherCat.NUpleSimplicialSpace

variable {B Y : NUpleSimplicialSpace.{u} 1}

/-- An end of the arrows of a simplicial space. -/
abbrev arrowEnd (B : NUpleSimplicialSpace.{u} 1) (i : Fin 2) :
    B.obj (op fun _ => ⦋1⦌) ⟶ B.obj (op fun _ => ⦋0⦌) :=
  B.map (X := op fun _ => ⦋1⦌) (Y := op fun _ => ⦋0⦌)
    (Quiver.Hom.op fun _ => SimplexCategory.const ⦋0⦌ ⦋1⦌ i)

/-- The two ways to see a simplex as a multi-index with one entry. -/
def consHom (k : Fin 0 → SimplexCategory) :
    Prod.sectL SimplexCategory k ⋙ consFunctor 0 ⟶ Functor.pi' fun _ => 𝟭 _ :=
  eqToHom (Functor.pi_ext _ _ fun i => by
    obtain rfl := Fin.fin_one_eq_zero i
    rfl)

instance (k : Fin 0 → SimplexCategory) : IsIso (consHom k) := by
  unfold consHom
  infer_instance

/-- A level of `B` in the corresponding level of `Y`. -/
def toCurry (j : B ⟶ Y) (k : Fin 0 → SimplexCategory) (m : SimplexCategory) :
    B.obj (op fun _ => m) ⟶ (Y.curry.obj (op m)).obj (op k) :=
  B.map ((consHom k).app m).op ≫ j.app (op ((consFunctor 0).obj (m, k)))

theorem isWeakEquivalence_toCurry {j : B ⟶ Y} (hj : ∀ K, IsWeakEquivalence (j.app K))
    (k : Fin 0 → SimplexCategory) (m : SimplexCategory) : IsWeakEquivalence (toCurry j k m) :=
  (isWeakEquivalence_of_isIso (B.map ((consHom k).app m).op)).comp (hj _)

theorem arrowEnd_toCurry (j : B ⟶ Y) (k : Fin 0 → SimplexCategory) (i : Fin 2) :
    B.arrowEnd i ≫ toCurry j k ⦋0⦌ =
      toCurry j k ⦋1⦌ ≫ (Y.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op).app (op k) := by
  have key : ∀ {K K' L L' : Fin 1 → SimplexCategory} (f : K ⟶ L) (g : K' ⟶ L') (a : K ⟶ K')
      (b : L ⟶ L'), a ≫ g = f ≫ b →
        B.map b.op ≫ B.map f.op ≫ j.app (op K) = (B.map g.op ≫ j.app (op K')) ≫ Y.map a.op :=
    fun f g a b h => by
      rw [← B.map_comp_assoc, ← op_comp, ← h, op_comp, B.map_comp, Category.assoc, Category.assoc,
        j.naturality]
  exact key ((consHom k).app ⦋0⦌) ((consHom k).app ⦋1⦌)
    ((Prod.sectL SimplexCategory k ⋙ consFunctor 0).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ i))
    (fun _ => SimplexCategory.const ⦋0⦌ ⦋1⦌ i) ((consHom k).naturality _)

theorem const_toCurry (j : B ⟶ Y) (k : Fin 0 → SimplexCategory) (x : B.Obj) :
    SSet.const x ≫ toCurry j k ⦋0⦌ =
      (Y.objPoint ((j.app (op (zeroIndex 1))).app (op ⦋0⦌) x)).app (op k) := by
  have h : (consHom k).app ⦋0⦌ = toZero _ := hom_zeroIndex_ext _ _
  have h' := ConcreteCategory.congr_hom (NatTrans.congr_app
    (j.naturality (toZero ((consFunctor 0).obj (⦋0⦌, k))).op) (op ⦋0⦌)) x
  refine (SSet.const_comp _ _).trans (congrArg SSet.const (Eq.trans ?_ h'))
  exact congrArg (fun f => (B.map (X := op (zeroIndex 1)) f.op ≫ j.app _).app (op ⦋0⦌) x) h

/-- **The space of arrows is the corner of a homotopy pullback square.** -/
theorem exists_isWeakEquivalence_homSpace {j : B ⟶ Y} (hj : ∀ K, IsWeakEquivalence (j.app K))
    [∀ K, SSet.KanComplex (Y.obj K)] (x y : B.Obj) {W X' Y' Z' : SSet.{u}} {a : W ⟶ X'}
    {b : W ⟶ Y'} {f : X' ⟶ Z'} {g : Y' ⟶ Z'} (h : IsHomotopyPullback a b f g)
    {α : B.obj (op fun _ => ⦋1⦌) ⟶ X'} {β : Δ[0] ⟶ Y'}
    {γ : B.obj (op fun _ => ⦋0⦌) ⊗ B.obj (op fun _ => ⦋0⦌) ⟶ Z'} (hα : IsWeakEquivalence α)
    (hβ : IsWeakEquivalence β) (hγ : IsWeakEquivalence γ)
    (hf : lift (B.arrowEnd 0) (B.arrowEnd 1) ≫ γ = α ≫ f)
    (hg : lift (SSet.const x) (SSet.const y) ≫ γ = β ≫ g) (k : (Fin 0 → SimplexCategory)ᵒᵖ) :
    ∃ φ : W ⟶ (Y.homSpace ((j.app _).app _ x) ((j.app _).app _ y)).obj k, IsWeakEquivalence φ := by
  have h₁ : SSet.KanComplex ((Y.curry _⦋1⦌).obj k) := inferInstanceAs (SSet.KanComplex (Y.obj _))
  have h₀ : SSet.KanComplex ((Y.curry _⦋0⦌).obj k) := inferInstanceAs (SSet.KanComplex (Y.obj _))
  have h₂ : SSet.KanComplex ((Y.curry _⦋0⦌ ⊗ Y.curry _⦋0⦌).obj k) := kanComplex_tensor _ _
  have h₃ : SSet.KanComplex (((Functor.const (Fin 0 → SimplexCategory)ᵒᵖ).obj Δ[0]).obj k) :=
    kanComplex_stdSimplex_zero
  have hu := isWeakEquivalence_toCurry hj k.unop
  refine h.exists_isWeakEquivalence (α₁ := toCurry j k.unop ⦋1⦌) (β₁ := 𝟙 _)
    (γ₁ := toCurry j k.unop ⦋0⦌ ⊗ₘ toCurry j k.unop ⦋0⦌) hα hβ hγ hf hg (hu _)
    (isWeakEquivalence_id _) ?_ ?_ ?_
  · rw [tensorHom_def]
    exact ((hu _).tensor_right _).comp ((hu _).tensor_left _)
  · exact (lift_map _ _ _ _).trans ((congrArg₂ lift (arrowEnd_toCurry j k.unop 0)
      (arrowEnd_toCurry j k.unop 1)).trans (comp_lift _ _ _).symm)
  · exact (lift_map _ _ _ _).trans ((congrArg₂ lift (const_toCurry j k.unop x)
      (const_toCurry j k.unop y)).trans (Category.id_comp _).symm)

end HigherCat.NUpleSimplicialSpace
