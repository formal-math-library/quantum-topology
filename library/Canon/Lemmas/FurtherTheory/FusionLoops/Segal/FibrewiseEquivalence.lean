import Canon.Lemmas.HigherCat.PathArrow

/-!
# Fibrewise weak homotopy equivalences of Kan fibrations

* `objZero_objMap`: the map of simplicial spaces of levels `X_{m, 0, …, 0}` induced by a map `f`
  carries the point of an object to the point of its image.
* `exists_lift_homotopy`: Covering homotopies.
-/

namespace FurtherTheory.FusionLoops

open FurtherTheory.FusionLoops
open HigherCat

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory

namespace HigherCat

open NUpleSimplicialSpace

variable {n : ℕ}

/-- Every point of the space of objects of the simplicial space of levels `X_{m, 0, …, 0}` is an
object of `X`. -/
theorem objZero_surjective (X : NUpleSimplicialSpace.{u} (n + 1)) :
    Function.Surjective X.objZero := by
  let g : zeroIndex (n + 1) ⟶ (consFunctor n).obj (⦋0⦌, zeroIndex n) :=
    fun i => Fin.cases (𝟙 _) (fun _ => 𝟙 _) i
  have hg : toZero ((consFunctor n).obj (⦋0⦌, zeroIndex n)) ≫ g = 𝟙 _ :=
    funext (Fin.cases (Subsingleton.elim (α := ⦋0⦌ ⟶ ⦋0⦌) _ _)
      fun _ => Subsingleton.elim (α := ⦋0⦌ ⟶ ⦋0⦌) _ _)
  intro a
  refine ⟨(X.map g.op).app (op ⦋0⦌) a, ?_⟩
  have h : X.map g.op ≫ X.map (toZero ((consFunctor n).obj (⦋0⦌, zeroIndex n))).op = 𝟙 _ := by
    rw [← X.map_comp, ← op_comp, hg, op_id, X.map_id]
  exact congrArg (fun φ => φ.app (op ⦋0⦌) a) h

/-- The map of simplicial spaces of levels `X_{m, 0, …, 0}` induced by a map `f` carries the
point of an object to the point of its image. -/
theorem objZero_objMap {X Y : NUpleSimplicialSpace.{u} (n + 1)} (f : X ⟶ Y) (x : X.Obj) :
    Y.objZero (objMap f x) =
      ((Functor.whiskerRight (curryMap f) ((evaluation _ _).obj (op (zeroIndex n)))).app
        (op ⦋0⦌)).app (op ⦋0⦌) (X.objZero x) :=
  (congrArg (fun t => t.app (op ⦋0⦌) x)
    (f.naturality (toZero ((consFunctor n).obj (⦋0⦌, zeroIndex n))).op)).symm

end HigherCat

end FurtherTheory.FusionLoops

namespace FurtherTheory.FusionLoops

open FurtherTheory.FusionLoops
open _root_.HigherCat

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Limits Opposite
  HomotopicalAlgebra SSet.modelCategoryQuillen

namespace HigherCat

variable {X Y E E' B D : SSet.{u}}

/-- Covering homotopies relative to a simplicial subset: a homotopy in the base of a Kan
fibration, a lift of it on a simplicial subset and a lift of one end extend to a lift of the
homotopy. -/
theorem exists_lift_cylinder {p : E ⟶ B} [Fibration p] (S : D.Subcomplex) (i : Fin 2) (ℓ : D ⟶ E)
    (hS : (S : SSet.{u}) ⊗ Δ[1] ⟶ E) (hD : D ⊗ Δ[1] ⟶ B)
    (e : S.ι ≫ ℓ = lift (𝟙 _) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm i)) ≫ hS)
    (eℓ : ℓ ≫ p = lift (𝟙 D) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm i)) ≫ hD)
    (eS : hS ≫ p = S.ι ▷ Δ[1] ≫ hD) :
    ∃ G : D ⊗ Δ[1] ⟶ E, G ≫ p = hD ∧
      lift (𝟙 D) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm i)) ≫ G = ℓ ∧
      S.ι ▷ Δ[1] ≫ G = hS := by
  obtain ⟨c, hc⟩ := exists_comp_hornOne_ι_eq_const D i
  let sq₁₂ := Functor.PushoutObjObj.ofHasPushout (curriedTensor SSet.{u}) S.ι (Λ[1, i].ι)
  have hlp : HasLiftingProperty sq₁₂.ι p :=
    SSet.anodyneExtensions_pushoutObjObjι sq₁₂ (SSet.anodyneExtensions.horn_ι i) _
      ((HomotopicalAlgebra.fibration_iff _).1 inferInstance)
  let top : sq₁₂.pt ⟶ E := sq₁₂.isPushout.desc (fst D _ ≫ ℓ) hS (by
    change S.ι ▷ _ ≫ fst D _ ≫ ℓ = (S : SSet.{u}) ◁ Λ[1, i].ι ≫ hS
    rw [← fst_comp_lift_id_const_eq_whiskerLeft_hornOne_ι, Category.assoc, ← e,
      whiskerRight_fst_assoc])
  have hinl : sq₁₂.inl ≫ top = fst D _ ≫ ℓ := sq₁₂.isPushout.inl_desc _ _ _
  have hinr : sq₁₂.inr ≫ top = hS := sq₁₂.isPushout.inr_desc _ _ _
  have comm : CommSq top sq₁₂.ι p hD := by
    refine ⟨sq₁₂.hom_ext ?_ ?_⟩
    · rw [reassoc_of% hinl, eℓ, sq₁₂.inl_ι_assoc]
      change _ = D ◁ Λ[1, i].ι ≫ _
      rw [← fst_comp_lift_id_const_eq_whiskerLeft_hornOne_ι, Category.assoc]
    · rw [reassoc_of% hinr, eS, sq₁₂.inr_ι_assoc]
      rfl
  have hl : sq₁₂.ι ≫ comm.lift = top := comm.fac_left
  refine ⟨comm.lift, comm.fac_right, ?_, ?_⟩
  · have h : lift (𝟙 D) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm i)) =
        lift (𝟙 D) c ≫ sq₁₂.inl ≫ sq₁₂.ι := by
      rw [sq₁₂.inl_ι]
      change _ = _ ≫ D ◁ Λ[1, i].ι
      ext : 1
      · simp
      · rw [lift_snd, Category.assoc, whiskerLeft_snd, lift_snd_assoc, hc]
    rw [h, Category.assoc, Category.assoc, hl, hinl, lift_fst_assoc, Category.id_comp]
  · have h : S.ι ▷ Δ[1] = sq₁₂.inr ≫ sq₁₂.ι := by
      rw [sq₁₂.inr_ι]
      rfl
    rw [h, Category.assoc, hl, hinr]

/-- Covering homotopies: a homotopy in the base of a Kan fibration lifts from a lift of one of its
ends. -/
theorem exists_lift_homotopy (p : E ⟶ B) [Fibration p] (i : Fin 2) (ℓ : D ⟶ E)
    (hD : D ⊗ Δ[1] ⟶ B)
    (eℓ : ℓ ≫ p = lift (𝟙 D) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm i)) ≫ hD) :
    ∃ G : D ⊗ Δ[1] ⟶ E, G ≫ p = hD ∧
      lift (𝟙 D) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm i)) ≫ G = ℓ := by
  let h0 : ((⊥ : D.Subcomplex) : SSet.{u}) ⊗ Δ[1] ⟶ E :=
    { app := fun n => ↾fun x => x.1.2.elim
      naturality := fun _ _ _ => by ext x; exact x.1.2.elim }
  obtain ⟨G, hG, hGi, -⟩ := exists_lift_cylinder (p := p) (⊥ : D.Subcomplex) i ℓ h0 hD
    (SSet.Subcomplex.isInitialBot.hom_ext _ _) eℓ (by ext n x; exact x.1.2.elim)
  exact ⟨G, hG, hGi⟩

end HigherCat

end FurtherTheory.FusionLoops
