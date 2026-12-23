import Canon.Lemmas.FurtherTheory.PrLAlgebra.Segal
import Canon.Lemmas.FurtherTheory.PrLModules.Classes
import Canon.Lemmas.InfinityCat.CoherentVertices
import Canon.Lemmas.InfinityCat.SymmetricMonoidalOfValues

/-!
# Families of presentable infinity-categories and their members

An edge out of a family of presentable infinity-categories that is coCartesian over the projection
to one point gives the projection to a member, up to an equivalence.  So such edges exhibit the
family as the product of its members.

## Main results

* `InfinityCat.PrLTensor.exists_isEquivalence_functor`
* `InfinityCat.PrLTensor.isEquivalence_pi_functor_of_rho`
-/

universe w u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory SimplicialCategory Simplicial
  Opposite SSet Limits

open FurtherTheory FurtherTheory.PrLAlgebra

noncomputable section

namespace InfinityCat.PrLTensor

open PresentableFamily

/-- A vertex over `{*, 1, …, n}` is a family of `n` presentable infinity-categories. -/
theorem exists_eq_object {x : PrLTensor.{w, u} _⦋0⦌} {n : ℕ}
    (hx : proj.{w, u}.app _ x = NFin.pt n) :
    ∃ C : Fin n → PresentableObj.{w, u}, x = object C := by
  obtain ⟨⟨m, C⟩, rfl⟩ := CoherentNerve.exists_eq_vertexOf x
  obtain rfl : m = n := congrArg (fun z : NFin.{u + 1} _⦋0⦌ => (nerveEquiv z).card) hx
  exact ⟨C, rfl⟩

/-- An edge that is coCartesian over a projection gives the projection to a member followed by an
equivalence. -/
theorem exists_isEquivalence_functor {n : ℕ} (C : Fin n → PresentableObj.{w, u}) (i : Fin n)
    {y : PrLTensor.{w, u} _⦋0⦌} (e : Edge (object C) y)
    (he : IsCoCartesianEdge proj.{w, u} e.edge)
    (hp : proj.{w, u}.app _ e.edge = (NFin.rho.{u + 1} n i).edge) :
    ∃ E : (C i).carrier ⟶ (CatInfty.obj (opValue.app _ y)).obj, IsEquivalence E ∧
      AreNaturallyEquivalent (CatInfty.functor (e.map opValue)).hom
        (piSSetProj (X := fun l => (C l).carrier) i ≫ E) := by
  have : ∀ X Y : PresentableFamily.subcategory.{w, u}.Obj, KanComplex (sHom X Y) := fun X Y =>
    MeetAlgebra.kanComplex_fullSubcomplex (K := sHom (toCatFamily X) (toCatFamily Y)) _
  have : PrLTensor.{w, u}.Quasicategory := inferInstanceAs
    (SSet.Quasicategory (SimplicialNerve PresentableFamily.subcategory.{w, u}.Obj))
  let s : PrLTensor.{w, u} _⦋1⦌ := (CoherentNerve.ofNerve _).app (op ⦋1⦌)
    (ComposableArrows.mk₁ (memberHom C i))
  let e₀ : Edge (object C) (PrLTensor.{w, u}.δ 0 s) := Edge.mk s (δ_one_homEdge _) rfl
  have hs : proj.app (op ⦋1⦌) s = (NFin.rho.{u + 1} n i).edge :=
    (proj_homEdge _).trans (ComposableArrows.ext₁ rfl rfl
      ((Category.comp_id _).symm.trans (Category.id_comp _).symm))
  obtain ⟨_, r, -, hr, hiso⟩ := IsCoCartesianEdge.exists_comparison (p := proj.{w, u})
    (e := e₀) (isCoCartesianEdge_memberHom C i) (e₁ := e) he (hs.trans hp.symm)
  obtain ⟨c⟩ := (TwoCells.nonempty_compStruct_iff e₀ r _).2 hr
  have hr' : IsInvertibleEdge (r.map opValue) :=
    ((isInvertibleEdge_iff_edge r).2 ((SSet.isInvertibleEdge_iff_isIso_homMk r).2 hiso)).map _
  let δ : (C i).carrier ⟶ piSSet (fun _ : Fin 1 => (C i).carrier) := piSSetLift fun _ => 𝟙 _
  have : IsIso δ := ⟨piSSetProj (0 : Fin 1), piSSetLift_proj _ _, piSSet_hom_ext fun k => by
    obtain rfl : k = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    rfl⟩
  have hm : (CatInfty.functor (e₀.map opValue)).hom =
      piSSetProj (X := fun l => (C l).carrier) i ≫ δ := by
    refine (mapOf_homEdge (memberHom C i)).trans (piSSet_hom_ext fun k => ?_)
    refine (piSSetLift_proj _ k).trans ?_
    exact (congrArg (_ ≫ ·) (CatFamily.operation_homMk (X := toCatFamily ⟨n, C⟩)
      (Y := toCatFamily ⟨1, fun _ => C i⟩) (keep i) _ k)).trans rfl
  refine ⟨δ ≫ (CatInfty.functor (r.map opValue)).hom,
    (isEquivalence_of_isIso δ).comp (CatTransfer.isEquivalence_functor hr'), ?_⟩
  have key := (congrArg (· ≫ (CatInfty.functor (r.map opValue)).hom) hm).trans
    (Category.assoc _ _ _)
  exact key ▸ CatTransfer.areNaturallyEquivalent_functor_compStruct (c.map opValue)

/-- **The Segal condition.**  If the edges `e i` out of `x` are coCartesian over the projections
to the points, they exhibit the product of the family `x` as the product of their ends. -/
theorem isEquivalence_pi_functor_of_rho {ι : Type} [Fintype ι] {m : ℕ} (c : ι ≃ Fin m)
    {x : PrLTensor.{w, u} _⦋0⦌} (hx : proj.{w, u}.app _ x = NFin.pt m)
    {y : ι → PrLTensor.{w, u} _⦋0⦌} (e : ∀ i, Edge x (y i))
    (he : ∀ i, IsCoCartesianEdge proj.{w, u} (e i).edge)
    (hp : ∀ i, proj.{w, u}.app _ (e i).edge = (NFin.rho.{u + 1} m (c i)).edge) :
    IsEquivalence (Pi.lift fun i => (CatInfty.functor ((e i).map opValue)).hom) := by
  obtain ⟨C, rfl⟩ := exists_eq_object hx
  choose E hE hF using fun i => exists_isEquivalence_functor C (c i) (e i) (he i) (hp i)
  let X : Fin m → SSet.{u} := fun l => (C l).carrier
  let p : ∀ i, piSSet X ⟶ X (c i) := fun i => piSSetProj (c i)
  have : Quasicategory (piSSet X) := inferInstance
  have : IsIso (Pi.lift p) := isIso_pi_lift_of_bijective _ _
    (fun d x y h => funext fun j => by
      obtain ⟨i, rfl⟩ := c.surjective j
      exact h i)
    (fun d z => ⟨Equiv.piCongrLeft (fun l => (X l).obj d) c z, fun i =>
      Equiv.piCongrLeft_apply_apply (fun l => (X l).obj d) c z i⟩)
  have h : Pi.lift p ≫ (Pi.lift fun i => Pi.π (fun i => X (c i)) i ≫ E i) =
      Pi.lift fun i => p i ≫ E i := Pi.hom_ext _ _ fun i => by
    rw [Category.assoc, Pi.lift_π, Pi.lift_π]
    exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ E i) (Pi.lift_π p i))
  have : ∀ i, Quasicategory (CatInfty.obj (opValue.app _ (y i))).obj :=
    fun i => (CatInfty.obj _).property
  exact ((h ▸ (isEquivalence_of_isIso (Pi.lift p)).comp
    (isEquivalence_pi_map E hE))).of_areNaturallyEquivalent
      (AreNaturallyEquivalent.pi_lift hF).symm

end InfinityCat.PrLTensor
