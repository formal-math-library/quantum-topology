import Canon.Lemmas.InfinityCat.CommutativeModules.ModuleFamily
import Canon.Lemmas.InfinityCat.InitialExtension
import Canon.Lemmas.InfinityCat.NervePrism
import Canon.Lemmas.InfinityCat.RelativeCylinderLift
import Canon.Lemmas.InfinityCat.TrivialAlgebraMap

/-!
# Algebras in the modules over a trivial algebra

A commutative algebra is trivial if it carries all maps of pointed finite sets to coCartesian edges.
Every commutative algebra is the underlying algebra of one in the modules over a trivial algebra: at
a semi-inert map it has its value at the source, pushed along the map (compare Lurie, *Higher
algebra*, Proposition 3.4.2.1).

## Main results

* `InfinityCat.commutativeModulesOver.exists_algebra_of_isTrivial`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat

variable {C : SSet.{u}} {q : C ⟶ NFin.{u}}

namespace commutativeModulesOver

/-- The null maps of pointed sets. -/
abbrev NullArrow : Type u :=
  ObjectProperty.FullSubcategory fun a : FinPtd.SemiInertArrow.{u} => FinPtd.IsNull a.obj.hom

/-- The semi-inert maps, as a transformation from their sources to their targets. -/
abbrev arrowHom : (ObjectProperty.ι _ ⋙ Arrow.leftFunc : FinPtd.SemiInertArrow.{u} ⥤ FinPtd.{u}) ⟶
    ObjectProperty.ι _ ⋙ Arrow.rightFunc :=
  Functor.whiskerLeft _ Arrow.leftToRight

/-- The first half of a null map. -/
def toZero : (ObjectProperty.ι _ ⋙ ObjectProperty.ι _ ⋙ Arrow.leftFunc : NullArrow.{u} ⥤ _) ⟶
    (Functor.const _).obj (FinPtd.of 0) where
  app _ := fun _ => none
  naturality _ _ _ := funext fun _ => Option.bind_fun_none _

/-- The second half of a null map. -/
def fromZero : (Functor.const NullArrow.{u}).obj (FinPtd.of 0) ⟶
    ObjectProperty.ι _ ⋙ ObjectProperty.ι _ ⋙ Arrow.rightFunc where
  app _ := fun i : Fin 0 => i.elim0
  naturality _ _ _ := funext fun i : Fin 0 => i.elim0

/-- The two halves make up the null maps. -/
theorem toZero_comp_fromZero :
    toZero ≫ fromZero = Functor.whiskerLeft (ObjectProperty.ι _) arrowHom.{u} :=
  NatTrans.ext (funext fun a => funext fun i => (a.property i).symm)

variable {A : (operadAlgebras (𝟙 NFin.{u}) q : SSet.{u}) _⦋0⦌} [hq : IsSymmetricMonoidal q]
  (hA : ∀ g, IsCoCartesianEdge q ((algebraSection q A).app (op ⦋1⦌) g))
include hA

/-- An algebra is joined to a trivial one along the null maps. -/
theorem exists_null_homotopy {s : NFin.{u} ⟶ C} (hs : s ≫ q = 𝟙 _) :
    ∃ h : nerve NullArrow.{u} ⊗ Δ[1] ⟶ C,
      ι₀ ≫ h = nerveMap (ObjectProperty.ι _) ≫ semiInertArrows.source ≫ s ∧
      ι₁ ≫ h = nerveMap (ObjectProperty.ι _) ≫ semiInertArrows.target ≫ algebraSection q A ∧
      h ≫ q = nerveHomotopy (Functor.whiskerLeft (ObjectProperty.ι _) arrowHom) ∧
      ∀ k : (nerve NullArrow.{u}) _⦋0⦌, IsCoCartesianEdge q
        (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ h)) := by
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve FinPtd.{u}))
  have hp := hq.isCoCartesianFibration
  have := hp.1
  have ha := (isOperadMap_algebraSection q A).1
  let z : C _⦋0⦌ := (algebraSection q A).app _ (NFin.pt 0)
  have hz : q.app _ z = NFin.pt 0 := congrArg (fun φ : NFin.{u} ⟶ NFin.{u} => φ.app _ _) ha
  obtain ⟨P, -, hP₀, hP₁, hPq⟩ := IsFinalOver.exists_cylinder_lift (π := q)
    (⊥ : (nerve NullArrow.{u}).Subcomplex) (fst _ _ ≫ Subcomplex.isInitialBot.to C)
    (g₀ := nerveMap (ObjectProperty.ι _) ≫ semiInertArrows.source ≫ s) (g₁ := SSet.const z)
    (by ext _ y; exact y.2.elim) (by ext _ y; exact y.2.elim) (nerveHomotopy toZero)
    (by ext _ y; exact y.1.2.elim)
    ((congrArg (nerveMap (ObjectProperty.ι _ ⋙ ObjectProperty.ι _ ⋙ Arrow.leftFunc) ≫ ·)
      hs).trans (ι₀_nerveHomotopy toZero).symm)
    ((SSet.const_comp z q).trans ((congrArg SSet.const hz).trans
      ((nerveMap_const (FinPtd.of 0)).symm.trans (ι₁_nerveHomotopy toZero).symm)))
    fun _ _ _ => by rw [SSet.const_app_vertex]; exact hq.isFinalOver_of_app_eq_zero hz
  have hPc : ∀ k : (nerve NullArrow.{u}) _⦋0⦌, IsCoCartesianEdge q
      (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ P)) := fun k =>
    hq.isCoCartesianEdge_of_target_zero (by
      rw [δ_zero_component, hP₁, SSet.const_app_vertex, hz])
  obtain ⟨σ, hσ₂, hσ₀, hσq⟩ := exists_prism_over (q := q) P
    (nerveHomotopy fromZero ≫ algebraSection q A)
    (hP₁.trans ((SSet.const_comp (NFin.pt 0) (algebraSection q A)).symm.trans
      (congrArg (· ≫ algebraSection q A) ((ι₀_nerveHomotopy fromZero).trans
        (nerveMap_const (FinPtd.of 0))).symm)))
    (nervePrism toZero fromZero) ((δ_two_nervePrism toZero fromZero).trans hPq.symm)
    ((δ_zero_nervePrism toZero fromZero).trans (congrArg (nerveHomotopy fromZero ≫ ·) ha).symm)
  refine ⟨_ ◁ stdSimplex.δ 1 ≫ σ, ?_, ?_, ?_, fun k => ?_⟩
  · rw [← Category.assoc, ← ι₀_whiskerLeft_δ_two, Category.assoc, hσ₂, hP₀]
  · rw [← Category.assoc, ← ι₁_whiskerLeft_δ_zero, Category.assoc, hσ₀]
    exact congrArg (· ≫ algebraSection q A) (ι₁_nerveHomotopy fromZero)
  · rw [Category.assoc, hσq]
    exact (δ_one_nervePrism toZero fromZero).trans (congrArg nerveHomotopy toZero_comp_fromZero)
  · let t : C _⦋2⦌ := SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[2]) ≫ σ)
    have face : ∀ i : Fin 3, C.δ i t =
        SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ _ ◁ stdSimplex.δ i ≫ σ) := fun i => by
      rw [reassoc_of% (lift_const_comp_whiskerLeft_δ k i), stdSimplex.yonedaEquiv_δ_comp]
    have h := IsCoCartesianEdge.long_of_triangle hp.1 t
      (by rw [face, hσ₂]; exact hPc k) (by
        rw [face, hσ₀]
        exact (congrArg (IsCoCartesianEdge q) (SSet.yonedaEquiv_comp
          (lift (SSet.const k) (𝟙 Δ[1]) ≫ nerveHomotopy fromZero) (algebraSection q A))).mpr (hA _))
    rwa [face] at h

/-- **Every algebra has values in the modules over a trivial algebra.** -/
theorem exists_isModuleFamily_of_isTrivial {s : NFin.{u} ⟶ C} (hs : IsOperadMap (𝟙 _) q s) :
    ∃ G, IsModuleFamily q A G ∧ AreNaturallyEquivalentOver q s (semiInertArrows.diagonal ≫ G) := by
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve FinPtd.{u}))
  have hp := hq.isCoCartesianFibration
  have := hp.1
  obtain ⟨h, h₀, h₁, hhq, hhc⟩ := exists_null_homotopy hA hs.1
  let N : semiInertArrows.{u}.Subcomplex := semiInertArrows.null
  let r : (N : SSet.{u}) ⟶ nerve NullArrow.{u} :=
    { app := fun Δ => ↾fun x => ObjectProperty.lift _
        (x.1 : ComposableArrows FinPtd.SemiInertArrow.{u} Δ.unop.len) x.2
      naturality := fun _ _ _ => rfl }
  obtain ⟨Γ, hΓN, hΓ₀, hΓq, hΓc⟩ := exists_coCartesian_homotopy_extension (p := q) N (r ▷ Δ[1] ≫ h)
    (semiInertArrows.source ≫ s) (nerveHomotopy arrowHom)
    ((ι₀_comp_assoc r h).trans (congrArg (r ≫ ·) h₀)) (congrArg (r ▷ Δ[1] ≫ ·)
      (hhq.trans (whiskerRight_nerveMap_comp_nerveHomotopy _ arrowHom).symm))
    ((congrArg (semiInertArrows.source ≫ ·) hs.1).trans (ι₀_nerveHomotopy arrowHom).symm)
    (fun k => by
      rw [lift_whiskerRight_assoc]
      exact hhc (r.app _ k))
    fun b _ => hp.2 _ _ ((δ_one_component (nerveHomotopy arrowHom) b).trans
      (congrArg (fun φ : semiInertArrows.{u} ⟶ NFin.{u} => φ.app _ b)
        ((congrArg (semiInertArrows.source ≫ ·) hs.1).trans (ι₀_nerveHomotopy arrowHom).symm)).symm)
  refine ⟨ι₁ ≫ Γ, ⟨?_, ?_, fun e he _ => ?_⟩, ?_⟩
  · exact (congrArg (ι₁ ≫ ·) hΓq).trans (ι₁_nerveHomotopy arrowHom)
  · exact (ι₁_comp_assoc N.ι Γ).symm.trans ((congrArg (ι₁ ≫ ·) hΓN).trans
      ((ι₁_comp_assoc r h).trans (congrArg (r ≫ ·) h₁)))
  · refine isCoCartesianEdge_app_end hp.1 Γ e ?_ hΓc
    rw [hΓ₀]
    exact (hs.2 (semiInertArrows.source.app _ e) ⟨he, isCoCartesianEdge_id _⟩).2
  · have hd : (semiInertArrows.diagonal ▷ Δ[1] ≫ Γ) ≫ q = fst _ _ ≫ s ≫ q :=
      (congrArg (semiInertArrows.diagonal ▷ Δ[1] ≫ ·) hΓq).trans
        ((whiskerRight_nerveMap_comp_nerveHomotopy _ arrowHom).trans
          ((nerveHomotopy_id (𝟭 FinPtd.{u})).trans (congrArg (fst _ _ ≫ ·) hs.1).symm))
    refine areNaturallyEquivalentOver_of_transformation (semiInertArrows.diagonal ▷ Δ[1] ≫ Γ)
      ((ι₀_comp_assoc _ Γ).trans (congrArg (semiInertArrows.diagonal ≫ ·) hΓ₀)) (ι₁_comp_assoc _ Γ)
      hd fun k => ?_
    have hk := hΓc (semiInertArrows.diagonal.app _ k)
    rw [← SSet.const_comp, ← lift_whiskerRight_assoc] at hk
    obtain ⟨I⟩ := hk.invStruct_of_degenerate (app_component_eq hd k)
    exact ⟨I.inv, I.inv, ⟨I.homInvId⟩, ⟨I.invHomId⟩⟩

/-- **Every algebra comes from one in the modules over a trivial algebra.** -/
theorem exists_algebra_of_isTrivial {s : NFin.{u} ⟶ C} (hs : IsOperadMap (𝟙 _) q s) :
    ∃ t, IsOperadMap (𝟙 _) (proj q A) t ∧ AreNaturallyEquivalentOver q s
      (t ≫ (commutativeModulesOver q A).ι ≫ commutativeModules.forget q) :=
  have := hq.isCoCartesianFibration.1
  let ⟨_, hG, h⟩ := exists_isModuleFamily_of_isTrivial hA hs
  ⟨hG.algebra, hG.isOperadMap_algebra, hG.algebra_forget ▸ h⟩

end commutativeModulesOver

end InfinityCat
