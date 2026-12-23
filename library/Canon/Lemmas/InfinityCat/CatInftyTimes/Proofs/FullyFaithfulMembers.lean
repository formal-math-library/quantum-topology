import Canon.Lemmas.CobordismProgram.KanLifts
import Canon.Lemmas.InfinityCat.CatInftyTimes.MemberMaps
import Canon.Lemmas.InfinityCat.CoherentStrictSquare
import Canon.Lemmas.InfinityCat.Proofs.FullyFaithfulCores
import Canon.Lemmas.InfinityCat.Proofs.PresheafOperad.FreeHom

/-!
# Composition with families of functors

Composition with a family of equivalences is an equivalence on the mapping spaces of families of
infinity-categories, and composition with a family of fully faithful functors is an equivalence onto
a union of path components.

## Main results

* `InfinityCat.CatFamily.isWeakEquivalence_eHomWhiskerLeft_homOfMembers`
* `InfinityCat.CatFamily.isComponentEquivalence_eHomWhiskerLeft_homOfMembers`
-/

universe u

open CategoryTheory SSet Simplicial SimplicialCategory MonoidalCategory Opposite
  CartesianMonoidalCategory

noncomputable section

namespace InfinityCat.CatFamily

variable {m : ℕ} {X Y : Fin m → CatObj.{u}} (F : ∀ i, (X i).carrier ⟶ (Y i).carrier)
  (Z : CatFamily.{u})

/-- Composition with a family of functors, on the operations over a map of index sets. -/
theorem eHomWhiskerLeft_homOfMembers (α : Fin Z.card → Option (Fin m)) (d : SimplexCategoryᵒᵖ)
    (s : (operationSpace Z ⟨m, X⟩ α).obj d) :
    (eHomWhiskerLeft SSet Z (homOfMembers F)).app d ((operationSpaceIncl α).app d s) =
      (operationSpaceIncl (X := Z) (Y := ⟨m, Y⟩) α).app d fun k =>
        (coreMap ((ihom (Z.inputs α k)).map (F k))).app d (s k) := by
  refine (CoherentNerve.eHomWhiskerLeft_app Z (homOfMembers F) d _).trans ?_
  refine mapObj_ext (funext fun i => Option.bind_fun_some (α i)) fun k c f x => ?_
  rfl

/-- The same for diagrams. -/
theorem comp_eHomWhiskerLeft_homOfMembers {K : SSet.{u}} (α : Fin Z.card → Option (Fin m))
    (s : K ⟶ operationSpace Z ⟨m, X⟩ α) :
    (s ≫ operationSpaceIncl (X := Z) (Y := ⟨m, X⟩) α) ≫ eHomWhiskerLeft SSet Z (homOfMembers F) =
      (piSSetLift fun k => s ≫ piSSetProj k ≫ coreMap ((ihom (Z.inputs α k)).map (F k))) ≫
        operationSpaceIncl (X := Z) (Y := ⟨m, Y⟩) α := by
  ext d x
  exact eHomWhiskerLeft_homOfMembers F Z α d (s.app d x)

/-- **Composition with a family of equivalences** is an equivalence on mapping spaces. -/
theorem isWeakEquivalence_eHomWhiskerLeft_homOfMembers (hF : ∀ i, IsEquivalence (F i)) :
    HigherCat.IsWeakEquivalence (eHomWhiskerLeft SSet Z (homOfMembers F)) := by
  refine CobordismProgram.KanLifts.isWeakEquivalence_of_lifts _ fun l σ τ h => ?_
  obtain ⟨t, rfl⟩ := SSet.yonedaEquiv.symm.surjective τ
  let α : Fin Z.card → Option (Fin m) := t.1
  obtain ⟨τ', hτ⟩ := exists_lift_operationSpace (X := Z) (Y := ⟨m, Y⟩) α (SSet.yonedaEquiv.symm t)
    fun d k => rfl
  have h' := fun d s => ConcreteCategory.congr_hom (NatTrans.congr_app h d) s
  have hσ d s : (σ.app d s).1 = α :=
    (funext fun i => (Option.bind_fun_some ((σ.app d s).1 i)).symm).trans
      (congrArg Sigma.fst ((CoherentNerve.eHomWhiskerLeft_app Z (homOfMembers F) d _).symm.trans
        (h' d s)))
  obtain ⟨σ', rfl⟩ := exists_lift_operationSpace (X := Z) (Y := ⟨m, X⟩) α σ hσ
  let g (k : Fin m) := coreMap ((ihom (Z.inputs α k)).map (F k))
  have hg k : HigherCat.IsWeakEquivalence (g k) := (HigherCat.Bridge.isWeakEquivalence_iff _).1
    (isWeakEquivalence_coreMap_of_isEquivalence ((hF k).ihom_map _))
  have hs : ∀ k, (σ' ≫ piSSetProj k) ≫ g k = ∂Δ[l].ι ≫ τ' ≫ piSSetProj k := by
    have : ∀ d, Mono ((operationSpaceIncl (X := Z) (Y := ⟨m, Y⟩) α).app d) := fun d =>
      (mono_iff_injective _).2 (operationSpaceIncl_app_injective (X := Z) (Y := ⟨m, Y⟩) α d)
    have hm : Mono (operationSpaceIncl (X := Z) (Y := ⟨m, Y⟩) α) := NatTrans.mono_of_mono_app _
    have e := hm.right_cancellation _ _ ((comp_eHomWhiskerLeft_homOfMembers F Z α σ').symm.trans
      (h.trans ((congrArg (∂Δ[l].ι ≫ ·) hτ.symm).trans (Category.assoc _ _ _).symm)))
    exact fun k => congrArg (· ≫ piSSetProj k) e
  have : ∀ k, KanComplex (core ((ihom (Z.inputs α k)).obj (X k).carrier) : SSet.{u}) :=
    fun k => kanComplex_core_of_innerHorns _
  have : ∀ k, KanComplex (core ((ihom (Z.inputs α k)).obj (Y k).carrier) : SSet.{u}) :=
    fun k => kanComplex_core_of_innerHorns _
  choose L G h₁ h₂ h₃ h₄ using fun k => CobordismProgram.KanLifts.exists_lift_homotopy_rel (g k)
    (hg k) ∂Δ[l].ι _ _ (hs k)
  refine ⟨piSSetLift L ≫ operationSpaceIncl (X := Z) (Y := ⟨m, X⟩) α,
    piSSetLift G ≫ operationSpaceIncl (X := Z) (Y := ⟨m, Y⟩) α, ?_, ?_, ?_, ?_⟩
  · exact (Category.assoc _ _ _).symm.trans (congrArg
      (· ≫ operationSpaceIncl (X := Z) (Y := ⟨m, X⟩) α) (piSSet_hom_ext h₁))
  · exact (Category.assoc _ _ _).symm.trans ((congrArg
      (· ≫ operationSpaceIncl (X := Z) (Y := ⟨m, Y⟩) α) (piSSet_hom_ext h₂)).trans hτ)
  · exact (Category.assoc _ _ _).symm.trans ((congrArg
      (· ≫ operationSpaceIncl (X := Z) (Y := ⟨m, Y⟩) α) (piSSet_hom_ext h₃)).trans
        (comp_eHomWhiskerLeft_homOfMembers F Z α (piSSetLift L)).symm)
  · exact (Category.assoc _ _ _).symm.trans ((congrArg
      (· ≫ operationSpaceIncl (X := Z) (Y := ⟨m, Y⟩) α) (piSSet_hom_ext h₄)).trans
        ((Category.assoc _ _ _).trans
          (congrArg (fst _ _ ≫ ·) (comp_eHomWhiskerLeft_homOfMembers F Z α σ').symm)))

variable {F} in
/-- Composition with a family of inclusions of full parts that are closed under equivalence is an
inclusion of path components. -/
theorem isPathComponentInclusion_eHomWhiskerLeft_homOfMembers
    (hF : ∀ (K : SSet.{u}) i, CobordismLurie.IsPathComponentInclusion
      (coreMap ((ihom K).map (F i)))) :
    CobordismLurie.IsPathComponentInclusion (eHomWhiskerLeft SSet Z (homOfMembers F)) := by
  refine ⟨?_, ?_⟩
  · rintro d ⟨α, s⟩ ⟨β, t⟩ h
    have e := (eHomWhiskerLeft_homOfMembers F Z α d s).symm.trans (h.trans
      (eHomWhiskerLeft_homOfMembers F Z β d t))
    obtain rfl : α = β := congrArg Sigma.fst e
    have e' := operationSpaceIncl_app_injective (X := Z) (Y := ⟨m, Y⟩) α d e
    exact congrArg (Sigma.mk α) (funext fun k => (hF _ k).1 d (congrFun e' k))
  · rintro n ⟨α, s⟩ v ⟨⟨β, x⟩, h⟩
    have e := (eHomWhiskerLeft_homOfMembers F Z β _ x).symm.trans h
    obtain rfl : β = α := congrArg Sigma.fst e
    have e' := operationSpaceIncl_app_injective (X := Z) (Y := ⟨m, Y⟩) β _ e
    choose y hy using fun k => (hF _ k).2 (s k) v ⟨x k, congrFun e' k⟩
    exact ⟨⟨β, y⟩, (eHomWhiskerLeft_homOfMembers F Z β _ y).trans
      (congrArg (Sigma.mk β) (funext hy))⟩

/-- Composition with composites of functors. -/
theorem eHomWhiskerLeft_homOfMembers_comp {T : Fin m → CatObj.{u}}
    (F : ∀ i, (X i).carrier ⟶ (T i).carrier) (G : ∀ i, (T i).carrier ⟶ (Y i).carrier) :
    eHomWhiskerLeft SSet Z (homOfMembers F) ≫ eHomWhiskerLeft SSet Z (homOfMembers G) =
      eHomWhiskerLeft SSet Z (homOfMembers fun i => F i ≫ G i) := by
  ext d ⟨α, s⟩
  refine (congrArg ((eHomWhiskerLeft SSet Z (homOfMembers G)).app d)
    (eHomWhiskerLeft_homOfMembers F Z α d s)).trans ?_
  exact (eHomWhiskerLeft_homOfMembers G Z α d _).trans
    (eHomWhiskerLeft_homOfMembers (fun i => F i ≫ G i) Z α d s).symm

/-- **Composition with a family of fully faithful functors** is an equivalence onto a union of path
components of the mapping spaces. -/
theorem isComponentEquivalence_eHomWhiskerLeft_homOfMembers
    {j : ∀ i, (X i).carrier ⟶ (Y i).carrier} (hj : ∀ i, IsFullyFaithful (j i)) :
    Supplements.IsComponentEquivalence (eHomWhiskerLeft SSet Z (homOfMembers j)) := by
  choose F hF he using fun i => exists_isEquivalence_essentialImage
    ((FoundationalLemmas.FullyFaithful.isFullyFaithful_iff_infinityCat _).2 (hj i))
  let T (i : Fin m) : CatObj.{u} :=
    (⟨(essentialImage (j i) : SSet.{u}), quasicategory_fullSubcomplex _⟩ : SSet.QCat.{u})
  let G (i : Fin m) : (T i).carrier ⟶ (Y i).carrier := (essentialImage (j i)).ι
  refine ⟨_, _, _, (eHomWhiskerLeft_homOfMembers_comp (T := T) Z F G).trans ?_,
    isWeakEquivalence_eHomWhiskerLeft_homOfMembers (Y := T) F Z he,
    isPathComponentInclusion_eHomWhiskerLeft_homOfMembers (X := T) Z fun K i =>
      isPathComponentInclusion_coreMap_ihom_essentialImage (j i) K⟩
  exact congrArg (fun j => eHomWhiskerLeft SSet Z (homOfMembers j)) (funext hF)

end InfinityCat.CatFamily
