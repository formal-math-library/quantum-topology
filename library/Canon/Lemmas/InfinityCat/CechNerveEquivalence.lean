import Canon.InfinityCat.AugmentedCechNerve
import Canon.Lemmas.InfinityCat.ConstantCechNerve
import Canon.Lemmas.InfinityCat.CoreflectionCoCartesian
import Canon.Lemmas.InfinityCat.EquivalenceSpan
import Canon.Lemmas.InfinityCat.RestrictionOfScalars.Opposite
import Canon.Lemmas.InfinityCat.Transport.Equivalence
import Canon.Lemmas.InfinityCat.InvertibleClass
import Canon.Lemmas.InfinityCat.TwoCells
import Canon.Lemmas.InfinityCat.UnitAndTensorOfValues
import Canon.Lemmas.InfinityCat.UnderObjectsOpposite
import Canon.Lemmas.InfinityCat.UnderObjectsPullback

/-!
# Equivalences of quasicategories preserve Čech conerves

An equivalence of quasicategories induces equivalences on objects under a vertex, so it carries
coproducts there to coproducts and an augmented Čech conerve of an edge to one of its image.

## Main results

* `InfinityCat.IsEquivalence.isColimitCocone_postcompTo`: colimits under a vertex are preserved.
* `InfinityCat.IsAugmentedCechConerve.map`, `InfinityCat.IsEquivalence.isAugmentedCechConerve_comp`:
  conerves are preserved.
* `InfinityCat.IsAugmentedCechConerve.of_areNaturallyEquivalent`,
  `InfinityCat.IsAugmentedCechConerve.exists_edge`: invariance, and the value at the
  augmentation.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

variable {C D K : SSet.{u}} {F : C ⟶ D}

/-- An equivalence preserves colimits of objects under a vertex. -/
theorem IsEquivalence.isColimitCocone_postcompTo (hF : IsEquivalence F) {a : C _⦋0⦌}
    {h : K ⊗ Δ[1] ⟶ underObjects (𝟙 C) a} {x : (underObjects (𝟙 C) a) _⦋0⦌}
    (hx : ι₁ ≫ h = SSet.const x) (hh : IsColimitCocone h x) :
    IsColimitCocone (h ≫ underObjects.postcompTo F (c := F.app _ a) rfl)
      ((underObjects.postcompTo F (c := F.app _ a) rfl).app _ x) := by
  obtain ⟨Z, p, q, i, hp, hq, hip, hiq⟩ := hF.exists_trivialFibrations
  have hl : ∀ {A B : SSet.{u}} {π : A ⟶ B}, trivialFibrations π → leftFibrations π :=
    fun hπ _ _ _ hj => by
      cases hj
      exact hπ _ (MorphismProperty.monomorphisms.infer_property _)
  have hpa : p.app _ (i.app _ a) = a := congrArg (fun φ : C ⟶ C => φ.app _ a) hip
  subst hiq
  let P := underObjects.postcompTo p hpa
  let I := underObjects.postcompTo i (e := a) (c := i.app _ a) rfl
  let Q := underObjects.postcompTo q (e := i.app _ a) (c := (i ≫ q).app _ a) rfl
  have hIP : I ≫ P = 𝟙 _ :=
    (underObjects.postcompTo_comp rfl hpa).trans (underObjects.postcompTo_eq_id hip _)
  have hIQ : I ≫ Q = underObjects.postcompTo (i ≫ q) rfl := underObjects.postcompTo_comp rfl rfl
  have hxI : ι₁ ≫ h ≫ I = SSet.const (I.app _ x) := ι₁_comp_comp_eq_const I hx
  have e₁ := isColimitCocone_comp_iff_of_trivialFibration
    (underObjects.trivialFibrations_postcompTo (hl hp) hpa) hxI
  have e₂ := isColimitCocone_comp_iff_of_trivialFibration
    (underObjects.trivialFibrations_postcompTo (hl hq) (c := (i ≫ q).app _ a) rfl) hxI
  rw [Category.assoc, hIP, Category.comp_id,
    show P.app _ (I.app _ x) = x from congrArg
      (fun φ : underObjects (𝟙 C) a ⟶ underObjects (𝟙 C) a => φ.app _ x) hIP] at e₁
  rw [Category.assoc, hIQ] at e₂
  refine Eq.mpr (congrArg (IsColimitCocone _) ?_) (e₂.2 (e₁.1 hh))
  exact (congrArg (fun φ : underObjects (𝟙 C) a ⟶ underObjects (𝟙 D) ((i ≫ q).app _ a) =>
    φ.app (op ⦋0⦌) x) hIQ).symm

/-- A functor carries an augmented Čech conerve to one when it preserves the colimit cocones of
objects under its vertex that its power functor gives. -/
theorem IsAugmentedCechConerve.map_powerFunctor [Quasicategory C] [Quasicategory D]
    {a b : C _⦋0⦌} {f : SSet.Edge a b} {X : nerve (AsSmall.{u} AugmentedSimplexCategory) ⟶ C}
    {P : nerve FintypeCat.Skeleton.{u}ᵒᵖ ⟶
      altSliceOver (yonedaEquiv.symm (SSet.opObjEquiv.symm a : C.op _⦋0⦌))}
    (hP : IsPowerFunctor (altSliceOver.coneVertex (SSet.opObjEquiv.symm a : C.op _⦋0⦌)
      (opEdge f).edge (opEdge f).tgt_eq) P)
    (hnat : AreNaturallyEquivalent (augmentedSimplicialPower P ≫
      altSliceOver.forget (yonedaEquiv.symm (SSet.opObjEquiv.symm a : C.op _⦋0⦌)))
      (oppositeAugmentedObject X))
    (hF : ∀ n, IsColimitCocone (pointsCocone P n ≫ oppositeToUnder a)
        ((oppositeToUnder a).app _ (SSet.opObjEquiv.symm (P.app (op ⦋0⦌)
          (nerveEquiv.symm (op (FintypeCat.Skeleton.mk n)))))) →
      IsColimitCocone ((pointsCocone P n ≫ oppositeToUnder a) ≫
          underObjects.postcompTo F (c := F.app _ a) rfl)
        ((underObjects.postcompTo F (c := F.app _ a) rfl).app _ ((oppositeToUnder a).app _
          (SSet.opObjEquiv.symm (P.app (op ⦋0⦌)
            (nerveEquiv.symm (op (FintypeCat.Skeleton.mk n)))))))) :
    IsAugmentedCechConerve (f.map F) (X ≫ F) := by
  obtain ⟨⟨e, he⟩, hprod⟩ := hP
  obtain ⟨G, hG, hGforget, hGv⟩ :=
    altSliceOver.exists_map (x := (SSet.opObjEquiv.symm a : C.op _⦋0⦌)) (SSet.opFunctor.map F)
      (x' := SSet.opObjEquiv.symm (F.app _ a)) rfl
  have hv : G.app _ (altSliceOver.coneVertex (SSet.opObjEquiv.symm a : C.op _⦋0⦌)
      (opEdge f).edge (opEdge f).tgt_eq) =
      altSliceOver.coneVertex (SSet.opObjEquiv.symm (F.app _ a) : D.op _⦋0⦌)
        (opEdge (f.map F)).edge (opEdge (f.map F)).tgt_eq :=
    (hGv _ _).trans (altSliceOver.coneVertex_congr rfl _ _)
  refine ⟨P ≫ G, ⟨?_, fun n => ?_⟩, ?_⟩
  · rw [← hv]
    exact ⟨e.map G, he.map G⟩
  · have := isIso_oppositeToUnder a
    have := isIso_oppositeToUnder (F.app _ a)
    have hpts : pointsCocone (P ≫ G) n = pointsCocone P n ≫ SSet.opFunctor.map G := by
      simp only [pointsCocone, CategoryTheory.Functor.map_comp, Category.assoc]
    have h' := (isColimitCocone_comp_iso_iff (oppositeToUnder a) _ _).2 (hprod n)
    have h := hF n h'
    have hsq : SSet.opFunctor.map G ≫ oppositeToUnder (F.app _ a) =
        oppositeToUnder a ≫ underObjects.postcompTo F rfl :=
      opFunctor_map_comp_oppositeToUnder a F rfl G hG
    refine (isColimitCocone_comp_iso_iff (oppositeToUnder (F.app _ a)) _ _).1 ?_
    rw [hpts, Category.assoc, hsq, ← Category.assoc]
    refine Eq.mpr (congrArg (IsColimitCocone _) ?_) h
    exact congrArg (fun φ => φ.app (op ⦋0⦌) (SSet.opObjEquiv.symm (P.app (op ⦋0⦌)
      (nerveEquiv.symm (op (FintypeCat.Skeleton.mk n)))))) hsq
  · have h₁ := hnat.comp_right (SSet.opFunctor.map F)
    have h₂ : augmentedSimplicialPower (P ≫ G) ≫
        altSliceOver.forget (SSet.yonedaEquiv.symm (SSet.opObjEquiv.symm (F.app _ a) : D.op _⦋0⦌)) =
        (augmentedSimplicialPower P ≫
          altSliceOver.forget (SSet.yonedaEquiv.symm (SSet.opObjEquiv.symm a : C.op _⦋0⦌))) ≫
            SSet.opFunctor.map F := by
      simp only [augmentedSimplicialPower, Category.assoc, hGforget]
    have h₃ : oppositeAugmentedObject (X ≫ F) =
        oppositeAugmentedObject X ≫ SSet.opFunctor.map F := by
      simp only [oppositeAugmentedObject, CategoryTheory.Functor.map_comp, Category.assoc]
    rw [← h₂, ← h₃] at h₁
    exact h₁

/-- A functor that preserves colimits of objects under the vertices carries augmented Čech
conerves to augmented Čech conerves. -/
theorem IsAugmentedCechConerve.map [Quasicategory C] [Quasicategory D]
    (hF : ∀ {a : C _⦋0⦌} {K : SSet.{u}} {h : K ⊗ Δ[1] ⟶ underObjects (𝟙 C) a}
      {x : (underObjects (𝟙 C) a) _⦋0⦌}, ι₁ ≫ h = SSet.const x → IsColimitCocone h x →
      IsColimitCocone (h ≫ underObjects.postcompTo F (c := F.app _ a) rfl)
        ((underObjects.postcompTo F (c := F.app _ a) rfl).app _ x))
    {a b : C _⦋0⦌} {f : SSet.Edge a b} {X : nerve (AsSmall.{u} AugmentedSimplexCategory) ⟶ C}
    (hX : IsAugmentedCechConerve f X) : IsAugmentedCechConerve (f.map F) (X ≫ F) := by
  obtain ⟨P, hP, hnat⟩ := hX
  exact IsAugmentedCechConerve.map_powerFunctor hP hnat fun _ h => hF h.1 h

/-- **An equivalence carries an augmented Čech conerve of an edge to one of its image.** -/
theorem IsEquivalence.isAugmentedCechConerve_comp (hF : IsEquivalence F) {a b : C _⦋0⦌}
    (f : SSet.Edge a b) {X : nerve (AsSmall.{u} AugmentedSimplexCategory) ⟶ C}
    (hX : IsAugmentedCechConerve f X) : IsAugmentedCechConerve (f.map F) (X ≫ F) := by
  obtain ⟨hC, hD, -⟩ := id hF
  exact hX.map hF.isColimitCocone_postcompTo

/-- An augmented cosimplicial object naturally equivalent to an augmented Čech conerve is one. -/
theorem IsAugmentedCechConerve.of_areNaturallyEquivalent [Quasicategory C] {a b : C _⦋0⦌}
    {f : SSet.Edge a b} {X Y : nerve (AsSmall.{u} AugmentedSimplexCategory) ⟶ C}
    (hX : IsAugmentedCechConerve f X) (h : AreNaturallyEquivalent Y X) :
    IsAugmentedCechConerve f Y := by
  obtain ⟨P, hP, hnat⟩ := hX
  have : Quasicategory C.op := SSet.JoyalHorn.quasicategory_op
  exact ⟨P, hP, hnat.trans (h.op.comp_left _)⟩

/-- Invertible edges compose. -/
theorem exists_isInvertibleEdge_composite [Quasicategory C] {x y z : C _⦋0⦌} {e₁ : SSet.Edge x y}
    {e₂ : SSet.Edge y z} (h₁ : IsInvertibleEdge e₁) (h₂ : IsInvertibleEdge e₂) :
    ∃ e : SSet.Edge x z, IsInvertibleEdge e := by
  obtain ⟨e, he⟩ := TwoCells.exists_homMk_eq
    (Truncated.HomotopyCategory.homMk e₁.toTruncated ≫
      Truncated.HomotopyCategory.homMk e₂.toTruncated)
  rw [isInvertibleEdge_iff_isIso_class] at h₁ h₂
  exact ⟨e, (isInvertibleEdge_iff_isIso_class e).2 (he ▸ inferInstance)⟩

/-- The value of an augmented Čech conerve of an edge at the augmentation is its source. -/
theorem IsAugmentedCechConerve.exists_edge [Quasicategory C] {a b : C _⦋0⦌} {f : SSet.Edge a b}
    {X : nerve (AsSmall.{u} AugmentedSimplexCategory) ⟶ C} (hX : IsAugmentedCechConerve f X) :
    ∃ e : SSet.Edge a (X.app _ (nerveEquiv.symm (AsSmall.up.obj WithInitial.star))),
      IsInvertibleEdge e := by
  obtain ⟨P, ⟨-, hprod⟩, hnat⟩ := hX
  have : Quasicategory C.op := SSet.JoyalHorn.quasicategory_op
  let d : C.op _⦋0⦌ := SSet.opObjEquiv.symm a
  let O := altSliceOver (yonedaEquiv.symm d)
  have : Quasicategory O := quasicategory_altSliceOver d
  let p₀ : O _⦋0⦌ := P.app (op ⦋0⦌) (nerveEquiv.symm (op (FintypeCat.Skeleton.mk 0)))
  have : IsEmpty ((nerve (Discrete (ULift.{u} (Fin 0)))) _⦋0⦌) :=
    ⟨fun x => (nerveEquiv x).as.down.elim0⟩
  have hp₀ : IsStronglyFinal p₀ := (isStronglyFinal_iff_isStronglyInitial_op p₀).2
    ((isColimitCocone_iff_isStronglyInitial_of_isEmpty _ _).1 (hprod 0))
  have hd : C.op.δ 0 (C.op.σ 0 d) = d := δ_comp_σ_self_apply (0 : Fin 1) d
  have hv := isStronglyFinal_coneVertex_id d hd
  obtain ⟨g⟩ := hp₀.nonempty_edge (altSliceOver.coneVertex d (C.op.σ 0 d) hd)
  have hg : IsInvertibleEdge g := hv.isInvertibleEdge hp₀ g
  have hv₀ : (altSliceOver.forget (yonedaEquiv.symm d)).app _
      (altSliceOver.coneVertex d (C.op.σ 0 d) hd) = d := by
    change SSet.yonedaEquiv (SSet.yonedaEquiv.symm (C.op.δ 1 (C.op.σ 0 d))) = d
    rw [Equiv.apply_symm_apply, show (1 : Fin 2) = (0 : Fin 1).succ from rfl, δ_comp_σ_succ_apply]
  let star : (nerve (AsSmall.{u} AugmentedSimplexCategoryᵒᵖ) : SSet.{u}) _⦋0⦌ :=
    nerveEquiv.symm (AsSmall.up.obj (op WithInitial.star))
  obtain ⟨e₁, he₁⟩ := hnat.exists_edge star
  have hs : (oppositeAugmentedObject X).app (op ⦋0⦌) star =
      SSet.opObjEquiv.symm (X.app (op ⦋0⦌)
        (nerveEquiv.symm (AsSmall.up.obj (WithInitial.star : AugmentedSimplexCategory)))) := by
    refine congrArg (fun z => SSet.opObjEquiv.symm (X.app (op ⦋0⦌) z)) ?_
    exact nerveEquiv.injective rfl
  have hs₀ : (augmentedSimplicialPower P ≫ altSliceOver.forget (yonedaEquiv.symm d)).app
      (op ⦋0⦌) star = (altSliceOver.forget (yonedaEquiv.symm d)).app _ p₀ := by
    refine congrArg (fun z => (altSliceOver.forget (yonedaEquiv.symm d)).app _
      (P.app (op ⦋0⦌) z)) ?_
    exact nerveEquiv.injective rfl
  let e₀ : SSet.Edge d ((augmentedSimplicialPower P ≫
      altSliceOver.forget (yonedaEquiv.symm d)).app (op ⦋0⦌) star) :=
    (g.map (altSliceOver.forget (yonedaEquiv.symm d))).ofEq hv₀ hs₀.symm
  have he₀ : IsInvertibleEdge e₀ :=
    isInvertibleEdge_of_edge_eq (f := g.map _) rfl (hg.map _)
  obtain ⟨e₂, he₂⟩ := exists_isInvertibleEdge_composite he₀
    (e₂ := e₁.ofEq rfl hs) (isInvertibleEdge_of_edge_eq (f := e₁) rfl he₁)
  obtain ⟨e₃, rfl⟩ := exists_opEdge_eq e₂
  have he₃ := (isInvertibleEdge_opEdge_iff e₃).1 he₂
  rw [isInvertibleEdge_iff_isIso_class] at he₃
  obtain ⟨e, he⟩ := TwoCells.exists_homMk_eq
    (CategoryTheory.inv (Truncated.HomotopyCategory.homMk e₃.toTruncated))
  exact ⟨e, (isInvertibleEdge_iff_isIso_class e).2 (he ▸ inferInstance)⟩

end InfinityCat
