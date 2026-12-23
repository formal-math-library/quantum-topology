import Canon.Bridge.Proofs.InfinityCat.PresentableTensor.UniversalObject
import Canon.InfinityCat.StableDuality
import Canon.Lemmas.InfinityCat.PrLTensor.Proofs.FamilyClasses
import Canon.Lemmas.InfinityCat.Proofs.PresentableTensorEdges
import Canon.Lemmas.InfinityCat.Proofs.TensorStableUnit

/-!
# Presentable infinity-categories with triangle identities are dualisable

A pairing of two presentable infinity-categories and an object of their tensor product that satisfy
the triangle identities make them dual objects of the symmetric monoidal infinity-category of
presentable infinity-categories.

See more: Lurie, *Higher algebra*, Section 4.6.1.

## Main results

* `InfinityCat.PrLTensor.isZigzag_of_areNaturallyEquivalent`: one triangle identity.
* `InfinityCat.PrLTensor.isDualisable_of_hasTriangleIdentities`
-/

universe w u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SSet
open InfinityCat.Operators

noncomputable section

namespace InfinityCat.PrLTensor

open PresentableFamily

section Triangle

variable (hM : IsSymmetricMonoidal proj.{w, u}) {X Y Z T U : PresentableObj.{w, u}}

/-- The projections of a family of three. -/
def tripleClass (X Y Z : PresentableObj.{w, u}) : ∀ i : Fin 3, familyClass hM (ofFn ![X, Y, Z]) ⟶
    ![familyClass hM (single X), familyClass hM (single Y), familyClass hM (single Z)] i :=
  fun i => match i with
  | 0 => homClass hM (memberHom (ofFn ![X, Y, Z]) 0)
  | 1 => homClass hM (memberHom (ofFn ![X, Y, Z]) 1)
  | 2 => homClass hM (memberHom (ofFn ![X, Y, Z]) 2)

/-- The maps of a triple to its members form a tuple of operators. -/
theorem isOperatorTuple_tripleClass (X Y Z : PresentableObj.{w, u}) :
    IsOperatorTuple (homotopyIndex proj.{w, u}) (tripleClass hM X Y Z) := fun i => match i with
  | 0 => isStronglyCocartesian_memberHom hM (A := ofFn ![X, Y, Z]) 0
  | 1 => isStronglyCocartesian_memberHom hM (A := ofFn ![X, Y, Z]) 1
  | 2 => isStronglyCocartesian_memberHom hM (A := ofFn ![X, Y, Z]) 2

/-- **A triangle identity of functors** is one in the homotopy category of the operad. -/
theorem isZigzag_of_areNaturallyEquivalent {P : X.carrier ⊗ Y.carrier ⟶ T.carrier}
    (hP : PreservesColimitsInEachVariable.{w} P) {e : Y.carrier ⊗ X.carrier ⟶ U.carrier}
    (he : PreservesColimitsInEachVariable.{w} e) {a : U.carrier ⊗ X.carrier ⟶ X.carrier}
    (ha : PreservesColimitsInEachVariable.{w} a) {Q : T.carrier ⊗ X.carrier ⟶ X.carrier}
    (hQ : PreservesColimitsInEachVariable.{w} Q) {s : U.carrier _⦋0⦌} {u : T.carrier _⦋0⦌}
    (h₁ : AreNaturallyEquivalent ((P ▷ X.carrier) ≫ Q) (contractLeft a e))
    (h₂ : AreNaturallyEquivalent (lift (SSet.const u) (𝟙 X.carrier) ≫ Q) (𝟙 _))
    (h₃ : AreNaturallyEquivalent (lift (SSet.const s) (𝟙 X.carrier) ≫ a) (𝟙 _)) :
    IsZigzag (homotopyIndex proj.{w, u}) (homClass hM (objectHom U s)) (pairClass hM X Y)
      (pairClass hM Y X) (homClass hM (pairHom P hP)) (homClass hM (objectHom T u))
      (homClass hM (pairHom e he)) := by
  have hβ := (preservesColimitsInEachVariable_braiding_comp_iff a).2 ha
  let F := homotopyIndex proj.{w, u}
  let W : subcategory.{w, u}.Obj := ofFn ![X, Y, X]
  let ω := tripleClass hM X Y X
  have hω := isOperatorTuple_tripleClass hM X Y X
  have bl : ∀ {V V' V'' : PresentableObj.{w, u}} {G : V.carrier ⊗ V'.carrier ⟶ V''.carrier}
      (hG : PreservesColimitsInEachVariable.{w} G),
      F.IsHomLift (FinPtd.fold.{u + 1} 2) (homClass hM (pairHom G hG)) :=
    fun hG => isHomLift_homClass hM (pairHom _ hG)
  have dr : F.IsHomLift toBase.{u + 1} (homClass hM (dropHom X)) :=
    isHomLift_homClass hM (dropHom X)
  have ob : ∀ {V : PresentableObj.{w, u}} (v : V.carrier _⦋0⦌), F.IsHomLift
      (toBase.{u + 1} ≫ FinPtd.fold 0) (homClass hM (dropHom X) ≫ homClass hM (objectHom V v)) :=
    fun v => @IsHomLift.comp _ _ _ _ F _ _ _ _ _ _ _ _ _ _ dr
      (isHomLift_homClass hM (objectHom _ v))
  have one : F.IsHomLift (𝟙 (FinPtd.of.{u + 1} 1)) (𝟙 (familyClass hM (single X))) :=
    inferInstanceAs (F.IsHomLift (𝟙 (F.obj (familyClass hM (single X)))) (𝟙 _))
  -- the morphisms into tuples
  obtain ⟨l, hl, l₀, l₁⟩ := exists_comp_pairClass hM (A := W) (X := X) (Y := Y)
    ![some 0, some 1, none] (f := ω 0) (g := ω 1) (hω 0).toIsHomLift (hω 1).toIsHomLift
    (by funext k; fin_cases k <;> rfl) (by funext k; fin_cases k <;> rfl)
  obtain ⟨l', hl', l'₀, l'₁⟩ := exists_comp_pairClass hM (A := W) (X := Y) (Y := X)
    ![none, some 0, some 1] (f := ω 1) (g := ω 2) (hω 1).toIsHomLift (hω 2).toIsHomLift
    (by funext k; fin_cases k <;> rfl) (by funext k; fin_cases k <;> rfl)
  obtain ⟨m, hm, m₀, m₁⟩ := exists_comp_pairClass hM (A := W) (X := T) (Y := X)
    ![some 0, some 0, some 1] (f := l ≫ homClass hM (pairHom P hP)) (g := ω 2)
    (@IsHomLift.comp _ _ _ _ F _ _ _ _ _ _ _ _ l _ hl (bl hP)) (hω 2).toIsHomLift
    (by funext k; fin_cases k <;> rfl) (by funext k; fin_cases k <;> rfl)
  obtain ⟨m', hm', m'₀, m'₁⟩ := exists_comp_pairClass hM (A := W) (X := X) (Y := U)
    ![some 0, some 1, some 1] (f := ω 0) (g := l' ≫ homClass hM (pairHom e he))
    (hω 0).toIsHomLift (@IsHomLift.comp _ _ _ _ F _ _ _ _ _ _ _ _ l' _ hl' (bl he))
    (by funext k; fin_cases k <;> rfl) (by funext k; fin_cases k <;> rfl)
  obtain ⟨n, hn, n₀, n₁⟩ := exists_comp_pairClass hM (A := single X) (X := X) (Y := U) ![some 0]
    one (ob s) (by funext k; fin_cases k; rfl) (by funext k; fin_cases k; rfl)
  obtain ⟨n', hn', n'₀, n'₁⟩ := exists_comp_pairClass hM (A := single X) (X := T) (Y := X)
    ![some 1] (ob u) one (by funext k; fin_cases k; rfl) (by funext k; fin_cases k; rfl)
  refine ⟨familyClass hM W, familyClass hM (pairFamily T X), familyClass hM (pairFamily X U), ω,
    pairClass hM T X, pairClass hM X U, l, l', m, m', homClass hM (dropHom X), n, n',
    homClass hM (pairHom _ hβ), homClass hM (pairHom Q hQ),
    ⟨hω, isOperatorTuple_pairClass hM T X, isOperatorTuple_pairClass hM X U⟩, ⟨hl, l₀, l₁⟩,
    ⟨hl', l'₀, l'₁⟩, ⟨hm, m₀, m₁⟩, ⟨hm', m'₀, m'₁⟩, dr, ⟨hn, n₀, n₁⟩, ⟨hn', n'₀, n'₁⟩,
    ⟨bl hβ, ?_⟩, bl hQ, ?_, ?_⟩
  · refine (comp_pairHom_eq hM (f := 𝟙 (single X)) (g := dropHom X ≫ objectHom U s)
      (n₀.trans (homClass_id hM _).symm) (n₁.trans (homClass_comp hM _ _).symm) hβ
      (k := 𝟙 (single X)) hn (fun i => by fin_cases i; rfl) (fun i => by fin_cases i; rfl)
      ?_).trans (homClass_id hM _)
    rw [functorOfHom_objectHom, functorOfHom_id]
    exact h₃.comp_left (piSSetProj (X := (toCatFamily (single X)).member) (0 : Fin 1))
  · obtain ⟨p, hp⟩ := exists_homClass_eq hM (l ≫ homClass hM (pairHom P hP))
    obtain ⟨p', hp'⟩ := exists_homClass_eq hM (l' ≫ homClass hM (pairHom e he))
    obtain ⟨k, hk⟩ := exists_homClass_eq hM (m ≫ homClass hM (pairHom Q hQ))
    have tp := areNaturallyEquivalent_functorOfHom hM (f := memberHom W 0) (g := memberHom W 1)
      l₀ l₁ hP hp
    have tp' := areNaturallyEquivalent_functorOfHom hM (f := memberHom W 1) (g := memberHom W 2)
      l'₀ l'₁ he hp'
    have tk := areNaturallyEquivalent_functorOfHom hM (f := p) (g := memberHom W 2)
      (m₀.trans hp.symm) m₁ hQ hk
    rw [functorOfHom_memberHom, functorOfHom_memberHom] at tp tp'
    rw [functorOfHom_memberHom] at tk
    refine hk.symm.trans (comp_pairHom_eq hM (f := memberHom W 0) (g := p') m'₀
      (m'₁.trans hp'.symm) hβ hm' (fun i => by fin_cases i <;> rfl) (fun i => ?_) ?_).symm
    · refine (congrFun (index_eq_of_isHomLift hM (f := k) (hk.symm ▸
        @IsHomLift.comp _ _ _ _ F _ _ _ _ _ _ _ _ m _ hm (bl hQ))) i).trans ?_
      fin_cases i <;> rfl
    · rw [functorOfHom_memberHom]
      refine (((areNaturallyEquivalent_refl _).prod_lift tp').comp_right _).trans
        (AreNaturallyEquivalent.trans ?_
          (tk.trans ((tp.prod_lift (areNaturallyEquivalent_refl _)).comp_right Q)).symm)
      exact h₁.symm.comp_left (lift (lift (piSSetProj (X := (toCatFamily W).member) (0 : Fin 3))
        (piSSetProj (X := (toCatFamily W).member) (1 : Fin 3)))
          (piSSetProj (X := (toCatFamily W).member) (2 : Fin 3)))
  · refine (comp_pairHom_eq hM (f := dropHom X ≫ objectHom T u) (g := 𝟙 (single X))
      (n'₀.trans (homClass_comp hM _ _).symm) (n'₁.trans (homClass_id hM _).symm) hQ
      (k := 𝟙 (single X)) hn' (fun i => by fin_cases i; rfl) (fun i => by fin_cases i; rfl)
      ?_).trans (homClass_id hM _)
    rw [functorOfHom_objectHom, functorOfHom_id]
    exact h₂.comp_left (piSSetProj (X := (toCatFamily (single X)).member) (0 : Fin 1))

/-- The exchange of the members of a family of two, followed by a functor of two variables. -/
theorem comp_pairHom_of_exchange
    {m : familyClass hM (pairFamily X Y) ⟶ familyClass hM (pairFamily Y X)}
    (hm : (homotopyIndex proj.{w, u}).IsHomLift (ofFun ![some (1 : Fin 2), some 0]) m)
    (m₀ : m ≫ pairClass hM Y X 0 = pairClass hM X Y 1)
    (m₁ : m ≫ pairClass hM Y X 1 = pairClass hM X Y 0) {e : Y.carrier ⊗ X.carrier ⟶ U.carrier}
    (he : PreservesColimitsInEachVariable.{w} e) :
    m ≫ homClass hM (pairHom e he) = homClass hM (pairHom ((β_ _ _).hom ≫ e)
      ((preservesColimitsInEachVariable_braiding_comp_iff e).2 he)) := by
  refine comp_pairHom_eq hM (f := memberHom (pairFamily X Y) 1)
    (g := memberHom (pairFamily X Y) 0) m₀ m₁ he hm (fun i => by fin_cases i <;> rfl)
    (fun i => rfl) ?_
  rw [functorOfHom_memberHom, functorOfHom_memberHom, functorOfHom_pairHom]
  exact areNaturallyEquivalent_refl _

end Triangle

variable {X Y T U : PresentableObj.{w, max u (w + 1)}}

/-- **Presentable infinity-categories with triangle identities are dualisable.** -/
theorem isDualisable_of_hasTriangleIdentities {s : U.carrier _⦋0⦌}
    (hs : IsCoCartesianEdge proj.{w, max u (w + 1)} (objectEdge U.isPresentable s))
    {P : X.carrier ⊗ Y.carrier ⟶ T.carrier} (hP : IsPresentableTensorProduct.{w} P)
    {a : U.carrier ⊗ X.carrier ⟶ X.carrier} (ha : PreservesColimitsInEachVariable.{w} a)
    (ha' : AreNaturallyEquivalent (lift (SSet.const s) (𝟙 X.carrier) ≫ a) (𝟙 _))
    {b : U.carrier ⊗ Y.carrier ⟶ Y.carrier} (hb : PreservesColimitsInEachVariable.{w} b)
    (hb' : AreNaturallyEquivalent (lift (SSet.const s) (𝟙 Y.carrier) ≫ b) (𝟙 _))
    {e : Y.carrier ⊗ X.carrier ⟶ U.carrier} (he : PreservesColimitsInEachVariable.{w} e)
    {u : T.carrier _⦋0⦌} (h : HasTriangleIdentities.{w} P a b e u) :
    IsDualisable proj.{w, max u (w + 1)} (underlyingObject X.isPresentable) := by
  have hM := isSymmetricMonoidal_proj_max.{w, u}
  obtain ⟨⟨Q, hQ, h₁, h₂⟩, Q', hQ', h₁', h₂'⟩ := h
  have hπ := isOperatorTuple_pairClass hM X Y
  have hκ := isOperatorTuple_pairClass hM Y X
  obtain ⟨m, hm, m₀, m₁⟩ := exists_comp_pairClass hM (A := pairFamily X Y) (X := Y) (Y := X)
    ![some 1, some 0] (f := pairClass hM X Y 1) (g := pairClass hM X Y 0) (hπ 1).toIsHomLift
    (hπ 0).toIsHomLift (by funext k; fin_cases k <;> rfl) (by funext k; fin_cases k <;> rfl)
  obtain ⟨m', hm', m'₀, m'₁⟩ := exists_comp_pairClass hM (A := pairFamily Y X) (X := X) (Y := Y)
    ![some 1, some 0] (f := pairClass hM Y X 1) (g := pairClass hM Y X 0) (hκ 1).toIsHomLift
    (hκ 0).toIsHomLift (by funext k; fin_cases k <;> rfl) (by funext k; fin_cases k <;> rfl)
  have hPc : IsCoCartesianEdge proj.{w, max u (w + 1)}
      ((CoherentNerve.ofNerve subcategory.{w, max u (w + 1)}.Obj).app (op ⦋1⦌)
        (ComposableArrows.mk₁ (pairHom P hP.2.1))) :=
    (isPresentableTensorProduct_iff_isCoCartesianEdge.{w, u} X.isPresentable Y.isPresentable
      T.isPresentable ((vertex_mem_fullSubcomplex_iff _).2 ((congrArg
        PreservesColimitsInEachVariable.{w} ((homVertexEquiv _ _).symm_apply_apply P)).mpr
          hP.2.1))).1 hP
  refine ⟨underlyingObject Y.isPresentable, rfl, rfl, familyClass hM emptyFamily,
    familyClass hM (single U), familyClass hM (pairFamily Y X), homClass hM (objectHom U s),
    pairClass hM Y X, homClass hM (pairHom e he), familyClass hM (single T),
    familyClass hM (pairFamily X Y), pairClass hM X Y, homClass hM (pairHom P hP.2.1),
    homClass hM (objectHom T u), m, m', ⟨hπ, hκ⟩, isStronglyCocartesian_homClass hM hs,
    isStronglyCocartesian_homClass hM hPc, isHomLift_homClass hM (objectHom T u),
    isHomLift_homClass hM (pairHom e he), ⟨hm, m₀, m₁⟩, ⟨hm', m'₀, m'₁⟩,
    isZigzag_of_areNaturallyEquivalent hM hP.2.1 he ha hQ h₁ h₂ ha', ?_⟩
  rw [comp_pairHom_of_exchange hM hm m₀ m₁ he, comp_pairHom_of_exchange hM hm' m'₀ m'₁ hP.2.1]
  refine isZigzag_of_areNaturallyEquivalent hM _ _ hb hQ' ?_ h₂' hb'
  exact h₁'.comp_left ((β_ Y.carrier X.carrier).hom ▷ Y.carrier)

end InfinityCat.PrLTensor
