import Canon.Lemmas.InfinityCat.LeftTensoredHomotopy
import Canon.Lemmas.InfinityCat.LocalizationDescent
import Canon.Lemmas.InfinityCat.Operators.Diagrams

/-!
# Isomorphisms of monoidal functors of homotopy categories

An equivalence of maps over the pointed finite sets is a vertical isomorphism on homotopy
categories, and vertical isomorphisms after a full and faithful functor lift to monoidal
isomorphisms.

## Main results

* `InfinityCat.Operators.exists_homotopyIso`: the isomorphism of an equivalence.
* `InfinityCat.Operators.exists_colourFunctor_iso`: lifts of vertical isomorphisms.
-/

universe w u u' u'' v v' v''

open CategoryTheory Simplicial Opposite SSet MonoidalCategory CartesianMonoidalCategory
  Functor.LaxMonoidal InfinityCat.HomotopyAction

noncomputable section

namespace InfinityCat.Operators

section Lift

variable {C D E : Type*} [Category* C] [MonoidalCategory C] [Category* D] [MonoidalCategory D]
  [Category* E] [MonoidalCategory E] {F G : C ⥤ D} [F.Monoidal] [G.Monoidal] (T : D ⥤ E)
  [T.Monoidal] [T.Full] [T.Faithful] (i : F ⋙ T ≅ G ⋙ T) [NatTrans.IsMonoidal i.hom]

/-- Monoidal isomorphisms lift along full and faithful monoidal functors. -/
theorem exists_monoidal_lift :
    ∃ e : F ≅ G, NatTrans.IsMonoidal e.hom ∧ ∀ X, T.map (e.hom.app X) = i.hom.app X := by
  let e : F ≅ G := ((Functor.FullyFaithful.ofFullyFaithful T).whiskeringRight C).preimageIso i
  have he (X) : T.map (e.hom.app X) = i.hom.app X := T.map_preimage _
  refine ⟨e, ⟨T.map_injective ?_, fun X Y => T.map_injective ?_⟩, he⟩
  · have h := NatTrans.IsMonoidal.unit (τ := i.hom)
    refine (cancel_epi (ε T)).1 ?_
    rw [T.map_comp, he]
    exact (Category.assoc _ _ _).symm.trans h
  · have h := NatTrans.IsMonoidal.tensor (τ := i.hom) X Y
    refine (cancel_epi (μ T (F.obj X) (F.obj Y))).1 ?_
    rw [T.map_comp, he, T.map_comp]
    refine (Category.assoc _ _ _).symm.trans (h.trans ?_)
    have h' := μ_natural T (e.hom.app X) (e.hom.app Y)
    rw [he, he] at h'
    exact (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ T.map (μ G X Y)) h').trans (Category.assoc _ _ _))

end Lift

/-- Vertical maps compose. -/
theorem exists_map_comp_eq {C D : Type*} [Category* C] [Category* D] {F : C ⥤ D} {x y z : C}
    {f : x ⟶ y} {g : y ⟶ z} (hf : ∃ h, F.map f = eqToHom h) (hg : ∃ h, F.map g = eqToHom h) :
    ∃ h, F.map (f ≫ g) = eqToHom h := by
  obtain ⟨h, hf⟩ := hf
  obtain ⟨h', hg⟩ := hg
  exact ⟨h.trans h', by rw [F.map_comp, hf, hg, eqToHom_trans]⟩

/-- Inverses of vertical isomorphisms are vertical. -/
theorem exists_map_inv_eq {C D : Type*} [Category* C] [Category* D] {F : C ⥤ D} {x y : C}
    {e : x ≅ y} (he : ∃ h, F.map e.hom = eqToHom h) : ∃ h, F.map e.inv = eqToHom h := by
  obtain ⟨h, he⟩ := he
  refine ⟨h.symm, ?_⟩
  rw [← cancel_epi (F.map e.hom), ← F.map_comp, e.hom_inv_id, F.map_id, he, eqToHom_trans,
    eqToHom_refl]

section Vertical

variable {E : Type u} [Category.{v} E] {P : E ⥤ FinPtd.{w}}
  {E' : Type u'} [Category.{v'} E'] {P' : E' ⥤ FinPtd.{w}}
  {E'' : Type u''} [Category.{v''} E''] {P'' : E'' ⥤ FinPtd.{w}}
  (hP : IsOperatorCategory P) (hP' : IsOperatorCategory P') (hP'' : IsOperatorCategory P'')
  {R R' : OperatorMap P P'} (S : OperatorMap P' P'')

/-- **Vertical isomorphisms lift** along full and faithful functors to monoidal isomorphisms. -/
theorem exists_colourFunctor_iso [(colourFunctor hP' hP'' S).Full]
    [(colourFunctor hP' hP'' S).Faithful] (τ : R.functor ⋙ S.functor ≅ R'.functor ⋙ S.functor)
    (hτ : ∀ a, ∃ h, P''.map (τ.hom.app a) = eqToHom h) :
    ∃ e : colourFunctor hP hP' R ≅ colourFunctor hP hP' R', NatTrans.IsMonoidal e.hom ∧
      ∀ x, ((colourFunctor hP' hP'' S).map (e.hom.app x)).1 = τ.hom.app x.1 := by
  let τ' : (R.comp S).functor ⟶ (R'.comp S).functor := τ.hom
  have hτ' : ∀ a, P''.map (τ'.app a) = eqToHom
      (((R.comp S).obj_eq a).trans ((R'.comp S).obj_eq a).symm) := fun a => (hτ a).choose_spec
  let t : colourFunctor hP hP'' (R.comp S) ⟶ colourFunctor hP hP'' (R'.comp S) :=
    colourTrans hP hP'' τ' hτ'
  have : ∀ x, IsIso (t.app x) := fun x =>
    @isIso_colourHom _ _ _ _ _ _ (inferInstanceAs (IsIso (τ.hom.app x.1)))
  have := NatIso.isIso_of_isIso_app t
  let c := colourFunctorComp hP hP' hP'' R S
  let c' := colourFunctorComp hP hP' hP'' R' S
  have : NatTrans.IsMonoidal c.hom := inferInstance
  have : NatTrans.IsMonoidal c'.hom := inferInstance
  have : NatTrans.IsMonoidal t := inferInstanceAs (NatTrans.IsMonoidal (colourTrans _ _ τ' hτ'))
  let i := c.symm ≪≫ asIso t ≪≫ c'
  have : NatTrans.IsMonoidal i.hom := inferInstanceAs (NatTrans.IsMonoidal (c.inv ≫ t ≫ c'.hom))
  obtain ⟨e, he, h⟩ := exists_monoidal_lift (colourFunctor hP' hP'' S) i
  refine ⟨e, he, fun x => (congrArg Subtype.val (h x)).trans ?_⟩
  exact (Category.id_comp _).trans (Category.comp_id _)

end Vertical

section Homotopy

variable {D : SymmetricMonoidalInfinityCategory.{u}} {K : SSet.{u}} {f g : K ⟶ D.total}
  {Φ : K ⊗ Δ[1] ⟶ D.total} (h₀ : ι₀ ≫ Φ = f) (h₁ : ι₁ ≫ Φ = g)

/-- **Equivalences over the pointed finite sets** are vertical isomorphisms on homotopy
categories. -/
theorem exists_homotopyIso (hΦ : Φ ≫ D.proj = fst K Δ[1] ≫ f ≫ D.proj)
    (hinv : ∀ v, IsInvertibleEdge (MapEdge.component Φ h₀ h₁ v)) :
    haveI := quasicategory_total D
    ∃ τ : toBaseHo f ≅ toBaseHo g, τ.hom = homotopyNatTrans Φ h₀ h₁ ∧
      ∀ X, ∃ h, (homotopyIndex D.proj).map (τ.hom.app X) = eqToHom h := by
  have := quasicategory_total D
  have hi : ∀ X, IsIso ((homotopyNatTrans Φ h₀ h₁).app X) := fun X => by
    obtain ⟨v, rfl⟩ := SSet.Truncated.HomotopyCategory.mk_surjective X
    exact (SSet.isInvertibleEdge_iff_isIso_homMk _).1 ((isInvertibleEdge_iff_edge _).1 (hinv v))
  have := NatIso.isIso_of_isIso_app (homotopyNatTrans Φ h₀ h₁)
  refine ⟨asIso (homotopyNatTrans Φ h₀ h₁), rfl, fun X => ?_⟩
  obtain ⟨v, rfl⟩ := SSet.Truncated.HomotopyCategory.mk_surjective X
  have h : f ≫ D.proj = g ≫ D.proj := by
    rw [← h₁, Category.assoc, hΦ, ι₁_fst_assoc]
  refine ⟨congrArg nerveEquiv (ConcreteCategory.congr_hom (NatTrans.congr_app h (op ⦋0⦌)) v), ?_⟩
  refine (homotopyIndex_map_edgeClass D (MapEdge.component Φ h₀ h₁ v)).trans ?_
  refine (homEquiv_eq_of_edge _ (Edge.id ((f ≫ projNerve D).app _ v)) ?_).trans ?_
  · exact (component_comp _ D.proj v).symm.trans
      ((congrArg (fun φ => SSet.yonedaEquiv (lift (SSet.const v) (𝟙 Δ[1]) ≫ φ)) hΦ).trans
        (component_fst_comp (f ≫ D.proj) v))
  · exact ((congrArg (eqToHom _ ≫ ·) ((congrArg (· ≫ eqToHom _) (nerve.homEquiv_id _)).trans
      (Category.id_comp _))).trans (eqToHom_trans _ _))

/-- **Equivalences of maps out of nerves** are vertical isomorphisms of functors. -/
theorem exists_nerveIso {D : SymmetricMonoidalInfinityCategory.{u + 1}} {C : Type (u + 1)}
    [Category.{u} C] {f g : nerve C ⟶ D.total} {Φ : nerve C ⊗ Δ[1] ⟶ D.total} (h₀ : ι₀ ≫ Φ = f)
    (h₁ : ι₁ ≫ Φ = g) (hΦ : Φ ≫ D.proj = fst (nerve C) Δ[1] ≫ f ≫ D.proj)
    (hinv : ∀ v, IsInvertibleEdge (MapEdge.component Φ h₀ h₁ v))
    {F G : C ⥤ ((truncation 2).obj D.total).HomotopyCategory} (hF : F = nerveToHo ⋙ toBaseHo f)
    (hG : G = nerveToHo ⋙ toBaseHo g) :
    ∃ ν : F ≅ G, (∀ X, ∃ h, (homotopyIndex D.proj).map (ν.hom.app X) = eqToHom h) ∧
      ∀ X, Arrow.mk (ν.hom.app X) = Arrow.mk (SSet.Truncated.HomotopyCategory.homMk
        (MapEdge.component Φ h₀ h₁ (nerveEquiv.symm X)).toTruncated) := by
  subst hF hG
  obtain ⟨τ, hτ, hv⟩ := exists_homotopyIso h₀ h₁ hΦ hinv
  exact ⟨Functor.isoWhiskerLeft nerveToHo τ, fun X => hv _, fun X =>
    congrArg (fun t => Arrow.mk (t.app (nerveToHo.obj X))) hτ⟩

end Homotopy

end InfinityCat.Operators

end
