import Canon.Lemmas.GeometricCanonicalBasis.Comparison.FibreProduct
import Canon.Lemmas.GeometricCanonicalBasis.PointSections
import Mathlib.Algebra.Homology.ShortComplex.Ab

/-!
# Cartan's criterion

Let `A` be a class of objects of a site such that every cover of an object in `A` is refined by one
object in `A`, for example the affine schemes of the pro-étale site. The sheaves with exact Čech
complexes for these covers have no higher cohomology on the objects in `A`.

## Main definitions

* `IsCechAcyclic`: presheaves with exact Čech complexes.
* `HasEnoughCovers`: the condition on the class of objects.

## Main results

* `isCechAcyclic_of_injective`, `isCechAcyclic_of_injective_module`: injective sheaves have exact
  Čech complexes.
* `surjective_app_g`, `IsCechAcyclic.of_shortExact`: the quotient by a sheaf with exact Čech
  complexes.
* `IsCechAcyclic.of_shortExact₂`: extensions of sheaves with exact Čech complexes.
-/

universe u

open CategoryTheory Limits Opposite StatementNotions.EtaleCohomology.FunctorComplex

noncomputable section

namespace ComparisonTheorems.GeometricCanonicalBasis

variable {C : Type (u + 1)} [Category.{u} C] [HasPullbacks C] {J : GrothendieckTopology C}
  {U V : C} {p : V ⟶ U}

/-- The unit of the functor of fibre products is the first projection. -/
lemma left_toObj_unop (E : (Over U)ᵒᵖ) :
    (toObj (toFibreProduct p) E).unop.left = pullback.fst E.unop.hom p := by
  change ((Over.mapPullbackAdj p).counit.app E.unop).left = _
  simp

/-- The restriction of a section over `U` to the fibre product of `U` and `V`. -/
lemma map_toObj_toFibreProduct (P : Cᵒᵖ ⥤ AddCommGrpCat.{u + 1}) (p : V ⟶ U) (x : P.obj (op U)) :
    ((Over.forget U).op ⋙ P).map (toObj (toFibreProduct p) (op (Over.mk (𝟙 U)))) x =
      P.map (pullback.snd (𝟙 U) p).op (P.map p.op x) := by
  have h1 : (toObj (toFibreProduct p) (op (Over.mk (𝟙 U)))).unop.left =
      pullback.snd (𝟙 U) p ≫ p := by
    rw [left_toObj_unop, ← pullback.condition]
    exact (Category.comp_id _).symm
  have h2 : P.map (pullback.snd (𝟙 U) p ≫ p).op x =
      P.map (pullback.snd (𝟙 U) p).op (P.map p.op x) :=
    ConcreteCategory.congr_hom (P.map_comp p.op (pullback.snd (𝟙 U) p).op) x
  rw [← h1] at h2
  exact h2

section Sheaf

variable {G : Cᵒᵖ ⥤ AddCommGrpCat.{u + 1}} (hG : Presheaf.IsSheaf J G)
  (hp : Sieve.generate (Presieve.singleton p) ∈ J U)

include hG hp

/-- A sheaf satisfies the sheaf condition for the base change of a cover by one morphism. -/
lemma isSheafFor_pullback_fst {E : C} (f : E ⟶ U) :
    Presieve.IsSheafFor (G ⋙ forget _) (Presieve.singleton (pullback.fst f p)) := by
  have h := (isSheaf_iff_isSheaf_of_type _ _).1
    ((Presheaf.isSheaf_iff_isSheaf_forget J G (forget AddCommGrpCat)).1 hG)
  refine h.isSheafFor _ (J.superset_covering ?_ (J.pullback_stable f hp))
  rintro W g ⟨_, v, _, ⟨⟩, hv⟩
  exact ⟨_, pullback.lift g v hv.symm, _, .mk, pullback.lift_fst _ _ _⟩

/-- Sections of a sheaf are determined by their restrictions to a cover. -/
lemma injective_toFibreProduct (E : (Over U)ᵒᵖ) :
    Function.Injective (((Over.forget U).op ⋙ G).map (toObj (toFibreProduct p) E)) := by
  have h := Presieve.isSeparatedFor_singleton.1
    (isSheafFor_pullback_fst hG hp E.unop.hom).isSeparatedFor
  rw [← left_toObj_unop] at h
  exact h

/-- Sections of a sheaf on a cover that agree on the fibre product glue. -/
lemma exists_amitsur_zero_eq {E : (Over U)ᵒᵖ}
    (y : ((Over.forget U).op ⋙ G).obj (power (fibreProduct p) E 1))
    (hy : amitsur (toFibreProduct p) 1 ((Over.forget U).op ⋙ G) E y = 0) :
    ∃ x, amitsur (toFibreProduct p) 0 ((Over.forget U).op ⋙ G) E x = y := by
  have key {Z : C} (a b : Z ⟶ pullback E.unop.hom p)
      (hab : a ≫ pullback.fst _ _ = b ≫ pullback.fst _ _) : G.map a.op y = G.map b.op y := by
    let E' := (fibreProduct p).obj E
    let c : Z ⟶ pullback E'.unop.hom p := pullback.lift a (b ≫ pullback.snd E.unop.hom p) (by
      change a ≫ pullback.snd E.unop.hom p ≫ p = _
      rw [Category.assoc, ← pullback.condition, reassoc_of% hab])
    have h1 := congr_arg (G.map c.op) (sub_eq_zero.1 hy)
    have h2 : c ≫ (toObj (toFibreProduct p) E').unop.left = a := by
      rw [left_toObj_unop]
      exact pullback.lift_fst _ _ _
    have h3 : c ≫ ((fibreProduct p).map (toObj (toFibreProduct p) E)).unop.left = b := by
      refine pullback.hom_ext ?_ ?_
      · refine (Category.assoc _ _ _).trans ((congr_arg (c ≫ ·) (pullback.lift_fst _ _ _)).trans ?_)
        rw [left_toObj_unop]
        exact (pullback.lift_fst_assoc _ _ _ _).trans hab
      · exact (Category.assoc _ _ _).trans ((congr_arg (c ≫ ·) (pullback.lift_snd _ _ _)).trans
          (pullback.lift_snd _ _ _))
    have h4 (f : (unop ((fibreProduct p).obj E')).left ⟶ E'.unop.left) :
        G.map (c ≫ f).op y = G.map c.op (G.map f.op y) :=
      ConcreteCategory.congr_hom (G.map_comp f.op c.op) y
    rw [← h2, ← h3]
    exact (h4 _).trans (h1.trans (h4 _).symm)
  obtain ⟨x, hx, -⟩ := Presieve.isSheafFor_singleton.1
    (isSheafFor_pullback_fst hG hp E.unop.hom) y key
  refine ⟨x, ?_⟩
  rw [← left_toObj_unop] at hx
  exact hx

end Sheaf

variable (J) in
/-- The presheaf `P` has exact Čech complexes `P(U) → P(V) → P(V ×_U V) → ⋯` for the covers of an
object in `A` by an object in `A`. -/
def IsCechAcyclic (A : ObjectProperty C) (P : Cᵒᵖ ⥤ AddCommGrpCat.{u + 1}) : Prop :=
  ∀ ⦃U V : C⦄ (p : V ⟶ U), A U → A V → Sieve.generate (Presieve.singleton p) ∈ J U →
    IsAmitsurExact (toFibreProduct p) ((Over.forget U).op ⋙ P) (op (Over.mk (𝟙 U)))

variable (J) in
/-- Sections of a quotient sheaf over an object in `A` lift on a cover by one object in `A`. -/
structure HasEnoughCovers (A : ObjectProperty C) : Prop where
  pullback {U V W : C} (f : W ⟶ U) (p : V ⟶ U) : A U → A V → A W → A (Limits.pullback f p)
  exists_lift {G H : Sheaf J AddCommGrpCat.{u + 1}} (g : G ⟶ H) [Sheaf.IsLocallySurjective g]
    {U : C} (hU : A U) (s : H.obj.obj (op U)) : ∃ (V : C) (_ : A V) (p : V ⟶ U),
      Sieve.generate (Presieve.singleton p) ∈ J U ∧ ∃ t, g.hom.app _ t = H.obj.map p.op s

variable {A : ObjectProperty C}

/-- The Čech complexes of an injective sheaf are exact. -/
theorem isCechAcyclic_of_injective [HasSheafify J AddCommGrpCat.{u + 1}]
    (I : Sheaf J AddCommGrpCat.{u + 1}) [Injective I] : IsCechAcyclic J A I.obj :=
  fun _ _ _ _ _ hp ↦
  { injective := injective_toFibreProduct I.property hp _
    exists_eq q _ hy :=
      have : Injective ((sheafToPresheaf J AddCommGrpCat.{u + 1}).obj I) :=
        Injective.injective_of_adjoint (sheafificationAdjunction J AddCommGrpCat.{u + 1}) I
      exists_amitsur_eq_of_injective (P := (sheafToPresheaf J AddCommGrpCat.{u + 1}).obj I) q hy }

section ShortExact

variable [HasSheafify J AddCommGrpCat.{u + 1}] {S : ShortComplex (Sheaf J AddCommGrpCat.{u + 1})}
  (hS : S.ShortExact)

include hS

omit [HasPullbacks C] in
/-- The first map of a short exact sequence of sheaves is injective on sections. -/
lemma injective_app_f (E : Cᵒᵖ) : Function.Injective (S.f.hom.app E) := by
  have := hS.mono_f
  have := (sheafToPresheaf J AddCommGrpCat.{u + 1} ⋙ (evaluation _ _).obj E).map_mono S.f
  exact (AddCommGrpCat.mono_iff_injective _).1 this

omit [HasPullbacks C] in
/-- The sections that vanish in the quotient sheaf are the sections of the subsheaf. -/
lemma app_g_eq_zero_iff (E : Cᵒᵖ) (x : S.X₂.obj.obj E) :
    S.g.hom.app E x = 0 ↔ ∃ y, S.f.hom.app E y = x := by
  let G := sheafToPresheaf J AddCommGrpCat.{u + 1} ⋙ (evaluation _ _).obj E
  have := hS.mono_f
  have h : (S.map G).Exact :=
    ShortComplex.exact_of_f_is_kernel _ (isLimitForkMapOfIsLimit' G S.zero hS.fIsKernel)
  refine ⟨(ShortComplex.ab_exact_iff _).1 h x, ?_⟩
  rintro ⟨y, rfl⟩
  exact ConcreteCategory.congr_hom (S.map G).zero y

variable (hA : HasEnoughCovers J A) (h₁ : IsCechAcyclic J A S.X₁.obj)

include hA h₁

/-- Sections of the quotient by a sheaf with exact Čech complexes lift. -/
theorem surjective_app_g [J.WEqualsLocallyBijective AddCommGrpCat.{u + 1}] {U : C} (hU : A U) :
    Function.Surjective (S.g.hom.app (op U)) := by
  intro s
  have := hS.epi_g
  have : Sheaf.IsLocallySurjective S.g := (Sheaf.isLocallySurjective_iff_epi' _ _).2 this
  obtain ⟨V, hV, p, hp, t, ht⟩ := hA.exists_lift S.g hU s
  let F : Sheaf J AddCommGrpCat.{u + 1} ⥤ (Over U)ᵒᵖ ⥤ AddCommGrpCat.{u + 1} :=
    sheafToPresheaf J _ ⋙ (Functor.whiskeringLeft _ _ _).obj (Over.forget U).op
  refine exists_app_eq_of_app_eq_map (i := F.map S.f) (p := F.map S.g)
    (fun E ↦ injective_app_f hS _) (fun E x ↦ app_g_eq_zero_iff hS _ x) (h₁ p hU hV hp)
    (exists_amitsur_zero_eq S.X₂.property hp) (injective_toFibreProduct S.X₃.property hp _)
    (t := S.X₂.obj.map (pullback.snd (𝟙 U) p).op t) ?_
  refine (NatTrans.naturality_apply S.g.hom (pullback.snd (𝟙 U) p).op t).trans ?_
  exact (congr_arg _ ht).trans (map_toObj_toFibreProduct S.X₃.obj p s).symm

/-- A short exact sequence of sheaves that starts with exact Čech complexes is exact on the fibre
products of objects in `A`. -/
lemma isShortExactAt_power [J.WEqualsLocallyBijective AddCommGrpCat.{u + 1}] {U V : C} (p : V ⟶ U)
    (hU : A U) (hV : A V) (q : ℕ) :
    IsShortExactAt (Functor.whiskerLeft (Over.forget U).op S.f.hom)
      (Functor.whiskerLeft (Over.forget U).op S.g.hom)
        (power (fibreProduct p) (op (Over.mk (𝟙 U))) q) := by
  have h : A (power (fibreProduct p) (op (Over.mk (𝟙 U))) q).unop.left := by
    induction q with
    | zero => exact hU
    | succ q ih => exact hA.pullback _ _ hU hV ih
  exact ⟨injective_app_f hS _, app_g_eq_zero_iff hS _, surjective_app_g hS hA h₁ h⟩

/-- The quotient of a sheaf with exact Čech complexes by another one has them too. -/
theorem IsCechAcyclic.of_shortExact [J.WEqualsLocallyBijective AddCommGrpCat.{u + 1}]
    (h₂ : IsCechAcyclic J A S.X₂.obj) : IsCechAcyclic J A S.X₃.obj := fun _ _ p hU hV hp ↦
  .of_shortExact₃ (isShortExactAt_power hS hA h₁ p hU hV) (h₁ p hU hV hp) (h₂ p hU hV hp)

/-- An extension of sheaves with exact Čech complexes has them too. -/
theorem IsCechAcyclic.of_shortExact₂ [J.WEqualsLocallyBijective AddCommGrpCat.{u + 1}]
    (h₃ : IsCechAcyclic J A S.X₃.obj) : IsCechAcyclic J A S.X₂.obj := fun _ _ p hU hV hp ↦
  .of_shortExact₂ (isShortExactAt_power hS hA h₁ p hU hV) (h₁ p hU hV hp) (h₃ p hU hV hp)

end ShortExact

section Module

variable {R : Sheaf J RingCat.{u + 1}} [HasSheafify J AddCommGrpCat.{u + 1}]
  [J.WEqualsLocallyBijective AddCommGrpCat.{u + 1}]

/-- The Čech complexes of an injective sheaf of modules are exact. -/
theorem isCechAcyclic_of_injective_module (I : SheafOfModules.{u + 1} R) [Injective I] :
    IsCechAcyclic J A I.val.presheaf := fun _ _ _ _ _ hp ↦
  { injective := injective_toFibreProduct I.isSheaf hp _
    exists_eq q _ hy :=
      let F := SheafOfModules.forget R ⋙ PresheafOfModules.restrictScalars (𝟙 R.obj)
      have : Injective (F.obj I) :=
        Injective.injective_of_adjoint (PresheafOfModules.sheafificationAdjunction (𝟙 R.obj)) I
      exists_amitsur_eq_of_injective_module (F.obj I) q hy }

omit [HasPullbacks C] in
/-- The underlying sequence of abelian sheaves of a short exact sequence of sheaves of modules. -/
theorem shortExact_toSheaf {S : ShortComplex (SheafOfModules.{u + 1} R)} (hS : S.ShortExact) :
    (S.map (SheafOfModules.toSheaf R)).ShortExact := by
  have := hS.mono_f
  have := hS.epi_g
  have : Epi (S.map (SheafOfModules.toSheaf R)).g := epi_toSheaf_map S.g
  have : Mono (S.map (SheafOfModules.toSheaf R)).f := (SheafOfModules.toSheaf R).map_mono S.f
  exact { exact := ShortComplex.exact_of_f_is_kernel _
            (isLimitForkMapOfIsLimit' (SheafOfModules.toSheaf R) S.zero hS.fIsKernel) }

end Module

end ComparisonTheorems.GeometricCanonicalBasis
