import Canon.InfinityCat.CorrespondenceFamily

/-!
# Maps into a family on correspondences

A map into a family on correspondences over a map to the category of operators is the same as a
section on the points over the parts of each chain, compatible with restriction.

## Main definitions and results

* `LanglandsTheory.valueOver`: the sections of a map into the family.
* `LanglandsTheory.toCorrespondenceFamily`: the map of a compatible system of sections.
* `LanglandsTheory.eq_of_valueOver_eq`: maps with the same sections are equal.
-/

universe w

open CategoryTheory Limits Simplicial Opposite InfinityCat MonoidalCategory

noncomputable section

namespace LanglandsTheory

variable {O : Type w} [Category.{0} O] {π : O ⥤ FinPtd.{w}} {B E W T T' : SSet.{w}}
  {ω : W ⟶ nerve (Operation π)} {β : W ⟶ B} {p : E ⟶ B ⊗ NFin.{w}}

/-- A section on the points over the parts of a chain, transported to an equal chain. -/
abbrev castChain {n : ℕ} {σ σ' : ComposableArrows O n} (e : σ = σ') :
    partPoints ω σ ⟶ partPoints ω σ' :=
  eqToHom (congrArg (fun τ => partPoints ω τ) e)

section

variable (h : T ⟶ correspondenceFamily ω β p) {q : T ⟶ nerve O}
  (hq : h ≫ correspondenceFamily.proj ω β p = q) {d : SimplexCategoryᵒᵖ}

include hq in
/-- The chain of a value of a map over `q`. -/
theorem chain_eq (t : T.obj d) :
    ((h.app d t) : CorrespondenceSimplex ω β p d).1 = q.app d t :=
  show (correspondenceFamily.proj ω β p).app d (h.app d t) = q.app d t from
    ConcreteCategory.congr_hom (NatTrans.congr_app hq d) t

/-- The section of a map over `q` at a simplex. -/
def valueOver (t : T.obj d) : partPoints ω (q.app d t) ⟶ E :=
  castChain (chain_eq h hq t).symm ≫ (h.app d t : CorrespondenceSimplex ω β p d).2.1

/-- The value of a map is given by its section. -/
theorem app_eq_valueOver (t : T.obj d) :
    ∃ hs, h.app d t = (⟨q.app d t, valueOver h hq t, hs⟩ : CorrespondenceSimplex ω β p d) := by
  have key : ∀ (x : CorrespondenceSimplex ω β p d) (σ : ComposableArrows O d.unop.len)
      (e : σ = x.1), ∃ hs, x = ⟨σ, castChain e ≫ x.2.1, hs⟩ := by
    rintro ⟨σ, s, hs⟩ σ' (rfl : σ' = σ)
    exact ⟨(Category.id_comp s).symm ▸ hs,
      congrArg (Sigma.mk _) (Subtype.ext (Category.id_comp s).symm)⟩
  exact key _ _ (chain_eq h hq t).symm

/-- The values are sections. -/
theorem isCorrespondenceSection_valueOver (t : T.obj d) :
    IsCorrespondenceSection ω β p (q.app d t) (valueOver h hq t) :=
  (app_eq_valueOver h hq t).choose

/-- The values restrict to the values at faces and degeneracies. -/
theorem restrict_valueOver {d' : SimplexCategoryᵒᵖ} (θ : d ⟶ d') (t : T.obj d)
    (e : (q.app d t).whiskerLeft θ.unop.toOrderHom.monotone.functor = q.app d' (T.map θ t)) :
    partPoints.restrict ω (q.app d t) θ.unop.toOrderHom ≫ valueOver h hq t =
      castChain e ≫ valueOver h hq (T.map θ t) := by
  obtain ⟨_, hx⟩ := app_eq_valueOver h hq t
  obtain ⟨_, hx'⟩ := app_eq_valueOver h hq (T.map θ t)
  have hnat := hx'.symm.trans ((NatTrans.naturality_apply h θ t).trans (congrArg _ hx))
  obtain ⟨e₁, e₂⟩ := Sigma.mk.inj_iff.1 hnat
  have key : ∀ {σ σ' : ComposableArrows O d'.unop.len} (e : σ = σ')
      (u : {s : partPoints ω σ ⟶ E // IsCorrespondenceSection ω β p σ s})
      (v : {s : partPoints ω σ' ⟶ E // IsCorrespondenceSection ω β p σ' s}),
      HEq v u → u.1 = castChain e ≫ v.1 := by
    intro σ σ' e u v huv
    subst e
    obtain rfl := eq_of_heq huv
    exact (Category.id_comp _).symm
  exact key e ⟨_, (isCorrespondenceSection_valueOver h hq t).restrict ω β p _⟩ _ e₂

/-- The section of a composite is the section at the image. -/
theorem valueOver_comp (g : T' ⟶ T) {q' : T' ⟶ nerve O}
    (hq' : (g ≫ h) ≫ correspondenceFamily.proj ω β p = q') (t : T'.obj d)
    (e : q'.app d t = q.app d (g.app d t)) :
    valueOver (g ≫ h) hq' t = castChain e ≫ valueOver h hq (g.app d t) := by
  simp only [valueOver, ← Category.assoc, castChain, eqToHom_trans]
  rfl

end

/-- **The map to the family of a compatible system of sections.** -/
def toCorrespondenceFamily (q : T ⟶ nerve O)
    (s : ∀ (d : SimplexCategoryᵒᵖ) (t : T.obj d), partPoints ω (q.app d t) ⟶ E)
    (hs : ∀ d t, IsCorrespondenceSection ω β p (q.app d t) (s d t))
    (hnat : ∀ (d d' : SimplexCategoryᵒᵖ) (θ : d ⟶ d') (t : T.obj d)
      (e : (q.app d t).whiskerLeft θ.unop.toOrderHom.monotone.functor = q.app d' (T.map θ t)),
      partPoints.restrict ω (q.app d t) θ.unop.toOrderHom ≫ s d t =
        castChain e ≫ s d' (T.map θ t)) :
    T ⟶ correspondenceFamily ω β p where
  app d := ↾fun t => ⟨q.app d t, s d t, hs d t⟩
  naturality d d' θ := by
    refine ConcreteCategory.hom_ext _ _ fun t => ?_
    have e : (q.app d t).whiskerLeft θ.unop.toOrderHom.monotone.functor =
        q.app d' (T.map θ t) :=
      (NatTrans.naturality_apply q θ t).symm
    exact (CorrespondenceSimplex.ext ω β p (x := ⟨_, _, (hs d t).restrict ω β p θ.unop.toOrderHom⟩)
      (y := ⟨q.app d' (T.map θ t), s d' _, hs d' _⟩) e (hnat d d' θ t e)).symm

section

variable (q : T ⟶ nerve O)
  (s : ∀ (d : SimplexCategoryᵒᵖ) (t : T.obj d), partPoints ω (q.app d t) ⟶ E)
  (hs : ∀ d t, IsCorrespondenceSection ω β p (q.app d t) (s d t))
  (hnat : ∀ (d d' : SimplexCategoryᵒᵖ) (θ : d ⟶ d') (t : T.obj d)
    (e : (q.app d t).whiskerLeft θ.unop.toOrderHom.monotone.functor = q.app d' (T.map θ t)),
    partPoints.restrict ω (q.app d t) θ.unop.toOrderHom ≫ s d t =
      castChain e ≫ s d' (T.map θ t))

/-- It lies over `q`. -/
theorem toCorrespondenceFamily_proj :
    toCorrespondenceFamily q s hs hnat ≫ correspondenceFamily.proj ω β p = q :=
  rfl

/-- Its sections are the given ones. -/
theorem valueOver_toCorrespondenceFamily {d : SimplexCategoryᵒᵖ} (t : T.obj d) :
    valueOver (toCorrespondenceFamily q s hs hnat) (toCorrespondenceFamily_proj q s hs hnat) t =
      s d t :=
  Category.id_comp _

end

/-- Maps over the same map with the same sections are equal. -/
theorem eq_of_valueOver_eq {h h' : T ⟶ correspondenceFamily ω β p} {q : T ⟶ nerve O}
    (hq : h ≫ correspondenceFamily.proj ω β p = q) (hq' : h' ≫ correspondenceFamily.proj ω β p = q)
    (H : ∀ (d : SimplexCategoryᵒᵖ) (t : T.obj d), valueOver h hq t = valueOver h' hq' t) :
    h = h' := by
  refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun t => ?_
  obtain ⟨_, hx⟩ := app_eq_valueOver h hq t
  obtain ⟨_, hx'⟩ := app_eq_valueOver h' hq' t
  exact hx.trans ((congrArg (Sigma.mk (q.app d t)) (Subtype.ext (H d t))).trans hx'.symm)

end LanglandsTheory
