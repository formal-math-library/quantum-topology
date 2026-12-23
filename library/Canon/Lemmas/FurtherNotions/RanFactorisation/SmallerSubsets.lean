import Canon.Lemmas.LanglandsSpectral.SL.Ran.RanRestriction
import Canon.Lemmas.FurtherNotions.RanRepresentations.SpreadOver
import Canon.Lemmas.SatakeTheory.Tori.Localisation.ReadTuples

/-!
# Restriction of the prestack over the Ran space to smaller subsets

A point of the prestack `W_Ran` is a finite subset of a curve with a map to `W` from the de Rham
stack of its formal neighbourhood.  It restricts to smaller finite subsets, and this restriction is
determined by the values at points in the graphs of the smaller one.

## Main definitions and results

* `FurtherNotions.IsRestriction`: one family of points restricts another one, with
  `FurtherNotions.IsRestriction.unique`.
* `FurtherNotions.spreadOver.shrink`: the restriction along a map of families of finite subsets, with
  `FurtherNotions.spreadOver.shrink_id` and `FurtherNotions.spreadOver.shrink_comp`.
-/

universe u

open CategoryTheory AlgebraicGeometry Limits Simplicial Opposite MonoidalCategory
  CartesianMonoidalCategory InfinityCat InfinityCat.mappingFibration DerivedGeometry
  LanglandsStatement LanglandsSpectral SSet.ArrowRetraction

noncomputable section

namespace FurtherNotions

variable {k : Type u} [Field k] (X : Over (Spec (CommRingCat.of k))) (W : Prestack k)
  {K M : SSet.{u + 1}}

variable {X} in
/-- Points in the graphs of finite subsets agree if the subsets and the points do. -/
theorem ranIncidence_hom_ext {f g : K ⟶ (ranIncidence X).left}
    (h₁ : f ≫ (ranIncidence X).hom = g ≫ (ranIncidence X).hom)
    (h₂ : f ≫ (ranIncidencePoint X).left = g ≫ (ranIncidencePoint X).left) : f = g := by
  refine SatakeTheory.deRham_hom_ext (F := (markedInGraphs X).toFunctor) ?_ fun v => ?_
  · have h := congrArg (· ≫ (Prestack.ranSpace X).proj) h₁
    exact h
  · obtain ⟨a, ha⟩ : ∃ a, nerveEquiv
      ((f ≫ SatakeTheory.deRhamElements (markedInGraphs X).toFunctor).app _ v) = a := ⟨_, rfl⟩
    obtain ⟨b, hb⟩ : ∃ a, nerveEquiv
      ((g ≫ SatakeTheory.deRhamElements (markedInGraphs X).toFunctor).app _ v) = a := ⟨_, rfl⟩
    have e₁ : (⟨a.1, a.2.1.1⟩ : (finiteSubsets (Prestack.algebraPoints X)).Elements) =
        ⟨b.1, b.2.1.1⟩ := by
      subst ha hb
      exact congrArg (fun h : K ⟶ (Prestack.ranSpace X).points =>
        nerveEquiv ((h ≫ SatakeTheory.deRhamElements _).app _ v)) h₁
    have e₂ : (⟨a.1, a.2.1.2 PUnit.unit⟩ : (Prestack.algebraPoints X).Elements) =
        ⟨b.1, b.2.1.2 PUnit.unit⟩ := by
      subst ha hb
      exact congrArg (fun h : K ⟶ (schemeDeRham X).points =>
        nerveEquiv ((h ≫ SatakeTheory.deRhamElements _).app _ v)) h₂
    refine ha.trans (Eq.trans ?_ hb.symm)
    obtain ⟨R, ⟨S, y⟩, hy⟩ := a
    obtain ⟨R', ⟨S', y'⟩, hy'⟩ := b
    obtain ⟨rfl, hS⟩ := Sigma.mk.inj e₁
    exact congrArg (Sigma.mk R) (Subtype.ext (Prod.ext (eq_of_heq hS)
      (funext fun _ => eq_of_heq (Sigma.mk.inj e₂).2)))

variable {X} in
/-- Triples of points in graphs agree if their points, their arrows of algebras and their points of
the curve do. -/
theorem ranTriples_hom_ext {τ : K ⟶ (Prestack.ranSpace X).points}
    {a b : M ⟶ arrowTriples τ (ranIncidence X).hom}
    (h₁ : a ≫ triplePoint τ _ = b ≫ triplePoint τ _)
    (h₂ : a ≫ tripleArrow τ _ ≫ (ihom Δ[1]).map (Prestack.ranSpace X).proj =
      b ≫ tripleArrow τ _ ≫ (ihom Δ[1]).map (Prestack.ranSpace X).proj)
    (h₃ : a ≫ tripleEnd τ _ ≫ (ranIncidencePoint X).left =
      b ≫ tripleEnd τ _ ≫ (ranIncidencePoint X).left) : a = b := by
  have h : a ≫ tripleArrow τ _ = b ≫ tripleArrow τ _ := by
    refine (Prestack.isDiscreteLeftFibration_functorDeRham _).arrows_hom_ext ?_ ?_
    · have e (c : M ⟶ arrowTriples τ (ranIncidence X).hom) :
          (c ≫ tripleArrow τ _) ≫ source _ = (c ≫ triplePoint τ _) ≫ τ :=
        (Category.assoc _ _ _).trans ((congrArg (c ≫ ·) (triplePoint_comp τ _).symm).trans
          (Category.assoc _ _ _).symm)
      exact (e a).trans ((congrArg (· ≫ τ) h₁).trans (e b).symm)
    · exact (Category.assoc _ _ _).trans (h₂.trans (Category.assoc _ _ _).symm)
  refine triples_ext h₁ h (ranIncidence_hom_ext ?_ ?_)
  · rw [Category.assoc, Category.assoc, ← tripleArrow_comp, ← Category.assoc, h, Category.assoc]
  · exact (Category.assoc _ _ _).trans (h₃.trans (Category.assoc _ _ _).symm)

section Values

variable {X W} {τ : K ⟶ (Prestack.ranSpace X).points} {f g : K ⟶ (ranSpread X W).points}

/-- The values at the points in graphs of a family of points of the prestack over the Ran space. -/
def graphValues (f : K ⟶ (ranSpread X W).points)
    (h : f ≫ Prestack.Hom.points (ranSpreadProj X W) = τ) :
    arrowTriples τ (ranIncidence X).hom ⟶ W.points :=
  adjunctMap (Over.homMk f h :
    Over.mk τ ⟶ mappingFibration (ranIncidence X) (targetOverRan X W)) ≫ pullback.fst _ _

/-- Families of points agree if their values do. -/
theorem graphValues_ext (hf : f ≫ Prestack.Hom.points (ranSpreadProj X W) = τ)
    (hg : g ≫ Prestack.Hom.points (ranSpreadProj X W) = τ)
    (h : graphValues f hf = graphValues g hg) : f = g :=
  congrArg CommaMorphism.left (hom_ext_adjunctMap (pullback.hom_ext h
    ((adjunctMap_hom _).trans (adjunctMap_hom _).symm)) : (Over.homMk f hf :
      Over.mk τ ⟶ mappingFibration (ranIncidence X) (targetOverRan X W)) = Over.homMk g hg)

/-- The second family of points restricts the first one to smaller finite subsets. -/
structure IsRestriction (f f' : K ⟶ (ranSpread X W).points) : Prop where
  /-- The points in graphs, and their values. -/
  exists_triples {τ τ' : K ⟶ (Prestack.ranSpace X).points}
    (h : f ≫ Prestack.Hom.points (ranSpreadProj X W) = τ)
    (h' : f' ≫ Prestack.Hom.points (ranSpreadProj X W) = τ') :
    ∃ c : arrowTriples τ' (ranIncidence X).hom ⟶ arrowTriples τ _,
      c ≫ triplePoint _ _ = triplePoint _ _ ∧
      c ≫ tripleArrow _ _ ≫ (ihom Δ[1]).map (Prestack.ranSpace X).proj =
        tripleArrow _ _ ≫ (ihom Δ[1]).map (Prestack.ranSpace X).proj ∧
      c ≫ tripleEnd _ _ ≫ (ranIncidencePoint X).left =
        tripleEnd _ _ ≫ (ranIncidencePoint X).left ∧
      graphValues f' h' = c ≫ graphValues f h

namespace IsRestriction

variable {f f₁ f₂ f₃ : K ⟶ (ranSpread X W).points}

theorem trans (h₁ : IsRestriction f₁ f₂) (h₂ : IsRestriction f₂ f₃) : IsRestriction f₁ f₃ where
  exists_triples e e' := by
    obtain ⟨c, h, h', h'', hv⟩ := h₁.exists_triples e rfl
    obtain ⟨d, k, k', k'', kv⟩ := h₂.exists_triples rfl e'
    exact ⟨d ≫ c, (Category.assoc _ _ _).trans ((congrArg (d ≫ ·) h).trans k),
      (Category.assoc _ _ _).trans ((congrArg (d ≫ ·) h').trans k'),
      (Category.assoc _ _ _).trans ((congrArg (d ≫ ·) h'').trans k''),
      kv.trans ((congrArg (d ≫ ·) hv).trans (Category.assoc _ _ _).symm)⟩

variable (f) in
theorem refl : IsRestriction f f where
  exists_triples := by
    rintro _ _ rfl rfl
    exact ⟨𝟙 _, Category.id_comp _, Category.id_comp _, Category.id_comp _,
      (Category.id_comp _).symm⟩

/-- **Restrictions to the same finite subsets agree.** -/
theorem unique (h₁ : IsRestriction f f₁) (h₂ : IsRestriction f f₂)
    (h : f₁ ≫ Prestack.Hom.points (ranSpreadProj X W) =
      f₂ ≫ Prestack.Hom.points (ranSpreadProj X W)) : f₁ = f₂ := by
  obtain ⟨c, c₁, c₂, c₃, hc⟩ := h₁.exists_triples rfl h
  obtain ⟨d, d₁, d₂, d₃, hd⟩ := h₂.exists_triples rfl rfl
  obtain rfl : c = d := ranTriples_hom_ext (c₁.trans d₁.symm) (c₂.trans d₂.symm) (c₃.trans d₃.symm)
  exact graphValues_ext h rfl (hc.trans hd.symm)

end IsRestriction

/-- Restriction to a smaller family of finite subsets is a restriction. -/
theorem isRestriction_spreadRestrict {N : CommAlgCat.{u} k ⥤ Type u}
    {α β : N ⟶ finiteSubsets (Prestack.algebraPoints X)} (h : ∀ R n, (α.app R n).1 ⊆ (β.app R n).1)
    (g : K ⟶ pullback (Prestack.Hom.points (ranSpreadProj X W))
      (Prestack.Hom.points (familyMap X β))) :
    IsRestriction (g ≫ pullback.fst _ _) (g ≫ spreadRestrict X W α β h) := by
  refine ⟨fun {τ τ'} e e' => ?_⟩
  obtain rfl : τ = (g ≫ pullback.snd _ _) ≫ Prestack.Hom.points (familyMap X β) := e.symm.trans
    ((Category.assoc _ _ _).trans ((congrArg (g ≫ ·) pullback.condition).trans
      (Category.assoc _ _ _).symm))
  obtain rfl : τ' = (g ≫ pullback.snd _ _) ≫ Prestack.Hom.points (familyMap X α) := e'.symm.trans
    ((Category.assoc _ _ _).trans ((congrArg (g ≫ ·) (spreadRestrict_proj X W α β h)).trans
      (Category.assoc _ _ _).symm))
  let σ := g ≫ pullback.snd (Prestack.Hom.points (ranSpreadProj X W))
    (Prestack.Hom.points (familyMap X β))
  let s := isDiscreteLeftFibration_familyMap X α
  refine ⟨mappingFibration.changeTriples s (incidenceInclusion X α β h)
    (incidenceInclusion_hom X α β h) σ, triplesLift_point _ _ _ _ _ _ _, ?_, ?_, ?_⟩
  · refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
      (triplesLift_arrow _ _ _ _ _ _ _)).trans (Eq.trans ?_ (congrArg (· ≫ _)
        (mappingFibration.changeArrow_map s σ))))
    refine (Category.assoc _ _ _).trans (Eq.trans (congrArg (_ ≫ ·) ?_) (Category.assoc _ _ _).symm)
    exact ((ihom Δ[1]).map_comp _ _).symm.trans ((congrArg (ihom Δ[1]).map
      ((Prestack.Hom.points_proj (familyMap X β)).trans
        (Prestack.Hom.points_proj (familyMap X α)).symm)).trans ((ihom Δ[1]).map_comp _ _))
  · refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
      (triplesLift_end _ _ _ _ _ _ _)).trans ((Category.assoc _ _ _).trans
        ((congrArg (_ ≫ ·) (incidenceInclusion_point X α β h)).trans ?_)))
    exact pullback.lift_fst_assoc _ _ _ _
  · exact mappingFibration.adjunctMap_comp_change (π := (Prestack.ranSpace X).proj) (W₀ := W.obj) s
      _ _ _ σ (Over.homMk (g ≫ pullback.fst _ _) e) (Over.homMk g (Category.assoc _ _ _).symm)
      rfl rfl

end Values

namespace spreadOver

variable {X} {N N' N'' : CommAlgCat.{u} k ⥤ Type u}
  {β : N ⟶ finiteSubsets (Prestack.algebraPoints X)}
  {β' : N' ⟶ finiteSubsets (Prestack.algebraPoints X)}
  {β'' : N'' ⟶ finiteSubsets (Prestack.algebraPoints X)}

/-- **Restriction to smaller subsets**, along a map of families of finite subsets. -/
def shrink (φ : N ⟶ N') (h : ∀ R n, (β'.app R (φ.app R n)).1 ⊆ (β.app R n).1) :
    spreadOver X W (familyMap X β) ⟶ spreadOver X W (familyMap X β') :=
  lift (ObjectProperty.homMk (Over.homMk (spreadRestrict X W (φ ≫ β') β h)
    (spreadRestrict_algebra X W (φ ≫ β') β h))) (toBase X W _ ≫ (functorDeRham k).map φ)
    (ObjectProperty.hom_ext _ (Over.OverMorphism.ext (spreadRestrict_proj X W (φ ≫ β') β h)))

theorem shrink_toBase (φ : N ⟶ N') (h : ∀ R n, (β'.app R (φ.app R n)).1 ⊆ (β.app R n).1) :
    shrink W φ h ≫ toBase X W _ = toBase X W _ ≫ (functorDeRham k).map φ :=
  lift_toBase _ _ _

theorem isRestriction_shrink (φ : N ⟶ N') (h : ∀ R n, (β'.app R (φ.app R n)).1 ⊆ (β.app R n).1)
    (g : K ⟶ (spreadOver X W (familyMap X β)).points) :
    IsRestriction (g ≫ Prestack.Hom.points (toRan X W _))
      ((g ≫ Prestack.Hom.points (shrink W φ h)) ≫ Prestack.Hom.points (toRan X W _)) := by
  have e : Prestack.Hom.points (shrink W φ h) ≫ Prestack.Hom.points (toRan X W _) =
    spreadRestrict X W (φ ≫ β') β h := pullback.lift_fst _ _ _
  rw [Category.assoc, e]
  exact isRestriction_spreadRestrict (α := φ ≫ β') h g

/-- Maps agree if their index does and both restrict the same points. -/
theorem hom_ext_of_isRestriction {T Y : Prestack k} {t : T ⟶ Prestack.ranSpace X}
    {a b : Y ⟶ spreadOver X W t} {f : Y.points ⟶ (ranSpread X W).points}
    (ha : IsRestriction f (Prestack.Hom.points a ≫ Prestack.Hom.points (toRan X W t)))
    (hb : IsRestriction f (Prestack.Hom.points b ≫ Prestack.Hom.points (toRan X W t)))
    (h : a ≫ toBase X W t = b ≫ toBase X W t) : a = b := by
  refine hom_ext (ObjectProperty.hom_ext _ (Over.OverMorphism.ext (ha.unique hb ?_))) h
  have e (c : Y ⟶ spreadOver X W t) : (Prestack.Hom.points c ≫ Prestack.Hom.points (toRan X W t)) ≫
      Prestack.Hom.points (ranSpreadProj X W) = Prestack.Hom.points (c ≫ toBase X W t) ≫
        Prestack.Hom.points t :=
    congrArg Prestack.Hom.points ((Category.assoc _ _ _).trans
      ((congrArg (c ≫ ·) (toRan_proj X W t)).trans (Category.assoc _ _ _).symm))
  exact (e a).trans ((congrArg (fun c => Prestack.Hom.points c ≫ _) h).trans (e b).symm)

theorem shrink_id {φ : N ⟶ N} (hφ : φ = 𝟙 N)
    (h : ∀ R n, (β.app R (φ.app R n)).1 ⊆ (β.app R n).1) :
    shrink W φ h = 𝟙 (spreadOver X W (familyMap X β)) := by
  subst hφ
  exact hom_ext_of_isRestriction W (isRestriction_shrink W _ h (𝟙 _)) (IsRestriction.refl _)
    ((shrink_toBase W _ h).trans ((congrArg (_ ≫ ·) ((functorDeRham k).map_id N)).trans
      ((Category.comp_id _).trans (Category.id_comp _).symm)))

theorem shrink_comp {φ : N ⟶ N'} {φ' : N' ⟶ N''} {φ'' : N ⟶ N''} (hφ : φ ≫ φ' = φ'')
    (h : ∀ R n, (β'.app R (φ.app R n)).1 ⊆ (β.app R n).1)
    (h' : ∀ R n, (β''.app R (φ'.app R n)).1 ⊆ (β'.app R n).1)
    (h'' : ∀ R n, (β''.app R (φ''.app R n)).1 ⊆ (β.app R n).1) :
    shrink W φ h ≫ shrink W φ' h' = shrink W φ'' h'' := by
  refine hom_ext_of_isRestriction W ((isRestriction_shrink W φ h (𝟙 _)).trans
    (isRestriction_shrink W φ' h' _)) (isRestriction_shrink W φ'' h'' (𝟙 _)) ?_
  refine ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (shrink_toBase W φ' h')).trans
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (shrink_toBase W φ h)).trans
      (Category.assoc _ _ _))))).trans (Eq.trans ?_ (shrink_toBase W _ h'').symm)
  exact congrArg (_ ≫ ·) (((functorDeRham k).map_comp φ φ').symm.trans
    (congrArg (functorDeRham k).map hφ))

end spreadOver

end FurtherNotions

end
