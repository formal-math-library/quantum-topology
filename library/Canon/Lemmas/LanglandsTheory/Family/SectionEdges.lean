import Canon.Lemmas.InfinityCat.CoCartesianFamiliesFibration
import Canon.Lemmas.InfinityCat.CoCartesianInvertibleBase
import Canon.Lemmas.InfinityCat.FamiliesInvertible
import Canon.Lemmas.InfinityCat.InvertibleEdge
import Canon.Lemmas.InfinityCat.Segal.FamilySegal
import Canon.Lemmas.LanglandsSpectral.HK.Family.SectionsPullback

/-!
# The families of objects and edges of sections on a space

An object of the coCartesian sections on a space, with all tuples, is a family on the space over
one pointed set, and an edge is a family on the space times the interval.  Both are determined by
their families and their pointed sets; pullback restricts the families.  An edge over an identity
whose components are coCartesian is invertible.

## Main definitions and results

* `LanglandsTheory.familyAt`, `LanglandsTheory.edgeFamily`: the families.
* `LanglandsTheory.exists_edgeBetween`: edges from families.
* `LanglandsTheory.isIso_homMk_of_coCartesian`: invertible edges.
-/

universe w

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory SSet InfinityCat
  LanglandsSpectral
open SSet.Truncated (HomotopyCategory)

noncomputable section

namespace LanglandsTheory

variable {B E K K' : SSet.{w}} {p : E ⟶ B ⊗ NFin.{w}} {a : K ⟶ B} {a' : K' ⟶ B}

variable (p a) in
/-- The pointed set of an object of sections. -/
abbrev pointedSetAt (y : (sectionsOn p a) _⦋0⦌) : NFin.{w} _⦋0⦌ :=
  (coCartesianSectionsProj p (a ▷ NFin.{w})).app _ y

/-- The family of an object of sections on the space. -/
def familyAt (y : (sectionsOn p a) _⦋0⦌) : K ⟶ E :=
  lift (𝟙 K) (SSet.const y) ≫ familiesMap p (a ▷ NFin.{w})

/-- It lies over the base and the pointed set. -/
theorem familyAt_comp (y : (sectionsOn p a) _⦋0⦌) :
    familyAt y ≫ p = lift a (SSet.const (pointedSetAt p a y)) := by
  rw [familyAt, Category.assoc, familiesMap_comp, lift_whiskerLeft_assoc, SSet.const_comp]
  exact CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp; rfl)

/-- It sends every edge to a coCartesian one. -/
theorem isCoCartesianEdge_familyAt (y : (sectionsOn p a) _⦋0⦌) (e : K _⦋1⦌) :
    IsCoCartesianEdge p ((familyAt y).app _ e) := by
  rw [familyAt, NatTrans.comp_app_apply, lift_id_const_app_one]
  exact isCoCartesianEdge_familiesMap e y

/-- The family of a map out of the point is that of its object. -/
theorem whiskerLeft_yonedaEquiv_symm (y : (sectionsOn p a) _⦋0⦌) :
    K ◁ SSet.yonedaEquiv.symm y ≫ familiesMap p (a ▷ NFin.{w}) = fst _ _ ≫ familyAt y := by
  rw [familyAt, ← Category.assoc]
  refine congrArg (· ≫ familiesMap p _) (CartesianMonoidalCategory.hom_ext _ _ (by simp) ?_)
  rw [whiskerLeft_snd, Category.assoc, lift_snd, SSet.comp_const, SSet.yonedaEquiv_symm_zero,
    SSet.comp_const]

/-- An object of sections is determined by its family and its pointed set. -/
theorem familyAt_ext {y y' : (sectionsOn p a) _⦋0⦌}
    (hn : pointedSetAt p a y = pointedSetAt p a y') (h : familyAt y = familyAt y') : y = y' := by
  refine SSet.yonedaEquiv.symm.injective (coCartesianFamilies_hom_ext ?_ ?_)
  · rw [uncurry_eq_familiesMap, uncurry_eq_familiesMap, whiskerLeft_yonedaEquiv_symm,
      whiskerLeft_yonedaEquiv_symm, h]
  · exact (SSet.yonedaEquiv_symm_comp y _).trans
      ((congrArg _ hn).trans (SSet.yonedaEquiv_symm_comp y' _).symm)

/-- A family over the base and a pointed set with coCartesian edges is that of an object. -/
theorem exists_familyAt_eq (φ : K ⟶ E) (m : NFin.{w} _⦋0⦌) (hφ : φ ≫ p = lift a (SSet.const m))
    (he : ∀ e, IsCoCartesianEdge p (φ.app _ e)) :
    ∃ y : (sectionsOn p a) _⦋0⦌, pointedSetAt p a y = m ∧ familyAt y = φ := by
  obtain ⟨h, h₁, h₂⟩ := exists_hom_coCartesianFamilies (q := p) (g := a ▷ NFin.{w})
    (fst K (Δ[0] : SSet.{w}) ≫ φ) (SSet.yonedaEquiv.symm m) (by
      rw [Category.assoc, hφ]
      refine CartesianMonoidalCategory.hom_ext _ _ (by simp) ?_
      rw [Category.assoc, lift_snd, SSet.comp_const, Category.assoc, whiskerRight_snd,
        whiskerLeft_snd, SSet.yonedaEquiv_symm_zero, SSet.comp_const]) fun e _ => he e
  refine ⟨SSet.yonedaEquiv h, ?_, ?_⟩
  · exact (SSet.yonedaEquiv_comp h _).symm.trans
      ((congrArg SSet.yonedaEquiv h₂).trans (Equiv.apply_symm_apply _ _))
  · have e : fst K (Δ[0] : SSet.{w}) ≫ familyAt (SSet.yonedaEquiv h) = fst _ _ ≫ φ := by
      rw [← whiskerLeft_yonedaEquiv_symm, Equiv.symm_apply_apply, ← uncurry_eq_familiesMap, h₁]
    simpa using lift (𝟙 K) (SSet.stdSimplex.isTerminalObj₀.from K) ≫= e

/-- Pullback restricts the family. -/
theorem familyAt_sectionsPullback (f : K' ⟶ K) (hf : f ≫ a = a') (y : (sectionsOn p a) _⦋0⦌) :
    familyAt ((sectionsPullback p f hf).app _ y) = f ≫ familyAt y := by
  have h : K' ◁ sectionsPullback p f hf ≫ familiesMap p (a' ▷ NFin.{w}) =
      f ▷ (sectionsOn p a) ≫ familiesMap p (a ▷ NFin.{w}) := by
    rw [familiesMap, familiesMap, ← MonoidalClosed.uncurry_natural_left,
      reassoc_of% (sectionsPullback_ι p f hf), whiskerRight_fst, ← Category.assoc,
      MonoidalClosed.uncurry_pre_app]
  rw [familyAt, familyAt, ← SSet.const_comp y (sectionsPullback p f hf),
    ← lift_whiskerLeft, Category.assoc, h, lift_whiskerRight_assoc, Category.id_comp]
  refine (congrArg (· ≫ familiesMap p _) ?_).trans (Category.assoc _ _ _)
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
  · simp
  · rw [lift_snd, Category.assoc, lift_snd, SSet.comp_const]

/-- Pullback keeps the pointed set. -/
theorem pointedSetAt_sectionsPullback (f : K' ⟶ K) (hf : f ≫ a = a')
    (y : (sectionsOn p a) _⦋0⦌) :
    pointedSetAt p a' ((sectionsPullback p f hf).app _ y) = pointedSetAt p a y :=
  ConcreteCategory.congr_hom (NatTrans.congr_app (sectionsPullback_proj p f hf) _) y

/-- The family of an edge of sections on the space times the interval. -/
def edgeFamily (e : (sectionsOn p a) _⦋1⦌) : K ⊗ (Δ[1] : SSet.{w}) ⟶ E :=
  K ◁ SSet.yonedaEquiv.symm e ≫ familiesMap p (a ▷ NFin.{w})

/-- At an end it is the family of that end. -/
theorem lift_const_edgeFamily (e : (sectionsOn p a) _⦋1⦌) (i : Fin 2) :
    lift (𝟙 K) (SSet.const (stdSimplex.obj₀Equiv.symm i)) ≫ edgeFamily e =
      familyAt ((SSet.yonedaEquiv.symm e).app _ (stdSimplex.obj₀Equiv.symm i)) := by
  rw [edgeFamily, familyAt, lift_whiskerLeft_assoc, SSet.const_comp]

/-- The pointed set at an end of a map out of the interval. -/
theorem pointedSetAt_app (e : (sectionsOn p a) _⦋1⦌) (i : Fin 2) :
    pointedSetAt p a ((SSet.yonedaEquiv.symm e).app _ (stdSimplex.obj₀Equiv.symm i)) =
      (SSet.yonedaEquiv.symm ((coCartesianSectionsProj p (a ▷ NFin.{w})).app _ e)).app _
        (stdSimplex.obj₀Equiv.symm i) := by
  rw [pointedSetAt, ← SSet.yonedaEquiv_symm_comp e (coCartesianSectionsProj p (a ▷ NFin.{w})),
    coCartesianSectionsProj, NatTrans.comp_app_apply]
  rfl

/-- An edge of sections is determined by its family and its map of pointed sets. -/
theorem edgeFamily_ext {e e' : (sectionsOn p a) _⦋1⦌}
    (hn : (coCartesianSectionsProj p (a ▷ NFin.{w})).app _ e =
      (coCartesianSectionsProj p (a ▷ NFin.{w})).app _ e')
    (h : edgeFamily e = edgeFamily e') : e = e' := by
  refine SSet.yonedaEquiv.symm.injective (coCartesianFamilies_hom_ext ?_ ?_)
  · rw [uncurry_eq_familiesMap, uncurry_eq_familiesMap]
    exact h
  · exact (SSet.yonedaEquiv_symm_comp e _).trans
      ((congrArg _ hn).trans (SSet.yonedaEquiv_symm_comp e' _).symm)

/-- A family on the space times the interval over a map of pointed sets, with the families of two
objects as its ends, is that of an edge between them. -/
theorem exists_edgeBetween {y z : (sectionsOn p a) _⦋0⦌} (Φ : K ⊗ (Δ[1] : SSet.{w}) ⟶ E)
    (c : (Δ[1] : SSet.{w}) ⟶ NFin.{w}) (hΦ : Φ ≫ p = K ◁ c ≫ a ▷ NFin.{w})
    (h₀ : ι₀ ≫ Φ = familyAt y) (h₁ : ι₁ ≫ Φ = familyAt z)
    (c₀ : c.app _ (stdSimplex.obj₀Equiv.symm 0) = pointedSetAt p a y)
    (c₁ : c.app _ (stdSimplex.obj₀Equiv.symm 1) = pointedSetAt p a z) :
    ∃ e : Edge y z, (coCartesianSectionsProj p (a ▷ NFin.{w})).app _ e.edge = SSet.yonedaEquiv c ∧
      edgeFamily e.edge = Φ := by
  have hends : ∀ (i : Fin 2) (x : (sectionsOn p a) _⦋0⦌),
      lift (𝟙 K) (SSet.const (stdSimplex.obj₀Equiv.symm i)) ≫ Φ = familyAt x →
      ∀ (e : K _⦋1⦌), IsCoCartesianEdge p
        (Φ.app _ (e, (Δ[1] : SSet.{w}).σ 0 (stdSimplex.obj₀Equiv.symm i))) := fun i x hx e => by
    rw [← lift_id_const_app_one, ← NatTrans.comp_app_apply, hx]
    exact isCoCartesianEdge_familyAt x e
  obtain ⟨h, hh₁, hh₂⟩ := exists_hom_coCartesianFamilies (q := p) (g := a ▷ NFin.{w}) Φ c hΦ
    fun e v => by
      obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective v
      fin_cases i
      exacts [hends 0 y h₀ e, hends 1 z h₁ e]
  rw [uncurry_eq_familiesMap] at hh₁
  have hΦ' : edgeFamily (SSet.yonedaEquiv h) = Φ := by
    rw [edgeFamily, Equiv.symm_apply_apply]
    exact hh₁
  have hc : (coCartesianSectionsProj p (a ▷ NFin.{w})).app _ (SSet.yonedaEquiv h) =
      SSet.yonedaEquiv c :=
    (SSet.yonedaEquiv_comp h _).symm.trans (congrArg SSet.yonedaEquiv hh₂)
  have hend : ∀ (i : Fin 2) (x : (sectionsOn p a) _⦋0⦌),
      c.app _ (stdSimplex.obj₀Equiv.symm i) = pointedSetAt p a x →
      lift (𝟙 K) (SSet.const (stdSimplex.obj₀Equiv.symm i)) ≫ Φ = familyAt x →
      (SSet.yonedaEquiv.symm (SSet.yonedaEquiv h)).app _ (stdSimplex.obj₀Equiv.symm i) = x := by
    intro i x hc' hx
    refine familyAt_ext ?_ ?_
    · rw [pointedSetAt_app, hc, Equiv.symm_apply_apply]
      exact hc'
    · rw [← lift_const_edgeFamily, hΦ', hx]
  exact ⟨Edge.mk (SSet.yonedaEquiv h)
    ((yonedaEquiv_symm_app_zero _).symm.trans (hend 0 y c₀ h₀))
    ((yonedaEquiv_symm_app_one _).symm.trans (hend 1 z c₁ h₁)), hc, hΦ'⟩

/-- An edge of sections over an identity with coCartesian components is invertible. -/
theorem isIso_homMk_of_coCartesian [Quasicategory B] (hp : InnerFibration p)
    {y z : (sectionsOn p a) _⦋0⦌} (e : Edge y z) {m : NFin.{w} _⦋0⦌}
    (he : (coCartesianSectionsProj p (a ▷ NFin.{w})).app _ e.edge = NFin.{w}.σ 0 m)
    (h : ∀ v : K _⦋0⦌, IsCoCartesianEdge p
      ((edgeFamily e.edge).app _ (K.σ 0 v, SSet.yonedaEquiv (𝟙 Δ[1])))) :
    IsIso (HomotopyCategory.homMk e.toTruncated) := by
  have := hp
  have := quasicategory_tensor_NFin B
  have : Quasicategory NFin.{w} := inferInstanceAs (Quasicategory (nerve FinPtd.{w}))
  have : Quasicategory E := quasicategory_of_innerFibration p
  have := quasicategory_coCartesianSections_of_innerFibration p (a ▷ NFin.{w})
  refine (SSet.isInvertibleEdge_iff_isIso_homMk e).1
    (isInvertibleEdge_coCartesianFamilies_of_forall e he fun v => ?_)
  have hv : (edgeFamily e.edge).app _ (K.σ 0 v, SSet.yonedaEquiv (𝟙 Δ[1])) =
      (lift (SSet.const v) (𝟙 _) ≫ familiesMap p (a ▷ NFin.{w})).app _ e.edge := by
    refine congrArg ((familiesMap p (a ▷ NFin.{w})).app _) (Prod.ext ?_ ?_)
    · exact (const_app_one (A := (sectionsOn p a)) v e.edge).symm
    · exact yonedaEquiv_symm_app_id e.edge
  refine (congrArg E.IsInvertibleEdge hv).mp ?_
  refine IsCoCartesianEdge.isInvertibleEdge_of_base hp (Edge.mk' _) (h v) ?_
  have hbase : p.app _ ((edgeFamily e.edge).app _ (K.σ 0 v, SSet.yonedaEquiv (𝟙 Δ[1]))) =
      ((B ⊗ NFin.{w}).σ 0 ((a.app _ v, m) : (B ⊗ NFin.{w}) _⦋0⦌)) := by
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app (familiesMap_comp) _) _).trans ?_
    refine Prod.ext (σ_naturality_apply a 0 v) ?_
    refine Eq.trans ?_ he
    exact congrArg ((coCartesianSectionsProj p (a ▷ NFin.{w})).app _)
      (yonedaEquiv_symm_app_id e.edge)
  refine (congrArg (fun b => (B ⊗ NFin.{w}).IsInvertibleEdge b) hbase).mpr ?_
  exact ⟨(Edge.InvStruct.invStructId _).ofEq rfl⟩

/-- The pullbacks of an object along the ends of a homotopy over the base are joined by an
invertible edge whose family is the object on the homotopy. -/
theorem exists_edge_of_homotopy [Quasicategory B] (hp : InnerFibration p)
    (G : K ⊗ (Δ[1] : SSet.{w}) ⟶ K') (hG : G ≫ a' = fst _ _ ≫ a) {f₀ f₁ : K ⟶ K'}
    (hf₀ : f₀ ≫ a' = a) (hf₁ : f₁ ≫ a' = a) (e₀ : ι₀ ≫ G = f₀) (e₁ : ι₁ ≫ G = f₁)
    (y : (sectionsOn p a') _⦋0⦌) :
    ∃ e : Edge ((sectionsPullback p f₀ hf₀).app _ y) ((sectionsPullback p f₁ hf₁).app _ y),
      (coCartesianSectionsProj p (a ▷ NFin.{w})).app _ e.edge =
        SSet.yonedaEquiv (SSet.const (pointedSetAt p a' y) : (Δ[1] : SSet.{w}) ⟶ NFin.{w}) ∧
      edgeFamily e.edge = G ≫ familyAt y ∧ IsIso (HomotopyCategory.homMk e.toTruncated) := by
  obtain ⟨e, he, heΦ⟩ := exists_edgeBetween (p := p) (a := a)
    (y := (sectionsPullback p f₀ hf₀).app _ y) (z := (sectionsPullback p f₁ hf₁).app _ y)
    (G ≫ familyAt y) (SSet.const (pointedSetAt p a' y))
    (by
      rw [Category.assoc, familyAt_comp, comp_lift, hG, SSet.comp_const]
      refine CartesianMonoidalCategory.hom_ext _ _ (by simp) ?_
      simp [SSet.comp_const])
    (by rw [familyAt_sectionsPullback, reassoc_of% e₀])
    (by rw [familyAt_sectionsPullback, reassoc_of% e₁])
    (by rw [pointedSetAt_sectionsPullback]; simp)
    (by rw [pointedSetAt_sectionsPullback]; simp)
  refine ⟨e, he, heΦ, isIso_homMk_of_coCartesian hp e (m := pointedSetAt p a' y)
    (he.trans (const_app_one (A := (Δ[1] : SSet.{w})) (pointedSetAt p a' y)
      (SSet.yonedaEquiv (𝟙 _)))) fun v => ?_⟩
  rw [heΦ]
  exact isCoCartesianEdge_familyAt y (G.app _ _)

end LanglandsTheory
