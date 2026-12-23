import Canon.Lemmas.InfinityCat.PathFibreProduct.RigidifiedFibreMap
import Canon.Lemmas.InfinityCat.RelativeFibre

/-!
# Surjectivity on relative fibres of composites

A composite of maps of left fibrations is onto on the components of relative fibres at a point when
both factors are, and then so is its second factor at the image of the point.

## Main results

* `LanglandsSpectral.surjective_relFibre_map_comp`
* `LanglandsSpectral.surjective_relFibre_map_of_comp`
-/

universe u

open CategoryTheory Limits Simplicial InfinityCat

noncomputable section

namespace LanglandsSpectral

variable {B K : SSet.{u}} {p : K ⟶ B} {b : B _⦋0⦌} {v : K _⦋0⦌} (hv : p.app _ v = b)
  {F F' F'' : Over B} (x : Δ[0] ⟶ pullback F.hom (SSet.const (X := Δ[0]) b))
  (f : F ⟶ F') (g : F' ⟶ F'')

/-- The maps of relative fibres of two maps compose to that of the composite, up to the equality
of the images of the point. -/
theorem exists_bijective_relFibre_map_comp :
    ∃ c : relFibre hv F'' (x ≫ SSet.overFibreMap (f ≫ g) b) ⟶
        relFibre hv F'' ((x ≫ SSet.overFibreMap f b) ≫ SSet.overFibreMap g b),
      Function.Bijective (SSet.mapπ₀ c) ∧
      relFibre.map hv x (f ≫ g) ≫ c =
        relFibre.map hv x f ≫ relFibre.map hv (x ≫ SSet.overFibreMap f b) g := by
  have e : x ≫ SSet.overFibreMap (f ≫ g) b =
      (x ≫ SSet.overFibreMap f b) ≫ SSet.overFibreMap g b := by
    rw [Category.assoc, ← pathFibreProduct.overFibreMap_comp_eq]
  refine ⟨eqToHom (congrArg (relFibre hv F'') e),
    (HigherCat.isWeakEquivalence_of_isIso _).bijective_mapπ₀,
    pullback.hom_ext ?_ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)⟩
  have key : ∀ {z z' : Δ[0] ⟶ pullback F''.hom (SSet.const (X := Δ[0]) b)} (h : z = z'),
      eqToHom (congrArg (relFibre hv F'') h) ≫ pullback.fst (mapOver.evalTo F''.hom hv) z' =
        pullback.fst (mapOver.evalTo F''.hom hv) z := by
    rintro z _ rfl
    simp
  rw [Category.assoc, key e, relFibre.map_fst]
  refine Eq.trans ?_ ((Category.assoc _ _ _).trans ((congrArg (relFibre.map hv x f ≫ ·)
    (relFibre.map_fst hv (x ≫ SSet.overFibreMap f b) g)).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (relFibre.map_fst hv x f)).trans
        (Category.assoc _ _ _))))).symm
  rw [mapOver.postcomp_comp]
  rfl

variable {hv x f g}

/-- **A composite of maps onto on components of relative fibres is onto.** -/
theorem surjective_relFibre_map_comp
    (hf : Function.Surjective (SSet.mapπ₀ (relFibre.map hv x f)))
    (hg : Function.Surjective (SSet.mapπ₀ (relFibre.map hv (x ≫ SSet.overFibreMap f b) g))) :
    Function.Surjective (SSet.mapπ₀ (relFibre.map hv x (f ≫ g))) := by
  obtain ⟨c, hc, e⟩ := exists_bijective_relFibre_map_comp hv x f g
  intro s
  obtain ⟨t, ht⟩ := hg (SSet.mapπ₀ c s)
  obtain ⟨r, rfl⟩ := hf t
  refine ⟨r, hc.1 ?_⟩
  rw [← SSet.mapπ₀_comp_apply, e, SSet.mapπ₀_comp_apply]
  exact ht

/-- **The second factor of a composite onto on components of relative fibres is onto.** -/
theorem surjective_relFibre_map_of_comp
    (h : Function.Surjective (SSet.mapπ₀ (relFibre.map hv x (f ≫ g)))) :
    Function.Surjective (SSet.mapπ₀ (relFibre.map hv (x ≫ SSet.overFibreMap f b) g)) := by
  obtain ⟨c, hc, e⟩ := exists_bijective_relFibre_map_comp hv x f g
  intro s
  obtain ⟨t, rfl⟩ := hc.2 s
  obtain ⟨r, rfl⟩ := h t
  exact ⟨SSet.mapπ₀ (relFibre.map hv x f) r, by
    rw [← SSet.mapπ₀_comp_apply, ← e, SSet.mapπ₀_comp_apply]⟩

end LanglandsSpectral

end
