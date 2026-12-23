import Canon.Lemmas.LanglandsStatement.Hecke.PartialGlue
import Canon.LanglandsStatement.GlobalChain
import Canon.LanglandsStatement.SatakeFunctor.DiscSections

/-!
# Maps of torsors on the parts of the curve of nodes are determined off the graphs

The part of the curve of a node with more punctured labels is, in that of a node with fewer, the
open piece of gluing charts.  So maps of torsors on the larger part are determined by their
restrictions to the smaller one.

## Main results

* `LanglandsSpectral.mapOver_eq_of_hasGlueCharts`
* `LanglandsSpectral.exists_hasGlueCharts_restrictDomain`
* `LanglandsSpectral.mapOver_eq_of_restrictDomain`
-/

noncomputable section

universe u w

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
open ClassicalLanglands LanglandsStatement
open AlgebraicGeometry.SchemeTorsor
open BeilinsonDrinfeldGrassmannian (HasGlueCharts isPullback_of_preimage)

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LanglandsSpectral

section Charts

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {Y Y₀ U D : Over (Spec (CommRingCat.of k))} {jU : U ⟶ Y} {i : D ⟶ Y}
  {P : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k))) Y₀}
  {Q : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k))) Y}
  {Q' : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k))) U}

/-- Maps of torsors over one map of bases that agree on the open of gluing charts are equal. -/
theorem mapOver_eq_of_hasGlueCharts (h : HasGlueCharts jU i) {f : Y ⟶ Y₀}
    (e : MapOver jU Q' Q) {m m' : MapOver f Q P} (he : e.hom ≫ m.hom = e.hom ≫ m'.hom) :
    m = m' := by
  let L := MapOver.ofPullback P f
  let a := L.lift m (𝟙 Y) (Category.id_comp f)
  let a' := L.lift m' (𝟙 Y) (Category.id_comp f)
  have ha : a.hom ≫ L.hom = m.hom := MapOver.lift_hom_fst _ _ _ _
  have ha' : a'.hom ≫ L.hom = m'.hom := MapOver.lift_hom_fst _ _ _ _
  have := Q.flat
  have eq : a.hom = a'.hom := by
    refine h.torsor_hom_ext (P.pullback f) Q.proj ?_ ?_ fun {T} s r hr => ?_
    · exact a.isPullback.w.trans (Category.comp_id _)
    · exact a'.isPullback.w.trans (Category.comp_id _)
    · let z := e.isPullback.lift s r hr
      have hz : z ≫ e.hom = s := IsPullback.lift_fst _ _ _ _
      refine L.isPullback.hom_ext ?_ ?_
      · rw [Category.assoc, Category.assoc, ha, ha', ← hz, Category.assoc, Category.assoc, he]
      · simp only [Category.assoc]
        rw [a.isPullback.w, a'.isPullback.w]
  exact MapOver.ext (by rw [← ha, ← ha', eq])

end Charts

section Nodes

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}
  {ρ : ModuleOperation.{w}} {R : CommAlgCat.{u} k} (x : Fin ρ.tgt.size → (testScheme R ⟶ X))

/-- The inclusion of the part of the curve of a node. -/
abbrev domainι (n : GlobalNode ρ) : n.domain x ⟶ X ⊗ testScheme R :=
  graphsComplementι fun p : {p // p ∈ n.puncturedPoints x} => p.1

/-- Restriction of nodes is the inclusion of their parts of the curve. -/
theorem restrictDomain_domainι [IsSeparated X.hom] {n n' : GlobalNode ρ} (h : n ≤ n') :
    GlobalNode.restrictDomain x h ≫ domainι x n = domainι x n' := by
  rw [GlobalNode.restrictDomain, GlobalNode.domainHom_ι]
  simp [testHom]

variable [IsAlgClosed k] [IsSmoothProjectiveCurve X.hom]

/-- The part of a node with more punctured labels is an open piece of gluing charts. -/
theorem exists_hasGlueCharts_restrictDomain {n n' : GlobalNode ρ} (h : n ≤ n') :
    ∃ (D : Over (Spec (CommRingCat.of k))) (j : D ⟶ n.domain x),
      HasGlueCharts (GlobalNode.restrictDomain x h) j := by
  let y : {p // p ∈ n'.puncturedPoints x} → (testScheme R ⟶ X) := fun p => p.1
  obtain ⟨i, hi⟩ := exists_isDiscInclusion_of_curve y
  have hg := hi.hasGlueCharts (exists_regular_equation (R := R) y)
  have : IsOpenImmersion (GlobalNode.restrictDomain x h).left := by
    have : IsOpenImmersion
        ((GlobalNode.restrictDomain x h).left ≫ (domainι x n).left) := by
      rw [← Over.comp_left, restrictDomain_domainι]
      infer_instance
    exact IsOpenImmersion.of_comp _ (domainι x n).left
  have : IsOpenImmersion (𝟙 (n'.domain x) : _ ⟶ _).left := by
    rw [Over.id_left]
    infer_instance
  refine ⟨_, _, hg.of_isPullback (c₀ := domainι x n) (pU := 𝟙 (n'.domain x))
    (isPullback_of_preimage ((Category.id_comp _).trans (restrictDomain_domainι x h).symm)
      fun z _ _ => ⟨z, rfl⟩)
    (IsPullback.of_hasPullback (discTupleOverι i) (domainι x n))⟩

variable {H : Type u} [CommRing H] [HopfAlgebra k H]

/-- Maps of torsors on the part of a node that agree on that of a node with more punctured
labels are equal. -/
theorem mapOver_eq_of_restrictDomain {n n' : GlobalNode ρ} (h : n ≤ n')
    {Y₀ : Over (Spec (CommRingCat.of k))} {f : n.domain x ⟶ Y₀}
    {P : SchemeTorsor (hopfGroup k H) Y₀} {Q : SchemeTorsor (hopfGroup k H) (n.domain x)}
    {Q' : SchemeTorsor (hopfGroup k H) (n'.domain x)}
    (e : MapOver (GlobalNode.restrictDomain x h) Q' Q) {m m' : MapOver f Q P}
    (he : e.hom ≫ m.hom = e.hom ≫ m'.hom) : m = m' := by
  obtain ⟨_, _, hg⟩ := exists_hasGlueCharts_restrictDomain x h
  exact mapOver_eq_of_hasGlueCharts hg e he

end Nodes

end LanglandsSpectral

end
