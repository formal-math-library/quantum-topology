import Canon.Lemmas.Export.Higher.PullbackMapInvariance
import Canon.Lemmas.InfinityCat.LocalCospanSquare
import Canon.Lemmas.InfinityCat.SectionsOfUniversal

/-!
# Relative fibres of a left fibration over a diagram

Let `F` be a left fibration over `B`, `p : K ⟶ B` a diagram, `v` a vertex of `K` over `b` and `x`
a point of the fibre of `F` over `b`. The relative fibre is the space of maps `K ⟶ F` over `B`
with value `x` at `v`. For an edge ending in `v` it is the fibre over `x` of the transport of the
fibre over the source to that over `b`.

## Main definitions and results

* `InfinityCat.mapOver.evalTo`: the value at a vertex in the fibre over a given vertex of the base.
* `InfinityCat.relFibre`, `InfinityCat.relFibre.map`, `InfinityCat.relFibre.restrict`: relative
  fibres, natural in the left fibration and in the diagram.
* `InfinityCat.relFibre.isWeakEquivalence_toUnit`,
  `InfinityCat.relFibre.isWeakEquivalence_restrict`.
* `InfinityCat.mapOver.isWeakEquivalence_evalTo_of_isInvertibleEdge`: the value at the end of an
  invertible edge out of a left anodyne vertex.
-/

universe u

open CategoryTheory SSet MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite
  HomotopicalAlgebra
open scoped SSet.modelCategoryQuillen
open SSet (ι₀ ι₁)

noncomputable section

namespace InfinityCat

variable {B K K' K'' : SSet.{u}} {p : K ⟶ B} {p' : K' ⟶ B} {p'' : K'' ⟶ B} {b : B _⦋0⦌}

namespace mapOver

variable {W W' : SSet.{u}} (q : W ⟶ B) {v : K _⦋0⦌} {v' : K' _⦋0⦌}

/-- A vertex over `b`, as a map over the base. -/
theorem const_comp_eq (hv : p.app _ v = b) :
    (SSet.const v : (Δ[0] : SSet.{u}) ⟶ K) ≫ p = SSet.const b := by
  rw [SSet.const_comp, hv]

/-- The value of maps over the base at a vertex over `b`, in the fibre over `b`. -/
def evalTo (hv : p.app _ v = b) : mapOver p q ⟶ pullback q (SSet.const (X := Δ[0]) b) :=
  precomp (SSet.const v) (const_comp_eq hv) q ≫ (pointIso q b).hom

/-- Over the image of the vertex the value is the one in the fibre there. -/
theorem evalTo_rfl (v : K _⦋0⦌) : evalTo q (rfl : p.app _ v = _) = evalFibre p q v :=
  rfl

/-- The value commutes with restriction. -/
theorem precomp_evalTo (g : K' ⟶ K) (hg : g ≫ p = p') (hgv : g.app _ v' = v)
    (hv : p.app _ v = b) (hv' : p'.app _ v' = b) :
    precomp g hg q ≫ evalTo q hv' = evalTo q hv := by
  subst hgv
  rw [evalTo, evalTo, ← Category.assoc, precomp_precomp]
  congr 1
  congr 1
  exact SSet.const_comp _ _

/-- The value is natural in the target. -/
theorem postcomp_evalTo {q' : W' ⟶ B} (f : W ⟶ W') (hf : f ≫ q' = q) (hv : p.app _ v = b) :
    postcomp p f hf ≫ evalTo q' hv =
      evalTo q hv ≫ pullback.map q (SSet.const (X := Δ[0]) b) q' (SSet.const _)
        f (𝟙 _) (𝟙 _) ((Category.comp_id _).trans hf.symm)
        ((Category.comp_id _).trans (Category.id_comp _).symm) := by
  subst hv
  exact postcomp_evalFibre p q v f hf

variable {q}

/-- At a left anodyne vertex the value is a weak equivalence. -/
theorem isWeakEquivalence_evalTo (hq : SSet.leftFibrations q) (hv : p.app _ v = b)
    (ha : SSet.leftAnodyne (SSet.const v : (Δ[0] : SSet.{u}) ⟶ K)) :
    HigherCat.IsWeakEquivalence (evalTo q hv) := by
  subst hv
  exact isWeakEquivalence_evalFibre p q hq v ha

/-- The value at a vertex is a Kan fibration. -/
theorem fibration_evalTo (hq : SSet.leftFibrations q) (hv : p.app _ v = b) :
    Fibration (evalTo q hv) := by
  have : Mono (SSet.const v : (Δ[0] : SSet.{u}) ⟶ K) := stdSimplex.isTerminalObj₀.mono_from _
  have := hq.fibration_precomp (SSet.const v) (const_comp_eq hv)
  exact inferInstanceAs (Fibration (_ ≫ (pointIso q b).hom))

/-- Restriction between diagrams with matching left anodyne vertices is a weak equivalence. -/
theorem isWeakEquivalence_precomp_of_vertex (hq : SSet.leftFibrations q) (g : K' ⟶ K)
    (hg : g ≫ p = p') (hgv : g.app _ v' = v)
    (ha : SSet.leftAnodyne (SSet.const v : (Δ[0] : SSet.{u}) ⟶ K))
    (ha' : SSet.leftAnodyne (SSet.const v' : (Δ[0] : SSet.{u}) ⟶ K')) :
    HigherCat.IsWeakEquivalence (precomp g hg q) := by
  have h : p'.app _ v' = p.app _ v := by rw [← hgv, ← hg]; rfl
  refine HigherCat.IsWeakEquivalence.of_comp_right (isWeakEquivalence_evalTo hq h ha') ?_
  rw [precomp_evalTo q g hg hgv rfl h]
  exact isWeakEquivalence_evalTo hq rfl ha

/-- The value at the end of an invertible edge out of a left anodyne vertex is a weak
equivalence. -/
theorem isWeakEquivalence_evalTo_of_isInvertibleEdge [Quasicategory B]
    (hq : SSet.leftFibrations q) (hv : p.app _ v = b) {w : K _⦋0⦌} (a : Edge w v)
    (hw : SSet.leftAnodyne (SSet.const w : (Δ[0] : SSet.{u}) ⟶ K))
    (ha : InfinityCat.IsInvertibleEdge (a.map p)) :
    HigherCat.IsWeakEquivalence (evalTo q hv) := by
  let k : (Δ[0] : SSet.{u}) ⊗ Δ[1] ⟶ K := snd _ _ ≫ SSet.yonedaEquiv.symm a.edge
  have k₀ : ι₀ ≫ k = SSet.const w := by
    rw [← Category.assoc, ι₀_snd, SSet.const_comp, (yonedaEquiv_symm_edge_app a).1]
  have k₁ : ι₁ ≫ k = SSet.const v := by
    rw [← Category.assoc, ι₁_snd, SSet.const_comp, (yonedaEquiv_symm_edge_app a).2]
  have hK : IsInvertibleTransformation (k ≫ p) := fun z =>
    InfinityCat.isInvertibleEdge_of_edge_eq (f := a.map p)
      (by simp [k, ← Category.assoc, yonedaEquiv_symm_comp]) ha
  have h₀ : ι₀ ≫ k ≫ p = SSet.const (p.app _ w) := by
    rw [← Category.assoc, k₀, SSet.const_comp]
  have h₁ : ι₁ ≫ k ≫ p = SSet.const b := by
    rw [← Category.assoc, k₁, SSet.const_comp, hv]
  have := hq.kanComplex_mapOver p
  have := hq.kanComplex_mapOver (k ≫ p)
  have := hq.kanComplex_mapOver (SSet.const (X := Δ[0]) (p.app _ w))
  have := hq.kanComplex_mapOver (SSet.const (X := Δ[0]) b)
  have e₀ : IsEquivalence (precomp ι₀ h₀ q) := isEquivalence_precomp_cylinder_zero hq (k ≫ p) h₀
  have e₁ : IsEquivalence (precomp ι₁ h₁ q) :=
    isEquivalence_precomp_cylinder_one hq (k ≫ p) hK h₁
  rw [SSet.isEquivalence_iff_isWeakEquivalence] at e₀ e₁
  have hk : HigherCat.IsWeakEquivalence (precomp k rfl q : mapOver p q ⟶ mapOver (k ≫ p) q) := by
    refine HigherCat.IsWeakEquivalence.of_comp_right e₀ ?_
    rw [precomp_precomp]
    have hev := isWeakEquivalence_evalTo hq (rfl : p.app _ w = _) hw
    refine HigherCat.IsWeakEquivalence.of_comp_right
      (HigherCat.isWeakEquivalence_of_isIso (pointIso q (p.app _ w)).hom) ?_
    convert hev using 2
    rw [evalTo]
    congr 1
    congr 1
  have key := (hk.comp e₁).comp (HigherCat.isWeakEquivalence_of_isIso (pointIso q b).hom)
  rw [precomp_precomp] at key
  convert key using 2
  rw [evalTo]
  congr 1
  congr 1
  exact k₁.symm

end mapOver

/-- The maps over the base from a diagram to a left fibration with given value at a vertex. -/
abbrev relFibre {v : K _⦋0⦌} (hv : p.app _ v = b) (F : Over B)
    (x : Δ[0] ⟶ pullback F.hom (SSet.const (X := Δ[0]) b)) : SSet.{u} :=
  pullback (mapOver.evalTo F.hom hv) x

namespace relFibre

variable {v : K _⦋0⦌} {v' : K' _⦋0⦌} {v'' : K'' _⦋0⦌} (hv : p.app _ v = b) {F F' F'' : Over B}
  (x : Δ[0] ⟶ pullback F.hom (SSet.const (X := Δ[0]) b))

/-- A map of left fibrations on the relative fibres. -/
def map (f : F ⟶ F') : relFibre hv F x ⟶ relFibre hv F' (x ≫ overFibreMap f b) :=
  pullback.map _ _ _ _ (mapOver.postcomp p f.left (Over.w f)) (𝟙 _) (overFibreMap f b)
    (mapOver.postcomp_evalTo _ _ _ hv).symm (Category.id_comp _).symm

/-- The underlying map of the map of relative fibres. -/
@[reassoc (attr := simp)]
theorem map_fst (f : F ⟶ F') :
    map hv x f ≫ pullback.fst _ _ = pullback.fst _ _ ≫ mapOver.postcomp p f.left (Over.w f) :=
  pullback.lift_fst _ _ _

/-- Restriction of relative fibres along a map of diagrams. -/
def restrict (g : K' ⟶ K) (hg : g ≫ p = p') (hgv : g.app _ v' = v) (hv' : p'.app _ v' = b) :
    relFibre hv F x ⟶ relFibre hv' F x :=
  pullback.map _ _ _ _ (mapOver.precomp g hg F.hom) (𝟙 _) (𝟙 _)
    ((Category.comp_id _).trans (mapOver.precomp_evalTo F.hom g hg hgv hv hv').symm)
    ((Category.comp_id _).trans (Category.id_comp _).symm)

/-- The underlying map of a restriction. -/
@[reassoc (attr := simp)]
theorem restrict_fst (g : K' ⟶ K) (hg : g ≫ p = p') (hgv : g.app _ v' = v)
    (hv' : p'.app _ v' = b) :
    restrict hv x g hg hgv hv' ≫ pullback.fst _ _ =
      pullback.fst _ _ ≫ mapOver.precomp g hg F.hom :=
  pullback.lift_fst _ _ _

/-- Restrictions compose. -/
theorem restrict_restrict (g : K' ⟶ K) (hg : g ≫ p = p') (hgv : g.app _ v' = v)
    (hv' : p'.app _ v' = b) (g' : K'' ⟶ K') (hg' : g' ≫ p' = p'') (hgv' : g'.app _ v'' = v')
    (hv'' : p''.app _ v'' = b) :
    restrict hv x g hg hgv hv' ≫ restrict hv' x g' hg' hgv' hv'' =
      restrict hv x (g' ≫ g) (by rw [Category.assoc, hg, hg'])
        (by rw [← hgv, ← hgv']; rfl) hv'' := by
  refine pullback.hom_ext ?_ (stdSimplex.isTerminalObj₀.hom_ext _ _)
  simp [mapOver.precomp_precomp]

/-- Restriction commutes with maps of left fibrations. -/
theorem map_restrict (f : F ⟶ F') (g : K' ⟶ K) (hg : g ≫ p = p') (hgv : g.app _ v' = v)
    (hv' : p'.app _ v' = b) :
    map hv x f ≫ restrict hv (x ≫ overFibreMap f b) g hg hgv hv' =
      restrict hv x g hg hgv hv' ≫ map hv' x f := by
  refine pullback.hom_ext ?_ (stdSimplex.isTerminalObj₀.hom_ext _ _)
  simp [mapOver.postcomp_precomp]

variable (hF : SSet.leftFibrations F.hom)
include hF

/-- Relative fibres of left fibrations are Kan complexes. -/
theorem kanComplex : SSet.KanComplex (relFibre hv F x) := by
  have := HigherCat.kanComplex_stdSimplex_zero.{u}
  have := mapOver.fibration_evalTo hF hv
  have : Fibration (pullback.snd (mapOver.evalTo F.hom hv) x) :=
    HigherCat.fibration_of_isPullback (IsPullback.of_hasPullback (mapOver.evalTo F.hom hv) x)
  exact (isFibrant_iff_of_isTerminal (pullback.snd (mapOver.evalTo F.hom hv) x)
    stdSimplex.isTerminalObj₀).2 inferInstance

/-- The relative fibre is weakly contractible when the value at the vertex is a weak
equivalence. -/
theorem isWeakEquivalence_toUnit (h : HigherCat.IsWeakEquivalence (mapOver.evalTo F.hom hv)) :
    HigherCat.IsWeakEquivalence (toUnit (relFibre hv F x)) := by
  have := HigherCat.kanComplex_stdSimplex_zero.{u}
  have := hF.kanComplex_mapOver p
  have := InfinityCat.kanComplex_fibre_of_leftFibration hF b
  have := mapOver.fibration_evalTo hF hv
  have hsnd : HigherCat.IsWeakEquivalence (pullback.snd (mapOver.evalTo F.hom hv) x) := by
    have e := Export.isWeakEquivalence_pullback_map (f := mapOver.evalTo F.hom hv) (g := x)
      (f' := 𝟙 _) (g' := x) h (HigherCat.isWeakEquivalence_id _) (HigherCat.isWeakEquivalence_id _)
      (γ := 𝟙 _) (β := 𝟙 _) ((Category.comp_id _).trans (Category.comp_id _).symm)
      ((Category.comp_id _).trans (Category.id_comp _).symm)
    convert e.comp (HigherCat.isWeakEquivalence_of_isIso (pullback.snd (𝟙 _) x)) using 1
    exact (pullback.lift_snd _ _ _).symm
  exact (congrArg HigherCat.IsWeakEquivalence (toUnit_unique _ _)).mp
    (hsnd.comp HigherCat.isWeakEquivalence_toUnit_stdSimplex_zero)

/-- Restriction of relative fibres is a weak equivalence when restriction of all maps is one. -/
theorem isWeakEquivalence_restrict (g : K' ⟶ K) (hg : g ≫ p = p') (hgv : g.app _ v' = v)
    (hv' : p'.app _ v' = b) (h : HigherCat.IsWeakEquivalence (mapOver.precomp g hg F.hom)) :
    HigherCat.IsWeakEquivalence (restrict hv x g hg hgv hv') := by
  have := HigherCat.kanComplex_stdSimplex_zero.{u}
  have := hF.kanComplex_mapOver p
  have := hF.kanComplex_mapOver p'
  have := InfinityCat.kanComplex_fibre_of_leftFibration hF b
  have := mapOver.fibration_evalTo hF hv
  have := mapOver.fibration_evalTo hF hv'
  exact Export.isWeakEquivalence_pullback_map h (HigherCat.isWeakEquivalence_id _)
    (HigherCat.isWeakEquivalence_id _)
    ((Category.comp_id _).trans (mapOver.precomp_evalTo F.hom g hg hgv hv hv').symm)
    ((Category.comp_id _).trans (Category.id_comp _).symm)

end relFibre

end InfinityCat

end
