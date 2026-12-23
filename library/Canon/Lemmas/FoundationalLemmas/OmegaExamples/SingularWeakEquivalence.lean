import Canon.Lemmas.CobordismProgram.Realization.Counit
import Canon.Lemmas.CobordismProgram.Realization.Homotopy
import Canon.Lemmas.Export.Higher.WeakHomotopyEquiv
import Canon.Lemmas.SSet.RealizationComponents
import Canon.Topology.Category.DeltaGenerated.Quillen.Basepoint

/-!
# Weak homotopy equivalences from singular complexes

The counit `|Sing T| ⟶ T` is a weak homotopy equivalence at every space `T`; hence a continuous
map is one as soon as the map of singular complexes is a weak equivalence of simplicial sets.

## Main results

* `FoundationalLemmas.OmegaExamples.isWeakHomotopyEquiv_counit`: the counit.
* `FoundationalLemmas.OmegaExamples.isWeakHomotopyEquiv_of_singular`: the criterion.
-/

noncomputable section

universe u

open CategoryTheory Simplicial Opposite DeltaGeneratedQuillen
open CobordismProgram.Realization (pointVertex pointOf)
open scoped unitInterval

namespace FoundationalLemmas.OmegaExamples

variable {T : TopCat.{u}}

/-- The point of the vertex of a point is the point of the realisation at that vertex. -/
theorem toTopVertex_pointVertex (x : T) :
    (TopCat.toSSet.obj T).toTopVertex (pointVertex x) = pointOf x := by
  rw [pointOf, ← SSet.simplexMap_constSimplex (pointVertex x)
    (_root_.stdSimplex.vertex (S := ℝ) (0 : Fin 1)),
    CobordismProgram.Realization.simplexMap_eq_toTopSimplexMap, SSet.toTopVertex_eq]
  refine (congrArg (fun v => SSet.toTopSimplexMap v default) ?_).trans
    (congrArg _ (Subsingleton.elim (α := _root_.stdSimplex ℝ (Fin 1)) _ _))
  simp [SSet.constSimplex, SimplexCategory.const_eq_id]

/-- Every point of the realisation of a singular complex is joined to the point of a vertex. -/
theorem exists_joined_pointOf (p : SSet.toTop.obj (TopCat.toSSet.obj T)) :
    ∃ x : T, Joined p (pointOf x) := by
  obtain ⟨v, hv⟩ := SSet.exists_joined_toTopVertex p
  obtain ⟨x, rfl⟩ := TopCat.toSSetObj₀Equiv.symm.surjective v
  exact ⟨x, (toTopVertex_pointVertex x) ▸ hv.symm⟩

/-- Points of a space in one path component give vertices in one component of its singular
complex. -/
theorem joined_pointOf {x y : T} (h : Joined x y) : Joined (pointOf x) (pointOf y) := by
  obtain ⟨γ⟩ := h
  let s : (TopCat.toSSet.obj T) _⦋1⦌ := (TopCat.toSSetObjEquiv T (op ⦋1⦌)).symm
    ⟨fun z => γ (stdSimplexHomeomorphUnitInterval z),
      γ.continuous.comp stdSimplexHomeomorphUnitInterval.continuous⟩
  have hs := SSet.joined_toTopVertex_δ s
  have h₁ : (TopCat.toSSet.obj T).δ 1 s = pointVertex x := by
    apply (TopCat.toSSetObjEquiv T (op ⦋0⦌)).injective
    ext z
    refine Eq.trans ?_ γ.source
    change γ (stdSimplexHomeomorphUnitInterval (_root_.stdSimplex.map _ z)) = γ 0
    refine congrArg γ ?_
    rw [show z = _root_.stdSimplex.vertex (S := ℝ) (0 : Fin 1) from Subsingleton.elim _ _,
      _root_.stdSimplex.map_vertex]
    exact (congrArg (fun i : Fin 2 => stdSimplexHomeomorphUnitInterval
      (_root_.stdSimplex.vertex (S := ℝ) i)) (show (SimplexCategory.δ (1 : Fin 2)).toOrderHom 0 = 0
        from by decide)).trans (by simp)
  have h₀ : (TopCat.toSSet.obj T).δ 0 s = pointVertex y := by
    apply (TopCat.toSSetObjEquiv T (op ⦋0⦌)).injective
    ext z
    refine Eq.trans ?_ γ.target
    change γ (stdSimplexHomeomorphUnitInterval (_root_.stdSimplex.map _ z)) = γ 1
    refine congrArg γ ?_
    rw [show z = _root_.stdSimplex.vertex (S := ℝ) (0 : Fin 1) from Subsingleton.elim _ _,
      _root_.stdSimplex.map_vertex]
    exact (congrArg (fun i : Fin 2 => stdSimplexHomeomorphUnitInterval
      (_root_.stdSimplex.vertex (S := ℝ) i)) (show (SimplexCategory.δ (0 : Fin 2)).toOrderHom 0 = 1
        from by decide)).trans (by simp)
  rwa [h₁, h₀, toTopVertex_pointVertex, toTopVertex_pointVertex] at hs

/-- The counit of realisation and singular complex is a weak homotopy equivalence. -/
theorem isWeakHomotopyEquiv_counit (T : TopCat.{u}) :
    (sSetTopAdj.counit.app T).hom.IsWeakHomotopyEquiv := by
  let c := (sSetTopAdj.counit.app T).hom
  have hc : ∀ x : T, c (pointOf x) = x := CobordismProgram.Realization.counit_pointOf
  have hπ : Function.Bijective c.onPathComponents := by
    constructor
    · intro a b
      induction a using Quotient.inductionOn with | h p => ?_
      induction b using Quotient.inductionOn with | h q => ?_
      intro hab
      obtain ⟨x, hx⟩ := exists_joined_pointOf p
      obtain ⟨y, hy⟩ := exists_joined_pointOf q
      have hpq : Joined (c p) (c q) := Quotient.exact hab
      have hxy : Joined x y := by
        rw [← hc x, ← hc y]
        exact ((hx.map c.continuous).symm.trans hpq).trans (hy.map c.continuous)
      exact Quotient.sound (hx.trans ((joined_pointOf hxy).trans hy.symm))
    · intro a
      induction a using Quotient.inductionOn with | h x => ?_
      exact ⟨ZerothHomotopy.mk (pointOf x), congrArg ZerothHomotopy.mk (hc x)⟩
  refine ⟨hπ, fun n p => ?_⟩
  obtain ⟨x, ⟨γ⟩⟩ := exists_joined_pointOf p
  change Function.Bijective (piMap c (x := p) rfl n)
  cases n with
  | zero =>
    refine (Function.Bijective.of_comp_iff' HomotopyGroup.pi0EquivZerothHomotopy.bijective _).1 ?_
    have h : (HomotopyGroup.pi0EquivZerothHomotopy ∘ piMap c (x := p) rfl 0) =
        c.onPathComponents ∘ HomotopyGroup.pi0EquivZerothHomotopy :=
      funext fun a => Quotient.inductionOn' a fun _ => rfl
    rw [h]
    exact hπ.comp HomotopyGroup.pi0EquivZerothHomotopy.bijective
  | succ m =>
    refine bijective_piMap_of_path c γ (m + 1) ?_
    suffices h : ∀ (q : T) (hq : c (pointOf x) = q), q = x →
        Function.Bijective (piMap c hq (m + 1)) from h _ rfl (hc x)
    rintro q hq rfl
    exact CobordismProgram.Realization.bijective_piMap_counit _ m

/-- A weak equivalence of simplicial sets realises to a weak homotopy equivalence. -/
theorem isWeakHomotopyEquiv_realisedMap {X Y : SSet.{u}} {f : X ⟶ Y}
    (hf : HigherCat.IsWeakEquivalence f) : (SSet.toTop.map f).hom.IsWeakHomotopyEquiv := by
  obtain ⟨g, h₁, h₂⟩ := CobordismProgram.Realization.isHomotopyEquiv_toTop_map hf
  exact Export.isWeakHomotopyEquiv_of_homotopic _ g h₁ h₂

/-- A continuous map whose map of singular complexes is a weak equivalence of simplicial sets is
a weak homotopy equivalence. -/
theorem isWeakHomotopyEquiv_of_singular {W W' : TopCat.{u}} (h : W ⟶ W')
    (hh : HigherCat.IsWeakEquivalence (TopCat.toSSet.map h)) : h.hom.IsWeakHomotopyEquiv := by
  have key : ((sSetTopAdj.counit.app W').hom.comp
      (SSet.toTop.map (TopCat.toSSet.map h)).hom) = h.hom.comp (sSetTopAdj.counit.app W).hom :=
    congrArg TopCat.Hom.hom (sSetTopAdj.counit.naturality h)
  have h₁ : IsPiBijective (h.hom.comp (sSetTopAdj.counit.app W).hom) := key ▸
    isPiBijective_comp (isWeakHomotopyEquiv_realisedMap hh) (isWeakHomotopyEquiv_counit W')
  exact isPiBijective_of_precomp (isWeakHomotopyEquiv_counit W) h₁

end FoundationalLemmas.OmegaExamples
