import Canon.Lemmas.LanglandsStatement.SurfaceBundles.CutBundles
import Mathlib.RingTheory.PicardGroup

/-!
# Ratios of a line at the cuts of a chain, where bundles extend over graphs

Where bundles extend over graphs a line on the stack of bundles has isomorphic values at the cuts of
a chain.  So a map from the value at one cut to that at another is a multiple of the isomorphism,
and the factors multiply and commute with maps of chains.

## Main definitions

* `LanglandsStatement.GlobalChain.cutValue L a`: the factor.

## Main results

* `LanglandsStatement.GlobalChain.cutValue_comp`, `map_cutValue`
-/

noncomputable section

universe u w

open CategoryTheory AlgebraicGeometry MonoidalCategory ClassicalLanglands LanglandsStatement

/-- Two invertible modules with a surjection differ by scalars. -/
theorem Module.Invertible.existsUnique_smul {R M N : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] [AddCommGroup N] [Module R N] [Module.Invertible R M] [Module.Invertible R N]
    {φ : M →ₗ[R] N} (hφ : Function.Surjective φ) (a : M →ₗ[R] N) : ∃! r : R, a = r • φ := by
  let e := LinearEquiv.ofBijective φ (Module.Invertible.bijective_of_surjective hφ)
  obtain ⟨r, hr⟩ := (Module.Invertible.toModuleEnd_bijective R M).2 (e.symm.toLinearMap ∘ₗ a)
  have hr' : ∀ x, r • x = e.symm (a x) := fun x => congr($hr x)
  refine ⟨r, LinearMap.ext fun x => ?_, fun s hs => ?_⟩
  · rw [LinearMap.smul_apply, ← map_smul, hr']
    exact (e.apply_symm_apply (a x)).symm
  · refine (Module.Invertible.toModuleEnd_bijective R M).1 (LinearMap.ext fun x => ?_)
    change s • x = r • x
    rw [hr', hs]
    exact (e.symm_apply_apply (s • x)).symm.trans (congrArg e.symm (map_smul φ s x))

namespace LanglandsStatement.GlobalChain

variable {k : Type u} [CommRing k] {X : Over (Spec (CommRingCat.of k))}
  {G : Over (Spec (CommRingCat.of k))} [GrpObj G] [IsProper X.hom]
  (L : StackLine (bunStack X G)) {A B : GlobalChain.{u, w} X G}

/-- The value of a line at a cut. -/
def cutModule (c : GlobalCut A.operation) : ModuleCat.{u} A.algebra :=
  L.module (A.cutBundle c.1 c.2)

instance (c : GlobalCut A.operation) : Module.Invertible A.algebra (cutModule L c) :=
  L.invertible (A.cutBundle c.1 c.2)

variable [ExtendsOverGraphs X] [IsIntegralHom G.hom] [Smooth G.hom]

/-- The identification of the values at two cuts. -/
def compareLine (c c' : GlobalCut A.operation) : cutModule L c →ₗ[A.algebra] cutModule L c' where
  toFun x := L.map (A.compare c c') x
  map_add' x y := map_add (L.map (A.compare c c')) x y
  map_smul' r x := L.map_smul (A.compare c c') r x

theorem surjective_compareLine (c c' : GlobalCut A.operation) :
    Function.Surjective (compareLine L c c') := by
  refine LinearMap.range_eq_top.1 ?_
  have h := L.span_range_map (A.compare c c')
  exact (Submodule.span_eq (LinearMap.range (compareLine L c c'))).symm.trans h

/-- The ratio of a map to the identification. -/
def cutValue {c c' : GlobalCut A.operation} (a : cutModule L c →ₗ[A.algebra] cutModule L c') :
    A.algebra :=
  (Module.Invertible.existsUnique_smul (surjective_compareLine L c c') a).choose

theorem cutValue_smul {c c' : GlobalCut A.operation}
    (a : cutModule L c →ₗ[A.algebra] cutModule L c') : a = cutValue L a • compareLine L c c' :=
  (Module.Invertible.existsUnique_smul (surjective_compareLine L c c') a).choose_spec.1

theorem cutValue_eq {c c' : GlobalCut A.operation} {a : cutModule L c →ₗ[A.algebra] cutModule L c'}
    {r : A.algebra} (h : a = r • compareLine L c c') : cutValue L a = r :=
  (Module.Invertible.existsUnique_smul (surjective_compareLine L c c') a).unique
    (cutValue_smul L a) h

theorem cutValue_add {c c' : GlobalCut A.operation}
    (a b : cutModule L c →ₗ[A.algebra] cutModule L c') :
    cutValue L (a + b) = cutValue L a + cutValue L b :=
  cutValue_eq L (by rw [add_smul, ← cutValue_smul, ← cutValue_smul])

theorem cutValue_smul' {c c' : GlobalCut A.operation} (r : A.algebra)
    (a : cutModule L c →ₗ[A.algebra] cutModule L c') : cutValue L (r • a) = r * cutValue L a :=
  cutValue_eq L (by rw [mul_smul, ← cutValue_smul])

theorem cutValue_compareLine (c c' : GlobalCut A.operation) :
    cutValue L (compareLine L c c') = 1 :=
  cutValue_eq L (one_smul _ _).symm

theorem cutValue_comp {c c' c'' : GlobalCut A.operation}
    (a : cutModule L c →ₗ[A.algebra] cutModule L c')
    (b : cutModule L c' →ₗ[A.algebra] cutModule L c'') :
    cutValue L (b ∘ₗ a) = cutValue L a * cutValue L b := by
  refine cutValue_eq L (LinearMap.ext fun x => ?_)
  have ha : a x = cutValue L a • compareLine L c c' x := congr($(cutValue_smul L a) x)
  have hb : b (compareLine L c c' x) = cutValue L b • compareLine L c' c'' (compareLine L c c' x) :=
    congr($(cutValue_smul L b) _)
  have hc : compareLine L c' c'' (compareLine L c c' x) = compareLine L c c'' x :=
    map_compare_compare L c c' c'' x
  rw [LinearMap.comp_apply, ha, map_smul, hb, hc, LinearMap.smul_apply, mul_smul]

omit [ExtendsOverGraphs X] [IsIntegralHom G.hom] [Smooth G.hom] in
/-- The map of the values of a line at cuts along a map of chains. -/
def lineMap (f : Hom A B) {D : GlobalCut A.operation} {c : GlobalCut B.operation}
    (h : D.1 ≤ c.1.lift f.operation) (x : cutModule L D) : cutModule L c :=
  L.map (cutMap f h) x

omit [ExtendsOverGraphs X] [IsIntegralHom G.hom] [Smooth G.hom] in
theorem span_range_lineMap (f : Hom A B) {D : GlobalCut A.operation} {c : GlobalCut B.operation}
    (h : D.1 ≤ c.1.lift f.operation) :
    Submodule.span B.algebra (Set.range (lineMap L f h)) = ⊤ :=
  L.span_range_map (cutMap f h)

omit [ExtendsOverGraphs X] [IsIntegralHom G.hom] [Smooth G.hom] in
theorem lineMap_smul (f : Hom A B) {D : GlobalCut A.operation} {c : GlobalCut B.operation}
    (h : D.1 ≤ c.1.lift f.operation) (r : A.algebra) (x : cutModule L D) :
    lineMap L f h (r • x) = f.map.hom r • lineMap L f h x :=
  L.map_smul (cutMap f h) r x

theorem lineMap_compareLine (f : Hom A B) {D D' : GlobalCut A.operation}
    {c c' : GlobalCut B.operation} (h : D.1 ≤ c.1.lift f.operation)
    (h' : D'.1 ≤ c'.1.lift f.operation) (x : cutModule L D) :
    lineMap L f h' (compareLine L D D' x) = compareLine L c c' (lineMap L f h x) :=
  map_compare_cutMap L f h h' x

/-- Maps that correspond along a map of chains have corresponding ratios. -/
theorem map_cutValue (f : Hom A B) {D D' : GlobalCut A.operation} {c c' : GlobalCut B.operation}
    (h : D.1 ≤ c.1.lift f.operation) (h' : D'.1 ≤ c'.1.lift f.operation)
    {a : cutModule L D →ₗ[A.algebra] cutModule L D'}
    {b : cutModule L c →ₗ[B.algebra] cutModule L c'}
    (hab : ∀ x, b (lineMap L f h x) = lineMap L f h' (a x)) :
    f.map.hom (cutValue L a) = cutValue L b := by
  refine (cutValue_eq L (LinearMap.ext fun y => ?_)).symm
  have hy : y ∈ Submodule.span B.algebra (Set.range (lineMap L f h)) :=
    (span_range_lineMap L f h).ge trivial
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨x, rfl⟩ := hy
    have ha : a x = cutValue L a • compareLine L D D' x := congr($(cutValue_smul L a) x)
    rw [hab, ha, lineMap_smul, lineMap_compareLine L f h h', LinearMap.smul_apply]
  | zero => rw [map_zero, map_zero]
  | add x y _ _ hx hy => rw [map_add, map_add, hx, hy]
  | smul r x _ hx => rw [map_smul, map_smul, hx]

end LanglandsStatement.GlobalChain

end
