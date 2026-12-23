import Canon.Lemmas.DerivedGeometry.Postnikov.SplitFunctorial
import Canon.Lemmas.LanglandsSpectral.LS.PointRelations
import Canon.Lemmas.LanglandsSpectral.LS.ShiftPushforward

/-!
# Tests of classes of degree two over a point

The tests of combinations of classes of degree two are maps to `K ⊕ V[1]` over the point, a map
over the point has the point as its part of degree zero, and maps of the coefficients compose
with tests.

## Main results

* `LanglandsSpectral.shiftBase_shiftMap`, `LanglandsSpectral.fst_eq_pointEval`;
* `LanglandsSpectral.shiftMap_shiftNat`, `LanglandsSpectral.exists_pathHom_comp_shiftMap`.
-/

universe u

open CategoryTheory TrivSqZeroExt Simplicial Opposite SSet InfinityCat CommDGAlgCat DerivedGeometry
  DerivedGeometry.DG DerivedGeometry.DGModule DerivedGeometry.FreeGenerators
  DerivedGeometry.Prestack
open SSet (hoObj)

noncomputable section

namespace LanglandsSpectral

attribute [local instance] FreeGenerators.order

variable {k : Type u} [CommRing k] [Algebra ℚ k] {R : CommDGAlgCat.{u} k} (G : FreeGenerators R)
  {K : CommAlgCat.{u} k} (ev : R.zeroHomology →ₐ[k] K)
  {V : Type u} [AddCommGroup V] [Module k V] [Module K V] [Module Kᵐᵒᵖ V] [IsCentralScalar K V]
  [IsScalarTower k K V]

omit [Algebra ℚ k] in
/-- The map to `K` on `H₀`, on classes of cycles. -/
theorem shiftBase_toZeroHomology (F : R ⟶ squareZeroShift k K V 1) (a : zeroCycles R) :
    shiftBase F (CommDGAlgCat.toZeroHomology R a) =
      TrivSqZeroExt.fst (R := K) (M := V) (F.hom.toAlgHom a.1) :=
  rfl

omit [Algebra ℚ k] in
/-- A map whose part in `K` is evaluation at the point is over the point. -/
theorem shiftBase_eq_of_fst {F : R ⟶ squareZeroShift k K V 1}
    (h : ∀ a, TrivSqZeroExt.fst (R := K) (M := V) (F.hom.toAlgHom a) = G.pointEval ev a) :
    shiftBase F = ev :=
  CommDGAlgCat.zeroHomology_hom_ext fun a =>
    (shiftBase_toZeroHomology F a).trans ((h a.1).trans (congrArg ev (classZero_cycle G a)))

omit [Algebra ℚ k] in
/-- The test of a combination is over the point. -/
theorem shiftBase_shiftMap {ι : Type*} [Fintype ι]
    (f : ι → homCycles (differentials R) (DGModule.self R.obj) (-1)) (v : ι → V) :
    shiftBase (G.shiftMap ev f v) = ev :=
  shiftBase_eq_of_fst G ev (fst_shiftMap G ev f v)

omit [Algebra ℚ k] in
/-- A map over the point has evaluation as its part in `K`. -/
theorem fst_eq_pointEval {F : R ⟶ squareZeroShift k K V 1} (h : shiftBase F = ev)
    (a : R.obj.carrier) :
    TrivSqZeroExt.fst (R := K) (M := V) (F.hom.toAlgHom a) = G.pointEval ev a := by
  induction a using DirectSum.Decomposition.inductionOn R.obj.deg with
  | zero => rw [map_zero, map_zero]; rfl
  | add a b ha hb => rw [map_add, map_add, ← ha, ← hb]; rfl
  | @homogeneous l a =>
    obtain ⟨a, ha⟩ := a
    rcases eq_or_ne l 0 with rfl | hl
    · have hd : R.obj.d a = 0 := G.eq_zero_of_neg (by omega) (R.obj.d_mem ha)
      have e := congrArg (fun g : R.zeroHomology →ₐ[k] K =>
        g (CommDGAlgCat.toZeroHomology R ⟨a, ha, hd⟩)) h
      exact ((shiftBase_toZeroHomology F ⟨a, ha, hd⟩).symm.trans e).trans
        (congrArg ev (classZero_cycle G ⟨a, ha, hd⟩)).symm
    · exact ((F.hom.map_mem ha).1 hl).trans
        ((congrArg ev (G.classZero_of_ne hl ha)).trans (map_zero ev)).symm

omit [Algebra ℚ k] in
/-- A map of tests through a semilinear map of the coefficients. -/
theorem shiftMap_shiftNat {K' : CommAlgCat.{u} k} {V' : Type u} [AddCommGroup V'] [Module k V']
    [Module K' V'] [Module K'ᵐᵒᵖ V'] [IsCentralScalar K' V'] [IsScalarTower k K' V']
    (γ : K →ₐ[k] K') (ψ : V →+ V') (hψ : ∀ t n, ψ (t • n) = γ t • ψ n) {ι : Type*} [Fintype ι]
    (f : ι → homCycles (differentials R) (DGModule.self R.obj) (-1)) (v : ι → V) :
    G.shiftMap ev f v ≫ shiftNat γ ψ hψ 1 = G.shiftMap (γ.comp ev) f fun r => ψ (v r) := by
  refine hom_ext_apply fun a => ?_
  show (shiftNat γ ψ hψ 1).hom.toAlgHom ((G.shiftMap ev f v).hom.toAlgHom a) = _
  refine TrivSqZeroExt.ext (R := K') (M := V') ((fst_extensionMap γ ψ hψ _).trans ?_)
    ((snd_extensionMap γ ψ hψ _).trans ?_)
  · rw [fst_shiftMap, fst_shiftMap]
    rfl
  · refine (congrArg ψ (sndPart_shiftMap G ev f v a)).trans
      (Eq.trans ?_ (sndPart_shiftMap G (γ.comp ev) f _ a).symm)
    rw [combinedValue_apply, combinedValue_apply, map_sum]
    exact Finset.sum_congr rfl fun r _ => hψ _ _

variable {B : CommDGAlgCat.{u} k} (GB : FreeGenerators B) {evB : B.zeroHomology →ₐ[k] K}

omit [Module Kᵐᵒᵖ V] [IsCentralScalar K V] [Module K V] [Module k V] [AddCommGroup V]
  [IsScalarTower k K V] [Algebra ℚ k] in
/-- Evaluation at the points is compatible with a map over them. -/
theorem pointEval_map (φ : R ⟶ B) (hev : ev = evB.comp (zeroHomologyMap φ)) (a : R.obj.carrier) :
    GB.pointEval evB (φ.hom.toAlgHom a) = G.pointEval ev a := by
  subst hev
  show evB (GB.classZero (φ.hom.toAlgHom a)) = evB (zeroHomologyMap φ (G.classZero a))
  rw [classZero_map GB G, mapZeroHomology_eq_zeroHomologyMap]

omit [Algebra ℚ k] in
/-- **Tests of related classes** differ by a path along the map of algebras. -/
theorem exists_pathHom_comp_shiftMap (φ : R ⟶ B) (hev : ev = evB.comp (zeroHomologyMap φ))
    {ι : Type*} [Fintype ι] (f : ι → homCycles (differentials R) (DGModule.self R.obj) (-1))
    (f' : ι → homCycles (differentials B) (DGModule.self B.obj) (-1)) (v : ι → V)
    {h : R.obj.carrier →ₗ[k] V} (hh : IsDerivationInto (fromGround R) (G.pointEval ev) h 0)
    (he : ∀ a, G.combinedValue ev f v a =
      GB.combinedValue evB f' v (φ.hom.toAlgHom a) + h (R.obj.d a)) :
    ∃ H : R ⟶ PathForms.obj (squareZeroShift k K V 1),
      H ≫ PathForms.eval _ 0 = φ ≫ GB.shiftMap evB f' v ∧
        H ≫ PathForms.eval _ 1 = G.shiftMap ev f v := by
  refine exists_pathHom_of_null G ev (fun a => ?_) (fst_shiftMap G ev f v) hh fun a => ?_
  · exact (fst_shiftMap GB evB f' v (φ.hom.toAlgHom a)).trans (pointEval_map G ev GB φ hev a)
  · rw [sndPart_shiftMap, he]
    exact congrArg (· + h (R.obj.d a)) (sndPart_shiftMap GB evB f' v (φ.hom.toAlgHom a)).symm

end LanglandsSpectral

end
