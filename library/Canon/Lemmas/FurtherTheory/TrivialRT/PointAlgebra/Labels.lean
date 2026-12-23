import Canon.Lemmas.FurtherTheory.PointDefects.PointAlgebraMap
import Canon.Lemmas.FurtherTheory.PointDefects.PointAlgebraUnique
import Canon.Lemmas.FurtherTheory.PointDefects.TwicePunctured
import Canon.Lemmas.FurtherTheory.TrivialRT.EulerDataMap
import Canon.Lemmas.FurtherTheory.TrivialRT.PointAlgebra.Region
import Canon.Lemmas.FurtherTheory.TrivialRT.PointAlgebra.Surface

/-!
# The weights of the Euler completion

The Euler completion adds to every label of regions and surfaces an invertible label of points on
it.  In the trivial Reshetikhin–Turaev theory the labels of points in a region form the field, and
those on a surface the centre of its algebra.

## Main results

* `FurtherTheory.TrivialRT.exists_isPointLabelAlgebra_iff`: the algebras of labels of points.
* `FurtherTheory.TrivialRT.exists_bijective_surfaceLabel`: the completed labels of surfaces.
-/

universe u

open CategoryTheory MonoidalCategory DefectTQFT DefectTQFT.StratifiedComplex

noncomputable section

namespace FurtherTheory.TrivialRT

variable {k : Type u} [Field k]

/-- The data without insertions are a part of the completed ones. -/
theorem Insertions.eulerMap_injective (w : Insertions k) :
    ∀ i, Function.Injective (w.eulerMap.label i)
  | 0 => fun x => x.elim
  | 1 => fun x y h => by
    obtain ⟨n, L, V, ρ, _, _, _, r⟩ := x
    obtain ⟨m, L', V', ρ', _, _, _, r'⟩ := y
    obtain ⟨rfl, hL, -, rfl, hV⟩ := LineMultimodule.mk.inj h
    obtain rfl : L = L' := funext fun i => Prod.ext
      (w.label_injective (congrArg Prod.fst (congrFun (eq_of_heq hL) i)))
      (congrArg Prod.snd (congrFun (eq_of_heq hL) i) :)
    simp only [heq_eq_eq] at hV
    obtain ⟨rfl, rfl, rfl, h⟩ := hV
    obtain rfl : r = r' := funext fun i => funext fun hi =>
      congrFun (congrFun (eq_of_heq h) i) hi
    rfl
  | 2 => fun _ _ => w.label_injective
  | 3 => fun _ _ _ => rfl

/-- **The weights of the Euler completion.**  Let `Z` be the trivial Reshetikhin–Turaev theory on
the data without weights, completed by points.  The labels of points in a region form the algebra
`k`, and those on a surface the centre of its algebra `A`.  So the weights in the labels of
`DefectTQFT.eulerRTData`, the units of these algebras, are the invertible labels of points. -/
theorem exists_isPointLabelAlgebra_iff {P : Type (u + 1)} {σ : P → PointSphere (defectData k)}
    {Z : DefectObj (withPoints σ) ⥤ ModuleCat.{u} k} [Z.Braided] (hZ : IsPointComplete Z)
    {Z' : DefectObj (eulerRTData k) ⥤ ModuleCat.{u} k} [Z'.Braided] {ι}
    (hZ' : IsEulerRTTheory Z' ι)
    (e : (addPoints σ).functor ⋙ Z ≅ (1 : Insertions k).eulerMap.functor ⋙ Z')
    [NatTrans.IsMonoidal e.hom] {S : PointSphere (defectData k)}
    {B : DefectBordism (DefectObj.empty (defectData k)) S.1} {R : Type u} [Ring R] [Algebra k R] :
    (IsStratumBall B ⟨3, PUnit.unit⟩ →
      ((∃ e : R ≃ PointLabel σ S, IsPointLabelAlgebra Z B e) ↔ Nonempty (R ≃ₐ[k] k))) ∧
    ∀ A : SurfaceAlgebra k, IsStratumBall B ⟨2, A⟩ →
      ((∃ e : R ≃ PointLabel σ S, IsPointLabelAlgebra Z B e) ↔
        Nonempty (R ≃ₐ[k] Subalgebra.center k A.carrier)) := by
  let h := (1 : Insertions k).eulerMap
  have : NatTrans.IsMonoidal e.symm.hom := inferInstanceAs (NatTrans.IsMonoidal e.inv)
  have key {A : Type u} [Ring A] [Algebra k A] {f : A →ₗ[k] Z'.obj (h.pointSphere S).1}
      (hf : IsPointAlgebra (S := h.pointSphere S) Z' (h.bordism B) f)
      (hB : ∃ W, IsTwicePunctured B.toHom W) :
      (∃ e : R ≃ PointLabel σ S, IsPointLabelAlgebra Z B e) ↔ Nonempty (R ≃ₐ[k] A) := by
    obtain ⟨g, hg⟩ := ((hf.comp (Insertions.eulerMap_injective 1)).of_iso e.symm).exists_equiv hZ
    exact ⟨fun ⟨e, he⟩ => ((hg.iff_exists_algEquiv hZ hB).1 he).nonempty, fun ⟨φ⟩ =>
      ⟨φ.toEquiv.trans g, (hg.iff_exists_algEquiv hZ hB).2 ⟨φ, fun _ => rfl⟩⟩⟩
  refine ⟨fun hB => key (EulerRT.isPointAlgebra_region hZ' (hB.map h))
    (exists_isTwicePunctured (show 1 ≤ 3 by decide) hB), fun A hB => ?_⟩
  obtain ⟨f, hf⟩ := EulerRT.isPointAlgebra_surface (S := h.pointSphere S) hZ' (hB.map h)
  exact key (A := Subalgebra.center k A.carrier) (f := f) hf
    (exists_isTwicePunctured (show 1 ≤ 2 by decide) hB)

/-- **The surface labels of the Euler completion** are the triples of its definition: a surface
label `A` of the theory `Z` that is complete for points, an invertible label of points on this
surface, and an invertible label of points in each of the two regions beside it. -/
theorem exists_bijective_surfaceLabel {P : Type (u + 1)} {σ : P → PointSphere (defectData k)}
    {Z : DefectObj (withPoints σ) ⥤ ModuleCat.{u} k} [Z.Braided] (hZ : IsPointComplete Z)
    {Z' : DefectObj (eulerRTData k) ⥤ ModuleCat.{u} k} [Z'.Braided] {ι}
    (hZ' : IsEulerRTTheory Z' ι)
    (e : (addPoints σ).functor ⋙ Z ≅ (1 : Insertions k).eulerMap.functor ⋙ Z')
    [NatTrans.IsMonoidal e.hom] {S : SurfaceAlgebra k → PointSphere (defectData k)}
    {B : ∀ A, DefectBordism (DefectObj.empty (defectData k)) (S A).1}
    (hB : ∀ A, IsStratumBall (B A) ⟨2, A⟩) {W : SurfaceAlgebra k → Type u} [∀ A, Ring (W A)]
    [∀ A, Algebra k (W A)] {f : ∀ A, W A ≃ PointLabel σ (S A)}
    (hf : ∀ A, IsPointLabelAlgebra Z (B A) (f A)) {T : PointSphere (defectData k)}
    {C : DefectBordism (DefectObj.empty (defectData k)) T.1} (hC : IsStratumBall C ⟨3, PUnit.unit⟩)
    {R : Type u} [Ring R] [Algebra k R] {g : R ≃ PointLabel σ T} (hg : IsPointLabelAlgebra Z C g) :
    ∃ (φ : ∀ A, W A ≃ₐ[k] Subalgebra.center k A.carrier) (ψ : R ≃ₐ[k] k),
      Function.Bijective fun x : (A : SurfaceAlgebra k) × (W A)ˣ × Rˣ × Rˣ =>
        (⟨x.1, Units.mapEquiv (φ x.1) x.2.1, Units.mapEquiv ψ x.2.2.1, Units.mapEquiv ψ x.2.2.2⟩ :
          SurfaceLabel k) := by
  let φ A := (((exists_isPointLabelAlgebra_iff hZ hZ' e).2 A (hB A)).1 ⟨f A, hf A⟩).some
  obtain ⟨ψ⟩ := ((exists_isPointLabelAlgebra_iff hZ hZ' e).1 hC).1 ⟨g, hg⟩
  exact ⟨φ, ψ, Function.bijective_iff_has_inverse.2 ⟨fun s => ⟨s.toSurfaceAlgebra,
    (Units.mapEquiv (φ s.toSurfaceAlgebra)).symm s.euler, (Units.mapEquiv ψ).symm s.source,
    (Units.mapEquiv ψ).symm s.target⟩, fun x => by simp only [MulEquiv.symm_apply_apply],
    fun s => by simp only [MulEquiv.apply_symm_apply]⟩⟩

end FurtherTheory.TrivialRT
