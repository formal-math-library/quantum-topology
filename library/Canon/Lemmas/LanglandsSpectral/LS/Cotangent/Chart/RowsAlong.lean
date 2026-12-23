import Canon.Lemmas.LanglandsSpectral.LS.Cotangent.Chart.RowClasses
import Canon.Lemmas.LanglandsSpectral.LS.Nilp.DifferentialRows

/-!
# Rows of lifts along a map of groups

Let a torsor with connection of `Spec H'` be the reduction of one of `Spec H` along a map of
groups.  A lift of the latter whose row is the image by the differential of a row of a lift of the
former has that lift as a reduction, compatibly with the connections.

## Main definitions

* `LanglandsSpectral.HomAlong.differentialRowsLinear`

## Main results

* `LanglandsSpectral.HomAlong.rowsDerivativeLinear_differentialRows`
* `LanglandsSpectral.HomAlong.differentialRows_splitRows`
* `LanglandsSpectral.exists_homAlong_of_isRowOfLift`
-/

noncomputable section

open TensorProduct RightComodule RightComodule.IsAlgebraCoaction
open HopfAlgebra (AffineTorsor PointDerivation adjointCoact antipode)
open LanglandsStatement.ProjectiveLine (baseDerivation)
open ClassicalLanglands.BunG.TwoChartTorsor.AdjustedConnections (baseDerivation_map)

universe u

attribute [local instance] HopfAlgebra.AffineTorsor.rowsModule

namespace LanglandsSpectral

variable {k H H' : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing H']
  [HopfAlgebra k H'] [Algebra.FiniteType k H] {π : H →ₐc[k] H'} {n n' : ℕ}
  {d : Fin n → Fin n → H} {b : Module.Basis (Fin n) k (PointDerivation k H)}
  {d' : Fin n' → Fin n' → H'} {b' : Module.Basis (Fin n') k (PointDerivation k H')}
  (hb : ∀ j, adjointCoact k H (b j) = ∑ i, b i ⊗ₜ d i j)

variable [Algebra.FiniteType k H']
  (hb' : ∀ j, adjointCoact k H' (b' j) = ∑ i, b' i ⊗ₜ d' i j)
  (hd : FDComod.IsComatrix (k := k) fun i l ↦ antipode k (d l i))
  {R R' S : Type u} [CommRing R] [Algebra k R] [CommRing R'] [Algebra k R'] [CommRing S]
  [Algebra k S] {D : Derivation k S S}
  {T : AffineTorsor k H (R ⊗[k] S)} {T' : AffineTorsor k H' (R ⊗[k] S)}
  (f : HomAlong π (AlgHom.id k (R ⊗[k] S)) T T')

/-- The differential, over the parameters. -/
def HomAlong.differentialRowsLinear :
    T'.rows (fun i l ↦ antipode k (d' l i)) →ₗ[R] T.rows (fun i l ↦ antipode k (d l i)) where
  toFun := f.differentialRows hb hb' hd
  map_add' := map_add _
  map_smul' r v := (f.differentialRows hb hb' hd).map_smul (algebraMap R (R ⊗[k] S) r) v

/-- The differential over the parameters is the differential. -/
@[simp]
theorem HomAlong.differentialRowsLinear_apply (v : T'.rows (fun i l ↦ antipode k (d' l i))) :
    f.differentialRowsLinear hb hb' hd v = f.differentialRows hb hb' hd v :=
  rfl

/-- **The differential commutes with derivatives.** -/
theorem HomAlong.rowsDerivativeLinear_differentialRows {δ : Derivation k T.A T.A}
    (hδ : T.IsConnectionOver (baseDerivation R D) δ) {δ' : Derivation k T'.A T'.A}
    (hδ' : T'.IsConnectionOver (baseDerivation R D) δ')
    (hf : ∀ a, f.toAlgHom (δ a) = δ' (f.toAlgHom a))
    (v : T'.rows (fun i l ↦ antipode k (d' l i))) :
    f.differentialRows hb hb' hd (rowsDerivativeLinear hδ' v) =
      rowsDerivativeLinear hδ (f.differentialRows hb hb' hd v) := by
  refine f.differentialRows_eq_of_apply hb hb' hd fun h ↦ ?_
  have e := congrArg δ' (f.apply_formOfRow_differentialRows hb hb' hd v h)
  rw [← hf] at e
  simp only [formOfRow_apply, map_sum, Derivation.map_smul, map_smul] at e ⊢
  exact e

variable {V : Type u} [AddCommGroup V] [Module R V] {ι : R →ₐ[k] R'} {p : R' →ₐ[k] R}
  {z : V →+ R'} (hz : IsSplitExtension ι p z) {E : AffineTorsor k H (R' ⊗[k] S)}
  {E' : AffineTorsor k H' (R' ⊗[k] S)} (g : HomAlong π (AlgHom.id k (R' ⊗[k] S)) E E')

/-- The differential carries rows of tensors to rows of tensors. -/
theorem HomAlong.differentialRows_splitRows
    (c : AffineTorsor.Hom (Algebra.TensorProduct.map ι (AlgHom.id k S)) T E)
    (c' : AffineTorsor.Hom (Algebra.TensorProduct.map ι (AlgHom.id k S)) T' E')
    (hc : ∀ a, g.toAlgHom (c.toAlgHom a) = c'.toAlgHom (f.toAlgHom a))
    (t : T'.rows (fun i l ↦ antipode k (d' l i)) ⊗[R] V) :
    g.differentialRows hb hb' hd (splitRows hz c' t) =
      splitRows hz c ((f.differentialRowsLinear hb hb' hd).rTensor V t) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul x v =>
    rw [splitRows_tmul, LinearMap.map_smul, LinearMap.rTensor_tmul, splitRows_tmul]
    refine congrArg _ (g.differentialRows_eq_of_apply hb hb' hd fun h ↦ ?_)
    have e := congrArg c'.toAlgHom (f.apply_formOfRow_differentialRows hb hb' hd x h)
    rw [← hc] at e
    simp only [formOfRow_apply, map_sum, map_smul] at e ⊢
    exact e

include hd hb hb' in
/-- **Lifts whose rows correspond by the differential correspond along the map of groups.**  A
lift with a row of a torsor with connection and a lift with a row of its reduction, the one row
being the image by the differential of the other, have a map along the map of groups over that of
the torsors, which commutes with the connections. -/
theorem exists_homAlong_of_isRowOfLift
    {q : AffineTorsor.Hom (Algebra.TensorProduct.map p (AlgHom.id k S)) E T}
    {q' : AffineTorsor.Hom (Algebra.TensorProduct.map p (AlgHom.id k S)) E' T'}
    {δ : Derivation k T.A T.A} {δ' : Derivation k T'.A T'.A}
    (hf : ∀ a, f.toAlgHom (δ a) = δ' (f.toAlgHom a))
    {δE : Derivation k E.A E.A} (hE : E.IsConnectionOver (baseDerivation R' D) δE)
    {δE' : Derivation k E'.A E'.A} (hE' : E'.IsConnectionOver (baseDerivation R' D) δE')
    {t' : T'.rows (fun i l ↦ antipode k (d' l i)) ⊗[R] V} (h' : IsRowOfLift hz q' hb' δ' δE' t')
    (h : IsRowOfLift hz q hb δ δE ((f.differentialRowsLinear hb hb' hd).rTensor V t')) :
    ∃ g : HomAlong π (AlgHom.id k (R' ⊗[k] S)) E E',
      (∀ a, q'.toAlgHom (g.toAlgHom a) = f.toAlgHom (q.toAlgHom a)) ∧
        ∀ a, g.toAlgHom (δE a) = δE' (g.toAlgHom a) := by
  obtain ⟨c', hqc', hc'⟩ := h'
  obtain ⟨c, hqc, hc⟩ := h
  obtain ⟨g, hgc, -⟩ := HomAlong.existsUnique_extend c (χ := AlgHom.id k (R' ⊗[k] S))
    (χ' := Algebra.TensorProduct.map ι (AlgHom.id k S)) (fun _ ↦ rfl)
    (f.homComp c' (χ := Algebra.TensorProduct.map ι (AlgHom.id k S)) fun _ ↦ rfl)
  have hgc' : ∀ a, g.toAlgHom (c.toAlgHom a) = c'.toAlgHom (f.toAlgHom a) := DFunLike.congr_fun hgc
  refine ⟨g, fun x ↦ ?_, fun x ↦ ?_⟩
  · induction x using c.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | mul x a =>
      simp only [map_mul, g.map_algebraMap, q.map_algebraMap, q'.map_algebraMap, f.map_algebraMap,
        hgc', hqc, hqc', AlgHom.id_apply]
  · have hrow := g.apply_rowDerivation hb hb' (g.apply_formOfRow_differentialRows hb hb' hd
      (splitRows hz c' t'))
    rw [f.differentialRows_splitRows hb hb' hd hz g c c' hgc'] at hrow
    induction x using c.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | mul x a =>
      have e₁ := hc a
      have e₂ := hc' (f.toAlgHom a)
      rw [Derivation.sub_apply, map_one, one_mul, sub_eq_iff_eq_add] at e₁ e₂
      have e : g.toAlgHom (δE (c.toAlgHom a)) = δE' (g.toAlgHom (c.toAlgHom a)) := by
        rw [e₁, map_add, hrow, hgc', hgc', e₂, hf]
      simp only [Derivation.leibniz, smul_eq_mul, map_add, map_mul, g.map_algebraMap, e,
        hE.apply_algebraMap, hE'.apply_algebraMap, AlgHom.id_apply]

end LanglandsSpectral

end
