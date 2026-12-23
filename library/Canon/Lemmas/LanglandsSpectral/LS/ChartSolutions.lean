import Canon.Lemmas.LanglandsSpectral.LS.HorizontalValues
import Canon.Lemmas.LanglandsStatement.LocalSystems.Atlas.FirstOrder.PointCharts

/-!
# A horizontal coadjoint section in a chart

Over a chart of the curve a horizontal coadjoint section gives a linear map from the Lie algebra
to the functions on the torsor over the chart, equivariant and killed by the derivation of the
connection, and nilpotent if the section is.

## Main results

* `LanglandsSpectral.chartValue_apply`: its values at the points of the chart.
* `LanglandsSpectral.coact_chartValue`: equivariance.
* `LanglandsSpectral.derivation_chartValue`: horizontality.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite AlgebraicGeometry
  HopfAlgebra ClassicalLanglands WithConv TrivSqZeroExt
  AlgebraicGeometry.Scheme.diagonalNeighbourhood
open LanglandsStatement.ProjectiveLine (baseDerivation baseDerivation_tmul)
open scoped TensorProduct

namespace LanglandsSpectral

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsSeparated X.hom]
  [SmoothOfRelativeDimension 1 X.hom]
  {A : LocalSystemPoint X ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k)))}
  (s : A.horizontalSections (coadjointComodule k H))
  {A₀ : Type u} [CommRing A₀] [Algebra k A₀] {ι : (Spec (.of A₀)).asOver (Spec (.of k)) ⟶ X}
  (r : SchemeTorsor.AffineRestriction A.toBunPoint.torsor (prodChart ι A.toBunPoint.algebra))

/-- The values of a horizontal section in the functions on the torsor over a chart. -/
abbrev chartValue : PointDerivation k H →ₗ[k] r.torsor.A :=
  pointValue (horizontalVector A s) r.point

/-- The value at a point of the chart. -/
theorem chartValue_apply {B : Type u} [CommRing B] [Algebra k B] (x : r.torsor.A →ₐ[k] B)
    (η : PointDerivation k H) :
    pointValue (horizontalVector A s) (algHomEquivSpec x ≫ r.point) η = x (chartValue s r η) :=
  pointValue_comp x r.point η

/-- The value at an image of a point is the image of its value. -/
theorem apply_pointValue_eq {Y : Over (Spec (CommRingCat.of k))}
    {P : SchemeTorsor ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))) Y}
    {v : totalSections Y.hom P.proj.left ⊤ ⊗[k] coadjointComodule k H}
    {B B' : Type u} [CommRing B] [Algebra k B] [CommRing B'] [Algebra k B'] {g : B →ₐ[k] B'}
    {p : (Spec (.of B)).asOver (Spec (.of k)) ⟶ P.tot}
    {q : (Spec (.of B')).asOver (Spec (.of k)) ⟶ P.tot} (hq : q = algHomEquivSpec g ≫ p)
    {η : PointDerivation k H} {z : B'} (hv : pointValue v q η = z) :
    g (pointValue v p η) = z := by
  subst hq
  rwa [pointValue_comp] at hv

/-- **The values in a chart are equivariant.** -/
theorem coact_chartValue (η : PointDerivation k H) :
    r.torsor.coaction.coact (chartValue s r η) = (chartValue s r).rTensor H
      (show PointDerivation k H ⊗[k] H from
        (adjointComodule k H).toRightComodule.coact η) := by
  let x : r.torsor.A →ₐ[k] r.torsor.A ⊗[k] H := Algebra.TensorProduct.includeLeft
  let g : WithConv (H →ₐ[k] r.torsor.A ⊗[k] H) := toConv Algebra.TensorProduct.includeRight
  have hx : ∀ t, r.torsor.isAlgebraCoaction.act x g t = r.torsor.coaction.coact t := fun t => by
    rw [RightComodule.IsAlgebraCoaction.act_apply]
    generalize r.torsor.coaction.coact t = z
    induction z using TensorProduct.induction_on with
    | zero => exact map_zero _
    | add a b ha hb => rw [map_add, ha, hb]
    | tmul a b => simp [x, g]
  have h := pointValue_act (s := horizontalVector A s) s.1.2 (algHomEquivSpec x ≫ r.point) g η
  have e1 := apply_pointValue_eq (r.lift_act x g) h
  have e3 : pointValue (horizontalVector A s) (algHomEquivSpec x ≫ r.point) =
      x.toLinearMap ∘ₗ chartValue s r := LinearMap.ext fun ξ => chartValue_apply s r x ξ
  have key : ∀ (c : PointDerivation k H →ₗ[k] r.torsor.A) (z : PointDerivation k H ⊗[k] H),
      TensorProduct.lift ((LinearMap.mul k (r.torsor.A ⊗[k] H)).compl₁₂ (x.toLinearMap ∘ₗ c)
        g.ofConv.toLinearMap) z = c.rTensor H z := fun c z => by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb => simp only [map_add, ha, hb]
    | tmul a b => simp [x, g]
  have e4 := LinearMap.congr_fun (congrArg (fun f : PointDerivation k H →ₗ[k] _ =>
    TensorProduct.lift
    ((LinearMap.mul k (r.torsor.A ⊗[k] H)).compl₁₂ f g.ofConv.toLinearMap)) e3)
      (show PointDerivation k H ⊗[k] H from (adjointComodule k H).toRightComodule.coact η)
  exact ((hx _).symm.trans e1).trans (e4.trans (key _ _))

/-- **The values in a chart are killed by the derivation of the connection.** -/
theorem derivation_chartValue {D : Derivation k A₀ A₀} {δ : Derivation k r.torsor.A r.torsor.A}
    (hδ : r.torsor.IsConnectionOver (baseDerivation A.toBunPoint.algebra D) δ)
    (hd : A.connection.HasDerivation r δ) (η : PointDerivation k H) :
    δ (chartValue s r η) = 0 := by
  obtain ⟨G, hG⟩ := δ.exists_algHom_dualNumber
  obtain ⟨c, hp, -, hc⟩ := SchemeTorsor.ConnectionAlongFst.HasDerivation.exists_pointAlong
    (d := baseDerivation A.toBunPoint.algebra D) hd (fun a => by simp) hδ.apply_algebraMap
    (F := inlAlgHom k r.torsor.A r.torsor.A) (G := G) (e := inr 1) (inr_mul_inr _ _ _)
    fun a => by rw [hG]; ext <;> simp [inlAlgHom, -DualNumber.inr_eq_smul_eps]
  have h : G (chartValue s r η) = inlAlgHom k r.torsor.A r.torsor.A (chartValue s r η) :=
    (apply_pointValue_eq hc (LinearMap.congr_fun (pointValue_pointAlong A s c _ hp) η)).trans
      (apply_pointValue_eq rfl rfl).symm
  rw [hG] at h
  simpa [inlAlgHom, -DualNumber.inr_eq_smul_eps] using congrArg TrivSqZeroExt.snd h

/-- The invariants vanish on the values in a chart of a nilpotent section. -/
theorem lift_chartValue_eq_zero [IsAlgClosed k] [CharZero k] (hs : A.IsNilpotentSection s) (n : ℕ)
    (hn : 0 < n)
    (p : SymmetricAlgebra k (PointDerivation k H))
    (hp : p ∈ LinearMap.range (SymmetricAlgebra.ι k (PointDerivation k H)) ^ n)
    (hinv : ∀ g : WithConv (H →ₐ[k] k), adjointOnPolynomials g p = p) :
    SymmetricAlgebra.lift (chartValue s r) p = 0 :=
  lift_pointValue_eq_zero hs r.point hn hp hinv

omit s in
/-- The torsor over a chart is of finite type over it. -/
theorem finiteType_torsor : Algebra.FiniteType (A.toBunPoint.algebra ⊗[k] A₀) r.torsor.A := by
  have : Algebra.FinitePresentation k H := Algebra.FinitePresentation.of_finiteType.1 inferInstance
  have := r.torsor.isTorsor.finitePresentation
  infer_instance

end LanglandsSpectral
