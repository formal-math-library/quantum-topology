/-
The regular part of an open part of an orbifold.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.OnPart
import Canon.Lemmas.FurtherProofs.Orbifold.Regular.Bundle

/-!
# The regular part of an open part

The regular points of an open part of an orbifold are those of the orbifold which lie in this part.
The inclusion identifies the bundles over the regular parts.

## Main definition

* `FurtherProofs.Orbifold.RegularPart.ofPart`: the inclusion.

## Main results

* `FurtherProofs.Orbifold.MetricBundle.isIdentification_ofPart`: the bundles.
* `FurtherProofs.Orbifold.RegularPart.isLocalDiffeomorph_ofPart`: the inclusion is a local
  diffeomorphism.
-/

open scoped Manifold ContDiff
open Set TopologicalSpace

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace RegularPart

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace I X] {O : Opens X}

namespace RegularPart

/-- The inclusion of the regular part of an open part. -/
def ofPart (x : RegularPart I O) : RegularPart I X := ⟨x.1.1, x.2⟩

theorem isOpenEmbedding_ofPart :
    Topology.IsOpenEmbedding (ofPart : RegularPart I O → RegularPart I X) :=
  .of_comp _ isOpenEmbedding_val (O.isOpenEmbedding'.comp isOpenEmbedding_val)

private theorem exists_isSheet_ofPart (x : RegularPart I O) :
    ∃ (e : OpenPartialHomeomorph (RegularPart I O) (Cover I O))
      (e' : OpenPartialHomeomorph (RegularPart I X) (Cover I X))
      (i : OpenPartialHomeomorph (coverOver I O) (Cover I X)), IsSheet e ∧ IsSheet e' ∧
        (∀ y, i y = y.1) ∧ x ∈ ((e ≫ₕ i) ≫ₕ e'.symm).source ∧
          EqOn ofPart ((e ≫ₕ i) ≫ₕ e'.symm) ((e ≫ₕ i) ≫ₕ e'.symm).source := by
  obtain ⟨e, he, hxe, -⟩ := exists_isSheet (proj_lift x.1)
  let i := (coverOver I O).openPartialHomeomorphSubtypeCoe ⟨lift (I := I) x.1⟩
  obtain ⟨e', he', hxe', hex'⟩ := exists_isSheet (x := ofPart x) (u := i (e x))
    (congrArg Subtype.val (he x hxe))
  have h1 : x ∈ ((e ≫ₕ i) ≫ₕ e'.symm).source := ⟨⟨hxe, mem_univ _⟩,
    (congrArg (· ∈ e'.target) hex').mp (e'.map_source hxe')⟩
  refine ⟨e, e', i, he, he', fun _ => rfl, h1, fun y hy => ?_⟩
  refine Subtype.ext ((congrArg Subtype.val (he y hy.1.1)).symm.trans ?_)
  exact (congrArg proj (e'.right_inv hy.2)).symm.trans (he' _ (e'.map_target hy.2))

end RegularPart

/-- **The inclusion of the regular part** of an open part identifies the bundles. -/
theorem MetricBundle.isIdentification_ofPart {n : ℕ} {T : MetricFrame I X n} {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] (F : MetricBundle T V)
    {j : OpenPartialHomeomorph (RegularPart I O) (RegularPart I X)}
    (hj : ∀ x ∈ j.source, j x = ofPart x) :
    (F.onPart O).onRegular.IsIdentification F.onRegular j := by
  refine .of_forall_exists fun x hx => ?_
  obtain ⟨e, e', i, he, he', hi, h1, h2⟩ := exists_isSheet_ofPart x
  have hi' : (F.onPart O).cover.IsIdentification F.cover i :=
    F.cover.isIdentification_pull _ fun _ _ => hi _
  refine ⟨_, ((MetricBundle.isIdentification_sheet _ he).trans hi').trans
    (F.isIdentification_sheet he').symm, h1, ?_⟩
  filter_upwards [j.open_source.mem_nhds hx, (OpenPartialHomeomorph.open_source _).mem_nhds h1]
    with y hy hy' using (hj y hy).trans (h2 hy')

/-- **The inclusion of the regular part** of an open part is a local diffeomorphism. -/
theorem RegularPart.isLocalDiffeomorph_ofPart :
    IsLocalDiffeomorph I I ∞ (ofPart : RegularPart I O → RegularPart I X) := fun x => by
  obtain ⟨e, e', i, he, he', hi, h1, h2⟩ := exists_isSheet_ofPart x
  have h3 {z : Cover I X} (hz : z ∈ i.target) : (i.symm z).1 = z :=
    (hi _).symm.trans (i.right_inv hz)
  have h4 : ContMDiffOn I I ∞ i.symm i.target := fun z hz =>
    (ContMDiffWithinAt.subtypeVal_comp_iff _ _ _ _).1
      (contMDiffWithinAt_id.congr (fun _ => h3) (h3 hz))
  refine ⟨{ toPartialEquiv := ((e ≫ₕ i) ≫ₕ e'.symm).toPartialEquiv
            open_source := ((e ≫ₕ i) ≫ₕ e'.symm).open_source
            open_target := ((e ≫ₕ i) ≫ₕ e'.symm).open_target
            contMDiffOn_toFun := he'.contMDiffOn_symm.comp'
              ((contMDiff_subtype_val.congr hi).contMDiffOn.comp' he.contMDiffOn)
            contMDiffOn_invFun := (he.contMDiffOn_symm.comp' h4).comp' he'.contMDiffOn }, h1, h2⟩

end FurtherProofs.Orbifold
