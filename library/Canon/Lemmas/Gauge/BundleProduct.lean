/-
The product of a manifold with a smooth principal bundle, and connections on it.
-/
import Canon.Geometry.Manifold.ChernSimons.Connection
import Canon.Lemmas.Gauge.ConnectionPullback
import Canon.Lemmas.Topology.FiberBundle.PrincipalProd

/-!
# The product of a manifold with a smooth principal bundle

For a smooth manifold `X` and a smooth principal `G`-bundle `P → M` the product `X × P → X × M`,
the group acting on the second factor, is a smooth principal bundle for the charts of the product,
and the pullback of a connection on `P` by the second projection is a connection on it.

## Main results

* `PrincipalBundle.IsSmooth.prod`: the product is a smooth principal bundle.
* `PrincipalBundle.IsConnection.prod`: `pr^* Θ` is a connection on the product.
-/

open Bundle MulOpposite Set
open scoped Manifold ContDiff

universe u

noncomputable section

namespace PrincipalBundle

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] {HM : Type*} [TopologicalSpace HM]
  {IM : ModelWithCorners ℝ EM HM}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {M : Type*} [TopologicalSpace M] [ChartedSpace HM M]
  [IsManifold IM ∞ M] {P : PrincipalBundle.{u} G M} [ChartedSpace H' P.E] [IsManifold I' ∞ P.E]
  {EX : Type*} [NormedAddCommGroup EX] [NormedSpace ℝ EX] {HX : Type*} [TopologicalSpace HX]
  (IX : ModelWithCorners ℝ EX HX) (X : Type u) [TopologicalSpace X] [ChartedSpace HX X]
  [IsManifold IX ∞ X]

variable (P) in
/-- The charts of the product on the total space of the product bundle `X × P → X × M`. -/
@[reducible]
def prodTotalChartedSpace :
    ChartedSpace (ModelProd HX H') (P.prod X (Homeomorph.refl (X × M))).E :=
  inferInstanceAs (ChartedSpace (ModelProd HX H') (X × P.E))

variable (P I') in
/-- The total space of the product bundle is a smooth manifold. -/
theorem isManifold_prodTotal :
    letI := P.prodTotalChartedSpace (H' := H') (HX := HX) X
    IsManifold (IX.prod I') ∞ (P.prod X (Homeomorph.refl (X × M))).E :=
  inferInstanceAs (IsManifold (IX.prod I') ∞ (X × P.E))

/-- The product of a smooth manifold with a smooth principal bundle is a smooth principal
bundle. -/
theorem IsSmooth.prod (hP : P.IsSmooth IM I I') :
    letI := P.prodTotalChartedSpace (H' := H') (HX := HX) X
    haveI := P.isManifold_prodTotal I' IX X
    (P.prod X (Homeomorph.refl (X × M))).IsSmooth (IX.prod IM) I (IX.prod I') := by
  let _ := P.prodTotalChartedSpace (H' := H') (HX := HX) X
  have := P.isManifold_prodTotal I' IX X
  refine ⟨?_, fun b => ?_, ?_⟩
  · exact contMDiff_fst.prodMk (hP.contMDiff_proj.comp contMDiff_snd)
  · obtain ⟨e, hb, he, hsm, hsymm⟩ := hP.exists_trivialization b.2
    refine ⟨{ toFun := fun tp : X × P.E => ((tp.1, P.proj tp.2), (e tp.2).2)
              invFun := fun bg : (X × M) × G =>
                (bg.1.1, e.toOpenPartialHomeomorph.symm (bg.1.2, bg.2))
              source := {tp : X × P.E | tp.2 ∈ e.source}
              target := (univ ×ˢ e.baseSet) ×ˢ univ
              map_source' := fun tp htp => ⟨⟨mem_univ _, e.mem_source.mp htp⟩, mem_univ _⟩
              map_target' := fun bg hbg => by
                exact e.toOpenPartialHomeomorph.map_target (e.mem_target.mpr hbg.1.2)
              left_inv' := fun tp htp => Prod.ext rfl (e.symm_apply_mk_proj htp)
              right_inv' := fun bg hbg => by
                refine Prod.ext (Prod.ext rfl (e.proj_symm_apply' hbg.1.2)) ?_
                show (e (e.toOpenPartialHomeomorph.symm (bg.1.2, bg.2))).2 = bg.2
                rw [e.apply_symm_apply' hbg.1.2]
              open_source := e.open_source.preimage continuous_snd
              open_target := (isOpen_univ.prod e.open_baseSet).prod isOpen_univ
              continuousOn_toFun := (continuous_fst.continuousOn.prodMk
                (P.continuous_proj.comp continuous_snd).continuousOn).prodMk
                (continuous_snd.comp_continuousOn (e.continuousOn_toFun.comp
                  continuous_snd.continuousOn fun tp htp => htp))
              continuousOn_invFun := (continuous_fst.comp continuous_fst).continuousOn.prodMk
                (e.toOpenPartialHomeomorph.continuousOn_symm.comp
                  ((continuous_snd.comp continuous_fst).prodMk continuous_snd).continuousOn
                  fun bg hbg => e.mem_target.mpr hbg.1.2)
              baseSet := univ ×ˢ e.baseSet
              open_baseSet := isOpen_univ.prod e.open_baseSet
              source_eq := by
                ext tp
                exact ⟨fun h => ⟨mem_univ _, e.mem_source.mp h⟩, fun h => e.mem_source.mpr h.2⟩
              target_eq := rfl
              proj_toFun := fun _ _ => rfl }, ⟨mem_univ _, hb⟩, fun tp htp g => he tp.2 htp g, ?_, ?_⟩
    · exact (contMDiffOn_fst.prodMk
        ((hP.contMDiff_proj.comp contMDiff_snd).contMDiffOn)).prodMk
        (contMDiff_snd.comp_contMDiffOn (hsm.comp contMDiffOn_snd fun tp htp => htp))
    · exact (contMDiff_fst.comp contMDiff_fst).contMDiffOn.prodMk
        (hsymm.comp ((contMDiff_snd.comp contMDiff_fst).prodMk contMDiff_snd).contMDiffOn
          fun bg hbg => e.mem_target.mpr hbg.1.2)
  · exact (contMDiff_fst.comp contMDiff_fst).prodMk
      (hP.contMDiff_smul.comp ((contMDiff_snd.comp contMDiff_fst).prodMk contMDiff_snd))

variable [LieGroup I ∞ G]

/-- The pullback of a connection by the second projection is a connection on the product
bundle. -/
theorem IsConnection.prod {hP : P.IsSmooth IM I I'}
    {Θ : ∀ p : P.E, TangentSpace I' p →L[ℝ] GroupLieAlgebra I G}
    (hΘ : P.IsConnection I I' hP Θ) :
    letI := P.prodTotalChartedSpace (H' := H') (HX := HX) X
    haveI := P.isManifold_prodTotal I' IX X
    (P.prod X (Homeomorph.refl (X × M))).IsConnection I (IX.prod I') (hP.prod IX X)
      fun p : (P.prod X (Homeomorph.refl (X × M))).E => Θ (show X × P.E from p).2 ∘L
        mfderiv (IX.prod I') I'
          (fun q : (P.prod X (Homeomorph.refl (X × M))).E => (show X × P.E from q).2) p := by
  let _ := P.prodTotalChartedSpace (H' := H') (HX := HX) X
  have := P.isManifold_prodTotal I' IX X
  exact isConnection_comp_mfderiv (Q' := P.prod X (Homeomorph.refl (X × M))) (hP.prod IX X)
    (φ := fun p : X × P.E => p.2) contMDiff_snd (fun _ _ => rfl) hΘ

end PrincipalBundle
