import Canon.Lemmas.FoundationalLemmas.SphereLSpectrum.Action
import Canon.Lemmas.FoundationalLemmas.IsometryColimitTopology

/-!
# The laws of the action of the linear isometries on an L-spectrum

## Main results

* `FoundationalLemmas.SAlgebra.actMap`: the action of one isometry, as a map of spectra.
* `FoundationalLemmas.SAlgebra.act_structureMap_apply`, `act_id`, `act_act`: its laws.
* `FoundationalLemmas.SAlgebra.continuous_thom_act`: it is continuous on Thom spaces.
-/

universe u v

open CategoryTheory CoordinateFree OnePoint
open CoordinateFree.IndexingSet (mapIsometry)
open FoundationalLemmas.SphereLSpectrum (allLevels)

noncomputable section

namespace FoundationalLemmas.SAlgebra

variable {U : Type u} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  {𝕃 : LinearIsometriesMonad.{u, v} U} (M : LSpectrum 𝕃)

/-- The action of `k`, as a map of spectra `M → k*M`. -/
def actMap (k : LinearIsometrySpace U U) :
    M.A ⟶ (Spectrum.pullback k.toLinearIsometry).obj M.A :=
  ObjectProperty.homMk ((𝕃.ι M.A).hom k) ≫ (Spectrum.pullback k.toLinearIsometry).map M.a

/-- The action fixes base points. -/
theorem act_base (k : LinearIsometrySpace U U) (V : allLevels U) :
    LSpectrum.act M k V (M.A.obj.base V) = M.A.obj.base _ :=
  (actMap M k).hom.map_base V

/-- The action commutes with structure maps at finite points. -/
theorem act_structureMap_apply (k : LinearIsometrySpace U U) {V W : allLevels U} (h : V.1 ≤ W.1)
    (x : M.A.obj.space V) (a : ↥(W.1 ⊓ V.1ᗮ))
    (b : ↥((mapIsometry k.toLinearIsometry W).1 ⊓ (mapIsometry k.toLinearIsometry V).1ᗮ))
    (e : (b : U) = k a) :
    LSpectrum.act M k W (M.A.obj.structureMap V W h (x, OnePoint.some a)) =
      M.A.obj.structureMap _ _ (Submodule.map_mono h)
        (LSpectrum.act M k V x, OnePoint.some b) := by
  refine ((actMap M k).hom.map_structureMap V W h (x, OnePoint.some a)).trans ?_
  exact congrArg (fun c => M.A.obj.structureMap _ _ (Submodule.map_mono h)
    (LSpectrum.act M k V x, OnePoint.some c)) (Subtype.ext e.symm)

/-- The identity acts trivially. -/
theorem act_id (V : allLevels U) (x : M.A.obj.space V) :
    LSpectrum.act M ⟨LinearIsometry.id⟩ V x ≍ x := by
  refine (SphereLSpectrum.hom_map_heq M.a ?_ (𝕃.η_eq M.A V x).symm).trans (heq_of_eq ?_)
  · exact Subtype.ext (Submodule.map_id V.1)
  · exact congrArg (fun f : M.A ⟶ M.A => f.hom.map V x) M.unit

/-- The action is associative. -/
theorem act_act (g h : LinearIsometrySpace U U) (V : allLevels U) (x : M.A.obj.space V) :
    LSpectrum.act M g _ (LSpectrum.act M h V x) ≍
      LSpectrum.act M ⟨g.toLinearIsometry.comp h.toLinearIsometry⟩ V x := by
  refine (heq_of_eq ?_).trans
    (SphereLSpectrum.hom_map_heq M.a ?_ (𝕃.μ_eq M.A g h V x))
  · refine Eq.trans ?_ (congrArg (fun f : 𝕃.toMonad.obj (𝕃.toMonad.obj M.A) ⟶ M.A =>
      f.hom.map _ (((𝕃.ι (𝕃.toMonad.obj M.A)).hom g).map (mapIsometry h.toLinearIsometry V)
        (((𝕃.ι M.A).hom h).map V x))) M.assoc).symm
    exact congrArg (M.a.hom.map _) (𝕃.map_ι M.a g _ _).symm
  · exact Subtype.ext (Submodule.map_comp _ _ V.1).symm

/-- The action is continuous on the Thom spaces over compact sets of isometries. -/
theorem continuous_thom_act (K : Set (LinearIsometrySpace U U)) (hK : IsCompact K)
    (V W : allLevels U) (hW : ∀ t ∈ K, (mapIsometry t.toLinearIsometry V).1 ≤ W.1) :
    Continuous fun q : OnePoint {p : LinearIsometrySpace U U × W.1 //
        p.1 ∈ K ∧ (p.2 : U) ∈ (mapIsometry p.1.toLinearIsometry V).1ᗮ} × M.A.obj.space V =>
      q.1.elim (M.A.obj.base W) fun p => M.A.obj.structureMap _ W (hW _ p.2.1)
        (LSpectrum.act M p.1.1 V q.2, OnePoint.some ⟨p.1.2, p.1.2.2, p.2.2⟩) := by
  refine ((M.a.hom.map W).continuous.comp
    ((𝕃.ι M.A).continuous_thom K hK V W hW)).congr ?_
  rintro ⟨q, x⟩
  induction q using OnePoint.rec with
  | infty => exact M.a.hom.map_base W
  | coe p => exact M.a.hom.map_structureMap _ _ _ _

end FoundationalLemmas.SAlgebra
