import Canon.Lemmas.HigherFusion.Ribbon.Framings.FromFrames
import Canon.Lemmas.HigherFusion.Ribbon.Framings.Nerve
import Canon.Lemmas.HigherFusion.Ribbon.Framings.Straight

/-!
# Solid framings of straightened constructible bundles

The matrices of a straightening at time zero turn the frames of a constructible bundle into a solid
framing.  This is compatible with both kinds of operators on bundles, so it is a map of simplicial
spaces.

## Main definitions

* `HigherFusion.ConstructibleBundle.IsStraightening.solidFraming`
* `HigherFusion.ConstructibleBundle.StraightChain.solidFraming`
* `HigherFusion.straightToSolid`: the map from straightened to solidly framed bundles.
-/

open CategoryTheory Opposite Set
open scoped Matrix

noncomputable section

namespace HigherFusion

namespace ConstructibleBundle

open ParameterSpace (cube)

variable {P : ParameterSpace} {m n q : ℕ}

namespace IsStraightening

variable {X : ConstructibleBundle P n} {K : ∀ j : Fin (n + 1),
  (P.prod (cube j)).Points (X.unzip j).dim → unitInterval → Matrix (Fin 3) (Fin 3) ℝ}

/-- The solid framing of a straightened constructible bundle. -/
def solidFraming (hK : X.IsStraightening K) : X.shape.SolidFraming :=
  X.solidFraming (fun j w => K j w 0)
    (fun j => (hK.continuousOn j).comp (f := fun w => (w, 0)) (by fun_prop)
      fun _ hw => ⟨hw, trivial⟩)
    (fun j w hw ho => (hK.injOn j w hw ho).image_of_comp)
    fun i j h w hw hi => (hK.link i j h w hw hi 0).symm

/-- It restricts along the operators of the simplex. -/
theorem solidFraming_reindex (hK : X.IsStraightening K) (θ : Fin (m + 1) →o Fin (n + 1)) :
    (hK.reindex θ).solidFraming = hK.solidFraming.reindex θ := by
  refine WalledBundle.SolidFraming.ext (funext fun j => funext fun x => ?_)
  set S := {x : (P.prod (cube j)).Points (X.unzip (θ j)).dim × (Fin (X.unzip (θ j)).dim → ℝ) |
    x.1.2 ∈ overCube P j}
  set T := ((X.reindex θ).unzip j).shape.tangents
  have hT : x ∈ T ↔ (unzipPoint θ j x.1, x.2) ∈ (X.unzip (θ j)).shape.tangents ∧ x ∈ S :=
    ⟨fun h => ⟨⟨h.1.1, tangentConeAt_mono (fun y hy => hy.1) h.2⟩, h.1.2⟩,
      fun h => ⟨⟨h.1.1, h.2⟩, tangentConeAt_mono (fun y hy => And.intro hy h.2) h.1.2⟩⟩
  change T.indicator (fun x => reindexStraight θ X K j x.1 0 *ᵥ (_ *ᵥ x.2)) x =
    S.indicator (fun x => (X.unzip (θ j)).tangentMap (fun w => K (θ j) w 0)
      (unzipPoint θ j x.1, x.2)) x
  by_cases h : x ∈ T
  · rw [indicator_of_mem h, indicator_of_mem (hT.1 h).2, FramedFamily.tangentMap_of_mem (hT.1 h).1,
      reindexStraight_of_mem θ K h.1]
    exact congrArg (fun A => K (θ j) (unzipPoint θ j x.1) 0 *ᵥ (A *ᵥ x.2))
      (indicator_of_mem h.1.2 _)
  · rw [indicator_of_notMem h, eq_comm, indicator_apply_eq_zero]
    exact fun hS => indicator_of_notMem (fun h' => h (hT.2 ⟨h', hS⟩)) _

end IsStraightening

namespace StraightChain

/-- The solid framings of a chain of straightened constructible bundles. -/
def solidFraming (c : StraightChain P q n) : c.toChain.shape.SolidFraming :=
  c.toChain.solidFraming (fun d => (c.isStraightening d).solidFraming)
    (fun d j w => c.straight d j w 0) (fun _ _ => rfl)
    fun d e j w hw => (c.straight_iso d e j w hw 0).symm

/-- They restrict along the operators of the simplex. -/
theorem solidFraming_reindex (c : StraightChain P q n) (θ : Fin (m + 1) →o Fin (n + 1)) :
    (c.reindex θ).solidFraming = c.solidFraming.reindex θ :=
  WalledBundle.Chain.SolidFraming.ext (funext fun d => (c.isStraightening d).solidFraming_reindex θ)

end StraightChain

end ConstructibleBundle

open ConstructibleBundle WalledBundle

/-- The map that takes the straightened constructible bundles to their solid framings. -/
def straightToSolid : straightBundles linkedBundles ⟶ solidBundles where
  app _ :=
    { app := fun _ =>
        { app := fun _ => TypeCat.ofHom fun c => ⟨c.1.toChain.shape, c.1.solidFraming, c.2⟩
          naturality := fun _ _ _ => rfl }
      naturality := fun _ _ _ => rfl }
  naturality _ _ θ := by
    ext A L c : 5
    exact SolidChain.ext_of_map rfl fun d j => heq_of_eq <|
      congrArg (fun φ => (Chain.SolidFraming.framing φ d).map j)
        (c.1.solidFraming_reindex θ.unop.toOrderHom)

end HigherFusion

end
