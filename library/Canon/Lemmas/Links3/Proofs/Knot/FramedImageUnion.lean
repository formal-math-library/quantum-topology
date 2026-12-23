import Canon.Bridge.Proofs.Surgery.VectorFramed
import Canon.Lemmas.Links3.Proofs.Knot.LinkUnion
import Canon.Lemmas.Links3.Proofs.Topology.AmbientIsotopy
import Canon.Other.Proofs.Lemmas.Knot.SplitUnion.FramedLink
import Canon.Published3.Knot.FramedImage
import Canon.Published3.Knot.FramedUnion

/-!
# Images and unions of framed links in the two parts of the library

Some proofs use framed links `Canon.SpatialFramedLink` of `ℝ³`, of period one; with a numbering `e`
of its components such a link `F` is the official framed link
`Knot.FramedLink.ofPeriodOneFramed F e` of period `2π`. The image of a framed link under a stage of
an ambient isotopy, and the union of two framed links that do not meet, are the official ones.

## Main results

* `Published3.Links.ofPeriodOneFramed_stage`
* `Published3.Links.ofPeriodOneFramed_join`
-/

noncomputable section

open Knot.FramedLink

namespace Published3.Links

/-- **Images of framed links.** The image of a framed link under a stage of an ambient isotopy is
the official image under the diffeomorphism of that stage. -/
theorem ofPeriodOneFramed_stage (F : Canon.SpatialFramedLink) (ψ : Canon.AmbientIsotopy) (u : ℝ)
    {n : ℕ} (e : Fin n ≃ Fin F.numComponents) :
    ofPeriodOneFramed (F.stage ψ u) e =
      framedImage ((AmbientIsotopy.official ψ).stage u) (ofPeriodOneFramed F e) :=
  rfl

variable {F G : Canon.SpatialFramedLink} {m n : ℕ} (e : Fin m ≃ Fin F.numComponents)
  (e' : Fin n ≃ Fin G.numComponents)

/-- Two framed links are apart exactly when the official ones are disjoint. -/
theorem isApart_iff :
    F.IsApart G ↔ Disjoint (ofPeriodOneFramed F e).carrier (ofPeriodOneFramed G e').carrier := by
  refine Iff.trans ⟨fun h i j s t => h _ _ _ _, fun h i j s t => ?_⟩
    (LinkUnion.disjoint_carrier_iff _ _).symm
  have h := h (e.symm i) (e'.symm j) (2 * Real.pi * s) (2 * Real.pi * t)
  change F.curve (e (e.symm i)) _ ≠ G.curve (e' (e'.symm j)) _ at h
  rwa [e.apply_symm_apply, e'.apply_symm_apply, inv_mul_cancel_left₀ (by positivity),
    inv_mul_cancel_left₀ (by positivity)] at h

/-- **Unions of framed links.** The union of two framed links that are apart is the official union,
the components of the first link being numbered before those of the second. -/
theorem ofPeriodOneFramed_join (h : F.IsApart G) :
    ofPeriodOneFramed (F.join G h)
        (finSumFinEquiv.symm.trans ((e.sumCongr e').trans finSumFinEquiv)) =
      framedUnion (ofPeriodOneFramed F e) (ofPeriodOneFramed G e') ((isApart_iff e e').1 h) := by
  have h1 : ∀ i, (finSumFinEquiv.symm.trans ((e.sumCongr e').trans finSumFinEquiv))
      (Fin.castAdd n i) = Fin.castAdd _ (e i) := fun i =>
    congrArg (fun x => finSumFinEquiv (Sum.map e e' x)) (finSumFinEquiv_symm_apply_castAdd i)
  have h2 : ∀ j, (finSumFinEquiv.symm.trans ((e.sumCongr e').trans finSumFinEquiv))
      (Fin.natAdd m j) = Fin.natAdd _ (e' j) := fun j =>
    congrArg (fun x => finSumFinEquiv (Sum.map e e' x)) (finSumFinEquiv_symm_apply_natAdd j)
  refine ext' (fun i t => ?_) fun i t => ?_
  · induction i using Fin.addCases with
    | left i =>
      exact (congrFun ((congrArg (F.join G h).curve (h1 i)).trans (F.join_curve_left h _)) _).trans
        (congrFun (Fin.append_left (ofPeriodOneFramed F e).toFun _ i) t).symm
    | right j =>
      exact (congrFun ((congrArg (F.join G h).curve (h2 j)).trans (F.join_curve_right h _)) _).trans
        (congrFun (Fin.append_right _ (ofPeriodOneFramed G e').toFun j) t).symm
  · induction i using Fin.addCases with
    | left i =>
      exact (congrFun ((congrArg (F.join G h).framing (h1 i)).trans (F.join_framing_left h _))
        _).trans (congrFun (Fin.append_left (ofPeriodOneFramed F e).framing _ i) t).symm
    | right j =>
      exact (congrFun ((congrArg (F.join G h).framing (h2 j)).trans (F.join_framing_right h _))
        _).trans (congrFun (Fin.append_right _ (ofPeriodOneFramed G e').framing j) t).symm

end Published3.Links
