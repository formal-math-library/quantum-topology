/-
The classes of discs of a stretched stabilisation as those of the model of a long neck.
-/
import Canon.FloerAnalysis.Naturality.System
import Canon.Lemmas.FurtherTheory.FloerNaturality.Placement.SumPath
import Canon.Lemmas.FurtherTheory.FloerNaturality.PlainNeck.ConfinedTuples
import Canon.Lemmas.FloerTheory.Naturality.StabilisationPlacement
import Canon.Lemmas.FloerAnalysis.MINUS.Degeneration.Pairs

/-!
# The discs of a stretched stabilisation

The surface of a stretched stabilisation is biholomorphic to the model of a long neck, with the path
of the former as the split path of the model.  So the classes of discs of a stretched stabilisation
are those of the model, with their indices, multiplicities and discs.

## Main definitions

* `FurtherTheory.FloerNaturality.Placement.neckModel`: the model at a disc.
* `FurtherTheory.FloerNaturality.Placement.neckPath`: the path on the model.

## Main results

* `FurtherTheory.FloerNaturality.Placement.exists_homeomorph_model`: the biholomorphism.
-/

open Set Metric Topology Filter SymmetricProductSpace HeegaardFloer FloerAnalysis
open FloerAnalysis.StabilisationExample FloerTheory.NaturalityStabilisation
open FloerAnalysis.AnalyticBridge (pointed data)
open FloerAnalysis.Stab (oldMap newMap modelDiagram modelGenerator ModelSurface)
open scoped Manifold ContDiff Real ENNReal

noncomputable section

namespace FurtherTheory.FloerNaturality.Placement

/-- The circles of the model are carried to the old circles and the new one. -/
theorem image_range_modelCircles {D : PointedDiagram} {c : BoundaryCoordinates D.Surface 1}
    {Q : Type*} {F : ModelSurface c → Q} {e₁ : D.Surface → Q} {e₂ : AngleTorus → Q}
    {γ : Fin D.d → Circle → D.Surface} {δ δ' : Circle → AngleTorus}
    (hδ : torusShift '' range δ = range δ')
    (hold : ∀ k, ∀ q ∈ range (γ k), F (oldMap c q) = e₁ q)
    (hnew : ∀ y ∈ range δ, F (newMap c (torusShift y)) = e₂ y) (o : Option (Fin D.d)) :
    F '' range (Stab.modelCircles D c γ δ' (finSuccEquivLast.symm o)) =
      o.elim (e₂ '' range δ) fun k => e₁ '' range (γ k) := by
  rcases o with _ | k
  · rw [finSuccEquivLast_symm_none, Stab.modelCircles, Fin.snoc_last, range_comp, ← hδ,
      ← image_comp, ← image_comp]
    exact image_congr hnew
  · rw [finSuccEquivLast_symm_some, Stab.modelCircles, Fin.snoc_castSucc, range_comp, ← image_comp]
    exact image_congr (hold k)

variable {X : BasedThreeManifold} {D : AnalyticDiagram X.orientation} {J : D.StructurePath}
  (hd : 0 < D.genus + 1 - 1)

/-- The generators of the model are carried to the tuples `x × {c}`. -/
theorem carries_modelGenerator {K : StabilisationDatum D J} {ε : Ioo (0 : ℝ) (1 / 4)} {S' : Type*}
    [TopologicalSpace S'] {h : K.ConnectedSum ε → S'}
    {c : BoundaryCoordinates (pointed D hd).Surface 1} (hc : (c.coord 0).target = ball 0 4)
    (hdis : Disjoint (c.coord 0).source (Manifold3.circleSet (pointed D hd).lower ∪
      Manifold3.circleSet (pointed D hd).upper ∪ range (pointed D hd).w))
    {H : ModelSurface c → S'}
    (hold : ∀ q ∈ (K.oldPart ε).source, H (oldMap c q) = h (K.oldPart ε q))
    (hnew : H (newMap c (AngleTorus.mk 1 1)) = h (K.newPart ε K.crossing)) {x : D.Generator}
    {n' : ℕ} {x' : SymmetricProductSpace S' n'} (hx : K.AppendsCrossing ε h x.1 x') :
    Carries H (modelGenerator hc hdis x).1 x' := by
  obtain ⟨p, σ, hp, rfl⟩ := hx
  have hps : ∀ k, p k ∈ (K.oldPart ε).source := fun k => by
    obtain ⟨t, ht, he⟩ := x.2.1
    obtain ⟨j, hj⟩ := mem_points_mk.1
      (he.symm ▸ hp ▸ mem_points_mk.2 ⟨k, rfl⟩ : p k ∈ points (mk t))
    exact mem_oldPart_source (Or.inl (mem_iUnion.2 ⟨j, hj ▸ ht j⟩))
  let P : Fin (D.genus + 1 - 1 + 1) → ModelSurface c :=
    Fin.cons (newMap c (AngleTorus.mk 1 1)) (oldMap c ∘ p)
  refine ⟨P, σ.trans (finSuccEquiv _).symm,
    (FloerAnalysis.Stab.gluePoint_mk (e := oldMap c) p (newMap c (AngleTorus.mk 1 1))).symm.trans
      (congrArg (fun q => FloerAnalysis.Stab.gluePoint (oldMap c) (q, _)) hp),
    congrArg SymmetricProductSpace.mk (funext fun i => ?_)⟩
  show H (P ((finSuccEquiv _).symm (σ i))) = h ((σ i).elim _ _)
  rcases σ i with _ | k
  · exact hnew
  · exact hold _ (hps k)

section Datum

variable {z : OpenPartialHomeomorph D.Surface ℂ}
  (hzm : z ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω D.Surface) (hz : closedBall (0 : ℂ) 1 ⊆ z.target)
  (hdisj : Disjoint (z.symm '' closedBall 0 1)
    ((⋃ i, range (D.lower i)) ∪ (⋃ i, range (D.upper i)) ∪ {D.basepoint}))
  (hnear : ∀ p : Fin (D.genus + 1 - 1) → D.Surface,
    (∃ k, p k ∈ z.symm '' closedBall 0 1) → SymmetricProductSpace.mk p ∈ D.nearDiagonal)
  (hJ : IsNearlySymmetricPathFor SymmetricProductSpace.mk D.nearDiagonal D.metric J)
  {r : ℝ} (hr : r ∈ Ioc (0 : ℝ) (1 / 16))

/-- The domains of the coordinates at a disc lie in the disc. -/
theorem neckCoordinates_source_subset :
    ((neckCoordinates hzm hz hr).coord 0).source ⊆ z.symm '' closedBall 0 1 := fun x hx => by
  obtain ⟨hxz, hlt⟩ := (mem_neckCoordinates_source hzm hz hr x).1 hx
  exact ⟨z x, mem_closedBall_zero_iff.2 (by linarith [hr.2]), z.left_inv hxz⟩

include hdisj in
/-- The coordinates at a disc avoid the circles and the basepoint. -/
theorem disjoint_neckCoordinates : Disjoint ((neckCoordinates hzm hz hr).coord 0).source
    (Manifold3.circleSet (pointed D hd).lower ∪ Manifold3.circleSet (pointed D hd).upper ∪
      range (pointed D hd).w) :=
  (hdisj.mono_left (neckCoordinates_source_subset hzm hz hr)).mono_right
    (union_subset_union Subset.rfl (by rintro - ⟨-, rfl⟩; rfl))

/-- The model of the diagram stabilised at a disc, for a neck parameter. -/
abbrev neckModel : PointedDiagram :=
  modelDiagram (pointed D hd) (neckCoordinates hzm hz hr) (neckCoordinates_target hzm hz hr)
    (disjoint_neckCoordinates hd hzm hz hdisj hr)

/-- The generators of the model. -/
abbrev neckGenerator : D.Generator ≃ (neckModel hd hzm hz hdisj hr).Generator :=
  modelGenerator (D := pointed D hd) (neckCoordinates_target hzm hz hr)
    (disjoint_neckCoordinates hd hzm hz hdisj hr)

variable (J) in
/-- The path of the stretched stabilisation on the model. -/
abbrev neckPath : MinusContinuation.DiagramPath (neckModel hd hzm hz hdisj hr) :=
  plainPath (D := pointed D hd) (neckCoordinates hzm hz hr) (neckCoordinates_target hzm hz hr)
    (disjoint_neckCoordinates hd hzm hz hdisj hr) modelCutoff J

/-- **The connected sum at a disc is the model** of a long neck, by a biholomorphism that carries
the circles, the path and the generators. -/
theorem exists_homeomorph_model {ε : Ioo (0 : ℝ) (1 / 4)} (hε : ε.1 ∈ Ioc (0 : ℝ) (1 / 16)) :
    let K := steepDatum hzm hz hdisj hnear hJ
    ∃ (F : (neckModel hd hzm hz hdisj hε).Surface ≃ₜ K.ConnectedSum ε)
        (τ : Fin (D.genus + 1) ≃ Fin (neckModel hd hzm hz hdisj hε).d),
      MDifferentiable 𝓘(ℂ) 𝓘(ℂ) F ∧ MDifferentiable 𝓘(ℂ) 𝓘(ℂ) F.symm ∧
      IntertwinesPaths F (neckPath J hd hzm hz hdisj hε) (K.path ε) ∧
      (∀ i, K.lowerCurves ε i =
        F '' range ((neckModel hd hzm hz hdisj hε).lower (τ i))) ∧
      (∀ i, K.upperCurves ε i =
        F '' range ((neckModel hd hzm hz hdisj hε).upper (τ i))) ∧
      (∀ q ∈ (K.oldPart ε).source, F (oldMap (neckCoordinates hzm hz hε) q) = K.oldPart ε q) ∧
      ∀ (x : D.Generator) (x' : SymmetricProductSpace (K.ConnectedSum ε) (D.genus + 1)),
        K.AppendsCrossing ε id x.1 x' → Carries F (neckGenerator hd hzm hz hdisj hε x).1 x' := by
  intro K
  obtain ⟨F, hF, hF', hFo, hFn, hFJ⟩ := exists_model_steepDatum hzm hz hdisj hnear hJ ε hε
  have hcross : torusShift (AngleTorus.mk (Circle.exp π) (Circle.exp π)) = AngleTorus.mk 1 1 := by
    rw [torusShift_mk, ← Circle.exp_add, ← two_mul, Circle.exp_two_pi]
  have hsrc := Stab.torusCircles_subset_source (neckCoordinates hzm hz hε)
    (neckCoordinates_target hzm hz hε)
  refine ⟨F, (finSuccEquiv D.genus).trans finSuccEquivLast.symm, hF, hF', hFJ, fun i => ?_,
    fun i => ?_, hFo, fun x x' hx => carries_modelGenerator hd _ _ hFo
      (hcross ▸ hFn _ (hcross.symm ▸ hsrc (Or.inl ⟨1, rfl⟩))) hx⟩
  · refine Eq.trans ?_ (image_range_modelCircles (D := pointed D hd)
      image_torusShift_newLower (fun k q hq => hFo q (mem_oldPart_source
        (Or.inl (mem_iUnion.2 ⟨k, hq⟩)))) (fun y hy => hFn y (hsrc (Or.inl
          (image_torusShift_newLower ▸ mem_image_of_mem _ hy)))) (finSuccEquiv D.genus i)).symm
    cases i using Fin.cases <;> rfl
  · refine Eq.trans ?_ (image_range_modelCircles (D := pointed D hd)
      image_torusShift_newUpper (fun k q hq => hFo q (mem_oldPart_source
        (Or.inr (mem_iUnion.2 ⟨k, hq⟩)))) (fun y hy => hFn y (hsrc (Or.inr
          (image_torusShift_newUpper ▸ mem_image_of_mem _ hy)))) (finSuccEquiv D.genus i)).symm
    cases i using Fin.cases <;> rfl

end Datum

end FurtherTheory.FloerNaturality.Placement

end
