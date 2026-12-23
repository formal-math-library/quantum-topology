import Canon.Bordism.Ends
import Canon.Lemmas.Bordism.CircleBordism
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Bordism.SpaceBall

/-!
# `D³ × S¹` and the pair of pants times the circle

The product `S² × S¹` is a closed oriented 3-manifold, and the two domains of `ℝ³ × S¹` bounded by
copies of it which four-dimensional field theories use are bordisms: the closed ball times the
circle, from the empty manifold, and the ball minus two balls times the circle, from two copies of
`S² × S¹`. They are the products with the circle of the bordisms of
`FurtherProofs.DInvariant.BordismB.exists_spaceBall` and
`FurtherProofs.DInvariant.BordismB.exists_spaceBallMinusTwoBalls`.

## Main definitions and results

* `FurtherProofs.DInvariant.BordismB.SphereCircle.manifold`,
  `FurtherProofs.DInvariant.BordismB.SphereCircle.prod`: `S² × S¹`, charted over `ℝ³`.
* `FurtherProofs.DInvariant.BordismB.exists_thickenedCircle`: `D³ × S¹` as a bordism to `S² × S¹`.
  -/

open scoped Manifold ContDiff

open Set

noncomputable section

namespace FurtherProofs.DInvariant.BordismB

open _root_.BordismB

namespace SphereCircle

/-- The 2-sphere of `ℝ³`. -/
@[reducible] private def S2 : Type := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

/-- A linear identification of `ℝ² × ℝ¹` with `ℝ³`. -/
def coord : (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)) ≃L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  ContinuousLinearEquiv.ofFinrankEq (by simp)

/-- The change of model from `ℝ² × ℝ¹` to `ℝ³`. -/
def modelChange :
    OpenPartialHomeomorph (ModelProd (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 1)))
      (EuclideanSpace ℝ (Fin 3)) :=
  coord.toHomeomorph.toOpenPartialHomeomorph

/-- The change of model is smooth. -/
theorem contMDiffOn_modelChange :
    ContMDiffOn ((𝓡 2).prod (𝓡 1)) (𝓡 3) ∞ modelChange modelChange.source :=
  Manifold.contMDiffOn_of_model_eq (Φ := coord) (U := univ) coord.continuous.continuousOn
    coord.contDiff.contDiffOn (subset_univ _) fun _ _ => rfl

/-- The inverse change of model is smooth. -/
theorem contMDiffOn_modelChange_symm :
    ContMDiffOn (𝓡 3) ((𝓡 2).prod (𝓡 1)) ∞ modelChange.symm modelChange.target :=
  Manifold.contMDiffOn_of_model_eq (Φ := coord.symm) (U := univ)
    coord.symm.continuous.continuousOn coord.symm.contDiff.contDiffOn (subset_univ _)
    fun _ _ => rfl

/-- Every chart value of `S² × S¹` lies in the source of the change of model. -/
theorem chartAt_mem_source (x : S2 × Circle) :
    chartAt (ModelProd (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 1))) x x ∈
      modelChange.source :=
  mem_univ _

/-- The points of `S² × S¹`, charted over `ℝ³`. -/
@[reducible] def Carrier : Type := Manifold.ModelChange modelChange (S2 × Circle) chartAt_mem_source

instance : IsManifold (𝓡 3) ∞ Carrier :=
  Manifold.ModelChange.isManifold ((𝓡 2).prod (𝓡 1)) (𝓡 3) contMDiffOn_modelChange
    contMDiffOn_modelChange_symm (S2 × Circle) chartAt_mem_source

/-- The closed oriented 3-manifold `S² × S¹`, with the product orientation. -/
@[reducible] def manifold : ClosedOrientedManifold 3 where
  carrier := Carrier
  orientation := Manifold.ModelChange.orientation (contMDiffOn_modelChange.of_le (by simp))
    (contMDiffOn_modelChange_symm.of_le (by simp))
    ((Manifold.sphereOrientation 2).prod Surface.circleOrientation)

/-- The identification of `SphereCircle.manifold` with `S² × S¹`. -/
def prod : manifold.carrier ≃ₘ^∞⟮𝓡 3, (𝓡 2).prod (𝓡 1)⟯ S2 × Circle :=
  (Manifold.ModelChange.diffeomorph ((𝓡 2).prod (𝓡 1)) (𝓡 3) contMDiffOn_modelChange
    contMDiffOn_modelChange_symm (S2 × Circle) chartAt_mem_source).symm

/-- The identification with `S² × S¹` preserves orientation. -/
theorem preserves_prod :
    manifold.orientation.Preserves
      ((Manifold.sphereOrientation 2).prod Surface.circleOrientation) prod :=
  Manifold.ModelChange.preserves_equiv_symm (M := S2 × Circle) _ _ _

end SphereCircle

section Product

variable {M N : ClosedOrientedManifold 2} {S S' : ClosedOrientedManifold (2 + 1)}

/-- A domain of `ℝ³` times the circle is a domain of `ℝ³ × S¹`: the product of a bordism which
is a smooth domain of Euclidean space with the circle, read in `ℝ³ × S¹`. -/
theorem prodCircle_domain {Y : BordismB M N} {ι : Y.carrier → EuclideanSpace ℝ (Fin (2 + 1))}
    (h : Manifold.IsSmoothDomain (𝓡∂ (2 + 1)) ι)
    (ho : Y.orientation.Preserves (Manifold.Orientation.euclidean (2 + 1)) ι)
    (e : S.carrier ≃ₘ^∞⟮𝓡 (2 + 1), (𝓡 2).prod (𝓡 1)⟯ M.carrier × Circle)
    (he : S.orientation.Preserves (M.orientation.prod Surface.circleOrientation) e)
    (e' : S'.carrier ≃ₘ^∞⟮𝓡 (2 + 1), (𝓡 2).prod (𝓡 1)⟯ N.carrier × Circle)
    (he' : S'.orientation.Preserves (N.orientation.prod Surface.circleOrientation) e') :
    ∃ ι' : (prodCircleBordism Y e he e' he').carrier → EuclideanSpace ℝ (Fin (2 + 1)) × Circle,
      Function.Injective ι' ∧
      ContMDiff (𝓡∂ (2 + 1 + 1)) ((𝓡 (2 + 1)).prod (𝓡 1)) ∞ ι' ∧
      (∀ {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type}
        [TopologicalSpace H'] (J : ModelWithCorners ℝ E' H') {X : Type} [TopologicalSpace X]
        [ChartedSpace H' X] (f : X → (prodCircleBordism Y e he e' he').carrier) (x : X),
        ContMDiffAt J ((𝓡 (2 + 1)).prod (𝓡 1)) ∞ (ι' ∘ f) x →
          ContMDiffAt J (𝓡∂ (2 + 1 + 1)) ∞ f x) ∧
      (prodCircleBordism Y e he e' he').orientation.Preserves
        ((Manifold.Orientation.euclidean (2 + 1)).prod Surface.circleOrientation) ι' ∧
      range ι' = range ι ×ˢ univ ∧
      (∀ p, ι' ((prodCircleBordism Y e he e' he').inEnd p) =
        (ι (Y.inEnd (e p).1), (e p).2)) ∧
      ∀ q, ι' ((prodCircleBordism Y e he e' he').outEnd q) =
        (ι (Y.outEnd (e' q).1), (e' q).2) := by
  have hmap : ContMDiff ((𝓡∂ (2 + 1)).prod (𝓡 1)) ((𝓡 (2 + 1)).prod (𝓡 1)) ∞
      (Prod.map ι (id : Circle → Circle)) :=
    (h.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd
  refine ⟨Prod.map ι id ∘ CircleBordism.toProd Y,
    (h.injective.prodMap Function.injective_id).comp (CircleBordism.toProd Y).injective,
    hmap.comp (CircleBordism.toProd Y).contMDiff, ?_, ?_, ?_, fun p => ?_, fun q => ?_⟩
  · intro E' _ _ H' _ J X _ _ f x hf
    have hfst : ContMDiffAt J (𝓡 (2 + 1)) ∞
        (ι ∘ fun y => (CircleBordism.toProd Y (f y)).1) x :=
      ContMDiffAt.fst hf
    have hsnd : ContMDiffAt J (𝓡 1) ∞ (fun y => (CircleBordism.toProd Y (f y)).2) x :=
      ContMDiffAt.snd (f := fun y => Prod.map ι id (CircleBordism.toProd Y (f y))) hf
    have h1 : ContMDiffAt J ((𝓡∂ (2 + 1)).prod (𝓡 1)) ∞ (CircleBordism.toProd Y ∘ f) x :=
      ContMDiffAt.prodMk (f := fun y => (CircleBordism.toProd Y (f y)).1)
        (g := fun y => (CircleBordism.toProd Y (f y)).2)
        (h.lift J _ x hfst) hsnd
    have h2 : f = (CircleBordism.toProd Y).symm ∘ (CircleBordism.toProd Y ∘ f) := by
      funext y
      exact ((CircleBordism.toProd Y).symm_apply_apply (f y)).symm
    rw [h2]
    exact (CircleBordism.toProd Y).symm.contMDiff.contMDiffAt.comp x h1
  · intro w
    exact Manifold.Orientation.PreservesAt.comp (x := w)
      (Manifold.Orientation.PreservesAt.prodMap (ho _)
        (Surface.circleOrientation.preservesAt_id _) (h.contMDiff.mdifferentiable (by simp) _)
        mdifferentiableAt_id)
      (CircleBordism.preserves_toProd Y w) (hmap.mdifferentiable (by simp) _)
      ((CircleBordism.toProd Y).mdifferentiable (by simp) w)
  · exact ((CircleBordism.toProd Y).surjective.range_comp _).trans
      (range_prodMap.trans (by rw [range_id]))
  · exact congrArg (Prod.map ι id) (toProd_inCollar_prodCircleBordism Y e he e' he' _ p)
  · exact congrArg (Prod.map ι id) (toProd_outCollar_prodCircleBordism Y e he e' he' _ q)

end Product

/-- The identification of the empty 3-manifold with the empty 2-manifold times the circle. -/
private def emptyProd₃ : (ClosedOrientedManifold.empty (2 + 1)).carrier
    ≃ₘ^∞⟮𝓡 (2 + 1), (𝓡 2).prod (𝓡 1)⟯ (ClosedOrientedManifold.empty 2).carrier × Circle where
  toEquiv := Equiv.equivOfIsEmpty _ _
  contMDiff_toFun x := isEmptyElim x
  contMDiff_invFun x := isEmptyElim x

/-- **`D³ × S¹` is a bordism.**  There are a bordism from the empty manifold to `S² × S¹` and a
map which realises it as the domain `D³ × S¹` of `ℝ³ × S¹` with the product orientation and
carries the outgoing end to the boundary by the inclusion. -/
theorem exists_thickenedCircle :
    ∃ (W : BordismB (ClosedOrientedManifold.empty 3) SphereCircle.manifold)
      (ι : W.carrier → EuclideanSpace ℝ (Fin 3) × Circle),
      Function.Injective ι ∧ ContMDiff (𝓡∂ (3 + 1)) ((𝓡 3).prod (𝓡 1)) ∞ ι ∧
      (∀ {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type}
        [TopologicalSpace H'] (J : ModelWithCorners ℝ E' H') {X : Type} [TopologicalSpace X]
        [ChartedSpace H' X] (f : X → W.carrier) (x : X),
        ContMDiffAt J ((𝓡 3).prod (𝓡 1)) ∞ (ι ∘ f) x → ContMDiffAt J (𝓡∂ (3 + 1)) ∞ f x) ∧
      W.orientation.Preserves
        ((Manifold.Orientation.euclidean 3).prod Surface.circleOrientation) ι ∧
      range ι = Metric.closedBall 0 1 ×ˢ univ ∧
      ∀ y, ι (W.outEnd y) =
        (((SphereCircle.prod y).1 : EuclideanSpace ℝ (Fin 3)), (SphereCircle.prod y).2) := by
  obtain ⟨Y, ι, hι, ho, hr, hout⟩ := exists_spaceBall
  obtain ⟨ι', hinj, hsm, hlift, hor, hran, -, hend⟩ :=
    prodCircle_domain (S' := SphereCircle.manifold) hι ho emptyProd₃ (fun x => isEmptyElim x)
      SphereCircle.prod SphereCircle.preserves_prod
  refine ⟨_, ι', hinj, hsm, hlift, hor, ?_, fun y => ?_⟩
  · rw [hran, hr]
  · exact (hend y).trans (Prod.ext (hout _) rfl)

end FurtherProofs.DInvariant.BordismB
