import Canon.Bordism.Relabel
import Canon.Lemmas.Clasper.CylinderEdge
import Canon.Lemmas.Links2.Proofs.Bordism.Structure
import Canon.Lemmas.Links2.Proofs.FramedSurgery.Gluing
import Canon.Lemmas.Links2.Proofs.TubeExterior.Stretching
import Canon.Lemmas.Surface.TorusOrientation
import Canon.Published2.TubeExterior

/-!
# Tubular neighbourhoods and exteriors of framed links

The exterior of a framed link in a bordism is in the proofs the complement of the link together with
a torus for each component.  It is the official exterior, by stretching the tubes.

## Main results

* `Published2.Links.TubeBlowup.unitTubes_eq`: the closed tubular neighbourhoods agree.
* `Published2.Links.TubeBlowup.isExterior_blowup`: the exteriors agree.
-/

noncomputable section

open Canon.TubeExterior Function Set
open BordismB.ClosedOrientedManifold (empty ofOther)
open Published2.Links.Bordism (official officialDiffeomorph)
open Published2.TubeExterior
open scoped Manifold ContDiff

namespace Published2.Links.TubeBlowup

variable {k : ℕ} {X Y : Canon.ClosedOrientedManifold 2} {W : Canon.Bordism X Y} {ι : Type*}
  {τ : ι → Circle × ℂ → W.carrier}

/-- **The closed tubular neighbourhood** of a framed link. -/
theorem unitTubes_eq : unitTubes τ = closedTubes τ := rfl

/-- The points of a flat torus as pairs of points of the circle. -/
def torusEquiv : Canon.FlatTorus.Space 2 ≃ Circle × Circle :=
  (finTwoArrowEquiv _).trans
    ((AddCircle.homeomorphCircle one_ne_zero).toEquiv.prodCongr
      (AddCircle.homeomorphCircle one_ne_zero).toEquiv)

theorem torusEquiv_apply (p : Canon.FlatTorus.Space 2) :
    torusEquiv p = (AddCircle.toCircle (p 0), AddCircle.toCircle (p 1)) :=
  Prod.ext (AddCircle.homeomorphCircle_apply one_ne_zero _)
    (AddCircle.homeomorphCircle_apply one_ne_zero _)

/-- The points of the union of the tori. -/
def toriPoints (k : ℕ) : Fin k × Canon.FlatTorus.Space 2 ≃ (tori k).carrier :=
  Equiv.ofBijective (fun x => toriIncl x.1 x.2)
    ⟨toriIncl_injective, fun q => ⟨_, toriIncl_toriIndex q⟩⟩

/-- The tori of the proofs as standard tori, the meridian first and the parallel second. -/
def toriEquiv (e : Fin k ≃ ι) : (tori k).carrier ≃ ι × Circle × Circle :=
  (toriPoints k).symm.trans (e.prodCongr torusEquiv)

theorem toriEquiv_toriIncl (e : Fin k ≃ ι) (i : Fin k) (p : Canon.FlatTorus.Space 2) :
    toriEquiv e (toriIncl i p) = (e i, torusEquiv p) :=
  congrArg (e.prodCongr torusEquiv) ((toriPoints k).symm_apply_apply (i, p))

/-- A bordism of the proofs from an empty surface, as an official bordism from the empty surface. -/
def officialFromEmpty [IsEmpty X.carrier] (W : Canon.Bordism X Y) :
    BordismB (empty 2) (ofOther Y) :=
  (official W).relabelIn ⟨Equiv.equivOfIsEmpty _ _, fun x => isEmptyElim x, fun x =>
    isEmptyElim (α := X.carrier) x⟩ fun x => isEmptyElim x

/-- The points of this bordism. -/
def pointFromEmpty [IsEmpty X.carrier] (W : Canon.Bordism X Y) :
    W.carrier ≃ₘ^∞⟮Canon.collarModel 2, 𝓡∂ 3⟯ (officialFromEmpty W).carrier :=
  officialDiffeomorph W

theorem halfLineMk_zero : Manifold.halfLineMk 0 = 0 :=
  Manifold.halfLine_ext (Manifold.halfLineCoord_mk_of_nonneg le_rfl)

/-- An oriented tube of the proofs preserves orientation as a map from the product of the circle and
the plane. -/
theorem preserves_tube {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] {J : ModelWithCorners ℝ E H} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold J ∞ M] {o : Manifold.Orientation J M} {K : Set M}
    {t : Circle × ℂ → M} (h : Canon.IsOrientedTube o.toOther K t) :
    (Surface.circleOrientation.prod PlanarDomain.planeOrientation).Preserves o t := by
  rintro ⟨z, w⟩
  obtain ⟨s, rfl⟩ := Circle.exp_surjective z
  have hexp : MDifferentiable 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp :=
    contMDiff_circleExp.mdifferentiable one_ne_zero
  have hmap : MDifferentiableAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) ((𝓡 1).prod 𝓘(ℝ, ℂ))
      (Prod.map Circle.exp (id : ℂ → ℂ)) (s, w) := (hexp s).prodMap mdifferentiableAt_id
  have hid := (Clasper.hasMFDerivAt_id_model_prod (s, w)).mdifferentiableAt
  exact (((Surface.preserves_circleExp s).prodMap (PlanarDomain.planeOrientation.preservesAt_id w)
    (hexp s) mdifferentiableAt_id).comp (Clasper.preserves_id_model_prod (s, w)) hmap
      hid).of_comp_right (FramedSurgery.preservesAt_solidTorusCover h (s, w))
        (h.isLocalDiffeomorph.mdifferentiable (by simp) _) (hmap.comp (s, w) hid)

variable [Nonempty ι] [IsEmpty X.carrier] (e : Fin k ≃ ι)
  (h : Canon.IsFramedLinkTubes W.orientation τ)
  (hint : ∀ i, range (τ i) ⊆ (Canon.collarModel 2).interior W.carrier)

/-- The exterior of the proofs as a subset of the bordism. -/
def inclusion (x : (official (blowup W e h hint)).carrier) : (officialFromEmpty W).carrier :=
  pointFromEmpty W (stretch W e h ((officialDiffeomorph (blowup W e h hint)).symm x))

/-- **The exterior** of a framed link in a bordism from an empty surface. -/
theorem isExterior_blowup :
    IsExterior (fun i p => pointFromEmpty W (τ i p)) (toriEquiv e) (inclusion e h hint) where
  isFramed := by
    refine ⟨⟨fun i => (pointFromEmpty W).toHomeomorph.isOpenEmbedding.comp
      (h.tube i).isOpenEmbedding, fun i j hij => ?_⟩, fun i p =>
        ((h.tube i).isLocalDiffeomorph p).comp _ _ ((pointFromEmpty W).isLocalDiffeomorph _)⟩
    refine disjoint_left.2 ?_
    rintro _ ⟨p, rfl⟩ ⟨q, hq⟩
    exact disjoint_left.1 (h.disjoint hij) ⟨p, rfl⟩ ⟨q, (pointFromEmpty W).injective hq⟩
  preserves_tubes i := by
    have ht : (Surface.circleOrientation.prod PlanarDomain.planeOrientation).Preserves
        (Bordism.signed 2 (Manifold.Orientation.ofOther W.orientation)) (τ i) := by
      rw [Bordism.signed_of_even even_two]
      exact preserves_tube (h.tube i)
    exact (Manifold.ModelChange.preserves_equiv_comp_iff _ _
      ((h.tube i).isLocalDiffeomorph.mdifferentiable (by simp))).2 ht
  injective := (pointFromEmpty W).injective.comp
    ((injective_stretch W e h).comp (officialDiffeomorph (blowup W e h hint)).symm.injective)
  range_eq := by
    have ho : openTubes (fun i p => pointFromEmpty W (τ i p)) =
        pointFromEmpty W '' openUnitTubes τ := by
      rw [openTubes, openUnitTubes, image_iUnion]
      exact iUnion_congr fun i => (image_image _ _ _).symm
    rw [ho, ← image_compl_eq (f := pointFromEmpty W) (pointFromEmpty W).bijective,
      ← range_stretch W e h, ← range_comp]
    exact (officialDiffeomorph (blowup W e h hint)).symm.surjective.range_comp
      (pointFromEmpty W ∘ stretch W e h)
  contMDiff := (pointFromEmpty W).contMDiff.comp ((contMDiff_stretch W e h).comp
    (officialDiffeomorph (blowup W e h hint)).symm.contMDiff)
  contMDiffAt_of_comp J Z _ _ f z hf := by
    have hg := contMDiffAt_of_stretch_comp W e h (J := J) (z := z)
      (f := (officialDiffeomorph (blowup W e h hint)).symm ∘ f)
      ((((pointFromEmpty W).symm.contMDiff _).comp z hf).congr_of_eventuallyEq
        (.of_forall fun w => ((pointFromEmpty W).symm_apply_apply _).symm))
    exact (((officialDiffeomorph (blowup W e h hint)).contMDiff _).comp z hg).congr_of_eventuallyEq
      (.of_forall fun w => ((officialDiffeomorph (blowup W e h hint)).apply_symm_apply _).symm)
  preserves x := by
    obtain ⟨x, rfl⟩ := (officialDiffeomorph (blowup W e h hint)).surjective x
    exact (Bordism.preservesAt_officialPoint_iff (W := blowup W e h hint) (V := W)
      ((contMDiff_stretch W e h).mdifferentiable (by simp) x)).2
        (isOrientationPreserving_stretch W e h x)
  inEnd t := by
    obtain ⟨i, p, rfl⟩ := exists_toriIncl_eq t
    rw [toriEquiv_toriIncl, torusEquiv_apply]
    refine congrArg (pointFromEmpty W) ?_
    show stretch W e h (Canon.OpenGluing.right _
      (toriIncl i p, Canon.Manifold.shrinkCoord 1 (Manifold.halfLineMk 0))) = _
    rw [halfLineMk_zero, Canon.Manifold.shrinkCoord_zero one_pos, stretch_right,
      signedCollar_toriIncl, Canon.Manifold.halfLineCoord_zero, Canon.Manifold.stretchedRadius_zero]
    simp [Canon.tubePolar]
  outEnd y := by
    refine congrArg (pointFromEmpty W) ?_
    show push W τ (W.outCollar (y, Canon.Manifold.shrinkCoord _ (Manifold.halfLineMk 0))) =
      W.outCollar (y, Manifold.halfLineMk 0)
    rw [halfLineMk_zero, Canon.Manifold.shrinkCoord_zero (outHeight_pos W h hint)]
    refine push_of_notMem W h fun i ⟨p, _, hp⟩ => ?_
    refine disjoint_left.1 (Canon.collarModel 2).disjoint_interior_boundary (hint i ⟨p, hp⟩) ?_
    rw [W.boundary_eq]
    exact Or.inr ⟨(y, 0), rfl, rfl⟩

end Published2.Links.TubeBlowup
