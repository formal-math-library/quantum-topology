import Canon.Lemmas.Links3.Proofs.CellularClasses.CellCycles
import Canon.Lemmas.Links3.Proofs.Topology.FormalSuspension

/-!
# Cellular cochains and the complex of a functor on the cube

Some proofs identify the classes of the realisation of a functor on the cube relative to the base
point with those of the complex of the functor
(`Canon.LinkHomology.RealizationCohomology.realizationClassesEquiv`). A cellular cochain represents
a class of the official realisation exactly when it is a cocycle of the complex in the image of the
class.

## Main results

* `Published3.Links.CellularClasses.representsCellular_iff`: the classes of cellular cochains.
-/

noncomputable section

open AlgebraicTopology Burnside CategoryTheory Set
open Canon Canon.ElementComplex
open Canon.LinkHomology.RealizationCohomology

namespace Published3.Links.CellularClasses

variable {n k m : ℕ} {F : StrictlyUnitaryLaxFunctor (LocallyDiscrete (Cube n)) FiniteSet.{0}}
  (R : Burnside.SpatialRefinement F k)

/-- The homeomorphism of the realisations keeps the base points. -/
theorem mapsTo_compare :
    MapsTo (compare R) {base R.toCubeRefinement} {R.realization.space.pt} := fun _ h =>
  congrArg (compare R) h

/-- The homeomorphism of the realisations is bijective on relative cohomology. -/
theorem bijective_map_compare (q : ℕ) : Function.Bijective
    (relativeCohomology.map (ZMod 2) (ZMod 2) q (compare R) (mapsTo_compare R)) :=
  let e := Published3.Links.SubfunctorRealizations.realizationHomeomorph R
  relativeCohomology.bijective_map_of_inverse (ZMod 2) (ZMod 2) q _ ⟨e.symm, e.symm.continuous⟩ _
    (fun _ h => e.symm_apply_eq.2 h) (ContinuousMap.ext e.symm_apply_apply)
    (ContinuousMap.ext e.apply_symm_apply)

/-- The classes of the official realisation relative to the base point are those of the chains of
the realisation of the span data modulo the base point. -/
def spaceClassEquiv (q : ℕ) :
    relativeCohomology (ZMod 2) R.realization.space.right (ZMod 2) {R.realization.space.pt} q ≃+
      (offBaseComplex (base R.toCubeRefinement)).CochainClasses (ZMod 2) q :=
  ((LinearEquiv.ofBijective _ (bijective_map_compare R q)).trans
    (FormalSuspension.relativeEquiv _ (base R.toCubeRefinement) q)).toAddEquiv.trans
      (cohomologyModTwoClassesEquiv (base R.toCubeRefinement) q)

/-- The class of a relative cocycle has the values of the cocycle. -/
theorem exists_spaceClassEquiv_mk {q : ℕ} (u : relativeCocycles (ZMod 2)
    R.realization.space.right (ZMod 2) {R.realization.space.pt} q) :
    ∃ ζ : (offBaseComplex (base R.toCubeRefinement)).cocycles (ZMod 2) q,
      spaceClassEquiv R q (Submodule.Quotient.mk u) = QuotientAddGroup.mk ζ ∧
      ∀ c, ζ.1 (offBasePart (base R.toCubeRefinement) q c) =
        value u.1 (pushChain (compare R) q c) := by
  have hu := (FormalSuspension.cochainEquiv_mem_modTwoCocycles_iff _ _).2
    (relativeCocycleMap (ZMod 2) (ZMod 2) q (compare R) (mapsTo_compare R) u).2
  exact ⟨_, rfl, fun c =>
    (offBaseValues_part (mem_modTwoCocycles_iff.1 hu).1 c).trans (value_map (compare R) u.1 c)⟩

variable {R}

/-- A cochain that represents a class is a cocycle of the complex in the image of the class. -/
theorem exists_mk_eq (hk : 0 < k) {c : CubeCochain.Cochain F (ZMod 2) m}
    {z : relativeCohomology (ZMod 2) R.realization.space.right (ZMod 2)
      {R.realization.space.pt} (k + m)} (h : R.RepresentsCellular m c z) :
    ∃ hc : cochainEquiv F k m c ∈ (vertexComplex (cubicalBoundary_cubicalBoundary
        R.toCubeRefinement hk)).cocycles (ZMod 2) (k + m),
      realizationClassesEquiv R.toCubeRefinement hk (ZMod 2) (k + m)
        (spaceClassEquiv R (k + m) z) = QuotientAddGroup.mk ⟨cochainEquiv F k m c, hc⟩ := by
  obtain ⟨w, hw, hwc⟩ := h
  obtain ⟨ω, rfl⟩ := Submodule.Quotient.mk_surjective _ w
  obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective _ z
  obtain ⟨g, hg, key⟩ := exists_relativeCycles R.toCubeRefinement hk (d := k + m) (by omega)
  obtain ⟨η, hη, hηω⟩ := mem_relativeCoboundaries_iff.1 <|
    (relativeCohomology.mk_eq_mk_iff _ _).1 <| ((relativeCohomology.map_mk _ _ _ _ _
      _).symm.trans hw).trans (relativeCohomology.map_mk _ _ _ _ _ _)
  obtain ⟨ζ, hζ, hζv⟩ := exists_spaceClassEquiv_mk R u
  rw [hζ]
  refine key ζ _ (valueOn (compare R) η)
    (fun b hb => valueOn_eq_zero hη (pushChain_mem_chainsWithin _ (mapsTo_compare R) hb))
    fun y => ?_
  have hy : pushChain (compare R) (k + m) (g y) ∈ chainsWithin (R.skeleton (m + 1)) (k + m) :=
    chainsWithin_mono (R.skeleton_union_cell_subset (weight_vertexIndex y) y.1.2)
      (IsRelativeCycle.pushChain_mem (hv := weight_vertexIndex y) (hg y))
  have hc : valueOn (compare R) ω.1 (g y) = c ⟨⟨y.1.1⟩, weight_vertexIndex y⟩ y.1.2 :=
    SpatialRefinement.zmod_two_eq_of_zero_iff
      ((valueOn_eq_zero_iff (hv := weight_vertexIndex y) hk (hg y) ω).trans
        (hwc ⟨⟨y.1.1⟩, weight_vertexIndex y⟩ y.1.2))
  rw [hζv, ← hc, ← valueOn_val u.1 hy, ← valueOn_coboundaryTo η hy, hηω]
  refine Eq.trans ?_ (congrArg (valueOn (compare R) ω.1 (g y) + ·) (value_sub _ _ _).symm)
  have h := value_map (ContinuousMap.id (R.skeleton (m + 1))) ω.1
    (chainRestriction (R.skeleton (m + 1)) (k + m) (pushChain (compare R) (k + m) (g y)))
  rw [pushChain_id] at h
  refine Eq.trans ?_ (congrArg (fun a => valueOn (compare R) ω.1 (g y) + (a - _)) h.symm)
  exact (by decide : ∀ a b : ZMod 2, b = a + (a - b)) _ _

/-- **Cellular cochains.** A cellular cochain represents a class exactly when it is a cocycle of the
complex of the span data whose class is the image of the class. -/
theorem representsCellular_iff (hk : 0 < k) (c : CubeCochain.Cochain F (ZMod 2) m)
    (z : relativeCohomology (ZMod 2) R.realization.space.right (ZMod 2)
      {R.realization.space.pt} (k + m)) :
    R.RepresentsCellular m c z ↔
      ∃ hc : cochainEquiv F k m c ∈ (vertexComplex (cubicalBoundary_cubicalBoundary
          R.toCubeRefinement hk)).cocycles (ZMod 2) (k + m),
        realizationClassesEquiv R.toCubeRefinement hk (ZMod 2) (k + m)
          (spaceClassEquiv R (k + m) z) = QuotientAddGroup.mk ⟨cochainEquiv F k m c, hc⟩ := by
  refine ⟨exists_mk_eq hk, fun ⟨hc, e⟩ => ?_⟩
  obtain ⟨τ, hτ0, hτ⟩ := R.exists_vertexEquiv_sphere (ZMod 2) (ZMod 2)
    KhovanovB.CubeCommutes.edgeSign
    (fun s c => by rw [KhovanovB.CubeCommutes.edgeSign, ← mul_pow, neg_one_mul, neg_neg, one_pow])
    fun s c c' hcc hc hc' => KhovanovB.CubeCommutes.edgeSign_antisymm s hcc hc hc'
  have hrep (c : CubeCochain.Cochain F (ZMod 2) m) := R.representsCellular_iff τ
    (fun m v hv x z => hτ0 m v hv x _
      (fun a => by simp [SpatialRefinement.cellInclusion, SpatialRefinement.cellFamily_self]) z) c z
  obtain ⟨w, hw⟩ := R.surjective_levelMap (ZMod 2) (ZMod 2) m
    (R.skeletonRestriction (ZMod 2) (ZMod 2) (m + 1) (k + m) z)
  obtain ⟨hc', e'⟩ := exists_mk_eq hk ((hrep (R.cellCoordinates τ m w)).2
    (by rw [LinearEquiv.symm_apply_apply, hw]))
  have hd := (QuotientAddGroup.eq_iff_sub_mem (N := ((vertexComplex (cubicalBoundary_cubicalBoundary
    R.toCubeRefinement hk)).coboundaries (ZMod 2) (k + m)).addSubgroupOf _)).1 (e'.symm.trans e)
  obtain ⟨a, ha⟩ := mem_coboundaries.1 hd
  rw [hrep, ← hw, ← sub_eq_zero, ← map_sub, ← LinearMap.mem_ker,
    R.ker_levelMap (ZMod 2) (ZMod 2)]
  cases m with
  | zero =>
    have := subsingleton_vertexIndex_finsupp (F := toCubeFunctor F) (k := k) (q := k + 0 - 1)
      (by omega)
    have h0 : R.cellCoordinates τ 0 w = c := (cochainEquiv F k 0).injective (sub_eq_zero.1
      (ha.trans (AddMonoidHom.ext fun y =>
        (congrArg a (Subsingleton.elim _ 0)).trans (map_zero a))))
    rw [← h0, LinearEquiv.symm_apply_apply, sub_self]
    exact zero_mem _
  | succ m =>
    obtain ⟨b, rfl⟩ := (cochainEquiv F k m).surjective a
    refine ⟨(R.cellCoordinates τ m).symm b, (R.cellCoordinates τ (m + 1)).injective ?_⟩
    refine (R.vertexEquiv_cellularDifferential (ZMod 2) (ZMod 2) _ τ hτ m _).trans ?_
    have hb : CubeCochain.differential F (ZMod 2) (ZMod 2) KhovanovB.CubeCommutes.edgeSign m b =
        R.cellCoordinates τ (m + 1) w - c := (cochainEquiv F k (m + 1)).injective <| by
      rw [cochainEquiv_differential, map_sub, ← basedD_succ (vertexBoundary (toCubeFunctor F) k)]
      exact ha.symm
    rw [map_sub, LinearEquiv.apply_symm_apply, ← hb]
    exact congrArg _ (LinearEquiv.apply_symm_apply (R.cellCoordinates τ m) b)

end Published3.Links.CellularClasses
