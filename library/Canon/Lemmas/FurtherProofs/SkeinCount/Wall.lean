/-
Open subsets of a half-space with open subsets of space as their oriented boundary.
-/
import Canon.Homfly.FramedAnnulus.SkeinCount.FourChain
import Canon.Lemmas.Manifold.Orientation.OpensMap
import Canon.Lemmas.Manifold.OrientedBoundarySumMap
import Canon.Lemmas.SkeinCount.FlatModel
import Canon.Lemmas.TopologicalFour.Immersion.HalfPlanes

/-!
# Walls over open subsets of space

An open subset of a manifold with boundary has an open subset of the boundary as its oriented
boundary.  For an open subset `U` of `ℝ³` the product `[0, ∞) × U` is an open subset of the
four-dimensional half-space.

## Main definitions and results

* `Manifold.Orientation.IsBoundary.restrictOpens`: oriented boundaries of open subsets.
* `SkeinCount.wall U`: the product `[0, ∞) × U`.
* `SkeinCount.isBoundary_wallEdge`: its oriented boundary is `U`.
-/

noncomputable section

open Set TopologicalSpace
open scoped Manifold ContDiff

namespace Manifold

variable {m : ℕ} [NeZero m] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {W : Type*} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace m) W] [IsManifold (𝓡∂ m) 1 W]

omit [IsManifold I 1 M] [IsManifold (𝓡∂ m) 1 W] in
/-- A map into an open subset has the differential that it has as a map into the manifold. -/
theorem mfderiv_codRestrict_opens {U : Opens M} {V : Opens W} {j : M → W} {f : U → V}
    (hf : ∀ x, (f x : W) = j x) (hfd : ContMDiff I (𝓡∂ m) 1 f) (hj : ContMDiff I (𝓡∂ m) 1 j)
    (x : U) :
    mfderiv I (𝓡∂ m) f x = mfderiv I (𝓡∂ m) j x := by
  have h1 := mfderiv_comp x ((contMDiff_subtype_val (I := 𝓡∂ m) (n := 1)).mdifferentiableAt
    one_ne_zero) (hfd.mdifferentiableAt one_ne_zero)
  have h2 := mfderiv_comp x (hj.mdifferentiableAt one_ne_zero)
    ((contMDiff_subtype_val (I := I) (n := 1) (U := U)).mdifferentiableAt one_ne_zero)
  rw [mfderiv_opens_subtype_val] at h1 h2
  have h3 : (Subtype.val ∘ f) = j ∘ (Subtype.val : U → M) := funext hf
  rw [h3] at h1
  exact h1.symm.trans h2

/-- If `M` is the oriented boundary of `W`, then the part of `M` in an open subset of `W` is the
oriented boundary of this subset. -/
theorem Orientation.IsBoundary.restrictOpens {oM : Orientation I M} {oW : Orientation (𝓡∂ m) W}
    {j : M → W} (h : oM.IsBoundary j oW) {U : Opens M} {V : Opens W} {f : U → V}
    (hf : ∀ x, (f x : W) = j x) (hU : ∀ x, j x ∈ V → x ∈ U) :
    (oM.restrictOpens U).IsBoundary f (oW.restrictOpens V) := by
  obtain ⟨hj, hemb, hr, hinj, hd, hor⟩ := h
  have hfd : ContMDiff I (𝓡∂ m) 1 f := contMDiff_opens_iff.2 <|
    (hj.comp contMDiff_subtype_val).congr hf
  have hmf := mfderiv_codRestrict_opens hf hfd hj
  refine ⟨hfd, ?_, ?_, fun x => (hmf x).symm ▸ hinj x, hd, fun x b c hc0 hci => ?_⟩
  · refine .of_comp hfd.continuous continuous_subtype_val ?_
    have h1 := hemb.comp (Topology.IsEmbedding.subtypeVal (p := (· ∈ U)))
    rwa [show Subtype.val ∘ f = j ∘ Subtype.val from funext hf]
  · ext p
    have h1 : (p : W) ∈ range j ↔ (p : W) ∈ (𝓡∂ m).boundary W := by rw [hr]
    refine Iff.trans ?_ h1
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨x, (hf x).symm⟩
    · rintro ⟨x, hx⟩
      exact ⟨⟨x, hU x (hx ▸ p.2)⟩, Subtype.ext ((hf _).trans hx)⟩
  · have h1 : IsOutwardPointing (𝓡∂ m) (j x) (c (Fin.cast hd 0)) :=
      (isOutwardPointing_iff_apply_zero_neg _ _).2
        ⟨hr.subset ⟨(x : M), rfl⟩, ((isOutwardPointing_iff_apply_zero_neg _ _).1 hc0).2⟩
    refine (hor x b c h1 fun i => (hci i).trans
      (congrArg (fun L : E →L[ℝ] EuclideanSpace ℝ (Fin m) => L (b i)) (hmf x))).trans ?_
    show _ = oW.toFun (j x) ↔ _ = oW.toFun (f x : W)
    rw [hf x]
    exact Iff.rfl

end Manifold

namespace SkeinCount

open SkeinsOnBranes.Flat

variable (U : Opens (EuclideanSpace ℝ (Fin 3)))

/-- The product `[0, ∞) × U`, as an open subset of the half-space. -/
def wall : Opens (EuclideanHalfSpace 4) :=
  ⟨{p | edgeInv p ∈ U}, U.isOpen.preimage continuous_edgeInv⟩

/-- The edge of the product. -/
def wallEdge (m : U) : wall U := ⟨edge m, (edgeInv_edge m.1).symm ▸ m.2⟩

/-- The open subset `U` of `ℝ³` is the oriented boundary of `[0, ∞) × U`. -/
theorem isBoundary_wallEdge : ((Manifold.Orientation.euclidean 3).restrictOpens U).IsBoundary
    (wallEdge U) (halfOrientation.restrictOpens (wall U)) :=
  isBoundary_edge.restrictOpens (fun _ => rfl) fun x hx => edgeInv_edge x ▸ hx

variable {U}

/-- The points with first coordinate zero are those of the edge. -/
theorem mem_range_wallEdge {p : wall U} (hp : p.1.1 0 = 0) : p ∈ range (wallEdge U) := by
  obtain ⟨x, hx⟩ := range_edge.superset ((mem_boundary_iff p.1).2 hp)
  exact ⟨⟨x, edgeInv_edge x ▸ hx ▸ p.2⟩, Subtype.ext hx⟩

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The differential of a function of the coordinates on an open subset of the half-space. -/
theorem hasMFDerivAt_wall {V : Opens (EuclideanHalfSpace 4)} {g : EuclideanSpace ℝ (Fin 4) → E}
    {p : V} {g' : EuclideanSpace ℝ (Fin 4) →L[ℝ] E} (hg : HasFDerivAt g g' p.1.1) :
    HasMFDerivAt (𝓡∂ 4) 𝓘(ℝ, E) (fun q : V => g q.1.1) p g' := by
  have h1 := (contMDiff_subtype_val (I := 𝓡∂ 4) (n := 1) (U := V)).mdifferentiableAt
    (x := p) one_ne_zero |>.hasMFDerivAt
  rw [Manifold.mfderiv_opens_subtype_val] at h1
  exact (hg.hasMFDerivAt.comp p.1 ((𝓡∂ 4).hasMFDerivAt (x := p.1))).comp p h1

variable [FiniteDimensional ℝ E] {X : Type} [TopologicalSpace X] [ChartedSpace E X]
  [IsManifold 𝓘(ℝ, E) ∞ X]
  {J : ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x} {i : U → X}
  {v : ∀ m : U, TangentSpace (𝓡 3) m} {f g : wall U → X}

/-- Two maps of `[0, ∞) × U` that extend the Lagrangian `i` and leave it in the directions `Jv` and
`-Jv`, up to vectors tangent to the Lagrangian, are a four-chain. -/
theorem isFourChain_sumElim (hJ : IsAlmostComplexStructure J) {σ : SymplecticForm 𝓘(ℝ, E) X}
    (hσ : σ.IsTamed J) (hi : σ.IsLagrangianEmbedding (𝓡 3) i)
    (hv : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun m => (⟨m, v m⟩ : TangentBundle (𝓡 3) U))
    (hv0 : ∀ m, v m ≠ 0) (hf : ContMDiff (𝓡∂ 4) 𝓘(ℝ, E) ∞ f)
    (hg : ContMDiff (𝓡∂ 4) 𝓘(ℝ, E) ∞ g) (hfp : IsProperMap f) (hgp : IsProperMap g)
    (hfi : ∀ m, f (wallEdge U m) = i m) (hgi : ∀ m, g (wallEdge U m) = i m)
    (hfr : ∀ p, f p ∈ range i → p.1.1 0 = 0) (hgr : ∀ p, g p ∈ range i → p.1.1 0 = 0)
    (hfd : ∀ m, ∃ w, (show E from mfderiv (𝓡∂ 4) 𝓘(ℝ, E) f (wallEdge U m)
      (EuclideanSpace.single 0 1 + edgeLinear w)) = turnedField J i v m)
    (hgd : ∀ m, ∃ w, (show E from mfderiv (𝓡∂ 4) 𝓘(ℝ, E) g (wallEdge U m)
      (EuclideanSpace.single 0 1 + edgeLinear w)) = -turnedField J i v m) :
    IsFourChain J i ((Manifold.Orientation.euclidean 3).restrictOpens U) v
      ((halfOrientation.restrictOpens (wall U)).sum (halfOrientation.restrictOpens (wall U)))
      (Sum.elim f g) (Sum.map (wallEdge U) (wallEdge U)) where
  isAlmostComplexStructure := hJ
  exists_isLagrangianEmbedding := ⟨σ, hσ, hi⟩
  contMDiff_field := hv
  field_ne_zero := hv0
  contMDiff := hf.sumElim hg
  isProperMap := TopologicalFour.HalfSpaceModels.isProperMap_sumElim hfp hgp
  isBoundary := (isBoundary_wallEdge U).sumMap (isBoundary_wallEdge U)
  apply_edge := Sum.rec hfi hgi
  mem_range := by
    rintro (p | p) hp
    · obtain ⟨m, rfl⟩ := mem_range_wallEdge (hfr p hp)
      exact ⟨Sum.inl m, rfl⟩
    · obtain ⟨m, rfl⟩ := mem_range_wallEdge (hgr p hp)
      exact ⟨Sum.inr m, rfl⟩
  exists_ray := by
    have hb : ∀ m : U, (𝓡∂ 4).IsBoundaryPoint (wallEdge U m) := fun m =>
      (isBoundary_wallEdge U).2.2.1.subset ⟨m, rfl⟩
    have h0 : ∀ w, (-(EuclideanSpace.single 0 1 + edgeLinear w) : EuclideanSpace ℝ (Fin 4)) 0 < 0 :=
      fun w => by simp [congrFun (edgeLinear_apply w) 0]
    rintro (m | m)
    · obtain ⟨w, hw⟩ := hfd m
      refine ⟨_, (Manifold.isOutwardPointing_iff_apply_zero_neg _ _).2
        ⟨(Manifold.Orientation.isBoundaryPoint_inl_iff _).2 (hb m), h0 w⟩, (map_neg _ _).trans ?_⟩
      exact congrArg Neg.neg ((DFunLike.congr_fun (Manifold.mfderiv_comp_inl (Sum.elim f g)
        (wallEdge U m)).symm _).trans hw)
    · obtain ⟨w, hw⟩ := hgd m
      refine ⟨_, (Manifold.isOutwardPointing_iff_apply_zero_neg _ _).2
        ⟨(Manifold.Orientation.isBoundaryPoint_inr_iff _).2 (hb m), h0 w⟩, (map_neg _ _).trans ?_⟩
      exact neg_eq_iff_eq_neg.2 ((DFunLike.congr_fun (Manifold.mfderiv_comp_inr (Sum.elim f g)
        (wallEdge U m)).symm _).trans hw)

end SkeinCount
