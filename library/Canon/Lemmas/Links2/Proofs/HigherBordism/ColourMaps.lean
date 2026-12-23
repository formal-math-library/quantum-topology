/-
Changes of colours of structured curves, in the proofs and officially.
-/
import Canon.CobordismLow.Structured.Proofs.One.Colour.Basic
import Canon.Lemmas.Links2.Proofs.HigherBordism.Fields

/-!
# Changes of colours of structured curves

The proofs about one-dimensional field theories give the tangential structures of curves by a space
of colours with an action of the orthogonal group, and change them along equivariant maps of
colours.  For the orthonormal frames of a vector bundle an equivariant map comes from a bundle map,
and the change of colours is the official change of the tangential structure along this bundle map.

## Main definitions and results

* `Published2.Links.HigherBordism.bundleMapOfFrames`: the bundle map of a map of frames.
* `Published2.Links.HigherBordism.map_comp_mapColour`: the changes of colours.
-/

open CategoryTheory Bundle Canon.Bordism HigherBord CobordismLow
open Published2.StructuredBordism (IsBundleMap)

noncomputable section

namespace Published2.Links.HigherBordism

variable {n : ℕ} {X X' : Type} {ζ : X → Type} [∀ x, NormedAddCommGroup (ζ x)]
  [∀ x, InnerProductSpace ℝ (ζ x)] {ζ' : X' → Type} [∀ x, NormedAddCommGroup (ζ' x)]
  [∀ x, InnerProductSpace ℝ (ζ' x)]
  (c : OrthonormalFrameB n ζ →[Matrix.orthogonalGroup (Fin n) ℝ] OrthonormalFrameB n ζ')

/-- The linear isomorphism of two fibres that carries a frame to a frame. -/
def frameEquiv {V W : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] (b : OrthonormalBasis (Fin n) ℝ V) (b' : OrthonormalBasis (Fin n) ℝ W) :
    V ≃ₗ[ℝ] W :=
  (b.repr.trans b'.repr.symm).toLinearEquiv

/-- The isomorphism takes the vectors of the first frame to those of the second one. -/
theorem frameEquiv_apply {V W : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] (b : OrthonormalBasis (Fin n) ℝ V)
    (b' : OrthonormalBasis (Fin n) ℝ W) (j : Fin n) : frameEquiv b b' (b j) = b' j := by
  simp [frameEquiv]

/-- The isomorphism keeps the coordinates, which are inner products. -/
theorem frameEquiv_eq_sum {V W : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] (b : OrthonormalBasis (Fin n) ℝ V)
    (b' : OrthonormalBasis (Fin n) ℝ W) (v : V) :
    frameEquiv b b' v = ∑ j, inner ℝ (b j) v • b' j := by
  conv_lhs => rw [← b.sum_repr' v, map_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [map_smul, frameEquiv_apply]

/-- The isomorphism does not change when both frames are rotated. -/
theorem frameEquiv_rotateBasis {V W : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] (g : Matrix.orthogonalGroup (Fin n) ℝ)
    (b : OrthonormalBasis (Fin n) ℝ V) (b' : OrthonormalBasis (Fin n) ℝ W) :
    frameEquiv (rotateBasis g b) (rotateBasis g b') = frameEquiv b b' := by
  refine LinearEquiv.toLinearMap_injective ((rotateBasis g b).toBasis.ext fun j => ?_)
  rw [OrthonormalBasis.coe_toBasis]
  refine (frameEquiv_apply _ _ j).trans ?_
  rw [rotateBasis_apply, LinearEquiv.coe_coe, rotateBasis_apply, map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_smul, frameEquiv_apply]

variable [TopologicalSpace X] [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin n)) ζ)]
  [FiberBundle (EuclideanSpace ℝ (Fin n)) ζ] [VectorBundle ℝ (EuclideanSpace ℝ (Fin n)) ζ]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n)) ζ]

/-- The bundle map given by an equivariant map of orthonormal frames: it carries the vectors of a
frame to those of its image, and is linear on the fibres. -/
def bundleMapOfFrames (p : TotalSpace (EuclideanSpace ℝ (Fin n)) ζ) :
    TotalSpace (EuclideanSpace ℝ (Fin n)) ζ' :=
  let b := (nonempty_fibreBasis (n := n) (E := ζ) p.proj).some
  ⟨(c (.mk p.proj b)).proj, frameEquiv b (c (.mk p.proj b)).basis p.snd⟩

/-- The bundle map can be computed with any frame. -/
theorem bundleMapOfFrames_mk (u : OrthonormalFrameB n ζ) (v : ζ u.proj) :
    bundleMapOfFrames c ⟨u.proj, v⟩ = ⟨(c u).proj, frameEquiv u.basis (c u).basis v⟩ := by
  obtain ⟨x, b'⟩ := u
  let b := (nonempty_fibreBasis (n := n) (E := ζ) x).some
  have h : OrthonormalFrameB.mk x b' = frameMatrix b b' • OrthonormalFrameB.mk x b :=
    congrArg (OrthonormalFrameB.mk x) (rotateBasis_frameMatrix b b').symm
  have key : ∀ w : OrthonormalFrameB n ζ', w = frameMatrix b b' • c (.mk x b) →
      (⟨(c (.mk x b)).proj, frameEquiv b (c (.mk x b)).basis v⟩ :
        TotalSpace (EuclideanSpace ℝ (Fin n)) ζ') = ⟨w.proj, frameEquiv b' w.basis v⟩ := by
    rintro _ rfl
    refine congrArg (TotalSpace.mk _) ?_
    rw [← frameEquiv_rotateBasis (frameMatrix b b') b, rotateBasis_frameMatrix]
    rfl
  exact key _ ((congrArg c h).trans (map_smul c _ _))

variable [TopologicalSpace X'] [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin n)) ζ')]
  [FiberBundle (EuclideanSpace ℝ (Fin n)) ζ'] [VectorBundle ℝ (EuclideanSpace ℝ (Fin n)) ζ']

/-- A continuous equivariant map of orthonormal frames gives a bundle map. -/
theorem isBundleMap_bundleMapOfFrames (hc : Continuous c) : IsBundleMap (bundleMapOfFrames c) := by
  refine ⟨continuous_iff_continuousAt.2 fun p₀ => ?_, fun x =>
    have ⟨b⟩ := nonempty_fibreBasis (n := n) (E := ζ) x
    ⟨_, _, bundleMapOfFrames_mk c (.mk x b)⟩⟩
  obtain ⟨U, hU, hp₀, S, hS⟩ :=
    OrthonormalFrameB.exists_continuousOn_frames (n := n) (E := ζ) p₀.proj
  let W : Set (TotalSpace (EuclideanSpace ℝ (Fin n)) ζ) := {p | p.proj ∈ U}
  have hp : Continuous fun p : TotalSpace (EuclideanSpace ℝ (Fin n)) ζ => p.proj :=
    FiberBundle.continuous_proj _ ζ
  refine ContinuousOn.continuousAt (s := W) ?_ ((hU.preimage hp).mem_nhds hp₀)
  refine continuousOn_iff_continuous_domRestrict.2 ?_
  have hpW : Continuous fun p : W => p.1.proj := hp.comp continuous_subtype_val
  have hSW : ∀ j, Continuous fun p : W =>
      (⟨p.1.proj, S p.1.proj j⟩ : TotalSpace (EuclideanSpace ℝ (Fin n)) ζ) := fun j =>
    (hS j).comp_continuous hpW fun p => p.2
  have hs : Continuous fun p : W => c (.mk p.1.proj (S p.1.proj)) :=
    hc.comp (OrthonormalFrameB.isInducing_toProd.continuous_iff.2
      (hpW.prodMk (continuous_pi hSW)))
  refine (continuous_totalSpace_sum_smul (F := EuclideanSpace ℝ (Fin n)) (E := ζ') Finset.univ
    (OrthonormalFrameB.continuous_proj.comp hs) (c := fun j p => inner ℝ (S p.1.proj j) p.1.snd)
    (v := fun j p => (c (.mk p.1.proj (S p.1.proj))).basis j)
    (fun j _ => (hSW j).inner_bundle continuous_subtype_val)
    (fun j _ => (OrthonormalFrameB.continuous_basis_apply j).comp hs)).congr fun p => ?_
  exact (congrArg (TotalSpace.mk _) (frameEquiv_eq_sum _ _ _).symm).trans
    (bundleMapOfFrames_mk c (.mk p.1.proj (S p.1.proj)) p.1.snd).symm

variable [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n)) ζ']

/-- The effect of the bundle map on the class of a frame and vectors is that of the map of frames on
the frame. -/
theorem classFun_bundleMapOfFrames (hc : Continuous c)
    (z : OrthonormalFrameB n ζ × (Fin n → Canon.Bordism.Ambient n)) :
    classFun (isBundleMap_bundleMapOfFrames c hc) (Quotient.mk _ z) =
      Quotient.mk _ (c z.1, z.2) := by
  refine (classFun_mk _ z (bundleMapOfFrames_mk c z.1) (c z.1).basis).trans
    (congrArg (Quotient.mk _) (Prod.ext rfl (funext fun j => ?_)))
  exact (congrArg (frameHom z) ((LinearEquiv.symm_apply_eq _).2
    (frameEquiv_apply _ _ j).symm)).trans (frameHom_basis z j)

omit c in
/-- **Changes of colours.**  Let `ζ` and `ζ'` be line bundles with inner products, and `c` a
continuous equivariant map of their orthonormal frames.  The natural maps from the official
structured curves to the curves with fields carry the official change of the tangential structure
along the bundle map of `c` to the change of colours along `c`. -/
theorem map_comp_mapColour {ζ : X → Type} [∀ x, NormedAddCommGroup (ζ x)]
    [∀ x, InnerProductSpace ℝ (ζ x)] {ζ' : X' → Type} [∀ x, NormedAddCommGroup (ζ' x)]
    [∀ x, InnerProductSpace ℝ (ζ' x)] [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 1)) ζ)]
    [FiberBundle (EuclideanSpace ℝ (Fin 1)) ζ] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 1)) ζ]
    [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 1)) ζ]
    [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 1)) ζ')]
    [FiberBundle (EuclideanSpace ℝ (Fin 1)) ζ'] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 1)) ζ']
    [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 1)) ζ']
    (c : OrthonormalFrameB 1 ζ →[Matrix.orthogonalGroup (Fin 1) ℝ] OrthonormalFrameB 1 ζ')
    (hc : Continuous c) :
    Functor.uncurry.map (StructuredBordism.map (isBundleMap_bundleMapOfFrames c hc) 1 1) ≫
        strToFieldBord ζ' =
      strToFieldBord ζ ≫ DimensionOne.mapColour c hc := by
  refine (map_comp_strToFieldBord (isBundleMap_bundleMapOfFrames c hc)).trans
    (congrArg (strToFieldBord ζ ≫ ·) ?_)
  refine NatTrans.ext (funext fun d => SSet.hom_ext fun L =>
    ConcreteCategory.hom_ext _ _ fun σ => ?_)
  exact StructuredFamily.eq_of_value_eq rfl fun p hp _ => Quotient.inductionOn
    (motive := fun v => classFun (isBundleMap_bundleMapOfFrames c hc) v =
      DimensionOne.mapClassColour c v)
    (Opens.value (σ : StructuredFamily (fieldStructure (structureClassType 1
      (OrthonormalFrameB 1 ζ))) _ _ _) ⟨p, hp⟩) (classFun_bundleMapOfFrames c hc)

end Published2.Links.HigherBordism

end
