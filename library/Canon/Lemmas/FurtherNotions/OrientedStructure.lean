import Canon.Lemmas.Checks.FrameBundle.Isometry
import Canon.Lemmas.Checks.Orientation.StructureGroup
import Canon.Lemmas.FusionFieldTheory.Closed.EquivariantExtension
import Canon.Lemmas.Links3.Topology.PullbackBundle

/-!
# Structures for the universal oriented bundle are orientations

Let `E` be the bundle over `X` of a classifying pair of the rotation group. A closed manifold `M`
of dimension `n ≥ 1` has a map to `X` that pulls `E` back to the tangent bundle exactly when it can
be oriented.

## Main results

* `FurtherNotions.OrientedStructure.isOrientableB_iff`
-/

open Bundle Module Manifold Topology
open scoped ContDiff

namespace FurtherNotions.OrientedStructure

variable {n : ℕ} {X Q : Type} [TopologicalSpace X] {E : X → Type} [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℝ (E x)] [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin n)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin n)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin n)) E]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n)) E]

/-- Isometries from the fibres of one bundle onto those of another pull frames back,
continuously. -/
theorem continuous_mk_map_symm {M Z : Type} [TopologicalSpace M] [TopologicalSpace Z]
    {E' : M → Type} [∀ x, NormedAddCommGroup (E' x)] [∀ x, InnerProductSpace ℝ (E' x)]
    [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin n)) E')]
    [FiberBundle (EuclideanSpace ℝ (Fin n)) E'] [VectorBundle ℝ (EuclideanSpace ℝ (Fin n)) E']
    [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n)) E'] {f : M → X}
    {T : ∀ m, E' m ≃ₗᵢ[ℝ] E (f m)}
    (hT : Continuous fun v : TotalSpace (EuclideanSpace ℝ (Fin n)) E' =>
      (⟨f v.proj, T v.proj v.2⟩ : TotalSpace (EuclideanSpace ℝ (Fin n)) E))
    {p : Z → M} (hp : Continuous p) {b : ∀ z, OrthonormalBasis (Fin n) ℝ (E (f (p z)))}
    (hb : ∀ i, Continuous fun z => (⟨f (p z), b z i⟩ : TotalSpace (EuclideanSpace ℝ (Fin n)) E)) :
    Continuous fun z => (OrthonormalFrameB.mk (p z) ((b z).map (T (p z)).symm) :
      OrthonormalFrameB n E') := by
  refine OrthonormalFrameB.isInducing_toProd.continuous_iff.2 (hp.prodMk (continuous_pi fun i => ?_))
  refine continuous_iff_continuousAt.2 fun z₀ => ?_
  obtain ⟨U, hU, hz₀, S, hS⟩ := OrthonormalFrameB.exists_continuousOn_frames (n := n) (E := E')
    (p z₀)
  refine (continuousOn_iff_continuous_domRestrict.2 ?_).continuousAt
    ((hU.preimage hp).mem_nhds hz₀)
  have hSz : ∀ j, Continuous fun z : p ⁻¹' U =>
      (⟨p z.1, S (p z.1) j⟩ : TotalSpace (EuclideanSpace ℝ (Fin n)) E') := fun j =>
    (hS j).comp_continuous (hp.comp continuous_subtype_val) fun z => z.2
  refine (continuous_totalSpace_sum_smul (F := EuclideanSpace ℝ (Fin n)) (E := E') Finset.univ
    (f := fun z : p ⁻¹' U => p z.1) (hp.comp continuous_subtype_val)
    (c := fun j z => inner ℝ (T (p z.1) (S (p z.1) j)) (b z.1 i)) (v := fun j z => S (p z.1) j)
    (fun j _ => ?_) fun j _ => hSz j).congr fun z => congrArg (TotalSpace.mk (p z.1)) ?_
  · exact Continuous.inner_bundle (F := EuclideanSpace ℝ (Fin n)) (E := E)
      (b := fun z : p ⁻¹' U => f (p z.1)) (hT.comp (hSz j)) ((hb i).comp continuous_subtype_val)
  · change _ = ((b z.1).map (T (p z.1)).symm) i
    rw [OrthonormalBasis.map_apply, ← (S (p z.1)).sum_repr' ((T (p z.1)).symm (b z.1 i))]
    refine Finset.sum_congr rfl fun j _ => congrArg (· • _) ?_
    rw [← (T (p z.1)).inner_map_map, LinearIsometryEquiv.apply_symm_apply]

variable [TopologicalSpace Q] [MulAction (Matrix.rotationGroup n) Q] {pr : Q → X}
  {φ : Q → (orthonormalFrameBundle n E).TotalSpace}

/-- **Structures for the universal oriented bundle are orientations.** A closed manifold can be
oriented exactly when its tangent bundle is pulled back from the universal oriented bundle. -/
theorem isOrientableB_iff [NeZero n]
    (hφ : IsClassifyingReduction (Matrix.rotationGroup.inclusion n :
      Matrix.rotationGroup n →* Matrix.orthogonalGroup (Fin n) ℝ) pr φ)
    {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) 1 M]
    [RiemannianBundle (fun m : M => TangentSpace (𝓡 n) m)]
    [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n))
      (fun m : M => TangentSpace (𝓡 n) m)] :
    IsOrientableB (𝓡 n) M ↔ ∃ (f : M → X) (T : ∀ m, TangentSpace (𝓡 n) m ≃ₗᵢ[ℝ] E (f m)),
      Continuous f ∧ Continuous fun v : TangentBundle (𝓡 n) M =>
        (⟨f v.proj, T v.proj v.2⟩ : TotalSpace (EuclideanSpace ℝ (Fin n)) E) := by
  obtain ⟨hpr, ⟨hQ, hπ⟩, hφc, hφpr, hφg⟩ := hφ
  constructor
  · rintro ⟨o⟩
    let R := Checks.positiveReduction o
    have : ContinuousSMul (Matrix.rotationGroup n) Q := hpr.continuousSMul
    obtain ⟨J, hJ⟩ :=
      FusionFieldTheory.exists_continuousMap_smul_of_subsingleton_homotopyGroup (d := n)
        R.bundle.isPrincipalBundle (fun m =>
          ⟨(chartAt (EuclideanSpace ℝ (Fin n)) m).trans
            (EuclideanSpace.equiv (Fin n) ℝ).toHomeomorph.toOpenPartialHomeomorph, by simp⟩) hπ
    choose s hs using R.bundle.isPrincipalBundle.surjective
    have hf : ∀ q, pr (J q) = pr (J (s (R.bundle.proj q))) := fun q => by
      obtain ⟨g, hg⟩ := R.bundle.isPrincipalBundle.exists_smul_eq (hs (R.bundle.proj q))
      rw [← hg, hJ, hpr.map_smul, hg]
    obtain ⟨T, hT, -⟩ := Checks.FrameBundle.exists_isometry (e := fun m => pr (J (s m)))
      (χ := (Matrix.rotationGroup.inclusion n :
        Matrix.rotationGroup n →* Matrix.orthogonalGroup (Fin n) ℝ))
      (φ := R.toFrame) (ψ := fun q => φ (J q)) R.bundle.isPrincipalBundle R.toFrame.continuous
      (hφc.comp J.continuous) R.proj_toFrame (fun q => (hφpr _).trans (hf q)) R.toFrame_smul
      fun g q => (congrArg φ (hJ g q)).trans (hφg g _)
    refine ⟨_, T, ?_, hT⟩
    exact R.bundle.isPrincipalBundle.isOpenQuotientMap.isQuotientMap.continuous_iff.2
      ((hpr.continuous.comp J.continuous).congr hf)
  · rintro ⟨f, T, hf, hT⟩
    refine (Checks.isOrientableB_iff_nonempty_tangentReduction (𝓡 n) M).2 ?_
    let P := {z : M × Q // pr z.2 = f z.1}
    let : MulAction (Matrix.rotationGroup n) P :=
      { smul := fun g z => ⟨(z.1.1, g • z.1.2), (hpr.map_smul g z.1.2).trans z.2⟩
        one_smul := fun z => Subtype.ext (Prod.ext rfl (one_smul _ z.1.2))
        mul_smul := fun g h z => Subtype.ext (Prod.ext rfl (mul_smul g h z.1.2)) }
    choose b hb using fun z : P => Checks.FrameBundle.exists_eq_mk (φ z.1.2) ((hφpr z.1.2).trans z.2)
    refine ⟨⟨⟨P, fun z => z.1.1, hpr.pullback ⟨f, hf⟩ fun _ _ => rfl⟩,
      ⟨fun z => OrthonormalFrameB.mk z.1.1 ((b z).map (T z.1.1).symm),
        continuous_mk_map_symm hT (continuous_fst.comp continuous_subtype_val) fun i => ?_⟩,
      fun _ => rfl, fun g z => ?_⟩⟩
    · refine ((OrthonormalFrameB.continuous_basis_apply i).comp (hφc.comp
        (continuous_snd.comp continuous_subtype_val))).congr fun z => ?_
      change (⟨OrthonormalFrameB.proj (φ z.1.2), OrthonormalFrameB.basis (φ z.1.2) i⟩ :
        TotalSpace (EuclideanSpace ℝ (Fin n)) E) = _
      rw [hb z]
      rfl
    · have h : b (g • z) = rotateBasis (Matrix.rotationGroup.inclusion n g) (b z) := by
        have h1 := (hb (g • z)).symm.trans ((hφg g z.1.2).trans (congrArg _ (hb z)))
        exact eq_of_heq (TotalSpace.mk.inj h1).2
      refine congrArg (TotalSpace.mk z.1.1) (DFunLike.ext _ _ fun i => ?_)
      change ((b (g • z)).map (T z.1.1).symm) i =
        rotateBasis (Matrix.rotationGroup.inclusion n g) ((b z).map (T z.1.1).symm) i
      simp only [h, OrthonormalBasis.map_apply, rotateBasis_apply, map_sum, map_smul]

end FurtherNotions.OrientedStructure
