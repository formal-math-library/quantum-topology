/-
Unions of smooth discs of an oriented surface as disjoint unions of planes.
-/
import Canon.Bridge.Proofs.SkeinHomology.DiscBasis
import Canon.Bridge.Proofs.SkeinHomology.Points.PlaneMap
import Canon.Lemmas.Manifold.LocalDiffeomorphCodRestrict
import Canon.Lemmas.Manifold.Orientation.UniformSign
import Canon.Published2.DiskOpens

/-!
# Unions of smooth discs

The unions of smooth discs `RibbonGraphB.IsSmoothDiscs` of a surface with an oriented atlas are its
finite disjoint unions of disks `Published2.DiskOpens.smoothDiskUnions`: a diffeomorphism of a piece
with the plane which does not preserve the orientations does so after a reflection.

## Main results

* `Published2.Links.SmoothDiscs.isSmoothDiscs_iff`: an open subset of an oriented surface is a
  union of smooth discs exactly when it is diffeomorphic to a finite disjoint union of planes.
-/

open CategoryTheory TopologicalSpace Set Function
open FactorizationHomology FactorizationHomology.Bridge RibbonGraphB
open scoped Manifold ContDiff

noncomputable section

namespace Published2.Links.SmoothDiscs

universe u w

section Range

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]

/-- An injective local diffeomorphism is a diffeomorphism onto its image. -/
theorem exists_opens_range {f : N → M} (hf : IsLocalDiffeomorph J I ∞ f) (hi : Injective f) :
    ∃ V : Opens M, (V : Set M) = range f ∧ Nonempty (V ≃ₘ⟮I, J⟯ N) := by
  let V : Opens M := ⟨range f, hf.isOpen_range⟩
  have hV := Manifold.isLocalDiffeomorph_codRestrict_opens hf V fun x => ⟨x, rfl⟩
  refine ⟨V, rfl, ⟨(hV.diffeomorphOfBijective ⟨fun x y h => hi (congrArg Subtype.val h), ?_⟩).symm⟩⟩
  rintro ⟨_, x, rfl⟩
  exact ⟨x, rfl⟩

end Range

variable {M : Type w} [TopologicalSpace M] [T2Space M] [ParacompactSpace M]
  [ChartedSpace (ℝ × ℝ) M] [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M] [IsOrientedAtlas M]

/-- The points of the surface in the oriented surface of its atlas. -/
def copyDiffeomorph :
    orientedSurface.{u} M ≃ₘ⟮(orientedSurface.{u} M).corners, 𝓘(ℝ, ℝ × ℝ)⟯ M where
  toFun := surfacePoint
  invFun p := (ULift.up p : ULift.{u} M)
  left_inv _ := rfl
  right_inv _ := rfl
  contMDiff_toFun := contMDiff_surfacePoint
  contMDiff_invFun x := by
    refine contMDiffAt_iff_target.2 ⟨continuous_uliftUp.continuousAt, ?_⟩
    exact planeEquiv.contDiff.contMDiff.contMDiffAt.comp x (contMDiffAt_of_mem_maximalAtlas
      (IsManifold.chart_mem_maximalAtlas x) (mem_chart_source _ x))

/-- The coordinates of the model plane. -/
def modelDiffeomorph :
    ModelDisk.{u} (Orthant ∅) ≃ₘ⟮orthantCorners ∅, 𝓡 2⟯ EuclideanSpace ℝ (Fin 2) where
  toFun := ModelDisk.toPlane
  invFun := ModelDisk.ofPlane
  left_inv := ModelDisk.ofPlane_toPlane
  right_inv := ModelDisk.toPlane_ofPlane
  contMDiff_toFun := ModelDisk.contMDiff_toPlane ∞
  contMDiff_invFun := ModelDisk.contMDiff_ofPlane ∞

/-- The reflection of the model plane in its first axis reverses the constant orientations. -/
theorem preserves_reflection (o : _root_.Orientation ℝ (EuclideanSpace ℝ (Fin 2))
      (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2))))) :
    (ModelDisk.orientation.{u} (orthantCorners ∅) o).Preserves
      (-ModelDisk.orientation.{u} (orthantCorners ∅) o)
      (ModelDisk.planeMap.{u} (PlaneMap.prod id Neg.neg)) := by
  rw [Manifold.Orientation.preserves_iff]
  intro x
  have hd : LinearMap.det (fderiv ℝ (PlaneMap.prod id Neg.neg) (ModelDisk.toPlane x) :
      EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) < 0 :=
    (PlaneMap.det_fderiv_reflection _).trans_lt (by norm_num)
  let A : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    LinearEquiv.ofBijective
      (fderiv ℝ (PlaneMap.prod id Neg.neg) (ModelDisk.toPlane x) :
        EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2))
      (ModelDisk.bijective_of_det_ne_zero _ hd.ne)
  refine ⟨A, fun v => ?_, ?_⟩
  · rw [ModelDisk.mfderiv_planeMap PlaneMap.contDiff_reflection]
    rfl
  · exact (_root_.Orientation.map_eq_neg_iff_det_neg o A (by simp)).2 hd

/-- An injective local diffeomorphism of the model plane into an oriented surface has the same image
as an embedding that preserves the orientations. -/
theorem exists_hom_range {S : Surface.{u} false} {f : ModelDisk.{u} (Orthant ∅) → S}
    (hf : IsLocalDiffeomorph (orthantCorners ∅) S.corners ∞ f) (hi : Injective f) :
    ∃ φ : Surface.disk.{u} false ∅ ⟶ S, range (Surface.Hom.toContinuousMap φ) = range f := by
  let r : ModelDisk.{u} (Orthant ∅) → ModelDisk.{u} (Orthant ∅) :=
    ModelDisk.planeMap (PlaneMap.prod id Neg.neg)
  have hr : Involutive r := fun x => by
    refine congrArg ModelDisk.ofPlane (PiLp.ext fun i => ?_)
    fin_cases i
    · rfl
    · exact neg_neg _
  have hrl : IsLocalDiffeomorph (orthantCorners ∅) (orthantCorners ∅) ∞ r :=
    ModelDisk.isLocalDiffeomorph_planeMap PlaneMap.contDiff_reflection fun p =>
      (PlaneMap.det_fderiv_reflection p).trans_ne (by norm_num)
  have hu : IsPreconnected (univ : Set (Surface.disk.{u} false ∅)) := by
    have h := isPreconnected_range (ModelDisk.continuous_ofPlane.{u})
    rwa [(show Surjective ModelDisk.ofPlane.{u} from
      fun x => ⟨_, ModelDisk.ofPlane_toPlane x⟩).range_eq] at h
  rcases Manifold.Orientation.forall_preservesAt_or_forall_neg
    (Surface.disk.{u} false ∅).orientation S.orientation (n := ∞) (by simp) hu
      (fun x _ => hf x) with h | h
  · exact ⟨(⟨⟨f, hf.contMDiff.continuous⟩, ⟨hi, hf⟩, fun x => h x (mem_univ x)⟩ :
      Surface.OrientedEmbedding (Surface.disk.{u} false ∅) S), rfl⟩
  · have hl : IsLocalDiffeomorph (orthantCorners ∅) S.corners ∞ (f ∘ r) := fun x =>
      (hrl x).comp S.corners S (hf (r x))
    have hp : (Surface.disk.{u} false ∅).orientation.Preserves S.orientation (f ∘ r) := fun x => by
      have h' := Manifold.Orientation.preservesAt_neg_neg_iff.2 (h (r x) (mem_univ _))
      rw [show - -S.orientation = S.orientation from
        Manifold.Orientation.ext fun y => neg_neg (S.orientation.toFun y)] at h'
      exact h'.comp (preserves_reflection _ x) ((hf (r x)).mdifferentiableAt (by simp))
        ((hrl x).mdifferentiableAt (by simp))
    exact ⟨(⟨⟨f ∘ r, hl.contMDiff.continuous⟩, ⟨hi.comp hr.injective, hl⟩, hp⟩ :
      Surface.OrientedEmbedding (Surface.disk.{u} false ∅) S), hr.surjective.range_comp f⟩

/-- An open subset is a union of smooth discs exactly when the part of the oriented surface over it
is a disjoint union of planes. -/
theorem isSmoothDiscs_iff_isDiskUnion (U : Opens M) :
    IsSmoothDiscs M U ↔ ((orientedSurface.{w + 1} M).restrict
      (pullOpens (surfaceCopy M) U)).IsDiskUnion false := by
  refine ⟨?_, fun h => ⟨SmoothDiscs.ofHom (surfaceCopy M) h (Surface.ofRestrict _ _), ?_⟩⟩
  · rintro ⟨V, rfl⟩
    exact V.2
  · refine Opens.ext ((congrArg (surfaceCopy M '' ·) (range_ofRestrict _)).trans ?_)
    exact (surfaceCopy M).surjective.image_preimage U

/-- **An open subset of an oriented surface is a union of smooth discs exactly when it is
diffeomorphic to a finite disjoint union of planes.** -/
theorem isSmoothDiscs_iff (U : Opens M) :
    IsSmoothDiscs M U ↔ U ∈ DiskOpens.smoothDiskUnions 𝓘(ℝ, ℝ × ℝ) 2 M := by
  rw [isSmoothDiscs_iff_isDiskUnion]
  let S := orientedSurface.{w + 1} M
  let W := pullOpens (surfaceCopy M) U
  constructor
  · rintro ⟨k, σ, φ, hσ, -, hd, hc⟩
    obtain rfl : σ = fun _ => ∅ := funext fun a => Finset.mem_singleton.1 (hσ a)
    let g (a : Fin k) : ModelDisk (Orthant ∅) → M := fun x =>
      copyDiffeomorph (Surface.Hom.toContinuousMap (φ a ≫ S.ofRestrict W) x)
    have hval (a : Fin k) (x : ModelDisk (Orthant ∅)) :
        g a x = copyDiffeomorph (Surface.Hom.toContinuousMap (φ a) x).1 := rfl
    have hg (a : Fin k) := exists_opens_range (I := 𝓘(ℝ, ℝ × ℝ)) (J := orthantCorners ∅) (f := g a)
      (fun x => ((Surface.Hom.isEmbedding (φ a ≫ S.ofRestrict W)).2 x).comp _ _
        (copyDiffeomorph.isLocalDiffeomorph _))
      (copyDiffeomorph.injective.comp (Surface.Hom.isEmbedding (φ a ≫ S.ofRestrict W)).1)
    choose V hV hΦ using hg
    refine ⟨k, V, fun a b hab => ?_, Opens.ext ?_, fun a => (hΦ a).map fun Φ =>
      Φ.trans modelDiffeomorph⟩
    · rw [onFun, ← Opens.coe_disjoint, hV, hV, disjoint_left]
      rintro _ ⟨x, rfl⟩ ⟨y, hy⟩
      rw [hval, hval] at hy
      exact disjoint_left.1 (hd hab) ⟨x, rfl⟩
        ⟨y, Subtype.ext (copyDiffeomorph.injective hy)⟩
    · rw [Opens.coe_iSup]
      ext p
      simp only [hV, mem_iUnion]
      constructor
      · rintro ⟨a, x, rfl⟩
        exact (Surface.Hom.toContinuousMap (φ a) x).2
      · intro hp
        obtain ⟨a, x, hx⟩ := mem_iUnion.1 (hc.symm.subset
          (mem_univ (⟨copyDiffeomorph.symm p, hp⟩ : S.restrict W)))
        exact ⟨a, x, (hval a x).trans
          (congrArg (fun y : S.restrict W => copyDiffeomorph y.1) hx)⟩
  · rintro ⟨k, V, hd, rfl, hV⟩
    have hφ (a : Fin k) : ∃ φ : Surface.disk false ∅ ⟶ S.restrict W,
        ∀ y, y ∈ range (Surface.Hom.toContinuousMap φ) ↔ copyDiffeomorph y.1 ∈ V a := by
      obtain ⟨Φ⟩ := hV a
      let Ψ := Φ.trans modelDiffeomorph.symm
      let f : ModelDisk (Orthant ∅) → S := fun x => copyDiffeomorph.symm (Ψ.symm x).1
      have hf : IsLocalDiffeomorph (orthantCorners ∅) S.corners ∞ f := fun x =>
        ((Ψ.symm.isLocalDiffeomorph x).comp _ _ (isLocalDiffeomorph_opens_val (V a) _)).comp _ _
          (copyDiffeomorph.symm.isLocalDiffeomorph _)
      obtain ⟨ψ, hψ⟩ := exists_hom_range hf (copyDiffeomorph.symm.injective.comp
        (Subtype.val_injective.comp Ψ.symm.injective))
      have hr (y : S) : y ∈ range f ↔ copyDiffeomorph y ∈ V a := by
        constructor
        · rintro ⟨x, rfl⟩
          exact (Ψ.symm x).2
        · intro hy
          refine ⟨Ψ ⟨_, hy⟩, ?_⟩
          change copyDiffeomorph.symm (Ψ.symm (Ψ _)).1 = y
          rw [Ψ.symm_apply_apply]
          rfl
      obtain ⟨φ, hφ⟩ := Surface.exists_comp_eq_of_range_subset (S.ofRestrict W) ψ (by
        rw [hψ, range_ofRestrict]
        intro y hy
        exact le_iSup V a ((hr y).1 hy))
      refine ⟨φ, fun y => ?_⟩
      rw [← hr, ← hψ, ← hφ]
      exact exists_congr fun x => ⟨congrArg Subtype.val, fun h => Subtype.ext h⟩
    choose φ hφ using hφ
    refine ⟨k, fun _ => ∅, φ, fun _ => Finset.mem_singleton_self _, fun _ => trivial,
      fun a b hab => disjoint_left.2 fun y ha hb => ?_, eq_univ_of_forall fun y => ?_⟩
    · exact disjoint_left.1 (Opens.coe_disjoint.2 (hd hab)) ((hφ a y).1 ha) ((hφ b y).1 hb)
    · obtain ⟨a, ha⟩ := Opens.mem_iSup.1 y.2
      exact mem_iUnion.2 ⟨a, (hφ a y).2 ha⟩

end Published2.Links.SmoothDiscs

end
