/-
Spin structures that agree under a map of an open set.
-/
import Canon.Kirby.SurgeryMeridian.Witnesses.MeridianFrames
import Canon.Lemmas.Links2.Proofs.Spin.ManifoldSpinStructure
import Canon.Lemmas.Manifold.Orientation.Opens
import Canon.Other.Proofs.Lemmas.Manifold.Rokhlin.SumDefs

/-!
# Maps that preserve spin structures on an open set

Let `U` be an open set of a connected oriented 3-manifold `P` and `f` a map from `U` to another such
manifold.  For spin structures of the two manifolds, `Canon.ManifoldSpinStructure.AgreesAlong` says
that they take the same value on a closed curve of frames over points of `U` off a set `K` and on
its image under `f`, if the image is a closed curve of frames.  The official
`Published2.SpinStructure.IsSpinPreservingOn` asks as well that the image be one, which holds if `f`
is continuously differentiable and preserves the orientation.

## Main results

* `Published2.Links.ManifoldSpin.isSpinPreservingOn_iff`: the two properties for every map.
* `Published2.Links.ManifoldSpin.agreesAlong_iff`: they are the same for maps that preserve the
  orientation.
-/

open scoped Manifold ContDiff
open Manifold Module OrientedFrameBundle Published2.OrientedFrames TopologicalSpace

noncomputable section

namespace Published2.Links.ManifoldSpin

variable {P N : Type} [TopologicalSpace P] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) P]
  [IsManifold (𝓡 3) ∞ P] [TopologicalSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]

omit [IsManifold (𝓡 3) ∞ P] [IsManifold (𝓡 3) ∞ N] in
/-- The differential of the restriction of a map to an open set is that of the map, also where the
map is not differentiable. -/
theorem tangentMap_comp_subtypeVal (f : P → N) {U : Opens P} (v : TangentBundle (𝓡 3) U) :
    tangentMap (𝓡 3) (𝓡 3) (fun x : U => f x) v =
      tangentMap (𝓡 3) (𝓡 3) f (tangentMap (𝓡 3) (𝓡 3) (Subtype.val : U → P) v) := by
  by_cases h : MDifferentiableAt (𝓡 3) (𝓡 3) f (v.1 : P)
  · exact tangentMap_comp_at v h ((contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero)
  · have h' : ¬ MDifferentiableAt (𝓡 3) (𝓡 3) (fun x : U => f x) v.1 := fun h' =>
      h ((differentiableWithinAt_localInvariantProp.liftPropAt_iff_comp_subtype_val f v.1).2 h')
    simp only [tangentMap, mfderiv_zero_of_not_mdifferentiableAt h,
      mfderiv_zero_of_not_mdifferentiableAt h']
    rfl

variable [ConnectedSpace P] [ConnectedSpace N]
  {o : Manifold.Orientation (𝓡 3) P} {o' : Manifold.Orientation (𝓡 3) N}
  {p₀ : OrientedFrameBundle o} {p₀' : OrientedFrameBundle o'}

/-- **Preserving spin structures on an open set.**  Let `f` be any map between connected oriented
3-manifolds.  It preserves the spin structures `σ` and `σ'` on the part of the open set `U` off `K`,
in the sense of the official `Published2.SpinStructure.IsSpinPreservingOn`, exactly when two things
hold: `σ` and `σ'` agree along `f`, in the sense of `Canon.ManifoldSpinStructure.AgreesAlong`, and
`f` carries closed curves of frames over this part to closed curves of frames. -/
theorem isSpinPreservingOn_iff (σ : SpinStructureB o p₀) (σ' : SpinStructureB o' p₀') (f : P → N)
    (U : Opens P) (K : Set P) :
    SpinStructure.IsSpinPreservingOn σ σ' f (U \ K) ↔
      (spinEquiv p₀ finrank_euclideanSpace_fin σ).AgreesAlong
          (spinEquiv p₀' finrank_euclideanSpace_fin σ') (fun x : U => f x) K ∧
        ∀ γ : C(Circle, OrientedFrameBundle o), (∀ z, projection o (γ z) ∈ (U \ K : Set P)) →
          ∃ γ' : C(Circle, OrientedFrameBundle o'), IsImageLoop f γ γ' := by
  have h : finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := finrank_euclideanSpace_fin
  let := SpinStructureB.pathConnectedSpace_frames p₀
  let := SpinStructureB.pathConnectedSpace_frames p₀'
  have hfoot : ∀ (p : OrientedFrameBundle o) i, (p.1.2 i).1 = p.1.1 := fun p i => by
    rw [← totalSpaceMk_vec p i]
  have hfoot' : ∀ (p : OrientedFrameBundle o') i, (p.1.2 i).1 = p.1.1 := fun p i => by
    rw [← totalSpaceMk_vec p i]
  constructor
  · refine fun H => ⟨fun e γ δ hK hγ hδ => ?_, fun γ hγ => (H γ hγ).imp fun _ => And.left⟩
    obtain ⟨γ, rfl⟩ : ∃ γ' : C(Circle, OrientedFrameBundle o),
        γ = ContinuousMap.comp (otherHomeomorph (o := o) h : C(_, _)) γ' :=
      ⟨ContinuousMap.comp ((otherHomeomorph (o := o) h).symm : C(_, _)) γ,
        ContinuousMap.ext fun z => ((otherHomeomorph h).apply_symm_apply _).symm⟩
    obtain ⟨δ, rfl⟩ : ∃ δ' : C(Circle, OrientedFrameBundle o'),
        δ = ContinuousMap.comp (otherHomeomorph (o := o') h : C(_, _)) δ' :=
      ⟨ContinuousMap.comp ((otherHomeomorph (o := o') h).symm : C(_, _)) δ,
        ContinuousMap.ext fun z => ((otherHomeomorph h).apply_symm_apply _).symm⟩
    have hγ' : ∀ z i, (γ z).1.2 i = tangentMap (𝓡 3) (𝓡 3) (Subtype.val : U → P)
        (e z (Fin.cast h i)) := fun z i => hγ z (Fin.cast h i)
    have hδ' : ∀ z i, (δ z).1.2 i = tangentMap (𝓡 3) (𝓡 3) f ((γ z).1.2 i) := fun z i => by
      rw [hγ', ← tangentMap_comp_subtypeVal]
      exact hδ z (Fin.cast h i)
    let i₀ : Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3))) := Fin.cast h.symm 0
    have hbase : ∀ z, (γ z).1.1 = ((e z 0).1 : P) := fun z => by
      rw [← hfoot (γ z) i₀, hγ']
      rfl
    obtain ⟨δ', hi, hv⟩ := H γ fun z => by
      show (γ z).1.1 ∈ _
      rw [hbase]
      exact ⟨(e z 0).1.2, hK z 0⟩
    obtain rfl : δ' = δ := hi.eq fun z =>
      ⟨by rw [← hfoot' (δ z) i₀, hδ', ← hfoot (γ z) i₀]; rfl, hδ' z⟩
    obtain ⟨g, hg⟩ := FundamentalGroup.exists_representsLoop p₀ γ
    obtain ⟨g', hg'⟩ := FundamentalGroup.exists_representsLoop p₀' δ'
    rw [monodromy_spinEquiv p₀ h σ hg, monodromy_spinEquiv p₀' h σ' hg', hv g g' hg hg']
  · rintro ⟨H, him⟩ γ hγ
    obtain ⟨δ, hδ⟩ := him γ hγ
    refine ⟨δ, hδ, fun g g' hg hg' => ?_⟩
    have hU : ∀ z i, ((γ z).1.2 i).1 ∈ (U \ K : Set P) := fun z i => by
      rw [hfoot]
      exact hγ z
    let e : Circle → Fin 3 → TangentBundle (𝓡 3) U := fun z i =>
      ⟨⟨((γ z).1.2 (Fin.cast h.symm i)).1, (hU z _).1⟩, ((γ z).1.2 (Fin.cast h.symm i)).2⟩
    have he : ∀ z i, (γ z).1.2 (Fin.cast h.symm i) =
        tangentMap (𝓡 3) (𝓡 3) (Subtype.val : U → P) (e z i) := fun z i => by
      rw [tangentMap, mfderiv_opens_subtype_val]
      rfl
    let φ : C(OrientedFrameBundle o, Canon.PositiveFrames o.toOther 3) :=
      otherHomeomorph (o := o) h
    let φ' : C(OrientedFrameBundle o', Canon.PositiveFrames o'.toOther 3) :=
      otherHomeomorph (o := o') h
    have key := H e (φ.comp γ) (φ'.comp δ) (fun z i => (hU z _).2) he
      fun z i => by rw [tangentMap_comp_subtypeVal, ← he]; exact (hδ z).2 _
    exact (Additive.ofMul.injective (Canon.signEquiv.injective
      ((monodromy_spinEquiv p₀' h σ' hg').symm.trans
        (key.trans (monodromy_spinEquiv p₀ h σ hg))))).symm

/-- **Preserving spin structures on an open set.**  Let `f` be a map between connected oriented
3-manifolds that is continuously differentiable and preserves the orientation on the part of the
open set `U` off the closed set `K`.  Then the spin structures `σ` and `σ'` agree along `f` off `K`,
in the sense of `Canon.ManifoldSpinStructure.AgreesAlong`, exactly when `f` preserves them there, in
the sense of the official `Published2.SpinStructure.IsSpinPreservingOn`. -/
theorem agreesAlong_iff (σ : SpinStructureB o p₀) (σ' : SpinStructureB o' p₀') {f : P → N}
    {U : Opens P} {K : Set P} (hK : IsClosed K) (hf : ContMDiffOn (𝓡 3) (𝓡 3) 1 f (U \ K))
    (ho : ∀ x ∈ (U \ K : Set P), o.PreservesAt o' f x) :
    (spinEquiv p₀ finrank_euclideanSpace_fin σ).AgreesAlong
        (spinEquiv p₀' finrank_euclideanSpace_fin σ') (fun x : U => f x) K ↔
      SpinStructure.IsSpinPreservingOn σ σ' f (U \ K) := by
  refine ⟨fun H => (isSpinPreservingOn_iff σ σ' f U K).2 ⟨H, fun γ hγ => ?_⟩,
    fun H => ((isSpinPreservingOn_iff σ σ' f U K).1 H).1⟩
  exact exists_imageFamily (U.isOpen.sdiff hK) hf ho γ hγ

end Published2.Links.ManifoldSpin
