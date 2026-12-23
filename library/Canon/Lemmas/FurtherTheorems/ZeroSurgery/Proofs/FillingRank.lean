/-
The number of classes of a part that carries the fundamental groupoid.
-/
import Canon.KnotFloer.Proofs.Fibred.FibreSurfaceEquiv
import Canon.Lemmas.FurtherTheorems.ZeroSurgery.Proofs.PartClass

/-!
# Classes of a part that carries the fundamental groupoid

If the open side of a piece is equivalent on fundamental groupoids to that of a larger one, each
map to the circle on the smaller piece extends to the larger one, up to maps with a lift.  So the
smaller piece has at most as many classes without relations as the larger one.

## Main results

* `FurtherTheorems.ZeroSurgery.exists_extension_of_isGroupoidEquiv`
* `FurtherTheorems.ZeroSurgery.classRank_le_of_isGroupoidEquiv`
-/

noncomputable section

open Set Function Topology Canon Canon.Sutured FarFloer.FibredDetection
open scoped Manifold ContDiff unitInterval

namespace FurtherTheorems.ZeroSurgery

variable {M : Type} [TopologicalSpace M] [T2Space M] [SigmaCompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] {P P' : Piece M}

/-- A product of maps with lifts has a lift. -/
private theorem hasLiftOn_prod {ι X : Type*} [TopologicalSpace X] {S : Set X} {f : ι → X → Circle}
    (s : Finset ι) (h : ∀ i ∈ s, HasLiftOn (f i) S) : HasLiftOn (fun x => ∏ i ∈ s, f i x) S := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ => 0, continuousOn_const, fun x _ => by simp⟩
  | insert i s hi ih =>
    simp_rw [Finset.prod_insert hi]
    exact (h i (Finset.mem_insert_self i s)).mul (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

/-- The open side of a piece carries the fundamental groupoid of the piece. -/
private theorem isGroupoidEquiv_openSide (P : Piece M) :
    IsGroupoidEquiv {x | 0 < P.height x} P.side := by
  obtain ⟨Φ, hΦ, hΦ0, hΦB, hΦA, hΦ1, -⟩ := exists_push_side P one_pos
  exact .of_push (fun x (hx : 0 < P.height x) => hx.le) Φ hΦ hΦ0 hΦB hΦA hΦ1

/-- **Classes extend.**  If the open side of a piece is equivalent on fundamental groupoids to that
of a larger one, each map to the circle on the smaller piece is, up to a map with a lift, one on the
larger. -/
theorem exists_extension_of_isGroupoidEquiv (hsub : P'.side ⊆ P.side)
    (h : IsGroupoidEquiv {x | 0 < P'.height x} {x | 0 < P.height x}) {g : M → Circle}
    (hg : ContinuousOn g P'.side) :
    ∃ G : M → Circle, ContinuousOn G P.side ∧ HasLiftOn (fun x => G x * (g x)⁻¹) P'.side := by
  classical
  set U' : Set M := {x | 0 < P'.height x}
  set U : Set M := {x | 0 < P.height x}
  have hO' : IsGroupoidEquiv U' P'.side := isGroupoidEquiv_openSide P'
  have hU' : IsOpen U' := isOpen_lt continuous_const P'.isCompactSide.contMDiff.continuous
  have hU : IsOpen U := isOpen_lt continuous_const P.isCompactSide.contMDiff.continuous
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) M
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) M
  have := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin 3)) M
  have := hU'.locallyPathConnectedSpace
  have := hU.locallyPathConnectedSpace
  have := hU.locallyCompactSpace
  have : PathConnectedSpace U' := isPathConnected_iff_pathConnectedSpace.1
    (hO'.isPathConnected (isPathConnected_side P'))
  have : PathConnectedSpace U := isPathConnected_iff_pathConnectedSpace.1
    ((isGroupoidEquiv_openSide P).isPathConnected (isPathConnected_side P))
  -- the class on the open side extends to the larger open side
  have hloc (y : U) : ∃ V : Set U, IsOpen V ∧ y ∈ V ∧ SimplyConnectedSpace V := by
    obtain ⟨V, hVU, hV, hyV, hVs⟩ :=
      exists_isOpen_isSimplyConnected_subset (𝓡 3) (y : M) U (hU.mem_nhds y.2)
    refine ⟨Subtype.val ⁻¹' V, hV.preimage continuous_subtype_val, hyV, ?_⟩
    refine IsEmbedding.subtypeVal.isSimplyConnected_image.1 ?_
    rwa [Subtype.image_preimage_coe, inter_eq_right.2 hVU]
  obtain ⟨x₀⟩ := (inferInstance : Nonempty U')
  obtain ⟨α, hα⟩ := CircleMaps.exists_comp_homotopic hloc (ContinuousMap.inclusion h.subset)
    (h.bijective_map x₀) ⟨fun x => g x, hg.comp_continuous continuous_subtype_val fun x =>
      hO'.subset x.2⟩
  -- pushed into the open side it is defined on the piece
  obtain ⟨Φ, hΦ, hΦ0, -, hΦA, hΦ1, -⟩ := exists_push_side P one_pos
  let push (x : P.side) : U := ⟨Φ (1, x), hΦ1 x x.2⟩
  have hpush : Continuous push :=
    (hΦ.comp_continuous (by fun_prop) fun x => ⟨mem_univ _, x.2⟩).subtype_mk _
  set G : M → Circle := fun x => if hx : x ∈ P.side then α (push ⟨x, hx⟩) else 1
  have hGx (x : M) (hx : x ∈ P.side) : G x = α (push ⟨x, hx⟩) := dif_pos hx
  have hG : ContinuousOn G P.side := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact (α.continuous.comp hpush).congr fun x => (hGx x x.2).symm
  refine ⟨G, hG, hasLiftOn_side_of_isGroupoidOnto hO'.toIsGroupoidOnto
    ((hG.mono hsub).mul hg.inv) ?_⟩
  -- on the open side the push and the homotopy give the lift
  obtain ⟨F⟩ := hα
  let H : C(I × U', Circle) :=
    { toFun := fun q => α ⟨Φ (q.1, q.2), hΦA _ _ (h.subset q.2.2)⟩ * (F q)⁻¹
      continuous_toFun := (α.continuous.comp ((hΦ.comp_continuous (by fun_prop)
        fun q => ⟨mem_univ _, hsub (hO'.subset q.2.2)⟩).subtype_mk _)).mul F.continuous.inv }
  obtain ⟨θ, hθ⟩ := exists_lift_of_homotopy H 0 fun x => by
    show Circle.exp 0 = α _ * (F (0, x))⁻¹
    rw [F.apply_zero, Circle.exp_zero, eq_comm, mul_inv_eq_one]
    exact congrArg α (Subtype.ext (hΦ0 x (hsub (hO'.subset x.2))))
  have hval (x : U') : extend Subtype.val θ 0 (x : M) = θ x :=
    Subtype.val_injective.extend_apply _ _ _
  refine ⟨extend Subtype.val θ 0, ?_, fun x hx => ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    exact θ.continuous.congr fun x => (hval x).symm
  · rw [hval ⟨x, hx⟩, hθ]
    show α _ * (F (1, ⟨x, hx⟩))⁻¹ = G x * (g x)⁻¹
    rw [F.apply_one, hGx x (hsub (hO'.subset hx))]
    rfl

/-- **Fewer classes.**  If the open side of a piece is equivalent on fundamental groupoids to that
of a larger one, it has at most as many classes that vanish on a set as the larger piece has
on a set on which the classes vanish as soon as they do on the first. -/
theorem classRank_le_of_isGroupoidEquiv {S S' : Set M} (hsub : P'.side ⊆ P.side)
    (h : IsGroupoidEquiv {x | 0 < P'.height x} {x | 0 < P.height x}) (hS' : S' ⊆ P'.side)
    (hS : ∀ G : M → Circle, ContinuousOn G P.side → HasLiftOn G S' → HasLiftOn G S) :
    P'.classRank S' ≤ P.classRank S := by
  obtain ⟨g, hg, hind⟩ := P'.exists_classes_card_eq S'
  choose G hG hGg using fun i => exists_extension_of_isGroupoidEquiv hsub h (hg i).1
  refine Piece.le_classRank (g := G) (fun i => ⟨hG i, hS _ (hG i) ?_⟩) fun m hm => hind m ?_
  · exact (((hGg i).mono hS').mul (hg i).2).congr fun x _ => by simp
  · refine ((hm.mono hsub).mul (hasLiftOn_prod Finset.univ fun i _ =>
      (hGg i).zpow (-m i))).congr fun x _ => ?_
    simp only [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => by simp [mul_zpow]

end FurtherTheorems.ZeroSurgery
