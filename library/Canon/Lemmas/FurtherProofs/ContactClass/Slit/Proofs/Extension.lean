/-
Bends and moves with compact support, carried along an open embedding.
-/
import Canon.Bridge.Proofs.Sutured.Moves.Basic
import Canon.Lemmas.HandleCalculus.Proofs.GoodSide.BendOff
import Canon.Lemmas.Manifold.EmbeddedPushforward

/-!
# Bends and moves in an open part

An open part of a three-manifold is given by an embedding `j`.  A set is changed there by replacing
its part in the range of `j` by the image of a set upstairs.  Bends upstairs become bends off the
complement of the part, and moves with compact support upstairs become moves off the complement.

## Main definitions

* `FurtherProofs.ContactClass.replaceIn j S V`: the set `S` with its part in the range of `j`
  replaced by the image of `V`.

## Main results

* `FurtherProofs.ContactClass.reflTransGen_isBendOff`: chains of bends.
* `FurtherProofs.ContactClass.isFlowMovableOff_replaceIn`: moves.
-/

noncomputable section

open Set Filter Metric Function
open scoped Manifold ContDiff Topology

namespace FurtherProofs.ContactClass

open Canon HandleCalculus

variable {M P : Type*} {j : P → M} {S T : Set M} {U V : Set P}

/-- The set `S` with its part in the range of `j` replaced by the image of `V`. -/
def replaceIn (j : P → M) (S : Set M) (V : Set P) : Set M := j '' V ∪ S \ range j

/-- In the range of the embedding the new set is the image of the given one. -/
theorem mem_replaceIn_apply (hj : Injective j) (y : P) : j y ∈ replaceIn j S V ↔ y ∈ V :=
  ⟨fun h => h.elim (fun ⟨_, hz, e⟩ => hj e ▸ hz) fun h => absurd (mem_range_self y) h.2,
    fun h => .inl (mem_image_of_mem j h)⟩

/-- Off the range of the embedding the set is not changed. -/
theorem mem_replaceIn_of_notMem {x : M} (hx : x ∉ range j) : x ∈ replaceIn j S V ↔ x ∈ S :=
  ⟨fun h => h.elim (fun ⟨y, _, e⟩ => absurd ⟨y, e⟩ hx) fun h => h.1, fun h => .inr ⟨h, hx⟩⟩

/-- Replacing a part by itself does not change the set. -/
theorem replaceIn_preimage : replaceIn j S (j ⁻¹' S) = S := by
  rw [replaceIn, image_preimage_eq_inter_range, inter_union_sdiff]

variable [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  [TopologicalSpace P] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) P] [IsManifold (𝓡 3) ∞ P]

omit [IsManifold (𝓡 3) ∞ P] in
/-- A bend upstairs is a bend off the complement of the range. -/
theorem isBendOff_replaceIn (hj : Topology.IsOpenEmbedding j)
    (hd : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ j) (h : Bridge.Stable.IsBend U V) :
    IsBendOff (range j)ᶜ (replaceIn j S U) (replaceIn j S V) := by
  obtain ⟨ψ, hψ, hball, hin, hout⟩ := h
  have hne : Nonempty P := ⟨ψ.symm 0⟩
  set e := hj.toOpenPartialHomeomorph j
  have he : ∀ y, e.symm (j y) = y := fun y => e.left_inv (mem_univ y)
  set ψ' := e.symm.trans ψ
  have hsrc : ∀ x, x ∈ ψ'.source ↔ ∃ y ∈ ψ.source, j y = x := fun x => by
    constructor
    · intro hx
      have hx1 : x ∈ range j := by simpa [e] using hx.1
      obtain ⟨y, rfl⟩ := hx1
      exact ⟨y, by simpa [he] using hx.2, rfl⟩
    · rintro ⟨y, hy, rfl⟩
      exact ⟨by simp [e], by simpa [he] using hy⟩
  have hval : ∀ y, ψ' (j y) = ψ y := fun y => congrArg ψ (he y)
  refine ⟨ψ', ψ'.mem_maximalAtlas_of_contMDiffOn ?_ ?_, ?_, fun z hz => ?_, fun x hx => ?_,
    fun x hx => ?_⟩
  · rintro x hx
    obtain ⟨y, hy, rfl⟩ := (hsrc x).1 hx
    have hl := hd y
    refine ContMDiffAt.contMDiffWithinAt ?_
    have h1 : ContMDiffAt (𝓡 3) (𝓡 3) ∞ ψ (hl.localInverse (j y)) := by
      rw [hl.localInverse_left_inv hl.localInverse_mem_target]
      exact (contMDiffOn_of_mem_maximalAtlas hψ).contMDiffAt (ψ.open_source.mem_nhds hy)
    refine (h1.comp (j y) hl.localInverse_contMDiffAt).congr_of_eventuallyEq ?_
    filter_upwards [hl.localInverse.open_source.mem_nhds hl.localInverse_mem_source] with x hx
    conv_lhs => rw [← hl.localInverse_right_inv hx]
    exact hval _
  · refine (hd.contMDiff.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas hψ)).mono ?_
    exact fun z hz => hz.1
  · refine disjoint_left.2 fun x hx hx' => hx' ?_
    obtain ⟨y, -, rfl⟩ := (hsrc x).1 hx
    exact mem_range_self y
  · exact ⟨hball hz, mem_univ _⟩
  · obtain ⟨y, hy, rfl⟩ := (hsrc x).1 hx
    rw [mem_replaceIn_apply hj.injective, mem_replaceIn_apply hj.injective, hval]
    exact hin y hy
  · by_cases hr : x ∈ range j
    · obtain ⟨y, rfl⟩ := hr
      rw [mem_replaceIn_apply hj.injective, mem_replaceIn_apply hj.injective]
      exact hout y fun hy => hx ((hsrc _).2 ⟨y, hy, rfl⟩)
    · rw [mem_replaceIn_of_notMem hr, mem_replaceIn_of_notMem hr]

omit [IsManifold (𝓡 3) ∞ P] in
/-- **Chains of bends upstairs** are chains of bends off the complement of the range. -/
theorem reflTransGen_isBendOff (hj : Topology.IsOpenEmbedding j)
    (hd : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ j)
    (h : Relation.ReflTransGen Bridge.Stable.IsBend (j ⁻¹' S) V) :
    Relation.ReflTransGen (IsBendOff (range j)ᶜ) S (replaceIn j S V) := by
  induction h with
  | refl => rw [replaceIn_preimage]
  | tail _ hs ih => exact ih.tail (isBendOff_replaceIn hj hd hs)

/-- **Moves with compact support upstairs** are moves off the complement of the range. -/
theorem isFlowMovableOff_replaceIn [T2Space M] [CompactSpace M] (hj : Topology.IsOpenEmbedding j)
    (hd : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ j) (hST : S \ range j = T \ range j)
    (h : Sutured.Moves.IsCompactlyMovable U V) :
    IsFlowMovableOff 3 (range j)ᶜ (replaceIn j S U) (replaceIn j T V) := by
  have hT : ∀ W, replaceIn j T W = replaceIn j S W := fun W => by rw [replaceIn, replaceIn, hST]
  rw [hT]
  induction h with
  | refl => exact .refl
  | tail _ hs ih =>
    obtain ⟨φ, Y, K, hY, hφ, hK, hYK, rfl⟩ := hs
    refine ih.tail ?_
    set Z : M → EuclideanSpace ℝ (Fin 3) := Manifold.pushFieldZero (I := 𝓡 3) (J := 𝓡 3) j Y
    have hZ : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, Z x⟩ : TangentBundle (𝓡 3) M) :=
      Manifold.contMDiff_pushFieldZero hd hj.injective hY hK hYK
    obtain ⟨ψ, hψ⟩ := exists_isFlowOf hZ
    have hZK : ∀ x ∉ j '' K, Z x = 0 := fun x hx => by
      by_cases hr : x ∈ range j
      · obtain ⟨y, rfl⟩ := hr
        refine (Manifold.pushFieldZero_apply hj.injective _ y).trans ?_
        rw [hYK y fun hy => hx (mem_image_of_mem j hy)]
        exact map_zero _
      · exact Manifold.pushFieldZero_of_notMem_range _ hr
    have hKc : IsClosed (j '' K) := (hK.image hd.contMDiff.continuous).isClosed
    have hflow : ∀ t y, ψ t (j y) = j (φ t y) := fun t y => by
      refine congrFun (isMIntegralCurve_eq_of_contMDiff (γ' := fun t => j (φ t y)) (t₀ := (0 : ℝ))
        (fun _ => BoundarylessManifold.isInteriorPoint) (hZ.of_le (by simp))
        (hψ.isIntegralCurve (j y)) (fun s => ?_) (by simp [hψ.map_zero, hφ.map_zero])) t
      have h1 := (hd.contMDiff.mdifferentiableAt (by simp) (x := φ s y)).hasMFDerivAt.comp s
        (hφ.isIntegralCurve y s)
      refine h1.congr_mfderiv (ContinuousLinearMap.ext_ring ?_)
      show mfderiv (𝓡 3) (𝓡 3) j (φ s y) ((1 : ℝ) • Y (φ s y)) = (1 : ℝ) • Z (j (φ s y))
      rw [one_smul, one_smul]
      exact (Manifold.pushFieldZero_apply hj.injective _ _).symm
    refine ⟨ψ, Z, hZ, hψ, fun x hx => ?_, ?_⟩
    · exact eventually_of_mem (hKc.isOpen_compl.mem_nhds fun ⟨y, _, e⟩ => hx ⟨y, e⟩) hZK
    · have hfix : ∀ x ∉ range j, ∀ t, ψ t x = x := fun x hx =>
        hψ.eq_self_of_field_eq_zero hZ (hZK x fun ⟨y, _, e⟩ => hx ⟨y, e⟩)
      have hinv : ∀ y, φ 1 (φ (-1) y) = y := fun y => by
        rw [← hφ.map_add, add_neg_cancel, hφ.map_zero]
      ext x
      constructor
      · rintro ⟨x, hx | hx, rfl⟩
        · obtain ⟨y, hy, rfl⟩ := hx
          exact .inl ⟨φ 1 y, mem_image_of_mem _ hy, (hflow 1 y).symm⟩
        · rw [hfix x hx.2]
          exact .inr hx
      · rintro (⟨_, ⟨y, hy, rfl⟩, rfl⟩ | hx)
        · exact ⟨j y, .inl (mem_image_of_mem j hy), hflow 1 y⟩
        · exact ⟨x, .inr hx, hfix x hx.2 1⟩

end FurtherProofs.ContactClass

end
