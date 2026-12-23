/-
The frame of a part of a piece with torus ends is continued.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Pieces.PartFrame
import Canon.Lemmas.FurtherProofs.PropertyP.Pieces.UnitExtension

/-!
# The frame of a part continued

A part `φ : V → Z` of a piece with torus ends has a frame of the same spin structure.  Then `Z` has
a frame which is that of `V` on a given closed subset, and which far out on the torus ends is the
old one, up to rotations that do not depend on the time.

## Main results

* `FurtherProofs.PropertyP.Piece.IsPart.exists_turn`
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Filter

noncomputable section

namespace FurtherProofs.PropertyP.Piece.IsPart

variable {G : Type} [Group G] [Finite G] {q : G → ℍ[ℝ]} {V Z : Piece G q} {φ : V → Z}

/-- **The frame of a part continues**: the change `T` of the frame by the embedding `φ` is undone
where the function `χ` is one.  Outside the closed set `C` one gets to the torus ends. -/
theorem exists_turn (hφ : IsPart φ) (T : SpinTurn V) {κ : Type*} [Finite κ] {τ : Z → ℝ}
    {Φ : κ → TorusEnd Z.frame G} (h : IsTorusTime τ Φ) {C K : Set V} (hC : IsClosed (φ '' C))
    (hCG : ∀ (g : G), ∀ x ∈ C, g • x ∈ C) (hCτ : BddAbove (τ '' (φ '' C))) (hK : IsCompact K)
    (hKG : ∀ (g : G), ∀ x ∈ K, g • x ∈ K) (hKC : K ⊆ C) (hCK : IsOpen (C \ K))
    (hCj : ∀ x ∉ φ '' C, ∀ t, ∃ y, t < τ y ∧ JoinedIn (φ '' K)ᶜ x y) {χ : V → ℝ}
    (hχ : ContMDiff (𝓡 4) 𝓘(ℝ) ∞ χ) (hχG : ∀ (g : G) x, χ (g • x) = χ x)
    (hχC : ∀ x ∉ C, χ x = 0) :
    ∃ (S : SpinTurn Z) (r : ℝ), (∀ x, χ x = 1 → S.matrix (φ x) = (T.matrix x)⁻¹ ∧
        S.left (φ x) = star (T.left x)) ∧ (∀ x, r < τ x → ∀ t, S.path (t, x) = 1) ∧
      ∀ k t t' y, r < t → r < t' →
        S.left ((Φ k).toFun (t, y)) = S.left ((Φ k).toFun (t', y)) ∧
        S.right ((Φ k).toFun (t, y)) = S.right ((Φ k).toFun (t', y)) := by
  have hφG : ∀ {D : Set V}, (∀ (g : G), ∀ x ∈ D, g • x ∈ D) → ∀ (g : G), ∀ x ∈ φ '' D,
      g • x ∈ φ '' D := by
    rintro D hD g _ ⟨x, hx, rfl⟩
    exact ⟨g • x, hD g x hx, hφ.map_smul g x⟩
  let U : SpinTurn V := T.symm (g := (_root_.id : V → V)) contMDiff_id fun _ _ => rfl
  have key : ∀ {u : V → ℍ[ℝ]}, ContMDiff (𝓡 4) 𝓘(ℝ, ℍ[ℝ]) ∞ u → (∀ x, ‖u x‖ = 1) →
      (∀ (g : G) x, u (g • x) = u x) → ∃ (w : Z → ℍ[ℝ]) (r : ℝ), ContMDiff (𝓡 4) 𝓘(ℝ, ℍ[ℝ]) ∞ w ∧
        (∀ x, ‖w x‖ = 1) ∧ (∀ (g : G) x, w (g • x) = w x) ∧ (∀ x ∈ C, w (φ x) = u x) ∧
        ∀ k t t' y, r < t → r < t' → w ((Φ k).toFun (t, y)) = w ((Φ k).toFun (t', y)) :=
    fun {u} hu hu1 huG => by
      have h1 : ∀ x, Function.extend φ u 1 (φ x) = u x := hφ.injective.extend_apply u 1
      obtain ⟨w, r, hw, hw1, hwG, hwC, hwt⟩ := h.exists_unit_extension Z.isLocalFrameOn Z.isTwist
        (by simp) (hK.image hφ.contMDiff.continuous) (hφG hKG) hC (image_mono hKC) (by
          rw [← image_sdiff hφ.injective]
          exact hφ.isOpenEmbedding.isOpenMap _ hCK) (hφG hCG) hCτ hCj
        hφ.isOpenEmbedding.isOpen_range (image_subset_range φ C) (by
          rintro g _ ⟨x, rfl⟩
          exact ⟨g • x, hφ.map_smul g x⟩) (u := Function.extend φ u 1) (by
          rintro _ ⟨x, rfl⟩
          refine ((hφ.isLocalDiffeomorph x).contMDiffAt_comp_iff.1 ?_).contMDiffWithinAt
          exact (hu x).congr_of_eventuallyEq (.of_forall h1)) (by
          rintro _ ⟨x, rfl⟩
          rw [h1, hu1]) (by
          rintro g _ ⟨x, rfl⟩
          rw [← hφ.map_smul, h1, h1, huG])
      exact ⟨w, r, hw, hw1, hwG, fun x hx => (hwC.self_of_nhdsSet _ (mem_image_of_mem φ hx)).trans
        (h1 x), hwt⟩
  obtain ⟨w, r, hw, hw1, hwG, hwC, hwt⟩ := key U.contMDiff_left U.norm_left U.left_smul
  obtain ⟨w', r', hw', hw1', hwG', hwC', hwt'⟩ := key U.contMDiff_right U.norm_right U.right_smul
  obtain ⟨p, hp, hdet, hpG, hpφ, hp1⟩ := hφ.exists_path U hχ hχG hC hχC
  obtain ⟨b, hb⟩ := hCτ
  refine ⟨{
    left := w
    right := w'
    path := p
    contMDiff_left := hw
    contMDiff_right := hw'
    contMDiff_path := hp
    norm_left := hw1
    norm_right := hw1'
    det_ne_zero := fun p => (hdet p).ne'
    left_smul := hwG
    right_smul := hwG'
    path_smul := hpG
    path_zero := fun x => by
      by_cases h1 : x ∈ φ '' C
      · obtain ⟨y, -, rfl⟩ := h1
        rw [hpφ, zero_mul, U.path_zero]
      · exact hp1 0 x h1 }, max b (max r r'), fun x hx => ?_, fun x hx t => hp1 t x fun h1 =>
        (hb (mem_image_of_mem τ h1)).not_gt ((le_max_left _ _).trans_lt hx),
    fun k t t' y ht ht' => ?_⟩
  · have h1 : x ∈ C := by
      by_contra h1
      exact zero_ne_one ((hχC x h1).symm.trans hx)
    refine ⟨?_, hwC x h1⟩
    show p (1, φ x) * pairTurn (w (φ x)) (w' (φ x)) = _
    rw [hpφ, hx, one_mul, hwC x h1, hwC' x h1]
    exact T.matrix_symm contMDiff_id (fun _ _ => rfl) x
  · simp only [max_lt_iff] at ht ht'
    exact ⟨hwt k t t' y ht.2.1 ht'.2.1, hwt' k t t' y ht.2.2 ht'.2.2⟩

end FurtherProofs.PropertyP.Piece.IsPart
