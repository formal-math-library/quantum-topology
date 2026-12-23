/-
Official `C_k`-equivalence of string links over a punctured plane, read on tangles in a slab.
-/
import Canon.Clasper.PureBraid.Proofs
import Canon.Lemmas.Links2.Proofs.Clasper.CkEquivalence
import Canon.Lemmas.Links2.Proofs.StringLink.SlabTangle
import Canon.Lemmas.Links2.Proofs.StringLink.Surface
import Canon.Lemmas.Manifold.IccCurve
import Canon.Lemmas.Manifold.Orientation.DiffeomorphFamily
import Canon.Other.Proofs.Lemmas.FiniteType.SurfaceStringLink.Halves
import Mathlib.Analysis.Normed.Module.Connected

/-!
# `C_k`-equivalent string links are congruent tangles

The proofs compare tangles in the slab `ℝ² × [0, 1]` by box moves: the pure braid of a tree is
inserted in a box that the tangle crosses in straight slots.  The string links of two tangles lie
in the thickened punctured plane, a part of space.  A `C_k`-move between them puts the braid of a
tree with `k + 1` leaves in a ball; read in space the ball is a box and the move a box move of
weight `2 * k`.

## Main results

* `Published2.Links.SlabCongruence.exists_isInserted`: a braid in a ball is an insertion in a box.
* `Published2.Links.SlabCongruence.isCkEquivalent_spaceLink_iff`: `C_k`-equivalence of the string
  links of two tangles does not depend on the orientation of the surface.
* `Published2.Links.SlabCongruence.isCongruent_of_cEquivalent`: `C_k`-equivalence of string links
  gives congruence of tangles.
-/

noncomputable section

open Set Function Clasper
open scoped Manifold ContDiff

namespace Published2.Links.SlabCongruence

open SlabTangle (surface feet point point_eq_iff stringLink stringLink_arc)
open Canon (IsSlabChart)

variable {n h : ℕ}

/-- The point of space at a point of the thickened punctured plane. -/
def toSpace (q : surface n h × unitInterval) : EuclideanSpace ℝ (Fin 3) := point q.1 q.2

theorem toSpace_injective : Injective (toSpace (n := n) (h := h)) := fun _ _ hq =>
  Prod.ext (point_eq_iff.1 hq).1 (Subtype.ext (point_eq_iff.1 hq).2)

/-- The linear map that puts together a point of the plane and a height. -/
def join : (EuclideanSpace ℝ (Fin 2) × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun a => !₂[a.1 0, a.1 1, a.2]
      map_add' := fun p q => by ext i; fin_cases i <;> simp
      map_smul' := fun r p => by ext i; fin_cases i <;> simp }

theorem join_injective : Injective join := fun a b hab => by
  have h0 := congrFun (congrArg WithLp.ofLp hab) 0
  have h1 := congrFun (congrArg WithLp.ofLp hab) 1
  have h2 := congrFun (congrArg WithLp.ofLp hab) 2
  refine Prod.ext (PiLp.ext fun j => ?_) h2
  fin_cases j
  exacts [h0, h1]

/-- The point of the plane and the height at a point of the thickened punctured plane. -/
theorem contMDiff_parts : ContMDiff ((𝓡 2).prod (𝓡∂ 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2) × ℝ) ∞
    fun q : surface n h × unitInterval => ((q.1 : EuclideanSpace ℝ (Fin 2)), (q.2 : ℝ)) :=
  (contMDiff_subtype_val.comp contMDiff_fst).prodMk_space
    (contMDiff_subtypeVal_Icc.comp contMDiff_snd)

theorem contMDiff_toSpace :
    ContMDiff (Canon.surfaceCylinderModel (𝓡 2)) (𝓡 3) ∞ (toSpace (n := n) (h := h)) :=
  (join.contDiff.contMDiff.comp contMDiff_parts).comp StringLink.changeModel.symm.contMDiff

theorem injective_mfderiv_parts (q : surface n h × unitInterval) :
    Injective (mfderiv ((𝓡 2).prod (𝓡∂ 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2) × ℝ)
      (fun q : surface n h × unitInterval => ((q.1 : EuclideanSpace ℝ (Fin 2)), (q.2 : ℝ))) q) := by
  have h1 : MDifferentiableAt (𝓡 2) (𝓡 2) (Subtype.val : surface n h → EuclideanSpace ℝ (Fin 2))
      q.1 := (contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero
  have h2 : MDifferentiableAt (𝓡∂ 1) 𝓘(ℝ) (Subtype.val : unitInterval → ℝ) q.2 :=
    (contMDiff_subtypeVal_Icc (n := 1)).mdifferentiableAt one_ne_zero
  have h3 := h1.hasMFDerivAt.prodMap h2.hasMFDerivAt
  have h4 : HasMFDerivAt ((𝓡 2).prod (𝓡∂ 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2) × ℝ)
      (fun q : surface n h × unitInterval => ((q.1 : EuclideanSpace ℝ (Fin 2)), (q.2 : ℝ))) q
      ((mfderiv (𝓡 2) (𝓡 2) (Subtype.val : surface n h → EuclideanSpace ℝ (Fin 2)) q.1).prodMap
        (mfderiv (𝓡∂ 1) 𝓘(ℝ) (Subtype.val : unitInterval → ℝ) q.2)) := by
    rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
    exact h3
  rw [h4.mfderiv]
  refine Prod.map_injective.2 ⟨?_, Manifold.injective_mfderiv_subtypeVal_Icc q.2⟩
  rw [Manifold.mfderiv_opens_subtype_val]
  exact injective_id

theorem bijective_mfderiv_toSpace (q : surface n h × unitInterval) :
    Bijective (mfderiv (Canon.surfaceCylinderModel (𝓡 2)) (𝓡 3) toSpace q) := by
  set C := (StringLink.changeModel (I := 𝓡 2) (S := surface n h)).symm
  have h1 : mfderiv (Canon.surfaceCylinderModel (𝓡 2)) (𝓡 3) toSpace q = _ :=
    mfderiv_comp q (f := C) (g := fun q : surface n h × unitInterval => join (q.1, q.2))
      ((join.contDiff.contMDiff.comp contMDiff_parts).mdifferentiableAt (by simp))
      (C.contMDiff.mdifferentiableAt (by simp))
  have h2 := mfderiv_comp (C q) (g := join)
    (join.contDiff.contMDiff.mdifferentiableAt one_ne_zero)
      ((contMDiff_parts (n := n) (h := h)).mdifferentiableAt (by simp))
  have hi : Injective (mfderiv (Canon.surfaceCylinderModel (𝓡 2)) (𝓡 3) (toSpace (n := n) (h := h))
      q) := by
    rw [h1]
    refine Injective.comp (g := mfderiv ((𝓡 2).prod (𝓡∂ 1)) (𝓡 3)
      (fun q : surface n h × unitInterval => join (q.1, q.2)) (C q)) ?_
      (C.mfderivToContinuousLinearEquiv (by simp) q).injective
    have h3 : mfderiv ((𝓡 2).prod (𝓡∂ 1)) (𝓡 3)
      (fun q : surface n h × unitInterval => join (q.1, q.2)) (C q) = _ := h2
    rw [h3, mfderiv_eq_fderiv, join.fderiv]
    exact Injective.comp (g := join) join_injective (injective_mfderiv_parts _)
  exact ⟨hi, LinearMap.surjective_of_injective
    (f := (show EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) from
      mfderiv (Canon.surfaceCylinderModel (𝓡 2)) (𝓡 3) toSpace q).toLinearMap) hi⟩


/-- The orientation of the thickened punctured plane as a part of space. -/
def spaceOrientation (n h : ℕ) : Canon.ManifoldOrientation (Canon.surfaceCylinderModel (𝓡 2))
    (surface n h × unitInterval) :=
  (Canon.standardOrientation 3).comap toSpace (contMDiff_toSpace.of_le (by simp))
    bijective_mfderiv_toSpace

/-- A positive embedding into the thickened punctured plane is one into space. -/
theorem isPositiveEmbedding_toSpace
    {e : EuclideanSpace ℝ (Fin 3) → surface n h × unitInterval}
    (he : ContMDiff (𝓡 3) (Canon.surfaceCylinderModel (𝓡 2)) ∞ e) (hi : Injective e)
    (ho : Canon.IsOrientationPreserving (Canon.standardOrientation 3) (spaceOrientation n h) e) :
    Canon.Skein.IsPositiveEmbedding (Canon.standardOrientation 3) (toSpace ∘ e) :=
  Canon.Skein.isPositiveEmbedding_of_isOrientationPreserving (contMDiff_toSpace.comp he)
    (toSpace_injective.comp hi)
    (((Canon.standardOrientation 3).isOrientationPreserving_comap _ _ _).comp ho
      (contMDiff_toSpace.mdifferentiable (by simp)) (he.mdifferentiable (by simp)))

/-- The link of a tangle in the thickened punctured plane over the model on space. -/
def spaceLink (γ : Canon.SlabTangle n h) :
    CylinderLink (𝓡 2) fun i => (feet n h i : surface n h) :=
  (stringLink γ).mapDiffeomorph StringLink.changeModel fun _ => rfl

theorem toSpace_spaceLink_arc (γ : Canon.SlabTangle n h) (i : Fin n) (t : unitInterval) :
    toSpace ((spaceLink γ).arc i t) = γ.toFun i t :=
  stringLink_arc γ i t


open Canon.BraidWord (strand thinTangle thinBox thinStrand box geometricBraid)
open Canon.SlabTangle (slotBox slot slotLine IsInserted IsSlotArcs Crosses replaceSlots)

/-- The ends of a link isotopic to that of a tangle. -/
theorem arc_fromEnd_eq {γ : Canon.SlabTangle n h}
    {g : Canon.ProperLink (Canon.surfaceCylinderModel (𝓡 2)) (surface n h × unitInterval) 0 n}
    (hg : g.IsIsotopic (spaceLink γ).toProperLink) (i : Fin n) (b : Bool) :
    g.arc i (fromEnd b 0) = ((feet n h i : surface n h), if b then 1 else 0) := by
  rw [Link.arc_end_eq_of_isIsotopic hg i b]
  cases b <;> simp [fromEnd, projIcc_left, projIcc_right, (spaceLink γ).arc_zero,
    (spaceLink γ).arc_one]

/-- **A braid in a ball is an insertion in the tangle.**  If a link has the braid of a pure word in
a ball, where a link isotopic to that of a tangle has straight strands, and agrees with it outside,
it is isotopic to the link of a tangle obtained by inserting the word in a box. -/
theorem exists_isInserted {m : ℕ} {w : Canon.BraidWord m}
    (hw : Canon.BraidGroup.toPerm (Canon.BraidGroup.ofWord w) = 1) {γ : Canon.SlabTangle n h}
    {g g' : Canon.ProperLink (Canon.surfaceCylinderModel (𝓡 2)) (surface n h × unitInterval) 0 n}
    (hg' : g'.IsIsotopic (spaceLink γ).toProperLink)
    (hr : g.ReplacesBraid (spaceOrientation n h) w g') :
    ∃ (e : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (γ' : Canon.SlabTangle n h),
      IsInserted e ∅ (fun p => strand w p '' Icc (-1) 2) γ γ' ∧
        g.IsIsotopic (spaceLink γ').toProperLink := by
  obtain ⟨e, hch, hgX⟩ := hr.exists_isSlabChart hw
  set X := thinTangle w hw with hX
  -- the ambient isotopy to the tangle
  have hP := arc_fromEnd_eq hg'
  obtain ⟨ψ, hψ, hψ0, hψP, harc, -⟩ : ((spaceLink γ).ofProperLink g' hP).Equivalent (spaceLink γ) :=
    .of_isIsotopic (.trans _ _ _ (Link.isIsotopic_toProperLink_ofProperLink _ _ _) hg')
  choose φ hφ0 hφ using harc
  have hor := (Manifold.Orientation.preserves_ofOther_iff _ _ _).1
    ((Manifold.Orientation.ofOther (spaceOrientation n h)).preserves_of_diffeomorph_family ψ hψ hψ0
      1)
  have hei := hch.isPositiveEmbedding.1.injective
  have hes := hch.isPositiveEmbedding.2.1
  -- the box in space
  set F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun x => toSpace (ψ 1 (e x))
    with hF
  have hFpos : Canon.Skein.IsPositiveEmbedding (Canon.standardOrientation 3) F :=
    isPositiveEmbedding_toSpace ((ψ 1).contMDiff.comp hes) ((ψ 1).injective.comp hei)
      (hor.comp hch.isPositiveEmbedding.isOrientationPreserving
        ((ψ 1).contMDiff.mdifferentiable (by simp)) (hes.mdifferentiable (by simp)))
  have hFht : ∀ x, F x 2 ∈ Ioo (0 : ℝ) 1 := fun x =>
    Canon.SurfaceStringLink.height_mem_Ioo (q := ψ 1 (e x))
      (((ψ 1).preimage_interior (by simp)).symm.subset (hch.seesBraidIn.isInteriorPoint x))
  have hthin := Canon.BraidWord.isPositiveEmbedding_thinBox
  have hpos : Canon.Skein.IsPositiveEmbedding (Canon.standardOrientation 3) (F ∘ thinBox) :=
    Canon.Skein.isPositiveEmbedding_of_isOrientationPreserving (hFpos.2.1.comp hthin.2.1)
      (hFpos.1.injective.comp hthin.1.injective)
      (hFpos.isOrientationPreserving.comp hthin.isOrientationPreserving
        (hFpos.2.1.mdifferentiable (by simp)) (hthin.2.1.mdifferentiable (by simp)))
  -- the points of the tangle
  have hγ : ∀ i (t : unitInterval), γ.toFun i t = toSpace (ψ 1 (g'.arc i (φ i t))) := fun i t => by
    rw [← toSpace_spaceLink_arc, hφ]
    rfl
  have hγimg : γ.image = (fun q => toSpace (ψ 1 q)) '' g'.image := by
    refine Subset.antisymm (iUnion_subset fun i => ?_) ?_
    · rintro _ ⟨t, ht, rfl⟩
      exact ⟨_, Canon.BraidWord.arc_mem_image g' i (φ i ⟨t, ht⟩).2, (hγ i ⟨t, ht⟩).symm⟩
    · rintro _ ⟨y, hy | hy, rfl⟩ <;> obtain ⟨i, hy⟩ := mem_iUnion.1 hy
      · exact i.elim0
      · obtain ⟨s, hs, rfl⟩ := hy
        refine mem_iUnion.2 ⟨i, (φ i).symm ⟨s, hs⟩, ((φ i).symm ⟨s, hs⟩).2, ?_⟩
        rw [hγ, (φ i).apply_symm_apply]
  have hslab : thinBox '' slotBox m ⊆ {p | p 2 ∈ Icc (0 : ℝ) 1} := by
    rintro _ ⟨x, ⟨-, -, h1, h2⟩, rfl⟩
    show (x 2 + 4) / 9 ∈ Icc (0 : ℝ) 1
    constructor <;> linarith
  have hc : Crosses (F ∘ thinBox) (∅ : Finset (Fin m)) γ := by
    refine ⟨hpos, fun x _ => hFht _, ?_, ?_⟩
    · simp only [Finset.notMem_empty, iUnion_of_empty, iUnion_empty, image_empty]
      refine eq_empty_of_forall_notMem ?_
      rintro _ ⟨hy, x, -, rfl⟩
      exact SlabTangle.point_notMem_fixedLines _ _ hy
    · have hK : Injective fun q => toSpace (ψ 1 q) := toSpace_injective.comp (ψ 1).injective
      have himg : ∀ A : Set (EuclideanSpace ℝ (Fin 3)), (F ∘ thinBox) '' A =
          (fun q => toSpace (ψ 1 q)) '' (e '' (thinBox '' A)) := fun A => by
        simp only [image_image]
        rfl
      have hnil : (thinTangle ([] : Canon.BraidWord m) (by simp [Canon.BraidGroup.ofWord])).image =
          geometricBraid ([] : Canon.BraidWord m) :=
        iUnion_congr fun p => image_congr fun z _ => Canon.BraidWord.thinStrand_nil 1 p z
      rw [himg, himg, hγimg, ← image_inter hK, ← inter_eq_right.2 (image_mono (f := e) hslab),
        ← inter_assoc, hch.inter_slab, ← image_inter hei, ← hnil,
        Canon.BraidWord.image_thinTangle_inter]
      simp [slot]
  have hA : IsSlotArcs (∅ : Finset (Fin m)) (strand w) :=
    Canon.SlabTangle.isSlotArcs_map_strand
      (Φ := Diffeomorph.refl (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞) (fun _ _ => rfl) hw (by simp)
  have hrep : ∀ y ∈ g'.image, replaceSlots (F ∘ thinBox) (strand w) (toSpace (ψ 1 y)) =
      toSpace (ψ 1 (IsSlabChart.place e X y)) := fun y hy => by
    rcases hch.inside_or_outside hy with ⟨p, z, hz, rfl⟩ | hout
    · rw [hch.place_strand X p hz]
      by_cases hz' : 9 * z - 4 ∈ Icc (-1 : ℝ) 2
      · have h1 : ∀ v : Canon.BraidWord m, thinBox (strand v p (9 * z - 4)) = thinStrand v 1 p z :=
          fun v => by rw [Canon.BraidWord.thinBox_strand]; ring_nf
        have h2 := hc.replaceSlots_slot (strand w) p hz'
        simp only [comp_apply, h1, Canon.BraidWord.thinStrand_nil] at h2
        exact h2
      · have h1 : X.toFun p z = strand ([] : Canon.BraidWord m) p z :=
          Canon.BraidWord.thinStrand_eq_nil w hw p fun h0 => hz' (by
            simp only [Canon.BraidWord.thinHeight, mem_Ioo] at h0
            constructor <;> linarith)
        rw [h1]
        refine Canon.SlabTangle.replaceSlots_of_notMem _ ?_
        rintro ⟨x, hx, hxy⟩
        have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2)
          (hei ((ψ 1).injective (toSpace_injective hxy)))
        simp only [Canon.BraidWord.strand_two] at h2
        refine hz' ?_
        rw [← h2]
        show 9 * ((x 2 + 4) / 9) - 4 ∈ Icc (-1 : ℝ) 2
        convert hx.2.2 using 1
        ring
    · rw [IsSlabChart.place_of_notMem X hout]
      refine Canon.SlabTangle.replaceSlots_of_notMem _ ?_
      rintro ⟨x, hx, hxy⟩
      exact hout ⟨_, hslab (mem_image_of_mem _ hx), (ψ 1).injective (toSpace_injective hxy)⟩
  refine ⟨_, _, hc.isInserted_insertArcs hA, .trans _ _ _ hgX ?_⟩
  -- the ambient isotopy carries the link with the braid to the new tangle
  set G := (spaceLink γ).ofProperLink (hch.linkOf X)
    (Link.arc_end_linkOf (o := Manifold.Orientation.ofOther (spaceOrientation n h))
      (P := fun q : Fin n × Bool => ((feet n h q.1 : surface n h), if q.2 then 1 else 0)) hch hP X)
    with hG
  have key : G.Equivalent (spaceLink (hc.insertArcs hA)) := by
    refine ⟨ψ, hψ, hψ0, hψP, fun i => ⟨φ i, hφ0 i, fun t => toSpace_injective ?_⟩,
      fun j => j.elim0⟩
    rw [toSpace_spaceLink_arc, hc.insertArcs_toFun, hγ]
    exact hrep _ (Canon.BraidWord.arc_mem_image g' i (φ i t).2)
  exact .trans _ _ _ (.symm _ _ (Link.isIsotopic_toProperLink_ofProperLink _ _ _))
    key.isIsotopic_toProperLink

/-- The braid of a tree with `N` nodes, or its inverse, in a ball is a box move. -/
theorem exists_isBoxMove {N : ℕ} {w : Canon.BraidWord (N + 2)}
    (hw : Canon.BraidWord.IsTreeWord N w ∨
      Canon.BraidWord.IsTreeWord N (Canon.BraidWord.invWord w)) {γ : Canon.SlabTangle n h}
    {g g' : Canon.ProperLink (Canon.surfaceCylinderModel (𝓡 2)) (surface n h × unitInterval) 0 n}
    (hg' : g'.IsIsotopic (spaceLink γ).toProperLink)
    (hr : g.ReplacesBraid (spaceOrientation n h) w g') :
    ∃ γ' : Canon.SlabTangle n h,
      γ.IsBoxMove (2 * (N + 1)) γ' ∧ g.IsIsotopic (spaceLink γ').toProperLink := by
  obtain ⟨e, γ', hI, hg⟩ := exists_isInserted (Canon.SlabTangle.toPerm_treeWord hw) hg' hr
  refine ⟨γ', ⟨N, w, ∅, _, e, hw, (Finset.univ_nonempty.ne_empty).symm, ?_,
    ⟨w, Diffeomorph.refl (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞, rfl, fun _ _ => rfl,
      fun p => by simp, by simp⟩, hI⟩, hg⟩
  simp
  omega

/-- A chain of moves along braids of trees, followed from a tangle. -/
theorem exists_isCongruent {k : ℕ} (hk : 1 ≤ k)
    {A B : Canon.ProperLink (Canon.surfaceCylinderModel (𝓡 2)) (surface n h × unitInterval) 0 n}
    (hAB : A.IsCkEquivalent (spaceOrientation n h) k B) :
    (∀ γ : Canon.SlabTangle n h, A.IsIsotopic (spaceLink γ).toProperLink →
      ∃ γ' : Canon.SlabTangle n h, γ.IsCongruent (2 * k) γ' ∧
        B.IsIsotopic (spaceLink γ').toProperLink) ∧
    ∀ γ : Canon.SlabTangle n h, B.IsIsotopic (spaceLink γ).toProperLink →
      ∃ γ' : Canon.SlabTangle n h, γ.IsCongruent (2 * k) γ' ∧
        A.IsIsotopic (spaceLink γ').toProperLink := by
  obtain ⟨N, rfl⟩ := Nat.exists_eq_add_of_le' hk
  induction hAB with
  | refl A => exact ⟨fun γ hγ => ⟨γ, .refl _, hγ⟩, fun γ hγ => ⟨γ, .refl _, hγ⟩⟩
  | symm A B _ ih => exact ih.symm
  | trans A B C _ _ ih ih' =>
    refine ⟨fun γ hγ => ?_, fun γ hγ => ?_⟩
    · obtain ⟨δ, h1, hδ⟩ := ih.1 γ hγ
      obtain ⟨ε, h2, hε⟩ := ih'.1 δ hδ
      exact ⟨ε, .trans _ _ _ h1 h2, hε⟩
    · obtain ⟨δ, h1, hδ⟩ := ih'.2 γ hγ
      obtain ⟨ε, h2, hε⟩ := ih.2 δ hδ
      exact ⟨ε, .trans _ _ _ h1 h2, hε⟩
  | rel A B hAB =>
    rcases hAB with ⟨g, g', hA, hB, w, hw, hr⟩ | hAB
    swap
    · exact ⟨fun γ hγ => ⟨γ, .refl _, .trans _ _ _ (.symm _ _ hAB) hγ⟩,
        fun γ hγ => ⟨γ, .refl _, .trans _ _ _ hAB hγ⟩⟩
    -- a replacement is followed in both directions
    have key : ∀ {f f' : Canon.ProperLink (Canon.surfaceCylinderModel (𝓡 2))
        (surface n h × unitInterval) 0 n}, f.ReplacesBraid (spaceOrientation n h) w f' →
        (∀ γ : Canon.SlabTangle n h, f'.IsIsotopic (spaceLink γ).toProperLink →
          ∃ γ' : Canon.SlabTangle n h, γ.IsCongruent (2 * (N + 1)) γ' ∧
            f.IsIsotopic (spaceLink γ').toProperLink) ∧
        ∀ γ : Canon.SlabTangle n h, f.IsIsotopic (spaceLink γ).toProperLink →
          ∃ γ' : Canon.SlabTangle n h, γ.IsCongruent (2 * (N + 1)) γ' ∧
            f'.IsIsotopic (spaceLink γ').toProperLink := fun {f f'} hf => by
      refine ⟨fun γ hγ => ?_, fun γ hγ => ?_⟩
      · obtain ⟨γ', hm, hγ'⟩ := exists_isBoxMove (.inl hw) hγ hf
        exact ⟨γ', .rel _ _ (.inl hm), hγ'⟩
      · obtain ⟨e, e', h1, h2, hf'⟩ := Canon.BraidWord.exists_replacesBraid_invWord hw.isPure hf
        obtain ⟨γ', hm, hγ'⟩ := exists_isBoxMove
          (.inr (by simpa [Canon.BraidWord.invWord, Function.comp_def] using hw))
          (.trans _ _ _ h2 hγ) hf'
        exact ⟨γ', .rel _ _ (.inl hm), .trans _ _ _ h1 hγ'⟩
    have hend : ∀ {a b c d : Canon.ProperLink (Canon.surfaceCylinderModel (𝓡 2))
        (surface n h × unitInterval) 0 n}, a.IsIsotopic b → c.IsIsotopic d →
        (∀ γ : Canon.SlabTangle n h, b.IsIsotopic (spaceLink γ).toProperLink →
          ∃ γ' : Canon.SlabTangle n h, γ.IsCongruent (2 * (N + 1)) γ' ∧
            c.IsIsotopic (spaceLink γ').toProperLink) →
        ∀ γ : Canon.SlabTangle n h, a.IsIsotopic (spaceLink γ).toProperLink →
          ∃ γ' : Canon.SlabTangle n h, γ.IsCongruent (2 * (N + 1)) γ' ∧
            d.IsIsotopic (spaceLink γ').toProperLink := fun hab hcd hbc γ hγ => by
      obtain ⟨γ', hm, hγ'⟩ := hbc γ (.trans _ _ _ (.symm _ _ hab) hγ)
      exact ⟨γ', hm, .trans _ _ _ (.symm _ _ hcd) hγ'⟩
    rcases hr with hr | hr
    · exact ⟨hend hA hB (key hr).2, hend (.symm _ _ hB) (.symm _ _ hA) (key hr).1⟩
    · exact ⟨hend hA hB (key hr).1, hend (.symm _ _ hB) (.symm _ _ hA) (key hr).2⟩

/-- The plane without finitely many points is connected. -/
instance : ConnectedSpace (surface n h) := by
  refine isConnected_iff_connectedSpace.1 ?_
  have h1 : ((surface n h : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 2))) :
      Set (EuclideanSpace ℝ (Fin 2))) =
      (range fun j : Fin h => (!₂[((n + j : ℕ) : ℝ) + 1, 0] : EuclideanSpace ℝ (Fin 2)))ᶜ := by
    ext p
    simp [surface, eq_comm]
  rw [h1]
  refine (finite_range _).countable.isConnected_compl_of_one_lt_rank ?_
  rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
  norm_num

/-- `C_k`-equivalence of the string links of two tangles does not depend on the orientation of the
surface, and agrees with the relation of the proofs. -/
theorem isCkEquivalent_spaceLink_iff (o : Manifold.Orientation (𝓡 2) (surface n h)) {k : ℕ}
    (hk : 1 ≤ k) (γ γ' : Canon.SlabTangle n h) :
    (spaceLink γ).toProperLink.IsCkEquivalent (spaceOrientation n h) k
        (spaceLink γ').toProperLink ↔
      (stringLink γ).CEquivalent (o.prod (Manifold.Orientation.icc 0 1)) k (stringLink γ') := by
  set o₁ := o.prod (Manifold.Orientation.icc 0 1)
  set Φ := StringLink.changeModel (I := 𝓡 2) (S := surface n h)
  let o₂ : Manifold.Orientation (Canon.surfaceCylinderModel (𝓡 2)) (surface n h × unitInterval) :=
    Manifold.Orientation.ofOther (o₁.toOther.comap Φ.symm (Φ.symm.contMDiff.of_le (by simp))
      fun q => (Φ.symm.mfderivToContinuousLinearEquiv (by simp) q).bijective)
  have hor' : o₂.Preserves o₁ Φ.symm := (o₂.preserves_toOther_iff o₁ Φ.symm).1
    (o₁.toOther.isOrientationPreserving_comap Φ.symm (Φ.symm.contMDiff.of_le (by simp))
      fun q => (Φ.symm.mfderivToContinuousLinearEquiv (by simp) q).bijective)
  have hor : o₁.Preserves o₂ Φ := hor'.diffeomorph_symm
  have T : ∀ o' : Manifold.Orientation (Canon.surfaceCylinderModel (𝓡 2))
      (surface n h × unitInterval), (spaceLink γ).CEquivalent o' k (spaceLink γ') ↔
        (spaceLink γ).PEquivalentUpToIsotopy k (spaceLink γ') := fun o' =>
    Link.cEquivalent_iff_pEquivalent_proved
      ⟨o', finrank_euclideanSpace_fin, inferInstance, inferInstance⟩ _ _ hk
  have h1 := CkEquivalence.isCkEquivalent_toProperLink_iff
    (o := Manifold.Orientation.ofOther (spaceOrientation n h)) hk (γ := spaceLink γ)
    (γ' := spaceLink γ')
  rw [Manifold.Orientation.toOther_ofOther] at h1
  rw [h1, T, ← T o₂]
  exact Link.cEquivalent_mapDiffeomorph_iff Φ (fun _ => rfl) hor hor'

/-- **`C_k`-equivalent string links are congruent tangles.**  Two tangles in the slab whose string
links are `C_k`-equivalent are congruent modulo box moves of weight `2 * k`, for every number of
fixed lines and every `k ≥ 1`. -/
theorem isCongruent_of_cEquivalent (o : Manifold.Orientation (𝓡 2) (surface n h)) {k : ℕ}
    (hk : 1 ≤ k) {γ γ' : Canon.SlabTangle n h}
    (hγ : (stringLink γ).CEquivalent (o.prod (Manifold.Orientation.icc 0 1)) k (stringLink γ')) :
    γ.IsCongruent (2 * k) γ' := by
  obtain ⟨δ, h1, h2⟩ := (exists_isCongruent hk
    ((isCkEquivalent_spaceLink_iff o hk γ γ').2 hγ)).1 γ (.refl _)
  refine .trans _ _ _ h1 (.symm _ _ (Canon.SlabTangle.IsIsotopic.isCongruent
    (SlabTangle.isIsotopic_iff.2 ?_) _))
  exact (StringLink.equivalent_iff_isIsotopic (fun i => (feet n h i).2) _ _).2 h2

end Published2.Links.SlabCongruence
