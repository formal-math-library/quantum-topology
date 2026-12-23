/-
Open subsets of pieces, and functions on unions of pieces.
-/
import Canon.Lemmas.Manifold.FrameIdentification.OpenPiece
import Canon.Lemmas.Manifold.LocalHomeomorph
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.Basic
import Canon.Lemmas.FurtherProofs.PropertyP.Pieces.Piece

/-!
# Parts of pieces

An open subset of a piece which the group preserves is a piece.  Embeddings of such subsets and
identifications of framed manifolds are two ways to say the same.

## Main definitions

* `FurtherProofs.PropertyP.Piece.restrict`: open subsets.

## Main results

* `FurtherProofs.PropertyP.Piece.exists_identification_of_restrict`,
  `FurtherProofs.PropertyP.Piece.isEmbedding_of_identification`: embeddings and identifications.
* `FurtherProofs.PropertyP.Piece.exists_function`: functions on unions.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Filter TopologicalSpace

noncomputable section

namespace FurtherProofs.PropertyP

namespace Piece

variable {G : Type} [Group G] {q : G → ℍ[ℝ]}

/-- An open subset of a piece which the group preserves. -/
def restrict (X : Piece G q) (U : Opens X) (hU : ∀ (g : G), ∀ x ∈ U, g • x ∈ U) : Piece G q :=
  have hs : SigmaCompactSpace U := by
    have := Manifold.locallyCompact_of_finiteDimensional (M := X) (𝓡 4)
    have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 4)) X
    have : LocallyCompactSpace U := U.isOpen.locallyCompactSpace
    infer_instance
  let act : MulAction G U :=
    { smul := fun g x => ⟨g • (x : X), hU g x x.2⟩
      one_smul := fun x => Subtype.ext (one_smul G (x : X))
      mul_smul := fun g h x => Subtype.ext (mul_smul g h (x : X)) }
  have hsmul : ∀ g : G, ContMDiff (𝓡 4) (𝓡 4) ∞ fun x : U => g • x := fun g =>
    (ContMDiff.subtypeVal_comp_iff U _).1 ((X.isTwist.contMDiff_smul g).comp contMDiff_subtype_val)
  { carrier := U
    sigmaCompactSpace := hs
    mulAction := act
    frame := fun i x => X.frame i x
    isLocalFrameOn := by
      have h := isLocalFrameOn_opens (S := U) X.isLocalFrameOn (a := fun _ _ => 1)
        (fun _ => contMDiff_const) fun _ _ => one_ne_zero
      simpa only [one_smul] using h
    isTwist :=
      { contMDiff_smul := hsmul
        eq_one_of_smul_eq := fun g x h => X.isTwist.eq_one_of_smul_eq g x (congrArg Subtype.val h)
        mfderiv_smul := fun g i x => by
          have h1 := mfderiv_comp_apply x (I := 𝓡 4) (I' := 𝓡 4) (I'' := 𝓡 4)
            (g := (Subtype.val : U → X)) (f := fun x : U => g • x)
            (contMDiff_subtype_val.mdifferentiableAt (n := ∞) (by simp))
            ((hsmul g).mdifferentiableAt (by simp)) (X.frame i x)
          have h2 := mfderiv_comp_apply x (I := 𝓡 4) (I' := 𝓡 4) (I'' := 𝓡 4)
            (g := fun x : X => g • x) (f := (Subtype.val : U → X))
            ((X.isTwist.contMDiff_smul g).mdifferentiableAt (by simp))
            (contMDiff_subtype_val.mdifferentiableAt (n := ∞) (by simp)) (X.frame i x)
          rw [mfderiv_opens_subtype_val] at h1 h2
          exact (h1.symm.trans h2).trans (X.isTwist.mfderiv_smul g i x)
        norm_eq_one := X.isTwist.norm_eq_one
        mul := X.isTwist.mul } }

variable {X Y L R : Piece G q}

theorem isEmbedding_val (U : Opens X) (hU : ∀ (g : G), ∀ x ∈ U, g • x ∈ U) :
    IsEmbedding (X := X.restrict U hU) (Y := X) (Subtype.val : U → X) where
  injective := Subtype.val_injective
  contMDiff := contMDiff_subtype_val
  map_smul _ _ := rfl
  mfderiv_frame i x := by
    have h := congrArg (fun A => A (X.frame i (Subtype.val (p := (· ∈ U)) x)))
      (mfderiv_opens_subtype_val (I := 𝓡 4) (U := U) x)
    exact h

/-- An embedding into an open subset. -/
theorem isEmbedding_codRestrict {f : X → Y} (hf : IsEmbedding f) (U : Opens Y)
    (hU : ∀ (g : G), ∀ x ∈ U, g • x ∈ U) (hfU : ∀ x, f x ∈ U) :
    IsEmbedding (X := X) (Y := Y.restrict U hU) (fun x => (⟨f x, hfU x⟩ : U)) where
  injective x y h := hf.injective (congrArg Subtype.val h)
  contMDiff := (ContMDiff.subtypeVal_comp_iff U _).1 hf.contMDiff
  map_smul g x := Subtype.ext (hf.map_smul g x)
  mfderiv_frame i x := by
    have h1 := mfderiv_comp_apply x (I := 𝓡 4) (I' := 𝓡 4) (I'' := 𝓡 4)
      (g := (Subtype.val : U → Y)) (f := fun x => (⟨f x, hfU x⟩ : U))
      (contMDiff_subtype_val.mdifferentiableAt (n := ∞) (by simp))
      (((ContMDiff.subtypeVal_comp_iff U _).1 hf.contMDiff).mdifferentiableAt (n := ∞) (by simp))
      (X.frame i x)
    rw [mfderiv_opens_subtype_val] at h1
    exact h1.symm.trans (hf.mfderiv_frame i x)

/-- An embedding as an identification. -/
theorem IsEmbedding.exists_identification [Nonempty X] {f : X → Y} (hf : IsEmbedding f) :
    ∃ j : OpenPartialHomeomorph X Y, ⇑j = f ∧ j.source = univ ∧ j.target = range f ∧
      IsFrameIdentification X.frame Y.frame j := by
  refine ⟨hf.isOpenEmbedding.toOpenPartialHomeomorph f, rfl, rfl, by simp, ?_, ?_, fun x _ i =>
    hf.mfderiv_frame i x⟩
  · exact hf.contMDiff.contMDiffOn
  · rintro _ ⟨x, -, rfl⟩
    refine ((hf.isLocalDiffeomorph x).contMDiffAt_comp_iff.1 ?_).contMDiffWithinAt
    exact contMDiffAt_id.congr_of_eventuallyEq (Eventually.of_forall fun x =>
      (hf.isOpenEmbedding.toOpenPartialHomeomorph f).left_inv (mem_univ x))

/-- **Functions on a union.** -/
theorem exists_function {Q F H : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace H] {J : ModelWithCorners ℝ F H} [TopologicalSpace Q] [ChartedSpace H Q]
    {l : L → X} {r : R → X} (hl : Function.Injective l) (hl' : IsLocalDiffeomorph (𝓡 4) (𝓡 4) ∞ l)
    (hr : Function.Injective r) (hr' : IsLocalDiffeomorph (𝓡 4) (𝓡 4) ∞ r)
    (hX : ∀ z, z ∈ range l ∨ z ∈ range r) {f : L → Q} {g : R → Q}
    (hfg : ∀ x y, l x = r y → f x = g y) (hf : ContMDiff (𝓡 4) J ∞ f) (hg : ContMDiff (𝓡 4) J ∞ g) :
    ∃ h : X → Q, (∀ x, h (l x) = f x) ∧ (∀ y, h (r y) = g y) ∧ ContMDiff (𝓡 4) J ∞ h := by
  classical
  have h0 : ∀ z, ∃ w, (∀ x, l x = z → f x = w) ∧ ∀ y, r y = z → g y = w := fun z => by
    rcases hX z with ⟨x, rfl⟩ | ⟨y, rfl⟩
    · exact ⟨f x, fun x' h => by rw [hl h], fun y h => (hfg x y h.symm).symm⟩
    · exact ⟨g y, fun x h => hfg x y h, fun y' h => by rw [hr h]⟩
  choose h h1 h2 using h0
  have h3 : ∀ x, h (l x) = f x := fun x => (h1 _ x rfl).symm
  have h4 : ∀ y, h (r y) = g y := fun y => (h2 _ y rfl).symm
  refine ⟨h, h3, h4, fun z => ?_⟩
  rcases hX z with ⟨x, rfl⟩ | ⟨y, rfl⟩
  · exact (hl' x).contMDiffAt_comp_iff.1
      ((hf x).congr_of_eventuallyEq (Eventually.of_forall h3))
  · exact (hr' y).contMDiffAt_comp_iff.1
      ((hg y).congr_of_eventuallyEq (Eventually.of_forall h4))

/-- An embedding of an open subset as an identification. -/
theorem exists_identification_of_restrict {U : Opens L} {hU : ∀ (g : G), ∀ x ∈ U, g • x ∈ U}
    [Nonempty U] {l : L.restrict U hU → X} (hl : IsEmbedding l) :
    ∃ i : OpenPartialHomeomorph L X, i.source = U ∧ i.target = range l ∧
      IsFrameIdentification L.frame X.frame i ∧ ∀ x : U, i x = l x := by
  have : Nonempty (L.restrict U hU) := inferInstanceAs (Nonempty U)
  obtain ⟨a, ha, ha1, ha2, ha3⟩ := (isEmbedding_val U hU).exists_identification
  obtain ⟨b, hb, hb1, hb2, hb3⟩ := hl.exists_identification
  have h1 : a.target = U := by
    rw [ha2]
    exact Subtype.range_coe
  refine ⟨a.symm.trans b, ?_, ?_, ha3.symm.trans hb3, fun x => ?_⟩
  · rw [OpenPartialHomeomorph.trans_source, hb1, preimage_univ, inter_univ]
    exact h1
  · rw [OpenPartialHomeomorph.trans_target, hb2]
    simp [ha1]
  · have h2 : a.symm (x : L) = x := by
      have h3 := a.left_inv (x := (x : L.restrict U hU)) (by rw [ha1]; trivial)
      rwa [ha] at h3
    show b (a.symm (x : L)) = l x
    rw [h2, hb]

/-- An identification as an embedding of an open subset. -/
theorem isEmbedding_of_identification {σ₀ : OpenPartialHomeomorph L R}
    (hσ : IsFrameIdentification L.frame R.frame σ₀) {W : Opens L}
    {hW : ∀ (g : G), ∀ x ∈ W, g • x ∈ W} (hWs : ∀ x ∈ W, x ∈ σ₀.source)
    (hsmul : ∀ (g : G), ∀ x ∈ W, σ₀ (g • x) = g • σ₀ x) :
    IsEmbedding (X := L.restrict W hW) (Y := R) fun x : W => σ₀ x := by
  have hv := isEmbedding_val W hW
  have h1 : ∀ x : L.restrict W hW, ContMDiffAt (𝓡 4) (𝓡 4) ∞ σ₀ (Subtype.val (p := (· ∈ W)) x) :=
    fun x => hσ.contMDiffOn.contMDiffAt (σ₀.open_source.mem_nhds
      (hWs _ (Subtype.prop (p := (· ∈ W)) x)))
  refine ⟨fun x y h => hv.injective (σ₀.injOn (hWs _ x.2) (hWs _ y.2) h),
    fun x => (h1 x).comp x (hv.contMDiff x), fun g x => hsmul g x.1 x.2, fun i x => ?_⟩
  have h2 := mfderiv_comp_apply x ((h1 x).mdifferentiableAt (by simp))
    ((hv.contMDiff x).mdifferentiableAt (by simp)) ((L.restrict W hW).frame i x)
  rw [hv.mfderiv_frame] at h2
  exact h2.trans (hσ.mfderiv_eq _ (hWs _ x.2) i)

end Piece

end FurtherProofs.PropertyP
