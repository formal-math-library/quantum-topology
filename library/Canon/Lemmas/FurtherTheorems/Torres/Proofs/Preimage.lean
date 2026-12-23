/-
A link off the new solid tori of a surgery comes from a link off the surgery link.
-/
import Canon.Lemmas.DehnSurgery.PairPresentation
import Canon.Lemmas.GukovManolescu.TorusPlumbing.SurgeryMoves
import Canon.Lemmas.Kirby.TubeTrace
import Canon.Lemmas.Knot.LinkFilling
import Canon.Lemmas.Knot.TubeSnoc
import Canon.Lemmas.Manifold3.SurgeryMapPreimage
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.Marked.ChartSurgery

/-!
# The preimage of a link under a surgery map

A surgery map along the link `K` with coefficients `0 / 1` is a diffeomorphism of the complement
of `K` onto an open subset of the new manifold.  So a link in this subset is the image of a link,
which forms one link with `K`; after cutting the tubes down to thin ones they form one tube.

## Main results

* `FurtherTheorems.Torres.exists_joint_tube`: the joint link with its tube.
-/

open Set
open scoped Manifold ContDiff
open Knot

noncomputable section

namespace FurtherTheorems.Torres

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {oY : Manifold.Orientation (𝓡 3) Y} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {oM : Manifold.Orientation (𝓡 3) M} {k m : ℕ} {K : Link (𝓡 3) Y k} {T₀ : Tube K}
  {L : Link (𝓡 3) M m} {T : Tube L} {g : Y → M}

/-- **The joint link.**  A link in the image of the complement of the surgery link is the image of
a link which forms a link with the surgery link, with one tube, made of thin parts of the tubes. -/
theorem exists_joint_tube (hg : Manifold3.IsSurgeryMap oY T₀ (fun _ => 0) (fun _ => 1) oM g)
    (hT : T.PreservesOrientation oM) (hL : ∀ i t, ∃ y ∈ K.complement, g y = L i t) :
    ∃ (J : Link (𝓡 3) Y (k + m)) (A : Tube J) (R : Fin k → ℝ) (ρ : Fin m → ℝ),
      A.PreservesOrientation oY ∧ (∀ i, 0 < R i) ∧ (∀ i, 0 < ρ i) ∧
      (∀ i x, A (Fin.castAdd m i) x =
        T₀ i (x.1, OpenPartialHomeomorph.univBall (0 : ℂ) (R i) x.2)) ∧
      ∀ i x, A (Fin.natAdd k i) x ∈ K.complement ∧ g (A (Fin.natAdd k i) x) =
        T i (x.1, OpenPartialHomeomorph.univBall (0 : ℂ) (ρ i) x.2) := by
  classical
  have hTo := hg.2.1
  obtain ⟨-, -, -, -, -, he, -⟩ := id hg
  have hball : ∀ (r : ℝ) (_ : 0 < r) (w : ℂ),
      ‖OpenPartialHomeomorph.univBall (0 : ℂ) r w‖ ≤ r := fun r hr w =>
    (mem_ball_zero_iff.1 (ThinTube.univBall_mem_ball hr w)).le
  -- thin tubes of the link in the image of the complement, and their preimages
  choose ρ hρ hρV using fun i => T.exists_pos_forall_mem_of_isOpen i he.isOpen_range fun t =>
    let ⟨y, hy, h⟩ := hL i t; ⟨⟨y, hy⟩, h⟩
  obtain ⟨T', hT', hT'e⟩ := T.exists_univBall hT hρ
  choose K' U hU hgU using fun i => hg.exists_tube_preimage (T'.componentTube i)
    (fun _ => hT' i) fun x => by
      obtain ⟨y, hy⟩ := hρV i x.1 _ (hball _ (hρ i) x.2)
      exact ⟨y, y.2, hy.trans (hT'e i x).symm⟩
  have hgU' : ∀ i x, g (U i 0 x) = T' i x := fun i x => (hgU i x).2
  -- thin tubes of the surgery link off them
  set Z : Set M := ⋃ i, T i '' (univ ×ˢ Metric.closedBall (0 : ℂ) (ρ i)) with hZdef
  have hZ : Z ⊆ range (fun y : K.complement => g y) := by
    refine iUnion_subset fun i => ?_
    rintro _ ⟨⟨t, w⟩, ⟨-, hw⟩, rfl⟩
    exact hρV i t w (mem_closedBall_zero_iff.1 hw)
  set Z' : Set Y := Subtype.val '' ((fun y : K.complement => g y) ⁻¹' Z) with hZ'def
  have hZ' : IsClosed Z' := by
    refine ((he.isInducing.isCompact_iff.2 ?_).image continuous_subtype_val).isClosed
    rw [image_preimage_eq_of_subset hZ]
    exact isCompact_iUnion fun i => T.isCompact_image_closedBall i (ρ i)
  choose R hR hRZ using fun i => T₀.exists_pos_forall_mem_of_isOpen i hZ'.isOpen_compl
    fun t => by
      rintro ⟨y, -, hy⟩
      exact (Link.mem_complement K (y : Y)).1 y.2 i t hy.symm
  obtain ⟨T₀', hT₀', hT₀'e⟩ := T₀.exists_univBall hTo hR
  have hdisj : ∀ i j x y, T₀' i x ≠ U j 0 y := fun i j x y e => by
    refine hRZ i x.1 _ (hball _ (hR i) x.2) ?_
    rw [← hT₀'e, e]
    refine ⟨⟨_, (hgU j y).1⟩, ?_, rfl⟩
    show g _ ∈ Z
    rw [hgU', hT'e]
    exact mem_iUnion.2 ⟨j, _, ⟨mem_univ _, mem_closedBall_zero_iff.2 (hball _ (hρ j) y.2)⟩, rfl⟩
  -- the joint tube
  let f : Fin (k + m) → ℝ × ℂ → Y := Fin.addCases (fun i => T₀' i) fun i => U i 0
  have hf₁ : ∀ i, f (Fin.castAdd m i) = T₀' i := fun i => Fin.addCases_left i
  have hf₂ : ∀ i, f (Fin.natAdd k i) = U i 0 := fun i => Fin.addCases_right i
  obtain ⟨J, A, hAo, hA, -⟩ := FieldTheoryResults.Orbifold.exists_tube_of_maps (o := oY) f
    (fun i => by
      refine Fin.addCases (fun i => ?_) (fun i => ?_) i
      · rw [hf₁]; exact T₀'.contMDiff_self i
      · rw [hf₂]; exact (U i).contMDiff_self 0)
    (fun i => by
      refine Fin.addCases (fun i => ?_) (fun i => ?_) i
      · rw [hf₁]; exact hT₀' i
      · rw [hf₂]; exact hU i 0)
    (fun i => by
      refine Fin.addCases (fun i => ?_) (fun i => ?_) i
      · rw [hf₁]; exact T₀'.periodic i
      · rw [hf₂]; exact (U i).periodic 0)
    (fun i j => by
      refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;>
        refine Fin.addCases (fun j => ?_) (fun j => ?_) j <;>
        simp only [hf₁, hf₂] <;> intro s t w w' e
      · obtain ⟨rfl, h⟩ := T₀'.injective e
        exact ⟨rfl, h⟩
      · exact absurd e (hdisj _ _ _ _)
      · exact absurd e.symm (hdisj _ _ _ _)
      · have e' := congrArg g e
        rw [hgU', hgU'] at e'
        obtain ⟨rfl, h⟩ := T'.injective e'
        exact ⟨rfl, h⟩)
  refine ⟨J, A, R, ρ, hAo, hR, hρ, fun i x => ?_, fun i x => ?_⟩
  · rw [hA, hf₁, hT₀'e]
  · rw [hA, hf₂, hgU', hT'e]
    exact ⟨(hgU i x).1, rfl⟩

end FurtherTheorems.Torres
