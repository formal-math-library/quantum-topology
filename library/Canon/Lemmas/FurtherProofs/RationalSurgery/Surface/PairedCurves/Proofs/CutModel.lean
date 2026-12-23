/-
A surface with one boundary circle as the cut standard surface.
-/
import Mathlib.CategoryTheory.Sites.ConcreteSheafification
import Canon.Bridge.Proofs.Surface.SmallDiscs
import Canon.Lemmas.FurtherProofs.RationalSurgery.Surface.Proofs.BorderedClassification
import Canon.Lemmas.Surface.PairedCurves.Standard
import Canon.Lemmas.Surface.StandardCutSmooth
import Mathlib.Geometry.Manifold.Sheaf.Basic
import Mathlib.Order.CompletePartialOrder

/-!
# The cut standard surface as model of a bordered surface

A smooth oriented surface of genus `g` with one boundary circle is diffeomorphic to the standard
surface without the open cap, whose underlying set is `Surface.StandardCut.carrier g`.  Maps into
the standard surface that avoid the closed cap lift smoothly to the interior; so do the rims and
ovals.

Route: the smooth cap (`Surface.StandardCut.exists_smoothCap`) and the classification of bordered
surfaces (`Surface.exists_diffeomorph_of_isOfType_bordered`).

## Main results

* `Surface.exists_embedding_standardCut`: the embedding.
* `Surface.contMDiffAt_of_comp_embedding`: the smooth lifts.
* `Surface.exists_lift_standardPairs`: the rims and ovals on a bordered surface.
-/

open Set Function Metric Topology
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.RationalSurgery.Surface

open _root_.Surface

/-- **The cut model.**  A smooth oriented surface of genus `g` with one boundary circle maps
injectively and immersively onto the part `x ≤ level g` of the standard surface, its boundary
onto the section `x = level g`. -/
theorem exists_embedding_standardCut {S : Type} [TopologicalSpace S]
    [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]
    (o : Manifold.Orientation (𝓡∂ 2) S) {g : ℕ} (hS : IsOfType S g 1 0) :
    ∃ j : S → standard g, ContMDiff (𝓡∂ 2) (𝓡 2) ∞ j ∧ IsEmbedding j ∧
      (∀ x, Bijective (mfderiv (𝓡∂ 2) (𝓡 2) j x)) ∧
      range j = {q : standard g | (q : EuclideanSpace ℝ (Fin 3)) 0 ≤ StandardCut.level g} ∧
      j '' (𝓡∂ 2).boundary S =
        {q : standard g | (q : EuclideanSpace ℝ (Fin 3)) 0 = StandardCut.level g} := by
  have := hS.compactSpace
  obtain ⟨D, hDsrc, hball, hsphere⟩ := StandardCut.exists_smoothCap g
  set Φ : Fin 1 → PartialDiffeomorph (𝓡 2) (𝓡 2) (EuclideanSpace ℝ (Fin 2)) (standard g) ∞ :=
    fun _ => D with hΦ
  have hd : Pairwise fun i j => Disjoint (range (Φ i)) (range (Φ j)) := fun i j hij =>
    absurd (Subsingleton.elim i j) hij
  have hcompl : (⋃ i, Φ i '' ball 0 1)ᶜ =
      {q : standard g | (q : EuclideanSpace ℝ (Fin 3)) 0 ≤ StandardCut.level g} := by
    ext q
    simp [hΦ, hball]
  have hL : IsOfType ↥(⋃ i, Φ i '' ball 0 1)ᶜ g 1 0 :=
    ⟨fun _ => D, ∅, fun _ => Manifold.isOpenEmbedding_of_source_eq_univ hDsrc,
      fun i j hij => absurd (Subsingleton.elim i j) hij, fun i => by simp, rfl,
      ⟨(Homeomorph.refl _).subtype fun q => by simp [hΦ]⟩⟩
  have hne : ((⋃ i, Φ i '' ball 0 1)ᶜ).Nonempty :=
    nonempty_coe_sort.1 hL.connectedSpace.toNonempty
  obtain ⟨_, _, hval, hder, hbd⟩ :=
    Manifold.exists_isManifold_compl_discs (Φ := Φ) (fun _ => hDsrc) hd hne
  let oL := (standardOrientation g).comap
    (Subtype.val : ↥(⋃ i, Φ i '' ball 0 1)ᶜ → standard g) (hval.of_le (by simp)) hder
  obtain ⟨Ψ, -⟩ := exists_diffeomorph_of_isOfType_bordered o oL hS hL
  refine ⟨Subtype.val ∘ Ψ, hval.comp Ψ.contMDiff,
    IsEmbedding.subtypeVal.comp Ψ.toHomeomorph.isEmbedding, fun x => ?_, ?_, ?_⟩
  · rw [mfderiv_comp x (hval.mdifferentiable (by simp) _) (Ψ.mdifferentiable (by simp) x)]
    exact (hder _).comp ((Ψ.isLocalDiffeomorph x).bijective_mfderiv (by simp))
  · rw [range_comp, (show Surjective Ψ from Ψ.toHomeomorph.surjective).range_eq, image_univ,
      Subtype.range_coe, hcompl]
  · have hiff : ∀ x, x ∈ (𝓡∂ 2).boundary S ↔
        Ψ x ∈ (𝓡∂ 2).boundary ↥(⋃ i, Φ i '' ball 0 1)ᶜ := fun x => by
      rw [← (Ψ.isLocalDiffeomorph).preimage_boundary (by simp)]
      rfl
    ext q
    constructor
    · rintro ⟨x, hx, rfl⟩
      have h := (hbd (Ψ x)).1 ((hiff x).1 hx)
      simpa [hΦ, hsphere] using h
    · intro hq
      have hq' : q ∈ (⋃ i, Φ i '' ball 0 1)ᶜ := by
        rw [hcompl]
        exact le_of_eq hq
      obtain ⟨x, hx⟩ := (show Surjective Ψ from Ψ.toHomeomorph.surjective) ⟨q, hq'⟩
      refine ⟨x, (hiff x).2 ((hbd _).2 ?_), congrArg Subtype.val hx⟩
      rw [hx]
      simpa [hΦ, hsphere] using hq

/-- A map into a surface is smooth at a point if it is continuous there, its value is an interior
point and its composite with a smooth map with bijective differentials is smooth. -/
theorem contMDiffAt_of_comp_embedding {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
    [IsManifold (𝓡∂ 2) ∞ S]
    {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X]
    [IsManifold (𝓡 2) ∞ X] {j : S → X} (hj : ContMDiff (𝓡∂ 2) (𝓡 2) ∞ j)
    (hjd : ∀ x, Bijective (mfderiv (𝓡∂ 2) (𝓡 2) j x)) {f : M → S} {m : M}
    (hfc : ContinuousAt f m) (hint : f m ∉ (𝓡∂ 2).boundary S)
    (hf : ContMDiffAt I (𝓡 2) ∞ (j ∘ f) m) : ContMDiffAt I (𝓡∂ 2) ∞ f m := by
  have hi : (𝓡∂ 2).IsInteriorPoint (f m) :=
    (ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint _).2 hint
  obtain ⟨Ψ, hΨs, hΨ⟩ := Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (n := ∞) (by simp)
    hi (Filter.Eventually.of_forall fun y => hj y) (hjd _)
  have hev : f =ᶠ[𝓝 m] fun k => Ψ.symm (j (f k)) := by
    filter_upwards [hfc.preimage_mem_nhds (Ψ.open_source.mem_nhds hΨs)] with k hk
    rw [hΨ hk]
    exact (Ψ.left_inv' hk).symm
  refine ContMDiffAt.congr_of_eventuallyEq ?_ hev
  refine ContMDiffAt.comp m ?_ hf
  refine Ψ.symm.contMDiffOn.contMDiffAt (Ψ.open_target.mem_nhds ?_)
  show j (f m) ∈ Ψ.target
  rw [hΨ hΨs]
  exact Ψ.map_source' hΨs

/-- The rims and ovals of the standard surface are paired curves in the interior of a bordered
surface of the same genus. -/
theorem exists_lift_standardPairs {S : Type} [TopologicalSpace S]
    [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S] {g : ℕ} {j : S → standard g}
    (hj : ContMDiff (𝓡∂ 2) (𝓡 2) ∞ j) (hje : IsEmbedding j)
    (hjd : ∀ x, Bijective (mfderiv (𝓡∂ 2) (𝓡 2) j x))
    (hrange : range j =
      {q : standard g | (q : EuclideanSpace ℝ (Fin 3)) 0 ≤ StandardCut.level g})
    (hbd : j '' (𝓡∂ 2).boundary S =
      {q : standard g | (q : EuclideanSpace ℝ (Fin 3)) 0 = StandardCut.level g}) :
    ∃ c : Fin g ⊕ Fin g → C(Circle, S), IsPairedCurves (𝓡∂ 2) c ∧
      (∀ x z, c x z ∉ (𝓡∂ 2).boundary S) ∧ ∀ x z, j (c x z) = standardPairs g x z := by
  have hlt : ∀ x z, (standardPairs g x z : EuclideanSpace ℝ (Fin 3)) 0 < StandardCut.level g :=
    fun x z => (standardPairs_zero_lt x z).trans (StandardCut.lt_level g)
  have hmem : ∀ x z, standardPairs g x z ∈ range j := fun x z => by
    rw [hrange]
    exact (hlt x z).le
  let c : Fin g ⊕ Fin g → C(Circle, S) := fun x =>
    ⟨fun z => hje.toHomeomorph.symm ⟨standardPairs g x z, hmem x z⟩,
      hje.toHomeomorph.symm.continuous.comp ((standardPairs g x).continuous.subtype_mk _)⟩
  have hval : ∀ x z, j (c x z) = standardPairs g x z := fun x z =>
    congrArg Subtype.val (hje.toHomeomorph.apply_symm_apply ⟨standardPairs g x z, hmem x z⟩)
  have hint : ∀ x z, c x z ∉ (𝓡∂ 2).boundary S := fun x z h => by
    have h1 : j (c x z) ∈ j '' (𝓡∂ 2).boundary S := mem_image_of_mem _ h
    rw [hbd, hval] at h1
    exact (hlt x z).ne h1
  have hp := isPairedCurves_standardPairs g
  refine ⟨c, IsPairedCurves.of_comp ⟨j, hj.continuous⟩ hj hje.injective (fun x => ?_) ?_, hint,
    hval⟩
  · exact fun u => contMDiffAt_of_comp_embedding hj hjd
      ((c x).continuous.comp Circle.exp.continuous).continuousAt (hint x _)
      (((hp.contMDiff x).congr fun v => hval x _) u)
  · convert hp using 1
    funext x
    ext z : 1
    exact hval x z

end FurtherProofs.RationalSurgery.Surface
