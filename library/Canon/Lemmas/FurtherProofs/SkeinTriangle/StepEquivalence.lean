/-
The quotient of the sum of a cylinder and the projective plane as the triple step of the example.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Triangle.LevelShrink
import Canon.Lemmas.FurtherProofs.Orbifold.Atlas.PrescribedMetric
import Canon.Lemmas.FurtherProofs.Orbifold.Equivalence.Composite
import Canon.Lemmas.FurtherProofs.Orbifold.Equivalence.SelfDualForms
import Canon.Lemmas.FurtherProofs.Orbifold.Quotient.ConjugateStep
import Canon.Lemmas.FurtherProofs.Orbifold.Quotient.PrescribedSide
import Canon.Lemmas.FurtherProofs.SkeinTriangle.TorusSliceForms
import Canon.Lemmas.FurtherProofs.SkeinTriangle.TorusSliceMoving

/-!
# The triple step of the example and the quotient of a sum

The quotient of a sum of a cylinder and the projective plane by an involution has a bundle.  If the
quotient is the product of the line and the slice of the example with the surface of three changes,
then this bundle is isomorphic to the given one.

## Main results

* `FurtherProofs.Orbifold.IsConjugateSum.isPositive_refl`: the orientation of a sum.
* `FurtherProofs.SkeinTriangle.exists_conjugateStep_isEquivalence`: the isomorphism.
-/

open scoped Manifold ContDiff Topology Quaternion
open Set Manifold
open Kirby (ProjectivePlane)
open FurtherProofs.InstantonKnot (Circuit CircleSum IsTube latitudeFrame latitudeMap tubeBox
  tubeBox_mono)
open FurtherProofs.InstantonKnot.Circuit (IsLevelSum)

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace I X] {N : SliceDatum (𝓡 3)} [CompactSpace (Cover (𝓡 3) N.Slice)] {m : Move I X}
  {S : CircleSum N.onCover.Slice ProjectivePlane (Cover I X) (latitudeMap (1 / 2)) Real.pi}
  {T : MetricFrame I X 4} {F : QuaternionBundle T}

/-- The orientation of a sum is known on the two sides. -/
theorem IsConjugateSum.isPositive_refl (h : IsConjugateSum F N.onCover m S)
    {T₀ : InstantonKnot.MetricFrame I (Cover I X) 4}
    (ho : N.frame.cover.cylinder.IsPositive T₀ S.outer) (hi : latitudeFrame.IsPositive T₀ S.inner) :
    T.cover.IsPositive T₀ (.refl _) := by
  refine .of_forall contMDiff_id.contMDiffOn contMDiff_id.contMDiffOn fun y _ => ?_
  have key {L : Type} [TopologicalSpace L] (j : OpenPartialHomeomorph L (Cover I X)) {p : L}
      (hp : p ∈ j.source) : j p ∈ (j.symm.trans j).source ∧ j.symm.trans j =ᶠ[𝓝 (j p)] id := by
    refine ⟨⟨j.map_source hp, j.map_target (j.map_source hp)⟩, ?_⟩
    filter_upwards [j.open_target.mem_nhds (j.map_source hp)] with z hz using j.right_inv hz
  obtain ⟨q, hq, rfl⟩ | ⟨p, hp, rfl⟩ := S.exists_eq y
  · have hq' : q ∈ S.outer.source := by
      rw [S.source_outer]
      exact fun h => hq (tubeBox_mono (S.strictMono_size.monotone (Fin.zero_le _)) h)
    obtain ⟨h1, h2⟩ := key S.outer hq'
    exact ⟨_, h1, h2, h.isIdentification.toIsIdentification.isPositive.symm.trans ho⟩
  · have hp' : p ∈ S.inner.source := by
      rw [S.source_inner]
      exact fun h => hp (image_mono (fun v hv => le_trans hv (S.strictMono_radius.monotone
        (Fin.zero_le _))) h)
    obtain ⟨h1, h2⟩ := key S.inner hp'
    exact ⟨_, h1, h2, h.isPositive.symm.trans hi⟩

end FurtherProofs.Orbifold

namespace FurtherProofs.SkeinTriangle

open Orbifold Orbifold.OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {X : Type*}
  [TopologicalSpace X] [T2Space X] [OrbifoldSpace I X] {s : Finset (Move I X)} {m : Move I X}
  {s' : Finset (Move (𝓡 3) torusSlice.Slice)} {m' : Move (𝓡 3) torusSlice.Slice}
  {S : CircleSum torusSlice.onCover.Slice ProjectivePlane (Cover I X) (latitudeMap (1 / 2)) Real.pi}
  {D : ConeStructure (𝓘(ℝ, ℝ).prod (𝓡 3)) (ℝ × CircleSphere)}
  {R : MetricFrame 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) (ConeManifold D) 4}
  {G : QuaternionBundle R} {j : OpenPartialHomeomorph (ℝ × torusSlice.Slice) (ConeManifold D)}
  {σ : Circle × ℂ → FlatTorus 3} {hσ : IsTube σ}
  {χ : PartialDiffeomorph (𝓡 3) (𝓡 3) (FlatTorus 3) torusSlice.onCover.Slice ∞} {c : ℝ → Circle}
  {a : Cover I X → Circuit hσ} {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [FiniteDimensional ℝ E'] {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  [I'.Boundaryless] {X' : Type*} [TopologicalSpace X'] [OrbifoldSpace I' X']
  {R' : MetricFrame I' X' 4} {G' : QuaternionBundle R'}
  {e : OpenPartialHomeomorph (ConeManifold D) X'} {V' : ConeManifold D → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
  {K' : Set (ConeManifold D)}

/-- **The quotient of the sum** is the triple step.  On the side of the plane the isomorphism with a
bundle which is equivalent to that of the step is the identity where the cylinder does not reach. -/
theorem exists_conjugateStep_isEquivalence (h : IsSymmetricSum m' m S)
    (hSl : IsLevelSum hσ χ 0 c a S)
    (hs : Orbifold.OrbifoldSpace.IsInvolution s m)
    (hs' : Orbifold.OrbifoldSpace.IsInvolution s' m')
    (hm' : ∀ y : FlatTorus 3, (move m' : FlatTorus 3 → FlatTorus 3) y = torusTurn y)
    (hX : IsSharp I X) {T₀ : MetricFrame I X 4}
    (ho : torusSlice.frame.cover.cylinder.IsPositive T₀.cover S.outer)
    (hi : latitudeFrame.IsPositive T₀.cover S.inner) (hS : S.size 2 < 1)
    (hK : ∀ r, ∃ K, IsCompact K ∧ (S.outer '' {q | r < |q.1|})ᶜ ⊆ K)
    (hC : ∀ (r : ℝ) (x : Cover I X), ∃ C, IsPreconnected C ∧ x ∈ C ∧
      (∃ q ∈ S.outer.source, r < q.1 ∧ S.outer q ∈ C) ∧ ∀ y ∈ C, move m y = y ↔ move m x = x)
    {S₀ : InstantonKnot.MetricFrame (𝓡 3) CircleSphere 3} (hR : R.IsPositiveOver S₀.cylinder)
    (hj : ∀ p, j p = p)
    (hjG : torusSlice.bundle.cylinder.toMetricBundle.IsIdentification G.toMetricBundle j)
    (hG : ∀ (O : Set (ℝ × CircleSphere)) (hO : IsOpen O), (∀ p ∈ O, p.2.1 ≠ -1) →
      R.selfDualAlgebra.AgreesAlong G.toMetricBundle
        (OpenPartialHomeomorph.ofSet (X := ConeManifold D) O hO))
    (hG' : G.IsEquivalence G' e V' K') (q : X ≃ₜ ℝ × CircleSphere)
    (hq : ∀ x, OrbifoldSpace.IsLocalDiffeomorphAt (Y := ConeManifold D) I
      𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) q x)
    (hqc : ∀ y : Cover I X, MDifferentiableAt I (𝓘(ℝ, ℝ).prod (𝓡 3)) (q ∘ proj) y)
    (hq0 : ∀ y ∈ (regular : Set (Cover I X)),
      0 < (T₀.cover.derivMatrix S₀.cylinder (q ∘ proj) y).det)
    {C : Set (ℝ × CircleSphere)} (hC' : IsCompact C) (hC1 : ∀ p ∈ C, p.2.1 ≠ -1)
    (hCj : Cᶜ ⊆ j.source)
    (hCS : ∀ p : ℝ × FlatTorus 3, (p.1, torusFold p.2) ∉ C → p ∉ tubeBox S.tube (S.size 1) ∧
      q (proj (S.outer p)) = (p.1, torusFold p.2))
    (hqi : ∀ p ∈ S.inner.source, (q (proj (S.inner p))).2.1 ≠ -1)
    (hqo : ∀ p ∈ S.outer.source, (q (proj (S.outer p))).2.1 ≠ -1 → (torusFold p.2).1 ≠ -1) :
    ∃ Q : ConjugateStep torusSlice m, Q.sum.tube = S.tube ∧ Q.sum.radius = S.radius ∧
      (∀ p, Q.sum.outer p = S.outer p) ∧ IsLevelSum hσ χ 0 c a Q.sum ∧
      ∃ V K, Q.bundle.IsEquivalence G' ((D.part q isOpen_univ).trans e) V K ∧
        (∀ x ∈ K, q x ∈ C ∨ q x ∈ K') ∧ ∀ p,
          p ∉ latitudeMap (1 / 2) '' {v | ‖v.2‖ ≤ Q.sum.radius 2} → proj (Q.sum.inner p) ∉ K := by
  let P' : Set (ℝ × CircleSphere) := {p | p.2.1 ≠ -1}
  have hP' : IsOpen P' := isOpen_ne.preimage (continuous_fst.comp continuous_snd)
  have hP : IsOpen (q ⁻¹' P') := hP'.preimage q.continuous
  have hO : IsOpen {y : CircleSphere | y.1 ≠ -1} := isOpen_ne.preimage continuous_fst
  have hu := isOpen_compl_iff.1 (S.source_inner ▸ S.inner.open_source)
  have hr := S.strictMono_radius (by decide : (0 : Fin 3) < 1)
  obtain ⟨b, hb, hb'⟩ := exists_between (S.strictMono_size (by decide : (0 : Fin 3) < 1))
  obtain ⟨T, F, i, hT, hF, hFP, hiF, his, hiS⟩ := h.exists_isConjugateSum hs hs' hX
    isSharp_torusSlice ho hi hO (agreesAlong_torusSlice hO fun _ => id) hP hqi hqo hb hb' hu
  have hpos : T.IsPositive R (D.part q isOpen_univ) := by
    refine hR.isPositive_part (fun y hy => ?_) isOpen_univ fun x _ => hq x
    have h1 : T.cover.IsPositive T₀.cover (.refl _) := hF.isPositive_refl
      (ho.restrOpen (S.isTube.isClosed_tubeBox b).isOpen_compl) (hi.restrOpen hu.isOpen_compl)
    obtain ⟨B, hB, hB'⟩ := h1.exists_matrix y (mem_univ y)
    have h2 : T.cover.derivMatrix T₀.cover id y = B :=
      T₀.cover.eq_of_sum_smul_frame_eq fun i =>
        (InstantonKnot.MetricFrame.mfderiv_frame_eq_sum _ _ id y i).symm.trans (hB' i)
    have h3 := InstantonKnot.MetricFrame.derivMatrix_comp (T'' := T.cover) (T' := T₀.cover)
      (T := S₀.cylinder) (f := id) (hqc y) mdifferentiableAt_id
    refine lt_of_lt_of_eq ?_ (congrArg Matrix.det h3).symm
    rw [Matrix.det_mul, h2]
    exact mul_pos hB (hq0 y hy)
  have key (x : X) (hx : q x ∉ C) : x ∈ i.target ∧ i.symm x = q x := by
    obtain ⟨z, hz⟩ := surjective_torusFold (q x).2
    have hz' : ((q x).1, torusFold z) = q x := Prod.ext rfl hz
    obtain ⟨h1, h2⟩ := hCS ((q x).1, z) (hz' ▸ hx)
    have h3 : ((q x).1, z) ∈ S.outer.source ∩ (tubeBox S.tube b)ᶜ := by
      rw [S.source_outer]
      exact ⟨fun h => h1 (tubeBox_mono (hb.trans hb').le h), fun h => h1 (tubeBox_mono hb'.le h)⟩
    have h4 : i ((q x).1, torusFold z) = x := (hiS _ h3).trans (q.injective (h2.trans hz'))
    have h5 : ((q x).1, torusFold z) ∈ i.source := his ▸ mem_image_of_mem _ h3
    exact ⟨h4 ▸ i.map_source h5, (congrArg i.symm h4).symm.trans ((i.left_inv h5).trans hz')⟩
  obtain ⟨V, hV⟩ : ∃ V, F.IsEquivalence G (D.part q isOpen_univ) V (q ⁻¹' C) := by
    refine QuaternionBundle.exists_isEquivalence (O := P') (hO := hP') ?_ ?_ hpos hFP
      (hG _ hP' fun _ => id) (U := q ⁻¹' Cᶜ) (hU := hC'.isClosed.isOpen_compl.preimage q.continuous)
        (.of_forall_exists fun x hx => ⟨_, hiF.symm.trans hjG, ?_, ?_⟩) (fun x hx => ?_)
          (q.isCompact_preimage.2 hC') subset_rfl
    · exact univ_subset_iff.1 fun x _ => ⟨mem_univ x, mem_univ (q x)⟩
    · exact univ_subset_iff.1 fun y _ => ⟨mem_univ y, mem_univ y⟩
    · obtain ⟨h1, h2⟩ := key x hx.2
      exact ⟨h1, (h2 ▸ hCj hx.2 : i.symm x ∈ j.source)⟩
    · filter_upwards [(hC'.isClosed.isOpen_compl.preimage q.continuous).mem_nhds hx.2] with y hy
      exact ((hj _).trans (key y hy).2).symm
    · exact ⟨hC1 _ (not_not.1 hx), hC1 _ (not_not.1 hx)⟩
  obtain ⟨T₁, F₁, i₁, hF₁, hiF₁, his₁, hiS₁, hV₁⟩ := h.exists_isEquivalence hs hs' hX
    isSharp_torusSlice hb hb' hu hF hiF his hiS (hV.trans hG') fun x hx =>
      (key x fun h => hx (.inl h)).1
  obtain ⟨Q, hQ, hQV⟩ := (h.shrink hb.le hb' le_rfl hr hu).exists_conjugateStep hs hs'
    (isMoving_torusSlice hm') hF₁ hiF₁ his₁ hiS₁ hS hK (fun r x => by
      obtain ⟨C, h1, h2, ⟨q, hq, hq1, hqC⟩, h3⟩ := hC (max r 1) x
      refine ⟨C, h1, h2, ⟨q, ⟨hq, fun h => (le_abs_self q.1).not_gt ?_⟩,
        (le_max_left r 1).trans_lt hq1, hqC⟩, h3⟩
      exact (h.1.trans_lt (hb'.trans (S.strictMono_size (by decide : (1 : Fin 3) < 2)))).trans
        (hS.trans ((le_max_right r 1).trans_lt hq1)))
      (p := fun _ F => ∃ V K, F.IsEquivalence G' ((D.part q isOpen_univ).trans e) V K ∧
        (∀ x ∈ K, q x ∈ C ∨ q x ∈ K') ∧
        ∀ p, p ∉ latitudeMap (1 / 2) '' {v | ‖v.2‖ ≤ S.radius 2} → proj (S.inner p) ∉ K)
      (hV₁.imp fun V ⟨K, hK, h1, h2⟩ => ⟨K, h1, hK, h2⟩)
  have hQr : Q.sum.radius = S.radius := by
    rw [hQ]
    exact funext fun k => by fin_cases k <;> rfl
  refine ⟨Q, by rw [hQ]; rfl, hQr, fun p => by rw [hQ]; rfl, by
    rw [hQ]
    exact hSl.shrink _ _ _ _ hu, ?_⟩
  rw [hQr, hQ]
  exact hQV

end FurtherProofs.SkeinTriangle
