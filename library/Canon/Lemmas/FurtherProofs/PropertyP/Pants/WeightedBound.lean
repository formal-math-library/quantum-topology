/-
One lower bound for connections with little energy on the product of pants and a double torus.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Ends.Translations
import Canon.Lemmas.FurtherProofs.PropertyP.Pants.EndFrame
import Canon.Lemmas.FurtherProofs.PropertyP.Pants.FlatPart
import Canon.Lemmas.FurtherProofs.PropertyP.Pants.Half
import Canon.Lemmas.FurtherProofs.PropertyP.SlowNeck.CirclePieces
import Canon.Lemmas.FurtherProofs.PropertyP.SlowNeck.TrivialPieces
import Canon.Lemmas.FurtherProofs.PropertyP.Sobolev.ProductEnds
import Canon.Lemmas.FurtherProofs.PropertyP.UniqueContinuation.Interior

/-!
# Connections with little energy on the product of a pair of pants and a double torus

On the product of the plane without two points and a double torus all flat twisted connections are
trivial before any time, and on the slabs of the ends the rotations of the circles act on them.  So
the deformation operators with a weight of all connections with little energy on each slab have one
lower bound, if the operator at the connection zero is bijective.

## Main results

* `FurtherProofs.PropertyP.IsFramedDoubleTorus.exists_forall_norm_le`: the bound.
-/

open scoped Manifold ContDiff Quaternion Topology ENNReal NNReal
open Set Manifold MeasureTheory Filter

noncomputable section

namespace FurtherProofs.PropertyP

/-- On a product end the symbol of the time is an isometry. -/
theorem IsProductEnd.norm_symbolAt_time {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
    {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
    {G : Type*} [Group G] [MulAction G N] [MulAction G M]
    {f : Fin 3 → (y : N) → TangentSpace J y} {e : Fin 4 → (x : M) → TangentSpace I x} {τ : M → ℝ}
    {R : N → Matrix (Fin 4) (Fin 4) ℝ} {j : OpenPartialHomeomorph (ℝ × N) M}
    (h : IsProductEnd G f e τ R j) {x : M} (hx : 0 < τ x) (v : FormSpace) :
    ‖symbolAt e deformationSymbol τ x v‖ = ‖v‖ := by
  obtain ⟨y, hy⟩ := h.exists_eq hx
  have h3 : ∀ k, frameDeriv e k τ x = R y 0 k := fun k => by
    have h3 := h.isProductPart.frameDeriv_time (p := (τ x, y)) hx k
    rwa [hy] at h3
  have h4 := isDiracSymbol_deformationSymbol.norm_sum_smul_sq (fun k => R y 0 k) v
  have h5 := sum_row_mul_row (h.turn_mem y) 0 0
  simp only [← sq, if_true] at h5
  rw [h5, one_mul] at h4
  have h6 : symbolAt e deformationSymbol τ x v = ∑ k, R y 0 k • deformationSymbol k v := by
    simp [symbolAt, h3]
  rw [h6]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h4

/-- The element at the end of the circles of the end `l` does not commute with some element. -/
theorem exists_pairTwist_mul_eq_neg (l : Fin 3) : ∃ g : Fin 2 → ℤˣ,
    pairTwist g * pairTwist (fun i => (-1) ^ endDegree l i) =
      -(pairTwist (fun i => (-1) ^ endDegree l i) * pairTwist g) := by
  fin_cases l
  · refine ⟨![1, -1], ?_⟩
    simp [pairTwist, endDegree, unitJ_mul_unitI]
  · refine ⟨![-1, 1], ?_⟩
    simp [pairTwist, endDegree, unitJ_mul_unitI]
  · refine ⟨![-1, 1], ?_⟩
    simp [pairTwist, endDegree, unitJ_mul_unitI, mul_assoc]

section Pants

variable {R : Type} [TopologicalSpace R] [ChartedSpace ℂ R] [IsManifold 𝓘(ℝ, ℂ) ∞ R] [T2Space R]
  [CompactSpace R] [Nonempty R] {α : Fin 2 → C(R, Circle)} {n : Fin 3 → R → ℝ}
  {u : Fin 3 → (r : R) → TangentSpace 𝓘(ℝ, ℂ) r} {up low : ℂ → R}

variable [MeasurableSpace (pantsRoots α).Cover] [BorelSpace (pantsRoots α).Cover]
  {he : IsLocalFrameOn (𝓡 4) (EuclideanSpace ℝ (Fin 4)) ∞
    ((pantsRoots α).liftFrame (pantsProductFrame n u)) univ}
  {ht : IsTwist ((pantsRoots α).liftFrame (pantsProductFrame n u)) pairTwist}
  {hτ : IsExhaustion ((pantsRoots α).liftFrame (pantsProductFrame n u))
    fun x => pantsTime (pantsProj x).1}
  {hτG : ∀ (g : Fin 2 → ℤˣ) (x : (pantsRoots α).Cover),
    pantsTime (pantsProj (g • x)).1 = pantsTime (pantsProj x).1}

/-- **One lower bound for all connections with little energy on each slab**, on the product of a
pair of pants and a double torus. -/
theorem IsFramedDoubleTorus.exists_forall_norm_le (h : IsFramedDoubleTorus up low α n u) {δ : ℝ}
    (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1)
    {h0 : IsConnection (𝓡 4) pairTwist (0 : Fin 4 → (pantsRoots α).Cover → ℍ[ℝ])}
    {hm : MemLp (deformationPotential he 0) ∞ (frameVolume _)}
    (hb : Function.Bijective (deformationOperator ht h0 hm +
      weightTerm ht he hτ hτG δ ∘L twistedValue (twistForm pairTwist) imaginaryForms he)) :
    ∃ C : ℝ≥0, ∀ Λ : ℝ, ∃ r : ℝ, ∃ η : ℝ≥0, 0 < η ∧
      ∀ (A : Fin 4 → (pantsRoots α).Cover → ℍ[ℝ]) (hA : IsConnection (𝓡 4) pairTwist A)
        (hm : MemLp (deformationPotential he A) ∞ (frameVolume _)),
      (∀ x i, ‖selfDualCurvature he A i x‖ ≤ Λ) →
      (∀ t, ∫⁻ x in {x | |pantsTime (pantsProj x).1 - t| < r},
        ENNReal.ofReal (energyDensity he A x)
          ∂frameVolume ((pantsRoots α).liftFrame (pantsProductFrame n u)) ≤ η) →
      ∀ J, ‖twistedValue (twistForm pairTwist) imaginaryForms he J‖ ≤
        C * ‖(deformationOperator ht hA hm + weightTerm ht he hτ hτG δ ∘L
          twistedValue (twistForm pairTwist) imaginaryForms he) J‖ := by
  have hn := h.isStableFrame
  obtain ⟨j, hj', hj⟩ := exists_isProductEnd_pants α hn
  obtain ⟨C, hC⟩ := exists_eLpNorm_le_of_bijective ht hτ hτG hb
  obtain ⟨S, hS⟩ := hj.exists_isSobolevPiece_univ hτ he
  obtain ⟨N₀, hN₀⟩ := hj.hasTranslations.exists_structureFunction_le he (hτ.isCompact_le 1)
  set C' := max C ‖(1 : ℝ)‖₊
  have hcore : ∀ r > 0, HasFlatBound he pairTwist (fun x => pantsTime (pantsProj x).1) δ C'
      {x | pantsTime (pantsProj x).1 ≤ r} := fun r _ => by
    refine hasFlatBound_of_isTrivialisation hτ (fun v hv hvc hvG => (hC v hv hvc hvG).trans ?_)
      (fun r B hB hF => h.exists_isTrivialisation hB hF) r
    gcongr
    exact le_max_left _ _
  have hslab : ∀ l t, l < t → HasFlatBound he pairTwist (fun x => pantsTime (pantsProj x).1) δ C'
      {x | |pantsTime (pantsProj x).1 - t| ≤ l} := fun l t hlt => by
    set τ : (pantsRoots α).Cover → ℝ := fun x => pantsTime (pantsProj x).1
    have hτc : Continuous τ := hτ.contMDiff.continuous
    have hcs : ∀ r, IsCompact {x | |τ x - t| ≤ r} := fun r =>
      (hτ.isCompact_le (t + r)).of_isClosed_subset
        (isClosed_le (hτc.sub continuous_const).abs continuous_const) fun x hx => by
          have h1 := (abs_le.1 (show |τ x - t| ≤ r from hx)).2
          show τ x ≤ _
          linarith
    have hmem : ∀ {a b : ℝ} {x}, 0 < τ x → τ x ∈ Ioo a b → ∃ k, x ∈ endSlab j k a b :=
      fun {a b x} hx hab => by
        obtain ⟨y, hy⟩ := hj.exists_eq hx
        exact ⟨_, (τ x, y), ⟨hab, mem_range_endInclusion.2 rfl⟩, hy⟩
    have htime : ∀ {a b : ℝ} {k x}, 0 ≤ a → x ∈ endSlab j k a b → τ x ∈ Ioo a b := by
      rintro a b k _ ha ⟨⟨s, y⟩, ⟨hs, -⟩, rfl⟩
      have h1 : τ (j (s, y)) = s := hj.height (s, y) (ha.trans_lt hs.1)
      exact h1.symm ▸ hs
    refine hasFlatBound_of_disjoint (U := fun k => endSlab j k 0 (t + l + 1)) hτ.contMDiff (hcs l)
      (fun k => isOpen_endSlab hj le_rfl) (fun k g x hx => smul_mem_endSlab hj le_rfl g hx)
      (fun k k' hk => disjoint_left.2 ?_) (fun x hx => ?_) fun k B w hB hF hw hwK hwG => ?_
    · rintro _ ⟨⟨s, y⟩, ⟨hs, hy⟩, rfl⟩ ⟨⟨s', y'⟩, ⟨hs', hy'⟩, h1⟩
      obtain ⟨-, rfl⟩ := Prod.mk.inj (j.injOn (hj.mem_source hs'.1) (hj.mem_source hs.1) h1)
      exact hk ((mem_range_endInclusion.1 hy).symm.trans (mem_range_endInclusion.1 hy'))
    · obtain ⟨h1, h2⟩ := abs_le.1 (show |τ x - t| ≤ l from hx)
      exact mem_iUnion.2 (hmem (by linarith) ⟨by linarith, by linarith⟩)
    · obtain ⟨s, hs, hFs⟩ := exists_lt_of_eventually_nhdsSet (hτc.sub continuous_const).abs hcs hF
      set O := endSlab j k (max 0 (t - s)) (t + s)
      have h1 : 0 ≤ max 0 (t - s) := le_max_left _ _
      obtain ⟨g', hg'⟩ := exists_pairTwist_mul_eq_neg k
      have h2 : ∀ x ∈ O, |τ x - t| < s := fun x hx => by
        obtain ⟨h2, h3⟩ := htime h1 hx
        exact abs_lt.2 ⟨by linarith [le_max_right 0 (t - s)], by linarith⟩
      refine (isCircleMotion_coverTurnFrame hj hj' h1).eLpNorm_le he
        (isLocalFrameOn_coverTurnFrame hn) ht (RootData.isTwist _ _)
        (isParallelField_coverTurnFrame hn) (isOpen_endSlab hj h1) (h.isPreconnected_endSlab hj h1)
        (fun g x hx => smul_mem_endSlab hj h1 g hx)
        (fun x hx => frameMatrix_coverTurnFrame_mem hj' h1 hn hx) hg' ?_ hτ.contMDiff
        (fun x hx v => (hj.norm_symbolAt_time ?_ v).le) hδ (by simpa using hδ1) hC hB
        (fun x hx => hFs x (h2 x hx)) hw ((hcs l).of_isClosed_subset (isClosed_tsupport w)
          (hwK.trans inter_subset_left)) (hwK.trans ?_) hwG
      · intro g
        have h3 := mul_comm g fun i => (-1) ^ endDegree k i
        rcases ht.mul g fun i => (-1) ^ endDegree k i with h4 | h4 <;>
          rcases ht.mul (fun i => (-1) ^ endDegree k i) g with h5 | h5 <;>
          rw [h3, h5] at h4
        · exact ⟨1, by rw [one_smul, h4]⟩
        · exact ⟨-1, by rw [neg_one_smul, h4]⟩
        · exact ⟨-1, by rw [neg_one_smul, h4, neg_neg]⟩
        · exact ⟨1, by rw [one_smul, neg_inj.1 h4]⟩
      · exact h1.trans_lt (htime h1 hx).1
      · rintro x ⟨hx, ⟨a, y⟩, ⟨ha, hy⟩, rfl⟩
        have h3 : τ (j (a, y)) = a := hj.height (a, y) ha.1
        obtain ⟨h4, h5⟩ := abs_le.1 (show |τ (j (a, y)) - t| ≤ l from hx)
        rw [h3] at h4 h5
        exact ⟨(a, y), ⟨⟨max_lt ha.1 (by linarith), by linarith⟩, hy⟩, rfl⟩
  refine ⟨6 * C', fun Λ => ?_⟩
  obtain ⟨r, η, hη, h1⟩ := hj.exists_forall_norm_le_of_flat ht hτ hτG hN₀ hS hcore hslab Λ
  exact ⟨r, η, hη, fun A hA hm hF hE J => (h1 A hA hm hF hE J).trans_eq (by push_cast; rfl)⟩

end Pants

end FurtherProofs.PropertyP
