/-
Models of irreducible homeomorphisms of compact surfaces.
-/
import Canon.Lemmas.FurtherTheorems.FibredClass.BlowUp
import Canon.Lemmas.FurtherTheorems.FibredClass.Proofs.PeriodicCompact
import Canon.Surface.NielsenThurstonTypes.Proofs.Classification

/-!
# Models of irreducible homeomorphisms

A homeomorphism of a compact surface, whose class on the open surface is not reducible, is homotopic
to one of finite order or to one that stretches a pair of foliations of the open surface, completed
by circles of directions.

## Main definition and result

* `FurtherTheorems.FibredClass.IsPieceModel`
* `FurtherTheorems.FibredClass.exists_pieceModel`
-/

open Set Surface Topology
open scoped Manifold NNReal

namespace FurtherTheorems.FibredClass

/-- The homeomorphism `r` of the compact surface `F`, completed from the open surface `R`, has
finite order or is a stretched map with circles of directions at the punctures. -/
def IsPieceModel {R F : Type*} [TopologicalSpace R] [TopologicalSpace F] (j : R → F) (r : F ≃ₜ F) :
    Prop :=
  ∃ (a b : ℕ) (T Tbar : Type) (_ : TopologicalSpace T)
    (_ : ChartedSpace (EuclideanSpace ℝ (Fin 2)) T) (_ : TopologicalSpace Tbar) (ι : T → Tbar),
    IsPuncturedSurface ι a b ∧ 2 < 2 * a + b ∧ ((∃ m, 0 < m ∧ r ^ m = 1) ∨
      ∃ (d : ℝ) (A : TransverseMeasuredFoliations ι) (M : FlatStars A) (ψ : T ≃ₜ T) (k : T → F)
        (c : ↥(range ι)ᶜ × Circle × ℝ≥0 → F), 1 < d ∧ A.IsStretchedBy ψ d ∧ IsBlowUp M k c ∧
          range k = range j ∧ ∀ s, r (k s) = k (ψ s))

/-- **The model of an irreducible homeomorphism of a compact surface**: it has finite order, or is a
stretched map with circles of directions at the punctures. -/
theorem exists_pieceModel {S Sbar : Type} [TopologicalSpace S]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) 1 S] [TopologicalSpace Sbar]
    {o : Manifold.Orientation (𝓡 2) S} {ι : S → Sbar} {g n : ℕ} (hS : IsPuncturedSurface ι g n)
    (hχ : 2 < 2 * g + n) {F κ : Type*} [TopologicalSpace F] [CompactSpace F] [T2Space F]
    [TopologicalSpace κ] [DiscreteTopology κ] [Finite κ] {j : S → F} {c : κ × Circle × ℝ≥0 → F}
    (hF : IsCircleCompletion j c) {φ₀ : homeoGroup o (∅ : Set S)}
    (hred : ¬ IsReducibleClass (HomeoMod.mk φ₀)) {φ : F ≃ₜ F} (hφ : ∀ s, φ (j s) = j (φ₀.1 s)) :
    ∃ r : F ≃ₜ F, (r : C(F, F)).Homotopic (φ : C(F, F)) ∧ ((∃ m, 0 < m ∧ r ^ m = 1) ∨
      ∃ (d : ℝ) (T : TransverseMeasuredFoliations ι) (M : FlatStars T) (ψ : S ≃ₜ S) (k : S → F)
        (c' : ↥(range ι)ᶜ × Circle × ℝ≥0 → F), 1 < d ∧ T.IsStretchedBy ψ d ∧ IsBlowUp M k c' ∧
          range k = range j ∧ ∀ s, r (k s) = k (ψ s)) := by
  have := hS.1.compactSpace
  have := hS.1.connectedSpace
  have := hS.1.t2Space
  by_cases hpA : IsPseudoAnosovClass ι (HomeoMod.mk φ₀)
  · obtain ⟨-, ψ, hψ, -, d, T, hd, hT⟩ := hpA
    obtain ⟨M⟩ := FlatStars.exists_flatStars (F := T) hS.2.2.1
    have hom : (φ₀.1 : C(S, S)).Homotopic (ψ.1 : C(S, S)) :=
      (HomeoMod.mk_eq_mk_iff.1 hψ.symm).homotopic
    obtain ⟨k, c', r, hk, hkj, hr, hrφ⟩ := exists_isBlowUp_homotopic M hF hφ hom (by linarith) hT
    exact ⟨r, hrφ, .inr ⟨d, T, M, ψ.1, k, c', hd, hT, hk, hkj, hr⟩⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · -- a closed piece
    have hι : range ι = univ := compl_empty_iff.1 ((ncard_eq_zero hS.2.2.1).1 hS.2.2.2)
    have : CompactSpace S := ⟨hS.2.1.isEmbedding.isCompact_iff.2 (by
      rw [image_univ, hι]
      exact isCompact_univ)⟩
    have hj : range j = univ := by
      rw [← hF.denseRange.closure_range]
      exact (isCompact_range hF.interior.continuous).isClosed.closure_eq.symm
    let J : S ≃ₜ F := hF.interior.toHomeomorphOfSurjective (range_eq_univ.1 hj)
    obtain ⟨ψ, hψ, m, hm, hψm⟩ :=
      (isPeriodicClass_or_isReducibleClass_or_isPseudoAnosovClass_proved o ι g 0 hS
        (HomeoMod.mk φ₀)).resolve_right (not_or.2 ⟨hred, hpA⟩)
    have hpow : ∀ (k : ℕ) x, (((J.symm.trans ψ.1).trans J) ^ k) x = J ((ψ.1 ^ k) (J.symm x)) :=
      fun k => by
        induction k with
        | zero => exact fun x => (J.apply_symm_apply x).symm
        | succ k ih => exact fun x => by simp [pow_succ, ih]
    refine ⟨(J.symm.trans ψ.1).trans J, hF.homotopic_of_comp ?_, .inl ⟨m, hm, Homeomorph.ext
      fun x => ?_⟩⟩
    · have h1 := (ContinuousMap.Homotopic.refl (⟨j, hF.interior.continuous⟩ : C(S, F))).comp
        (HomeoMod.mk_eq_mk_iff.1 hψ).homotopic
      convert h1 using 1
      · exact ContinuousMap.ext fun s => congrArg (fun z => J (ψ.1 z)) (J.symm_apply_apply s)
      · exact ContinuousMap.ext hφ
    · rw [hpow, ← Subgroup.coe_pow, hψm]
      exact J.apply_symm_apply x
  · have : Nonempty κ := by
      by_contra hκ
      rw [not_nonempty_iff] at hκ
      have hj : range j = univ := eq_univ_of_forall fun x => (hF.mem_range_iff x).2 isEmptyElim
      have h1 : IsCompact (range ι) := by
        rw [← image_univ]
        exact (hF.interior.isEmbedding.isCompact_iff.2 (by
          rw [image_univ, hj]
          exact isCompact_univ)).image hS.2.1.continuous
      have h2 : range ι = univ := IsClopen.eq_univ ⟨h1.isClosed, hS.2.1.isOpen_range⟩
        (range_nonempty_iff_nonempty.2 hS.isOfType.connectedSpace.toNonempty)
      rw [← hS.2.2.2, h2, compl_univ, ncard_empty] at hn
      exact hn.false
    obtain ⟨r, -, m, hm, hr, -, hrφ⟩ := exists_pow_eq_one hS hn hχ hF hred hpA hφ
    exact ⟨r, hrφ, .inl ⟨m, hm, hr⟩⟩

end FurtherTheorems.FibredClass
