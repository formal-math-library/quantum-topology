/-
The number of solutions on isometric twisted spaces.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Count.Independence
import Canon.Lemmas.FurtherProofs.PropertyP.Isometry.Count
import Canon.Lemmas.FurtherProofs.PropertyP.Isometry.CountData

/-!
# The number of solutions on isometric spaces

An isometry of twisted spaces which carries one complex structure on forms to the other preserves
the number of solutions.

## Main definitions

* `FurtherProofs.PropertyP.TwistedSpace.HasIndex`: the index of the linearised equation at some
  connection which is trivial far out.

## Main results

* `FurtherProofs.PropertyP.IsIsometry.number_eq`: the numbers.
-/

open scoped Manifold ContDiff Quaternion Topology
open MeasureTheory Set Manifold Filter

noncomputable section

namespace FurtherProofs.PropertyP

/-- There is a connection which is trivial far out at which the index of the linearised equation is
`n`. -/
def TwistedSpace.HasIndex (X : TwistedSpace) (n : ℤ) : Prop :=
  ∃ A₀, IsTrivialFarOut X A₀ ∧ ∃ D, IsLinearization X.isLocalFrameOn
    (0 : Perturbation (I := 𝓡 4) X.frame pairTwist) A₀ D ∧ D.toLinearMap.index = n

/-- **The number of solutions**, with the insertions in another order. -/
theorem IsCountData.number_eq {X : TwistedSpace} {l : List (Place X.toPiece)} {ι κ : Type}
    [Fintype ι] [Fintype κ] {P : Perturbation (I := 𝓡 4) X.frame pairTwist}
    {C : Insertions X.frame (Fin 2 → ℤˣ) ι κ ℂ} {A₀ : Fin 4 → X → ℍ[ℝ]} {σ : Fin l.length ≃ ι}
    (h : IsCountData X l P (C.reindex σ) A₀) (hC : C.IsAdmissible P) (hX : X.IsConnected)
    (hl : IsSeparated l) : number X l = insertionCount P C A₀ X.isTwist X.isComplexField := by
  obtain ⟨K₀, hK₀⟩ := X.exists_isEmbedded
  obtain ⟨N, hN⟩ := X.exists_structureFunction_le
  rw [← h.insertionCount_eq hX hl]
  exact insertionCount_reindex σ X.isTwist hK₀ X.denseRange_smoothJet hC X.isComplexField
    h.hasCompactDomain X.isExhaustion hN h.isTrivialFarOut.exists_norm_le

variable {X Y : TwistedSpace} {φ : X ≃ₘ^∞⟮𝓡 4, 𝓡 4⟯ Y}
  {e' : Fin 4 → (x : X) → TangentSpace (𝓡 4) x}

/-- The index on a diffeomorphic space. -/
theorem IsFrameDiffeo.hasIndex (h : IsFrameDiffeo (Fin 2 → ℤˣ) e' Y.frame φ)
    (he' : IsLocalFrameOn (𝓡 4) (EuclideanSpace ℝ (Fin 4)) ∞ e' univ) (ht' : IsTwist e' pairTwist)
    {K : Set X} (hK : IsCompact K)
    (hO : ∀ x ∉ K, frameMatrix X.isLocalFrameOn e' x ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ)
    (hdet : ∀ x, 0 < (frameMatrix X.isLocalFrameOn e' x).det) {n : ℤ} (hX : X.HasIndex n) :
    Y.HasIndex n := by
  obtain ⟨A₀, hA₀, D, hD, hn⟩ := hX
  obtain ⟨D', hD', h1⟩ := h.exists_index_pushForm_eq he' ht' hK hO hA₀ hdet hD
  exact ⟨_, hA₀.push h he' ht' hK hO, D', hD', h1.trans hn⟩

variable (h : IsIsometry (Fin 2 → ℤˣ) X.isLocalFrameOn e' Y.frame φ)
  (he' : IsLocalFrameOn (𝓡 4) (EuclideanSpace ℝ (Fin 4)) ∞ e' univ)

include h he'

/-- **The matrices of an isometry** of twisted spaces are bounded with all derivatives. -/
theorem IsIsometry.isBoundedFunction_frameMatrix (i j : Fin 4) :
    IsBoundedFunction X.frame fun x => frameMatrix X.isLocalFrameOn e' x i j := by
  have hj := h.isFrameIdentification
  -- the torus ends of the other space
  have hΨ : IsEndSystem (fun x => Y.time (φ x)) fun k => (Y.ends k).map (e := e') hj.symm
      (fun g y _ => h.symm_smul g y) fun _ _ _ => mem_univ _ :=
  { contMDiff := Y.isEndSystem.contMDiff.comp φ.contMDiff
    smul := fun g x => by rw [h.map_smul, Y.isEndSystem.smul]
    height := fun k t x ht => (congrArg Y.time (φ.apply_symm_apply _)).trans
      (Y.isEndSystem.height k t x ht)
    exists_eq := fun x hx => by
      obtain ⟨k, y, hy⟩ := Y.isEndSystem.exists_eq (φ x) hx
      exact ⟨k, y, (congrArg φ.symm hy).trans (φ.symm_apply_apply x)⟩
    disjoint := fun k l t x y ht hk => Y.isEndSystem.disjoint k l t x y ht (φ.symm.injective hk)
    isCompact_le := fun R =>
      φ.toHomeomorph.isClosedEmbedding.isCompact_preimage (Y.isEndSystem.isCompact_le R) }
  exact PropertyP.isBoundedFunction_frameMatrix (hf := he')
    (fun x => (Matrix.mem_specialOrthogonalGroup_iff.1 (h.mem x)).1) (fun i j k =>
      (X.isEndSystem.hasTranslations X.isLocalFrameOn).isBoundedFunction X.isLocalFrameOn
        (X.isEndSystem.isCompact_le 1) (contMDiff_structureFunction X.isLocalFrameOn i j k)
          fun σ hσ x hx => (hσ.structureFunction_eq hx i j k).symm) (fun i j k =>
      (hΨ.hasTranslations he').isBoundedFunction he' (hΨ.isCompact_le 1)
        (contMDiff_structureFunction he' i j k)
          fun σ hσ x hx => (hσ.structureFunction_eq hx i j k).symm) i j

/-- **Isometries preserve the number of solutions.** -/
theorem IsIsometry.number_eq (ht' : IsTwist e' pairTwist) (hX : X.IsConnected) (hY : Y.IsConnected)
    (hs : ∀ x, Y.complexField (φ x) =
      quaternionTurn (frameMatrix X.isLocalFrameOn e' x) (X.complexField x))
    {l : List (Place X.toPiece)} {l' : List (Place Y.toPiece)} (hl : IsSeparated l)
    (hl' : IsSeparated l')
    (hll : List.Forall₂ (Place.IsImage (X := X.toPiece) (Y := Y.toPiece) φ) l l')
    (hind : X.HasIndex (2 * l.length)) : number Y l' = number X l := by
  obtain ⟨A₀, hA₀, hind⟩ := hind
  have hR := h.isBoundedFunction_frameMatrix he'
  obtain ⟨S, hS⟩ := h.exists_pushLp X.isTwist ht' fun i j =>
    isBoundedFunction_valueTurn X.isLocalFrameOn hR i j
  obtain ⟨T, hT⟩ := h.exists_pushJets he' X.isTwist ht' Y.isLocalFrameOn hR
  obtain ⟨T₀, hT₀⟩ := h.exists_isCountData he' ht' isCompact_empty (fun x _ => h.mem x) fun x => by
    rw [(Matrix.mem_specialOrthogonalGroup_iff.1 (h.mem x)).2]
    exact one_pos
  obtain ⟨κ, _, P, C, hC, -, -, hr, -⟩ := exists_isCountData_off hX hl isCompact_empty
    (fun _ _ h => h) (by
      have := hX.preconnectedSpace_carrier
      rw [compl_empty]
      exact isPreconnected_univ) (fun _ => disjoint_empty _) hA₀ hind T₀
  obtain ⟨P', hP, hsupp, hdom⟩ := h.exists_isPushedTerm X.isTwist ht' he' Y.isLocalFrameOn hR P
  have hC' := hT₀ (finCongr hll.length_eq.symm) (fun i => hll.get _ _) hC hr
    (hdom hC.hasCompactDomain) hsupp (fun hA ha i x => hP.deriv_eq i x hA ha)
    ((h.isInGeneralPosition_push he' X.isTwist ht' hT hS hP Y.isTwist hC.isAdmissible
      hC.isInGeneralPosition).reindex _)
  obtain ⟨K₀, hK₀⟩ := X.exists_isEmbedded
  obtain ⟨N, hN⟩ := X.exists_structureFunction_le
  rw [hC'.number_eq (hC.isAdmissible.push h.toIsFrameDiffeo X.isLocalFrameOn he' hsupp) hY hl',
    ← hC.insertionCount_eq hX hl]
  exact h.insertionCount_push he' X.isTwist ht' hT hS hP Y.isTwist hC.isAdmissible
    hA₀.isConnection X.isComplexField Y.isComplexField hs hK₀ X.denseRange_smoothJet
    hC.hasCompactDomain X.isExhaustion hN hA₀.exists_norm_le

omit h he' in
/-- **Only the frame and the complex structure on forms matter** for the number of solutions. -/
theorem IsFrameDiffeo.number_eq (h : IsFrameDiffeo (Fin 2 → ℤˣ) X.frame Y.frame φ)
    (hX : X.IsConnected) (hY : Y.IsConnected)
    (hs : ∀ x, Y.complexField (φ x) = X.complexField x) {l : List (Place X.toPiece)}
    {l' : List (Place Y.toPiece)} (hl : IsSeparated l) (hl' : IsSeparated l')
    (hll : List.Forall₂ (Place.IsImage (X := X.toPiece) (Y := Y.toPiece) φ) l l')
    (hind : X.HasIndex (2 * l.length)) : number Y l' = number X l := by
  have h1 : ∀ x, frameMatrix X.isLocalFrameOn X.frame x = 1 := fun x =>
    frameMatrix_eq X.isLocalFrameOn fun i => by simp [Matrix.one_apply]
  have h2 : ∀ s, quaternionTurn 1 s = s := fun s => by
    ext <;> simp [quaternionTurn, selfDualTurn, minor, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three, Matrix.one_apply]
  exact IsIsometry.number_eq ⟨h, fun x => h1 x ▸ one_mem _⟩ X.isLocalFrameOn X.isTwist hX hY
    (fun x => by rw [hs, h1, h2]) hl hl' hll hind

end FurtherProofs.PropertyP
