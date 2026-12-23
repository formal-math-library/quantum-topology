/-
Cutting diagrams on a manifold along levels of a function.
-/
import Canon.Lemmas.FurtherProofs.BlobGluing.GluedTerms
import Canon.Lemmas.FurtherProofs.PLTopology.Proofs.FieldLevels

/-!
# Cutting diagrams along levels

A configuration of blobs with a field that splits along it is glued from two such configurations on
the parts of the manifold below and above almost every level that crosses none of the blobs.

## Main results

* `FurtherProofs.BlobGluing.exists_isMeagre_isGlued`
* `FurtherProofs.BlobGluing.IsGlued.assoc`: gluing three parts.
-/

open PLBlob PLTopology SystemOfFields Set
open scoped Manifold

noncomputable section

namespace FurtherProofs.BlobGluing

variable {n : ℕ} {S : SystemOfFields (n + 1)} {X Y W : Manifold (n + 1)}

/-- The part below a level of a configuration with a field. -/
theorem exists_isMeagre_isCut_restrict {d : Finset (Blob W) × S.Field W} (hd : S.IsCut d.1 d.2)
    {f : W → ℝ} (hf : PL.IsPLMap 𝓘(ℝ, ℝ) f) : ∃ T : Set ℝ, IsMeagre T ∧ ∀ t ∉ T,
      ∀ {L : Manifold (n + 1)} {i : L → W} (hi : IsPart i), IsPiece i {x | f x ≤ t} →
        ∃ a : Finset (Blob L) × S.Field L, S.Restricts i d.2 a.2 ∧ S.IsCut a.1 a.2 ∧
          (∀ s : Blob L, s ∈ a.1 ↔ s.push hi ∈ d.1) ∧
            ∀ b ∈ d.1, (∀ y, f (b.map y) ≤ t) → ∃ s : Blob L, s.push hi = b := by
  classical
  obtain ⟨M, h, m, hm, hQ⟩ := hd
  obtain ⟨T, hT, h₁⟩ := exists_isMeagre_splits_restrict S h hm hf
  refine ⟨T, hT, fun t ht L i hi hit => ?_⟩
  obtain ⟨L', a', s', l, m', -, -, hl, -, hs', hparts⟩ := h₁ t ht L i hit
  have hpre : ∀ s : Blob L, s ∈ d.1.preimage (Blob.push hi) (Blob.push_injective hi).injOn ↔
      s.push hi ∈ d.1 := fun s => Finset.mem_preimage
  refine ⟨(_, l), hl, ⟨L', s', m', hs', fun s hs => ?_⟩, hpre, fun b hb hbt => ?_⟩
  · have hs := (hpre s).1 hs
    obtain ⟨q, hq, hqs⟩ := hparts _ _ (hQ _ hs) fun x => by
      rw [Blob.map_push]
      exact hit.range_eq.subset (mem_range_self _)
    have h1 : s.map = q ∘ s.pushHomeo hi := funext fun x => hit.injective
      ((hqs _).trans (congrFun (Blob.map_comp_pushHomeo hi s) x)).symm
    exact h1 ▸ hasPart_comp_homeo hq _
  · obtain ⟨q, hq, hqb⟩ := hparts _ _ (hQ b hb) hbt
    obtain ⟨s, e, he⟩ := Blob.exists_of_isPart b.isBall_ball (⟨L', s', hq⟩ : IsPart q)
    refine ⟨s, (Blob.push_eq_iff hi).2 ⟨e, ?_⟩⟩
    rw [← he, ← Function.comp_assoc]
    exact congrArg (· ∘ e) (funext hqb).symm

/-- **Cutting along a level.** -/
theorem exists_isMeagre_isGlued {d : Finset (Blob W) × S.Field W} (hd : S.IsCut d.1 d.2) {f : W → ℝ}
    (hf : PL.IsPLMap 𝓘(ℝ, ℝ) f) : ∃ T : Set ℝ, IsMeagre T ∧ ∀ t ∉ T,
      (∀ b ∈ d.1, (∀ y, f (b.map y) ≤ t) ∨ ∀ y, t ≤ f (b.map y)) →
        ∀ {X Y : Manifold (n + 1)} {i : X → W} {j : Y → W} (hi : IsPart i) (hj : IsPart j),
          IsPiece i {x | f x ≤ t} → IsPiece j {x | t ≤ f x} →
            ∃ a b, IsGlued hi hj a b d ∧ S.IsCut a.1 a.2 ∧ S.IsCut b.1 b.2 := by
  have hneg : PL.IsPLMap 𝓘(ℝ, ℝ) fun x => -f x := IsPL.comp (Q := (univ : Set ℝ))
    (R := (univ : Set ℝ)) (g := fun y => ⟨-y.1, mem_univ _⟩) (f := fun x => ⟨f x, mem_univ _⟩)
      (isPL_of_affine (by fun_prop) (-AffineMap.id ℝ ℝ) fun y => by simp) hf
  obtain ⟨T, hT, h₁⟩ := exists_isMeagre_isCut_restrict hd hf
  obtain ⟨T', hT', h₂⟩ := exists_isMeagre_isCut_restrict hd hneg
  refine ⟨T ∪ Neg.neg ⁻¹' T', hT.union
    (hT'.preimage_of_isOpenMap continuous_neg (Homeomorph.neg ℝ).isOpenMap),
    fun t ht hdt X Y i j hi hj hit hjt => ?_⟩
  obtain ⟨a, ha, hac, had, hai⟩ := h₁ t (fun h => ht (.inl h)) hi hit
  obtain ⟨b, hb, hbc, hbd, hbj⟩ := h₂ (-t) (fun h => ht (.inr h)) hj (by simpa using hjt)
  refine ⟨a, b, ⟨ha, hb, fun s => ⟨fun hs => ?_, ?_⟩⟩, hac, hbc⟩
  · rcases hdt s hs with h | h
    · obtain ⟨s, rfl⟩ := hai _ hs h
      exact .inl ⟨s, (had s).2 hs, rfl⟩
    · obtain ⟨s, rfl⟩ := hbj _ hs fun y => neg_le_neg (h y)
      exact .inr ⟨s, (hbd s).2 hs, rfl⟩
  · rintro (⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩)
    exacts [(had s).1 hs, (hbd s).1 hs]

section Assoc

variable {X₁ X₂ X₃ X₁₂ X₂₃ : Manifold (n + 1)} {i₁ : X₁ → X₁₂} {i₂ : X₂ → X₁₂} {i₁₂ : X₁₂ → W}
  {i₃ : X₃ → W} {j₂ : X₂ → X₂₃} {j₃ : X₃ → X₂₃} {j₁ : X₁ → W} {j₂₃ : X₂₃ → W}
  {hi₁ : IsPart i₁} {hi₂ : IsPart i₂} {hi₁₂ : IsPart i₁₂} {hi₃ : IsPart i₃} {hj₁ : IsPart j₁}
  {hj₂ : IsPart j₂} {hj₃ : IsPart j₃} {hj₂₃ : IsPart j₂₃}
  {a₁ : Finset (Blob X₁) × S.Field X₁} {a₂ : Finset (Blob X₂) × S.Field X₂}
  {a₃ : Finset (Blob X₃) × S.Field X₃} {a₁₂ : Finset (Blob X₁₂) × S.Field X₁₂}
  {a₂₃ : Finset (Blob X₂₃) × S.Field X₂₃} {d : Finset (Blob W) × S.Field W}

/-- **Gluing three parts.** -/
theorem IsGlued.assoc (h : IsGlued hi₁ hi₂ a₁ a₂ a₁₂) (h' : IsGlued hi₁₂ hi₃ a₁₂ a₃ d)
    (h'' : IsGlued hj₂ hj₃ a₂ a₃ a₂₃) (h₁ : i₁₂ ∘ i₁ = j₁) (h₂ : i₁₂ ∘ i₂ = j₂₃ ∘ j₂)
    (h₃ : i₃ = j₂₃ ∘ j₃) (hd : S.Restricts j₂₃ d.2 a₂₃.2) : IsGlued hj₁ hj₂₃ a₁ a₂₃ d := by
  subst h₁ h₃
  refine ⟨S.restricts_comp h'.left h.left, hd, fun t => ?_⟩
  have key : ∀ s : Blob X₂, (s.push hi₂).push hi₁₂ = (s.push hj₂).push hj₂₃ := fun s => by
    rw [Blob.push_push, Blob.push_push]
    congr
  rw [h'.mem_iff]
  constructor
  · rintro (⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩)
    · rcases (h.mem_iff s).1 hs with ⟨b, hb, rfl⟩ | ⟨b, hb, rfl⟩
      · exact .inl ⟨b, hb, (Blob.push_push ..).symm⟩
      · exact .inr ⟨_, (h''.mem_iff _).2 (.inl ⟨b, hb, rfl⟩), (key b).symm⟩
    · exact .inr ⟨_, (h''.mem_iff _).2 (.inr ⟨s, hs, rfl⟩), Blob.push_push ..⟩
  · rintro (⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩)
    · exact .inl ⟨_, (h.mem_iff _).2 (.inl ⟨s, hs, rfl⟩), Blob.push_push ..⟩
    · rcases (h''.mem_iff s).1 hs with ⟨b, hb, rfl⟩ | ⟨b, hb, rfl⟩
      · exact .inl ⟨_, (h.mem_iff _).2 (.inr ⟨b, hb, rfl⟩), key b⟩
      · exact .inr ⟨b, hb, (Blob.push_push ..).symm⟩

end Assoc

end FurtherProofs.BlobGluing

end
