/-
Transport of framings to complex linear maps.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.Comparable
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.ComplexClasses
import Canon.Lemmas.FurtherProofs.SingularSigns.ReadComplex
import Canon.Lemmas.FurtherProofs.SingularSigns.ReadTransport

/-!
# Transport to complex linear maps

Let a family of maps start at a given one and end at a complex linear one, and let the maps be
realised by operators between Banach spaces which differ by limits of operators of finite rank.
Then a framing of the first map and a complex framing of the last one differ by the complex sign of
the former.  So this sign is the same for all such families.

## Main definition

* `FloerAnalysis.Orientation.Realisation.IsPathToComplex`: the families.

## Main results

* `FloerAnalysis.Orientation.Realisation.IsPathToComplex.transportSign_iff`: the complex sign.
* `FloerAnalysis.Orientation.Realisation.IsPathToComplex.exists_transportSign_iff`: **two
  families.**
-/

open Set Filter SingularInstanton
open FurtherProofs.InstantonKnot (IsOperatorClass Orients complexSigns comparable
  isOperatorClass_of_isFredholm self_mem_comparable sub_mem_of_mem_comparable)
open FurtherProofs.PropertyP (IsAlmostComplex approximable)

noncomputable section

namespace FloerAnalysis.Orientation.Realisation

variable {U T : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup T] [Module ℝ T] {W E : Type*}
  [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup E] [NormedSpace ℝ E]
  {U0 : Submodule ℝ U} {T0 : Submodule ℝ T} {Q0 Q₁ : Set (U → ℝ)} {R : Realisation U0 T0 Q0 W E}
  {N : Seminorm ℝ U0} {N' : Seminorm ℝ T0} {D D' : ℝ → U → T} {L L' : ℝ → W →L[ℝ] E}
  {J : W →L[ℝ] W} {J' : E →L[ℝ] E}

variable (R N N' D L J J') in
/-- The operators `L t` realise the maps `D t`, differ by limits of operators of finite rank and
gain regularity, and the last one is complex linear. -/
structure IsPathToComplex : Prop where
  realises (t : ℝ) : t ∈ Icc (0 : ℝ) 1 → R.Realises (D t) (L t)
  continuousOn : ContinuousOn L (Icc 0 1)
  hasGain : R.HasGain N N' (𝓟 (Icc (0 : ℝ) 1)) D
  sub_mem (t : ℝ) : t ∈ Icc (0 : ℝ) 1 → L t - L 0 ∈ approximable W E
  comm : L 1 ∘L J = J' ∘L L 1

variable [CompleteSpace W] [CompleteSpace E] {I : U → U} {I' : T → T} {f g g' : Border U T} {s : ℤ}
  (hJ : J ∘L J = -.id ℝ W) (hJ' : J' ∘L J' = -.id ℝ E)
  (hI : ∀ u : U0, ∃ v : U0, (v : U) = I u ∧ R.emb v = J (R.emb u))
  (hI' : ∀ v : T0, ∃ w : T0, (w : T) = I' v ∧ R.tgt w = J' (R.tgt v))
  (hQ₁ : R.AreControlled N Q₁) (hs : ∀ u : U0, (∀ q ∈ Q₁, q u = 0) → u = 0)
  (hL : (L 0).IsFredholm) (hf : f.IsFraming (D 0) U0 T0 Q₁)
include hL

private theorem isOperatorClass_comparable : IsOperatorClass (comparable (L 0)) :=
  isOperatorClass_of_isFredholm sub_mem_of_mem_comparable (self_mem_comparable (L 0)) hL

/-- All operators are Fredholm operators if the first one is. -/
theorem IsPathToComplex.isFredholm (h : R.IsPathToComplex N N' D L J J') {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : (L t).IsFredholm :=
  (isOperatorClass_comparable hL).isFredholm (h.sub_mem t ht)

include hJ hJ'

/-- The complex signs of the operators which differ from the first one by limits of operators of
finite rank. -/
private theorem IsPathToComplex.orients_complexSigns (h : R.IsPathToComplex N N' D L J J') :
    IsOperatorClass (comparable (L 0)) ∧ Orients (comparable (L 0)) (complexSigns J J') := by
  have h𝒟 := isOperatorClass_comparable hL
  have hc : IsAlmostComplex J J' (L 1) := by
    rw [IsAlmostComplex, h.comm, sub_self]
    exact zero_mem _
  exact ⟨h𝒟, h𝒟.orients_complexSigns hJ hJ' fun S hS => hc.of_sub_mem
    (sub_mem_of_mem_comparable (h.sub_mem 1 (right_mem_Icc.2 zero_le_one)) hS)⟩

include hI hI' hQ₁ hs hf

/-- **The transported sign** of a framing and a complex framing is the complex sign of the
former. -/
theorem IsPathToComplex.transportSign_iff (h : R.IsPathToComplex N N' D L J J')
    (hg : g.IsComplexFraming (D 1) I I' U0 T0 Q₁) :
    TransportSign D U0 T0 Q₁ f g s ↔ R.HasReadSign (L 0) (complexSigns J J') f s := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  obtain ⟨h𝒟, hσ⟩ := h.orients_complexSigns hJ hJ' hL
  have hg1 := hasReadSign_complexSigns hJ hJ' h.comm hI hI' (h.realises 1 h1)
    (h.isFredholm hL h1) hg
  obtain ⟨S, hS, -⟩ := (h.realises 0 h0).exists_reads hL hf ⊥
  have hS' : R.HasReadSign (L 0) (complexSigns J J') f (complexSigns J J' S) := ⟨S, hS, rfl⟩
  obtain ⟨k, l, ψ, Q, M, rfl, -, hb⟩ := hg
  rw [transportSign_iff_of_hasReadSign h.realises h.continuousOn hQ₁ hs h.hasGain h𝒟 hσ h.sub_mem
    hS' hg1 hf.2.1 hb.2.1, mul_one]
  exact ⟨fun e => e ▸ hS', fun e => e.eq hS' (h.realises 0 h0) hσ (self_mem_comparable _)
    (fun q hq => (hQ₁ q hq).1) hf.2.1⟩

/-- **Two families** of maps with the same start and complex linear ends transport a framing to
complex framings with one sign, which is the same for both. -/
theorem IsPathToComplex.exists_transportSign_iff (h : R.IsPathToComplex N N' D L J J')
    (h' : R.IsPathToComplex N N' D' L' J J') (hD : D' 0 = D 0) (hLL : L' 0 = L 0)
    (hg : g.IsComplexFraming (D 1) I I' U0 T0 Q₁)
    (hg' : g'.IsComplexFraming (D' 1) I I' U0 T0 Q₁) : ∃ s₀ : ℤ, (s₀ = 1 ∨ s₀ = -1) ∧
      ∀ s, (TransportSign D U0 T0 Q₁ f g s ↔ s = s₀) ∧
        (TransportSign D' U0 T0 Q₁ f g' s ↔ s = s₀) := by
  have h0 := h.realises 0 (left_mem_Icc.2 zero_le_one)
  obtain ⟨h𝒟, hσ⟩ := h.orients_complexSigns hJ hJ' hL
  obtain ⟨S, hS, -⟩ := h0.exists_reads hL hf ⊥
  have hS' : R.HasReadSign (L 0) (complexSigns J J') f (complexSigns J J' S) := ⟨S, hS, rfl⟩
  have hs' (s : ℤ) : R.HasReadSign (L 0) (complexSigns J J') f s ↔ s = complexSigns J J' S :=
    ⟨fun e => e.eq hS' h0 hσ (self_mem_comparable _) (fun q hq => (hQ₁ q hq).1) hf.2.1,
      fun e => e ▸ hS'⟩
  refine ⟨complexSigns J J' S, Int.isUnit_iff.1 (.of_mul_eq_one _ (hσ.mul_self
    (hS.corner_eq ▸ self_mem_comparable _) hS.isInvertible)), fun s => ⟨?_, ?_⟩⟩
  · rw [h.transportSign_iff hJ hJ' hI hI' hQ₁ hs hL hf hg, hs']
  · rw [h'.transportSign_iff hJ hJ' hI hI' hQ₁ hs (hLL ▸ hL) (hD ▸ hf) hg', hLL, hs']

end FloerAnalysis.Orientation.Realisation
