/-
Split circles with generators of even degree.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.EvenSlice
import Canon.Lemmas.FurtherProofs.SplitCircles.Floer

/-!
# Even slices for split circles

Let the regular part of a closed orbifold of dimension three be a torus times the line, without the
boundaries of `n` discs in a row.  For each metric and each isomorphic bundle there are data of
instanton homology with a small perturbation and with `2 ^ n` generators, which have even degree.

## Main result

* `FurtherProofs.Orbifold.QuaternionBundle.IsSplit.exists_isEven`
-/

open scoped Manifold Quaternion
open Set

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace SplitCircles

variable {Z : Type} [TopologicalSpace Z] [T2Space Z] [CompactSpace Z] [ConnectedSpace Z]
  [OrbifoldSpace (𝓡 3) Z] [IsInvolutive (𝓡 3) Z] {T₀ T : MetricFrame (𝓡 3) Z 3}
  {F₀ : QuaternionBundle T₀} {F : QuaternionBundle T} {K : Set ℝ} {r R : ℝ}
  {q : ℝ × ℝ × ℝ → RegularPart (𝓡 3) Z} {U : ℝ × ℝ × ℝ → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}

/-- **Even slices** for split circles, with any metric. -/
theorem QuaternionBundle.IsSplit.exists_isEven (hK : IsRow K r R) (h : F₀.IsSplit (discs K r) q U)
    (hZ : IsSlight (𝓡 3) (regular : Set (Cover (𝓡 3) Z))ᶜ) {w : Z → PiLp 2 fun _ : Fin 3 => ℝ}
    (hw : (MetricBundle.trivial T₀ ℝ).forms.IsSmooth w) (hw0 : ∀ x, w x ≠ 0)
    (hT : T₀.IsPositive T (.refl Z)) {V : Z → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
    (hV : ∀ x p q, V x (p * q) = V x p * V x q)
    (hF : F₀.IsCovered F.toMetricBundle (.refl Z) V) {η : ℝ} (hη : 0 < η) :
    ∃ (N : FloerSlice) (S : letI := borel Z; haveI : BorelSpace Z := ⟨rfl⟩; SliceTerm F),
      N.datum = { Slice := Z, frame := T, bundle := F, term := S } ∧ N.datum.term.bound ≤ η ∧
        N.IsEven ∧ Nat.card N.Generator = 2 ^ (K ∩ Ico 0 (2 * Real.pi)).ncard := by
  obtain ⟨N, S, s, hN, hS, hs⟩ :=
    h.exists_floerSlice_of_isCovered hK hZ hw hw0 hT hV hF (Real.toNNReal_pos.2 hη)
  obtain ⟨δ, hδ⟩ :=
    N.datum.exists_isIndexDegree N.isRegular N.isLocallyDouble.hasIndexStep dvd_rfl
  obtain ⟨M, hM, hM'⟩ := N.exists_isEven hδ fun x y => ⟨_, hs δ hδ x y⟩
  have := (hK.finite_inter_Ico 0 (2 * Real.pi)).to_subtype
  refine ⟨M, S, hM.trans hN, ?_, hM', ?_⟩
  · rw [hM]
    exact (NNReal.coe_le_coe.2 hS).trans_eq (Real.coe_toNNReal η hη.le)
  · have h1 : Nat.card M.datum.CriticalClass = Nat.card N.datum.CriticalClass := by rw [hM]
    have := Fintype.ofFinite ↥(K ∩ Ico 0 (2 * Real.pi))
    refine h1.trans ((Nat.card_congr s).trans ?_)
    rw [Nat.card_eq_fintype_card, Fintype.card_set, ← Nat.card_eq_fintype_card,
      Nat.card_coe_set_eq]

end FurtherProofs.Orbifold
