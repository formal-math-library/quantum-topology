/-
Moving one arc of a framed graph.
-/
import Canon.Lemmas.FurtherTheory.GraphHQFT.FramedGraph

/-!
# Moving an arc of a framed graph

An arc of a framed graph may be replaced by another one that meets the other strata in the same
way.  If the framing is a continuous field on the whole manifold, a smooth family of such arcs is an
isotopy of framed graphs.

## Main definitions and results

* `FurtherTheory.GraphHQFT.FramedGraph.FitsAs`: a path that can take the place of an arc.
* `FurtherTheory.GraphHQFT.FramedGraph.FitsAs.of_local`: a path that differs from the arc only in a
  small open set.
* `FurtherTheory.GraphHQFT.FramedGraph.isotopic_replaceArc`: the isotopy.
-/

open Set Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherTheory.GraphHQFT.FramedGraph

variable {W : HQFT.Cobordism.{0} 2} {ι κ : Type} {Ω : FramedGraph W ι κ} {r : ι} {b : ℝ → W.W}

variable (Ω r b) in
/-- The path `b` can take the place of the arc `r` of the framed graph `Ω`. -/
structure FitsAs : Prop where
  contMDiffOn : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) ∞ b (Icc 0 1)
  injOn : InjOn b (Icc 0 1)
  ne_arc : ∀ r' ≠ r, ∀ τ ∈ Icc (0 : ℝ) 1, ∀ τ' ∈ Icc (0 : ℝ) 1, b τ ≠ Ω.arc r' τ'
  eq_coupon : ∀ c, ∀ τ ∈ Icc (0 : ℝ) 1, ∀ q ∈ couponSquare, b τ = Ω.coupon c q →
    (τ = 0 ∨ τ = 1) ∧ (q.2 = 0 ∨ q.2 = 1)
  mem_boundary_iff : ∀ τ ∈ Icc (0 : ℝ) 1, b τ ∈ (𝓡∂ (2 + 1)).boundary W.W ↔
    (τ = 0 ∨ τ = 1) ∧ ∀ c, b τ ∉ Ω.coupon c '' couponSquare
  notMem_boundaryPoints : ∀ τ ∈ Icc (0 : ℝ) 1, b τ ∉ boundaryPoints W
  linearIndependent : ∀ τ ∈ Icc (0 : ℝ) 1, LinearIndependent ℝ ![arcDeriv b τ, Ω.framing (b τ)]
  framing_tangent : ∀ τ ∈ Icc (0 : ℝ) 1, b τ ∈ (𝓡∂ (2 + 1)).boundary W.W →
    chartCoords (Ω.framing (b τ)) 0 = 0

/-- The velocity depends only on the path near the point. -/
theorem arcDeriv_congr {a b : ℝ → W.W} {τ : ℝ} (h : a =ᶠ[𝓝[Icc 0 1] τ] b)
    (hτ : τ ∈ Icc (0 : ℝ) 1) : chartCoords (arcDeriv a τ) = chartCoords (arcDeriv b τ) :=
  congrArg (fun L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin (2 + 1)) => L 1)
    (h.mfderivWithin_eq (h.self_of_nhdsWithin hτ))

/-- A path that differs from the arc `r` only near one end, where it stays in an open set `N` which
meets no other arc, can take the place of `r` if it can do so near this end. -/
theorem FitsAs.of_local {A : Set ℝ} {N : Set W.W} (hA : IsClosed A)
    (hs : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) ∞ b (Icc 0 1))
    (hb : ∀ τ ∈ Icc (0 : ℝ) 1, τ ∉ A → b τ = Ω.arc r τ)
    (hN : ∀ τ ∈ Icc (0 : ℝ) 1, b τ = Ω.arc r τ ∨ b τ ∈ N)
    (hr : ∀ τ ∈ Icc (0 : ℝ) 1, Ω.arc r τ ∈ N → τ ∈ A)
    (hne : ∀ r' ≠ r, ∀ τ ∈ Icc (0 : ℝ) 1, Ω.arc r' τ ∉ N)
    (hi : InjOn b (A ∩ Icc 0 1))
    (hc : ∀ τ ∈ A ∩ Icc (0 : ℝ) 1, ∀ c, ∀ q ∈ couponSquare, b τ = Ω.coupon c q →
      (τ = 0 ∨ τ = 1) ∧ (q.2 = 0 ∨ q.2 = 1))
    (hbd : ∀ τ ∈ A ∩ Icc (0 : ℝ) 1, b τ ∈ (𝓡∂ (2 + 1)).boundary W.W ↔
      (τ = 0 ∨ τ = 1) ∧ ∀ c, b τ ∉ Ω.coupon c '' couponSquare)
    (hp : ∀ τ ∈ A ∩ Icc (0 : ℝ) 1, b τ ∉ boundaryPoints W)
    (hl : ∀ τ ∈ A ∩ Icc (0 : ℝ) 1, LinearIndependent ℝ ![arcDeriv b τ, Ω.framing (b τ)])
    (ht : ∀ τ ∈ A ∩ Icc (0 : ℝ) 1, b τ ∈ (𝓡∂ (2 + 1)).boundary W.W →
      chartCoords (Ω.framing (b τ)) 0 = 0) : Ω.FitsAs r b where
  contMDiffOn := hs
  injOn τ hτ τ' hτ' he := by
    wlog hA' : τ' ∈ A → τ ∈ A generalizing τ τ'
    · push Not at hA'
      exact (this τ' hτ' τ hτ he.symm fun _ => hA'.1).symm
    by_cases h' : τ' ∈ A
    · exact hi ⟨hA' h', hτ⟩ ⟨h', hτ'⟩ he
    · rw [hb τ' hτ' h'] at he
      rcases hN τ hτ with h | h
      · exact (Ω.arc_injective r r τ hτ τ' hτ' (h ▸ he)).2
      · exact (h' (hr τ' hτ' (he ▸ h))).elim
  ne_arc r' hr' τ hτ τ' hτ' he := by
    rcases hN τ hτ with h | h
    · exact hr' (Ω.arc_injective r r' τ hτ τ' hτ' (h ▸ he)).1.symm
    · exact hne r' hr' τ' hτ' (he ▸ h)
  eq_coupon c τ hτ q hq he := by
    by_cases h : τ ∈ A
    · exact hc τ ⟨h, hτ⟩ c q hq he
    · exact Ω.arc_coupon r c τ hτ q hq (hb τ hτ h ▸ he)
  mem_boundary_iff τ hτ := by
    by_cases h : τ ∈ A
    · exact hbd τ ⟨h, hτ⟩
    · rw [hb τ hτ h]
      exact Ω.arc_mem_boundary_iff r τ hτ
  notMem_boundaryPoints τ hτ := by
    by_cases h : τ ∈ A
    · exact hp τ ⟨h, hτ⟩
    · rw [hb τ hτ h]
      exact Ω.arc_notMem_boundaryPoints r τ hτ
  linearIndependent τ hτ := by
    by_cases h : τ ∈ A
    · exact hl τ ⟨h, hτ⟩
    · have he : b =ᶠ[𝓝[Icc 0 1] τ] Ω.arc r := by
        filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
          (hA.isOpen_compl.mem_nhds h)] with τ' h₁ h₂ using hb τ' h₁ h₂
      have h₁ : chartCoords (arcDeriv b τ) = chartCoords (arcDeriv (Ω.arc r) τ) :=
        arcDeriv_congr he hτ
      have h₂ : chartCoords (Ω.framing (b τ)) = chartCoords (Ω.framing (Ω.arc r τ)) := by
        rw [hb τ hτ h]
      have h₃ : LinearIndependent ℝ ![chartCoords (arcDeriv (Ω.arc r) τ),
          chartCoords (Ω.framing (Ω.arc r τ))] := Ω.linearIndependent_arc r τ hτ
      rw [← h₁, ← h₂] at h₃
      exact h₃
  framing_tangent τ hτ := by
    by_cases h : τ ∈ A
    · exact ht τ ⟨h, hτ⟩
    · rw [hb τ hτ h]
      exact Ω.framing_tangent r τ hτ

open Classical in
/-- The framed graph with the path `b` in the place of the arc `r`. -/
def replaceArc (hV : Continuous fun x => (⟨x, Ω.framing x⟩ : TangentBundle (𝓡∂ (2 + 1)) W.W))
    (hb : Ω.FitsAs r b) : FramedGraph W ι κ where
  arc := Function.update Ω.arc r b
  coupon := Ω.coupon
  framing := Ω.framing
  contMDiffOn_arc r' := by
    rcases eq_or_ne r' r with rfl | h
    · simpa using hb.contMDiffOn
    · simpa [h] using Ω.contMDiffOn_arc r'
  contMDiffOn_coupon := Ω.contMDiffOn_coupon
  arc_injective r₁ r₂ τ hτ τ' hτ' he := by
    rcases eq_or_ne r₁ r with rfl | h <;> rcases eq_or_ne r₂ r₁ with rfl | h'
    · exact ⟨rfl, hb.injOn hτ hτ' (by simpa using he)⟩
    · exact (hb.ne_arc r₂ h' τ hτ τ' hτ' (by simpa [h'] using he)).elim
    · exact Ω.arc_injective _ _ τ hτ τ' hτ' (by simpa [h] using he)
    · rcases eq_or_ne r₂ r with rfl | h''
      · exact (hb.ne_arc r₁ h τ' hτ' τ hτ (by simpa [h] using he.symm)).elim
      · exact Ω.arc_injective _ _ τ hτ τ' hτ' (by simpa [h, h''] using he)
  coupon_injective := Ω.coupon_injective
  arc_coupon r' c τ hτ q hq he := by
    rcases eq_or_ne r' r with rfl | h
    · exact hb.eq_coupon c τ hτ q hq (by simpa using he)
    · exact Ω.arc_coupon r' c τ hτ q hq (by simpa [h] using he)
  arc_mem_boundary_iff r' τ hτ := by
    rcases eq_or_ne r' r with rfl | h
    · simpa using hb.mem_boundary_iff τ hτ
    · simpa [h] using Ω.arc_mem_boundary_iff r' τ hτ
  coupon_notMem_boundary := Ω.coupon_notMem_boundary
  arc_notMem_boundaryPoints r' τ hτ := by
    rcases eq_or_ne r' r with rfl | h
    · simpa using hb.notMem_boundaryPoints τ hτ
    · simpa [h] using Ω.arc_notMem_boundaryPoints r' τ hτ
  continuousOn_framing := hV.continuousOn
  linearIndependent_arc r' τ hτ := by
    rcases eq_or_ne r' r with rfl | h
    · rw [Function.update_self]
      exact hb.linearIndependent τ hτ
    · rw [Function.update_of_ne h]
      exact Ω.linearIndependent_arc r' τ hτ
  isPositiveFrame_coupon := Ω.isPositiveFrame_coupon
  framing_tangent r' τ hτ := by
    rcases eq_or_ne r' r with rfl | h
    · rw [Function.update_self]
      exact hb.framing_tangent τ hτ
    · rw [Function.update_of_ne h]
      exact Ω.framing_tangent r' τ hτ

@[simp]
theorem replaceArc_arc_self
    (hV : Continuous fun x => (⟨x, Ω.framing x⟩ : TangentBundle (𝓡∂ (2 + 1)) W.W))
    (hb : Ω.FitsAs r b) : (replaceArc hV hb).arc r = b := by
  simp [replaceArc]

theorem replaceArc_arc_of_ne
    (hV : Continuous fun x => (⟨x, Ω.framing x⟩ : TangentBundle (𝓡∂ (2 + 1)) W.W))
    (hb : Ω.FitsAs r b) {r' : ι} (h : r' ≠ r) : (replaceArc hV hb).arc r' = Ω.arc r' := by
  simp [replaceArc, h]

/-- **Moving an arc.**  A smooth family of paths that can take the place of an arc, starting with
the arc itself, is an isotopy of framed graphs. -/
theorem isotopic_replaceArc
    (hV : Continuous fun x => (⟨x, Ω.framing x⟩ : TangentBundle (𝓡∂ (2 + 1)) W.W))
    {a : ℝ → ℝ → W.W}
    (ha : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ (fun p : ℝ × ℝ => a p.1 p.2) (Icc 0 1 ×ˢ Icc 0 1))
    (h₀ : EqOn (a 0) (Ω.arc r) (Icc 0 1)) (h : ∀ u ∈ Icc (0 : ℝ) 1, Ω.FitsAs r (a u)) :
    Ω.Isotopic (replaceArc hV (h 1 (right_mem_Icc.2 zero_le_one))) := by
  refine .single ⟨fun u => replaceArc hV (h (projIcc 0 1 zero_le_one u) (Subtype.property _)),
    ⟨fun r' => ?_, fun c => ?_, ?_⟩, ⟨fun r' τ hτ => ?_, fun c q _ => rfl, fun x _ => rfl⟩,
    ⟨fun r' τ hτ => ?_, fun c q _ => rfl, fun x _ => rfl⟩⟩
  · rcases eq_or_ne r' r with rfl | hr
    · refine ha.congr fun p hp => ?_
      rw [replaceArc_arc_self, projIcc_of_mem _ hp.1]
    · refine ((Ω.contMDiffOn_arc r').comp (t := Icc 0 1) (f := fun p : ℝ × ℝ => p.2)
        contDiff_snd.contMDiff.contMDiffOn fun p hp => hp.2).congr fun p hp => ?_
      rw [replaceArc_arc_of_ne _ _ hr]
      rfl
  · exact (Ω.contMDiffOn_coupon c).comp (f := fun p : ℝ × ℝ × ℝ => p.2)
      contDiff_snd.contMDiff.contMDiffOn fun p hp => hp.2
  · exact (hV.comp continuous_snd).continuousOn
  · rcases eq_or_ne r' r with rfl | hr
    · rw [replaceArc_arc_self, projIcc_left, h₀ hτ]
    · rw [replaceArc_arc_of_ne _ _ hr]
  · rcases eq_or_ne r' r with rfl | hr
    · simp only [replaceArc_arc_self, projIcc_right]
    · simp only [replaceArc_arc_of_ne _ _ hr]

end FurtherTheory.GraphHQFT.FramedGraph
