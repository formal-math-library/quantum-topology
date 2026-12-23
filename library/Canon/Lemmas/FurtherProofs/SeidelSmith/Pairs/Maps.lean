import Canon.Lemmas.FurtherProofs.SeidelSmith.Pairs.Steps

/-!
# Other marks

## Main definitions and results

* `SeidelSmith.MarkedPair.map`: the pair with a function of its mark.
* `SeidelSmith.MarkedPair.IsSame.map`: pairs that are connected stay so.
-/

open Set EmbeddedKahler FurtherTheory.SymplecticKhovanov
open scoped ContDiff Manifold

namespace SeidelSmith

variable {T T' : Type}

/-- The pair with a function of its mark. -/
def MarkedPair.map (f : T → T') (P : MarkedPair T) : MarkedPair T' where
  dim := P.dim
  space := P.space
  topologicalSpace := P.topologicalSpace
  chartedSpace := P.chartedSpace
  isManifold := P.isManifold
  path := P.path
  fst := P.fst
  snd := P.snd
  degree := P.degree
  mark := f ∘ P.mark

section Pairs

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {d n : ℕ}
  {η : E → E [⋀^Fin d]→ₗ[ℂ] ℂ} {Y A B : Set E} {a b : E → ℝ} {v : E → T}

theorem IsPairOf.map {P : MarkedPair T} (h : IsPairOf n η Y A a B b v P) (f : T → T') :
    IsPairOf n η Y A a B b (fun y => f (v y)) (P.map f) := by
  obtain ⟨hY, hB, h⟩ := h
  exact .mk hY hB h

/-- Regular pairs with a function of a mark. -/
theorem IsPairOf.exists_map {f : T → T'} {P : MarkedPair T'}
    (h : IsPairOf n η Y A a B b (fun y => f (v y)) P) :
    ∃ Q, IsPairOf n η Y A a B b v Q ∧ Q.map f = P := by
  obtain ⟨hY, hB, h⟩ := h
  exact ⟨_, .mk hY hB h, rfl⟩

end Pairs

variable [NormedAddCommGroup T] [NormedSpace ℝ T] [NormedAddCommGroup T'] [NormedSpace ℝ T']

/-- **Pairs that are connected stay so** with a smooth function of their marks. -/
theorem MarkedPair.IsSame.map {S : Set T} {S' : Set T'} {P Q : MarkedPair T} {c : ℤ}
    (h : P.IsSame S Q c) {f : T → T'} (hf : ContDiff ℝ ∞ f) (hS : MapsTo f S S') :
    (P.map f).IsSame S' (Q.map f) c := by
  induction h with
  | symm _ ih => exact ih.symm
  | trans _ _ ih ih' => exact ih.trans ih'
  | isotopy hY h h' hL hv hv' =>
    exact .isotopy hY h h' hL (hf.contMDiff.comp hv) fun p => hS (hv' p)
  | diffeomorph h h' e hO hJ h₀ h₁ hO₀ hO₁ hc hc' hdeg hv hv' =>
    exact .diffeomorph h h' e hO hJ h₀ h₁ hO₀ hO₁ hc hc' hdeg (hf.contMDiff.comp hv)
      fun p => hS (hv' p)
  | transport h e hJ hdeg hv hv' =>
    exact .transport h e hJ hdeg (hf.contMDiff.comp hv) fun p => hS (hv' p)
  | core h h' hc hJ hν hπ hV hA hB hdeg hv hv' =>
    exact .core h h' hc hJ hν hπ hV hA hB hdeg (hf.contMDiff.comp hv) fun p => hS (hv' p)

end SeidelSmith
