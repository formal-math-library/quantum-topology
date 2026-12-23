import Canon.Analysis.CStarAlgebra.Representation
import Canon.Lemmas.Links.Proofs.QuantumGroup.FreeOrthogonalCup
import Canon.Lemmas.QuantumGroup.FreeOrthogonal.Generated
import Canon.Lemmas.QuantumGroup.Haar.Existence
import Canon.QuantumGroup.Woronowicz

/-!
# The vacuum vector of a free orthogonal quantum group

The Hilbert space `FreeOrth.GNSHilbert D` is the completion of the formal combinations of words in
the entries of the fundamental matrix, for the form given by the Temperley–Lieb expectation. The
algebra `A_o(F)` acts on it, and `FreeOrth.gnsOne D` is the vector of the empty word. This is the
GNS representation of the Haar state.

## Main results

* `Published.Links.FreeOrthogonalVacuum.isGNSTriple_gnsOne`: the vector of the empty word is the
  cyclic vector of a GNS triple of the Haar state.
-/

namespace Published.Links.FreeOrthogonalVacuum

open FreeOrth CompactMatrixQuantumGroup FreeOrthogonalCup

variable {n : ℕ} {D : CupData n}

/-- The vectors of the words are obtained from the vector of the empty word. -/
theorem exists_apply_gnsOne {A : Type*} [CStarAlgebra A] {u : Matrix (Fin n) (Fin n) A}
    {π : A →⋆ₐ[ℂ] (GNSHilbert D →L[ℂ] GNSHilbert D)} (hπ : ∀ a b, π (u a b) = gnsMat D a b)
    (x : GNSPre D) : ∃ b, π b (gnsOne D) = (x : GNSHilbert D) := by
  induction x using GNSPre.induction with
  | zero => exact ⟨0, by simp [UniformSpace.Completion.coe_zero]⟩
  | add x y hx hy =>
    obtain ⟨a, ha⟩ := hx
    obtain ⟨b, hb⟩ := hy
    exact ⟨a + b, by simp [ha, hb, UniformSpace.Completion.coe_add]⟩
  | symbol s p =>
    exact ⟨s • wordPow u p.1 p.2.1 p.2.2, by
      rw [map_smul, _root_.smul_apply, map_power_gnsOne hπ, UniformSpace.Completion.coe_smul]
      rfl⟩

/-- The vector state of the empty word is the Haar state. -/
theorem inner_gnsOne_eq {G : CompactMatrixQuantumGroup.{0} n}
    {π : G.carrier →⋆ₐ[ℂ] (GNSHilbert D →L[ℂ] GNSHilbert D)}
    (hπ : ∀ a b, π (G.fund a b) = gnsMat D a b) (hG : IsTLModel D G.fund)
    (hstar : ∀ i j, star (G.fund i j) ∈ Submodule.span ℂ
      (Set.range fun p : Fin n × Fin n ↦ G.fund p.1 p.2))
    {h : G.carrier →ₗ[ℂ] ℂ} (hh : IsHaarState G.comul h) (a : G.carrier) :
    inner ℂ (gnsOne D) (π a (gnsOne D)) = h a := by
  obtain ⟨hs, L, R, hL, -, hinv⟩ := hh
  have hcont : Continuous h := AddMonoidHomClass.continuous_of_bound h 1 fun a => by
    rw [one_mul]
    exact hs.norm_apply_le a
  refine congrFun (Continuous.ext_on (f := fun a => inner ℂ (gnsOne D) (π a (gnsOne D)))
    (dense_wordSpan G hstar) (continuous_vectorFunctional G π _) hcont fun x hx => ?_) a
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨⟨k, I, J⟩, rfl⟩ := hx
    have h1 := congrArg h (sum_gnsState_smul_power hπ (hG.le_intertwiners k 0) I J)
    have h2 := congrArg (gnsState π) (hinv (wordPow G.fund k I J)).1
    rw [(IsCorepMat.wordPow (G := G) _).comul_apply, map_sum] at h2
    simp only [hL, map_sum, map_smul, gnsState_one, hs.apply_one, smul_eq_mul, mul_one] at h1 h2
    refine (h1.symm.trans (Eq.trans ?_ h2) : gnsState π _ = _)
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  | zero => simp
  | add x y _ _ hx hy => simp [inner_add_right, hx, hy]
  | smul c x _ hx => simp [inner_smul_right, hx]

/-- **The vacuum vector.** The algebra `A_o(F)` of a free orthogonal quantum group has a
representation on `FreeOrth.GNSHilbert D`, `D` the data of `F`, which with the vector
`FreeOrth.gnsOne D` is a GNS triple `StarAlgHom.IsGNSTriple` of the Haar state. -/
theorem isGNSTriple_gnsOne (D : CupData n) {h : (freeOrthogonal (param D)).carrier →ₗ[ℂ] ℂ}
    (hh : IsHaarState (freeOrthogonal (param D)).comul h) :
    ∃ π : (freeOrthogonal (param D)).carrier →⋆ₐ[ℂ] (GNSHilbert D →L[ℂ] GNSHilbert D),
      (∀ a b, π ((freeOrthogonal (param D)).fund a b) = gnsMat D a b) ∧
        π.IsGNSTriple h (gnsOne D) := by
  have : NeZero n := ⟨by
    rintro rfl
    simpa using D.trace_eq_one⟩
  have hF := (cupDataEquiv n D).2.1
  have hD : D.mat = (1 : ℂ) • ((param D : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ).transpose :=
    (one_smul ℂ _).symm
  obtain ⟨π, hπ⟩ := exists_gnsRep_freeOrthogonal D.beta_ne one_ne_zero hF hD
  have hG := isTLModel_freeOrthogonal D.beta_ne one_ne_zero hF hD
  refine ⟨π, hπ, inner_gnsOne_eq hπ hG (star_apply_mem_span (param D).isUnit
    (freeOrthogonal_fund_mul_scalar _)) hh, ?_⟩
  refine UniformSpace.Completion.denseRange_coe.mono ?_
  rintro _ ⟨x, rfl⟩
  exact exists_apply_gnsOne hπ x

end Published.Links.FreeOrthogonalVacuum
