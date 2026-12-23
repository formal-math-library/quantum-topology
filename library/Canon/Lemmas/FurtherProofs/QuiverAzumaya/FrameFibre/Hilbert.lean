/-
The Hilbert function of the invariants of the fibre over all frames.
-/
import Canon.Lemmas.FurtherProofs.QuiverAzumaya.FrameFibre.Grading
import Canon.Lemmas.FurtherProofs.QuiverAzumaya.FrameHilbert
import Canon.Lemmas.FurtherProofs.QuiverAzumaya.FrameRegular

/-!
# The Hilbert function of the invariants over all frames

The fibre over all frames of a stable point is free over the polynomials in the coordinates of the
frames, and the projection to its fibre at the origin has a section that commutes with the moment
matrices.  So the invariants are free over these polynomials too.

## Main results

* `FurtherProofs.QuiverAzumaya.IsFrameFibre.exists_finrank_eq`: the dimensions of the invariants
  of all degrees.
-/

noncomputable section

open Matrix QuantumGroup SourceTargetQuiver FurtherTheory.QuiverAzumaya MvPolynomial

namespace FurtherProofs.QuiverAzumaya

variable {Q : SourceTargetQuiver.{0, 0}} {d : Q.I₀ → ℕ} {v₀ : Q.I₀} [DecidableEq Q.I₀]
  [Fintype Q.I₀] [Fintype Q.I₁] [LinearOrder Q.I₁] [LinearOrder (Frame d)] {q : ℂˣ} {ℓ : ℕ}
  {hℓ : Odd ℓ} {hℓ1 : 1 < ℓ} {hq : IsPrimitiveRoot (q : ℂ) ℓ} {B : Type} [Ring B] [Algebra ℂ B]
  [Algebra (MvPolynomial (FramePlace (frameDim d v₀) (frame d v₀)) ℂ) B]
  {𝒜 : (Frame d → ℤ) → Submodule ℂ B}
  {y : FramedCoordinateRing ℂ (frameQuiver d v₀) (frameDim d v₀) →ₐ[ℂ]
      MvPolynomial (FramePlace (frameDim d v₀) (frame d v₀)) ℂ}
  {j : DetLocalizedQuantumQuiverAlgebra q (frameQuiver d v₀) (frameDim d v₀) →ₐ[ℂ] B}
  {x : FramedCoordinateRing ℂ Q d →ₐ[ℂ] ℂ} {ξ : Q.I₀ → ℂˣ}

/-- **The Hilbert function of the invariants** is the one of a free module over the polynomials in
the coordinates of the frames. -/
theorem IsFrameFibre.exists_finrank_eq [GradedAlgebra 𝒜] (h : IsFrameFibre hℓ hℓ1 hq x 𝒜 y j)
    (hv₀ : 0 < d v₀) (hx : ∀ z ∈ reductionFibre ℓ ξ, x z = 0)
    (hs : FramedCoordinateRing.IsStablePoint 0 x) :
    ∃ (I : Type) (_ : Fintype I) (α : I → Frame d → ℕ),
      (∀ i c, α i c ≤ frameSize d v₀ c * (ℓ - 1)) ∧ ∀ a : Frame d → ℕ,
        Module.finrank ℂ (frameInvariants ℓ 𝒜 j ξ a) =
          ∑ i, ∏ c, powerCount (frameSize d v₀ c) ℓ (a c) (α i c) := by
  classical
  let J := FramePlace (frameDim d v₀) (frame d v₀)
  have hsc := h.isFibre.algebraMap_algebraMap
  have := h.isFibre.isScalarTower
  let b := Module.Basis.mk h.isFibre.linearIndependent h.isFibre.span.ge
  have hb : ∀ m, b m =
      j (monomial (DetLocalizedQuantumQuiverAlgebra.gen q _ _) fun e => (m e : ℕ)) :=
    Module.Basis.mk_apply _ _
  have hn : ∀ c, frameSize d v₀ c = Fintype.card {u : J // u.1 = c} := fun c => by
    rw [Fintype.card_congr (Equiv.sigmaSubtype c), Fintype.card_prod, Fintype.card_fin,
      Fintype.card_fin, frameDim_mul_frameDim]
  have hn0 : ∀ c, 0 < frameSize d v₀ c := fun c => by
    rcases c with _ | i
    · exact hv₀
    · exact i.2.pos
  have hI : ∀ r ∈ idealOfVars J ℂ, algebraMap (MvPolynomial J ℂ) B r ∈
      Submodule.span B (Set.range fun u => algebraMap (MvPolynomial J ℂ) B (X u)) := fun r hr => by
    induction hr using Submodule.span_induction with
    | mem r hr =>
      obtain ⟨u, rfl⟩ := hr
      exact Submodule.subset_span ⟨u, rfl⟩
    | zero =>
      rw [map_zero]
      exact zero_mem _
    | add a b _ _ ha hb =>
      rw [map_add]
      exact add_mem ha hb
    | smul a b _ hb =>
      rw [smul_eq_mul, map_mul]
      exact Submodule.smul_mem _ _ hb
  -- the section onto the fibre at the origin
  obtain ⟨s, hs0, hs1, hsS⟩ : ∃ s : B →ₗ[ℂ] B,
      (∀ u w, s (algebraMap (MvPolynomial J ℂ) B (X u) * w) = 0) ∧
      (∀ w, w - s w ∈
        Submodule.span B (Set.range fun u => algebraMap (MvPolynomial J ℂ) B (X u))) ∧
      ∀ v i k w, s (j (DetLocalizedQuantumQuiverAlgebra.momentMap q (frameQuiver d v₀)
        (frameDim d v₀) (Sum.inl v) i k) * w) = j (DetLocalizedQuantumQuiverAlgebra.momentMap q
          (frameQuiver d v₀) (frameDim d v₀) (Sum.inl v) i k) * s w := by
    let g := Ideal.Quotient.mkₐ ℂ (idealOfVars J ℂ)
    obtain ⟨B₀, _, _, _, j₀, h₀⟩ := exists_isFibre hℓ hℓ1 hq (g.comp y)
    obtain ⟨π, hπj, hπr, hπs, hπ0⟩ := h.isFibre.exists_map h₀ g rfl
      (Ideal.Quotient.mkₐ_surjective _ _)
    let := Module.compHom B j.toRingHom
    have hD : ∀ (a : DetLocalizedQuantumQuiverAlgebra q (frameQuiver d v₀) (frameDim d v₀)) (w : B),
      a • w = j a * w := fun _ _ => rfl
    have hDc : ∀ (c : ℂ) (w : B), algebraMap ℂ
        (DetLocalizedQuantumQuiverAlgebra q (frameQuiver d v₀) (frameDim d v₀)) c • w = c • w :=
      fun c w => by rw [hD, AlgHom.commutes, Algebra.smul_def]
    obtain ⟨s, hs, hsc', hsμ⟩ := exists_section_of_frames (M := B) hx hs h₀
      (fun a i k => by
        rw [AlgHom.comp_apply, h.old]
        exact g.commutes _)
      (fun c i k => by rw [AlgHom.comp_apply, h.isFramePoint.down, map_zero])
      (fun v i k w => by
        rw [hDc, hD, h.isFibre.frobenius, h.moment, Algebra.smul_def, ← hsc]
        exact congrArg (fun c => algebraMap (MvPolynomial J ℂ) B (C c) * w)
          (apply_momentMap hx v i k))
      π.toAddMonoidHom hπs (fun c w => by
        rw [hDc]
        exact map_smul π c w) fun v i k w => by
        rw [hD]
        exact (map_mul π _ _).trans (congrArg (· * π w) (hπj _))
    refine ⟨{ toFun := fun w => s (π w)
              map_add' := fun w w' => by rw [map_add, map_add]
              map_smul' := fun c w => by rw [map_smul, hsc', hDc, RingHom.id_apply] },
      fun u w => ?_, fun w => ?_, fun v i k w => ?_⟩
    · have hu : g (X u) = 0 := Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span ⟨u, rfl⟩)
      show s (π _) = 0
      rw [map_mul, hπr, hu, map_zero, zero_mul, map_zero]
    · refine Submodule.span_le.2 ?_ ((hπ0 (w - s (π w))).1 ?_)
      · rintro _ ⟨r, hr, rfl⟩
        exact hI r (Ideal.Quotient.eq_zero_iff_mem.1 hr)
      · rw [map_sub, sub_eq_zero]
        exact (hs (π w)).symm
    · show s (π _) = _
      rw [map_mul, hπj]
      exact hsμ v i k _
  refine exists_finrank_eq_sum_powerCount hℓ.pos (fun u : J => u.1) 𝒜 h.X_mem b
    (fun m => ∑ e, (m e : ℕ) • letterDegree (frame d v₀) e.1)
    (fun m => by rw [hb]; exact map_monomial_mem h.gen_mem _) (frameSize d v₀) hn hn0
    (fun m c => ?_) h.lowestMonomial_mem (h.exists_mul_lowestMonomial_mul hx) ?_ s hs0 hs1 ?_
  · refine (abs_sum_smul_letterDegree_le m c).trans_eq ?_
    rw [← Nat.cast_mul, frameDim_mul_frameDim]
  · rintro _ ⟨v, i, k, rfl⟩
    refine sub_mem (h.momentMap_mem _ i k) ?_
    exact SetLike.algebraMap_mem_graded 𝒜 _
  · rintro _ ⟨v, i, k, rfl⟩ w
    rw [sub_mul, sub_mul, map_sub, hsS, ← Algebra.smul_def, map_smul, Algebra.smul_def]

end FurtherProofs.QuiverAzumaya

end
