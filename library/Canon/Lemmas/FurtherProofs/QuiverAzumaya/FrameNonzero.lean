/-
Invariants in the graded fibre over the frames of a stable point.
-/
import Canon.Lemmas.FurtherProofs.QuiverAzumaya.FrameFibre.Grading
import Canon.Lemmas.FurtherProofs.QuiverAzumaya.FrameInvariant
import Canon.Lemmas.FurtherProofs.QuiverAzumaya.FrameRegular
import Canon.Lemmas.FurtherProofs.QuiverAzumaya.FrameSection

/-!
# Existence of invariants

Over a stable point of the classical fibre there is a point of the framed quiver at which the new
arrows out of every old vertex form a basis.  There the left ideal of the lowest monomial contains a
vector on which the moment matrices at the old vertices are scalars.  Since the graded fibre maps
onto the fibre at this point with a section that commutes with these matrices, it has such a vector
too, and its homogeneous components are invariants.

* `FurtherProofs.QuiverAzumaya.IsFibre.exists_invariant`: the invariant at one point.
* `FurtherProofs.QuiverAzumaya.IsFrameFibre.exists_ne_bot`: the invariant in the graded fibre.
-/

noncomputable section

open QuantumGroup SourceTargetQuiver FurtherTheory.QuiverAzumaya
open MvPolynomial (C aeval aeval_X)

namespace FurtherProofs.QuiverAzumaya

/-- The sorted monomials with exponents below `ℓ` are not zero in a fibre. -/
theorem IsFibre.map_monomial_ne_zero {P : SourceTargetQuiver.{0, 0}} [DecidableEq P.I₀]
    [Fintype P.I₁] [LinearOrder P.I₁] {d : P.I₀ → ℕ} {q : ℂˣ} {ℓ : ℕ} {hℓ : Odd ℓ} {hℓ1 : 1 < ℓ}
    {hq : IsPrimitiveRoot (q : ℂ) ℓ} {T B : Type} [CommRing T] [Algebra ℂ T] [Nontrivial T] [Ring B]
    [Algebra ℂ B] [Algebra T B] {y : FramedCoordinateRing ℂ P d →ₐ[ℂ] T}
    {j : DetLocalizedQuantumQuiverAlgebra q P d →ₐ[ℂ] B} (h : IsFibre hℓ hℓ1 hq y j)
    {M : P.Entry d → ℕ} (hM : ∀ e, M e < ℓ) :
    j (monomial (DetLocalizedQuantumQuiverAlgebra.gen q P d) M) ≠ 0 :=
  h.linearIndependent.ne_zero fun e => ⟨M e, hM e⟩

/-- The components of an element of a left ideal that is killed by elements of degree zero are such
elements. -/
theorem decompose_mem_killedPart {κ B : Type} [Fintype κ] [DecidableEq κ] [Ring B] [Algebra ℂ B]
    {𝒜 : (κ → ℤ) → Submodule ℂ B} [GradedAlgebra 𝒜] {t : B} {m : κ → ℤ} (ht : t ∈ 𝒜 m) {S : Set B}
    (hS : ∀ σ ∈ S, σ ∈ 𝒜 0) {w : B} (hw : w ∈ Submodule.span B {t}) (hw' : ∀ σ ∈ S, σ * w = 0)
    (g : κ → ℤ) : (DirectSum.decompose 𝒜 w g : B) ∈ killedPart 𝒜 t S g := by
  refine ⟨SetLike.coe_mem _, ?_, fun σ hσ => ?_⟩
  · obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hw
    have h := DirectSum.coe_decompose_mul_add_of_right_mem 𝒜 (a := c) (i := g - m) ht
    rw [sub_add_cancel] at h
    rw [smul_eq_mul, h]
    exact Submodule.mem_span_singleton.2 ⟨_, rfl⟩
  · rw [← DirectSum.coe_decompose_mul_of_left_mem_zero 𝒜 (hS σ hσ), hw' σ hσ,
      DirectSum.decompose_zero, DirectSum.zero_apply, ZeroMemClass.coe_zero]

variable {Q : SourceTargetQuiver.{0, 0}} {d : Q.I₀ → ℕ} {v₀ : Q.I₀} [DecidableEq Q.I₀] {q : ℂˣ}
  {ℓ : ℕ} {ξ : Q.I₀ → ℂˣ}

/-- The corresponding scalars have the same `ℓ`-th powers. -/
theorem frameScalar_pow (hq : IsPrimitiveRoot (q : ℂ) ℓ) (v : Q.I₀) :
    (frameScalar v₀ q ξ v : ℂ) ^ ℓ = (ξ v : ℂ) ^ ℓ := by
  unfold frameScalar
  split_ifs
  · rw [Units.val_mul, mul_pow, Units.val_pow_eq_pow_val, pow_right_comm, hq.pow_eq_one, one_pow,
      one_mul]
  · rfl

variable [Fintype Q.I₀] [Fintype Q.I₁] [LinearOrder Q.I₁] [LinearOrder (Frame d)] {hℓ : Odd ℓ}
  {hℓ1 : 1 < ℓ} {hq : IsPrimitiveRoot (q : ℂ) ℓ}

/-- **A fibre over a point at which the new arrows form bases has invariants** in the left ideal of
the lowest monomial. -/
theorem IsFibre.exists_invariant {T B : Type} [CommRing T] [Algebra ℂ T] [Nontrivial T] [Ring B]
    [Algebra ℂ B] [Algebra T B]
    {y : FramedCoordinateRing ℂ (frameQuiver d v₀) (frameDim d v₀) →ₐ[ℂ] T}
    {j : DetLocalizedQuantumQuiverAlgebra q (frameQuiver d v₀) (frameDim d v₀) →ₐ[ℂ] B}
    (h : IsFibre hℓ hℓ1 hq y j)
    (hmono : ∀ v, StrictMono fun i : Fin (d v) => (some ⟨v, i⟩ : Frame d))
    (hμ : ∀ v i k, y (FramedCoordinateRing.momentMap ℂ (frameQuiver d v₀) _ (Sum.inl v) i k) =
      algebraMap ℂ T (if i = k then (ξ v : ℂ) ^ ℓ else 0))
    (hΦ : ∀ (v : Q.I₀) (i k : Fin (d v)), y (FramedCoordinateRing.gen ℂ (frameQuiver d v₀) _
      (.inl (frame d v₀ (some ⟨v, k⟩))) i (0 : Fin 1)) = if i = k then 1 else 0) :
    ∃ w ∈ Submodule.span B {j (lowestMonomial _ (frame d v₀) q ℓ)}, w ≠ 0 ∧ ∀ v i k,
      j (DetLocalizedQuantumQuiverAlgebra.momentMap q (frameQuiver d v₀) (frameDim d v₀)
        (Sum.inl v) i k) * w = algebraMap ℂ B (if i = k then (ξ v : ℂ) else 0) * w := by
  let M := Submodule.span B {j (lowestMonomial (frameDim d v₀) (frame d v₀) q ℓ)}
  let := Module.compHom M j.toRingHom
  have hs : ∀ a (m : M), ((a • m : M) : B) = j a * m := fun _ _ => rfl
  have h0 : j (lowestMonomial (frameDim d v₀) (frame d v₀) q ℓ) ≠ 0 :=
    h.map_monomial_ne_zero fun e => by dsimp only; split_ifs <;> omega
  have : Nontrivial M := ⟨⟨_, Submodule.mem_span_singleton_self _⟩, 0, fun h' =>
    h0 (congrArg Subtype.val h')⟩
  obtain ⟨w, hw, hwμ⟩ := exists_invariant_of_frames (M := M) (hℓ := hℓ) (hℓ1 := hℓ1) (hq := hq)
    (ξ := ξ) hmono
    (fun v i k m => Subtype.ext <| by
      rw [hs, hs, h.frobenius, hμ, h.algebraMap_algebraMap, j.commutes])
    (fun v i k m => Subtype.ext <| by
      rw [hs, h.frobenius, hΦ]
      split_ifs
      · rw [map_one, one_mul]
      · rw [map_zero, zero_mul]; rfl)
  refine ⟨w, w.2, fun h' => hw (Subtype.ext h'), fun v i k => ?_⟩
  rw [← hs, hwμ, hs, j.commutes]

variable {B : Type} [Ring B] [Algebra ℂ B]
  [Algebra (MvPolynomial (FramePlace (frameDim d v₀) (frame d v₀)) ℂ) B]
  {𝒜 : (Frame d → ℤ) → Submodule ℂ B} [GradedAlgebra 𝒜]
  {y : FramedCoordinateRing ℂ (frameQuiver d v₀) (frameDim d v₀) →ₐ[ℂ]
      MvPolynomial (FramePlace (frameDim d v₀) (frame d v₀)) ℂ}
  {j : DetLocalizedQuantumQuiverAlgebra q (frameQuiver d v₀) (frameDim d v₀) →ₐ[ℂ] B}
  {x : FramedCoordinateRing ℂ Q d →ₐ[ℂ] ℂ}

set_option backward.isDefEq.respectTransparency false in
/-- **In some degree there are invariants**: the point at which the new arrows out of the old
vertices form bases has some, and they come from the graded fibre. -/
theorem IsFrameFibre.exists_ne_bot (h : IsFrameFibre hℓ hℓ1 hq x 𝒜 y j)
    (hmono : ∀ v, StrictMono fun i : Fin (d v) => (some ⟨v, i⟩ : Frame d))
    (hx : ∀ z ∈ reductionFibre ℓ ξ, x z = 0) (hs : FramedCoordinateRing.IsStablePoint 0 x) :
    ∃ a, frameInvariants ℓ 𝒜 j ξ a ≠ ⊥ := by
  obtain ⟨b, hb⟩ := h.exists_mul_lowestMonomial_mul hx
  let u : FramePlace (frameDim d v₀) (frame d v₀) → ULift.{0} ℂ := fun p =>
    p.1.elim 0 fun i => if (p.2.1 : ℕ) = i.2 then 1 else 0
  obtain ⟨y₁, h₁, h₂, h₃, h₄, -⟩ := exists_extendPoint (v₀ := v₀)
    ((Algebra.ofId ℂ (ULift.{0} ℂ)).comp x) u
  obtain ⟨B₁, _, _, _, j₁, hj₁⟩ := exists_isFibre hℓ hℓ1 hq y₁
  have hy₁ : (aeval u).comp y = y₁ := framed_algHom_ext fun a i k => by
    rw [AlgHom.comp_apply]
    rcases a with a | a <;> induction a using Lex.rec with | _ a => ?_ <;> rcases a with e | c
    · refine (congrArg _ (h.old (.inl e) i k)).trans (Eq.trans ?_ (h₁ (.inl e) i k).symm)
      exact (aeval u).commutes _
    · refine (congrArg _ (h.isFramePoint.up c i k)).trans (Eq.trans ?_ (h₂ c i k).symm)
      exact aeval_X _ _
    · refine (congrArg _ (h.old (.inr e) i k)).trans (Eq.trans ?_ (h₁ (.inr e) i k).symm)
      exact (aeval u).commutes _
    · refine (congrArg _ (h.isFramePoint.down c i k)).trans (Eq.trans ?_ (h₃ c i k).symm)
      exact map_zero _
  obtain ⟨π, hπj, -, hπ, -⟩ := h.isFibre.exists_map hj₁ (aeval u) hy₁
    fun r => ⟨C r.down, (aeval u).commutes r.down⟩
  obtain ⟨w₁, hw₁, hw0, hwμ⟩ := hj₁.exists_invariant (ξ := frameScalar v₀ q ξ) hmono
    (fun v i k => by rw [h₄, frameScalar_pow hq, ← apply_momentMap hx]; rfl)
    (fun v i k => by
      rw [h₂]
      exact if_congr Fin.val_inj rfl rfl)
  let := Module.compHom B j.toRingHom
  have hsmul : ∀ a (m : B), a • m = j a * m := fun _ _ => rfl
  obtain ⟨s, hs₁, hs₂, hs₃⟩ := exists_section_of_frames (M := B) hx hs hj₁ h₁ h₃
    (fun v i k m => by
      rw [hsmul, hsmul, h.isFibre.frobenius, h.moment, apply_momentMap hx,
        j.commutes, ← h.isFibre.algebraMap_algebraMap]
      rfl)
    π.toRingHom.toAddMonoidHom hπ
    (fun c m => by
      rw [hsmul, j.commutes, ← Algebra.smul_def]
      exact map_smul π c m)
    (fun v i k m => by
      rw [hsmul, ← hπj]
      exact map_mul π _ _)
  obtain ⟨c₁, hc₁⟩ := Submodule.mem_span_singleton.1 hw₁
  let w := s w₁ * (b * j (lowestMonomial (frameDim d v₀) (frame d v₀) q ℓ))
  have hw : w ≠ 0 := fun hw => hw0 <| by
    have hπw : π (s w₁) = w₁ := hs₁ w₁
    rw [← map_zero π, ← hw, map_mul, hπw, ← hc₁, smul_eq_mul, mul_assoc, ← hπj, ← map_mul,
      ← mul_assoc, hb]
  obtain ⟨g, hg⟩ : ∃ g, (DirectSum.decompose 𝒜 w g : B) ≠ 0 := by
    by_contra! H
    refine hw ((DirectSum.decompose 𝒜).injective (DFinsupp.ext fun g => Subtype.ext ?_))
    rw [H, DirectSum.decompose_zero, DirectSum.zero_apply, ZeroMemClass.coe_zero]
  have hle : ∀ c, -(frameSize d v₀ c * (ℓ - 1 : ℕ) : ℤ) ≤ g c := fun c => by
    by_contra! hlt
    rw [← frameDim_mul_frameDim, Nat.cast_mul] at hlt
    exact hg ((Submodule.mem_bot ℂ).1
      (h.isFibre.eq_bot_of_lt h.gen_mem h.X_mem hlt ▸ SetLike.coe_mem _))
  refine ⟨fun c => (g c + frameSize d v₀ c * (ℓ - 1 : ℕ)).toNat, fun hbot => hg ?_⟩
  rw [← Submodule.mem_bot ℂ, ← hbot, frameInvariants]
  convert decompose_mem_killedPart h.lowestMonomial_mem ?_ ?_ ?_ g using 2
  · funext c
    have := hle c
    rw [Int.toNat_of_nonneg (by omega)]
    omega
  · rintro _ ⟨v, i, k, rfl⟩
    refine sub_mem (h.momentMap_mem _ _ _) ?_
    exact SetLike.algebraMap_mem_graded _ _
  · exact Submodule.mem_span_singleton.2 ⟨s w₁ * b, mul_assoc _ _ _⟩
  · rintro _ ⟨v, i, k, rfl⟩
    have hμ := hs₃ v i k w₁
    rw [hsmul, hwμ, ← Algebra.smul_def, hs₂, hsmul, j.commutes] at hμ
    rw [sub_mul, sub_eq_zero, ← mul_assoc, ← hμ, mul_assoc]

end FurtherProofs.QuiverAzumaya

end
