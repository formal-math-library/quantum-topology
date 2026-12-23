/-
The degrees of the parts and of the leading entries, in the names of the labels of the knot.
-/
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.LevelSource
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.TwistedLeadDegrees

/-!
# The degrees at a level, in the labels of the knot

With the labels moved by a constant `C₀` and the copies named modulo `P k = q m`, where `P = |n|`,
the entries from one label into one name have one degree, whatever is added on each name.  When
two shifts differ along the parts of the labels near zero by these degrees, as do those of the
grading of a level, the matched generators of one class of the first pair have one degree above
their generators.

## Main results

* `KnotFloer.SurgeryFormula.IsTwistedSystem.exists_levelPart`: one degree from a label to a name.
* `KnotFloer.SurgeryFormula.IsTwistedSystem.exists_levelLead`: one degree for each class.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Function Manifold3 Manifold3.TunnelFilling FloerAnalysis FloerAnalysis.Surgery
  FurtherProofs.RationalSurgery.FloerAnalysis.Surgery FloerAnalysis.Weighted HeegaardFloer
  HeegaardFloer.CurveFamily
open FloerAnalysis.Degeneration (Gen)

noncomputable section

namespace FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

open _root_.KnotFloer.SurgeryFormula
open FurtherProofs.RationalSurgery

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace E3 Y] {K₀ : Knot.Link (𝓡 3) Y 1}
  {t : ℕ} {T : Knot.Tube K₀} {φT : Fin t → E3 → Y} {S : Type} [TopologicalSpace S]
  [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] {ι : S → Y} {F : WindingFrame S (t + 1)}
  {a₀ δ₀ : ℝ} {σ : ℝ × ℝ → ℝ} {q : ℕ} {n : ℤ} {m a : ℕ} {ε b c η φ : ℝ} {γ δ : Circle → S}
  {Hb : Fin (t + 1) → ℝ → ℝ} {M : Fin (t + 1) → ℝ × ℝ → ℝ} {R : ℝ × ℝ → ℝ} {Hγ Hδ : ℝ → ℝ}

namespace IsTwistedSystem

variable (D : IsTwistedSystem T φT ι F a₀ δ₀ σ q n m a ε b c η φ γ δ) (hM : F.IsBandLifts Hb M)
  (hγ : IsFractionalLift F a₀ δ₀ q n ε b (fun j θ => b + turnLevel q n ε j θ) γ (M F.μ) R Hγ)
  (hδ : IsFractionalLift F a₀ δ₀ q (n + q * m) ε (b + c) (twistLevel q n m a ε (b + c)) δ
    (M F.μ) R Hδ)
  {p : S} (hp : ∀ i, p ∉ circleSet (families F φ γ δ i))
  (Δ : MultiAnalyticData (D.quadruple p hp))
  {Jab Jbc Jac : ℝ → ∀ x : SymmetricProductSpace S (t + 1),
    TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) x}
  {L : ℂ → ∀ x : SymmetricProductSpace S (t + 1),
    TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) x}
  {τ : ℝ} (hL : IsTriangleFamily (range ∘ (D.quadruple p hp).curve 0)
    (range ∘ (D.quadruple p hp).curve 2) (range ∘ (D.quadruple p hp).curve 3) Δ.marked
    Δ.nearDiagonal Δ.metric Jab Jbc Jac τ L)
  [NeZero m] {N : ℕ}
  {J₁ J₂ J₃ J₄ J₅ : ℝ → ∀ x : SymmetricProductSpace S (t + 1),
    TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) x}
  {L₁ L₃ L₄ : ℂ → ∀ x : SymmetricProductSpace S (t + 1),
    TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) x}
  {Jr : ℝ × ℂ → ∀ x : SymmetricProductSpace S (t + 1),
    TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) x}
  {θ : Fin q → Gen (shiftedFamily F φ γ) (fractionalFamily F δ)}
  (h : TwistedInputs N m F.lower (shiftedFamily F φ γ) (fractionalFamily F δ) F.core
    (twistedPoints F p) J₁ J₂ J₃ J₄ J₅ L₁ L L₃ L₄ Jr θ D.secondCorner)
  {wt : Gen F.lower F.core × Fin q → ZMod m}
  (hwt : ∀ v k, wt (v, k) = ((a + F.coreGrading Hb v.1 : ℤ) : ZMod m))
  {B : ℤ} (hB : HasRadiusBound F δ p N B) (hright : B + 2 * |n| < m - a - 1)
  {C : ℤ} (hC : ∀ v : Gen F.lower F.core, |F.coreGrading Hb v.1| ≤ C) (hn : n ≠ 0) {A : ℤ}
  {K : ℤ} (hlo : A - K * (n + q * m) ≤ -(q * (B + 1 + C)))
  (hhi : q * (B + |n| * (B + 2) + (m - a - 1) * (B + 1) + C + a + 1) ≤ A + K * (n + q * m))
  (hbig : |n| * (K + 1) < q * m)
  {M₂ : ↥(torus (range ∘ F.lower) ∩ torus (range ∘ fractionalFamily F δ)) → ℤ}
  {Me : ↥(torus (range ∘ F.lower) ∩ torus (range ∘ F.core)) → ℤ}
  (hleft : B < a + 1) (hA : A ≤ -(q * (1 + B + C)))
  (hA' : q * (m + B + 2 * |n| + C) ≤ A + 2 * (n + q * m))
  (g₂ : ∀ x x' (φ' : WhitneyClass (torus (range ∘ F.lower))
    (torus (range ∘ fractionalFamily F δ)) x.1 x'.1) (μ k : ℤ),
    IsMaslovIndex (range ∘ F.lower) (range ∘ fractionalFamily F δ) φ' μ →
      IsClassMultiplicity (range ∘ F.lower) (range ∘ fractionalFamily F δ) p φ' k →
        M₂ x - M₂ x' = μ - 2 * k)
  (g₃ : ∀ x x' (φ' : WhitneyClass (torus (range ∘ F.lower))
    (torus (range ∘ F.core)) x.1 x'.1) (μ k : ℤ),
    IsMaslovIndex (range ∘ F.lower) (range ∘ F.core) φ' μ →
      IsClassMultiplicity (range ∘ F.lower) (range ∘ F.core) p φ' k →
        Me x - Me x' = μ - 2 * k)
  (hband : ∀ (j : Fin (t + 1)) (r : ℝ × ℝ), |r.2| ≤ 1 / 2 → F.band j r ≠ p)
  (hspan : ∀ ℓ : C(Circle, S), ∃ i j : Fin (t + 1) → ℤ, ∀ f : C(S, Circle),
    Circle.degree (f.comp ℓ) =
      ∑ k, i k * Circle.degree (f.comp ⟨F.lower k, F.isCurveFamily_lower.continuous k⟩) +
        ∑ k, j k * Circle.degree (f.comp ⟨F.core k, F.isCurveFamily_core.continuous k⟩))
  (hprod : ∀ w v, v = w ∨ v = w - 1 → ∃ Δa Δb Δc,
    HasArcs (shiftedFamily F φ γ) (fractionalFamily F δ) F.core p (D.firstCorner (n * w)).1
      (D.secondCorner (D.windowResidue v)).1 (D.thirdCorner (D.windowResidue v)).1 Δa Δb Δc 0 ∧
    Δb F.μ = cornerAngles F a₀ δ₀ q m a c φ w F.μ - secondAngles F a₀ q v F.μ ∧
    Δc F.μ = coreAngles F q n m a ε (b + c) v F.μ - (b + slotLevel q ε (n * v)) -
      (m * (w - 1) : ℤ) * (2 * π))
  {P k : ℕ} (hqm : q * m = P * k) (C₀ : ℤ)

include hM hγ hδ Δ hL h hwt hB hright hC hn hlo hhi hbig g₂ g₃ hband hspan hprod

include hleft hA hA' in
/-- **One degree from a label to a name**, whatever is added on each name. -/
theorem exists_levelPart (σQ : ZMod (P * k) → ℤ) (l : ℤ) (u₀ : ZMod (P * k)) :
    ∃ e, ∀ x (u : (Gen F.lower F.core × Fin q) × ZMod m), ∀ j < (N : ℤ),
      coefficientsInto (secondMap N m F.lower (fractionalFamily F δ) F.core
        (twistedPoints F p) L D.secondCorner) wt x u j ≠ 0 →
      levelLabel q (n + q * m) A (fractionalFamily F δ) (familyLifts F M Hδ) x.1 + C₀ = l →
      shiftedCopy hqm C₀ u = u₀ →
      Me u.1.1 + σQ (shiftedCopy hqm C₀ u) = M₂ x + 2 * j + e := by
  obtain ⟨t₀, rfl⟩ := ZMod.intCast_surjective u₀
  obtain ⟨r, hr⟩ := D.exists_secondMap_degree hM hγ hδ hp Δ hL h hwt hB hright hC hn hlo hhi hbig
    hleft hA hA' g₂ g₃ hband hspan hprod (M₂ := M₂) (Me := Me) (l - C₀)
    ((t₀ - C₀ : ℤ) : ZMod (q * m))
  refine ⟨r + σQ t₀, fun x u j hj hne hlab hcopy => ?_⟩
  rw [hr x u j hj hne (by omega) ((shiftedCopy_eq_iff hqm C₀ u _).1 (by simpa using hcopy)), hcopy]
  ring

variable {M₁ : ↥(torus (range ∘ F.lower) ∩ torus (range ∘ shiftedFamily F φ γ)) → ℤ}
  (g₁ : ∀ x x' (φ' : WhitneyClass (torus (range ∘ F.lower))
    (torus (range ∘ shiftedFamily F φ γ)) x.1 x'.1) (μ k : ℤ),
    IsMaslovIndex (range ∘ F.lower) (range ∘ shiftedFamily F φ γ) φ' μ →
      IsClassMultiplicity (range ∘ F.lower) (range ∘ shiftedFamily F φ γ) p φ' k →
        M₁ x - M₁ x' = μ - 2 * k)
  {σQ : ZMod (P * k) → ℤ} {ρ : ℤ → ℤ} {ρQ : ZMod (P * k) → ℤ} {Kj : ℤ}
  (hρ : ∀ l, |l - C₀| ≤ Kj → ∀ (u₀ : ZMod (P * k)) (e : ℤ),
    (∀ x (u : (Gen F.lower F.core × Fin q) × ZMod m), ∀ j < (N : ℤ),
      coefficientsInto (secondMap N m F.lower (fractionalFamily F δ) F.core
        (twistedPoints F p) L D.secondCorner) wt x u j ≠ 0 →
      levelLabel q (n + q * m) A (fractionalFamily F δ) (familyLifts F M Hδ) x.1 + C₀ = l →
      shiftedCopy hqm C₀ u = u₀ →
      Me u.1.1 + σQ (shiftedCopy hqm C₀ u) = M₂ x + 2 * j + e) →
    (u₀ = (l : ZMod (P * k)) ∨ u₀ = ((l + n : ℤ) : ZMod (P * k))) → e + ρQ u₀ = ρ l - 1)
  (hKA : A ≤ -Kj) (hKA' : Kj < A + (n + q * m)) (hP : n.natAbs = P)
  (hcore : Nonempty (Gen F.lower F.core))
  {X : Type*} {g : X → Gen F.lower (fractionalFamily F δ)}
  {src : X → Gen F.lower (shiftedFamily F φ γ)}
  (hsrc : ∀ x, ∃ j : ℤ, |j| ≤ Kj ∧
    DegreeAt F.lower (shiftedFamily F φ γ) (fractionalFamily F δ) p F.μ
      (fun w => (D.firstCorner (n * w)).1) (fun w => cornerAngles F a₀ δ₀ q m a c φ w F.μ)
      (update (fun k s => M k (s, translateHeight s)) F.μ Hδ) q
      (fun w => (n + q * m) * (w - 1)) M₁ (g x).1 j (M₁ (src x)))

include g₁ hρ hKA hKA' hP hcore hsrc in
/-- **One degree for each class** of the first pair: the grading of a matched generator moved by
the shift of its label, less that of its generator. -/
theorem exists_levelLead :
    ∃ d : ZMod P → ℤ, ∀ x,
      M₂ (g x) +
          ρ (levelLabel q (n + q * m) A (fractionalFamily F δ) (familyLifts F M Hδ) (g x).1 + C₀) =
        M₁ (src x) + d ((levelLabel q (n + q * m) A (fractionalFamily F δ) (familyLifts F M Hδ)
          (g x).1 + C₀ : ℤ) : ZMod P) := by
  subst hP
  obtain ⟨d, hd⟩ := D.exists_lead_degree hM hγ hδ hp Δ hL h hwt hB hright hC hn hlo hhi hbig
    g₂ g₃ hband hspan hprod g₁ (ρ := fun l => ρ (l + C₀))
    (ρQ := fun u => σQ (ZMod.ringEquivCongr hqm u + C₀) + ρQ (ZMod.ringEquivCongr hqm u + C₀))
    (fun l hl s hs r hr => by
      have hs' : ((s : ℤ) : ZMod (n.natAbs * k)) = 0 ∨ ((s : ℤ) : ZMod (n.natAbs * k)) = n := by
        rcases hs with rfl | rfl
        · exact .inl Int.cast_zero
        · refine .inr ?_
          rw [Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_natCast, ← Nat.cast_mul, hqm,
            ZMod.natCast_self, add_zero]
      set u₀ : ZMod (n.natAbs * k) := ((l + s + C₀ : ℤ) : ZMod (n.natAbs * k)) with hu₀
      have he := hρ (l + C₀) (by rwa [add_sub_cancel_right]) u₀ (r + σQ u₀)
        (fun x u j hj hne hlab hcopy => by
          rw [hr x u j hj hne (by omega) ((shiftedCopy_eq_iff hqm C₀ u _).1 hcopy), hcopy]
          ring)
        (hs'.imp (fun e => by simp [hu₀, e]) fun e => by simp [hu₀, e, add_right_comm])
      rw [map_intCast, show ((l + s : ℤ) : ZMod (n.natAbs * k)) + (C₀ : ZMod (n.natAbs * k)) = u₀ by
        simp [hu₀]]
      linarith) hKA hKA' hcore hsrc
  refine ⟨fun i => d (i - C₀), fun x => ?_⟩
  rw [hd x]
  simp

end IsTwistedSystem

end FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

end
