/-
The labelled side of the twisted triangle of a level, in the labels of the knot.
-/
import Canon.Lemmas.FloerAnalysis.CONT.Transport.Diagram
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.LevelLabels

/-!
# The labelled side of a level

The classes of the first pair are told apart by `-q` times the label, moved by a constant `C₀`
(`q` times the shift of the Alexander grading), modulo `|n|`.  When the number of turns is a
multiple of `|n|` the names of the copies modulo `q m` are names modulo `|n|` times a number, and
below a level the second map goes from the label into its copy from one bound on and into that of
the label moved by `n` below another, all keeping the class.

## Main definitions

* `KnotFloer.SurgeryFormula.shiftedCopy`: the name of a copy, moved and read modulo a product.

## Main results

* `KnotFloer.SurgeryFormula.IsTwistedSystem.surgeryLabel_of_count`: discs of the first pair.
* `KnotFloer.SurgeryFormula.IsTwistedSystem.shiftedCopy_leads`: the classes of the leading
  entries.
* `KnotFloer.SurgeryFormula.IsTwistedSystem.shiftedCopy_of_secondMap`: the two copies, seen from
  the bound of a lower level.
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

section Names

variable {V : Type*} {q m P k : ℕ} (h : q * m = P * k) (c : ℤ)

/-- *The name of a copy* moved by `c`, read modulo `P * k = q * m`. -/
def shiftedCopy (u : (V × Fin q) × ZMod m) : ZMod (P * k) :=
  ZMod.ringEquivCongr h (residueCopy u.1.2 u.2) + c

/-- A name is a label moved exactly when the copy is that of the label. -/
theorem shiftedCopy_eq_iff (u : (V × Fin q) × ZMod m) (t : ℤ) :
    shiftedCopy h c u = ((t + c : ℤ) : ZMod (P * k)) ↔
      residueCopy u.1.2 u.2 = (t : ZMod (q * m)) := by
  rw [shiftedCopy, Int.cast_add, add_left_inj, ← map_intCast (ZMod.ringEquivCongr h),
    EquivLike.apply_eq_iff_eq]

/-- The residue of a name. -/
theorem cast_shiftedCopy (hP : P ∣ q * m) (u : (V × Fin q) × ZMod m) :
    (ZMod.cast (shiftedCopy h c u) : ZMod P) =
      ZMod.castHom hP (ZMod P) (residueCopy u.1.2 u.2) + c := by
  obtain ⟨E, hE⟩ := ZMod.intCast_surjective (residueCopy u.1.2 u.2)
  rw [(shiftedCopy_eq_iff h c u E).2 hE.symm, ← hE, map_intCast,
    ZMod.cast_intCast (dvd_mul_right P k)]
  push_cast
  rfl

end Names

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace E3 Y] {K : Knot.Link (𝓡 3) Y 1}
  {t : ℕ} {T : Knot.Tube K} {φT : Fin t → E3 → Y} {S : Type} [TopologicalSpace S]
  [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] {ι : S → Y} {F : WindingFrame S (t + 1)}
  {a₀ δ₀ : ℝ} {σ : ℝ × ℝ → ℝ} {q : ℕ} {n : ℤ} {m a : ℕ} {ε b c η φ : ℝ} {γ δ : Circle → S}
  {Hb : Fin (t + 1) → ℝ → ℝ} {M : Fin (t + 1) → ℝ × ℝ → ℝ} {R : ℝ × ℝ → ℝ} {Hγ Hδ : ℝ → ℝ}
  {P k : ℕ}

namespace IsTwistedSystem

variable (D : IsTwistedSystem T φT ι F a₀ δ₀ σ q n m a ε b c η φ γ δ)
  (hM : F.IsBandLifts Hb M)
  (hγ : IsFractionalLift F a₀ δ₀ q n ε b (fun j θ => b + turnLevel q n ε j θ) γ (M F.μ) R Hγ)
  (hδ : IsFractionalLift F a₀ δ₀ q (n + q * m) ε (b + c) (twistLevel q n m a ε (b + c)) δ
    (M F.μ) R Hδ)

include D hM hγ hδ

/-- **Discs of the first pair keep the label** modulo every divisor of the slope. -/
theorem surgeryLabel_of_count (hn : (P : ℤ) ∣ n) {p : S}
    {J : ℝ → ∀ x : SymmetricProductSpace S (t + 1),
      TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) x}
    {x y : Gen F.lower (shiftedFamily F φ γ)} {j : ℤ}
    (hne : DiscLevels.count F.lower (shiftedFamily F φ γ) p J x y j ≠ 0) :
    surgeryLabel P (shiftedFamily F φ γ) (update (fun k s => M k (s, shiftHeight φ s)) F.μ Hγ)
        y.1 =
      surgeryLabel P (shiftedFamily F φ γ) (update (fun k s => M k (s, shiftHeight φ s)) F.μ Hγ)
        x.1 := by
  obtain ⟨hl₂, -, -⟩ := isMeridianLift (φ := φ) (IsBandLifts.of_frame hM) hγ hδ
  obtain ⟨ψ⟩ : Nonempty (WhitneyClass (torus (range ∘ F.lower))
      (torus (range ∘ shiftedFamily F φ γ)) x.1 y.1) := by
    by_contra h
    refine hne ?_
    simp only [levelCount, diskCount]
    split_ifs
    · rfl
    · exact finsum_eq_zero_of_forall_eq_zero fun φ => absurd ⟨φ⟩ h
  refine surgeryLabel_eq_of_whitneyClass F.isCurveFamily_lower D.isCurveFamily_first F.map_lower
    hl₂.isLift hl₂.degree (fun i => ?_) ψ
  split_ifs
  · exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 hn
  · exact Int.cast_zero

variable [NeZero m] {N : ℕ} {p : S}
  {J₁ J₂ J₃ J₄ J₅ : ℝ → ∀ x : SymmetricProductSpace S (t + 1),
    TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) x}
  {L₁ L₂ L₃ L₄ : ℂ → ∀ x : SymmetricProductSpace S (t + 1),
    TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) x}
  {Jr : ℝ × ℂ → ∀ x : SymmetricProductSpace S (t + 1),
    TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) x}
  {θ' : Fin q → Gen (fractionalFamily F δ) F.core}
  (h : TwistedInputs N m F.lower (shiftedFamily F φ γ) (fractionalFamily F δ) F.core
    (twistedPoints F p) J₁ J₂ J₃ J₄ J₅ L₁ L₂ L₃ L₄ Jr
    (fun i : Fin q => D.firstCorner ((i : ℕ) : ℤ)) θ')
  (hqm : q * m = P * k) (C₀ : ℤ)

include h

/-- **The classes of the leading entries**, with the labels and names moved by `C₀`. -/
theorem shiftedCopy_leads (hn : (P : ℤ) ∣ n) (hm : P ∣ m) {A : ℤ}
    {g : Gen F.lower (shiftedFamily F φ γ) ⊕ (Gen F.lower F.core × Fin q) × ZMod m ≃
      Gen F.lower (fractionalFamily F δ)}
    {wt : Gen F.lower F.core × Fin q → ZMod m}
    (h₁ : ∀ x, coefficientsAt (firstMap N m F.lower (shiftedFamily F φ γ) (fractionalFamily F δ)
      (twistedPoints F p) L₁ fun i : Fin q => D.firstCorner ((i : ℕ) : ℤ)) x (g (Sum.inl x)) 0 = 1)
    (h₂ : ∀ u, coefficientsInto (secondMap N m F.lower (fractionalFamily F δ) F.core
      (twistedPoints F p) L₂ θ') wt (g (Sum.inr u)) u 0 = 1)
    (hcopies : ∀ x u, coefficientsInto (secondMap N m F.lower (fractionalFamily F δ) F.core
      (twistedPoints F p) L₂ θ') wt x u 0 ≠ 0 →
      residueCopy u.1.2 u.2 =
          (levelLabel q (n + q * m) A (fractionalFamily F δ) (familyLifts F M Hδ) x.1 :
            ZMod (q * m)) ∨
        residueCopy u.1.2 u.2 =
          (levelLabel q (n + q * m) A (fractionalFamily F δ) (familyLifts F M Hδ) x.1 :
            ZMod (q * m)) + n) :
    (∀ x, ((levelLabel q (n + q * m) A (fractionalFamily F δ) (familyLifts F M Hδ)
        (g (Sum.inl x)).1 + C₀ : ℤ) : ZMod P) =
      -((q : ZMod P) * surgeryLabel P (shiftedFamily F φ γ)
        (update (fun k s => M k (s, shiftHeight φ s)) F.μ Hγ) x.1) + C₀) ∧
    ∀ u, ((levelLabel q (n + q * m) A (fractionalFamily F δ) (familyLifts F M Hδ)
        (g (Sum.inr u)).1 + C₀ : ℤ) : ZMod P) = ZMod.cast (shiftedCopy hqm C₀ u) := by
  obtain ⟨e₁, e₂⟩ := D.residue_leads hM hγ hδ h hn hm h₁ h₂ hcopies
  exact ⟨fun x => by rw [Int.cast_add, e₁ x], fun u => by
    rw [Int.cast_add, e₂ u, cast_shiftedCopy hqm C₀ (dvd_mul_of_dvd_right hm q)]⟩

variable (hp : ∀ i, p ∉ circleSet (families F φ γ δ i)) (Δ : MultiAnalyticData (D.quadruple p hp))
  {Jab Jbc Jac : ℝ → ∀ x : SymmetricProductSpace S (t + 1),
    TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) x} {τ : ℝ}
  (hL : IsTriangleFamily (range ∘ (D.quadruple p hp).curve 0)
    (range ∘ (D.quadruple p hp).curve 2) (range ∘ (D.quadruple p hp).curve 3) Δ.marked
    Δ.nearDiagonal Δ.metric Jab Jbc Jac τ L₂)
  (hθ' : ∀ i, (θ' i).1 = SymmetricProductSpace.mk fun j =>
    fractionalFamily F δ j (spiralCorner F.μ a₀ δ₀ q (n + q * m) i j))

include hL hθ'

omit hγ in
/-- **The two copies, seen.**  With the bound `B` of a level `N' ≤ N`, an entry of the second map
below `N'` goes from a label into the name of the label from `M₀` on or into that of the label
moved by `n` below `N₀`, once the bounds lie within the window of labels. -/
theorem shiftedCopy_of_secondMap {N' : ℕ} (hNN : N' ≤ N) {B : ℤ}
    (hB : HasRadiusBound F δ p N' B) (hright : B + 2 * |n| < m - a - 1) (hleft : B < a + 1)
    {wt : Gen F.lower F.core × Fin q → ZMod m}
    (hwt : ∀ v i, wt (v, i) = ((a + F.coreGrading Hb v.1 : ℤ) : ZMod m))
    {Cb : ℤ} (hCb : ∀ v : Gen F.lower F.core, |F.coreGrading Hb v.1| ≤ Cb) {A : ℤ}
    (hA : A ≤ -(q * (1 + B + Cb))) (hA' : q * (m + B + 2 * |n| + Cb) ≤ A + 2 * (n + q * m))
    {M₀ N₀ : ℤ} (hM₀ : M₀ ≤ -(q * (1 + B + Cb))) (hN₀ : q * (B + 3 * |n| + Cb + 1) ≤ N₀)
    {x : Gen F.lower (fractionalFamily F δ)} {u : (Gen F.lower F.core × Fin q) × ZMod m} {j : ℤ}
    (hj : j < N')
    (hne : coefficientsInto (secondMap N m F.lower (fractionalFamily F δ) F.core
      (twistedPoints F p) L₂ θ') wt x u j ≠ 0) :
    shiftedCopy hqm C₀ u = ((levelLabel q (n + q * m) A (fractionalFamily F δ)
        (familyLifts F M Hδ) x.1 + C₀ : ℤ) : ZMod (P * k)) ∧
        M₀ ≤ levelLabel q (n + q * m) A (fractionalFamily F δ) (familyLifts F M Hδ) x.1 ∨
      shiftedCopy hqm C₀ u = ((levelLabel q (n + q * m) A (fractionalFamily F δ)
        (familyLifts F M Hδ) x.1 + n + C₀ : ℤ) : ZMod (P * k)) ∧
        levelLabel q (n + q * m) A (fractionalFamily F δ) (familyLifts F M Hδ) x.1 < N₀ := by
  obtain ⟨⟨v, i⟩, l⟩ := u
  have hjN : j < (N : ℤ) := hj.trans_le (Int.ofNat_le.2 hNN)
  obtain ⟨T₂, h0, e, e', he, he', hl⟩ := h.exists_of_secondMap hjN hne
  rcases D.copy_of_triangle hM hδ hp Δ hL hθ' hB hright hwt
      (levelLabel_mem D.middleSlope_pos) (levelLabel_cast D.middleSlope_pos) (hCb v) T₂ hj.le h0
      he he' hl hleft hA hA' hM₀ hN₀ with ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩
  · exact Or.inl ⟨(shiftedCopy_eq_iff hqm C₀ _ _).2 e₁, e₂⟩
  · refine Or.inr ⟨(shiftedCopy_eq_iff hqm C₀ _ _).2 (e₁.trans ?_), e₂⟩
    rw [Int.cast_add]

end IsTwistedSystem

end FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

end
