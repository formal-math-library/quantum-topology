/-
The labels of the generators and copies at a level of the twisted surgery triangle.
-/
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.SURG.EndClassLabels
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.SURG.WindingSelection
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.TwistedCopies
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.TwistedEntryIndex

/-!
# The labels at a level

A generator of the middle pair has a label in a window of `n + q m` integers, minus `q` times its
turns.  Discs keep it.  A triangle of the first map keeps `q` times the turns modulo every divisor
of `n` and `m`, as at its corner the lifts differ by a multiple of `m` turns, and the labelled
discs keep the copies.  So all counts of the triangle keep the residue of the surgery, and its
leading entries give the copies of the second kind and the generators of the first pair theirs.

## Main definitions

* `KnotFloer.SurgeryFormula.levelLabel`: the label in a window.

## Main results

* `KnotFloer.SurgeryFormula.IsTwistedSystem.surgeryLabel_of_firstTriangle`: across the first map.
* `KnotFloer.SurgeryFormula.IsTwistedSystem.residue_of_firstMap`: the entries of the first map.
* `KnotFloer.SurgeryFormula.IsTwistedSystem.levelLabel_of_middleDifferential`: discs keep labels.
* `KnotFloer.SurgeryFormula.IsTwistedSystem.residueCopy_of_labelledDifferential`: and copies.
* `KnotFloer.SurgeryFormula.IsTwistedSystem.residue_leads`: the residues of the leading entries.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Function Manifold3 Manifold3.TunnelFilling FloerAnalysis FloerAnalysis.Surgery
  FurtherProofs.RationalSurgery.FloerAnalysis.Surgery FloerAnalysis.Weighted HeegaardFloer
  HeegaardFloer.CurveFamily
open FloerAnalysis.Degeneration (Gen Disc)

noncomputable section

namespace FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

open _root_.KnotFloer.SurgeryFormula
open FurtherProofs.RationalSurgery

section Labels

variable {S : Type*} [TopologicalSpace S] {d : ℕ}

/-- Labels to a modulus reduce to those to its divisors. -/
theorem cast_surgeryLabel {P N : ℕ} (h : P ∣ N) (c : Fin d → Circle → S) (H : Fin d → ℝ → ℝ)
    (x : SymmetricProductSpace S d) :
    ZMod.castHom h (ZMod P) (surgeryLabel N c H x) = surgeryLabel P c H x := by
  simp [surgeryLabel, turnLabel, map_sum]

/-- *The label in the window from `A` on*: the representative of minus `q` times the label. -/
def levelLabel (q : ℕ) (N A : ℤ) (c : Fin d → Circle → S) (H : Fin d → ℝ → ℝ)
    (x : SymmetricProductSpace S d) : ℤ :=
  A + ((-((q : ZMod N.natAbs) * surgeryLabel N.natAbs c H x) - A : ZMod N.natAbs).val : ℤ)

variable {q : ℕ} {N A : ℤ} {c : Fin d → Circle → S} {H : Fin d → ℝ → ℝ}
  {x y : SymmetricProductSpace S d}

/-- It is in its window. -/
theorem levelLabel_mem (hN : 0 < N) : levelLabel q N A c H x ∈ Ico A (A + N) := by
  have : NeZero N.natAbs := ⟨Int.natAbs_ne_zero.2 hN.ne'⟩
  have h : ∀ v : ZMod N.natAbs, (v.val : ℤ) < N := fun v => by
    simpa [Int.natAbs_of_nonneg hN.le] using (Int.ofNat_lt.2 (ZMod.val_lt v))
  refine ⟨le_add_of_nonneg_right (Int.natCast_nonneg _), ?_⟩
  rw [levelLabel]
  exact add_lt_add_right (h _) A

/-- It is minus `q` times the label. -/
theorem levelLabel_cast (hN : 0 < N) :
    (levelLabel q N A c H x : ZMod N.natAbs) =
      -((q : ZMod N.natAbs) * surgeryLabel N.natAbs c H x) := by
  have : NeZero N.natAbs := ⟨Int.natAbs_ne_zero.2 hN.ne'⟩
  rw [levelLabel, Int.cast_add, Int.cast_natCast, ZMod.natCast_zmod_val, add_sub_cancel]

/-- Its residue to a divisor of the slope. -/
theorem levelLabel_residue (hN : 0 < N) {P : ℕ} (hP : P ∣ N.natAbs) :
    (levelLabel q N A c H x : ZMod P) = -((q : ZMod P) * surgeryLabel P c H x) := by
  simpa only [map_intCast, map_neg, map_mul, map_natCast, cast_surgeryLabel] using
    congrArg (ZMod.castHom hP (ZMod P)) (levelLabel_cast (A := A) (q := q) (c := c) (H := H)
      (x := x) hN)

/-- Equal labels have equal representatives. -/
theorem levelLabel_congr (h : surgeryLabel N.natAbs c H x = surgeryLabel N.natAbs c H y) :
    levelLabel q N A c H x = levelLabel q N A c H y := by
  rw [levelLabel, levelLabel, h]

/-- A coefficient of multiplicity at least `N` is zero. -/
theorem lt_of_twistedCoeff_ne_zero {N m : ℕ} [NeZero m] {n : ℤ} {ℓ : ZMod m} {r : TwistedRing N m}
    (hne : twistedCoeff N n ℓ r ≠ 0) : n < N := by
  by_contra hn
  exact hne (by rw [twistedCoeff_apply, KnotFloer.SurgeryFormula.truncCoeff, if_neg fun h => hn h.2,
      LinearMap.zero_apply])

end Labels

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace E3 Y] {K : Knot.Link (𝓡 3) Y 1}
  {t : ℕ} {T : Knot.Tube K} {φT : Fin t → E3 → Y} {S : Type} [TopologicalSpace S]
  [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] {ι : S → Y} {F : WindingFrame S (t + 1)}
  {a₀ δ₀ : ℝ} {σ : ℝ × ℝ → ℝ} {q : ℕ} {n : ℤ} {m a : ℕ} {ε b c η φ : ℝ} {γ δ : Circle → S}
  {Hb : Fin (t + 1) → ℝ → ℝ} {M : Fin (t + 1) → ℝ × ℝ → ℝ} {R : ℝ × ℝ → ℝ} {Hγ Hδ : ℝ → ℝ}
  {P : ℕ}

namespace IsTwistedSystem

variable (D : IsTwistedSystem T φT ι F a₀ δ₀ σ q n m a ε b c η φ γ δ)

include D

omit [RiemannSurface S] [Nonempty S] in
/-- The slope of the middle pair is positive. -/
theorem middleSlope_pos : 0 < n + q * m := by
  obtain ⟨h, -⟩ := abs_lt.1 D.slope_lt
  linarith

variable (hM : F.IsBandLifts Hb M)
  (hγ : IsFractionalLift F a₀ δ₀ q n ε b (fun j θ => b + turnLevel q n ε j θ) γ (M F.μ) R Hγ)
  (hδ : IsFractionalLift F a₀ δ₀ q (n + q * m) ε (b + c) (twistLevel q n m a ε (b + c)) δ
    (M F.μ) R Hδ)

omit [Nonempty S] in
include hM hγ hδ in
/-- **Across the first map** the label is kept modulo every common divisor of `n` and `m`. -/
theorem surgeryLabel_of_firstTriangle (hn : (P : ℤ) ∣ n) (hm : P ∣ m) (j : ℤ)
    {x y : SymmetricProductSpace S (t + 1)}
    (ψ : TriangleClass (torus (range ∘ F.lower)) (torus (range ∘ shiftedFamily F φ γ))
      (torus (range ∘ fractionalFamily F δ)) x (D.firstCorner j).1 y) :
    surgeryLabel P (fractionalFamily F δ) (familyLifts F M Hδ) y =
      surgeryLabel P (shiftedFamily F φ γ) (update (fun k s => M k (s, shiftHeight φ s)) F.μ Hγ)
        x := by
  obtain ⟨hl₂, hl₃, -⟩ := isMeridianLift (φ := φ) (IsBandLifts.of_frame hM) hγ hδ
  obtain ⟨w, hw⟩ : ∃ w : ℤ, D.firstCorner j = D.firstCorner (n * w) := by
    obtain ⟨u, v, huv⟩ := D.first.strands.coprime
    refine ⟨v * j, ?_⟩
    conv_lhs => rw [show j = n * (v * j) + (u * j) * q by linear_combination (-j : ℤ) * huv]
    exact D.firstCorner_add_mul _ _
  rw [hw] at ψ
  obtain ⟨h₁, h₂, hsum⟩ := D.firstCorner_window (IsBandLifts.of_frame hM) hγ hδ w
  set Hc := update (fun k s => M k (s, translateHeight s)) F.μ Hδ
  set Hbγ := update (fun k s => M k (s, shiftHeight φ s)) F.μ Hγ
  set r := cornerAngles F a₀ δ₀ q m a c φ w
  have hrest : ∀ k, k ≠ F.μ → Hc k (r k) - Hbγ k (r k) = 0 := fun k hk => by
    obtain ⟨B, -, hB⟩ := exists_translateHeight_sub_shiftHeight φ
    have h := hB (cornerAngle φ)
    rw [sub_self, Real.sin_zero, mul_zero, sub_eq_zero] at h
    simp [Hc, Hbγ, r, cornerAngles, update_of_ne hk, h]
  have hμ : Hc F.μ (r F.μ) - Hbγ F.μ (r F.μ) = (m * (w - 1) : ℤ) * (2 * π) := by
    rw [← hsum, ← Finset.sum_sub_distrib, Finset.sum_eq_single F.μ (fun k _ hk => hrest k hk)
      fun h => absurd (Finset.mem_univ _) h]
  have hP : ((n : ℤ) : ZMod P) = 0 ∧ (((n + q * m : ℤ)) : ZMod P) = 0 := by
    have h0 : ((n : ℤ) : ZMod P) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 hn
    refine ⟨h0, ?_⟩
    push_cast
    rw [h0, (ZMod.natCast_eq_zero_iff _ _).2 hm, mul_zero, add_zero]
  have hdeg : ∀ (N : ℤ), (N : ZMod P) = 0 → ∀ k,
      ((if k = F.μ then N else 0 : ℤ) : ZMod P) = 0 := fun N hN k => by
    split_ifs
    exacts [hN, Int.cast_zero]
  refine (surgeryLabel_eq_add_of_triangleClass (N := P) F.isCurveFamily_lower D.isCurveFamily_first
    (D.isCurveFamily 2) F.map_lower (fun k => hl₂.isLift k) (fun k => hl₃.isLift k) hl₂.degree
    hl₃.degree (hdeg _ hP.1) (hdeg _ hP.2) h₁ h₂
    (m := fun k => if k = F.μ then (m * (w - 1) : ℤ) else 0) (fun k => ?_) ψ).trans ?_
  · rcases eq_or_ne k F.μ with rfl | hk
    · simpa using hμ
    · rw [hrest k hk, if_neg hk]
      simp
  · simp [(ZMod.natCast_eq_zero_iff _ _).2 hm]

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

include h

include hM hγ hδ in
/-- **The entries of the first map** keep the residue. -/
theorem residue_of_firstMap (hn : (P : ℤ) ∣ n) (hm : P ∣ m) {A j : ℤ}
    {x : Gen F.lower (shiftedFamily F φ γ)} {y : Gen F.lower (fractionalFamily F δ)}
    (hne : coefficientsAt (firstMap N m F.lower (shiftedFamily F φ γ) (fractionalFamily F δ)
      (twistedPoints F p) L₁ fun i : Fin q => D.firstCorner ((i : ℕ) : ℤ)) x y j ≠ 0) :
    (levelLabel q (n + q * m) A (fractionalFamily F δ) (familyLifts F M Hδ) y.1 : ZMod P) =
      -((q : ZMod P) * surgeryLabel P (shiftedFamily F φ γ)
        (update (fun k s => M k (s, shiftHeight φ s)) F.μ Hγ) x.1) := by
  obtain ⟨i, u, -⟩ := h.exists_of_firstMap (lt_of_twistedCoeff_ne_zero hne) hne
  rw [levelLabel_residue D.middleSlope_pos (Int.natCast_dvd.1
      (dvd_add hn (dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.2 hm) _))),
    D.surgeryLabel_of_firstTriangle hM hγ hδ hn hm _ u.1.1]

include hM hγ hδ in
/-- **Discs of the middle pair keep the label.** -/
theorem levelLabel_of_middleDifferential {A j : ℤ} {x y : Gen F.lower (fractionalFamily F δ)}
    (hne : coefficientsAt (middleDifferential N m F.lower (fractionalFamily F δ)
      (twistedPoints F p) J₂) x y j ≠ 0) :
    levelLabel q (n + q * m) A (fractionalFamily F δ) (familyLifts F M Hδ) x.1 =
      levelLabel q (n + q * m) A (fractionalFamily F δ) (familyLifts F M Hδ) y.1 := by
  obtain ⟨u, -⟩ := h.exists_of_middleDifferential (lt_of_twistedCoeff_ne_zero hne) hne
  obtain ⟨-, hl₃, -⟩ := isMeridianLift (φ := φ) (IsBandLifts.of_frame hM) hγ hδ
  refine (levelLabel_congr (surgeryLabel_eq_of_whitneyClass F.isCurveFamily_lower
    (D.isCurveFamily 2) F.map_lower hl₃.isLift hl₃.degree (fun k => ?_) u.1.1)).symm
  split_ifs
  · exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 Int.natAbs_dvd_self
  · exact Int.cast_zero

/-- **Labelled discs keep the copy** in the weights `a` plus the level of the generator. -/
theorem residueCopy_of_labelledDifferential {H : Fin (t + 1) → ℝ → ℝ}
    (hW : IsWindingData (F.band F.μ) F.lower F.core F.longFamily (F.level F.μ) F.μ F.s₀
      (fun _ => id) F.map Hb H) {wt : Gen F.lower F.core × Fin q → ZMod m}
    (hwt : ∀ v k, wt (v, k) = ((a + F.coreGrading Hb v.1 : ℤ) : ZMod m))
    {u u' : (Gen F.lower F.core × Fin q) × ZMod m} {j : ℤ}
    (hne : coefficientsBetween (labelledDifferential N m F.lower F.core (twistedPoints F p) J₃
      (ι := Fin q)) wt wt u u' j ≠ 0) :
    residueCopy u.1.2 u.2 = residueCopy u'.1.2 u'.2 := by
  obtain ⟨⟨v, k⟩, l⟩ := u
  obtain ⟨⟨v', k'⟩, l'⟩ := u'
  have hj := lt_of_twistedCoeff_ne_zero hne
  simp only [coefficientsBetween, labelledDifferential, Matrix.blockDiagonal_apply,
    Matrix.of_apply] at hne
  obtain rfl : k = k' := by
    by_contra hk
    rw [if_neg hk, map_zero] at hne
    exact hne rfl
  rw [if_pos rfl] at hne
  have he := twistedCoeff_finsum_exponentOf (N := N) (m := m) (T := Disc F.lower F.core J₃ v v')
    (P := fun t i => IsClassMultiplicity (range ∘ F.lower) (range ∘ F.core) (twistedPoints F p i)
      t.1.1)
    (fun t i => FloerAnalysis.Degeneration.existsUnique_mult t.1.1 (h.discsQ.off i))
    (fun t i k => h.discsQ.nonneg v v' t i k)
    (finite_support_of_values (fun _ => weight_labelledValue_eq_zero _ (labelStep m))
      (h.discsQ.finite v v')) hj (l' - wt (v', k) - (l - wt (v, k)))
  obtain ⟨u, -, i, i', hi, hi', hl⟩ := exists_of_natCard_ne_zero fun e => hne (he.trans e)
  have hlev := WindingFrame.level_coreGrading (a := 0) (b := 0) hW v v' u.1.1 i i' hi hi'
  rw [hwt, hwt, ← Int.cast_sub, hlev] at hl
  rw [show l = l' by linear_combination (norm := (push_cast; ring)) hl]

include hM hγ hδ in
/-- **The residues of the leading entries**: a copy of the first kind has that of its generator,
one of the second kind that of its copy, the residue of the label. -/
theorem residue_leads (hn : (P : ℤ) ∣ n) (hm : P ∣ m) {A : ℤ}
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
    (∀ x, (levelLabel q (n + q * m) A (fractionalFamily F δ) (familyLifts F M Hδ)
        (g (Sum.inl x)).1 : ZMod P) =
      -((q : ZMod P) * surgeryLabel P (shiftedFamily F φ γ)
        (update (fun k s => M k (s, shiftHeight φ s)) F.μ Hγ) x.1)) ∧
    ∀ u, (levelLabel q (n + q * m) A (fractionalFamily F δ) (familyLifts F M Hδ)
        (g (Sum.inr u)).1 : ZMod P) =
      ZMod.castHom (dvd_mul_of_dvd_right hm q) (ZMod P) (residueCopy u.1.2 u.2) := by
  refine ⟨fun x => D.residue_of_firstMap hM hγ hδ h hn hm (by rw [h₁ x]; exact one_ne_zero),
    fun u => ?_⟩
  rcases hcopies _ u (by rw [h₂ u]; exact one_ne_zero) with e | e
  · rw [e, map_intCast]
  · rw [e, map_add, map_intCast, map_intCast, (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 hn,
      add_zero]

end IsTwistedSystem

end FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

end
