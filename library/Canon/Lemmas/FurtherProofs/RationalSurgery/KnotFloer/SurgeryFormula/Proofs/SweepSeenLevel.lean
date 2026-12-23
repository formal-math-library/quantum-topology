/-
A sweep of one residue sees the class at `z` in the window of a level.
-/
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.SweepSeen

/-!
# The class of a residue is seen in the window of a level

In the window of a level the labels are split into the copies of the label from `P * M` on and of
the label moved by `P * step` below `P * N'`.  A label `t` of the window below `P * M` whose move
is also there is the only one counted into the copy of `t + P * step`, and with `2 * P` labels to
spare each residue modulo `q` has more of them than the surgery has generators.

## Main results

* `KnotFloer.SurgeryFormula.ne_boundary_of_window`: the counts of the sweep of a residue carry the
  class at `z` to no boundary.
-/

noncomputable section

open Finsupp HeegaardFloer FloerAnalysis FloerAnalysis.FlavourLevels
  FurtherProofs.RationalSurgery.FloerAnalysis.GradedTower

namespace FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

open _root_.KnotFloer _root_.KnotFloer.SurgeryFormula

/-- The coefficient ring, polynomials in one variable over the field with two elements. -/
@[reducible] private def FU : Type := MvPolynomial (Fin 1) (ZMod 2)

/-- A progression of difference `q` has `l + 1` members of each residue in an interval of length
`q * (l + 1)`. -/
private theorem exists_residue_mem_Ico {q : ℕ} (r : Fin q) (x y : ℤ) {l : ℕ}
    (h : (q : ℤ) * (l + 1) ≤ y - x) :
    ∃ S : Finset ℤ, l < S.card ∧ ∀ t ∈ S, (x ≤ t ∧ t < y) ∧ t % q = (r : ℕ) := by
  have hr : ((r : ℕ) : ℤ) < q := by exact_mod_cast r.2
  have hq : (0 : ℤ) < q := (Int.natCast_nonneg _).trans_lt hr
  set b : ℤ := x + ((r : ℕ) - x) % q with hb
  have hb₀ := Int.emod_nonneg ((r : ℕ) - x) hq.ne'
  have hb₁ := Int.emod_lt_of_pos ((r : ℕ) - x) hq
  refine ⟨(Finset.range (l + 1)).image fun i : ℕ => b + q * i, ?_, fun t ht => ?_⟩
  · rw [Finset.card_image_of_injective _ fun i j e => by simpa [(Int.natCast_pos.1 hq).ne'] using e,
      Finset.card_range]
    exact l.lt_succ_self
  · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 ht
    have hi' : (i : ℤ) ≤ l := by exact_mod_cast Nat.le_of_lt_succ (Finset.mem_range.1 hi)
    refine ⟨⟨by nlinarith, by nlinarith⟩, ?_⟩
    rw [Int.add_mul_emod_self_left, hb, Int.add_emod_emod, add_sub_cancel,
      Int.emod_eq_of_lt (Int.natCast_nonneg _) hr]

/-- **The class of a residue is seen.**  A twisted triangle and a square to the split of a window
of a level, with class maps on its labels and, on those below `P * N'` of one residue modulo `q`, a
homotopy below the level from the coefficients at `z` followed by counts between the copies to the
counts into the moved copy: if the part of the window below `P * M` has room, these counts carry
the class at `z` to no boundary. -/
theorem ne_boundary_of_window {G G₀ G₁ X₂ XQ X : Type*} [Finite G₀] [Finite G₁] [Finite X₂]
    [Finite XQ] [Finite X] {C : KnotComplex G} {n P k : ℕ} [NeZero P] [NeZero k] (hn : 0 < n)
    {q : ℕ} (r : Fin q) {step a M N' : ℤ} (hstep : step = 1 ∨ step = -1) (hMN : M ≤ N')
    (hMa : M ≤ a + k) (hNa : N' ≤ a + k)
    (hroom : (q : ℤ) * (Nat.card G₁ + 2) + 2 * P ≤ P * M - P * a)
    {g : G₁ ⊕ XQ ≃ X₂} {c₁ : G₁ → G₁ → ℤ → ZMod 2} {b₂ : X₂ → X₂ → ℤ → ZMod 2}
    {bQ : XQ → XQ → ℤ → ZMod 2} {f₁ : G₁ → X₂ → ℤ → ZMod 2} {f₂ : X₂ → XQ → ℤ → ZMod 2}
    {Hn : G₁ → XQ → ℤ → ZMod 2} {Ω : Type*} [LinearOrder Ω] {A : X₂ → Ω}
    (T : IsTwistedTriangle {j : ℤ | j < (n : ℤ)} g c₁ b₂ bQ f₁ f₂ Hn A)
    {b : X → X → ℤ → ZMod 2} {c₀ c₀' : G₀ → G₀ → ℤ → ZMod 2} {lab : X → ℤ}
    {ev eh : X → G₀ → ℤ → ZMod 2} {gm : X₂ → X → ℤ → ZMod 2}
    {km : XQ → G₀ × ZMod (P * k) → ℤ → ZMod 2} {Hs : X₂ → G₀ × ZMod (P * k) → ℤ → ZMod 2}
    (Sq : IsNaturalitySquare {j : ℤ | j < (n : ℤ)} b₂ bQ f₂ b (copiesCoeff c₀ (P * k))
      (splitCoeff lab ev eh (P * k) (P * step)) gm km Hs)
    (hgm : IsHatBijective b₂ b gm) (hkm : IsHatBijective bQ (copiesCoeff c₀ (P * k)) km)
    {gr : X → ℤ} (hbgr : IsGradedBy b gr) (hb : ∀ x y j, b x y j ≠ 0 → lab x = lab y)
    (hlab : ∀ x, lab x ∈ Set.Ico ((P : ℤ) * a) (P * (a + (k + step))))
    (e₀ : G₀ ≃ G) (hneg₀ : ∀ x y j, j < 0 → c₀ x y j = 0)
    (hc₀ : ∀ x y (j : ℕ), c₀ x y j = (C.differential (single (e₀ x) 1) (e₀ y)).coeff (single 0 j))
    (hneg₀' : ∀ x y j, j < 0 → c₀' x y j = 0)
    (hc₀' : ∀ x y j, c₀' x y j = coeffCounts C.differential e₀
      (fun v => C.alexander v - C.alexander (e₀ x)) (e₀ x) y j)
    {Ψ : ∀ t, ({x // lab x = t} →₀ FU) →ₗ[FU] (G →₀ FU)}
    {δ : ∀ t, ({x // lab x = t} →₀ FU) →ₗ[FU] ({x // lab x = t} →₀ FU)} {s : ℤ → ℤ}
    (hlev : ∀ t ∈ Set.Ico ((P : ℤ) * a) (P * (a + (k + step))),
      HasLevelLE (Ψ t) C.alexander (s t))
    (hδ : ∀ t ∈ Set.Ico ((P : ℤ) * a) (P * (a + (k + step))),
      ∀ (x y : {x // lab x = t}) (j : ℕ), b x y j = (δ t (single x 1) y).coeff (single 0 j))
    (hfd : ∀ t ∈ Set.Ico ((P : ℤ) * a) (P * (a + (k + step))),
      Ψ t ∘ₗ δ t = C.differential ∘ₗ Ψ t)
    (hev : ∀ x y, lab x < P * M → ev x y 0 = 0)
    (neh : ∀ x y j, j < 0 → eh x y j = 0)
    (heh₀ : ∀ x, (P : ℤ) * N' ≤ lab x → ∀ y, ∀ j < (n : ℤ), eh x y j = 0)
    {kz : G₀ → G₀ → ℤ → ZMod 2} (hnegz : ∀ x y j, j < 0 → kz x y j = 0)
    (hkz : ∀ x y, ∀ j < (n : ℤ), convolve c₀' kz x y j = convolve kz c₀ x y j)
    (hnull : ∀ t ∈ Set.Ico ((P : ℤ) * a) (P * (a + (k + step))), t < P * N' → t % q = (r : ℕ) →
      ∃ K : {x // lab x = t} → G₀ → ℤ → ZMod 2, (∀ x y j, j < 0 → K x y j = 0) ∧
        ∀ x y, ∀ j < (n : ℤ),
          convolve (coeffCounts (Ψ t) e₀ fun v => C.alexander v - s t) kz x y j + eh x y j =
            convolve (fun x y : {x // lab x = t} => b x y) K x y j + convolve K c₀ x y j)
    {cl : (bComplex C).Chain} (hcl : (columnTower C).IsSphereClass cl)
    {cl' : (bComplex' C).Chain} (hcl' : (rowTower C).IsSphereClass cl') :
    ∀ v, levelDifferential c₀ plusLevels v ≠ copyMap C e₀ kz
      ((copyModel e₀ (fun v => -C.alexander v) (mem_bRegion'_iff C.alexander)).symm cl') := by
  have hP : (0 : ℤ) < P := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne P)
  have : NeZero (P * k) := ⟨mul_ne_zero (NeZero.ne P) (NeZero.ne k)⟩
  have hn' : (0 : ℤ) < n := Nat.cast_pos.2 hn
  -- differences of labels in the same copy are multiples of `P * k`
  have hdvd : ∀ u w : ℤ, (u : ZMod (P * k)) = (w : ℤ) → ((P : ℤ) * k) ∣ w - u := fun u w h => by
    simpa using (ZMod.intCast_eq_intCast_iff_dvd_sub u w (P * k)).1 h
  have hs : (P : ℤ) * step = P ∨ (P : ℤ) * step = -P := by
    rcases hstep with rfl | rfl <;> simp
  obtain ⟨S, hcard, hS⟩ := exists_residue_mem_Ico r (P * a + P) (P * M - P) (l := Nat.card G₁)
    (by linarith [Int.natCast_nonneg q])
  have hmove : ∀ t ∈ S, t + P * step ∈ Set.Ico ((P : ℤ) * a) (P * M) := fun t ht => by
    obtain ⟨⟨h₁, h₂⟩, -⟩ := hS t ht
    rcases hs with h | h <;> rw [h] <;> constructor <;> linarith
  have hmem : ∀ t ∈ S, t ∈ Set.Ico ((P : ℤ) * a) (P * (a + (k + step))) := fun t ht => by
    obtain ⟨⟨h₁, h₂⟩, -⟩ := hS t ht
    have := mul_le_mul_of_nonneg_left hMa hP.le
    rcases hs with h | h <;> constructor <;> nlinarith
  refine ne_boundary_of_card_lt (D := {j : ℤ | j < (n : ℤ)}) hn' T Sq hgm hkm hbgr hb e₀ hneg₀
    hc₀ hneg₀' hc₀' hn hnegz hkz neh S ?_ ?_ ?_ (fun t ht => hlev t (hmem t ht))
    (fun t ht => hδ t (hmem t ht)) (fun t ht => hfd t (hmem t ht))
    (fun t ht => hnull t (hmem t ht) ?_ (hS t ht).2) hcl hcl' hcard
  · intro t ht t' ht' h
    obtain ⟨h₁, h₂⟩ := hmove t ht
    obtain ⟨h₃, h₄⟩ := hmove t' ht'
    have := Int.eq_zero_of_abs_lt_dvd (hdvd _ _ h) (abs_lt.2 ⟨by nlinarith, by nlinarith⟩)
    linarith
  · intro t ht x y h
    refine hev x y (not_le.1 fun hM => ?_)
    obtain ⟨h₁, h₂⟩ := hmove t ht
    obtain ⟨c, hc⟩ := hdvd _ _ h.symm
    have hc₁ : 1 ≤ c := by
      by_contra hc'
      nlinarith [mul_nonpos_of_nonneg_of_nonpos
        (show (0 : ℤ) ≤ P * k by positivity) (show c ≤ 0 by omega)]
    have := mul_le_mul_of_nonneg_left hc₁ (show (0 : ℤ) ≤ P * k by positivity)
    have := (hlab x).2
    have := (hS t ht).1.1
    nlinarith
  · intro t ht x y h hne
    have h' : (lab x : ZMod (P * k)) = (t : ℤ) := by simpa using h
    have hN' : lab x < P * N' := not_le.1 fun h => hne (heh₀ x h y 0 hn')
    obtain ⟨⟨h₁, h₂⟩, -⟩ := hS t ht
    have := (hlab x).1
    have := Int.eq_zero_of_abs_lt_dvd (hdvd _ _ h') (abs_lt.2 ⟨by nlinarith, by nlinarith⟩)
    linarith
  · nlinarith [(hS t ht).1.2, mul_le_mul_of_nonneg_left hMN hP.le]

end FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

end
