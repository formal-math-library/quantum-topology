/-
The comparisons of all classes at a level from a square to the class maps of all labels.
-/
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.ClassData
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.LevelDegrees

/-!
# The classes at a level

The labels of all classes at a level are taken in `P` periods of `m + step`, their copies modulo
`P * m`.  Shifts with the recursion of the cone exist on all labels, so the degrees of the labels
and of the copies need not be given: the gradings of the class maps alone, with the second map
split into the copies of the label and of the label moved by `P * step`, give one grading of the
cone of the twisted triangle below a smaller level, and from it the comparisons of each residue
modulo `P` with its cone.

## Main results

* `KnotFloer.SurgeryFormula.exists_labelShift`: shifts on all labels.
* `KnotFloer.SurgeryFormula.exists_residueComparisons`: the comparisons of every residue.
-/

noncomputable section

open Finsupp HeegaardFloer FloerAnalysis FloerAnalysis.FlavourLevels
  FurtherProofs.RationalSurgery.FloerAnalysis.GradedTower

namespace FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

open _root_.KnotFloer _root_.KnotFloer.SurgeryFormula
open FurtherProofs.RationalSurgery

/-- The coefficient ring, polynomials in one variable over the field with two elements. -/
@[reducible] private def FU : Type := MvPolynomial (Fin 1) (ZMod 2)

/-- **Shifts on all labels.**  Some function of the labels grows by `2 s` along `P * step`. -/
theorem exists_labelShift {P : ℕ} [NeZero P] {step : ℤ} (hstep : step = 1 ∨ step = -1)
    (s : ℤ → ℤ) : ∃ σ : ℤ → ℤ, ∀ t, σ (t + P * step) = σ t + 2 * s t := by
  have hP : (P : ℤ) ≠ 0 := by exact_mod_cast NeZero.ne P
  let f : ℤ → ℤ → ℤ := fun r j => s (r + P * (step * j))
  refine ⟨fun t => coneShift (f (t % P)) 1 (step * (t / P)), fun t => ?_⟩
  have h₁ : (t + P * step) % (P : ℤ) = t % P := Int.add_mul_emod_self_left t P step
  have h₂ : (t + P * step) / (P : ℤ) = t / P + step := Int.add_mul_ediv_left t step hP
  have h₃ : step * step = 1 := by rcases hstep with rfl | rfl <;> rfl
  simp only [h₁, h₂, mul_add, h₃, coneShift_succ, f]
  rw [← mul_assoc step step, h₃, one_mul, Int.emod_add_mul_ediv]

/-- A function of the labels that is periodic with period one step is constant. -/
private theorem eq_of_step {f : ℤ → ℤ} {step : ℤ} (hstep : step = 1 ∨ step = -1)
    (h : ∀ k, f (k + step) = f k) (k : ℤ) : f k = f 0 := by
  have h1 : ∀ j, f (j + 1) = f j := fun j => by
    rcases hstep with rfl | rfl
    · exact h j
    · simpa using (h (j + 1)).symm
  induction k using Int.induction_on with
  | zero => rfl
  | succ j ih => rw [h1, ih]
  | pred j ih => rw [← ih]; simpa using (h1 (-(j : ℤ) - 1)).symm

/-- **The comparisons of every residue.**  A twisted triangle of all classes and a square below
`n` from it to class maps on all labels, each label with one shift of degree, give a grading of
the cone of the triangle below `n'` with which every residue has comparisons with its cone, once
the leading parts of the residue have one degree; the shifts of this grading differ along each seen
part by its degree. -/
theorem exists_residueComparisons {X G G₀ : Type} [Finite X] [Finite G] [Finite G₀]
    {C : KnotComplex G} {hC : HasFlipEquivalence C} {s : ℤ → ℤ} {n n' : ℕ} (hn' : 0 < n')
    (hnn : n' ≤ n) {G₁ X₂ XQ Ω : Type} [Finite G₁] [Finite X₂] [Finite XQ] [LinearOrder Ω]
    {P m : ℕ} [NeZero P] [NeZero m] {step : ℤ} (hstep : step = 1 ∨ step = -1)
    {c₁ : G₁ → G₁ → ℤ → ZMod 2} {g : G₁ ⊕ XQ ≃ X₂}
    {b₂ : X₂ → X₂ → ℤ → ZMod 2} {bQ : XQ → XQ → ℤ → ZMod 2} {f₁ : G₁ → X₂ → ℤ → ZMod 2}
    {f₂ : X₂ → XQ → ℤ → ZMod 2} {Hn : G₁ → XQ → ℤ → ZMod 2} {A : X₂ → Ω}
    (T : IsTwistedTriangle {j : ℤ | j < (n : ℤ)} g c₁ b₂ bQ f₁ f₂ Hn A)
    {lab₂ : X₂ → ℤ} {copy : XQ → ZMod (P * m)} {cls₁ : G₁ → ZMod P}
    (hg₁ : ∀ x, (lab₂ (g (Sum.inl x)) : ZMod P) = cls₁ x)
    (hgQ : ∀ q, (lab₂ (g (Sum.inr q)) : ZMod P) = ZMod.cast (copy q))
    (hk₁ : ∀ x y j, c₁ x y j ≠ 0 → cls₁ y = cls₁ x)
    (hkf₁ : ∀ x y j, f₁ x y j ≠ 0 → (lab₂ y : ZMod P) = cls₁ x)
    {M₂ : X₂ → ℤ} {MQ : XQ → ℤ} (hb₂ : IsGradedBy b₂ M₂) (hbQ : IsGradedBy bQ MQ)
    (hkeep : ∀ x y j, b₂ x y j ≠ 0 → lab₂ x = lab₂ y)
    (hkeepQ : ∀ p q j, bQ p q j ≠ 0 → copy p = copy q)
    {c₀ : G₀ → G₀ → ℤ → ZMod 2} {b : X → X → ℤ → ZMod 2} {lab : X → ℤ}
    {ev eh : X → G₀ → ℤ → ZMod 2} {gm : X₂ → X → ℤ → ZMod 2}
    {km : XQ → G₀ × ZMod (P * m) → ℤ → ZMod 2} {Hs : X₂ → G₀ × ZMod (P * m) → ℤ → ZMod 2}
    (S : IsNaturalitySquare {j : ℤ | j < (n : ℤ)} b₂ bQ f₂ b (copiesCoeff c₀ (P * m))
      (splitCoeff lab ev eh (P * m) (P * step)) gm km Hs)
    (hgm : IsHatBijective b₂ b gm) (hkm : IsHatBijective bQ (copiesCoeff c₀ (P * m)) km)
    (e₀ : G₀ ≃ G)
    (hc₀ : ∀ x y (j : ℕ), c₀ x y j = (C.differential (single (e₀ x) 1) (e₀ y)).coeff (single 0 j))
    {gr : X → ℤ} (hbgr : IsGradedBy b gr) (hb : ∀ x y j, b x y j ≠ 0 → lab x = lab y)
    {a M N' : ℤ}
    (hlab : ∀ x, lab x ∈ Set.Ico ((P : ℤ) * a) (P * (a + (m + step))))
    (hMa : a + 1 ≤ M) (hMN : M ≤ N') (hNa : N' + 1 ≤ a + m) (hNm : N' + 1 ≤ M + m)
    {Ψ : ∀ t, ({x // lab x = t} →₀ FU) →ₗ[FU] (G →₀ FU)}
    {δ : ∀ t, ({x // lab x = t} →₀ FU) →ₗ[FU] ({x // lab x = t} →₀ FU)}
    (hlev : ∀ t ∈ Set.Ico ((P : ℤ) * a) (P * (a + (m + step))),
      HasLevelLE (Ψ t) C.alexander (s t))
    (hδ : ∀ t ∈ Set.Ico ((P : ℤ) * a) (P * (a + (m + step))),
      ∀ (x y : {x // lab x = t}) (j : ℕ), b x y j = (δ t (single x 1) y).coeff (single 0 j))
    (hfd : ∀ t ∈ Set.Ico ((P : ℤ) * a) (P * (a + (m + step))),
      Ψ t ∘ₗ δ t = C.differential ∘ₗ Ψ t)
    (hhook : ∀ t ∈ Set.Ico ((P : ℤ) * a) (P * (a + (m + step))),
      (P : ℤ) * N' ≤ t → Function.Bijective (hookPart (Ψ t) C.alexander (s t)))
    (hhom : ∀ t (ht : t ∈ Set.Ico ((P : ℤ) * a) (P * (a + (m + step)))),
      t < P * N' →
        Function.Bijective (homologyMap (hookPart (Ψ t) C.alexander (s t))
          (hookPart_comm (hlev t ht) (hfd t ht))))
    (hdeg : ∀ t ∈ Set.Ico ((P : ℤ) * a) (P * (a + (m + step))), ∀ (x : {x // lab x = t}) v,
      ∀ μ ∈ (Ψ t (single x 1) v).support, C.maslov v - 2 * (μ 0 : ℤ) = gr x)
    (hev : ∀ x y, ∀ j < (n : ℤ),
      ev x y j = if (P : ℤ) * M ≤ lab x then classCounts Ψ e₀ (fun _ _ => 0) x y j else 0)
    (nev : ∀ x y j, j < 0 → ev x y j = 0) (neh : ∀ x y j, j < 0 → eh x y j = 0)
    (heh₀ : ∀ x, (P : ℤ) * N' ≤ lab x → ∀ y, ∀ j < (n : ℤ), eh x y j = 0)
    (hflip : ∀ t ∈ Set.Ico ((P : ℤ) * a) (P * (a + (m + step))), t < P * N' →
      ∃ H : ({x // lab x = t} × plusLevels →₀ ZMod 2) →ₗ[ZMod 2] (bComplex C).Chain,
        (∀ u, H (lowerLevel (ZMod 2) _ plusLevels u) = (bComplex C).U (H u)) ∧
        IsHomogeneous (levelDegree fun x : {x // lab x = t} => gr x) (bComplex C).grading
          (1 - 2 * s t) H ∧
        ∀ u, (flipEquivalence C hC).1 (copyModel e₀ (fun v => -C.alexander v)
            (mem_bRegion'_iff C.alexander)
              (levelMap (coeffCounts (Ψ t) e₀ fun v => C.alexander v - s t) plusLevels u)) +
            copyModel e₀ (fun _ => 0) (mem_bRegion_iff C.alexander)
              (levelMap (fun x : {x // lab x = t} => eh x) plusLevels u) =
          H (levelDifferential (fun x y : {x // lab x = t} => b x y) plusLevels u) +
            (bComplex C).differential (H u))
    (hehdeg : ∀ x y, ∀ j < (n' : ℤ), eh x y j ≠ 0 →
      C.maslov (e₀ y) = gr x + 2 * j - 2 * s (lab x))
    {cl : (bComplex C).Chain} (hcl : (columnTower C).IsSphereClass cl)
    {cl' : (bComplex' C).Chain} (hcl' : (rowTower C).IsSphereClass cl')
    {σ₂ : ℤ → ℤ} {σQ : ZMod (P * m) → ℤ}
    (hgl : ∀ x y j, gm x y j ≠ 0 → lab y = lab₂ x)
    (hgdeg : ∀ x y j, gm x y j ≠ 0 → gr y = M₂ x + σ₂ (lab₂ x) + 2 * j)
    (hkdeg : ∀ q p j, km q p j ≠ 0 →
      p.2 = copy q ∧ C.maslov (e₀ p.1) = MQ q + σQ (copy q) + 2 * j)
    (hpart : ∀ k t, ∃ e, ∀ x q, ∀ j < (n : ℤ), f₂ x q j ≠ 0 → lab₂ x = k → copy q = t →
      MQ q = M₂ x + 2 * j + e)
    (hmeet : ∀ x q, ∀ j < (n' : ℤ), f₂ x q j ≠ 0 →
      lab₂ x ∈ Set.Ico ((P : ℤ) * a) (P * (a + (m + step))) ∧
      (copy q = (lab₂ x : ZMod (P * m)) ∧ (P : ℤ) * M ≤ lab₂ x ∧
          (∀ v, C.alexander v - s (lab₂ x) < n) ∨
        copy q = ((lab₂ x + P * step : ℤ) : ZMod (P * m)) ∧ lab₂ x < P * N' ∧
          ∀ v, s (lab₂ x) - C.alexander v < n)) :
    ∃ (f₂' : X₂ → XQ → ℤ → ZMod 2) (gr₀ : X₂ ⊕ XQ → ℤ),
      (∀ x q, ∀ j < (n' : ℤ), f₂ x q j = f₂' x q j) ∧
      IsGradedBy (coneCoeff b₂ bQ f₂') gr₀ ∧
      (∃ (ρ : ℤ → ℤ) (ρQ : ZMod (P * m) → ℤ), (∀ x, gr₀ (Sum.inl x) = M₂ x + ρ (lab₂ x)) ∧
        (∀ q, gr₀ (Sum.inr q) = MQ q + ρQ (copy q)) ∧
        ∀ t ∈ Set.Ico ((P : ℤ) * a) (P * (a + (m + step))), ∀ (u : ZMod (P * m)) (e : ℤ),
          (∀ x q, ∀ j < (n : ℤ), f₂ x q j ≠ 0 → lab₂ x = t → copy q = u →
            MQ q = M₂ x + 2 * j + e) →
          (u = (t : ZMod (P * m)) ∧ (P : ℤ) * M ≤ t ∧ (∀ v, C.alexander v - s t < n) ∨
            u = ((t + P * step : ℤ) : ZMod (P * m)) ∧ t < P * N' ∧
              ∀ v, s t - C.alexander v < n) →
          e + ρQ u = ρ t - 1) ∧
      ∀ i : ℤ, 0 ≤ i → i < P → ∀ (s' sh : ℤ → ℤ), (∀ k, s' k = s (i + P * k)) →
        IsWindow C s' step M N' → (∀ k, sh (k + step) = sh k + 2 * s' k) →
        ∀ (S₁ : Set G₁) (M₁ : G₁ → ℤ) (d : ℤ), (∀ x, x ∈ S₁ ↔ cls₁ x = (i : ZMod P)) →
          (∀ x ∈ S₁, gr₀ (Sum.inl (g (Sum.inl x))) = M₁ x + d) →
          Nonempty (SurgeryComparisonData hC s' step sh (fun x y : S₁ => c₁ x y)
            (fun x : S₁ => M₁ x) n') := by
  classical
  have hP : (0 : ℤ) < P := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne P)
  have hdvd : P ∣ P * m := dvd_mul_right P m
  have hPm : NeZero (P * m) := ⟨mul_ne_zero (NeZero.ne P) (NeZero.ne m)⟩
  have hI : (P : ℤ) * a + (((P * m : ℕ) : ℤ) + P * step) = P * (a + (m + step)) := by
    push_cast
    ring
  have hs : -1 ≤ step ∧ step ≤ 1 := by omega
  have hstep' : ((P * step : ℤ) : ZMod (P * m)) ≠ 0 := fun h => by
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd, Nat.cast_mul, mul_dvd_mul_iff_left hP.ne'] at h
    have : (m : ℤ) ∣ 1 := by rcases hstep with rfl | rfl <;> simpa using h
    have := Int.le_of_dvd one_pos this
    omega
  obtain ⟨σ, hσ⟩ := exists_labelShift (P := P) hstep s
  obtain ⟨τ, hτ, hτv, hτh⟩ := exists_copyShifts (m := P * m) (a := (P : ℤ) * a)
    (M := (P : ℤ) * M) (N' := (P : ℤ) * N') (step := P * step) (sh := σ) (c := 0)
    (fun t _ => hσ t) (by nlinarith) (by nlinarith) (by push_cast; nlinarith)
    (by push_cast; nlinarith)
  -- the degree of the class maps moved by the shifts
  set gr' : X → ℤ := fun x => gr x + σ (lab x) with hgr'
  have hbgr' : IsGradedBy b gr' := ⟨hbgr.eq_zero_of_neg, fun x y j h => by
    simp only [hgr', hb x y j h]
    have := hbgr.degree_eq x y j h
    omega⟩
  have hdeg' : ∀ t ∈ Set.Ico ((P : ℤ) * a) (P * (a + (m + step))), ∀ (x : {x // lab x = t}) v,
      ∀ μ ∈ (Ψ t (single x 1) v).support, C.maslov v - 2 * (μ 0 : ℤ) + σ t = gr' x :=
    fun t ht x v μ hμ => by simp only [hgr', hdeg t ht x v μ hμ, x.2]
  have hflip' : ∀ t ∈ Set.Ico ((P : ℤ) * a) (P * (a + (m + step))), t < P * N' →
      ∃ H : ({x // lab x = t} × plusLevels →₀ ZMod 2) →ₗ[ZMod 2] (bComplex C).Chain,
        (∀ u, H (lowerLevel (ZMod 2) _ plusLevels u) = (bComplex C).U (H u)) ∧
        IsHomogeneous (levelDegree fun x : {x // lab x = t} => gr' x) (bComplex C).grading
          (1 - σ t - 2 * s t) H ∧
        ∀ u, (flipEquivalence C hC).1 (copyModel e₀ (fun v => -C.alexander v)
            (mem_bRegion'_iff C.alexander)
              (levelMap (coeffCounts (Ψ t) e₀ fun v => C.alexander v - s t) plusLevels u)) +
            copyModel e₀ (fun _ => 0) (mem_bRegion_iff C.alexander)
              (levelMap (fun x : {x // lab x = t} => eh x) plusLevels u) =
          H (levelDifferential (fun x y : {x // lab x = t} => b x y) plusLevels u) +
            (bComplex C).differential (H u) := fun t ht htN => by
    obtain ⟨H, hU, hh, hH⟩ := hflip t ht htN
    refine ⟨H, hU, fun p q hq => ?_, hH⟩
    have := hh p q hq
    simp only [levelDegree, hgr', p.1.2] at this ⊢
    omega
  have hehd : ∀ x y, ∀ j < (n : ℤ), convolve b eh x y j = convolve eh c₀ x y j := by
    intro x y j hj
    set t : ZMod (P * m) := ((lab x + P * step : ℤ) : ZMod (P * m))
    have h := (convolve_copyRestrict (lab := lab) (t := t) hb ⟨x, rfl⟩ y j).symm.trans
      ((S.comm_target x (y, t) j hj).trans (convolve_copyRestrict_copiesCoeff c₀ (lab := lab)
        (⟨x, rfl⟩ : {z // lab z = lab x}) y j))
    rw [show copyRestrict lab (lab x) t (splitCoeff lab ev eh (P * m) (P * step)) =
        fun z : {z // lab z = lab x} => eh z from funext₃ fun z y i => by
          have ht : t ≠ ((lab x : ℤ) : ZMod (P * m)) := fun e => hstep' (by simpa [t] using e)
          simp only [copyRestrict, splitCoeff, z.2, if_neg ht, zero_add]
          exact if_pos rfl] at h
    exact ((convolve_comapCoeff (μ := fun v : G₀ => v) Subtype.val_injective eh
      (fun z w i hw => ⟨⟨w, (hb _ w i hw).symm.trans z.2⟩, rfl⟩) (⟨x, rfl⟩ : {z // lab z = lab x})
      y j).symm.trans h)
  have hW : ∀ t ∈ Finset.Ico ((P : ℤ) * a) (P * N'),
      t ∈ Set.Ico ((P : ℤ) * a) (P * a + (((P * m : ℕ) : ℤ) + P * step)) := fun t ht => by
    rw [Finset.mem_Ico] at ht
    rw [hI]
    exact ⟨ht.1, by nlinarith [ht.2]⟩
  obtain ⟨f₂', gr₀, Hs', hf₂, hl, hr, hseen, hgr₀, S', hd⟩ :=
    exists_levelDegrees (hC := hC) (m := P * m)
    (step := P * step) (a := (P : ℤ) * a) (M := (P : ℤ) * M) (N' := (P : ℤ) * N')
    (W := Finset.Ico ((P : ℤ) * a) (P * N')) (gr := gr') (σ := σ) (τ := τ)
    (σ₂ := fun k => σ₂ k + σ k) (σQ := fun t => σQ t + τ t) hn' hnn S hgm hc₀ hbgr' hb
    (fun x => hI.symm ▸ hlab x) hW hstep'
    (fun t ht => by rw [hτv t ht, sub_zero]) (fun t ht => by rw [hτh t ht, sub_zero])
    (hI.symm ▸ hlev) (hI.symm ▸ hδ) (hI.symm ▸ hfd)
    (fun t ht htW => hhook t (hI ▸ ht) (not_lt.1 fun h => htW (Finset.mem_Ico.2 ⟨ht.1, h⟩)))
    (fun t ht => hhom t (hI ▸ hW t ht) (Finset.mem_Ico.1 ht).2) (hI.symm ▸ hdeg') hev nev neh heh₀
    hehd (hI.symm ▸ hflip') (fun x y j hj h => by
      have := hehdeg x y j hj h
      simp only [hgr']
      omega) hcl hcl' hb₂ hbQ (fun x y j hj => T.sq₂ x y j hj) hkeep hkeepQ hgl
    (fun x y j h => by
      have := hgdeg x y j h
      simp only [hgr', hgl x y j h]
      omega)
    (fun q p j h => ⟨(hkdeg q p j h).1, by
      have := (hkdeg q p j h).2
      rw [(hkdeg q p j h).1]
      omega⟩)
    hpart (hI.symm ▸ hmeet)
  -- the second map cut below the smaller level
  let f₃ : X₂ → XQ → ℤ → ZMod 2 := fun x q j => if j < (n' : ℤ) then f₂' x q j else 0
  have hf₃ : ∀ x q, ∀ j < (n' : ℤ), f₂ x q j = f₃ x q j := fun x q j hj =>
    (hf₂ x q j hj).trans (if_pos hj).symm
  have hgr₃ : IsGradedBy (coneCoeff b₂ bQ f₃) gr₀ := by
    refine ⟨?_, ?_⟩
    · rintro (x | x) (y | y) j hj
      · exact hgr₀.eq_zero_of_neg (.inl x) (.inl y) j hj
      · have := hgr₀.eq_zero_of_neg (.inl x) (.inr y) j hj
        simp only [coneCoeff] at this
        simp [coneCoeff, f₃, this]
      · rfl
      · exact hgr₀.eq_zero_of_neg (.inr x) (.inr y) j hj
    · rintro (x | x) (y | y) j hj
      · exact hgr₀.degree_eq (.inl x) (.inl y) j hj
      · refine hgr₀.degree_eq (.inl x) (.inr y) j fun h => hj ?_
        simp only [coneCoeff] at h
        simp [coneCoeff, f₃, h]
      · exact absurd rfl hj
      · exact hgr₀.degree_eq (.inr x) (.inr y) j hj
  refine ⟨f₃, gr₀, hf₃, hgr₃,
    ⟨fun k => σ₂ k + σ k, fun t => σQ t + τ t, hl, hr, hI ▸ hseen⟩, ?_⟩
  intro i hi₀ hiP s' sh hs' hwin hsh S₁ M₁ d hS₁ hlead
  have hkf₂ : ∀ x q j, f₃ x q j ≠ 0 → (ZMod.cast (copy q) : ZMod P) = (lab₂ x : ZMod P) := by
    intro x q j h
    by_cases hj : j < (n' : ℤ)
    · rw [← hf₃ x q j hj] at h
      rcases (hmeet x q j hj h).2 with ⟨e, -⟩ | ⟨e, -⟩
      · rw [e, ZMod.cast_intCast hdvd]
      · rw [e, ZMod.cast_intCast hdvd]
        simp
    · exact absurd (if_neg hj) h
  have lt : ∀ {j : ℤ}, j < (n' : ℤ) → j < (n : ℤ) := fun h => h.trans_le (Int.ofNat_le.2 hnn)
  have T' : IsTwistedTriangle {j : ℤ | j < (n' : ℤ)} g c₁ b₂ bQ f₁ f₃ Hn A :=
    ({ T with
        sq₁ := fun x y j hj => T.sq₁ x y j (lt hj)
        sq₂ := fun x y j hj => T.sq₂ x y j (lt hj)
        sqQ := fun x y j hj => T.sqQ x y j (lt hj)
        comm_first := fun x y j hj => T.comm_first x y j (lt hj)
        comm_second := fun x y j hj => T.comm_second x y j (lt hj)
        null := fun x y j hj => T.null x y j (lt hj) } :
      IsTwistedTriangle {j : ℤ | j < (n' : ℤ)} g c₁ b₂ bQ f₁ f₂ Hn A).congr hn'
      (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl)
      hf₃ fun _ _ _ _ => rfl
  have S₃ := S'.congr (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl)
    (fun x q j hj => (hf₂ x q j hj).symm.trans (hf₃ x q j hj)) (fun _ _ _ _ => rfl)
    (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl)
    fun _ _ _ _ => rfl
  have hc : ∀ k, σ (i + P * k) = sh k - (sh 0 - σ i) := fun k => by
    have := eq_of_step (f := fun k => sh k - σ (i + P * k)) hstep (fun k => by
      simp only [hsh, hs', show i + (P : ℤ) * (k + step) = i + P * k + P * step by ring, hσ]
      ring) k
    simp only [mul_zero, add_zero] at this
    omega
  refine nonempty_surgeryComparisonData_of_residue (a := a) (M := M) (N' := N') (σ := σ) (τ := τ)
    (gr := gr') (d' := 0) (c := sh 0 - σ i) (cls₂ := fun x => (lab₂ x : ZMod P))
    (clsQ := fun q => ZMod.cast (copy q)) (Ψ := Ψ) (δ := δ) hn' T' hg₁ hgQ hk₁
    (fun x y j h => congrArg _ (hkeep x y j h).symm)
    (fun x y j h => congrArg _ (hkeepQ x y j h).symm) hkf₁ hkf₂ hgr₃ S₃ hgm hkm
    (fun x y j h => congrArg _ (hgl x y j h)) (fun q p j h => congrArg _ (hkdeg q p j h).1) e₀ hc₀
    hbgr' hb (fun p q j h => by rw [add_zero]; exact hd p q j h) hlab (by omega) (by omega)
    (by omega) (by omega) (fun t ht => ?_) (fun t ht => ?_) hlev hδ hfd hhook hhom hdeg'
    (fun x y j hj => hev x y j (lt hj)) nev neh (fun x hx y j hj => heh₀ x hx y j (lt hj))
    (fun x y j hj => hehd x y j (lt hj)) hflip' hi₀ hiP hs' hwin (fun k _ => hc k)
    (fun k hk => ?_) hS₁ hlead
  · rw [hτv t (hI.symm ▸ ht), sub_zero]
  · rw [hτh t ht, sub_zero]
  · rw [hτ (i + P * k) ⟨by nlinarith [hk.1], by nlinarith [hk.2]⟩, hc k]
    ring

end FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

end
