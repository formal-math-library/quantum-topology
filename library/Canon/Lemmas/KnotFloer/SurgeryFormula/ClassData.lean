/-
The data of a level for one class from a triangle and a square of all classes.
-/
import Canon.Lemmas.KnotFloer.SurgeryFormula.ClassTransport
import Canon.Lemmas.KnotFloer.SurgeryFormula.LevelGlue

/-!
# One residue of the surgery labels

The middle generators of all classes of a twisted triangle carry labels in `P` periods of
`m + step`, and the labelled complex has `P * m` copies, the second map going from the label `t`
to the copies `t` and `t + P * step`.  When all maps keep the residue modulo `P`, the labels
`i + P * k` and their copies are those of one class, with the labels `k`: the triangle, the square
and the class maps restrict to it and give its comparisons with the cone.

## Main results

* `KnotFloer.SurgeryFormula.exists_classWindow`: a window for all residues at once.
* `KnotFloer.SurgeryFormula.nonempty_surgeryComparisonData_of_residue`: the data of one residue.
-/

noncomputable section

open Finsupp HeegaardFloer FloerAnalysis FloerAnalysis.FlavourLevels FloerAnalysis.GradedTower

namespace KnotFloer.SurgeryFormula

/-- The coefficient ring, polynomials in one variable over the field with two elements. -/
private abbrev FU : Type := MvPolynomial (Fin 1) (ZMod 2)

/-- **A window for all residues.**  Labels that grow without bound above and fall without bound
below have one beyond any given one that serves each residue modulo `P`. -/
theorem exists_classWindow {G : Type} [Finite G] (C : KnotComplex G) {P : ℕ} (hP : 0 < P)
    {s : ℤ → ℤ} (htop : ∀ r, ∃ N, ∀ t ≥ N, r ≤ s t) (hbot : ∀ r, ∃ M, ∀ t ≤ M, s t ≤ r)
    {step : ℤ} (hstep : |step| ≤ 1) (M₀ N₀ : ℤ) :
    ∃ M N', M ≤ M₀ ∧ N₀ ≤ N' ∧ ∀ i : ℤ, 0 ≤ i → i < P →
      IsWindow C (fun k => s (i + P * k)) step M N' := by
  obtain ⟨A, hA⟩ : ∃ A : ℤ, ∀ v, |C.alexander v| ≤ A := by
    have := Fintype.ofFinite G
    exact ⟨∑ v, |C.alexander v|, fun v =>
      Finset.single_le_sum (fun w _ => abs_nonneg (C.alexander w)) (Finset.mem_univ v)⟩
  obtain ⟨N, hN⟩ := htop (max A 1)
  obtain ⟨M, hM⟩ := hbot (min (-A) (-1))
  have hP' : (1 : ℤ) ≤ P := by exact_mod_cast hP
  obtain ⟨hs₁, hs₂⟩ := abs_le.1 hstep
  refine ⟨min (min M₀ M) (-1), max (max N₀ N) 1, (min_le_left _ _).trans (min_le_left _ _),
    (le_max_left _ _).trans (le_max_left _ _), fun i h0 hi => ⟨by omega, by omega,
      fun k hk => ?_, fun k hk => ?_⟩⟩
  · have hk1 : 1 ≤ k := (le_max_right _ _).trans hk
    have hkN : N ≤ k := ((le_max_right _ _).trans (le_max_left _ _)).trans hk
    have := hN (i + P * k) (by nlinarith)
    exact ⟨fun v => (abs_le.1 (hA v)).2.trans ((le_max_left _ _).trans this),
      (le_max_right _ _).trans this⟩
  · have hk1 : k < -1 := hk.trans_le (min_le_right _ _)
    have hkM : k < M := hk.trans_le ((min_le_left _ _).trans (min_le_right _ _))
    have := hM (i + P * k) (by nlinarith)
    exact ⟨fun v => (this.trans (min_le_left _ _)).trans (abs_le.1 (hA v)).1,
      this.trans (min_le_right _ _)⟩

/-- The coefficients of all maps at a generator, at any name of its label. -/
private theorem coeffCounts_label {X G G₀ : Type} {lab : X → ℤ}
    (Ψ : ∀ k, ({x // lab x = k} →₀ FU) →ₗ[FU] (G →₀ FU)) (e₀ : G₀ ≃ G) (e : ℤ → G → ℤ) (x : X) :
    ∀ t (h : lab x = t), coeffCounts (Ψ t) e₀ (e t) ⟨x, h⟩ = classCounts Ψ e₀ e x := by
  rintro t rfl
  rfl

/-- Colours that agree on counts keep the class of a colour. -/
private theorem keepsClass_of_colour {X Y K : Type*} {u : X → K} {v : Y → K} (i : K)
    {c : X → Y → ℤ → ZMod 2} (h : ∀ x y n, c x y n ≠ 0 → v y = u x) :
    KeepsClass (Subtype.val : {x // u x = i} → X) (Subtype.val : {y // v y = i} → Y) c :=
  fun x y n hn => ⟨⟨y, (h _ y n hn).trans x.2⟩, rfl⟩

/-- Nor is anything of another colour counted into the class. -/
private theorem keepsClass_of_colour_flip {X Y K : Type*} {u : X → K} {v : Y → K} (i : K)
    {c : X → Y → ℤ → ZMod 2} (h : ∀ x y n, c x y n ≠ 0 → v y = u x) :
    KeepsClass (Subtype.val : {y // v y = i} → Y) (Subtype.val : {x // u x = i} → X)
      fun y x j => c x y j :=
  fun y x n hn => ⟨⟨x, (h x _ n hn).symm.trans y.2⟩, rfl⟩

/-- **The data of one residue.**  The triangle, the square and the class maps of all classes, with
colours modulo `P` that every map keeps, give the data of the class of the residue `i`. -/
theorem nonempty_surgeryComparisonData_of_residue {X G G₀ : Type} [Finite X] [Finite G]
    [Finite G₀] {C : KnotComplex G} {hC : HasFlipEquivalence C} {s : ℤ → ℤ} {n : ℕ} (hn : 0 < n)
    {G₁ X₂ XQ Ω : Type} [Finite G₁] [Finite X₂] [Finite XQ] [LinearOrder Ω]
    {P m : ℕ} [NeZero P] [NeZero m] {step : ℤ}
    {c₁ : G₁ → G₁ → ℤ → ZMod 2} {M₁ : G₁ → ℤ} {g : G₁ ⊕ XQ ≃ X₂}
    {b₂ : X₂ → X₂ → ℤ → ZMod 2} {bQ : XQ → XQ → ℤ → ZMod 2} {f₁ : G₁ → X₂ → ℤ → ZMod 2}
    {f₂ : X₂ → XQ → ℤ → ZMod 2} {Hn : G₁ → XQ → ℤ → ZMod 2} {A : X₂ → Ω}
    (T : IsTwistedTriangle {j : ℤ | j < (n : ℤ)} g c₁ b₂ bQ f₁ f₂ Hn A)
    {cls₁ : G₁ → ZMod P} {cls₂ : X₂ → ZMod P} {clsQ : XQ → ZMod P}
    (hg₁ : ∀ x, cls₂ (g (Sum.inl x)) = cls₁ x) (hgQ : ∀ q, cls₂ (g (Sum.inr q)) = clsQ q)
    (hk₁ : ∀ x y j, c₁ x y j ≠ 0 → cls₁ y = cls₁ x)
    (hk₂ : ∀ x y j, b₂ x y j ≠ 0 → cls₂ y = cls₂ x)
    (hkQ : ∀ x y j, bQ x y j ≠ 0 → clsQ y = clsQ x)
    (hkf₁ : ∀ x y j, f₁ x y j ≠ 0 → cls₂ y = cls₁ x)
    (hkf₂ : ∀ x y j, f₂ x y j ≠ 0 → clsQ y = cls₂ x)
    {gr₀ : X₂ ⊕ XQ → ℤ} (hgr₀ : IsGradedBy (coneCoeff b₂ bQ f₂) gr₀)
    {c₀ : G₀ → G₀ → ℤ → ZMod 2} {b : X → X → ℤ → ZMod 2} {lab : X → ℤ}
    {ev eh : X → G₀ → ℤ → ZMod 2} {gm : X₂ → X → ℤ → ZMod 2}
    {km : XQ → G₀ × ZMod (P * m) → ℤ → ZMod 2} {Hs : X₂ → G₀ × ZMod (P * m) → ℤ → ZMod 2}
    (S : IsNaturalitySquare {j : ℤ | j < (n : ℤ)} b₂ bQ f₂ b (copiesCoeff c₀ (P * m))
      (splitCoeff lab ev eh (P * m) (P * step)) gm km Hs)
    (hgm : IsHatBijective b₂ b gm) (hkm : IsHatBijective bQ (copiesCoeff c₀ (P * m)) km)
    (hgmk : ∀ x y j, gm x y j ≠ 0 → (lab y : ZMod P) = cls₂ x)
    (hkmk : ∀ q p j, km q p j ≠ 0 → (ZMod.cast p.2 : ZMod P) = clsQ q)
    (e₀ : G₀ ≃ G)
    (hc₀ : ∀ x y (j : ℕ), c₀ x y j = (C.differential (single (e₀ x) 1) (e₀ y)).coeff (single 0 j))
    {gr : X → ℤ} (hbgr : IsGradedBy b gr) (hb : ∀ x y j, b x y j ≠ 0 → lab x = lab y)
    {σ : ℤ → ℤ} {τ : ZMod (P * m) → ℤ} {d' : ℤ}
    (hdeg₁ : ∀ p q j, squareCoeff gm km Hs p q j ≠ 0 →
      Sum.elim gr (fun q : G₀ × ZMod (P * m) => C.maslov (e₀ q.1) + τ q.2) q =
        gr₀ p + 2 * j + d')
    {a M N' : ℤ}
    (hlab : ∀ x, lab x ∈ Set.Ico ((P : ℤ) * a) (P * (a + (m + step))))
    (hMa : a ≤ M) (hNa : N' ≤ a + (m + step)) (hNstep : N' ≤ M + step + m) (hNm : N' ≤ M + m)
    (hτv : ∀ t ∈ Set.Ico ((P : ℤ) * M) (P * (a + (m + step))),
      τ (t : ZMod (P * m)) = σ t - 1)
    (hτh : ∀ t ∈ Set.Ico ((P : ℤ) * a) (P * N'),
      τ ((t + P * step : ℤ) : ZMod (P * m)) = σ t + 2 * s t - 1)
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
      ∀ μ ∈ (Ψ t (single x 1) v).support, C.maslov v - 2 * (μ 0 : ℤ) + σ t = gr x)
    (hev : ∀ x y, ∀ j < (n : ℤ),
      ev x y j = if (P : ℤ) * M ≤ lab x then classCounts Ψ e₀ (fun _ _ => 0) x y j else 0)
    (nev : ∀ x y j, j < 0 → ev x y j = 0) (neh : ∀ x y j, j < 0 → eh x y j = 0)
    (heh₀ : ∀ x, (P : ℤ) * N' ≤ lab x → ∀ y, ∀ j < (n : ℤ), eh x y j = 0)
    (hehd : ∀ x y, ∀ j < (n : ℤ), convolve b eh x y j = convolve eh c₀ x y j)
    (hflip : ∀ t ∈ Set.Ico ((P : ℤ) * a) (P * (a + (m + step))), t < P * N' →
      ∃ H : ({x // lab x = t} × plusLevels →₀ ZMod 2) →ₗ[ZMod 2] (bComplex C).Chain,
        (∀ u, H (lowerLevel (ZMod 2) _ plusLevels u) = (bComplex C).U (H u)) ∧
        IsHomogeneous (levelDegree fun x : {x // lab x = t} => gr x) (bComplex C).grading
          (1 - σ t - 2 * s t) H ∧
        ∀ u, (flipEquivalence C hC).1 (copyModel e₀ (fun v => -C.alexander v)
            (mem_bRegion'_iff C.alexander)
              (levelMap (coeffCounts (Ψ t) e₀ fun v => C.alexander v - s t) plusLevels u)) +
            copyModel e₀ (fun _ => 0) (mem_bRegion_iff C.alexander)
              (levelMap (fun x : {x // lab x = t} => eh x) plusLevels u) =
          H (levelDifferential (fun x y : {x // lab x = t} => b x y) plusLevels u) +
            (bComplex C).differential (H u))
    {i : ℤ} (hi₀ : 0 ≤ i) (hiP : i < P) {s' sh : ℤ → ℤ} (hs' : ∀ k, s' k = s (i + P * k))
    (hwin : IsWindow C s' step M N') {c : ℤ}
    (hσ : ∀ k ∈ Set.Ico M N', σ (i + P * k) = sh k - c)
    (hτ : ∀ k ∈ Set.Ico (M + step) N', τ ((i + P * k : ℤ) : ZMod (P * m)) = sh k - 1 - c)
    {S₁ : Set G₁} (hS₁ : ∀ x, x ∈ S₁ ↔ cls₁ x = (i : ZMod P)) {d : ℤ}
    (hlead : ∀ x ∈ S₁, gr₀ (Sum.inl (g (Sum.inl x))) = M₁ x + d) :
    Nonempty (SurgeryComparisonData hC s' step sh (fun x y : S₁ => c₁ x y)
      (fun x : S₁ => M₁ x) n) := by
  classical
  have hP : (0 : ℤ) < P := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne P)
  have hdvd : P ∣ P * m := dvd_mul_right P m
  have hPm : NeZero (P * m) := ⟨mul_ne_zero (NeZero.ne P) (NeZero.ne m)⟩
  -- the counts of the target keep the residue
  have hkc : ∀ p q j, copiesCoeff c₀ (P * m) p q j ≠ 0 →
      (ZMod.cast q.2 : ZMod P) = ZMod.cast p.2 := fun p q j h => by
    rw [show p.2 = q.2 from by_contra fun e => h (if_neg e)]
  have hkb : ∀ x y j, b x y j ≠ 0 → (lab y : ZMod P) = (lab x : ZMod P) := fun x y j h => by
    rw [hb x y j h]
  have hksplit : ∀ x p j, splitCoeff lab ev eh (P * m) (P * step) x p j ≠ 0 →
      (ZMod.cast p.2 : ZMod P) = (lab x : ZMod P) := fun x p j h => by
    simp only [splitCoeff] at h
    by_cases h₁ : p.2 = ((lab x : ℤ) : ZMod (P * m))
    · rw [h₁, ZMod.cast_intCast hdvd]
    · rw [if_neg h₁, zero_add] at h
      rw [show p.2 = ((lab x + P * step : ℤ) : ZMod (P * m)) from
        by_contra fun e => h (if_neg e), ZMod.cast_intCast hdvd]
      simp
  obtain ⟨Hn', T', hkHn⟩ := T.exists_keeps_null (u₁ := cls₁) (u₂ := cls₂) (v := clsQ) hk₁ hkQ hkf₁
    hkf₂
  obtain ⟨Hs', S', hkHs⟩ := S.exists_keeps_homotopy (u := cls₂) (v := clsQ)
    (u' := fun x => (lab x : ZMod P)) (v' := fun p => ZMod.cast p.2) hk₂ hkf₂ hkc hksplit hgmk hkmk
  -- the index types of the residue
  let ι₁ : S₁ → G₁ := Subtype.val
  let ι₂ : {y // cls₂ y = (i : ZMod P)} → X₂ := Subtype.val
  let ιQ : {q // clsQ q = (i : ZMod P)} → XQ := Subtype.val
  let ι : {x // (lab x : ZMod P) = (i : ZMod P)} → X := Subtype.val
  let κ : G₀ × ZMod m → G₀ × ZMod (P * m) := Prod.map id (classCopy P m i)
  have hκ : Function.Injective κ := Function.injective_id.prodMap
    (classCopy_injective i (Nat.pos_of_ne_zero (NeZero.ne P)))
  have hκr : ∀ p : G₀ × ZMod (P * m), (ZMod.cast p.2 : ZMod P) = (i : ZMod P) →
      p ∈ Set.range κ := fun p hp => by
    obtain ⟨u, hu⟩ := (mem_range_classCopy (m := m) i p.2).2 hp
    exact ⟨(p.1, u), Prod.ext rfl hu⟩
  have hκc : ∀ p, (ZMod.cast (κ p).2 : ZMod P) = (i : ZMod P) := fun p =>
    (mem_range_classCopy i _).1 ⟨p.2, rfl⟩
  let g' : S₁ ⊕ {q // clsQ q = (i : ZMod P)} ≃ {y // cls₂ y = (i : ZMod P)} :=
    Equiv.ofBijective (fun p => ⟨g (Sum.map Subtype.val Subtype.val p), by
      rcases p with x | q
      · exact (hg₁ x.1).trans ((hS₁ x.1).1 x.2)
      · exact (hgQ q.1).trans q.2⟩)
    ⟨fun p q h => (Function.Injective.sumMap Subtype.val_injective Subtype.val_injective)
      (g.injective (congrArg Subtype.val h)), fun y => by
        obtain ⟨x | q, hy⟩ := g.surjective y.1
        · exact ⟨Sum.inl ⟨x, (hS₁ x).2 ((hg₁ x).symm.trans (hy ▸ y.2))⟩, Subtype.ext hy⟩
        · exact ⟨Sum.inr ⟨q, (hgQ q).symm.trans (hy ▸ y.2)⟩, Subtype.ext hy⟩⟩
  have kS : ∀ {Z : Type} {w : Z → ZMod P} {c' : G₁ → Z → ℤ → ZMod 2},
      (∀ x y j, c' x y j ≠ 0 → w y = cls₁ x) →
        KeepsClass ι₁ (Subtype.val : {z // w z = (i : ZMod P)} → Z) c' :=
    fun h x y j hj => ⟨⟨y, (h _ y j hj).trans ((hS₁ x.1).1 x.2)⟩, rfl⟩
  have T'' := T'.comap (ι₁ := ι₁) (ι₂ := ι₂) (ιQ := ιQ) Subtype.val_injective
    Subtype.val_injective Subtype.val_injective g' (fun p => rfl)
    (fun x y j hj => ⟨⟨y, (hS₁ y).2 ((hk₁ _ y j hj).trans ((hS₁ x.1).1 x.2))⟩, rfl⟩)
    (keepsClass_of_colour _ hk₂) (keepsClass_of_colour _ hkQ) (kS hkf₁)
    (keepsClass_of_colour _ hkf₂) (kS hkHn)
  have kκ : ∀ {Z : Type} {w : Z → ZMod P} {c' : Z → G₀ × ZMod (P * m) → ℤ → ZMod 2},
      (∀ z p j, c' z p j ≠ 0 → (ZMod.cast p.2 : ZMod P) = w z) →
        KeepsClass (Subtype.val : {z // w z = (i : ZMod P)} → Z) κ c' :=
    fun h z p j hj => hκr p ((h _ p j hj).trans z.2)
  have kc₀ : KeepsClass κ κ (copiesCoeff c₀ (P * m)) := fun p q j hj =>
    hκr q ((hkc _ q j hj).trans (hκc p))
  have S'' := S'.comap (ι := ι₂) (κ := ιQ) (ι' := ι) (κ' := κ) Subtype.val_injective
    Subtype.val_injective Subtype.val_injective hκ (keepsClass_of_colour _ hk₂)
    (keepsClass_of_colour _ hkQ) (keepsClass_of_colour _ hkf₂) (keepsClass_of_colour _ hkb)
    (kκ hksplit) (keepsClass_of_colour _ hgmk) (kκ hkmk) (kκ fun z p j h => (hkHs z p j h).2)
  have hgm' : IsHatBijective (comapCoeff ι₂ ι₂ b₂) (comapCoeff ι ι b) (comapCoeff ι₂ ι gm) :=
    isHatBijective_comapCoeff Subtype.val_injective Subtype.val_injective hgm
      (keepsClass_of_colour _ hk₂) (keepsClass_of_colour _ hkb) (keepsClass_of_colour _ hgmk)
      (keepsClass_of_colour_flip _ hk₂) (keepsClass_of_colour_flip _ hkb)
      (keepsClass_of_colour_flip _ hgmk)
  have hkm' : IsHatBijective (comapCoeff ιQ ιQ bQ) (comapCoeff κ κ (copiesCoeff c₀ (P * m)))
      (comapCoeff ιQ κ km) :=
    isHatBijective_comapCoeff Subtype.val_injective hκ hkm (keepsClass_of_colour _ hkQ) kc₀
      (kκ hkmk) (keepsClass_of_colour_flip _ hkQ)
      (fun p q j hj => hκr q ((hkc q _ j hj).symm.trans (hκc p)))
      (fun p q j hj => ⟨⟨q, (hkmk q _ j hj).symm.trans (hκc p)⟩, rfl⟩)
  -- the labels of the residue
  set lab' : {x // (lab x : ZMod P) = (i : ZMod P)} → ℤ := fun x => (lab x.1 - i) / P with hlab'
  have hl : ∀ x : {x // (lab x : ZMod P) = (i : ZMod P)}, lab x.1 = i + P * lab' x := fun x => by
    have := (ZMod.intCast_eq_intCast_iff_dvd_sub i (lab x.1) P).1 x.2.symm
    simp only [hlab']
    rw [Int.mul_ediv_cancel' this]
    ring
  have hlo : ∀ {r k : ℤ}, (P : ℤ) * r ≤ i + P * k ↔ r ≤ k := fun {r k} =>
    ⟨fun h => by
      by_contra hk
      nlinarith [mul_le_mul_of_nonneg_left (show k + 1 ≤ r by omega) hP.le],
    fun h => by nlinarith [mul_le_mul_of_nonneg_left h hP.le]⟩
  have hhi : ∀ {r k : ℤ}, i + P * k < P * r ↔ k < r := fun {r k} => by
    rw [← not_le, hlo, not_le]
  have hmem : ∀ {r r' k : ℤ},
      i + P * k ∈ Set.Ico ((P : ℤ) * r) (P * r') ↔ k ∈ Set.Ico r r' := fun {r r' k} => by
    simp only [Set.mem_Ico, hlo, hhi]
  have esplit : comapCoeff ι κ (splitCoeff lab ev eh (P * m) (P * step)) =
      splitCoeff lab' (fun x => ev x.1) (fun x => eh x.1) m step := by
    refine funext₃ fun x p j => ?_
    have hinj := classCopy_injective (m := m) i (Nat.pos_of_ne_zero (NeZero.ne P))
    simp only [comapCoeff, splitCoeff, ι, κ, Prod.map_fst, Prod.map_snd, id_eq]
    have e₁ : ((lab x.1 : ℤ) : ZMod (P * m)) = classCopy P m i (lab' x : ZMod m) := by
      rw [classCopy_intCast, hl x]
    have e₂ : ((lab x.1 + P * step : ℤ) : ZMod (P * m)) =
        classCopy P m i ((lab' x + step : ℤ) : ZMod m) := by
      rw [classCopy_intCast, hl x]
      ring_nf
    rw [e₁, e₂]
    simp only [hinj.eq_iff]
  have ecopies : comapCoeff κ κ (copiesCoeff c₀ (P * m)) = copiesCoeff c₀ m := by
    refine funext₃ fun p q j => ?_
    simp only [comapCoeff, copiesCoeff, κ, Prod.map_fst, Prod.map_snd, id_eq,
      (classCopy_injective (m := m) i (Nat.pos_of_ne_zero (NeZero.ne P))).eq_iff]
  rw [esplit, ecopies] at S''
  rw [ecopies] at hkm'
  -- the class maps on the fibres of the residue
  let eF : ∀ k, {x // lab' x = k} ≃ {x // lab x = i + P * k} := fun k =>
    { toFun := fun x => ⟨x.1.1, by rw [hl, x.2]⟩
      invFun := fun x => ⟨⟨x.1, by rw [x.2]; simp⟩, by
        simp only [hlab']
        rw [x.2, add_sub_cancel_left, Int.mul_ediv_cancel_left _ hP.ne']⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  refine nonempty_surgeryComparisonData_of_glue (C := C) (s := s') (sh := sh)
    (gr₀ := fun p => gr₀ (Sum.map Subtype.val Subtype.val p)) (d := d) (d' := d')
    (gr := fun x => gr x.1) (σ := fun k => σ (i + P * k))
    (τ := fun u => τ (classCopy P m i u)) (a := a) (M := M) (N' := N') (c := c)
    (W := Finset.Ico a N') (Ψ := fun k => renameMap (eF k) (Ψ (i + P * k)))
    (δ := fun k => renameDifferential (eF k) (δ (i + P * k))) hn T'' ?_ ?_ S'' hgm' hkm' e₀ hc₀
    ⟨fun x y j hj => hbgr.eq_zero_of_neg x.1 y.1 j hj,
      fun x y j hj => hbgr.degree_eq x.1 y.1 j hj⟩
    (fun x y j hj => by
      have := hb _ _ j hj
      simp only [hlab']
      rw [show ι x = x.1 from rfl, show ι y = y.1 from rfl] at this
      rw [this])
    ?_ (fun x => hmem.1 (hl x ▸ hlab x.1)) hwin hMa hNa hNstep hNm hσ ?_ ?_ ?_
    (fun k hk => ⟨(Finset.mem_Ico.1 hk).1, (Finset.mem_Ico.1 hk).2.trans_le hNa⟩)
    (fun k hk => ?_) (fun k hk x y j => ?_)
    (fun k hk => renameMap_comm (eF k) (hfd _ (hmem.2 hk))) (fun k hk hkW => ?_) (fun k hk => ?_)
    (fun k hk x v μ hμ => ?_) (fun x y j hj => ?_) (fun x y j hj => nev x.1 y j hj)
    (fun x y j hj => neh x.1 y j hj) (fun x hx y j hj => heh₀ x.1 (hl x ▸ hlo.2 hx) y j hj)
    (fun x y j hj => ?_) (fun k hk hkN => ?_)
  · -- the grading of the cone
    refine ⟨fun p q j hj => ?_, fun p q j h => hgr₀.degree_eq _ _ j ?_⟩
    · have h := hgr₀.eq_zero_of_neg (Sum.map Subtype.val Subtype.val p)
        (Sum.map Subtype.val Subtype.val q) j hj
      rcases p with p | p <;> rcases q with q | q <;> exact h
    · rcases p with p | p <;> rcases q with q | q <;> exact h
  · exact fun x => hlead x.1 x.2
  · -- the degree of the square
    intro p q j hj
    have h := hdeg₁ (Sum.map Subtype.val Subtype.val p) (Sum.map Subtype.val κ q) j
    rcases p with p | p <;> rcases q with q | q
    · exact h hj
    · exact h (hkHs _ _ j hj).1
    · simp [squareCoeff] at hj
    · exact h hj
  · intro k hk
    rw [classCopy_intCast]
    exact hτ k hk
  · intro k hk
    rw [classCopy_intCast]
    exact hτv _ (hmem.2 hk)
  · intro k hk
    rw [classCopy_intCast, hs', show i + (P : ℤ) * (k + step) = i + P * k + P * step by ring]
    exact hτh _ (hmem.2 hk)
  · rw [hs']
    exact hasLevelLE_renameMap (eF k) (hlev _ (hmem.2 hk))
  · rw [renameDifferential_single]
    exact hδ _ (hmem.2 hk) (eF k x) (eF k y) j
  · rw [hs']
    refine bijective_hookPart_rename (eF k) (hhook _ (hmem.2 hk) (hlo.2 ?_))
    exact not_lt.1 fun h => hkW (Finset.mem_Ico.2 ⟨hk.1, h⟩)
  · have hk' : i + P * k ∈ Set.Ico ((P : ℤ) * a) (P * (a + (m + step))) :=
      hmem.2 ⟨(Finset.mem_Ico.1 hk).1, (Finset.mem_Ico.1 hk).2.trans_le hNa⟩
    have := bijective_homologyMap_hookPart_rename (eF k) (hlev _ hk') (hfd _ hk')
      (hhom _ hk' (hhi.2 (Finset.mem_Ico.1 hk).2))
    have key : ∀ r (hr : r = s (i + P * k)) (h : HasLevelLE (renameMap (eF k) (Ψ (i + P * k)))
        C.alexander r), Function.Bijective (homologyMap (hookPart (renameMap (eF k)
          (Ψ (i + P * k))) C.alexander r) (hookPart_comm h (renameMap_comm (eF k) (hfd _ hk')))) :=
      by
        rintro r rfl h
        exact this
    exact key _ (hs' k) ((hs' k).symm ▸ hasLevelLE_renameMap (eF k) (hlev _ hk'))
  · rw [renameMap_single] at hμ
    exact hdeg _ (hmem.2 hk) _ v μ hμ
  · rw [hev x.1 y j hj]
    have h : classCounts (fun k => renameMap (eF k) (Ψ (i + P * k))) e₀ (fun _ _ => 0) x =
        classCounts Ψ e₀ (fun _ _ => 0) x.1 := by
      rw [← coeffCounts_label Ψ e₀ (fun _ _ => 0) x.1 (i + P * lab' x) (hl x)]
      refine funext₂ fun y j => ?_
      simp only [classCounts, coeffCounts, renameMap_single]
      rfl
    rw [h, hl x]
    simp only [hlo]
  · have key := hehd x.1 y j hj
    rw [← convolve_comapCoeff (μ := fun v : G₀ => v) Subtype.val_injective eh
      (keepsClass_of_colour _ hkb) x y j] at key
    exact key
  · obtain ⟨H, hU, hh, hH⟩ := hflip _ (hmem.2 hk) (hhi.2 hkN)
    refine ⟨H ∘ₗ lmapDomain (ZMod 2) (ZMod 2) (Prod.map (eF k) id), fun u => ?_, ?_, fun u => ?_⟩
    · rw [LinearMap.comp_apply, LinearMap.comp_apply, lmapDomain_apply, lmapDomain_apply,
        ← lowerLevel_mapDomain]
      exact hU _
    · rintro ⟨x, l⟩ p hp
      rw [LinearMap.comp_apply, lmapDomain_apply, mapDomain_single] at hp
      rw [hs']
      exact hh (eF k x, l) p hp
    · have hs₁ : IsSummable (coeffCounts (Ψ (i + P * k)) e₀
          fun v => C.alexander v - s (i + P * k)) plusLevels :=
        isSummable_of_bddBelow (coeffCounts_shift_neg (hlev _ (hmem.2 hk)) e₀) bddBelow_Ici
      have hs₂ : IsSummable (fun x : {x // lab x = i + P * k} => eh x) plusLevels :=
        isSummable_of_bddBelow (fun x => neh x.1) bddBelow_Ici
      have := hH (mapDomain (Prod.map (eF k) id) u)
      rw [levelMap_mapDomain hs₁, levelMap_mapDomain hs₂,
        levelDifferential_mapDomain (eF k) (c := fun x y : {x // lab x = i + P * k} => b x y)
          (isSummable_of_bddBelow (fun x y => hbgr.eq_zero_of_neg x.1 y.1) bddBelow_Ici)] at this
      simp only [LinearMap.comp_apply, lmapDomain_apply]
      rw [hs', show coeffCounts (renameMap (eF k) (Ψ (i + P * k))) e₀
          (fun v => C.alexander v - s (i + P * k)) = fun x => coeffCounts (Ψ (i + P * k)) e₀
          (fun v => C.alexander v - s (i + P * k)) (eF k x) from funext₃ fun x y j => by
        simp only [coeffCounts, renameMap_single]]
      exact this

end KnotFloer.SurgeryFormula

end
