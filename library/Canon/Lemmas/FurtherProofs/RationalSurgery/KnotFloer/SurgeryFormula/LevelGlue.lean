/-
The data of a level from a square to class maps of which only a window is bijective on homology.
-/
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.GlueSquare
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.LevelData
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.SquareChain

/-!
# The data of a level from the maps before the gluing

Let a twisted triangle of a class be moved by a square to a middle complex each label of which has
a class map, the first split map being its coefficients at `w` and the second homotopic to the
flip after those at `z`.  The maps need only be bijective on the homology of the hook on a window
and bijective onto it off the window: the square followed by the gluing of the models on the
window gives the comparisons of `SurgeryComparisonData`.

## Main results

* `KnotFloer.SurgeryFormula.nonempty_surgeryComparisonData_of_glue`: the data of a level.
-/

noncomputable section

open Finsupp HeegaardFloer FloerAnalysis FloerAnalysis.FlavourLevels
  FurtherProofs.RationalSurgery.FloerAnalysis.GradedTower

namespace FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

open _root_.KnotFloer _root_.KnotFloer.SurgeryFormula
open FurtherProofs.RationalSurgery

/-- The coefficient ring, polynomials in one variable over the field with two elements. -/
@[reducible] private def FU : Type := MvPolynomial (Fin 1) (ZMod 2)

/-- The degree of a composite of counts. -/
private theorem degree_convolve {X Y Z : Type*} {u : X → ℤ} {v : Y → ℤ} {w : Z → ℤ} {d d' : ℤ}
    {a : X → Y → ℤ → ZMod 2} {b : Y → Z → ℤ → ZMod 2}
    (ha : ∀ x y n, a x y n ≠ 0 → v y = u x + 2 * n + d)
    (hb : ∀ y z n, b y z n ≠ 0 → w z = v y + 2 * n + d') {x : X} {z : Z} {n : ℤ}
    (h : convolve a b x z n ≠ 0) : w z = u x + 2 * n + (d + d') := by
  obtain ⟨y, hy⟩ := not_forall.1 fun hc => h (finsum_eq_zero_of_forall_eq_zero hc)
  obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hy
  have := ha x y i (left_ne_zero_of_mul hi)
  have := hb y z (n - i) (right_ne_zero_of_mul hi)
  omega

/-- **The data of a level after the gluing.**  The square of the twisted triangle ends at a
complex with a class map on each label; composed with the gluing on the window it gives the
comparisons with the cone. -/
theorem nonempty_surgeryComparisonData_of_glue {X G G₀ : Type} [Finite X] [Finite G] [Finite G₀]
    {C : KnotComplex G} {hC : HasFlipEquivalence C} {s : ℤ → ℤ} {step : ℤ} {sh : ℤ → ℤ} {n : ℕ}
    (hn : 0 < n) {G₁ X₂ XQ Ω : Type} [Finite G₁] [Finite X₂] [Finite XQ] [LinearOrder Ω] {m : ℕ}
    [NeZero m] {c₁ : G₁ → G₁ → ℤ → ZMod 2} {M₁ : G₁ → ℤ} {g : G₁ ⊕ XQ ≃ X₂}
    {b₂ : X₂ → X₂ → ℤ → ZMod 2} {bQ : XQ → XQ → ℤ → ZMod 2} {f₁ : G₁ → X₂ → ℤ → ZMod 2}
    {f₂ : X₂ → XQ → ℤ → ZMod 2} {Hn : G₁ → XQ → ℤ → ZMod 2} {A : X₂ → Ω}
    (T : IsTwistedTriangle {j : ℤ | j < (n : ℤ)} g c₁ b₂ bQ f₁ f₂ Hn A)
    {gr₀ : X₂ ⊕ XQ → ℤ} (hgr₀ : IsGradedBy (coneCoeff b₂ bQ f₂) gr₀) {d : ℤ}
    (hlead : ∀ x, gr₀ (Sum.inl (g (Sum.inl x))) = M₁ x + d)
    {c₀ : G₀ → G₀ → ℤ → ZMod 2} {b : X → X → ℤ → ZMod 2} {lab : X → ℤ}
    {ev eh : X → G₀ → ℤ → ZMod 2} {gm : X₂ → X → ℤ → ZMod 2}
    {km : XQ → G₀ × ZMod m → ℤ → ZMod 2} {Hs : X₂ → G₀ × ZMod m → ℤ → ZMod 2}
    (S : IsNaturalitySquare {j : ℤ | j < (n : ℤ)} b₂ bQ f₂ b (copiesCoeff c₀ m)
      (splitCoeff lab ev eh m step) gm km Hs)
    (hgm : IsHatBijective b₂ b gm) (hkm : IsHatBijective bQ (copiesCoeff c₀ m) km)
    (e₀ : G₀ ≃ G)
    (hc₀ : ∀ x y (j : ℕ), c₀ x y j = (C.differential (single (e₀ x) 1) (e₀ y)).coeff (single 0 j))
    {gr : X → ℤ} (hbgr : IsGradedBy b gr) (hb : ∀ x y j, b x y j ≠ 0 → lab x = lab y)
    {σ : ℤ → ℤ} {τ : ZMod m → ℤ} {d' : ℤ}
    (hdeg₁ : ∀ p q j, squareCoeff gm km Hs p q j ≠ 0 →
      Sum.elim gr (fun q : G₀ × ZMod m => C.maslov (e₀ q.1) + τ q.2) q = gr₀ p + 2 * j + d')
    {a M N' c : ℤ} (hlab : ∀ x, lab x ∈ Set.Ico a (a + (m + step)))
    (hwin : IsWindow C s step M N') (hMa : a ≤ M) (hNa : N' ≤ a + (m + step))
    (hNstep : N' ≤ M + step + m) (hNm : N' ≤ M + m)
    (hσ : ∀ k ∈ Set.Ico M N', σ k = sh k - c)
    (hτ : ∀ t ∈ Set.Ico (M + step) N', τ (t : ZMod m) = sh t - 1 - c)
    (hτv : ∀ k ∈ Set.Ico M (a + (m + step)), τ (k : ZMod m) = σ k - 1)
    (hτh : ∀ k ∈ Set.Ico a N', τ ((k + step : ℤ) : ZMod m) = σ k + 2 * s k - 1)
    {W : Finset ℤ} (hW : ∀ k ∈ W, k ∈ Set.Ico a (a + (m + step)))
    {Ψ : ∀ k, ({x // lab x = k} →₀ FU) →ₗ[FU] (G →₀ FU)}
    {δ : ∀ k, ({x // lab x = k} →₀ FU) →ₗ[FU] ({x // lab x = k} →₀ FU)}
    (hlev : ∀ k ∈ Set.Ico a (a + (m + step)), HasLevelLE (Ψ k) C.alexander (s k))
    (hδ : ∀ k ∈ Set.Ico a (a + (m + step)), ∀ (x y : {x // lab x = k}) (j : ℕ),
      b x y j = (δ k (single x 1) y).coeff (single 0 j))
    (hfd : ∀ k ∈ Set.Ico a (a + (m + step)), Ψ k ∘ₗ δ k = C.differential ∘ₗ Ψ k)
    (hhook : ∀ k ∈ Set.Ico a (a + (m + step)), k ∉ W →
      Function.Bijective (hookPart (Ψ k) C.alexander (s k)))
    (hhom : ∀ k (hk : k ∈ W), Function.Bijective (homologyMap (hookPart (Ψ k) C.alexander (s k))
      (hookPart_comm (hlev k (hW k hk)) (hfd k (hW k hk)))))
    (hdeg : ∀ k ∈ Set.Ico a (a + (m + step)), ∀ (x : {x // lab x = k}) v,
      ∀ μ ∈ (Ψ k (single x 1) v).support, C.maslov v - 2 * (μ 0 : ℤ) + σ k = gr x)
    (hev : ∀ x y, ∀ j < (n : ℤ),
      ev x y j = if M ≤ lab x then classCounts Ψ e₀ (fun _ _ => 0) x y j else 0)
    (nev : ∀ x y j, j < 0 → ev x y j = 0) (neh : ∀ x y j, j < 0 → eh x y j = 0)
    (heh₀ : ∀ x, N' ≤ lab x → ∀ y, ∀ j < (n : ℤ), eh x y j = 0)
    (hehd : ∀ x y, ∀ j < (n : ℤ), convolve b eh x y j = convolve eh c₀ x y j)
    (hflip : ∀ k ∈ Set.Ico a (a + (m + step)), k < N' →
      ∃ H : ({x // lab x = k} × plusLevels →₀ ZMod 2) →ₗ[ZMod 2] (bComplex C).Chain,
        (∀ u, H (lowerLevel (ZMod 2) _ plusLevels u) = (bComplex C).U (H u)) ∧
        IsHomogeneous (levelDegree fun x : {x // lab x = k} => gr x) (bComplex C).grading
          (1 - σ k - 2 * s k) H ∧
        ∀ u, (flipEquivalence C hC).1 (copyModel e₀ (fun v => -C.alexander v)
            (mem_bRegion'_iff C.alexander)
              (levelMap (coeffCounts (Ψ k) e₀ fun v => C.alexander v - s k) plusLevels u)) +
            copyModel e₀ (fun _ => 0) (mem_bRegion_iff C.alexander)
              (levelMap (fun x : {x // lab x = k} => eh x) plusLevels u) =
          H (levelDifferential (fun x y : {x // lab x = k} => b x y) plusLevels u) +
            (bComplex C).differential (H u)) :
    Nonempty (SurgeryComparisonData hC s step sh c₁ M₁ n) := by
  classical
  have hneg₀ : ∀ x y j, j < 0 → c₀ x y j = 0 := fun x y j hj => by
    simpa [coneCoeff, copiesCoeff] using S.neg_target (Sum.inr (x, 0)) (Sum.inr (y, 0)) j hj
  obtain ⟨Tc, hTneg, hT, hTdeg⟩ := exists_flipCounts hC e₀
  obtain ⟨Hh, S', hdeg'⟩ := exists_gluedSquare (W := W) (M := M) (N' := N') (m := m) hlev hδ hfd
    hhook hdeg hTneg hT hbgr hb hlab hW hneg₀ hc₀ hτh hev nev neh heh₀ hehd hflip
  obtain ⟨f, δ', hf⟩ := exists_gluedLevelMaps (W := W) (M := M) (N' := N') hlev hδ hfd hhook hdeg
    hTneg hT
  have hgr' := isGradedBy_gluedCone (m := m) (step := step) (W := W) (M := M) (N' := N') hlev hδ
    hfd hhook hdeg hTneg hT hbgr hlab hW hneg₀ hc₀ hTdeg hτv hτh
  have ng := fun x y j (hj : j < 0) => S.neg_square (.inl x) (.inl y) j hj
  have hkm' : convolve km (mapCoeff (ZMod 2) (id : G₀ × ZMod m → G₀ × ZMod m)) = km :=
    funext₃ fun p q j => by
      rcases lt_or_ge j 0 with hj | hj
      · rw [convolve_of_neg _ _ _ _ hj]
        exact (S.neg_square (.inr p) (.inr q) j hj).symm
      · exact convolve_mapCoeff_right (Equiv.refl _) km p q hj
  have hW' : ∀ k ∈ W, HasLevelLE (Ψ k) C.alexander (s k) := fun k hk => hlev k (hW k hk)
  have hbij : IsHatBijective b₂
      (gluedCoeff lab W b fun k => coeffCounts (hookDifferential (s k) C) (Equiv.refl G) fun _ => 0)
      (convolve gm (glueMap lab W (windowCounts C s Ψ))) := by
    refine isHatBijective_convolve (fun x y j hj => ?_) hbgr.eq_zero_of_neg
      (gluedCoeff_neg hbgr.eq_zero_of_neg fun k _ => coeffCounts_neg _ _) ng
      (glueMap_neg fun x v j hj => coeffCounts_neg _ _ _ _ _ hj)
      (fun x y => S.comm_left x y 0 (Int.natCast_pos.2 hn))
      (fun x y => S'.comm_left x y 0 (Int.natCast_pos.2 hn)) hgm
      (isHatBijective_glueMap_windowCounts hb hbgr.eq_zero_of_neg hW'
        (fun k hk => hδ k (hW k hk)) (fun k hk => hfd k (hW k hk)) hhom)
    simpa [coneCoeff] using S.neg_source (.inl x) (.inl y) j hj
  have hmem : ∀ p : GluedLabels lab W G, gluedLabel lab W p ∈ Set.Ico a (a + (m + step)) := by
    rintro (x | q)
    exacts [hlab x.1, hW _ q.1.2]
  have hd₁ : ∀ p q j, gm p q j ≠ 0 → gr q = gr₀ (.inl p) + 2 * j + d' := fun p q j h =>
    hdeg₁ (.inl p) (.inl q) j h
  have hd₂ : ∀ p q j, glueMap lab W (windowCounts C s Ψ) p q j ≠ 0 →
      gluedDegree C s lab W gr σ q = gr p + 2 * j + 0 := fun p q j h => by
    simpa using hdeg' (.inl p) (.inl q) j h
  have hd₃ : ∀ p q j, splitCoeff lab 0 Hh m step p q j ≠ 0 →
      C.maslov (e₀ q.1) + τ q.2 = gr p + 2 * j + 0 := fun p q j h => by
    simpa using hdeg' (.inl p) (.inr q) j h
  refine nonempty_surgeryComparisonData (a := a) (M := M) (N' := N') (c := c) (d' := d') T hgr₀
    hlead (S.comp S' fun k hk j _ hj => hj.trans_lt hk) hbij (hkm'.symm ▸ hkm) hgr'
    (fun p q j h => ?_) hmem (gluedLabel_eq_of_gluedCoeff hb) hwin hMa hNa hNstep hNm e₀ hc₀ f
    (fun k hk => (hf k hk).1) (fun k hk => (hf k hk).2.1) δ' (fun k hk => (hf k hk).2.2.1)
    (fun k hk => (hf k hk).2.2.2.1) (fun k hk x v μ hμ => ?_) (fun t ht y => ?_)
    (fun p hp y j => ?_) (fun k hk p y j => ?_) (fun p hp y j _ => ?_)
    (fun k hk => ⟨0, fun u => ?_⟩)
    (fun k hk => ⟨0, fun u => by simp, fun p q hq => by simp at hq, fun u => ?_⟩)
  · -- the degree of the composite square
    rcases p with p | p <;> rcases q with q | q <;> simp only [squareCoeff, ne_eq] at h
    · simpa using degree_convolve hd₁ hd₂ h
    · rcases eq_or_ne (convolve gm (splitCoeff lab 0 Hh m step) p q j) 0 with h0 | h0
      · rw [Pi.add_apply, Pi.add_apply, Pi.add_apply, h0, zero_add] at h
        exact hdeg₁ (.inl p) (.inr q) j (by
          rcases lt_or_ge j 0 with hj | hj
          · exact absurd (convolve_of_neg _ _ _ _ hj) h
          · exact fun e => h ((convolve_mapCoeff_right (Equiv.refl _) Hs p q hj).trans e))
      · simpa using degree_convolve hd₁ hd₃ h0
    · exact absurd trivial h
    · rw [hkm'] at h
      exact hdeg₁ (.inr p) (.inr q) j h
  · have hk' : k ∈ Set.Ico a (a + (m + step)) := ⟨hMa.trans hk.1, hk.2.trans_le hNa⟩
    have := (hf k hk').2.2.2.2.1 x v μ hμ
    have := hσ k hk
    simp only [Sum.elim_inl]
    omega
  · have := hτ t ht
    simp only [Sum.elim_inr]
    omega
  · rw [gluedFirst, if_neg (not_le.2 hp)]
    rfl
  · rw [(hf k ⟨hMa.trans hk.1, hk.2⟩).2.2.2.2.2.1 hk.1 p]
  · rw [gluedSecond, if_neg (not_lt.2 hp)]
    rfl
  · simpa using ((hf k ⟨hk.1, hk.2.trans_le ((hwin.2.1).trans hNa)⟩).2.2.2.2.2.2
      (hk.2.trans_le hwin.2.1)).2 u
  · simpa using ((hf k ⟨hMa.trans hk.1, hk.2.trans_le hNa⟩).2.2.2.2.2.2 hk.2).2 u

end FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

end
