/-
The bundle of comparisons at one level from the triangle, the square and the maps of the classes.
-/
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.ClassFar
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Pieces

/-!
# The data of a level from the maps of the classes

Let a twisted triangle of one `Spin^c` class below a level be moved by a square to the first
basepoint of the knot, and let every label have a map over `F₂[U]` onto the knot complex, of
level at most the label and bijective on the hook.  If the first map to the copies has the
coefficients of these at `w` from the start of the window on, and the second is homotopic to the
flip after those at `z` up to its end, then the class has the comparisons of
`SurgeryComparisonData` at the level: in the window the maps of the labels compare with the cone,
and outside it the labels bound the Alexander gradings, so that one of the two maps to the copies
is a quasi-isomorphism.

## Main results

* `KnotFloer.SurgeryFormula.nonempty_surgeryComparisonData`: the data of a level.
-/

noncomputable section

open Finsupp HeegaardFloer FloerAnalysis FloerAnalysis.ConeTails FloerAnalysis.FlavourLevels
  FurtherProofs.RationalSurgery.FloerAnalysis.GradedTower

namespace FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

open _root_.KnotFloer _root_.KnotFloer.SurgeryFormula

/-- The coefficient ring, polynomials in one variable over the field with two elements. -/
@[reducible] private def FU : Type := MvPolynomial (Fin 1) (ZMod 2)

/-- **The data of a level.**  A twisted triangle of a class below `n`, a square to the first
basepoint with both maps bijective on hat homology, a map over `F₂[U]` for each label and the
homotopies with the flip give the comparisons with the cone at the level `n`. -/
theorem nonempty_surgeryComparisonData {G : Type} {C : KnotComplex G}
    {hC : HasFlipEquivalence C} {s : ℤ → ℤ} {step : ℤ} {sh : ℤ → ℤ} {n : ℕ}
    {G₁ X₂ XQ G₂ G₀ W : Type} [Finite G₁] [Finite X₂] [Finite XQ] [Finite G₂] [Finite G₀]
    [LinearOrder W] {m : ℕ} [NeZero m]
    {c₁ : G₁ → G₁ → ℤ → ZMod 2} {M₁ : G₁ → ℤ} {g : G₁ ⊕ XQ ≃ X₂}
    {b₂ : X₂ → X₂ → ℤ → ZMod 2} {bQ : XQ → XQ → ℤ → ZMod 2} {f₁ : G₁ → X₂ → ℤ → ZMod 2}
    {f₂ : X₂ → XQ → ℤ → ZMod 2} {Hn : G₁ → XQ → ℤ → ZMod 2} {A : X₂ → W}
    (T : IsTwistedTriangle {j : ℤ | j < (n : ℤ)} g c₁ b₂ bQ f₁ f₂ Hn A)
    {gr₀ : X₂ ⊕ XQ → ℤ} (hgr₀ : IsGradedBy (coneCoeff b₂ bQ f₂) gr₀) {d : ℤ}
    (hlead : ∀ x, gr₀ (Sum.inl (g (Sum.inl x))) = M₁ x + d)
    {c₀ : G₀ → G₀ → ℤ → ZMod 2} {c₂ : G₂ → G₂ → ℤ → ZMod 2} {lab : G₂ → ℤ}
    {fv fh : G₂ → G₀ → ℤ → ZMod 2} {gm : X₂ → G₂ → ℤ → ZMod 2}
    {km : XQ → G₀ × ZMod m → ℤ → ZMod 2} {Hs : X₂ → G₀ × ZMod m → ℤ → ZMod 2}
    (S : IsNaturalitySquare {j : ℤ | j < (n : ℤ)} b₂ bQ f₂ c₂ (copiesCoeff c₀ m)
      (splitCoeff lab fv fh m step) gm km Hs)
    (hgm : IsHatBijective b₂ c₂ gm) (hkm : IsHatBijective bQ (copiesCoeff c₀ m) km)
    {gr' : G₂ ⊕ G₀ × ZMod m → ℤ}
    (hgr' : IsGradedBy (coneCoeff c₂ (copiesCoeff c₀ m) (splitCoeff lab fv fh m step)) gr')
    {d' : ℤ} (hdeg' : ∀ p q j, squareCoeff gm km Hs p q j ≠ 0 → gr' q = gr₀ p + 2 * j + d')
    {a M N' c : ℤ} (hlab : ∀ x, lab x ∈ Set.Ico a (a + (m + step)))
    (hc₂lab : ∀ x y j, c₂ x y j ≠ 0 → lab x = lab y)
    (hwin : IsWindow C s step M N') (hMa : a ≤ M) (hNa : N' ≤ a + (m + step))
    (hNstep : N' ≤ M + step + m) (hNm : N' ≤ M + m)
    (e₀ : G₀ ≃ G)
    (hc₀ : ∀ x y (j : ℕ), c₀ x y j = (C.differential (single (e₀ x) 1) (e₀ y)).coeff (single 0 j))
    (f : ∀ k, ({x // lab x = k} →₀ FU) →ₗ[FU] (G →₀ FU))
    (hlev : ∀ k ∈ Set.Ico a (a + (m + step)), HasLevelLE (f k) C.alexander (s k))
    (hhook : ∀ k ∈ Set.Ico a (a + (m + step)),
      Function.Bijective (hookPart (f k) C.alexander (s k)))
    (δ : ∀ k, ({x // lab x = k} →₀ FU) →ₗ[FU] ({x // lab x = k} →₀ FU))
    (hδ : ∀ k ∈ Set.Ico a (a + (m + step)), ∀ (x y : {x // lab x = k}) (j : ℕ),
      c₂ x y j = (δ k (single x 1) y).coeff (single 0 j))
    (hfd : ∀ k ∈ Set.Ico a (a + (m + step)), f k ∘ₗ δ k = C.differential ∘ₗ f k)
    (hdeg : ∀ k ∈ Set.Ico M N', ∀ x v, ∀ μ ∈ (f k (single x 1) v).support,
      C.maslov v - 2 * (μ 0 : ℤ) + sh k = gr' (Sum.inl x.1) + c)
    (hcopy : ∀ t ∈ Set.Ico (M + step) N', ∀ y,
      C.maslov (e₀ y) + sh t - 1 = gr' (Sum.inr (y, (t : ZMod m))) + c)
    (hv₀ : ∀ x, lab x < M → ∀ y j, fv x y j = 0)
    (hfv : ∀ k ∈ Set.Ico M (a + (m + step)), ∀ (x : {x // lab x = k}) y j,
      fv x y j = coeffCounts (f k) e₀ (fun _ => 0) x y j)
    (hh₀ : ∀ x, N' ≤ lab x → ∀ y, ∀ j < (n : ℤ), fh x y j = 0)
    (hfar : ∀ k ∈ Set.Ico a M,
      ∃ H : ({x // lab x = k} × plusLevels →₀ ZMod 2) →ₗ[ZMod 2] (bComplex C).Chain,
        ∀ u, (flipEquivalence C hC).1 (copyModel e₀ (fun v => -C.alexander v)
            (mem_bRegion'_iff C.alexander) (levelMap
              (coeffCounts (f k) e₀ fun v => C.alexander v - s k) plusLevels u)) +
            copyModel e₀ (fun _ => 0) (mem_bRegion_iff C.alexander)
              (levelMap (fun x : {x // lab x = k} => fh x) plusLevels u) =
          H (levelDifferential (fun x y : {x // lab x = k} => c₂ x y) plusLevels u) +
            (bComplex C).differential (H u))
    (hflip : ∀ k ∈ Set.Ico M N',
      ∃ H : ({x // lab x = k} × plusLevels →₀ ZMod 2) →ₗ[ZMod 2] (bComplex C).Chain,
        (∀ u, H (lowerLevel (ZMod 2) _ plusLevels u) = (bComplex C).U (H u)) ∧
        IsHomogeneous (levelDegree fun x : {x // lab x = k} => gr' (Sum.inl x.1))
          (bComplex C).grading (c + 1 - sh (k + step)) H ∧
        ∀ u, (flipEquivalence C hC).1 (copyModel e₀ (fun v => -C.alexander v)
            (mem_bRegion'_iff C.alexander) (levelMap
              (coeffCounts (f k) e₀ fun v => C.alexander v - s k) plusLevels u)) +
            copyModel e₀ (fun _ => 0) (mem_bRegion_iff C.alexander)
              (levelMap (fun x : {x // lab x = k} => fh x) plusLevels u) =
          H (levelDifferential (fun x y : {x // lab x = k} => c₂ x y) plusLevels u) +
            (bComplex C).differential (H u)) :
    Nonempty (SurgeryComparisonData hC s step sh c₁ M₁ n) := by
  have hneg₂ : ∀ x y j, j < 0 → c₂ x y j = 0 := fun x y j hj => by
    simpa [coneCoeff] using S.neg_target (Sum.inl x) (Sum.inl y) j hj
  have hneg₀ : ∀ x y j, j < 0 → c₀ x y j = 0 := fun x y j hj => by
    simpa [coneCoeff, copiesCoeff] using S.neg_target (Sum.inr (x, 0)) (Sum.inr (y, 0)) j hj
  have hnegv : ∀ x y j, j < 0 → fv x y j = 0 := fun x y j hj => by
    rcases lt_or_ge (lab x) M with h | h
    · exact hv₀ x h y j
    · rw [hfv (lab x) ⟨h, (hlab x).2⟩ ⟨x, rfl⟩ y j]
      exact coeffCounts_neg _ _ _ _ _ hj
  have hnegh : ∀ x y j, j < 0 → fh x y j = 0 := fun x y j hj => by
    have := S.neg_target (Sum.inl x) (Sum.inr (y, ((lab x + step : ℤ) : ZMod m))) j hj
    simpa [coneCoeff, splitCoeff, hnegv x y j hj] using this
  have hsub : Set.Ico M N' ⊆ Set.Ico a (a + (m + step)) := Set.Ico_subset_Ico hMa hNa
  have hsq₀ : ∀ v, levelDifferential c₀ plusLevels (levelDifferential c₀ plusLevels v) = 0 :=
    fun v => by
      have hd := copyModel_levelDifferential (C := C) e₀ hneg₀ hc₀
      refine (copyModel e₀ (fun _ => 0) (mem_bRegion_iff C.alexander)).injective ?_
      have hsq := LinearMap.congr_fun (bComplex C).differential_sq
        (copyModel e₀ (fun _ => 0) (mem_bRegion_iff C.alexander) v)
      rw [LinearMap.comp_apply, LinearMap.zero_apply] at hsq
      rw [map_zero, hd, hd]
      exact hsq
  obtain ⟨Φ, Kv, Kh, hcomp⟩ := exists_isPlusComparison (s := s) (hC := hC) (sh := sh)
    (fv := fv) (fh := fh) (m := m) (step := step) (gr' := gr') (c := c) e₀ hneg₀ hc₀ hneg₂ f
    (fun k hk => hlev k (hsub hk)) (fun k hk => hhook k (hsub hk)) δ
    (fun k hk => hδ k (hsub hk)) (fun k hk => hfd k (hsub hk)) hdeg hcopy
    (fun k hk => hfv k ⟨hk.1, hk.2.trans_le hNa⟩) hflip
  refine ⟨{
    X₂ := X₂, XQ := XQ, G₂ := G₂, G₀ := G₀, W := W, m := m
    g := g, b₂ := b₂, bQ := bQ, f₁ := f₁, f₂ := f₂, Hn := Hn, A := A, triangle := T
    gr₀ := gr₀, graded₀ := hgr₀, d := d, lead := hlead
    c₀ := c₀, c₂ := c₂, lab := lab, fv := fv, fh := fh, gm := gm, km := km, Hs := Hs
    square := S, gm_bijective := hgm, km_bijective := hkm
    gr' := gr', graded' := hgr', d' := d', square_degree := hdeg'
    a := a, lab_mem := hlab, sq_label := fun k hk => ?_, sq_copy := hsq₀
    keeps_label := hc₂lab, neg_v := hnegv, neg_h := hnegh
    M := M, N' := N', isWindow := hwin, le_start := hMa, end_le := hNa
    end_le_step := hNstep, end_le_copies := hNm
    v_zero := fun x hx y j _ => hv₀ x hx y j, h_zero := hh₀
    h_far := fun k hk => ?_, v_far := fun k hk => ?_
    c := c, Φ := Φ, Φ₀ := copyModel e₀ (fun _ => 0) (mem_bRegion_iff C.alexander)
    Kv := Kv, Kh := Kh, comparison := hcomp }⟩
  · exact levelDifferential_sq_of_classMap (fun x y => hneg₂ x y) (hlev k hk) (hhook k hk)
      (hδ k hk) (hfd k hk)
  · have hk' : k ∈ Set.Ico a (a + (m + step)) :=
      ⟨hk.1, (hk.2.trans_le hwin.2.1).trans_le hNa⟩
    obtain ⟨H, hH⟩ := hfar k hk
    exact isPlusQuasiIso_second (c := fun x y : {x // lab x = k} => c₂ x y)
      (fun x y => hneg₂ x y) hneg₀ hc₀ (hlev k hk') (hhook k hk')
      (hδ k hk') (hfd k hk') hC (hwin.2.2.2 k hk.2).1 hH
  · have hk' : k ∈ Set.Ico a (a + (m + step)) := ⟨(hMa.trans hwin.2.1).trans hk.1, hk.2⟩
    exact isPlusQuasiIso_first (c := fun x y : {x // lab x = k} => c₂ x y)
      (fun x y => hneg₂ x y) hneg₀ hc₀ (hlev k hk') (hhook k hk')
      (hδ k hk') (hfd k hk') (hwin.2.2.1 k hk.1).1 (hfv k ⟨hwin.2.1.trans hk.1, hk.2⟩)

end FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

end
