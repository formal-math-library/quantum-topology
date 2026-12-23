/-
The degrees at a level of the twisted triangle from the class maps of the labels.
-/
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.GlueSquare
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.LevelCycles
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.SquareChain
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.SquareDegrees

/-!
# The degrees at a level

The shifts `sh` of the cone give the degrees of the labels and of the copies of a window on one
turn of the labels.  A square from the cone of the twisted triangle to class maps pulls the degrees
of that cone back: the glued labels have cycles that the two maps see, so each part of the second
map of the triangle has the degree of the part it is compared with, as long as the level exceeds
the bounds of the labels that meet it below the smaller level of interest.

## Main results

* `KnotFloer.SurgeryFormula.exists_copyShifts`: the degrees of the copies from those of the cone.
* `KnotFloer.SurgeryFormula.exists_levelDegrees`: the grading and the square of degree zero.
-/

noncomputable section

open Finsupp HeegaardFloer FloerAnalysis FloerAnalysis.FlavourLevels
  FurtherProofs.RationalSurgery.FloerAnalysis.GradedTower

namespace FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

open _root_.KnotFloer _root_.KnotFloer.SurgeryFormula
open FurtherProofs.RationalSurgery

/-- The coefficient ring, polynomials in one variable over the field with two elements. -/
@[reducible] private def FU : Type := MvPolynomial (Fin 1) (ZMod 2)

/-- **The degrees of the copies.**  If `sh` grows by `2 s` along the step before `N'`, the window
starts at most one step into the turn `[a + step, a + step + m)` of the copies and ends with it,
then `σ = sh - c` on the labels has degrees of the copies that lower `v` and `h` by one. -/
theorem exists_copyShifts {s sh : ℤ → ℤ} {step a M N' c : ℤ} {m : ℕ} [NeZero m]
    (hsh : ∀ k ∈ Set.Ico a N', sh (k + step) = sh k + 2 * s k) (hMa : a ≤ M)
    (hM : a + step ≤ M) (hN : N' ≤ a + m) (hNa : N' ≤ a + (m + step)) :
    ∃ τ : ZMod m → ℤ,
      (∀ t ∈ Set.Ico (M + step) N', τ (t : ZMod m) = sh t - 1 - c) ∧
      (∀ k ∈ Set.Ico M (a + (m + step)), τ (k : ZMod m) = sh k - c - 1) ∧
      ∀ k ∈ Set.Ico a N', τ ((k + step : ℤ) : ZMod m) = sh k - c + 2 * s k - 1 := by
  let rep : ZMod m → ℤ := fun t => a + step + ((t - ((a + step : ℤ) : ZMod m)).val : ℤ)
  have hrep : ∀ k ∈ Set.Ico (a + step) (a + step + m), rep (k : ZMod m) = k := fun k hk => by
    obtain ⟨j, rfl⟩ : ∃ j : ℕ, k = a + step + j :=
      ⟨(k - (a + step)).toNat, by have := hk.1; omega⟩
    have hj : j < m := by have := hk.2; omega
    simp only [rep, Int.cast_add (a + step) (j : ℤ), add_sub_cancel_left, Int.cast_natCast,
      ZMod.val_natCast, Nat.mod_eq_of_lt hj]
  refine ⟨fun t => sh (rep t) - 1 - c, fun t ht => ?_, fun k hk => ?_, fun k hk => ?_⟩
  · simp only [hrep t ⟨by have := ht.1; omega, by have := ht.2; omega⟩]
  · simp only [hrep k ⟨hM.trans hk.1, by have := hk.2; omega⟩]
    ring
  · simp only [hrep (k + step) ⟨by have := hk.1; omega, by have := hk.2; omega⟩, hsh k hk]
    ring

/-- The degree of a composite of counts, the shift read on the label of the source. -/
private theorem degree_convolve {X Y Z : Type*} {u : X → ℤ} {v : Y → ℤ} {w : Z → ℤ}
    {a : X → Y → ℤ → ZMod 2} {b : Y → Z → ℤ → ZMod 2}
    (ha : ∀ x y n, a x y n ≠ 0 → v y = u x + 2 * n)
    (hb : ∀ y z n, b y z n ≠ 0 → w z = v y + 2 * n) {x : X} {z : Z} {n : ℤ}
    (h : convolve a b x z n ≠ 0) : w z = u x + 2 * n := by
  obtain ⟨y, hy⟩ := not_forall.1 fun hc => h (finsum_eq_zero_of_forall_eq_zero hc)
  obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hy
  have := ha x y i (left_ne_zero_of_mul hi)
  have := hb y z (n - i) (right_ne_zero_of_mul hi)
  omega

/-- A square below a level is one below each smaller level. -/
private theorem restrict_square {X Q X' Q' : Type*} {n n' : ℕ} (hn : n' ≤ n)
    {c : X → X → ℤ → ZMod 2} {d : Q → Q → ℤ → ZMod 2} {f : X → Q → ℤ → ZMod 2}
    {c' : X' → X' → ℤ → ZMod 2} {d' : Q' → Q' → ℤ → ZMod 2} {f' : X' → Q' → ℤ → ZMod 2}
    {g : X → X' → ℤ → ZMod 2} {k : Q → Q' → ℤ → ZMod 2} {H : X → Q' → ℤ → ZMod 2}
    (S : IsNaturalitySquare {j : ℤ | j < (n : ℤ)} c d f c' d' f' g k H) :
    IsNaturalitySquare {j : ℤ | j < (n' : ℤ)} c d f c' d' f' g k H :=
  have h : ∀ {j : ℤ}, j ∈ {j : ℤ | j < (n' : ℤ)} → j ∈ {j : ℤ | j < (n : ℤ)} := fun hj =>
    hj.trans_le (Int.ofNat_le.2 hn)
  ⟨S.neg_source, S.neg_target, S.neg_square, fun x q j hj => S.comm_source x q j (h hj),
    fun x q j hj => S.comm_target x q j (h hj), fun x q j hj => S.comm_left x q j (h hj),
    fun x q j hj => S.comm_right x q j (h hj), fun x q j hj => S.null x q j (h hj)⟩

/-- Counts that square to zero on the plus levels do so below each level. -/
private theorem levelMap_sq_of_plus {Y : Type*} [Finite Y] {c : Y → Y → ℤ → ZMod 2}
    (hneg : ∀ x y j, j < 0 → c x y j = 0)
    (h : ∀ v, levelDifferential c plusLevels (levelDifferential c plusLevels v) = 0) (n : ℕ)
    (v : Y × Set.Ico (0 : ℤ) n →₀ ZMod 2) :
    levelMap c (Set.Ico (0 : ℤ) n) (levelMap c (Set.Ico (0 : ℤ) n) v) = 0 :=
  mapDomain_injective (levelPlace_injective n) (((levelIncl_levelMap hneg n _).trans
    ((congrArg _ (levelIncl_levelMap hneg n v)).trans (h (levelIncl Y n v)))).trans
      (map_zero (levelIncl Y n)).symm)

variable {X G G₀ X₂ XQ : Type} [Finite X] [Finite G] [Finite G₀] [Finite X₂] [Finite XQ]
  {C : KnotComplex G} {hC : HasFlipEquivalence C} {s : ℤ → ℤ} {m : ℕ} [NeZero m] {step : ℤ}
  {n n' : ℕ} {b₂ : X₂ → X₂ → ℤ → ZMod 2} {bQ : XQ → XQ → ℤ → ZMod 2} {f₂ : X₂ → XQ → ℤ → ZMod 2}
  {b : X → X → ℤ → ZMod 2} {c₀ : G₀ → G₀ → ℤ → ZMod 2} {lab : X → ℤ}
  {ev eh : X → G₀ → ℤ → ZMod 2} {gm : X₂ → X → ℤ → ZMod 2}
  {km : XQ → G₀ × ZMod m → ℤ → ZMod 2} {Hs : X₂ → G₀ × ZMod m → ℤ → ZMod 2} {e₀ : G₀ ≃ G}
  {gr : X → ℤ} {σ : ℤ → ℤ} {τ : ZMod m → ℤ} {a M N' : ℤ} {W : Finset ℤ}
  {lab₂ : X₂ → ℤ} {copy : XQ → ZMod m} {M₂ : X₂ → ℤ} {MQ : XQ → ℤ} {σ₂ : ℤ → ℤ}
  {σQ : ZMod m → ℤ}

/-- **The degrees at a level.**  A square below `n` from the cone of a twisted triangle to the
split maps of class maps, with maps of one shift on each label and each copy, gives a grading of
that cone cut below `n'` and a square of degree zero there, provided that every part of the second
map that is not zero below `n'` has one degree and goes from a label in the range of `v` or of `h`
whose cycle of the sphere lies below `n`. -/
theorem exists_levelDegrees (hn' : 0 < n') (hnn : n' ≤ n)
    (S : IsNaturalitySquare {j : ℤ | j < (n : ℤ)} b₂ bQ f₂ b (copiesCoeff c₀ m)
      (splitCoeff lab ev eh m step) gm km Hs) (hgm : IsHatBijective b₂ b gm)
    (hc₀ : ∀ x y (j : ℕ), c₀ x y j = (C.differential (single (e₀ x) 1) (e₀ y)).coeff (single 0 j))
    (hbgr : IsGradedBy b gr) (hb : ∀ x y j, b x y j ≠ 0 → lab x = lab y)
    (hlab : ∀ x, lab x ∈ Set.Ico a (a + (m + step)))
    (hW : ∀ k ∈ W, k ∈ Set.Ico a (a + (m + step))) (hstep : (step : ZMod m) ≠ 0)
    (hτv : ∀ k ∈ Set.Ico M (a + (m + step)), τ (k : ZMod m) = σ k - 1)
    (hτh : ∀ k ∈ Set.Ico a N', τ ((k + step : ℤ) : ZMod m) = σ k + 2 * s k - 1)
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
            (bComplex C).differential (H u))
    (hehdeg : ∀ x y, ∀ j < (n' : ℤ), eh x y j ≠ 0 →
      C.maslov (e₀ y) = gr x + 2 * j - σ (lab x) - 2 * s (lab x))
    {cl : (bComplex C).Chain} (hcl : (columnTower C).IsSphereClass cl)
    {cl' : (bComplex' C).Chain} (hcl' : (rowTower C).IsSphereClass cl')
    (hb₂ : IsGradedBy b₂ M₂) (hbQ : IsGradedBy bQ MQ)
    (hbb : ∀ x y, ∀ j < (n : ℤ), convolve b₂ b₂ x y j = 0)
    (hkeep : ∀ x y j, b₂ x y j ≠ 0 → lab₂ x = lab₂ y)
    (hkeepQ : ∀ p q j, bQ p q j ≠ 0 → copy p = copy q)
    (hgl : ∀ x y j, gm x y j ≠ 0 → lab y = lab₂ x)
    (hgdeg : ∀ x y j, gm x y j ≠ 0 → gr y = M₂ x + σ₂ (lab₂ x) + 2 * j)
    (hkdeg : ∀ q p j, km q p j ≠ 0 →
      p.2 = copy q ∧ C.maslov (e₀ p.1) + τ p.2 = MQ q + σQ (copy q) + 2 * j)
    (hpart : ∀ k t, ∃ e, ∀ x q, ∀ j < (n : ℤ), f₂ x q j ≠ 0 → lab₂ x = k → copy q = t →
      MQ q = M₂ x + 2 * j + e)
    (hmeet : ∀ x q, ∀ j < (n' : ℤ), f₂ x q j ≠ 0 → lab₂ x ∈ Set.Ico a (a + (m + step)) ∧
      (copy q = (lab₂ x : ZMod m) ∧ M ≤ lab₂ x ∧
          (∀ v, C.alexander v - s (lab₂ x) < n) ∨
        copy q = ((lab₂ x + step : ℤ) : ZMod m) ∧ lab₂ x < N' ∧
          ∀ v, s (lab₂ x) - C.alexander v < n)) :
    ∃ (f₂' : X₂ → XQ → ℤ → ZMod 2) (gr₀ : X₂ ⊕ XQ → ℤ)
      (Hs' : X₂ → G₀ × ZMod m → ℤ → ZMod 2),
      (∀ x q, ∀ j < (n' : ℤ), f₂ x q j = f₂' x q j) ∧
      (∀ x, gr₀ (.inl x) = M₂ x + σ₂ (lab₂ x)) ∧
      (∀ q, gr₀ (.inr q) = MQ q + σQ (copy q)) ∧
      (∀ k ∈ Set.Ico a (a + (m + step)), ∀ (t : ZMod m) (e : ℤ),
        (∀ x q, ∀ j < (n : ℤ), f₂ x q j ≠ 0 → lab₂ x = k → copy q = t →
          MQ q = M₂ x + 2 * j + e) →
        (t = (k : ZMod m) ∧ M ≤ k ∧ (∀ v, C.alexander v - s k < n) ∨
          t = ((k + step : ℤ) : ZMod m) ∧ k < N' ∧ ∀ v, s k - C.alexander v < n) →
        e + σQ t = σ₂ k - 1) ∧
      IsGradedBy (coneCoeff b₂ bQ f₂') gr₀ ∧
      IsNaturalitySquare {j : ℤ | j < (n' : ℤ)} b₂ bQ f₂' b (copiesCoeff c₀ m)
        (splitCoeff lab ev eh m step) gm km Hs' ∧
      ∀ p q j, squareCoeff gm km Hs' p q j ≠ 0 →
        Sum.elim gr (fun q : G₀ × ZMod m => C.maslov (e₀ q.1) + τ q.2) q = gr₀ p + 2 * j := by
  classical
  have hn : (0 : ℤ) < n := by omega
  have hneg₀ : ∀ x y j, j < 0 → c₀ x y j = 0 := fun x y j hj => by
    simpa [coneCoeff, copiesCoeff] using S.neg_target (Sum.inr (x, 0)) (Sum.inr (y, 0)) j hj
  have ng := fun x y j (hj : j < 0) => S.neg_square (.inl x) (.inl y) j hj
  have nf := fun x y j (hj : j < 0) => S.neg_source (.inl x) (.inr y) j hj
  obtain ⟨Tc, hTneg, hT, hTdeg⟩ := exists_flipCounts hC e₀
  obtain ⟨Hh, S', hdeg'⟩ := exists_gluedSquare (W := W) (M := M) (N' := N') (m := m) hlev hδ hfd
    hhook hdeg hTneg hT hbgr hb hlab hW hneg₀ hc₀ hτh hev nev neh heh₀ hehd hflip
  have hgr' := isGradedBy_gluedCone (m := m) (step := step) (W := W) (M := M) (N' := N') hlev hδ
    hfd hhook hdeg hTneg hT hbgr hlab hW hneg₀ hc₀ hTdeg hτv hτh
  have hkm' : convolve km (mapCoeff (ZMod 2) (id : G₀ × ZMod m → G₀ × ZMod m)) = km :=
    funext₃ fun p q j => by
      rcases lt_or_ge j 0 with hj | hj
      · rw [convolve_of_neg _ _ _ _ hj]
        exact (S.neg_square (.inr p) (.inr q) j hj).symm
      · exact convolve_mapCoeff_right (Equiv.refl _) km p q hj
  have hW' : ∀ k ∈ W, HasLevelLE (Ψ k) C.alexander (s k) := fun k hk => hlev k (hW k hk)
  set cG := gluedCoeff lab W b fun k =>
    coeffCounts (hookDifferential (s k) C) (Equiv.refl G) fun _ => 0
  set labG := gluedLabel lab W (G := G)
  set grG := gluedDegree C s lab W gr σ
  set fG := splitCoeff labG (gluedFirst C s W Ψ e₀ M) (gluedSecond C s W Ψ e₀ N' Tc) m step
  set gG := convolve gm (glueMap lab W (windowCounts C s Ψ)) with hgG
  have ncG : ∀ x y j, j < 0 → cG x y j = 0 :=
    gluedCoeff_neg hbgr.eq_zero_of_neg fun k _ => coeffCounts_neg _ _
  have keepG : ∀ x y j, cG x y j ≠ 0 → labG x = labG y := gluedLabel_eq_of_gluedCoeff hb
  obtain ⟨f, δ', hf⟩ := exists_gluedLevelMaps (W := W) (M := M) (N' := N') hlev hδ hfd hhook hdeg
    hTneg hT
  -- the composite square, cut below `n`
  let cut : ℕ → X₂ → XQ → ℤ → ZMod 2 := fun N x q j => if j < (N : ℤ) then f₂ x q j else 0
  obtain ⟨HG, S₁⟩ : ∃ HG, IsNaturalitySquare {j : ℤ | j < (n : ℤ)} b₂ bQ (cut n) cG
      (copiesCoeff c₀ m) fG gG km HG := by
    have h := S.comp S' fun k hk j _ hj => hj.trans_lt hk
    rw [hkm'] at h
    exact ⟨_, h.congr (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl)
      (fun x q j hj => (if_pos hj).symm) (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl)
      (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl) fun _ _ _ _ => rfl⟩
  have hgl' : ∀ x y j, gG x y j ≠ 0 → labG y = lab₂ x := fun x y j h => by
    obtain ⟨z, hz⟩ := not_forall.1 fun hc => h (finsum_eq_zero_of_forall_eq_zero hc)
    obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hz
    exact (gluedLabel_eq_of_glueMap z y _ (right_ne_zero_of_mul hi)).trans
      (hgl x z i (left_ne_zero_of_mul hi))
  have hgdeg' : ∀ x y j, gG x y j ≠ 0 → grG y = M₂ x + σ₂ (lab₂ x) + 2 * j := fun x y j h =>
    degree_convolve hgdeg (fun z y i hi => by simpa using hdeg' (.inl z) (.inl y) i hi) h
  have hgG' : IsHatBijective b₂ cG gG := by
    refine isHatBijective_convolve (fun x y j hj => ?_) hbgr.eq_zero_of_neg ncG ng
      (glueMap_neg fun x v j hj => coeffCounts_neg _ _ _ _ _ hj)
      (fun x y => S.comm_left x y 0 hn) (fun x y => S'.comm_left x y 0 hn) hgm
      (isHatBijective_glueMap_windowCounts hb hbgr.eq_zero_of_neg hW'
        (fun k hk => hδ k (hW k hk)) (fun k hk => hfd k (hW k hk)) hhom)
    exact hb₂.eq_zero_of_neg x y j hj
  have hD : ∀ i ∈ Set.Ico (0 : ℤ) n, ∀ j ∈ Set.Ico (0 : ℤ) n, i - j ∈ {j : ℤ | j < (n : ℤ)} :=
    fun i hi j hj => show i - j < (n : ℤ) by linarith [hi.2, hj.1]
  -- the degree of a part that meets a seen copy
  have key : ∀ k ∈ Set.Ico a (a + (m + step)), ∀ (t : ZMod m) (e : ℤ),
      (∀ x q, ∀ j < (n : ℤ), f₂ x q j ≠ 0 → lab₂ x = k → copy q = t →
        MQ q = M₂ x + 2 * j + e) →
      ∀ (d : ℤ) (z : {p // labG p = k} × Set.Ico (0 : ℤ) n →₀ ZMod 2),
        z ∈ supported (ZMod 2) (ZMod 2)
          {p | levelDegree (fun p : {p // labG p = k} => grG p) p = d} →
        levelDifferential (fun p q : {p // labG p = k} => cG p q) (Set.Ico (0 : ℤ) n) z = 0 →
        (∀ w, levelDifferential c₀ (Set.Ico (0 : ℤ) n) w ≠
          levelMap (copyRestrict labG k t fG) (Set.Ico (0 : ℤ) n) z) →
        e + σQ t = σ₂ k - 1 := by
    intro k hk t e he d z hz hzd hne
    obtain ⟨h₁, h₂, h₃, h₄, -⟩ := hf k hk
    have hι : Function.Injective (Subtype.val : {x // lab₂ x = k} → X₂) := Subtype.val_injective
    have hκ : Function.Injective (Subtype.val : {p // labG p = k} → GluedLabels lab W G) :=
      Subtype.val_injective
    have kb : KeepsClass (Subtype.val : {x // lab₂ x = k} → X₂) Subtype.val b₂ :=
      fun x y j h => ⟨⟨y, (hkeep _ y j h).symm.trans x.2⟩, rfl⟩
    have kc : KeepsClass (Subtype.val : {p // labG p = k} → GluedLabels lab W G) Subtype.val cG :=
      fun x y j h => ⟨⟨y, (keepG _ y j h).symm.trans x.2⟩, rfl⟩
    have kg : KeepsClass (Subtype.val : {x // lab₂ x = k} → X₂)
        (Subtype.val : {p // labG p = k} → GluedLabels lab W G) gG :=
      fun x y j h => ⟨⟨y, (hgl' _ y j h).trans x.2⟩, rfl⟩
    have hbk : IsGradedBy (fun x y : {x // lab₂ x = k} => b₂ x y) fun x => M₂ x.1 :=
      ⟨fun x y j hj => hb₂.eq_zero_of_neg x.1 y.1 j hj, fun x y j h => hb₂.degree_eq x.1 y.1 j h⟩
    have hck : IsGradedBy (fun p q : {p // labG p = k} => cG p q) fun p => grG p.1 :=
      ⟨fun x y j hj => ncG x.1 y.1 j hj, fun x y j h => by
        simpa using hgr'.degree_eq (.inl x.1) (.inl y.1) j (by simpa [coneCoeff] using h)⟩
    have hcF : ∀ (p : {p // labG p = k}) y, ∀ j < (n : ℤ),
        convolve (fun p q : {p // labG p = k} => cG p q) (copyRestrict labG k t fG) p y j =
          convolve (copyRestrict labG k t fG) c₀ p y j := fun p y j hj =>
      ((convolve_copyRestrict keepG p y j).symm.trans (S₁.comm_target p.1 (y, t) j hj)).trans
        (convolve_copyRestrict_copiesCoeff c₀ p y j)
    have hbg : ∀ (x : {x // lab₂ x = k}) (p : {p // labG p = k}), ∀ j < (n : ℤ),
        convolve (fun x y : {x // lab₂ x = k} => b₂ x y)
            (fun (x : {x // lab₂ x = k}) (p : {p // labG p = k}) => gG x p) x p j =
          convolve (fun (x : {x // lab₂ x = k}) (p : {p // labG p = k}) => gG x p)
            (fun p q : {p // labG p = k} => cG p q) x p j := fun x y j hj =>
      ((convolve_comapCoeff hι gG kb x y j).trans (S₁.comm_left _ _ j hj)).trans
        (convolve_comapCoeff hκ cG kg x y j).symm
    have hbij : IsHatBijective (fun x y : {x // lab₂ x = k} => b₂ x y)
        (fun p q : {p // labG p = k} => cG p q)
        fun (x : {x // lab₂ x = k}) (p : {p // labG p = k}) => gG x p :=
      isHatBijective_comapCoeff (ι := fun x : {x // lab₂ x = k} => x.1)
        (κ := fun p : {p // labG p = k} => p.1) (c := b₂) (c' := cG) (f := gG) hι hκ hgG' kb kc kg
        (fun x y j h => ⟨⟨y, (hkeep y _ j h).trans x.2⟩, rfl⟩)
        (fun x y j h => ⟨⟨y, (keepG y _ j h).trans x.2⟩, rfl⟩)
        fun p x j h => ⟨⟨x, (hgl' x _ j h).symm.trans p.2⟩, rfl⟩
    have hsq : ∀ w, levelMap (fun p q : {p // labG p = k} => cG p q) (Set.Ico (0 : ℤ) n)
        (levelMap (fun p q : {p // labG p = k} => cG p q) (Set.Ico (0 : ℤ) n) w) = 0 :=
      levelMap_sq_of_plus (fun p q j hj => ncG p.1 q.1 j hj)
        (levelDifferential_sq_of_classMap (fun p q j hj => ncG p.1 q.1 j hj) h₁ h₂ h₃ h₄) n
    obtain ⟨v, hv, hvd, hvne⟩ := exists_cycle_of_isHatBijective (σ := σ₂ k) bddBelow_Ico hD hn
      hbk hck hneg₀ (fun x p j hj => S₁.neg_square (.inl x.1) (.inl p.1) j hj)
      (fun p y j hj => S₁.neg_target (.inl p.1) (.inr (y, t)) j hj)
      (fun x y j h => by rw [hgdeg' x.1 y.1 j h, x.2]; ring)
      (fun x y j hj => (convolve_comapCoeff hι b₂ kb x y j).trans (hbb _ _ j hj))
      hsq hbg hcF hbij hz hzd hne
    exact IsNaturalitySquare.shift_eq S₁ hgr' hkeep hgl' hgdeg' hkdeg bddBelow_Ico hD hb₂
      (fun x q j hx => by
        simp only [cut] at hx
        split_ifs at hx with hj
        exacts [he x q j hj hx, absurd rfl hx]) hv hvd hvne
  -- every seen part has its degree
  have seen : ∀ k ∈ Set.Ico a (a + (m + step)), ∀ (t : ZMod m) (e : ℤ),
      (∀ x q, ∀ j < (n : ℤ), f₂ x q j ≠ 0 → lab₂ x = k → copy q = t →
        MQ q = M₂ x + 2 * j + e) →
      (t = (k : ZMod m) ∧ M ≤ k ∧ (∀ v, C.alexander v - s k < n) ∨
        t = ((k + step : ℤ) : ZMod m) ∧ k < N' ∧ ∀ v, s k - C.alexander v < n) →
      e + σQ t = σ₂ k - 1 := by
    intro k hk t e he h
    obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩ := hf _ hk
    have hk' : ∀ p : {p // labG p = k}, ∀ v, ∀ μ ∈ (f k (single p 1) v).support,
        C.maslov v - 2 * (μ 0 : ℤ) = grG p.1 + -σ k := fun p v μ hμ => by
      have := h₅ p v μ hμ
      linarith only [this]
    rcases h with ⟨ht, hM, hs⟩ | ⟨ht, hN, hs⟩
    · obtain ⟨d, z, hz, hzd, hne⟩ := exists_cycle_first (fun p q j hj => ncG p.1 q.1 j hj) hneg₀
        hc₀ h₁ h₂ h₃ h₄ hk' hcl (fv := fun p : {p // labG p = k} =>
          gluedFirst C s W Ψ e₀ M p.1) (fun p y j => congrFun₂ (h₆ hM p) y j)
        (by omega) hs
      refine key _ hk _ e he d z hz hzd fun w => ?_
      rw [show copyRestrict labG k t fG = fun p : {p // labG p = k} =>
          gluedFirst C s W Ψ e₀ M p.1 from funext₃ fun p y i => by
        simp [copyRestrict, fG, splitCoeff, p.2, ht, hstep]]
      exact hne w
    · obtain ⟨d, z, hz, hzd, hne⟩ := exists_cycle_second (fun p q j hj => ncG p.1 q.1 j hj) hneg₀
        hc₀ h₁ h₂ h₃ h₄ hk' hcl hcl' (fh := fun p : {p // labG p = k} =>
          gluedSecond C s W Ψ e₀ N' Tc p.1)
        (fun p y j hj => by
          rw [(h₇ hN).1 p]
          exact convolve_of_neg _ _ _ _ hj) (h₇ hN).2 (by omega) hs
      refine key _ hk _ e he d z hz hzd fun w => ?_
      rw [show copyRestrict labG k t fG = fun p : {p // labG p = k} =>
          gluedSecond C s W Ψ e₀ N' Tc p.1 from funext₃ fun p y i => by
        simp [copyRestrict, fG, splitCoeff, p.2, ht, hstep]]
      exact hne w
  have part : ∀ x q, ∀ j < (n' : ℤ), f₂ x q j ≠ 0 →
      MQ q + σQ (copy q) = M₂ x + σ₂ (lab₂ x) + 2 * j - 1 := by
    intro x q j hj hx
    obtain ⟨e, he⟩ := hpart (lab₂ x) (copy q)
    have := he x q j (hj.trans_le (Int.ofNat_le.2 hnn)) hx rfl rfl
    obtain ⟨hk, h⟩ := hmeet x q j hj hx
    have := seen _ hk _ e he h
    omega
  -- the grading of the source and of the target cut below `n'`
  set gr₀ : X₂ ⊕ XQ → ℤ :=
    Sum.elim (fun x => M₂ x + σ₂ (lab₂ x)) fun q => MQ q + σQ (copy q) with hgr₀
  have h₀ : IsGradedBy (coneCoeff b₂ bQ (cut n')) gr₀ := by
    refine ⟨?_, ?_⟩
    · rintro (x | x) (y | y) j hj
      · simp [coneCoeff, hb₂.eq_zero_of_neg x y j hj]
      · have := nf x y j hj
        simp only [coneCoeff] at this
        simp [coneCoeff, cut, this]
      · rfl
      · exact hbQ.eq_zero_of_neg x y j hj
    · rintro (x | x) (y | y) j hj <;>
        simp only [coneCoeff, ne_eq, neg_eq_zero, not_true] at hj <;>
        simp only [hgr₀, Sum.elim_inl, Sum.elim_inr]
      · have := hb₂.degree_eq x y j hj
        rw [hkeep x y j hj]
        omega
      · simp only [cut] at hj
        split_ifs at hj with hlt
        · have := part x y j hlt hj
          omega
        · exact absurd rfl hj
      · have := hbQ.degree_eq x y j hj
        rw [hkeepQ x y j hj]
        omega
  let cev : X → G₀ → ℤ → ZMod 2 := fun x y j => if j < (n' : ℤ) then ev x y j else 0
  let ceh : X → G₀ → ℤ → ZMod 2 := fun x y j => if j < (n' : ℤ) then eh x y j else 0
  have h' : IsGradedBy (coneCoeff b (copiesCoeff c₀ m) (splitCoeff lab cev ceh m step))
      (Sum.elim gr fun q => C.maslov (e₀ q.1) + τ q.2) := by
    refine ⟨?_, ?_⟩
    · rintro (x | x) (y | y) j hj
      · simp [coneCoeff, hbgr.eq_zero_of_neg x y j hj]
      · simp [coneCoeff, splitCoeff, cev, ceh, nev _ _ _ hj, neh _ _ _ hj]
      · rfl
      · simp [coneCoeff, copiesCoeff, hneg₀ _ _ _ hj]
    · rintro (x | ⟨x, t⟩) (y | ⟨y, t'⟩) j hj <;>
        simp only [coneCoeff, ne_eq, neg_eq_zero, not_true] at hj <;>
        simp only [Sum.elim_inl, Sum.elim_inr]
      · exact hbgr.degree_eq x y j hj
      · simp only [splitCoeff] at hj
        by_cases hv : (if t' = ((lab x : ℤ) : ZMod m) then cev x y j else 0) = 0
        · rw [hv, zero_add] at hj
          simp only [ceh] at hj
          split_ifs at hj with ht hlt <;> try exact absurd rfl hj
          have hN : lab x < N' := lt_of_not_ge fun h =>
            hj (heh₀ x h y j (hlt.trans_le (Int.ofNat_le.2 hnn)))
          have := hehdeg x y j hlt hj
          have := hτh _ ⟨(hlab x).1, hN⟩
          rw [ht]
          omega
        · simp only [cev] at hv
          split_ifs at hv with ht hlt <;> try exact absurd rfl hv
          rw [hev x y j (hlt.trans_le (Int.ofNat_le.2 hnn))] at hv
          split_ifs at hv with hM
          · simp only [classCounts, coeffCounts, add_zero] at hv
            split_ifs at hv with hpos
            · have := hdeg _ (hlab x) ⟨x, rfl⟩ _ _ (MvPolynomial.mem_support_iff.2 hv)
              simp only [single_eq_same, Int.toNat_of_nonneg hpos] at this
              have := hτv _ ⟨hM, (hlab x).2⟩
              rw [ht]
              omega
            · exact absurd rfl hv
          · exact absurd rfl hv
      · simpa using hgr'.degree_eq (.inr (x, t)) (.inr (y, t')) j (by simpa [coneCoeff] using hj)
  have hcut : ∀ x q j, j < (n' : ℤ) →
      splitCoeff lab ev eh m step x q j = splitCoeff lab cev ceh m step x q j := fun x q j hj => by
    simp [splitCoeff, cev, ceh, hj]
  obtain ⟨Hs', S₃, hd⟩ := IsNaturalitySquare.exists_homogeneous
    (((restrict_square hnn S).congr (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl)
      (fun x q j hj => (if_pos hj).symm) (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl) hcut
      (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl) fun _ _ _ _ => rfl : IsNaturalitySquare
        {j : ℤ | j < (n' : ℤ)} b₂ bQ (cut n') b (copiesCoeff c₀ m)
        (splitCoeff lab cev ceh m step) gm km Hs))
    h₀ h' (fun x y j h => by simpa [hgr₀] using hgdeg x y j h)
    fun q p j h => by simpa [hgr₀] using (hkdeg q p j h).2
  refine ⟨cut n', gr₀, Hs', fun x q j hj => (if_pos hj).symm, fun _ => rfl, fun _ => rfl, seen, h₀,
    S₃.congr (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl)
      (fun _ _ _ _ => rfl) (fun x q j hj => (hcut x q j hj).symm) (fun _ _ _ _ => rfl)
      (fun _ _ _ _ => rfl) fun _ _ _ _ => rfl, hd⟩

end FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

end
