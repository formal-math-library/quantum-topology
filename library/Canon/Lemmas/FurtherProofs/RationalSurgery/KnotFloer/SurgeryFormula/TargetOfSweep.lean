/-
A target of a level from the square of the seam and the homotopies of a sweep.
-/
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.LevelTarget
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.SweepValue

/-!
# A target of a level from a sweep

The seam gives a square from the second map to the split counts of the labels, with the class maps
of the labels.  On the labels before the end of the window the sweep compares the counts into the
moved copy with the coefficients at `z`: below the level they are homotopic to counts of all
multiplicities that have the degree of these and are the flip after them.  A homotopy of the map of
the target changes the homotopy of a square only, so the square goes to the new counts.

## Main results

* `KnotFloer.SurgeryFormula.IsNaturalitySquare.homotopic_target`: the change of the square.
* `KnotFloer.SurgeryFormula.nonempty_levelTarget_of_sweep`: the target.
-/

noncomputable section

open Finsupp HeegaardFloer FloerAnalysis FloerAnalysis.FlavourLevels
  FurtherProofs.RationalSurgery.FloerAnalysis.GradedTower

namespace FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

open _root_.KnotFloer _root_.KnotFloer.SurgeryFormula
open FurtherProofs.RationalSurgery

/-- The coefficient ring, polynomials in one variable over the field with two elements. -/
@[reducible] private def FU : Type := MvPolynomial (Fin 1) (ZMod 2)

section Homotopy

variable {G G' Q Q' : Type*} [Finite G] [Finite G'] [Finite Q'] {D : Set ℤ}
  {c : G → G → ℤ → ZMod 2} {d : Q → Q → ℤ → ZMod 2} {f : G → Q → ℤ → ZMod 2}
  {c' : G' → G' → ℤ → ZMod 2} {d' : Q' → Q' → ℤ → ZMod 2} {f' : G' → Q' → ℤ → ZMod 2}
  {g : G → G' → ℤ → ZMod 2} {k : Q → Q' → ℤ → ZMod 2} {H : G → Q' → ℤ → ZMod 2}

/-- **A homotopy of the map of the target.**  A square stays one when that map changes by the
boundary of a homotopy and the homotopy of the square by that homotopy after the first map. -/
theorem IsNaturalitySquare.homotopic_target (h : IsNaturalitySquare D c d f c' d' f' g k H)
    (hD : ∀ n ∈ D, ∀ j, 0 ≤ j → j ≤ n → j ∈ D)
    (hsq : ∀ x y, ∀ n ∈ D, convolve c' c' x y n = 0)
    (hsq' : ∀ x y, ∀ n ∈ D, convolve d' d' x y n = 0) {f'' L : G' → Q' → ℤ → ZMod 2}
    (nf'' : ∀ x q n, n < 0 → f'' x q n = 0) (nL : ∀ x q n, n < 0 → L x q n = 0)
    (hf : ∀ x q, ∀ n ∈ D, f'' x q n = f' x q n + (convolve c' L x q n + convolve L d' x q n)) :
    IsNaturalitySquare D c d f c' d' f'' g k (H + convolve g L) := by
  have nc' : ∀ x y n, n < 0 → c' x y n = 0 := fun x y n hn => by
    simpa [coneCoeff] using h.neg_target (.inl x) (.inl y) n hn
  have nd' : ∀ x y n, n < 0 → d' x y n = 0 := fun x y n hn =>
    h.neg_target (.inr x) (.inr y) n hn
  have nc : ∀ x y n, n < 0 → c x y n = 0 := fun x y n hn => by
    simpa [coneCoeff] using h.neg_source (.inl x) (.inl y) n hn
  have ng : ∀ x y n, n < 0 → g x y n = 0 := fun x y n hn => h.neg_square (.inl x) (.inl y) n hn
  have low : ∀ {n}, n ∈ D → ∀ x q j, 0 ≤ j → j ≤ n →
      f'' x q j = (f' + (convolve c' L + convolve L d')) x q j :=
    fun hn x q j h0 hj => hf x q j (hD _ hn j h0 hj)
  refine ⟨h.neg_source, fun p q n hn => ?_, fun p q n hn => ?_, h.comm_source,
    fun x q n hn => ?_, h.comm_left, h.comm_right, fun x q n hn => ?_⟩
  · rcases p with x | x <;> rcases q with y | y
    · exact h.neg_target (.inl x) (.inl y) n hn
    · simpa [coneCoeff] using nf'' x y n hn
    · exact h.neg_target (.inr x) (.inl y) n hn
    · exact h.neg_target (.inr x) (.inr y) n hn
  · have := h.neg_square p q n hn
    rcases p with x | x <;> rcases q with y | y
    · exact this
    · simp only [squareCoeff] at this
      simp [squareCoeff, this, convolve_of_neg _ _ _ _ hn]
    · exact this
    · exact this
  · rw [convolve_congr_of_nonneg (a := c') (a' := c') (b := f'')
        (b' := f' + (convolve c' L + convolve L d')) (fun _ _ _ _ _ => rfl) (low hn),
      convolve_congr_of_nonneg (a := f'') (a' := f' + (convolve c' L + convolve L d')) (b := d')
        (b' := d') (low hn) (fun _ _ _ _ _ => rfl),
      convolve_add_right, convolve_add_right, convolve_add_left, convolve_add_left,
      ← convolve_assoc nc' nc' nL, ← convolve_assoc nc' nL nd', convolve_assoc nL nd' nd',
      convolve_congr_of_nonneg (a := convolve c' c') (a' := 0) (b := L) (b' := L)
        (fun x y j h0 hj => hsq x y j (hD n hn j h0 hj)) (fun _ _ _ _ _ => rfl),
      convolve_congr_of_nonneg (a := L) (a' := L) (b := convolve d' d') (b' := 0)
        (fun _ _ _ _ _ => rfl) (fun x y j h0 hj => hsq' x y j (hD n hn j h0 hj)),
      h.comm_target x q n hn]
    simp [convolve]
  · rw [convolve_congr_of_nonneg (a := g) (a' := g) (b := f'')
        (b' := f' + (convolve c' L + convolve L d')) (fun _ _ _ _ _ => rfl) (low hn),
      convolve_add_right, convolve_add_right, convolve_add_right, convolve_add_left,
      ← convolve_assoc ng nc' nL, ← convolve_assoc ng nL nd', ← convolve_assoc nc ng nL,
      convolve_congr_of_nonneg (a := convolve g c') (a' := convolve c g) (b := L) (b' := L)
        (fun x y j h0 hj => (h.comm_left x y j (hD n hn j h0 hj)).symm) (fun _ _ _ _ _ => rfl)]
    linear_combination (norm := ring_nf) h.null x q n hn

end Homotopy

/-- The counts of the copies square to zero with those of one. -/
private theorem convolve_copiesCoeff_sq {G₀ : Type*} [Finite G₀] {m : ℕ} [NeZero m]
    {c₀ : G₀ → G₀ → ℤ → ZMod 2} (h : convolve c₀ c₀ = 0) (p q : G₀ × ZMod m) (n : ℤ) :
    convolve (copiesCoeff c₀ m) (copiesCoeff c₀ m) p q n = 0 := by
  have := Fintype.ofFinite G₀
  obtain ⟨x, r⟩ := p
  obtain ⟨z, t⟩ := q
  simp only [convolve, copiesCoeff, finsum_eq_sum_of_fintype, Fintype.sum_prod_type]
  refine (Finset.sum_congr rfl fun y _ => Finset.sum_eq_single r
    (fun s _ hs => Finset.sum_eq_zero fun k _ => by rw [if_neg (Ne.symm hs), zero_mul])
    fun h => absurd (Finset.mem_univ _) h).trans ?_
  by_cases hrt : r = t
  · subst hrt
    simpa [convolve, finsum_eq_sum_of_fintype] using congrFun (congrFun (congrFun h x) z) n
  · simp [if_neg hrt]

/-- **The target from a sweep.**  A square to the split counts with class maps and, for each
label before `P * N'`, counts between the copies of degree zero below the level that carry the
class at `z` to no boundary and below the level a homotopy from its coefficients at `z` followed
by them to the counts into the moved copy. -/
theorem nonempty_levelTarget_of_sweep {G : Type} {C : KnotComplex G}
    {hC : HasFlipEquivalence C} {s : ℤ → ℤ} {n n' P k : ℕ} {step a M N' : ℤ}
    {X₂ XQ : Type} {b₂ : X₂ → X₂ → ℤ → ZMod 2} {bQ : XQ → XQ → ℤ → ZMod 2}
    {f₂ : X₂ → XQ → ℤ → ZMod 2} {lab₂ : X₂ → ℤ} {copy : XQ → ZMod (P * k)} {M₂ : X₂ → ℤ}
    {MQ : XQ → ℤ} [Finite X₂] [NeZero (P * k)] {X G₀ : Type} [Finite X]
    [Finite G₀]
    {c₀ c₀' : G₀ → G₀ → ℤ → ZMod 2} {b : X → X → ℤ → ZMod 2} {lab : X → ℤ}
    {ev eh : X → G₀ → ℤ → ZMod 2} {gm : X₂ → X → ℤ → ZMod 2}
    {km : XQ → G₀ × ZMod (P * k) → ℤ → ZMod 2} {Hs : X₂ → G₀ × ZMod (P * k) → ℤ → ZMod 2}
    (S : IsNaturalitySquare {j : ℤ | j < (n : ℤ)} b₂ bQ f₂ b (copiesCoeff c₀ (P * k))
      (splitCoeff lab ev eh (P * k) (P * step)) gm km Hs)
    (hgm : IsHatBijective b₂ b gm) (hkm : IsHatBijective bQ (copiesCoeff c₀ (P * k)) km)
    (e₀ : G₀ ≃ G) (hneg₀ : ∀ x y j, j < 0 → c₀ x y j = 0)
    (hc₀ : ∀ x y (j : ℕ), c₀ x y j = (C.differential (single (e₀ x) 1) (e₀ y)).coeff (single 0 j))
    (hneg₀' : ∀ x y j, j < 0 → c₀' x y j = 0)
    (hc₀' : ∀ x y j, c₀' x y j = coeffCounts C.differential e₀
      (fun v => C.alexander v - C.alexander (e₀ x)) (e₀ x) y j)
    {gr : X → ℤ} (hbgr : IsGradedBy b gr) (hb : ∀ x y j, b x y j ≠ 0 → lab x = lab y)
    (hsq : ∀ x y j, convolve b b x y j = 0)
    (hlab : ∀ x, lab x ∈ Set.Ico ((P : ℤ) * a) (P * (a + (k + step))))
    {Ψ : ∀ t, ({x // lab x = t} →₀ FU) →ₗ[FU] (G →₀ FU)}
    {δ : ∀ t, ({x // lab x = t} →₀ FU) →ₗ[FU] ({x // lab x = t} →₀ FU)}
    (hlev : ∀ t ∈ Set.Ico ((P : ℤ) * a) (P * (a + (k + step))),
      HasLevelLE (Ψ t) C.alexander (s t))
    (hδ : ∀ t ∈ Set.Ico ((P : ℤ) * a) (P * (a + (k + step))),
      ∀ (x y : {x // lab x = t}) (j : ℕ), b x y j = (δ t (single x 1) y).coeff (single 0 j))
    (hfd : ∀ t ∈ Set.Ico ((P : ℤ) * a) (P * (a + (k + step))),
      Ψ t ∘ₗ δ t = C.differential ∘ₗ Ψ t)
    (hhook : ∀ t ∈ Set.Ico ((P : ℤ) * a) (P * (a + (k + step))),
      (P : ℤ) * N' ≤ t → Function.Bijective (hookPart (Ψ t) C.alexander (s t)))
    (hhom : ∀ t (ht : t ∈ Set.Ico ((P : ℤ) * a) (P * (a + (k + step)))), t < P * N' →
      Function.Bijective (homologyMap (hookPart (Ψ t) C.alexander (s t))
        (hookPart_comm (hlev t ht) (hfd t ht))))
    (hdeg : ∀ t ∈ Set.Ico ((P : ℤ) * a) (P * (a + (k + step))), ∀ (x : {x // lab x = t}) v,
      ∀ μ ∈ (Ψ t (single x 1) v).support, C.maslov v - 2 * (μ 0 : ℤ) = gr x)
    (hev : ∀ x y, ∀ j < (n : ℤ),
      ev x y j = if (P : ℤ) * M ≤ lab x then classCounts Ψ e₀ (fun _ _ => 0) x y j else 0)
    (nev : ∀ x y j, j < 0 → ev x y j = 0)
    (heh₀ : ∀ x, (P : ℤ) * N' ≤ lab x → ∀ y, ∀ j < (n : ℤ), eh x y j = 0)
    (hN : ∀ x y, columnDegree C e₀ y - rowDegree C e₀ x + 1 < 2 * n)
    {cl : (bComplex C).Chain} (hcl : (columnTower C).IsSphereClass cl)
    {cl' : (bComplex' C).Chain} (hcl' : (rowTower C).IsSphereClass cl')
    (hnull : ∀ t ∈ Set.Ico ((P : ℤ) * a) (P * (a + (k + step))), t < P * N' →
      ∃ kz : G₀ → G₀ → ℤ → ZMod 2, (∀ x y j, j < 0 → kz x y j = 0) ∧
        (∀ x y, ∀ j < (n : ℤ),
          kz x y j = degreePartCounts (rowDegree C e₀) (columnDegree C e₀) 0 kz x y j) ∧
        (∀ x y, ∀ j < (n : ℤ), convolve c₀' kz x y j = convolve kz c₀ x y j) ∧
        (∀ v, levelDifferential c₀ plusLevels v ≠ copyMap C e₀ kz
          ((copyModel e₀ (fun v => -C.alexander v) (mem_bRegion'_iff C.alexander)).symm cl')) ∧
        ∃ K : {x // lab x = t} → G₀ → ℤ → ZMod 2, (∀ x y j, j < 0 → K x y j = 0) ∧
          ∀ x y, ∀ j < (n : ℤ),
            convolve (coeffCounts (Ψ t) e₀ fun v => C.alexander v - s t) kz x y j + eh x y j =
              convolve (fun x y : {x // lab x = t} => b x y) K x y j + convolve K c₀ x y j)
    {σ₂ : ℤ → ℤ} {σQ : ZMod (P * k) → ℤ}
    (hgl : ∀ x y j, gm x y j ≠ 0 → lab y = lab₂ x)
    (hgdeg : ∀ x y j, gm x y j ≠ 0 → gr y = M₂ x + σ₂ (lab₂ x) + 2 * j)
    (hkdeg : ∀ q p j, km q p j ≠ 0 →
      p.2 = copy q ∧ C.maslov (e₀ p.1) = MQ q + σQ (copy q) + 2 * j) :
    Nonempty (LevelTarget hC s n n' P k step a M N' b₂ bQ f₂ lab₂ copy M₂ MQ) := by
  classical
  set W : Set ℤ := {t | t ∈ Set.Ico ((P : ℤ) * a) (P * (a + (k + step))) ∧ t < P * N'}
  have hW : ∀ x, lab x ∉ W → (P : ℤ) * N' ≤ lab x := fun x hx =>
    not_lt.1 fun h => hx ⟨hlab x, h⟩
  obtain ⟨eh', L, neh', nL, he₀, hL₀, he, hdeg', hflip⟩ := exists_levelContinuation (hC := hC)
    (W := W) (eh := eh) (N := n) hneg₀ hc₀ hneg₀' hc₀' hbgr hb hsq (fun t ht => hlev t ht.1)
    (fun t ht => hδ t ht.1) (fun t ht => hfd t ht.1) (fun t ht => hdeg t ht.1) hN hcl hcl'
    (fun t ht => hnull t ht.1 ht.2)
  have he' : ∀ x y, ∀ j < (n : ℤ),
      eh' x y j = eh x y j + (convolve b L x y j + convolve L c₀ x y j) := fun x y j hj => by
    by_cases hx : lab x ∈ W
    · rw [← he x y j hj hx, ← add_assoc, ZModModule.add_self, zero_add]
    · have hz : ∀ z, lab z ∉ W → ∀ y j, L z y j = 0 := hL₀
      rw [he₀ x hx, heh₀ x (hW x hx) y j hj, zero_add]
      refine Eq.symm ?_
      rw [show convolve L c₀ x y j = 0 from finsum_eq_zero_of_forall_eq_zero fun v =>
          Finset.sum_eq_zero fun i _ => by rw [hz x hx, zero_mul], add_zero]
      refine finsum_eq_zero_of_forall_eq_zero fun v => Finset.sum_eq_zero fun i _ => ?_
      by_cases h0 : b x v i = 0
      · rw [h0, zero_mul]
      · rw [hz v (hb x v i h0 ▸ hx), mul_zero]
  set Ls := splitCoeff lab 0 L (P * k) (P * step)
  have S' := S.homotopic_target (fun i hi j _ hj => lt_of_le_of_lt hj hi)
    (fun x y j _ => hsq x y j)
    (fun p q j _ => convolve_copiesCoeff_sq (convolve_columnCounts_sq hneg₀ hc₀) p q j)
    (f'' := splitCoeff lab ev eh' (P * k) (P * step)) (L := Ls)
    (fun x q j hj => by simp [splitCoeff, nev _ _ _ hj, neh' _ _ _ hj])
    (fun x q j hj => by simp [Ls, splitCoeff, nL _ _ _ hj]) (fun x q j hj => by
      rw [convolve_splitCoeff (lab := lab) (fun x y j h => (hb x y j h).symm),
        convolve_splitCoeff_copiesCoeff]
      simp only [splitCoeff, he' x q.1 j hj, show convolve b (0 : X → G₀ → ℤ → ZMod 2) = 0 from
        funext₃ fun x y i => by simp [convolve],
        show convolve (0 : X → G₀ → ℤ → ZMod 2) c₀ = 0 from
        funext₃ fun x y i => by simp [convolve], Pi.zero_apply]
      split_ifs <;> ring)
  exact ⟨{
    X := X, G₀ := G₀, c₀ := c₀, b := b, lab := lab, ev := ev, eh := eh', gm := gm, km := km
    Hs := Hs + convolve gm Ls, e₀ := e₀, gr := gr, Ψ := Ψ, δ := δ, cl := cl, cl' := cl'
    σ₂ := σ₂, σQ := σQ
    square := S'
    gm_bijective := hgm, km_bijective := hkm, coeff₀ := hc₀, graded := hbgr, keeps := hb
    lab_mem := hlab, level_le := hlev, coeff := hδ, chain := hfd, hook := hhook
    hook_homology := hhom, degree := hdeg, ev_eq := hev, neg_v := nev, neg_h := neh'
    eh_zero := fun x hx y j hj => he₀ x (fun h => absurd h.2 (not_lt.2 hx)) y j
    flip := fun t ht htN => hflip t ⟨ht, htN⟩
    eh_degree := fun x y j hj h => hdeg' x y j h
    sphere := hcl, sphere' := hcl', gm_label := hgl, gm_degree := hgdeg, km_degree := hkdeg }⟩

end FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

end
