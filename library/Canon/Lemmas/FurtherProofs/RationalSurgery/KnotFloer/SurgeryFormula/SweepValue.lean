/-
The second map of a sweep continued on all the labels.
-/
import Canon.Lemmas.KnotFloer.SurgeryFormula.SquareClass
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.SweepCounts

/-!
# The second map of a sweep on all the labels

Counts between the copies of one degree below a level commute with the differentials in all
multiplicities once they are cut to that degree.  A second map homotopic below the level to their
composite with the coefficients at `z` then has its parts of the other degrees null homotopic
there: label by label it is homotopic to counts of all multiplicities that have the degree of
these coefficients and are the flip after them, with no bound on the degrees of the label.

## Main results

* `KnotFloer.SurgeryFormula.eq_degreePartCounts_of_seen`: counts of one degree that see the class
  have degree zero.
* `KnotFloer.SurgeryFormula.exists_levelContinuation`: the second map continued on all the labels.
-/

noncomputable section

open Finsupp HeegaardFloer FloerAnalysis FloerAnalysis.FlavourLevels
  FurtherProofs.RationalSurgery.FloerAnalysis.FlavourLevels
  FurtherProofs.RationalSurgery.FloerAnalysis.GradedTower FloerAnalysis.Surgery

namespace FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

open _root_.KnotFloer _root_.KnotFloer.SurgeryFormula
open FurtherProofs.RationalSurgery

/-- The coefficient ring, polynomials in one variable over the field with two elements. -/
@[reducible] private def FU : Type := MvPolynomial (Fin 1) (ZMod 2)

variable {X G G₀ : Type*} [Finite X] [Finite G₀] {C : KnotComplex G} {e₀ : G₀ ≃ G}
  {c₀ c₀' : G₀ → G₀ → ℤ → ZMod 2}

omit [Finite X] in
/-- **Counts of one degree that see the class have degree zero.**  If the counts between the copies
have one degree below `N`, a bound for the spread of the degrees, and their part of degree zero
carries the class at `z` to no boundary, then below `N` they are that part. -/
theorem eq_degreePartCounts_of_seen {kz : G₀ → G₀ → ℤ → ZMod 2} {N : ℕ} {e : ℤ}
    (hdeg : ∀ x y, ∀ n < (N : ℤ), kz x y n ≠ 0 →
      columnDegree C e₀ y = rowDegree C e₀ x + 2 * n + e)
    (hN : ∀ x y, columnDegree C e₀ y - rowDegree C e₀ x + 1 < 2 * N)
    {v₀ : G₀ × plusLevels →₀ ZMod 2}
    (hne : ∀ v, levelDifferential c₀ plusLevels v ≠ copyMap C e₀ kz v₀) (x y : G₀) {n : ℤ}
    (hn : n < (N : ℤ)) :
    kz x y n = degreePartCounts (rowDegree C e₀) (columnDegree C e₀) 0 kz x y n := by
  rcases eq_or_ne e 0 with rfl | he
  · unfold degreePartCounts
    split_ifs with h
    · rfl
    · by_contra h0
      exact h (hdeg x y n hn h0)
  refine absurd ?_ (hne 0)
  have h0 : degreePartCounts (rowDegree C e₀) (columnDegree C e₀) 0 kz = 0 :=
    funext₃ fun x y n => by
      by_contra h
      have hd := degree_of_degreePartCounts h
      have hn : n < (N : ℤ) := by have := hN x y; omega
      rw [degreePartCounts, if_pos hd] at h
      have := hdeg x y n hn h
      omega
  have ns : IsSummable (0 : G₀ → G₀ → ℤ → ZMod 2) plusLevels :=
    isSummable_of_bddBelow (fun _ _ _ _ => rfl) bddBelow_Ici
  have hz := LinearMap.congr_fun (levelMap_add ns ns) v₀
  rw [add_zero, LinearMap.add_apply, ZModModule.add_self] at hz
  rw [map_zero, copyMap, h0, hz]

/-- **The second map of all the labels continued.**  Let labels in `W` have class maps and,
against counts between the copies of degree zero below `N` that carry the class at `z` to no
boundary, homotopies below `N` from their coefficients at `z` to the second map.  Then there are
counts that vanish off `W`, have the degree `-2 s`, are homotopic to the second map below `N` on
the labels in `W` and on each of these are, in the model of `B⁺`, the flip after the coefficients
at `z` up to an equivariant homotopy. -/
theorem exists_levelContinuation {hC : HasFlipEquivalence C}
    (hneg₀ : ∀ x y j, j < 0 → c₀ x y j = 0)
    (hc₀ : ∀ x y (j : ℕ), c₀ x y j = (C.differential (single (e₀ x) 1) (e₀ y)).coeff (single 0 j))
    (hneg₀' : ∀ x y j, j < 0 → c₀' x y j = 0)
    (hc₀' : ∀ x y j, c₀' x y j = coeffCounts C.differential e₀
      (fun v => C.alexander v - C.alexander (e₀ x)) (e₀ x) y j)
    {b : X → X → ℤ → ZMod 2} {gr lab : X → ℤ} {W : Set ℤ} {s : ℤ → ℤ} (hbgr : IsGradedBy b gr)
    (hb : ∀ x y j, b x y j ≠ 0 → lab x = lab y) (hsq : ∀ x y n, convolve b b x y n = 0)
    {Ψ : ∀ t, ({x // lab x = t} →₀ FU) →ₗ[FU] (G →₀ FU)}
    {δ : ∀ t, ({x // lab x = t} →₀ FU) →ₗ[FU] ({x // lab x = t} →₀ FU)}
    (hlev : ∀ t ∈ W, HasLevelLE (Ψ t) C.alexander (s t))
    (hδ : ∀ t ∈ W, ∀ (x y : {x // lab x = t}) (j : ℕ),
      b x y j = (δ t (single x 1) y).coeff (single 0 j))
    (hfd : ∀ t ∈ W, Ψ t ∘ₗ δ t = C.differential ∘ₗ Ψ t)
    (hdeg : ∀ t ∈ W, ∀ (x : {x // lab x = t}) v, ∀ μ ∈ (Ψ t (single x 1) v).support,
      C.maslov v - 2 * (μ 0 : ℤ) = gr x)
    {eh : X → G₀ → ℤ → ZMod 2} {N : ℕ}
    (hN : ∀ x y, columnDegree C e₀ y - rowDegree C e₀ x + 1 < 2 * N)
    {cl : (bComplex C).Chain} (hcl : (columnTower C).IsSphereClass cl)
    {cl' : (bComplex' C).Chain} (hcl' : (rowTower C).IsSphereClass cl')
    (hnull : ∀ t ∈ W, ∃ kz : G₀ → G₀ → ℤ → ZMod 2, (∀ x y n, n < 0 → kz x y n = 0) ∧
      (∀ x y, ∀ n < (N : ℤ),
        kz x y n = degreePartCounts (rowDegree C e₀) (columnDegree C e₀) 0 kz x y n) ∧
      (∀ x y, ∀ n < (N : ℤ), convolve c₀' kz x y n = convolve kz c₀ x y n) ∧
      (∀ v, levelDifferential c₀ plusLevels v ≠ copyMap C e₀ kz
        ((copyModel e₀ (fun v => -C.alexander v) (mem_bRegion'_iff C.alexander)).symm cl')) ∧
      ∃ K : {x // lab x = t} → G₀ → ℤ → ZMod 2,
        (∀ x y n, n < 0 → K x y n = 0) ∧ ∀ x y, ∀ n < (N : ℤ),
          convolve (coeffCounts (Ψ t) e₀ fun v => C.alexander v - s t) kz x y n + eh x y n =
            convolve (fun x y : {x // lab x = t} => b x y) K x y n + convolve K c₀ x y n) :
    ∃ eh' L : X → G₀ → ℤ → ZMod 2, (∀ x y n, n < 0 → eh' x y n = 0) ∧
      (∀ x y n, n < 0 → L x y n = 0) ∧
      (∀ x, lab x ∉ W → ∀ y n, eh' x y n = 0) ∧ (∀ x, lab x ∉ W → ∀ y n, L x y n = 0) ∧
      (∀ x y, ∀ n < (N : ℤ), lab x ∈ W →
        eh x y n + eh' x y n = convolve b L x y n + convolve L c₀ x y n) ∧
      (∀ x y n, eh' x y n ≠ 0 → C.maslov (e₀ y) = gr x + 2 * n - 2 * s (lab x)) ∧
      ∀ t ∈ W, ∃ H : ({x // lab x = t} × plusLevels →₀ ZMod 2) →ₗ[ZMod 2] (bComplex C).Chain,
        (∀ u, H (lowerLevel (ZMod 2) _ plusLevels u) = (bComplex C).U (H u)) ∧
        IsHomogeneous (levelDegree fun x : {x // lab x = t} => gr x) (bComplex C).grading
          (1 - 2 * s t) H ∧
        ∀ u, (flipEquivalence C hC).1 (copyModel e₀ (fun v => -C.alexander v)
            (mem_bRegion'_iff C.alexander)
              (levelMap (coeffCounts (Ψ t) e₀ fun v => C.alexander v - s t) plusLevels u)) +
            copyModel e₀ (fun _ => 0) (mem_bRegion_iff C.alexander)
              (levelMap (fun x : {x // lab x = t} => eh' x) plusLevels u) =
          H (levelDifferential (fun x y : {x // lab x = t} => b x y) plusLevels u) +
            (bComplex C).differential (H u) := by
  classical
  have hgr : ∀ t, IsGradedBy (fun x y : {x // lab x = t} => b x y) fun x => gr x.1 := fun t =>
    ⟨fun x y j => hbgr.eq_zero_of_neg x.1 y.1 j, fun x y j => hbgr.degree_eq x.1 y.1 j⟩
  have hkeep : ∀ t, KeepsClass (Subtype.val : {x // lab x = t} → X) Subtype.val b :=
    fun t z w i hw => ⟨⟨w, (hb _ w i hw).symm.trans z.2⟩, rfl⟩
  have hF : ∀ t ∈ W, ∃ F L : {x // lab x = t} → G₀ → ℤ → ZMod 2,
      (∀ x y n, n < 0 → F x y n = 0) ∧ (∀ x y n, n < 0 → L x y n = 0) ∧
      (∀ (x : {x // lab x = t}) y n, F x y n ≠ 0 →
        C.maslov (e₀ y) = gr x + 2 * n - 2 * s t) ∧
      (∀ (x : {x // lab x = t}) y, ∀ n < (N : ℤ), eh x y n + F x y n =
        convolve (fun x y : {x // lab x = t} => b x y) L x y n + convolve L c₀ x y n) ∧
      ∃ H : ({x // lab x = t} × plusLevels →₀ ZMod 2) →ₗ[ZMod 2] (bComplex C).Chain,
        (∀ u, H (lowerLevel (ZMod 2) _ plusLevels u) = (bComplex C).U (H u)) ∧
        IsHomogeneous (levelDegree fun x : {x // lab x = t} => gr x) (bComplex C).grading
          (1 - 2 * s t) H ∧
        ∀ u, (flipEquivalence C hC).1 (copyModel e₀ (fun v => -C.alexander v)
            (mem_bRegion'_iff C.alexander)
              (levelMap (coeffCounts (Ψ t) e₀ fun v => C.alexander v - s t) plusLevels u)) +
            copyModel e₀ (fun _ => 0) (mem_bRegion_iff C.alexander) (levelMap F plusLevels u) =
          H (levelDifferential (fun x y : {x // lab x = t} => b x y) plusLevels u) +
            (bComplex C).differential (H u) := by
    intro t ht
    obtain ⟨kz, hnegz, hpure, hkz, hne, K, nK, hK⟩ := hnull t ht
    have hsqt : ∀ (x y : {x // lab x = t}) (n : ℤ),
        convolve (fun x y : {x // lab x = t} => b x y) (fun x y => b x y) x y n = 0 := fun x y n =>
      (convolve_comapCoeff (μ := Subtype.val) Subtype.val_injective b (hkeep t) x y n).trans
        (hsq _ _ n)
    obtain ⟨F, nF, hFdeg, hFeh, hH⟩ := exists_flip_homotopy_of_continuation (hC := hC)
      (gr := fun x : {x // lab x = t} => gr x.1) (fh := fun x : {x // lab x = t} => eh x)
      hneg₀ hc₀ hneg₀' hc₀' (hgr t) (hδ t ht) (hlev t ht) (hfd t ht) (hdeg t ht) hsqt
      hnegz nK hkz hN hK hcl hcl' hne
    set gt : {x // lab x = t} → ℤ := fun x => gr x.1
    set K₀ := degreePartCounts gt (columnDegree C e₀) (1 - 2 * s t) K
    have hcdeg : ∀ (x y : {x // lab x = t}) n, b x y n ≠ 0 → gt y = gt x + 2 * n + -1 :=
      fun x y n hn => by
        have := hbgr.degree_eq x.1 y.1 n hn
        simp only [gt]
        omega
    refine ⟨F, K + K₀, nF, fun x y n hn => by
      simp [K₀, nK x y n hn, degreePartCounts], hFdeg, fun x y n hn => ?_, hH⟩
    rw [convolve_add_right, convolve_add_left,
      show convolve (fun x y : {x // lab x = t} => b x y) K₀ x y n = _ from
        convolve_degreePartCounts_right (e := -(2 * s t)) hcdeg (by ring) x y n,
      show convolve K₀ c₀ x y n = _ from convolve_degreePartCounts_left
        (e := -(2 * s t)) (degree_columnCounts hneg₀ hc₀) (by ring) x y n, hFeh x y n hn]
    by_cases h : columnDegree C e₀ y = gt x + 2 * n + -(2 * s t)
    · simp only [degreePartCounts, if_pos h]
      rw [ZModModule.add_self, add_add_add_comm, ZModModule.add_self]
    · have h0 : convolve (coeffCounts (Ψ t) e₀ fun v => C.alexander v - s t) kz x y n = 0 := by
        rw [convolve_congr_of_lt hn (fun _ _ _ _ => rfl) hpure x y,
          convolve_degreePartCounts_right (M := gt) (degree_shiftCounts (hdeg t ht))
            (add_zero _) x y n, degreePartCounts, if_neg h]
      simp only [degreePartCounts, if_neg h]
      have := hK x y n hn
      rw [h0, zero_add] at this
      rw [add_zero, add_zero, this, add_zero]
  choose F L nF nL hFdeg hFeh hFH using hF
  refine ⟨fun x => if h : lab x ∈ W then F (lab x) h ⟨x, rfl⟩ else 0,
    fun x => if h : lab x ∈ W then L (lab x) h ⟨x, rfl⟩ else 0,
    fun x y n hn => ?_, fun x y n hn => ?_, fun x hx y n => by simp only [dif_neg hx]; rfl,
    fun x hx y n => by simp only [dif_neg hx]; rfl, fun x y n hn hx => ?_,
    fun x y n h => ?_, fun t ht => ?_⟩
  · by_cases hx : lab x ∈ W
    · simp only [dif_pos hx]
      exact nF _ hx _ y n hn
    · simp only [dif_neg hx]
      rfl
  · by_cases hx : lab x ∈ W
    · simp only [dif_pos hx]
      exact nL _ hx _ y n hn
    · simp only [dif_neg hx]
      rfl
  · set Lg : X → G₀ → ℤ → ZMod 2 := fun x => if h : lab x ∈ W then L (lab x) h ⟨x, rfl⟩ else 0
    have hL : (fun z : {z // lab z = lab x} => Lg z) = L (lab x) hx := funext fun ⟨z, hz⟩ => by
      have key : ∀ (t : ℤ) (hz : lab z = t) (ht : t ∈ W), Lg z = L t ht ⟨z, hz⟩ := by
        rintro t rfl ht
        exact dif_pos ht
      exact key _ hz hx
    simp only [dif_pos hx]
    refine (hFeh _ hx ⟨x, rfl⟩ y n hn).trans ?_
    rw [← hL]
    exact congrArg₂ (· + ·)
      (convolve_comapCoeff (μ := id) Subtype.val_injective Lg (hkeep _) ⟨x, rfl⟩ y n)
      (finsum_congr fun _ => rfl)
  · by_cases hx : lab x ∈ W
    · simp only [dif_pos hx] at h
      exact hFdeg _ hx ⟨x, rfl⟩ y n h
    · exact absurd (by simp only [dif_neg hx]; rfl) h
  · obtain ⟨H, hU, hh, hH⟩ := hFH t ht
    refine ⟨H, hU, hh, fun u => ?_⟩
    rw [show (fun x : {x // lab x = t} => if h : lab x ∈ W then F (lab x) h ⟨x, rfl⟩ else 0) =
      F t ht from funext fun ⟨x, hx⟩ => by subst hx; rw [dif_pos ht]]
    exact hH u

end FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

end
