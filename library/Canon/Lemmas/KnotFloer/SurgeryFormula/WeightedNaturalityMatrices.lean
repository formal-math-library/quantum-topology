/-
Naturality squares from matrices of twisted values.
-/
import Canon.Lemmas.KnotFloer.SurgeryFormula.CyclicLevels
import Canon.Lemmas.KnotFloer.SurgeryFormula.TwistedCoefficients
import Canon.Lemmas.KnotFloer.SurgeryFormula.WeightedNaturality

/-!
# Naturality squares from matrices

Matrices over the twisted ring for the differentials, the two maps, the two maps of a move and the
homotopy, with the identities of the square, give a naturality square of coefficients below `N`.
The map of the first complexes keeps the label; that of the second ones may change it by weights
of the generators, and when it changes it by these alone its coefficients are those of one map on
every copy, so bijective on hat homology with it.

## Main results

* `KnotFloer.SurgeryFormula.isNaturalitySquare_of_matrices`: the square.
* `KnotFloer.SurgeryFormula.coefficientsBetween_eq_copiesCoeff`: a map that moves labels by
  weights acts by copies.
* `KnotFloer.SurgeryFormula.isHatBijective_copiesCoeff`: copies of a map bijective on hat
  homology.
-/

noncomputable section

open Finsupp HeegaardFloer FloerAnalysis FloerAnalysis.FlavourLevels

namespace KnotFloer.SurgeryFormula

variable {N m : ℕ} [NeZero m]

/-- **The square from matrices.** -/
theorem isNaturalitySquare_of_matrices {G G' Q Q' : Type*} [Fintype G] [Fintype G'] [Fintype Q]
    [Fintype Q'] {D : Matrix G G (TwistedRing N m)} {E : Matrix Q Q (TwistedRing N m)}
    {F : Matrix G Q (TwistedRing N m)} {D' : Matrix G' G' (TwistedRing N m)}
    {E' : Matrix Q' Q' (TwistedRing N m)} {F' : Matrix G' Q' (TwistedRing N m)}
    {A : Matrix G G' (TwistedRing N m)} {B : Matrix Q Q' (TwistedRing N m)}
    {H : Matrix G Q' (TwistedRing N m)} (a : Q → ZMod m) (a' : Q' → ZMod m) (hD : IsUntwisted D)
    (hD' : IsUntwisted D') (hA : IsUntwisted A) (comm : D * F = F * E) (comm' : D' * F' = F' * E')
    (commA : D * A = A * D') (commB : E * B = B * E')
    (null : A * F' + F * B = D * H + H * E') :
    IsNaturalitySquare {n : ℤ | n < N} (coefficientsAt D) (coefficientsBetween E a a)
      (coefficientsInto F a) (coefficientsAt D') (coefficientsBetween E' a' a')
      (coefficientsInto F' a') (coefficientsAt A) (coefficientsBetween B a a')
      (coefficientsInto H a') where
  neg_source := coneCoeff_neg (fun _ _ _ h => twistedCoeff_of_neg h _ _)
    (fun _ _ _ h => twistedCoeff_of_neg h _ _) fun _ _ _ h => twistedCoeff_of_neg h _ _
  neg_target := coneCoeff_neg (fun _ _ _ h => twistedCoeff_of_neg h _ _)
    (fun _ _ _ h => twistedCoeff_of_neg h _ _) fun _ _ _ h => twistedCoeff_of_neg h _ _
  neg_square := by
    rintro (x | x) (y | y) n hn <;>
      simp [squareCoeff, coefficientsAt, coefficientsBetween, coefficientsInto,
        twistedCoeff_of_neg hn]
  comm_source x q n hn := by
    rw [convolve_coefficientsAt_into hD _ a x q hn,
      convolve_coefficientsInto_between _ _ a a x q hn, comm]
  comm_target x q n hn := by
    rw [convolve_coefficientsAt_into hD' _ a' x q hn,
      convolve_coefficientsInto_between _ _ a' a' x q hn, comm']
  comm_left x y n hn := by
    rw [convolve_coefficientsAt hD _ x y hn, convolve_coefficientsAt hA _ x y hn, commA]
  comm_right q q' n hn := by
    rw [convolve_coefficientsBetween _ _ a a a' q q' hn,
      convolve_coefficientsBetween _ _ a a' a' q q' hn, commB]
  null x q n hn := by
    rw [convolve_coefficientsAt_into hA _ a' x q hn,
      convolve_coefficientsInto_between _ _ a a' x q hn,
      convolve_coefficientsAt_into hD _ a' x q hn,
      convolve_coefficientsInto_between _ _ a' a' x q hn]
    simp only [coefficientsInto]
    rw [← map_add, ← map_add, ← Matrix.add_apply, ← Matrix.add_apply, null]

variable {X Y : Type*}

omit [NeZero m] in
/-- **A map that moves labels by weights acts by copies.**  If each entry has only the label that
is the difference of the weights of its ends, the coefficients between copies are one map on each
copy. -/
theorem coefficientsBetween_eq_copiesCoeff (M : Matrix X X (TwistedRing N m)) (a b : X → ZMod m)
    (h : ∀ x y ℓ, ℓ ≠ a x - b y → (M x y).coeff ℓ = 0) :
    coefficientsBetween M a b =
      copiesCoeff (fun x y n => twistedCoeff N n (a x - b y) (M x y)) m := by
  funext p q n
  simp only [coefficientsBetween, copiesCoeff]
  split_ifs with e
  · rw [e]
    congr 2
    ring
  · rw [twistedCoeff_apply, h p.1 q.1 _ fun e' => e (by linear_combination -e'), map_zero]

/-- The reading of the copy of the label `t`. -/
def readCopy (X : Type*) (t : ZMod m) (L : Set ℤ) :
    ((X × ZMod m) × L →₀ ZMod 2) →ₗ[ZMod 2] (X × L →₀ ZMod 2) :=
  Finsupp.lcomapDomain (fun p => ((p.1, t), p.2)) fun _ _ e => by
    simp only [Prod.mk.injEq, and_true] at e
    exact Prod.ext e.1 e.2

omit [NeZero m] in
/-- The value of a copy at a generator. -/
@[simp]
theorem readCopy_apply (t : ZMod m) {L : Set ℤ} (v : (X × ZMod m) × L →₀ ZMod 2) (p : X × L) :
    readCopy X t L v p = v ((p.1, t), p.2) := rfl

/-- Copies of a map act on each copy by it. -/
theorem readCopy_levelMap [Finite Y] {L : Set ℤ} {k : X → Y → ℤ → ZMod 2} (hk : IsSummable k L)
    (t : ZMod m) (v : (X × ZMod m) × L →₀ ZMod 2) :
    readCopy Y t L (levelMap (fun p q n => if p.2 = q.2 then k p.1 q.1 n else 0) L v) =
      levelMap k L (readCopy X t L v) := by
  classical
  have hk' : IsSummable (fun (p : X × ZMod m) (q : Y × ZMod m) n =>
      if p.2 = q.2 then k p.1 q.1 n else 0) L := fun p q i hi =>
    (hk p.1 q.1 i hi).subset fun j hj => ⟨hj.1, fun e => hj.2 (by simp [e])⟩
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | single p r =>
    obtain ⟨⟨x, t'⟩, i⟩ := p
    refine Finsupp.ext fun ⟨y, j⟩ => ?_
    rw [readCopy_apply, levelMap_single_apply hk']
    by_cases e : t' = t
    · subst e
      rw [show readCopy X t' L (single ((x, t'), i) r) = single (x, i) r from
        Finsupp.ext fun q => by simp [single_apply, Prod.ext_iff], levelMap_single_apply hk,
        if_pos rfl]
    · rw [show readCopy X t L (single ((x, t'), i) r) = 0 from
        Finsupp.ext fun q => by simp [e, Prod.ext_iff], map_zero, if_neg e, mul_zero,
        Finsupp.zero_apply]

/-- The chain with given copies. -/
def glueCopies {L : Set ℤ} (v : ZMod m → (X × L →₀ ZMod 2)) :
    (X × ZMod m) × L →₀ ZMod 2 :=
  ∑ t, Finsupp.mapDomain (fun p => ((p.1, t), p.2)) (v t)

/-- Its copies are the given ones. -/
theorem readCopy_glueCopies {L : Set ℤ} (v : ZMod m → (X × L →₀ ZMod 2)) (t : ZMod m) :
    readCopy X t L (glueCopies v) = v t := by
  refine Finsupp.ext fun ⟨z, i⟩ => ?_
  simp only [readCopy_apply, glueCopies, Finsupp.finsetSum_apply]
  rw [Finset.sum_eq_single t (fun s _ hs => Finsupp.mapDomain_of_notMem_range _ _ fun ⟨p, hp⟩ =>
    hs (congrArg (fun q : (X × ZMod m) × L => q.1.2) hp)) fun e => absurd (Finset.mem_univ _) e]
  exact Finsupp.mapDomain_apply (fun (p q : X × L) e =>
    Prod.ext (congrArg (fun r : (X × ZMod m) × L => r.1.1) e :)
      (congrArg (fun r : (X × ZMod m) × L => r.2) e :)) (v t) (z, i)

omit [NeZero m] in
/-- Chains with the same copies are equal. -/
theorem eq_of_readCopy_eq {L : Set ℤ} {u u' : (X × ZMod m) × L →₀ ZMod 2}
    (h : ∀ t, readCopy X t L u = readCopy X t L u') : u = u' :=
  Finsupp.ext fun | ⟨⟨z, t⟩, i⟩ => DFunLike.congr_fun (h t) (z, i)

/-- **Copies of a map bijective on hat homology are bijective on it.** -/
theorem isHatBijective_copiesCoeff [Finite X] [Finite Y] {c : X → X → ℤ → ZMod 2}
    {c' : Y → Y → ℤ → ZMod 2} {k : X → Y → ℤ → ZMod 2} (hc : ∀ x y n, n < 0 → c x y n = 0)
    (hc' : ∀ x y n, n < 0 → c' x y n = 0) (hk : ∀ x y n, n < 0 → k x y n = 0)
    (h : IsHatBijective c c' k) :
    IsHatBijective (copiesCoeff c m) (copiesCoeff c' m)
      (fun p q n => if p.2 = q.2 then k p.1 q.1 n else 0) := by
  classical
  have rc : ∀ t v, readCopy X t _ (levelMap (copiesCoeff c m) Flavour.hat.levels v) =
      levelMap c Flavour.hat.levels (readCopy X t _ v) :=
    readCopy_levelMap (m := m) (isSummable_hat_plus hc).1
  have rc' : ∀ t v, readCopy Y t _ (levelMap (copiesCoeff c' m) Flavour.hat.levels v) =
      levelMap c' Flavour.hat.levels (readCopy Y t _ v) :=
    readCopy_levelMap (m := m) (isSummable_hat_plus hc').1
  have rk := readCopy_levelMap (m := m) (isSummable_hat_plus hk).1
  refine ⟨fun v hv hr => ?_, fun w hw => ?_⟩
  · obtain ⟨s, hs⟩ := hr
    have ht : ∀ t, ∃ e, levelMap c Flavour.hat.levels e = readCopy X t _ v := fun t =>
      h.1 _ (by rw [← rc, hv, map_zero]) ⟨readCopy Y t _ s, by rw [← rc', hs, rk]⟩
    choose e he using ht
    exact ⟨glueCopies e, eq_of_readCopy_eq fun t => by rw [rc, readCopy_glueCopies, he]⟩
  · have ht : ∀ t, ∃ v, levelMap c Flavour.hat.levels v = 0 ∧
        levelMap k Flavour.hat.levels v - readCopy Y t _ w ∈
          LinearMap.range (levelMap c' Flavour.hat.levels) := fun t =>
      h.2 _ (by rw [← rc', hw, map_zero])
    choose v hv hr using ht
    choose s hs using hr
    refine ⟨glueCopies v, eq_of_readCopy_eq fun t => ?_,
      glueCopies s, eq_of_readCopy_eq fun t => ?_⟩
    · rw [rc, readCopy_glueCopies, hv, map_zero]
    · rw [rc', readCopy_glueCopies, map_sub, rk, readCopy_glueCopies, hs]

end KnotFloer.SurgeryFormula

end
