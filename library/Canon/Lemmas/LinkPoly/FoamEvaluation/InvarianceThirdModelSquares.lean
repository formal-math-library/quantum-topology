/-
Round trips in the local model of two braid-like triangles that square to one.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.InvarianceThirdModelMatrices
import Canon.Lemmas.LinkPoly.FoamEvaluation.PieceWebSplitting
import Canon.Lemmas.LinkPoly.FoamEvaluation.SlabFoamMap
import Canon.Lemmas.LinkPoly.FoamEvaluation.PieceSteps

/-!
# Round trips in the local model

A chain of the model back to its web whose coloured chains all return has a diagonal matrix.  An
entry with one term of no surface squares to one.  An entry with two terms is an integer, the
degree being zero, and with the squares of the terms this makes it a sign.  So the map of the
chain is its own inverse.

* `GlFoam.BraidModel.isRoundTrip`: the condition on the model.
* `GlFoam.DrawnDiagram.IsBraidWord.colourMatrix_sq_of_isRoundTrip`: the matrix.
* `GlFoam.DrawnDiagram.IsBraidWord.map_map_modelStack`: **the map is an involution.**
-/

namespace GlFoam

open Triangulation BraidModel

set_option maxSynthPendingDepth 3

namespace BraidModel

/-- All bichrome surfaces of a coloured chain have Euler characteristic zero. -/
def isFlat (P : List Step) (μ : List ℕ) (h : List (ℕ × List ℕ)) : Bool :=
  (List.range 4).all fun x => (List.range 4).all fun y => euler (separates x y) P μ h == 0

/-- The bichrome surface of `a`, `b` has Euler characteristic `2`, that of `a`, `c` has `-2` and
the others have none. -/
def isSplit (P : List Step) (μ : List ℕ) (h : List (ℕ × List ℕ)) (a b c : ℕ) : Bool :=
  (List.range 4).all fun x => (List.range 4).all fun y => euler (separates x y) P μ h ==
    if (x = a ∧ y = b) ∨ (x = b ∧ y = a) then 2
    else if (x = a ∧ y = c) ∨ (x = c ∧ y = a) then -2 else 0

/-- A chain back to its web all whose coloured chains return, one flat or two split ones over a
colouring. -/
def isRoundTrip (g : List ℕ) (P : List Step) : Bool :=
  lastWeb P g == g && (colourings g).all fun μ =>
    (histories P μ).all (fun h => top μ h == μ) &&
    match histories P μ with
    | [h] => isFlat P μ h
    | [h, h'] => (List.range 3).all (fun t => μ.getD (21 + t) 0 == 2 ^ t) &&
        [(0, 1, 2), (1, 2, 0), (2, 0, 1)].any fun x =>
          isSplit P μ h x.1 x.2.1 x.2.2 && isSplit P μ h' x.2.1 x.1 x.2.2
    | _ => false

end BraidModel

variable {N : ℕ}

/-- The ordered pair of two pigments. -/
def orderPair (i j : Fin N) : Fin N × Fin N :=
  if i < j then (i, j) else (j, i)

/-- The ordered pair of different pigments is a pair of pigments. -/
theorem orderPair_mem {i j : Fin N} (h : i ≠ j) : orderPair i j ∈ pigmentPairs N := by
  unfold orderPair pigmentPairs
  split_ifs with h'
  · simpa using h'
  · simpa using lt_of_le_of_ne (not_lt.1 h') h.symm

/-- Which pigments an ordered pair has. -/
theorem orderPair_eq_iff {i j : Fin N} {p : Fin N × Fin N} (hp : p.1 < p.2) :
    p = orderPair i j ↔ (p.1 = i ∧ p.2 = j) ∨ (p.1 = j ∧ p.2 = i) := by
  unfold orderPair
  split_ifs with h <;> simp only [Prod.ext_iff, Fin.ext_iff, Fin.lt_def] at * <;> omega

/-- Exponents `2` and `-2` at two pairs give the square of a quotient. -/
theorem prod_zpow_split {a b c : Fin N} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    {e : Fin N × Fin N → ℤ} (he : ∀ p ∈ pigmentPairs N, e p =
      if (p.1 = a ∧ p.2 = b) ∨ (p.1 = b ∧ p.2 = a) then 2
      else if (p.1 = a ∧ p.2 = c) ∨ (p.1 = c ∧ p.2 = a) then -2 else 0) :
    (∏ p ∈ pigmentPairs N, algebraMap (MvPolynomial (Fin N) ℤ)
        (FractionRing (MvPolynomial (Fin N) ℤ))
        (MvPolynomial.X p.1 - MvPolynomial.X p.2) ^ (-e p)) =
      (algebraMap (MvPolynomial (Fin N) ℤ) (FractionRing (MvPolynomial (Fin N) ℤ))
          (MvPolynomial.X a - MvPolynomial.X c) /
        algebraMap (MvPolynomial (Fin N) ℤ) (FractionRing (MvPolynomial (Fin N) ℤ))
          (MvPolynomial.X a - MvPolynomial.X b)) ^ 2 ∧
      ∑ p ∈ pigmentPairs N, e p = 0 := by
  set f := fun p : Fin N × Fin N => algebraMap (MvPolynomial (Fin N) ℤ)
    (FractionRing (MvPolynomial (Fin N) ℤ)) (MvPolynomial.X p.1 - MvPolynomial.X p.2)
  have hsq : ∀ i j, f (orderPair i j) ^ 2 = f (i, j) ^ 2 := fun i j => by
    unfold orderPair
    split_ifs
    · rfl
    · simp only [f, map_sub]
      ring
  have hne : orderPair a b ≠ orderPair a c := fun e => by
    unfold orderPair at e
    split_ifs at e <;> simp only [Prod.mk.injEq] at e <;>
      first | exact hbc e.2 | exact hbc e.1 | exact hac e.1 | exact hab e.1.symm
  have hlt : ∀ {i j : Fin N}, i ≠ j → (orderPair i j).1 < (orderPair i j).2 := fun h =>
    (Finset.mem_filter.1 (orderPair_mem h)).2
  have eb : e (orderPair a b) = 2 := by
    rw [he _ (orderPair_mem hab), if_pos ((orderPair_eq_iff (hlt hab)).1 rfl)]
  have ec : e (orderPair a c) = -2 := by
    rw [he _ (orderPair_mem hac),
      if_neg fun h => hne ((orderPair_eq_iff (hlt hac)).2 h).symm,
      if_pos ((orderPair_eq_iff (hlt hac)).1 rfl)]
  have e0 : ∀ p ∈ pigmentPairs N, p ≠ orderPair a b ∧ p ≠ orderPair a c → e p = 0 :=
    fun p hp h => by
      have hp' := (Finset.mem_filter.1 hp).2
      rw [he p hp, if_neg fun h' => h.1 ((orderPair_eq_iff hp').2 h'),
        if_neg fun h' => h.2 ((orderPair_eq_iff hp').2 h')]
  constructor
  · rw [Finset.prod_eq_mul _ _ hne (fun p hp h => by rw [e0 p hp h, neg_zero, zpow_zero])
      (fun h => absurd (orderPair_mem hab) h) (fun h => absurd (orderPair_mem hac) h), eb, ec,
      neg_neg, zpow_neg, zpow_ofNat, zpow_ofNat]
    change (f (orderPair a b) ^ 2)⁻¹ * f (orderPair a c) ^ 2 = (f (a, c) / f (a, b)) ^ 2
    rw [hsq, hsq, div_pow, div_eq_inv_mul]
  · rw [Finset.sum_eq_add _ _ hne e0 (fun h => absurd (orderPair_mem hab) h)
      (fun h => absurd (orderPair_mem hac) h), eb, ec]
    rfl

/-- An integer that is a sum of two such quotients is a sign. -/
theorem sq_eq_one_of_split {a b c : Fin N} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) {z : ℤ}
    {t t' : FractionRing (MvPolynomial (Fin N) ℤ)} (hz : t + t' = z)
    (ht : t ^ 2 = (algebraMap (MvPolynomial (Fin N) ℤ) (FractionRing (MvPolynomial (Fin N) ℤ))
        (MvPolynomial.X a - MvPolynomial.X c) /
      algebraMap (MvPolynomial (Fin N) ℤ) (FractionRing (MvPolynomial (Fin N) ℤ))
        (MvPolynomial.X a - MvPolynomial.X b)) ^ 2)
    (ht' : t' ^ 2 = (algebraMap (MvPolynomial (Fin N) ℤ) (FractionRing (MvPolynomial (Fin N) ℤ))
        (MvPolynomial.X b - MvPolynomial.X c) /
      algebraMap (MvPolynomial (Fin N) ℤ) (FractionRing (MvPolynomial (Fin N) ℤ))
        (MvPolynomial.X b - MvPolynomial.X a)) ^ 2) :
    (t + t') ^ 2 = 1 := by
  set φ := algebraMap (MvPolynomial (Fin N) ℤ) (FractionRing (MvPolynomial (Fin N) ℤ))
  have hd : φ (MvPolynomial.X a - MvPolynomial.X b) ≠ 0 := algebraMap_X_sub_X_ne_zero hab
  have e : φ (MvPolynomial.X b - MvPolynomial.X a) = -φ (MvPolynomial.X a - MvPolynomial.X b) := by
    rw [← map_neg, neg_sub]
  rw [e] at ht'
  set p := φ (MvPolynomial.X a - MvPolynomial.X c) / φ (MvPolynomial.X a - MvPolynomial.X b)
  set q := φ (MvPolynomial.X b - MvPolynomial.X c) / φ (MvPolynomial.X a - MvPolynomial.X b)
  replace ht' : t' ^ 2 = q ^ 2 := by rw [ht', div_neg, neg_sq]
  have hpq : p - q = 1 := by
    rw [← sub_div, ← map_sub, div_eq_one_iff_eq hd]
    ring_nf
  have hpne : ∀ s : ℤ, s = 1 ∨ s = -1 → (s : FractionRing (MvPolynomial (Fin N) ℤ)) * (p + q) ≠
      z := fun s hs h => by
    rw [← add_div, ← map_add, mul_div_assoc', div_eq_iff hd, ← map_intCast φ, ← map_intCast φ,
      ← map_mul, ← map_mul] at h
    have h' := congrArg (MvPolynomial.eval (Pi.single c (1 : ℤ)))
      (IsFractionRing.injective (MvPolynomial (Fin N) ℤ) _ h)
    simp [hac, hbc] at h'
    omega
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 ht with e₁ | e₁ <;>
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 ht' with e₂ | e₂ <;> rw [e₁, e₂] at hz ⊢
  · exact absurd hz (by simpa using hpne 1 (.inl rfl))
  · linear_combination (p - q + 1) * hpq
  · linear_combination (p - q + 1) * hpq
  · exact absurd hz (by simpa [neg_add_rev, add_comm] using hpne (-1) (.inr rfl))

namespace DrawnDiagram

variable {D : DrawnDiagram} {c : Fin 4 → Fin D.numCrossings}

namespace IsBraidWord

variable (h : D.IsBraidWord c) (hD : D.IsUncoloured) (r : D.State)

section RoundTrip

variable {gl : List ℕ} {hgl : isWeb gl = true} {P : List Step}
  {S : SlabFoam (h.modelWeb hD r hgl) (h.modelWeb hD r hgl)}

include h

/-- The terms over a colouring of a round trip: all return, with one weight squaring to one or two
with the squares of the split. -/
theorem colouring_terms (hS : h.HasReadings N hD r P S) (hP : isRoundTrip gl P = true)
    {γ : Fin (h.modelWeb hD r hgl).numEdges → Finset (Fin N)}
    (hγ : (h.modelWeb hD r hgl).IsColouring γ) :
    (∀ y : Colouring N S.toFoam, S.bottomPigments y = γ → S.topPigments y = γ ∧
      S.numerator y = 1 ∧ ∑ p ∈ pigmentPairs N, eulerChar S.vertex (y.bichrome p.1 p.2) = 0) ∧
    ((∃ y, (∀ y', S.bottomPigments y' = γ ↔ y' = y) ∧
        SlabFoam.transferWeight S y ^ 2 = 1) ∨
      ∃ y y' a b d, y ≠ y' ∧ (∀ z, S.bottomPigments z = γ ↔ z = y ∨ z = y') ∧
        a ≠ b ∧ a ≠ d ∧ b ≠ d ∧
        SlabFoam.transferWeight S y ^ 2 =
          (algebraMap (MvPolynomial (Fin N) ℤ) (FractionRing (MvPolynomial (Fin N) ℤ))
              (MvPolynomial.X a - MvPolynomial.X d) /
            algebraMap (MvPolynomial (Fin N) ℤ) (FractionRing (MvPolynomial (Fin N) ℤ))
              (MvPolynomial.X a - MvPolynomial.X b)) ^ 2 ∧
        SlabFoam.transferWeight S y' ^ 2 =
          (algebraMap (MvPolynomial (Fin N) ℤ) (FractionRing (MvPolynomial (Fin N) ℤ))
              (MvPolynomial.X b - MvPolynomial.X d) /
            algebraMap (MvPolynomial (Fin N) ℤ) (FractionRing (MvPolynomial (Fin N) ℤ))
              (MvPolynomial.X b - MvPolynomial.X a)) ^ 2) := by
  classical
  obtain ⟨idx, μ, hn, hidx, hμ, hmem⟩ := h.exists_reading_bottom hD r hgl hγ
  obtain ⟨f, hf, finj, fsurj⟩ := hS idx γ μ hn hγ hμ
  simp only [isRoundTrip, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at hP
  obtain ⟨htop, hcase⟩ := hP.2 μ hmem
  have hback : ∀ y, S.bottomPigments y = γ → S.topPigments y = γ := fun y hy => by
    have hr := hf y hy
    have ht := hr.top
    rw [htop _ hr.mem] at ht
    exact eq_of_readsEdges ht hμ fun x hx => by rw [hr.off x hx, hy]
  have hsq : ∀ y, S.bottomPigments y = γ →
      SlabFoam.transferWeight S y ^ 2 = y.squareWeight := fun y hy => by
    have hfill := (h.isThinning_model hD r hgl).choose_spec.isFillable γ hγ
    have e := SlabFoam.transferWeight_sq S y (hy ▸ hfill) (hback y hy ▸ hfill)
    rw [hy, hback y hy] at e
    exact mul_right_cancel₀ ((FoamBetween.webSquare_ne_zero_iff γ).2 hfill) e
  have hflat : ∀ y, S.bottomPigments y = γ → isFlat P μ (f y) = true →
      y.squareWeight = 1 ∧
        ∑ p ∈ pigmentPairs N, eulerChar S.vertex (y.bichrome p.1 p.2) = 0 := fun y hy hfl => by
    simp only [isFlat, List.all_eq_true, List.mem_range, beq_iff_eq] at hfl
    have e : ∀ p : Fin N × Fin N, eulerChar S.vertex (y.bichrome p.1 p.2) = 0 := fun p =>
      ((hf y hy).bi p.1 p.2).trans (hfl _ (hidx p.1) _ (hidx p.2))
    refine ⟨Finset.prod_eq_one fun p _ => ?_, Finset.sum_eq_zero fun p _ => e p⟩
    rw [e, neg_zero, zpow_zero]
  have hsplit : ∀ y, S.bottomPigments y = γ → ∀ a b d : Fin N, idx a < 3 → idx b < 3 →
      idx d < 3 → a ≠ b → a ≠ d → b ≠ d → isSplit P μ (f y) (idx a) (idx b) (idx d) = true →
      y.squareWeight =
          (algebraMap (MvPolynomial (Fin N) ℤ) (FractionRing (MvPolynomial (Fin N) ℤ))
              (MvPolynomial.X a - MvPolynomial.X d) /
            algebraMap (MvPolynomial (Fin N) ℤ) (FractionRing (MvPolynomial (Fin N) ℤ))
              (MvPolynomial.X a - MvPolynomial.X b)) ^ 2 ∧
        ∑ p ∈ pigmentPairs N, eulerChar S.vertex (y.bichrome p.1 p.2) = 0 := by
    intro y hy a b d ha hb hd hab had hbd hsp
    simp only [isSplit, List.all_eq_true, List.mem_range, beq_iff_eq] at hsp
    have key : ∀ i x, idx x < 3 → (idx i = idx x ↔ i = x) := fun i x hx =>
      ⟨fun e => (hn x i hx e.symm).symm, congrArg idx⟩
    refine prod_zpow_split hab had hbd fun p _ => ?_
    rw [(hf y hy).bi, hsp _ (hidx p.1) _ (hidx p.2)]
    simp only [key _ _ ha, key _ _ hb, key _ _ hd]
  obtain ⟨hs, hlist⟩ | ⟨hs, hs', hlist⟩ :
      (∃ hs, histories P μ = [hs]) ∨ ∃ hs hs', histories P μ = [hs, hs'] := by
    revert hcase
    split <;> rename_i e <;> simp [e]
  · rw [hlist] at hcase
    obtain ⟨y, hy, ey⟩ := fsurj hs (hlist ▸ List.mem_cons_self)
    have huniq : ∀ y', S.bottomPigments y' = γ ↔ y' = y := fun y' => by
      refine ⟨fun hy' => finj y' y hy' hy ?_, fun e => e ▸ hy⟩
      rw [ey]
      simpa [hlist] using (hf y' hy').mem
    refine ⟨fun y' hy' => ⟨hback y' hy', (hf y' hy').numerator, ?_⟩, .inl ⟨y, huniq, ?_⟩⟩
    · obtain rfl := (huniq y').1 hy'
      exact (hflat y' hy' (by rw [ey]; exact hcase)).2
    · rw [hsq y hy, (hflat y hy (by rw [ey]; exact hcase)).1]
  · rw [hlist] at hcase
    simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, beq_iff_eq,
      List.any_eq_true] at hcase
    by_contra hG
    obtain ⟨hlegs, ⟨a, b, d⟩, hperm, hsa, hsb⟩ := hcase
    have hp : a < 3 ∧ b < 3 ∧ d < 3 ∧ a ≠ b ∧ a ≠ d ∧ b ≠ d := by
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hperm
      omega
    have hname : ∀ t < 3, ∃ i, idx i = t := fun t ht => by
      have hr := hμ.reads (21 + t) (by omega) _ (h.firstPiece_mem (by omega))
      rw [hlegs t ht] at hr
      exact (hr.used t (Nat.testBit_two_pow_self ..)).2
    obtain ⟨ha3, hb3, hd3, hab, had, hbd⟩ := hp
    obtain ⟨ia, rfl⟩ := hname a ha3
    obtain ⟨ib, rfl⟩ := hname b hb3
    obtain ⟨id', rfl⟩ := hname d hd3
    obtain ⟨y, hy, ey⟩ := fsurj hs (hlist ▸ List.mem_cons_self)
    obtain ⟨y', hy', ey'⟩ := fsurj hs' (hlist ▸ List.mem_cons_of_mem _ List.mem_cons_self)
    have hab' : ia ≠ ib := fun e => hab (e ▸ rfl)
    have had' : ia ≠ id' := fun e => had (e ▸ rfl)
    have hbd' : ib ≠ id' := fun e => hbd (e ▸ rfl)
    have hne : hs ≠ hs' := fun e => by
      simp only [isSplit, List.all_eq_true, List.mem_range, beq_iff_eq] at hsa hsb
      have ea := hsa (idx ia) (hidx ia) (idx id') (hidx id')
      have eb := hsb (idx ia) (hidx ia) (idx id') (hidx id')
      rw [e, eb] at ea
      simp [hab, had, had.symm, hbd.symm] at ea
    have huniq : ∀ z, S.bottomPigments z = γ ↔ z = y ∨ z = y' := fun z => by
      refine ⟨fun hz => ?_, fun e => e.elim (· ▸ hy) (· ▸ hy')⟩
      have hm : f z = hs ∨ f z = hs' := by simpa [hlist] using (hf z hz).mem
      exact hm.imp (fun e => finj z y hz hy (e.trans ey.symm))
        fun e => finj z y' hz hy' (e.trans ey'.symm)
    have k := hsplit y hy ia ib id' ha3 hb3 hd3 hab' had' hbd' (by rw [ey]; exact hsa)
    have k' := hsplit y' hy' ib ia id' hb3 ha3 hd3 hab'.symm hbd' had' (by rw [ey']; exact hsb)
    refine hG ⟨fun z hz => ⟨hback z hz, (hf z hz).numerator, ?_⟩,
      .inr ⟨y, y', ia, ib, id', fun e => hne (ey.symm.trans ((congrArg f e).trans ey')), huniq,
        hab', had', hbd', (hsq y hy).trans k.1, (hsq y' hy').trans k'.1⟩⟩
    rcases (huniq z).1 hz with rfl | rfl
    exacts [k.2, k'.2]

/-- **The matrix of a round trip squares to one on colourings.** -/
theorem colourMatrix_sq_of_isRoundTrip (hS : h.HasReadings N hD r P S)
    (hP : isRoundTrip gl P = true)
    {γ δ : Fin (h.modelWeb hD r hgl).numEdges → Finset (Fin N)}
    (hγ : (h.modelWeb hD r hgl).IsColouring γ) :
    SlabFoam.colourMatrix N (S.stack S) γ δ = if γ = δ then 1 else 0 := by
  classical
  have t := (h.isThinning_model hD r hgl).choose_spec
  have hoff : ∀ {α β}, (h.modelWeb hD r hgl).IsColouring α → β ≠ α →
      SlabFoam.colourMatrix N S α β = 0 := fun {α β} hα hne => by
    refine Finset.sum_eq_zero fun y hy => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
    exact absurd (hy.2.symm.trans ((h.colouring_terms hD r hS hP hα).1 y hy.1).1) hne
  have hdeg : SlabFoam.HasWeightDegree N S 0 := fun y => by
    obtain ⟨-, hnum, hsum⟩ :=
      (h.colouring_terms hD r hS hP (S.isColouring_bottomPigments y)).1 y rfl
    refine ⟨0, hnum ▸ MvPolynomial.isHomogeneous_one _ _, ?_⟩
    rw [hsum]
    simp
  obtain ⟨hall, hterms⟩ := h.colouring_terms hD r hS hP hγ
  have hentry : SlabFoam.colourMatrix N S γ γ =
      ∑ y ∈ Finset.univ.filter (fun y => S.bottomPigments y = γ),
        SlabFoam.transferWeight S y := by
    refine Finset.sum_congr (Finset.filter_congr fun y _ => ⟨And.left, fun e => ⟨e, (hall y e).1⟩⟩)
      fun y hy => ?_
    rw [(hall y (Finset.mem_filter.1 hy).2).2.1, map_one, one_mul]
  have hone : SlabFoam.colourMatrix N S γ γ ^ 2 = 1 := by
    rcases hterms with ⟨y, hy, hw⟩ | ⟨y, y', a, b, d, hne, hy, hab, had, hbd, hw, hw'⟩
    · rw [hentry, show Finset.univ.filter (fun z => S.bottomPigments z = γ) = {y} by
        ext z; simp [hy z], Finset.sum_singleton, hw]
    · rw [show Finset.univ.filter (fun z => S.bottomPigments z = γ) = {y, y'} by
        ext z; simp [hy z], Finset.sum_pair hne] at hentry
      have hblock : colourBlock (SlabFoam.colourMatrix N S) =
          Matrix.diagonal fun x => SlabFoam.colourMatrix N S x.1 x.1 := by
        ext u v
        by_cases e : u = v
        · subst e
          simp [colourBlock]
        · rw [Matrix.diagonal_apply_ne _ e]
          exact hoff (Finset.mem_filter.1 u.2).2 fun e' => e (Subtype.ext e'.symm)
      have hpairs := SlabFoam.pairsInDegree_colourBlock hdeg t.isFillable t.isFillable
      erw [hblock] at hpairs
      obtain ⟨z, hz⟩ := hpairs.exists_int_diagonal (hasIntegralSplitting_pieceWeb t N)
        ⟨γ, Finset.mem_filter.2 ⟨Finset.mem_univ _, hγ⟩⟩
      rw [hentry]
      exact sq_eq_one_of_split hab had hbd (hentry.symm.trans hz) hw hw'
  rw [SlabFoam.colourMatrix_stack S S t.isFillable, Matrix.mul_apply,
    Finset.sum_eq_single γ (fun x _ hx => by rw [hoff hγ hx, zero_mul])
      fun hn => absurd (Finset.mem_univ γ) hn]
  by_cases e : γ = δ
  · subst e
    rw [if_pos rfl, ← pow_two, hone]
  · rw [if_neg e, hoff hγ (Ne.symm e), mul_zero]

/-- The map of a round trip is an involution. -/
theorem map_map_of_isRoundTrip (hS : h.HasReadings N hD r P S) (hP : isRoundTrip gl P = true)
    (hd : IsDualWeb N (h.modelWeb hD r hgl)) (x : StateSpace N ℤ (h.modelWeb hD r hgl)) :
    S.map hd hd (S.map hd hd x) = x := by
  rw [← LinearMap.comp_apply, ← SlabFoam.map_stack hd hd hd,
    SlabFoam.map_eq_id hd fun γ δ hγ _ => h.colourMatrix_sq_of_isRoundTrip hD r hS hP hγ]
  rfl

end RoundTrip

include h in
/-- **A round trip of the model is an involution.** -/
theorem map_map_modelStack {s : Step} {P : List Step} {g : List ℕ}
    (hP : chainFits (s :: P) g = true) (hb : ∀ t ∈ s :: P, ∃ x ∈ t.walk, x.2 = false)
    (hround : isRoundTrip g (s :: P) = true)
    (e : h.modelWeb hD r (isWeb_lastWeb hP) = h.modelWeb hD r (isWeb_of_chainFits hP))
    (hd : IsDualWeb N (h.modelWeb hD r (isWeb_of_chainFits hP)))
    (x : StateSpace N ℤ (h.modelWeb hD r (isWeb_of_chainFits hP))) :
    (e ▸ h.modelStack hD r s P hP).map hd hd ((e ▸ h.modelStack hD r s P hP).map hd hd x) = x :=
  h.map_map_of_isRoundTrip hD r
    (HasReadings.cast h hD r (beq_iff_eq.1 (Bool.and_eq_true .. ▸ hround :).1) e
      (h.hasReadings_modelStack hD r P s hP hb)) hround hd x

end IsBraidWord

end DrawnDiagram

end GlFoam
