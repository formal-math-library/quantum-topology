/-
Squares of counts by multiplicity that commute up to homotopy and the cones they compare.
-/
import Canon.Lemmas.FloerAnalysis.Flavours.Truncated
import Canon.Lemmas.KnotFloer.SurgeryFormula.TwistedAlgebra
import Mathlib.Tactic.ReduceModChar

/-!
# Naturality squares of counts

When the first two families of curves of a triangle of complexes are moved, the counts of
triangles by multiplicity at the basepoint form a square with the maps of the moves that commutes
up to the counts of rectangles.  Such a square is a map of the mapping cones, given by counts of
the same kind.  If both maps of the moves are bijective on hat homology, so is it, by the five
lemma, and then the cones have the same homology on every interval of levels bounded below whose
differences lie in the multiplicities at which the identities hold, with the same relative
grading when the map is homogeneous.  Squares compose, and homotopic maps give one.

## Main definitions

* `KnotFloer.SurgeryFormula.squareCoeff`: the counts of the map of cones of a square.
* `KnotFloer.SurgeryFormula.IsNaturalitySquare`: the hypotheses on the counts.

## Main results

* `KnotFloer.SurgeryFormula.IsNaturalitySquare.comp`: squares compose.
* `KnotFloer.SurgeryFormula.IsNaturalitySquare.nonempty_linearEquiv`: the cones have the same
  homology.
* `KnotFloer.SurgeryFormula.IsNaturalitySquare.hasRelativelyGradedEquiv`: with relative gradings.
-/

noncomputable section

open scoped Polynomial
open Finsupp HeegaardFloer FloerAnalysis FloerAnalysis.FlavourLevels

namespace KnotFloer.SurgeryFormula

variable {G G' G'' Q Q' Q'' : Type*}

/-- The counts of the map of cones given by maps `g`, `k` of the two complexes and a homotopy
`H`. -/
def squareCoeff (g : G → G' → ℤ → ZMod 2) (k : Q → Q' → ℤ → ZMod 2)
    (H : G → Q' → ℤ → ZMod 2) : G ⊕ Q → G' ⊕ Q' → ℤ → ZMod 2
  | .inl x, .inl y, n => g x y n
  | .inl x, .inr y, n => H x y n
  | .inr _, .inl _, _ => 0
  | .inr x, .inr y, n => k x y n

/-- *A square of counts that commutes up to homotopy*: maps `f` of `c` to `d` and `f'` of `c'` to
`d'`, maps `g` of `c` to `c'` and `k` of `d` to `d'`, and a homotopy `H`, with the identities at
the multiplicities in `D`. -/
structure IsNaturalitySquare (D : Set ℤ) (c : G → G → ℤ → ZMod 2) (d : Q → Q → ℤ → ZMod 2)
    (f : G → Q → ℤ → ZMod 2) (c' : G' → G' → ℤ → ZMod 2) (d' : Q' → Q' → ℤ → ZMod 2)
    (f' : G' → Q' → ℤ → ZMod 2) (g : G → G' → ℤ → ZMod 2) (k : Q → Q' → ℤ → ZMod 2)
    (H : G → Q' → ℤ → ZMod 2) : Prop where
  /-- The counts of the first cone vanish for negative multiplicities. -/
  neg_source : ∀ p q n, n < 0 → coneCoeff c d f p q n = 0
  /-- Those of the second cone do. -/
  neg_target : ∀ p q n, n < 0 → coneCoeff c' d' f' p q n = 0
  /-- Those of the square do. -/
  neg_square : ∀ p q n, n < 0 → squareCoeff g k H p q n = 0
  /-- The first map commutes with the differentials. -/
  comm_source : ∀ x q n, n ∈ D → convolve c f x q n = convolve f d x q n
  /-- The second one does. -/
  comm_target : ∀ x q n, n ∈ D → convolve c' f' x q n = convolve f' d' x q n
  /-- The map of the sources commutes with the differentials. -/
  comm_left : ∀ x y n, n ∈ D → convolve c g x y n = convolve g c' x y n
  /-- The map of the targets does. -/
  comm_right : ∀ q q' n, n ∈ D → convolve d k q q' n = convolve k d' q q' n
  /-- The square commutes up to the homotopy. -/
  null : ∀ x q n, n ∈ D →
    convolve g f' x q n + convolve f k x q n = convolve c H x q n + convolve H d' x q n

section Bilinear

variable {R : Type*} [CommRing R] [Finite G']

/-- A convolution is additive in the first map. -/
theorem convolve_add_left (a a' : G → G' → ℤ → R) (b : G' → G'' → ℤ → R) (x : G) (z : G'')
    (n : ℤ) : convolve (a + a') b x z n = convolve a b x z n + convolve a' b x z n := by
  have := Fintype.ofFinite G'
  simp only [convolve, finsum_eq_sum_of_fintype, Pi.add_apply, add_mul, Finset.sum_add_distrib]

/-- A convolution is additive in the second map. -/
theorem convolve_add_right (a : G → G' → ℤ → R) (b b' : G' → G'' → ℤ → R) (x : G) (z : G'')
    (n : ℤ) : convolve a (b + b') x z n = convolve a b x z n + convolve a b' x z n := by
  have := Fintype.ofFinite G'
  simp only [convolve, finsum_eq_sum_of_fintype, Pi.add_apply, mul_add, Finset.sum_add_distrib]

omit [Finite G'] in
/-- A convolution at a multiplicity depends on the coefficients of those between zero and it. -/
theorem convolve_congr_of_nonneg {a a' : G → G' → ℤ → R} {b b' : G' → G'' → ℤ → R} {n : ℤ}
    (ha : ∀ x y k, 0 ≤ k → k ≤ n → a x y k = a' x y k)
    (hb : ∀ y z k, 0 ≤ k → k ≤ n → b y z k = b' y z k) (x : G) (z : G'') :
    convolve a b x z n = convolve a' b' x z n :=
  finsum_congr fun y => Finset.sum_congr rfl fun k hk => by
    have hk := Finset.mem_Icc.1 hk
    rw [ha x y k hk.1 hk.2, hb y z (n - k) (by omega) (by omega)]

end Bilinear

/-- The parts of the image of a chain under the map of a square. -/
theorem squareCoeff_apply [Finite G'] [Finite Q'] {L : Set ℤ} {g : G → G' → ℤ → ZMod 2}
    {k : Q → Q' → ℤ → ZMod 2} {H : G → Q' → ℤ → ZMod 2}
    (hg : IsSummable g L) (hk : IsSummable k L) (hH : IsSummable H L)
    (u : (G ⊕ Q) × L →₀ ZMod 2) :
    coneFst (ZMod 2) G' Q' L (levelMap (squareCoeff g k H) L u) =
        levelMap g L (coneFst (ZMod 2) G Q L u) ∧
      coneSnd (ZMod 2) G' Q' L (levelMap (squareCoeff g k H) L u) =
        levelMap H L (coneFst (ZMod 2) G Q L u) + levelMap k L (coneSnd (ZMod 2) G Q L u) := by
  classical
  have hS : IsSummable (squareCoeff g k H) L := by
    rintro (x | x) (y | y) i hi
    · simpa [squareCoeff] using hg x y i hi
    · simpa [squareCoeff] using hH x y i hi
    · simp [squareCoeff]
    · simpa [squareCoeff] using hk x y i hi
  induction u using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => exact ⟨by simp [map_add, ha.1, hb.1],
      by simp only [map_add, ha.2, hb.2]; abel⟩
  | single p r =>
    obtain ⟨x | x, i⟩ := p
    · rw [show Finsupp.single ((Sum.inl x : G ⊕ Q), i) r =
          coneInl (ZMod 2) G Q L (Finsupp.single (x, i) r) by simp, cone_proj_incl.1,
        cone_proj_incl.2.1]
      constructor <;> ext ⟨y, j⟩ <;>
        simp [levelMap_single_apply hS, levelMap_single_apply hg, levelMap_single_apply hH,
          squareCoeff]
    · rw [show Finsupp.single ((Sum.inr x : G ⊕ Q), i) r =
          coneInr (ZMod 2) G Q L (Finsupp.single (x, i) r) by simp, cone_proj_incl.2.2.1,
        cone_proj_incl.2.2.2]
      constructor <;> ext ⟨y, j⟩ <;>
        simp [levelMap_single_apply hS, levelMap_single_apply hk, squareCoeff]

namespace IsNaturalitySquare

variable {D : Set ℤ} {c : G → G → ℤ → ZMod 2} {d : Q → Q → ℤ → ZMod 2}
  {f : G → Q → ℤ → ZMod 2} {c' : G' → G' → ℤ → ZMod 2} {d' : Q' → Q' → ℤ → ZMod 2}
  {f' : G' → Q' → ℤ → ZMod 2} {g : G → G' → ℤ → ZMod 2} {k : Q → Q' → ℤ → ZMod 2}
  {H : G → Q' → ℤ → ZMod 2}
  (h : IsNaturalitySquare D c d f c' d' f' g k H)

section Comp

variable {c'' : G'' → G'' → ℤ → ZMod 2} {d'' : Q'' → Q'' → ℤ → ZMod 2}
  {f'' : G'' → Q'' → ℤ → ZMod 2} {g' : G' → G'' → ℤ → ZMod 2} {k' : Q' → Q'' → ℤ → ZMod 2}
  {H' : G' → Q'' → ℤ → ZMod 2} [Finite G] [Finite G'] [Finite G''] [Finite Q] [Finite Q']
  [Finite Q'']
include h

/-- **Squares compose.** -/
theorem comp (h' : IsNaturalitySquare D c' d' f' c'' d'' f'' g' k' H')
    (hD : ∀ n ∈ D, ∀ j, 0 ≤ j → j ≤ n → j ∈ D) :
    IsNaturalitySquare D c d f c'' d'' f'' (convolve g g') (convolve k k')
      (convolve g H' + convolve H k') := by
  have nc : ∀ x y n, n < 0 → c x y n = 0 := fun x y n hn => by
    simpa [coneCoeff] using h.neg_source (.inl x) (.inl y) n hn
  have nd : ∀ x y n, n < 0 → d x y n = 0 := fun x y n hn =>
    h.neg_source (.inr x) (.inr y) n hn
  have nf : ∀ x y n, n < 0 → f x y n = 0 := fun x y n hn =>
    h.neg_source (.inl x) (.inr y) n hn
  have nc' : ∀ x y n, n < 0 → c' x y n = 0 := fun x y n hn => by
    simpa [coneCoeff] using h.neg_target (.inl x) (.inl y) n hn
  have nd' : ∀ x y n, n < 0 → d' x y n = 0 := fun x y n hn =>
    h.neg_target (.inr x) (.inr y) n hn
  have nf' : ∀ x y n, n < 0 → f' x y n = 0 := fun x y n hn =>
    h.neg_target (.inl x) (.inr y) n hn
  have nc'' : ∀ x y n, n < 0 → c'' x y n = 0 := fun x y n hn => by
    simpa [coneCoeff] using h'.neg_target (.inl x) (.inl y) n hn
  have nd'' : ∀ x y n, n < 0 → d'' x y n = 0 := fun x y n hn =>
    h'.neg_target (.inr x) (.inr y) n hn
  have nf'' : ∀ x y n, n < 0 → f'' x y n = 0 := fun x y n hn =>
    h'.neg_target (.inl x) (.inr y) n hn
  have ng : ∀ x y n, n < 0 → g x y n = 0 := fun x y n hn => h.neg_square (.inl x) (.inl y) n hn
  have nk : ∀ x y n, n < 0 → k x y n = 0 := fun x y n hn => h.neg_square (.inr x) (.inr y) n hn
  have nH : ∀ x y n, n < 0 → H x y n = 0 := fun x y n hn => h.neg_square (.inl x) (.inr y) n hn
  have ng' : ∀ x y n, n < 0 → g' x y n = 0 := fun x y n hn =>
    h'.neg_square (.inl x) (.inl y) n hn
  have nk' : ∀ x y n, n < 0 → k' x y n = 0 := fun x y n hn =>
    h'.neg_square (.inr x) (.inr y) n hn
  have nH' : ∀ x y n, n < 0 → H' x y n = 0 := fun x y n hn =>
    h'.neg_square (.inl x) (.inr y) n hn
  refine ⟨h.neg_source, h'.neg_target, ?_, h.comm_source, h'.comm_target, fun x y n hn => ?_,
    fun x y n hn => ?_, fun x q n hn => ?_⟩
  · rintro (x | x) (y | y) n hn <;> simp [squareCoeff, convolve_of_neg _ _ _ _ hn]
  · rw [← convolve_assoc nc ng ng',
      convolve_congr_of_nonneg (fun a b j h0 hj => h.comm_left a b j (hD n hn j h0 hj))
        (fun _ _ _ _ _ => rfl),
      convolve_assoc ng nc' ng',
      convolve_congr_of_nonneg (fun _ _ _ _ _ => rfl)
        (fun a b j h0 hj => h'.comm_left a b j (hD n hn j h0 hj)),
      ← convolve_assoc ng ng' nc'']
  · rw [← convolve_assoc nd nk nk',
      convolve_congr_of_nonneg (fun a b j h0 hj => h.comm_right a b j (hD n hn j h0 hj))
        (fun _ _ _ _ _ => rfl),
      convolve_assoc nk nd' nk',
      convolve_congr_of_nonneg (fun _ _ _ _ _ => rfl)
        (fun a b j h0 hj => h'.comm_right a b j (hD n hn j h0 hj)),
      ← convolve_assoc nk nk' nd'']
  · have e₁ : convolve (convolve g g') f'' x q n + convolve g (convolve f' k') x q n =
        convolve (convolve c g) H' x q n + convolve (convolve g H') d'' x q n := by
      rw [convolve_assoc ng ng' nf'', ← convolve_add_right,
        convolve_congr_of_nonneg (a := g) (a' := g) (b := convolve g' f'' + convolve f' k')
          (b' := convolve c' H' + convolve H' d'')
          (fun _ _ _ _ _ => rfl) (fun a b j h0 hj => h'.null a b j (hD n hn j h0 hj)),
        convolve_add_right, ← convolve_assoc ng nc' nH', ← convolve_assoc ng nH' nd'',
        convolve_congr_of_nonneg (a := convolve g c') (a' := convolve c g)
          (fun a b j h0 hj => (h.comm_left a b j (hD n hn j h0 hj)).symm) (fun _ _ _ _ _ => rfl)]
    have e₂ : convolve g (convolve f' k') x q n + convolve f (convolve k k') x q n =
        convolve c (convolve H k') x q n + convolve (convolve H k') d'' x q n := by
      rw [← convolve_assoc ng nf' nk', ← convolve_assoc nf nk nk', ← convolve_add_left,
        convolve_congr_of_nonneg (a := convolve g f' + convolve f k)
          (a' := convolve c H + convolve H d') (b := k') (b' := k')
          (fun a b j h0 hj => h.null a b j (hD n hn j h0 hj)) (fun _ _ _ _ _ => rfl),
        convolve_add_left, convolve_assoc nc nH nk', convolve_assoc nH nd' nk',
        convolve_congr_of_nonneg (a := H) (b := convolve d' k') (a' := H) (b' := convolve k' d'')
          (fun _ _ _ _ _ => rfl) (fun a b j h0 hj => h'.comm_right a b j (hD n hn j h0 hj)),
        ← convolve_assoc nH nk' nd'']
    rw [convolve_add_right, convolve_add_left, ← convolve_assoc nc ng nH']
    linear_combination (norm := (ring_nf; reduce_mod_char)) e₁ + e₂

end Comp

section Maps

variable [Finite G] [Finite G'] [Finite Q] [Finite Q'] {L : Set ℤ} [L.OrdConnected]
include h

/-- The map of cones of a square is a chain map. -/
theorem square_comm (hD : ∀ i ∈ L, ∀ j ∈ L, i - j ∈ D) (hL : BddBelow L) :
    levelMap (squareCoeff g k H) L ∘ₗ levelDifferential (coneCoeff c d f) L =
      levelDifferential (coneCoeff c' d' f') L ∘ₗ levelMap (squareCoeff g k H) L := by
  change levelMap (squareCoeff g k H) L ∘ₗ levelMap (coneCoeff c d f) L =
    levelMap (coneCoeff c' d' f') L ∘ₗ levelMap (squareCoeff g k H) L
  rw [levelMap_comp_of_bddBelow hL h.neg_source h.neg_square,
    levelMap_comp_of_bddBelow hL h.neg_square h.neg_target]
  refine levelMap_congr hD fun p q n hn => ?_
  have := Fintype.ofFinite G
  have := Fintype.ofFinite G'
  have := Fintype.ofFinite Q
  have := Fintype.ofFinite Q'
  simp only [convolve, finsum_eq_sum_of_fintype, Fintype.sum_sum_type]
  rcases p with x | x <;> rcases q with y | y <;>
    simp only [coneCoeff, squareCoeff, ZModModule.neg_eq_self, zero_mul,
      mul_zero, Finset.sum_const_zero, add_zero, zero_add]
  · simpa [convolve, finsum_eq_sum_of_fintype] using h.comm_left x y n hn
  · have := h.null x y n hn
    simp only [convolve, finsum_eq_sum_of_fintype] at this
    linear_combination (norm := (ring_nf; reduce_mod_char)) this
  · simpa [convolve, finsum_eq_sum_of_fintype] using h.comm_right x y n hn

/-- **The five lemma on hat.**  If both maps are bijective on hat homology, so is the map of
cones. -/
theorem isHatBijective_square (h0 : (0 : ℤ) ∈ D) (hg : IsHatBijective c c' g)
    (hk : IsHatBijective d d' k) :
    IsHatBijective (coneCoeff c d f) (coneCoeff c' d' f') (squareCoeff g k H) := by
  have := ordConnected_levels Flavour.hat
  have hD : ∀ i ∈ Flavour.hat.levels, ∀ j ∈ Flavour.hat.levels, i - j ∈ D := by
    intro i (hi : i = 0) j (hj : j = 0)
    rw [hi, hj, sub_self]
    exact h0
  have hB : BddBelow Flavour.hat.levels := ⟨0, fun i (hi : i = 0) => hi.ge⟩
  have sc : IsSummable c Flavour.hat.levels :=
    (isSummable_hat_plus fun x y n hn => by
      simpa [coneCoeff] using h.neg_source (.inl x) (.inl y) n hn).1
  have sd : IsSummable d Flavour.hat.levels :=
    (isSummable_hat_plus fun x y n hn => h.neg_source (.inr x) (.inr y) n hn).1
  have sf : IsSummable f Flavour.hat.levels :=
    (isSummable_hat_plus fun x y n hn => h.neg_source (.inl x) (.inr y) n hn).1
  have sc' : IsSummable c' Flavour.hat.levels :=
    (isSummable_hat_plus fun x y n hn => by
      simpa [coneCoeff] using h.neg_target (.inl x) (.inl y) n hn).1
  have sd' : IsSummable d' Flavour.hat.levels :=
    (isSummable_hat_plus fun x y n hn => h.neg_target (.inr x) (.inr y) n hn).1
  have sf' : IsSummable f' Flavour.hat.levels :=
    (isSummable_hat_plus fun x y n hn => h.neg_target (.inl x) (.inr y) n hn).1
  have sg : IsSummable g Flavour.hat.levels :=
    (isSummable_hat_plus fun x y n hn => h.neg_square (.inl x) (.inl y) n hn).1
  have sk : IsSummable k Flavour.hat.levels :=
    (isSummable_hat_plus fun x y n hn => h.neg_square (.inr x) (.inr y) n hn).1
  have sH : IsSummable H Flavour.hat.levels :=
    (isSummable_hat_plus fun x y n hn => h.neg_square (.inl x) (.inr y) n hn).1
  have hS := cone_differential sc sd sf
  have hT := cone_differential sc' sd' sf'
  have hQ := squareCoeff_apply sg sk sH
  simp only [ZModModule.neg_eq_self] at hS hT
  have hfd : ∀ v, levelMap d Flavour.hat.levels (levelMap f Flavour.hat.levels v) =
      levelMap f Flavour.hat.levels (levelMap c Flavour.hat.levels v) :=
    levelMap_hat_comm fun x q => (h.comm_source x q 0 h0).symm
  have hfd' : ∀ v, levelMap d' Flavour.hat.levels (levelMap f' Flavour.hat.levels v) =
      levelMap f' Flavour.hat.levels (levelMap c' Flavour.hat.levels v) :=
    levelMap_hat_comm fun x q => (h.comm_target x q 0 h0).symm
  have hkd : ∀ v, levelMap d' Flavour.hat.levels (levelMap k Flavour.hat.levels v) =
      levelMap k Flavour.hat.levels (levelMap d Flavour.hat.levels v) :=
    levelMap_hat_comm fun x q => (h.comm_right x q 0 h0).symm
  have hnull : ∀ v, levelMap H Flavour.hat.levels (levelMap c Flavour.hat.levels v) +
      levelMap k Flavour.hat.levels (levelMap f Flavour.hat.levels v) =
      levelMap f' Flavour.hat.levels (levelMap g Flavour.hat.levels v) +
        levelMap d' Flavour.hat.levels (levelMap H Flavour.hat.levels v) := fun v => by
    have e := congrArg (coneSnd (ZMod 2) G' Q' _)
      (LinearMap.congr_fun (h.square_comm hD hB) (coneInl (ZMod 2) G Q _ v))
    simp only [LinearMap.comp_apply, levelDifferential, levelMap] at e
    change coneSnd _ _ _ _ (levelMap _ _ (levelMap _ _ _)) =
      coneSnd _ _ _ _ (levelMap _ _ (levelMap _ _ _)) at e
    simpa [(hQ _).1, (hQ _).2, (hS _).1, (hS _).2, (hT _).1, (hT _).2] using e
  refine ⟨fun u hu hr => ?_, fun w hw => ?_⟩
  · obtain ⟨t, ht⟩ := hr
    have e₁ := (hS u).1
    have e₂ := (hS u).2
    have e₃ := (hQ u).2
    rw [hu, map_zero] at e₁ e₂
    rw [← ht, (hT t).2] at e₃
    set a := coneFst (ZMod 2) G Q _ u
    set b := coneSnd (ZMod 2) G Q _ u
    set tA := coneFst (ZMod 2) G' Q' _ t
    set tB := coneSnd (ZMod 2) G' Q' _ t
    have htA : levelMap c' Flavour.hat.levels tA = levelMap g Flavour.hat.levels a := by
      rw [← (hT t).1, ht, (hQ u).1]
    obtain ⟨a₁, ha₁⟩ := hg.1 a e₁.symm ⟨tA, htA⟩
    set b₁ := b + levelMap f Flavour.hat.levels a₁ with hb₁def
    have hb₁ : levelMap d Flavour.hat.levels b₁ = 0 := by
      rw [hb₁def, map_add, hfd, ha₁, add_comm]
      exact e₂.symm
    set t₁ := tA + levelMap g Flavour.hat.levels a₁ with ht₁def
    have ht₁ : levelMap c' Flavour.hat.levels t₁ = 0 := by
      rw [ht₁def, map_add, htA,
        levelMap_hat_comm (fun x q => (h.comm_left x q 0 h0).symm), ha₁, ZModModule.add_self]
    obtain ⟨a₂, ha₂, s, hs⟩ := hg.2 t₁ ht₁
    rw [sub_eq_add_neg, ZModModule.neg_eq_self] at hs
    have e₄ := hnull a₁
    rw [ha₁] at e₄
    have e₅ := hnull a₂
    rw [ha₂, map_zero, zero_add] at e₅
    have hkb : levelMap d' Flavour.hat.levels (tB + levelMap H Flavour.hat.levels a₁ +
        levelMap H Flavour.hat.levels a₂ + levelMap f' Flavour.hat.levels s) =
        levelMap k Flavour.hat.levels (b₁ + levelMap f Flavour.hat.levels a₂) := by
      simp only [hb₁def, ht₁def, map_add, hfd', hs] at *
      refine Finsupp.ext fun p => ?_
      have := DFunLike.congr_fun e₃ p
      have := DFunLike.congr_fun e₄ p
      have := DFunLike.congr_fun e₅ p
      simp only [Finsupp.add_apply] at *
      grind
    obtain ⟨b₂, hb₂⟩ := hk.1 (b₁ + levelMap f Flavour.hat.levels a₂)
      (by rw [map_add, hb₁, hfd, ha₂, map_zero, add_zero]) ⟨_, hkb⟩
    refine ⟨coneInl (ZMod 2) G Q _ (a₁ + a₂) + coneInr (ZMod 2) G Q _ b₂, cone_ext ?_ ?_⟩
    · rw [(hS _).1]
      simp [ha₁, ha₂, a]
    · rw [(hS _).2]
      simp only [map_add, cone_proj_incl.1, cone_proj_incl.2.1, cone_proj_incl.2.2.1,
        cone_proj_incl.2.2.2, add_zero, zero_add, hb₂, hb₁def]
      refine Finsupp.ext fun p => ?_
      simp only [Finsupp.add_apply]
      grind
  · have e₁ := (hT w).1
    have e₂ := (hT w).2
    rw [hw, map_zero] at e₁ e₂
    set p := coneFst (ZMod 2) G' Q' _ w
    set q := coneSnd (ZMod 2) G' Q' _ w
    obtain ⟨a, ha, t, ht⟩ := hg.2 p e₁.symm
    rw [sub_eq_add_neg, ZModModule.neg_eq_self] at ht
    have e₄ := hnull a
    rw [ha, map_zero, zero_add] at e₄
    have hkf : levelMap d' Flavour.hat.levels (levelMap H Flavour.hat.levels a + q +
        levelMap f' Flavour.hat.levels t) =
        levelMap k Flavour.hat.levels (levelMap f Flavour.hat.levels a) := by
      simp only [map_add, hfd', ht, e₄]
      refine Finsupp.ext fun x => ?_
      have := DFunLike.congr_fun e₂ x
      simp only [Finsupp.add_apply, Finsupp.zero_apply] at *
      grind
    obtain ⟨b, hb⟩ := hk.1 (levelMap f Flavour.hat.levels a) (by rw [hfd, ha, map_zero]) ⟨_, hkf⟩
    set r := q + levelMap f' Flavour.hat.levels t + levelMap H Flavour.hat.levels a +
      levelMap k Flavour.hat.levels b with hrdef
    have hr : levelMap d' Flavour.hat.levels r = 0 := by
      simp only [hrdef, map_add, hkd, hb, hfd', ht, e₄]
      refine Finsupp.ext fun x => ?_
      have := DFunLike.congr_fun e₂ x
      simp only [Finsupp.add_apply, Finsupp.zero_apply] at *
      grind
    obtain ⟨b₂, hb₂, z, hz⟩ := hk.2 r hr
    rw [sub_eq_add_neg, ZModModule.neg_eq_self] at hz
    refine ⟨coneInl (ZMod 2) G Q _ a + coneInr (ZMod 2) G Q _ (b + b₂), cone_ext ?_ ?_,
      coneInl (ZMod 2) G' Q' _ t + coneInr (ZMod 2) G' Q' _ z, cone_ext ?_ ?_⟩
    · rw [(hS _).1]
      simp [ha]
    · rw [(hS _).2]
      simp [hb, hb₂, ZModModule.add_self]
    · rw [(hT _).1, sub_eq_add_neg, ZModModule.neg_eq_self]
      simp only [map_add, (hQ _).1, cone_proj_incl.1, cone_proj_incl.2.2.1, add_zero, map_zero, ht]
      rfl
    · rw [(hT _).2, sub_eq_add_neg, ZModModule.neg_eq_self]
      simp only [map_add, map_zero, (hQ _).2, cone_proj_incl.1, cone_proj_incl.2.1,
        cone_proj_incl.2.2.1, cone_proj_incl.2.2.2, add_zero, zero_add, hz, hrdef]
      refine Finsupp.ext fun x => ?_
      simp only [Finsupp.add_apply]
      grind

variable (hD : ∀ i ∈ L, ∀ j ∈ L, i - j ∈ D) (hL : BddBelow L) (h0 : (0 : ℤ) ∈ D)
  (hsq : levelDifferential (coneCoeff c d f) L ∘ₗ levelDifferential (coneCoeff c d f) L = 0)
  (hsq' : levelDifferential (coneCoeff c' d' f') L ∘ₗ
    levelDifferential (coneCoeff c' d' f') L = 0)
  (hg : IsHatBijective c c' g) (hk : IsHatBijective d d' k)
include hD hL h0 hsq hsq' hg hk

/-- The map of cones is bijective on the homology of the levels. -/
theorem quasiIso :
    (∀ v, levelDifferential (coneCoeff c d f) L v = 0 →
      levelMap (squareCoeff g k H) L v ∈
          LinearMap.range (levelDifferential (coneCoeff c' d' f') L) →
        v ∈ LinearMap.range (levelDifferential (coneCoeff c d f) L)) ∧
    ∀ w, levelDifferential (coneCoeff c' d' f') L w = 0 →
      ∃ v, levelDifferential (coneCoeff c d f) L v = 0 ∧
        levelMap (squareCoeff g k H) L v - w ∈
          LinearMap.range (levelDifferential (coneCoeff c' d' f') L) := by
  have := ordConnected_levels Flavour.hat
  have hB : BddBelow Flavour.hat.levels := ⟨0, fun i (hi : i = 0) => hi.ge⟩
  obtain ⟨hi, hs⟩ := h.isHatBijective_square h0 hg hk
  refine quasiIso_of_hat hL h.neg_source h.neg_target h.neg_square
    (fun v => LinearMap.congr_fun hsq v) (fun v => LinearMap.congr_fun hsq' v)
    (fun v => (LinearMap.congr_fun (h.square_comm hD hL) v).symm)
    (fun v => (LinearMap.congr_fun (h.square_comm (L := Flavour.hat.levels)
      (by
        intro i (hi : i = 0) j (hj : j = 0)
        rw [hi, hj, sub_self]
        exact h0) hB) v).symm) hi hs

/-- **Cones of a square.**  If both maps are bijective on hat homology, the cones have isomorphic
homology over the polynomials on every interval of levels bounded below. -/
theorem nonempty_linearEquiv :
    Nonempty (levelHomology (coneCoeff c d f) L ≃ₗ[(ZMod 2)[X]]
      levelHomology (coneCoeff c' d' f') L) := by
  obtain ⟨hi, hs⟩ := h.quasiIso hD hL h0 hsq hsq' hg hk
  obtain ⟨Φ, -⟩ := exists_linearEquiv_of_quasiIso
    (U := lowerLevel (ZMod 2) (G ⊕ Q) L) (U' := lowerLevel (ZMod 2) (G' ⊕ Q') L)
    (lowerLevel_levelMap_of_ordConnected hL h.neg_source)
    (lowerLevel_levelMap_of_ordConnected hL h.neg_target)
    (levelMap (squareCoeff g k H) L) (fun v => LinearMap.congr_fun (h.square_comm hD hL) v)
    (fun v => LinearMap.congr_fun
      (lowerLevel_levelMap_of_ordConnected hL h.neg_square).symm v) hi hs
  exact ⟨Φ⟩

/-- **Cones of a square, with gradings.**  If the differentials of the cones are homogeneous of
degree `-1` and the map of the square of degree `e`, the levels counting twice, then the
isomorphism keeps the relative grading. -/
theorem hasRelativelyGradedEquiv (gr : G ⊕ Q → ℤ) (gr' : G' ⊕ Q' → ℤ) (e : ℤ)
    (hgr : ∀ p q, ∀ i ∈ L, ∀ j ∈ L, coneCoeff c d f p q (i - j) ≠ 0 →
      gr q + 2 * j = gr p + 2 * i - 1)
    (hgr' : ∀ p q, ∀ i ∈ L, ∀ j ∈ L, coneCoeff c' d' f' p q (i - j) ≠ 0 →
      gr' q + 2 * j = gr' p + 2 * i - 1)
    (hmap : ∀ p q, ∀ i ∈ L, ∀ j ∈ L, squareCoeff g k H p q (i - j) ≠ 0 →
      gr' q + 2 * j = gr p + 2 * i + e) :
    HasRelativelyGradedEquiv (R := ZMod 2)
      (homologyPiece (lowerLevel (ZMod 2) (G ⊕ Q) L) (levelDifferential (coneCoeff c d f) L)
        fun p => gr p.1 + 2 * (p.2 : ℤ))
      (homologyPiece (lowerLevel (ZMod 2) (G' ⊕ Q') L)
        (levelDifferential (coneCoeff c' d' f') L) fun p => gr' p.1 + 2 * (p.2 : ℤ)) := by
  obtain ⟨hi, hs⟩ := h.quasiIso hD hL h0 hsq hsq' hg hk
  refine hasRelativelyGradedEquiv_of_quasiIso (c := e)
    (lowerLevel_levelMap_of_ordConnected hL h.neg_source)
    (lowerLevel_levelMap_of_ordConnected hL h.neg_target) ?_ ?_
    (levelMap (squareCoeff g k H) L) (fun v => LinearMap.congr_fun (h.square_comm hD hL) v)
    (fun v => LinearMap.congr_fun
      (lowerLevel_levelMap_of_ordConnected hL h.neg_square).symm v) ?_ hi hs <;>
    rintro ⟨x, i⟩ ⟨y, j⟩ hp <;> rw [mem_support_iff] at hp
  · rw [show levelDifferential (coneCoeff c d f) L = levelMap (coneCoeff c d f) L from rfl,
      levelMap_single_apply (isSummable_of_bddBelow h.neg_source hL), one_mul] at hp
    have := hgr x y i i.2 j j.2 hp
    simp only
    omega
  · rw [show levelDifferential (coneCoeff c' d' f') L = levelMap (coneCoeff c' d' f') L from rfl,
      levelMap_single_apply (isSummable_of_bddBelow h.neg_target hL), one_mul] at hp
    have := hgr' x y i i.2 j j.2 hp
    simp only
    omega
  · rw [levelMap_single_apply (isSummable_of_bddBelow h.neg_square hL), one_mul] at hp
    have := hmap x y i i.2 j j.2 hp
    simp only
    omega

end Maps

end IsNaturalitySquare

end KnotFloer.SurgeryFormula

end
