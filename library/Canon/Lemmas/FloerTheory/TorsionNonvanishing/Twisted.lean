/-
The twisted differential at `U = 1` of a set of generators of a pointed diagram.
-/
import Canon.Lemmas.FloerTheory.InfinityTriangle.Gauge
import Canon.Lemmas.FloerAnalysis.Flavours.DiscCounts
import Canon.Lemmas.FloerAnalysis.SURG.Plus.WeightedSums

/-!
# Twisted counts at `U = 1`

Given points `q` off the circles and elements `u` of a ring of characteristic two, a disc of index
one has the weight `∏ u_i ^ n_i`, with `n_i` its multiplicity at `q_i`, which is never negative.
On a set of generators between which the discs of index one are finitely many, as on the part of a
torsion generator, the sums of the weights form a matrix.  It squares to zero when the pairs of
discs over a class of index two are even and the degeneration parities vanish, and at units one
it is the matrix of the folded differential (Ozsváth and Szabó, *Holomorphic disks and three
manifold invariants: properties and applications*, Section 8, for twisted coefficients).

## Main definitions

* `FloerTheory.TorsionNonvanishing.twistedMatrix`: the matrix of the sums
  `FloerAnalysis.Weighted.discSum`, whose entry `(y, x)` is the sum over the discs from `x` to
  `y`.
* `FloerTheory.TorsionNonvanishing.TwistedInputs`: finiteness, positivity, even pairs and parities.

## Main results

* `FloerTheory.TorsionNonvanishing.TwistedInputs.of_levelInputs`: the inputs from those of each
  multiplicity at a point, when one multiplicity occurs between two generators.
* `FloerTheory.TorsionNonvanishing.TwistedInputs.twistedMatrix_mul_self`: the square is zero.
* `FloerTheory.TorsionNonvanishing.TwistedInputs.twistedMatrix_map`: change of rings.
* `FloerTheory.TorsionNonvanishing.TwistedInputs.twistedMatrix_one`: at units one it is folded.
-/

open Set HeegaardFloer FloerAnalysis FloerAnalysis.Degeneration
open FloerAnalysis.Weighted (weight weight_add)
open scoped Manifold ContDiff

noncomputable section

namespace FloerTheory.TorsionNonvanishing

variable {R R' : Type*} [CommRing R] [CommRing R'] {l : ℕ}

/-- At units one all weights are one. -/
@[simp]
theorem weight_one (k : Fin l →₀ ℕ) : weight (fun _ => (1 : R)) k = 1 := by
  simp [weight]

/-- A ring map carries weights to weights. -/
theorem map_weight (f : R →+* R') (u : Fin l → R) (k : Fin l →₀ ℕ) :
    f (weight u k) = weight (f ∘ u) k := by
  simp [weight]

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} (α β : Fin d → Circle → S) (q : Fin l → S)
  (J : ℝ → ∀ x : SymmetricProductSpace S d,
    TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x)

/-- The matrix of the twisted differential on a set of generators, rows for the targets. -/
def twistedMatrix (u : Fin l → R) (G : Set (Gen α β)) : Matrix G G R :=
  Matrix.of fun y x => Weighted.discSum u α β q J x.1 y.1

/-- What the twisted differential on a set takes: finitely many discs of index one between its
members, none negative at the points, even pairs, vanishing parities, closedness under classes. -/
structure TwistedInputs (G : Set (Gen α β)) : Prop where
  /-- The points lie off the circles. -/
  off : ∀ i, q i ∈ offCurves (range ∘ α) (range ∘ β)
  /-- The discs between members are finitely many. -/
  finite : ∀ x ∈ G, ∀ y ∈ G, Finite (Disc α β J x y)
  /-- The discs are not negative at the points. -/
  nonneg : ∀ (x y : Gen α β) (φ : Cls α β x y), (Orbits α β J φ).Nonempty →
    ∀ i n, IsClassMultiplicity (range ∘ α) (range ∘ β) (q i) φ n → 0 ≤ n
  /-- The pairs are even over every class of index two that is no full loop. -/
  even : ∀ (x v : Gen α β) (χ : Cls α β x v),
    IsMaslovIndex (range ∘ α) (range ∘ β) χ 2 → ¬ (x = v ∧ IsFull α β χ) →
      (Nat.card (PairsOver α β J χ) : ZMod 2) = 0
  /-- The degeneration parities vanish. -/
  parity_eq_zero : ∀ x ∈ G, parity α β J x = 0
  /-- A class joins members only with members. -/
  closed : ∀ x y : Gen α β, x ∈ G → Nonempty (Cls α β x y) → y ∈ G

variable {α β q J} {G : Set (Gen α β)}

/-- The inputs at points from those at the basepoint, when between two generators of the set only
one multiplicity at the basepoint occurs. -/
theorem TwistedInputs.of_levelInputs {z : S} (h : DiscLevels.Inputs α β z J G)
    (hoff : ∀ i, q i ∈ offCurves (range ∘ α) (range ∘ β))
    (hnonneg : ∀ (x y : Gen α β) (φ : Cls α β x y), (Orbits α β J φ).Nonempty →
      ∀ i n, IsClassMultiplicity (range ∘ α) (range ∘ β) (q i) φ n → 0 ≤ n)
    (hlevel : ∀ x ∈ G, ∀ y ∈ G, ∃ n, ∀ t : Disc α β J x y,
      IsClassMultiplicity (range ∘ α) (range ∘ β) z t.1.1 n) :
    TwistedInputs α β q J G where
  off := hoff
  finite x hx y hy := by
    obtain ⟨n, hn⟩ := hlevel x hx y hy
    have := h.finite x hx y hy n
    exact Finite.of_injective (fun t => (⟨t, hn t⟩ : DiscLevels.LevelDisc α β z J x y n))
      fun _ _ e => congrArg Subtype.val e
  nonneg := hnonneg
  even := h.even
  parity_eq_zero := h.parity_eq_zero
  closed := h.closed

namespace TwistedInputs

variable (h : TwistedInputs α β q J G)
include h

/-- **Change of rings.** -/
theorem twistedMatrix_map (f : R →+* R') (u : Fin l → R) :
    (twistedMatrix α β q J u G).map f = twistedMatrix α β q J (f ∘ u) G := by
  refine Matrix.ext fun y x => ?_
  have := h.finite x.1 x.2 y.1 y.2
  have := Fintype.ofFinite (Disc α β J x.1 y.1)
  simp only [twistedMatrix, Weighted.discSum, Weighted.discWeight, Matrix.map_apply,
    Matrix.of_apply, finsum_eq_sum_of_fintype, map_sum, map_weight]

variable (hα : CurveFamily.IsCurveFamily α) (hβ : CurveFamily.IsCurveFamily β)
  (hαβ : CurveFamily.Crosses α β)
include hα hβ hαβ

/-- **The square of the twisted differential is zero.** -/
theorem twistedMatrix_mul_self [CharP R 2] [Fintype G] (u : Fin l → R) :
    twistedMatrix α β q J u G * twistedMatrix α β q J u G = 0 := by
  classical
  let := ZMod.algebra R 2
  refine Matrix.ext fun v x => ?_
  have := fun a b : G => h.finite a.1 a.2 b.1 b.2
  have := fun a b : G => Fintype.ofFinite (Disc α β J a.1 b.1)
  simp only [Matrix.mul_apply, Matrix.zero_apply, twistedMatrix, Matrix.of_apply,
    Weighted.discSum, Weighted.discWeight, finsum_eq_sum_of_fintype]
  let T := Σ y : G, Disc α β J x.1 y.1 × Disc α β J y.1 v.1
  let g : T → Option (Cls α β x.1 v.1) := fun t =>
    if x.1 = v.1 ∧ IsFull α β (glue (J := J) ⟨t.1.1, t.2⟩) then none
    else some (glue (J := J) ⟨t.1.1, t.2⟩)
  let w : Option (Cls α β x.1 v.1) → R := fun c =>
    c.elim (weight u (ones l)) fun χ => weight u (exponent α β q χ)
  have hw : ∀ t : T, w (g t) =
      weight u (exponent α β q t.2.2.1.1) * weight u (exponent α β q t.2.1.1.1) := fun t => by
    rw [mul_comm, ← weight_add, ← exponent_juxtapose h.off (h.nonneg _ _ _ ⟨_, t.2.1.2.2⟩)
      (h.nonneg _ _ _ ⟨_, t.2.2.2.2⟩)]
    simp only [g]
    split_ifs with hf
    · exact congrArg (weight u) (exponent_of_isFull h.off hf.2).symm
    · rfl
  -- all composable pairs from a member pass through members
  let e : T ≃ Composable α β J x.1 v.1 :=
    { toFun := fun t => ⟨t.1.1, t.2⟩
      invFun := fun t => ⟨⟨t.1, h.closed x.1 t.1 x.2 ⟨t.2.1.1.1⟩⟩, t.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  refine Eq.trans ?_ ((finsum_eq_sum_of_fintype _).symm.trans
    (Weighted.finsum_eq_zero_of_even_fibres g w (Set.toFinite _) fun c _ => ?_))
  · rw [Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.sum_mul_sum, Fintype.sum_prod_type, Finset.sum_comm]
    exact Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun s _ => (hw ⟨y, t, s⟩).symm
  refine Eq.trans (congrArg Nat.cast (Nat.card_congr (e.subtypeEquiv (q := fun t =>
    (if x.1 = v.1 ∧ IsFull α β (glue t) then none else some (glue t)) = c) fun _ => Iff.rfl))) ?_
  cases c with
  | none =>
    by_cases hxv : x.1 = v.1
    · obtain rfl : x = v := Subtype.ext hxv
      rw [← h.parity_eq_zero x.1 x.2, parity, ← Nat.card_congr (fullPairsEquiv x.1)]
      exact congrArg Nat.cast (Nat.card_congr (Equiv.subtypeEquivRight fun t => by simp))
    · have : IsEmpty {t : Composable α β J x.1 v.1 //
          (if x.1 = v.1 ∧ IsFull α β (glue t) then none else some (glue t)) = none} :=
        ⟨fun t => by simpa [hxv] using t.2⟩
      rw [Nat.card_of_isEmpty, Nat.cast_zero]
  | some χ =>
    by_cases hχ : x.1 = v.1 ∧ IsFull α β χ
    · have : IsEmpty {t : Composable α β J x.1 v.1 //
          (if x.1 = v.1 ∧ IsFull α β (glue t) then none else some (glue t)) = some χ} :=
        ⟨fun t => by
          have := t.2
          split_ifs at this with hf
          exact hf ⟨hχ.1, by rw [Option.some.inj this]; exact hχ.2⟩⟩
      rw [Nat.card_of_isEmpty, Nat.cast_zero]
    · have hiff : ∀ t : Composable α β J x.1 v.1,
          (if x.1 = v.1 ∧ IsFull α β (glue t) then none else some (glue t)) = some χ ↔
            glue t = χ := fun t => by
        refine ⟨fun e => ?_, fun e => by rw [e, if_neg hχ]⟩
        split_ifs at e
        exact Option.some.inj e
      rw [Nat.card_congr (Equiv.subtypeEquivRight hiff)]
      by_cases h2 : IsMaslovIndex (range ∘ α) (range ∘ β) χ 2
      · rw [Nat.card_congr (pairsOverEquiv χ)]
        exact h.even _ _ χ h2 hχ
      · have : IsEmpty {t : Composable α β J x.1 v.1 // glue t = χ} := ⟨fun ⟨t, ht⟩ => h2 (ht ▸
          (isMaslovIndex_juxtapose hα hβ hαβ x.1.2 t.1.2 v.1.2 t.2.1.1.2 t.2.2.1.2 2).2 rfl)⟩
        rw [Nat.card_of_isEmpty, Nat.cast_zero]

/-- **At units one the twisted matrix is that of the folded differential.** -/
theorem twistedMatrix_one [CharP R 2] {z : S} (hz : z ∈ offCurves (range ∘ α) (range ∘ β))
    (hzpos : ∀ (x y : Gen α β) (φ : Cls α β x y), (Orbits α β J φ).Nonempty →
      ∀ n, IsClassMultiplicity (range ∘ α) (range ∘ β) z φ n → 0 ≤ n) :
    twistedMatrix α β q J (fun _ => (1 : R)) G =
      (InfinityTriangle.foldedMatrix fun x y : G => DiscLevels.count α β z J x.1 y.1).map
        (ZMod.castHom (dvd_refl 2) R) := by
  classical
  refine Matrix.ext fun y x => ?_
  have := h.finite x.1 x.2 y.1 y.2
  have := Fintype.ofFinite (Disc α β J x.1 y.1)
  choose n hn hu using fun t : Disc α β J x.1 y.1 => existsUnique_mult t.1.1 hz
  have hcount : ∀ k, DiscLevels.count α β z J x.1 y.1 k =
      ((Finset.univ.filter fun t => n t = k).card : ZMod 2) := by
    intro k
    by_cases hk : k < 0
    · rw [DiscLevels.count_of_neg _ _ hk, Finset.filter_eq_empty_iff.2 fun t _ ht =>
        hk.not_ge ((hzpos _ _ _ ⟨_, t.2.2⟩ _ (hn t)).trans_eq ht)]
      simp
    rw [DiscLevels.levelCount_eq_natCard hα hβ hαβ hz (not_lt.1 hk) (Subtype.finite),
      Nat.card_eq_fintype_card, Fintype.card_subtype]
    exact congrArg (fun s : Finset _ => (s.card : ZMod 2)) (Finset.filter_congr fun t _ =>
      ⟨fun ht => (hu t k ht).symm, fun ht => ht ▸ hn t⟩)
  have hsum : ∑ᶠ k, DiscLevels.count α β z J x.1 y.1 k =
      (Fintype.card (Disc α β J x.1 y.1) : ZMod 2) := by
    rw [finsum_eq_sum_of_support_subset _ (s := Finset.univ.image n) fun k hk => ?_]
    · simp only [hcount, ← Nat.cast_sum]
      rw [← Finset.card_eq_sum_card_fiberwise fun t _ =>
        Finset.mem_image_of_mem n (Finset.mem_univ t), Finset.card_univ]
    · by_contra hk'
      refine hk ?_
      rw [hcount, Finset.filter_eq_empty_iff.2 fun t _ ht =>
        hk' (Finset.mem_coe.2 (Finset.mem_image.2 ⟨t, Finset.mem_univ t, ht⟩))]
      simp
  simp only [twistedMatrix, Weighted.discSum, Weighted.discWeight, Matrix.map_apply,
    Matrix.of_apply, weight_one, InfinityTriangle.foldedMatrix, hsum, map_natCast,
    finsum_eq_sum_of_fintype, Finset.sum_const, Finset.card_univ, nsmul_one]

end TwistedInputs

end FloerTheory.TorsionNonvanishing
