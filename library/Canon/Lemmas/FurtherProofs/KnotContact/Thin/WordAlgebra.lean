/-
The algebra of a thin knot that follows a braid word is the knot algebra of the word.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.AnnularClosure
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.BlockSteps
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.DiagonalUnits
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.FlatPassage
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.LetterShape
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.SignChange
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.StepPassage
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.ThinAnnular
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.ThreeKnots
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.TwistMaps
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.WordBlocks
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.WordTwist
import Canon.Lemmas.FurtherProofs.KnotContact.Top.ReversedWords

/-!
# The algebra of thin knots

The thin knots of all braid words have differentials with the same integers.  These respect the half
turns of all the knots, and the unknot has one augmentation.  So the letters are the crossings of Ng
after a change of signs, and the algebra of each thin knot is the knot algebra of its word.

## Main results

* `KnotContact.Thin.isStableTameIsomorphic_differentialGen`
-/

noncomputable section

namespace KnotContact.Thin

open Braid NgDGA Windows

open Multiplicative (toAdd)

variable {n m q : ℕ} {D : StepCounts n} {N : ℤ} {τ : ℕ → Fin (n - 1) × Bool → Twist ℤ (Fin n)}

/-- The algebra of a thin knot is that of the twist of its word, and this twist respects the half
turns. -/
theorem IsThin.isStableTameIsomorphic (hD : D.IsTriangular N) (hτ : ∀ k g, D.IsPassage k g (τ k g))
    (hq : 2 ≤ q) {β : Blocks n} (hβ : 1 < β.length) (hm : m = β.length * q)
    (h0 : β.getD 0 none = none) (h1 : β.getD (β.length - 1) none = none) {R : Type*} [CommRing R]
    [CharZero R] (e : R →+* ℤ) {U μ l : Rˣ} {d : SlicedChord n m → FreeAlgebra R (SlicedChord n m)}
    {X Y ξ η : ZMod (2 * m) → Matrix (Fin n) (Fin n) (FreeAlgebra R (SlicedChord n m))}
    (h : IsThin D q β U μ l d X Y ξ η) :
    (Twist.baseChange R (β.twist τ q)).IsValid (D.weight (U : R) μ) ∧
      IsStableTameIsomorphic SlicedChord.degree d Gen.deg
        ((Twist.baseChange R (β.twist τ q) * scaleTwist (firstScale l)).dGen
          (D.weight (U : R) μ)) := by
  have hβ' : β ≠ [] := fun e => by simp [e] at hβ
  have hm3 : 3 < m := by nlinarith
  obtain ⟨d', ξ', η', hd', hdd'⟩ := h.exists_isAnnular hD hτ hq hβ' hm h0
  have hc := Blocks.isConstantHalf_passage (R := R) τ hq hβ hm h0 h1 l
  have hs := Blocks.steps_passage (R := R) τ hq hβ' hm h0 l
  have hX := h.turn_X.trans (D.mH_weight (U : R) μ).symm
  have hY := h.turn_Y.trans (D.mA_weight (U : R) μ).symm
  have hv := hd'.isValid hc hm3 hX hY
  have hi := hd'.isStableTameIsomorphic e hm3 hc hv (by rwa [opposite, zero_add]) hY
  rw [hs] at hv hi
  refine ⟨?_, isStableTameIsomorphic_trans hdd'.stableEquiv.isStableTameIsomorphic hi⟩
  have := hv.mul (scaleTwist_isValid _ (firstScale l)⁻¹)
  rw [mul_assoc, scaleTwist_mul, mul_inv_cancel] at this
  have h1 : scaleTwist (1 : Fin n → Rˣ) = 1 := by
    refine Twist.ext ?_ ?_ ?_
    · ext p
      simp [scaleTwist]
    all_goals
      ext i j
      by_cases h : i = j <;> simp [scaleTwist, h]
  rwa [h1, mul_one] at this

/-- The algebra of a valid twist is semifree. -/
private theorem isSemifree_dGen {R : Type*} [CommRing R] {t : Twist R (Fin n)}
    {w : Weight R (Fin n)} (ht : t.IsValid w) : IsSemifree Gen.deg (t.dGen w) where
  mem_homog := t.dGen_mem_homog
  eq_zero x hx := by cases x <;> simp_all [Twist.dGen, Gen.deg]
  signedDer_eq_zero x := by simpa [Twist.diff] using t.diff_diff ht (FreeAlgebra.ι R x)

/-- The cords between the two strands of a letter are kept up to sign. -/
private theorem StepCounts.IsPassage.exists_smul (hD : D.IsTriangular N) {k : ℕ}
    {g : Fin (n - 1) × Bool} {t : Twist ℤ (Fin n)} (ht : D.IsPassage k g t) {p : OffDiag (Fin n)}
    (hp : p = outward g ∨ p = inward g) :
    ∃ s : ℤˣ, t.φ (FreeAlgebra.ι ℤ p) = (s : ℤ) • FreeAlgebra.ι ℤ p := by
  obtain ⟨x, y, hxy⟩ : ∃ x y : ℤˣ, D.short k g p =
      (x : ℤ) • FreeAlgebra.ι ℤ (p, false) + (y : ℤ) • FreeAlgebra.ι ℤ (p, true) := by
    rcases hp with rfl | rfl
    · obtain ⟨x, y, h, -⟩ := hD.finish k g
      exact ⟨x, y, h⟩
    · obtain ⟨x, y, h, -⟩ := hD.start k g
      exact ⟨x, y, h⟩
  have h1 := ht.short p
  rw [hxy] at h1
  refine ⟨-(x * y), ?_⟩
  have h2 : (x : ℤ) • t.φ (FreeAlgebra.ι ℤ p) = -((y : ℤ) • FreeAlgebra.ι ℤ p) :=
    eq_neg_of_add_eq_zero_left (by simpa using h1)
  have h3 := congrArg ((x : ℤ) • ·) h2
  simp only [smul_smul, smul_neg, ← Units.val_mul, Int.units_mul_self, Units.val_one,
    one_smul] at h3
  rw [h3, Units.val_neg, neg_smul]

/-! ### The unit of a word -/

/-- The unit of the cut of a thin knot along a word. -/
abbrev wordUnit {R : Type*} [CommRing R] (n : ℕ) (lam μ U : Rˣ)
    (w : List (Fin (n - 1) × Bool)) : Rˣ :=
  longitudeUnit lam μ U 1 n (toAdd (BraidGroup.exponentSum n (BraidGroup.mk n (FreeGroup.mk w))))

private theorem map_wordUnit {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) {lam μ U : Rˣ}
    {P μ' U' : Sˣ} {w : List (Fin (n - 1) × Bool)}
    (hf : f lam = (P * (wordUnit n 1 μ' U' w)⁻¹ : Sˣ)) (hμ : f μ = μ') (hU : f U = U') :
    f (wordUnit n lam μ U w) = P := by
  have h1 : Units.map (f : R →* S) lam = P * (wordUnit n 1 μ' U' w)⁻¹ := Units.ext hf
  have h2 : Units.map (f : R →* S) μ = μ' := Units.ext hμ
  have h3 : Units.map (f : R →* S) U = U' := Units.ext hU
  refine congrArg Units.val (?_ : Units.map (f : R →* S) (wordUnit n lam μ U w) = P)
  simp only [wordUnit, longitudeUnit, map_mul, map_zpow, map_inv, map_one, h1, h2, h3]
  group

/-- Reading a word backwards gives a knot again. -/
private theorem isKnotWord_reverse {w : List (Fin (n - 1) × Bool)} (hk : IsKnotWord n w) :
    IsKnotWord n w.reverse := by
  refine ⟨hk.1, fun i j => ?_⟩
  rw [← BraidGroup.reverse_mk, BraidGroup.toPerm_reverse, Equiv.Perm.sameCycle_inv]
  exact hk.2 i j

/-- The product of the units on the strands, if their number is even. -/
private theorem prod_wordUnit {R : Type*} [CommRing R] (lam μ U : Rˣ) (hn : Even n)
    {w : List (Fin (n - 1) × Bool)} (hk : IsKnotWord n w) :
    ∏ i, (firstScale (wordUnit n lam μ U w) * -1 : Fin n → Rˣ) i = longitudeUnit (-lam) (-μ) U 1 n
      (toAdd (BraidGroup.exponentSum n (BraidGroup.mk n (FreeGroup.mk w.reverse)))) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one.2 hk.1
  have h1 : toAdd (BraidGroup.exponentSum (m + 1)
      (BraidGroup.mk (m + 1) (FreeGroup.mk w.reverse))) =
      toAdd (BraidGroup.exponentSum (m + 1) (BraidGroup.mk (m + 1) (FreeGroup.mk w))) := by
    rw [BraidGroup.toAdd_exponentSum_mk, BraidGroup.toAdd_exponentSum_mk, List.countP_reverse,
      List.countP_reverse]
  have h2 := even_exponentSum_sub _ hk.2
  have h3 : Odd (toAdd (BraidGroup.exponentSum (m + 1)
      (BraidGroup.mk (m + 1) (FreeGroup.mk w)))) := by
    obtain ⟨a, ha⟩ := h2
    obtain ⟨b, hb⟩ := hn
    refine ⟨a + b - 1, ?_⟩
    push_cast at ha
    omega
  simp only [Pi.mul_apply, Pi.neg_apply, Pi.one_apply]
  rw [Finset.prod_mul_distrib, prod_firstScale, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, hn.neg_one_pow, mul_one, h1, longitudeUnit, wordUnit, longitudeUnit,
    h3.neg_zpow, neg_mul_neg]

/-! ### The letters are crossings -/

/-- **The letters of thin knots are crossings** after a change of the signs of the cords, which
makes the half turns those of Ng up to one sign. -/
private theorem exists_signTwist_blockTwist {R : Type} [CommRing R] {lam μ U : Rˣ}
    (hR : ∀ (S : Type) [CommRing S] (a b c : Sˣ), ∃ f : R →+* S, f lam = a ∧ f μ = b ∧ f U = c)
    (hn : Even n) (hn0 : 0 < n) {K M : ℕ} (hM : 3 * n + 2 * K ≤ M) (hD : D.IsTriangular N)
    (hτ : ∀ k g, D.IsPassage k g (τ k g))
    (hT : ∀ β : Blocks n, β.length = M → (∀ k, k < K ∨ M ≤ k + K → β.getD k none = none) →
      (∀ i j, (β.slot M).SameCycle i j) →
      (Twist.baseChange R (β.twist τ q)).IsValid (D.weight (U : R) μ))
    {Z : Type*} {degZ : Z → ℕ} {dZ : Z → FreeAlgebra R Z} (hZ : IsSemifree degZ dZ)
    (hZ0 : ∀ z, degZ z ≠ 0)
    (hun : IsStableTameIsomorphic Gen.deg ((Twist.baseChange R ((Blocks.ofWord (K + n) M
      (unknotWord n)).twist τ q) * scaleTwist (firstScale
        (wordUnit n lam μ U (unknotWord n)))).dGen (D.weight (U : R) μ)) degZ dZ) :
    ∃ (s : OffDiag (Fin n) → ℤˣ) (ε : ℤˣ),
      (∀ b, (D.turn b).mA.map (signTwist ℤ s).φ = (ε : ℤ) • (braidWeight (1 : ℤ) 0 0 1 n).mA ∧
        (D.turn b).mH.map (signTwist ℤ s).φ = (ε : ℤ) • (braidWeight (1 : ℤ) 0 0 1 n).mH) ∧
      ∀ j, K + n ≤ j → j + n + K < M → ∀ g,
        signTwist ℤ s * blockTwist τ q j g * signTwist ℤ s = swapTwist ℤ (outer_ne_inner g) := by
  have hn2 : 2 ≤ n := by
    obtain ⟨k, rfl⟩ := hn
    omega
  have hU : ∀ a b : ℤ, (a * U + b * μ : R) = 0 → a = 0 ∧ b = 0 := fun a b hab => by
    obtain ⟨f, -, h1, h2⟩ := hR ℤ 1 1 1
    obtain ⟨f', -, h3, h4⟩ := hR ℤ 1 1 (-1)
    have h5 := congrArg f hab
    have h6 := congrArg f' hab
    simp only [map_add, map_mul, map_intCast, map_zero, h1, h2, h3, h4] at h5 h6
    push_cast at h5 h6
    omega
  have hμ : ∀ a b : ℤ, (a + b * μ : R) = 0 → a = 0 ∧ b = 0 := fun a b hab => by
    obtain ⟨f, -, h1, -⟩ := hR ℤ 1 1 1
    obtain ⟨f', -, h3, -⟩ := hR ℤ 1 (-1) 1
    have h5 := congrArg f hab
    have h6 := congrArg f' hab
    simp only [map_add, map_mul, map_intCast, map_zero, h1, h3] at h5 h6
    push_cast at h5 h6
    omega
  have hG : ∀ j, K + n ≤ j → j + n + K < M → ∀ g b, (blockTwist τ q j g).IsValid (D.turn b) :=
    fun j hj hj' g b => isValid_blockTwist hn (fun k g => (hτ k g).isUnit) (fun β hβ h0 hβk =>
      StepCounts.isValid_turn hU hμ (D.mH_weight (U : R) μ).symm (D.mA_weight (U : R) μ).symm
        (hT β hβ h0 hβk) b) (by omega) hj' g
  have hs := fun j g => shape_blockTwist hτ (fun k g => (hτ k g).exists_sign hD)
    (fun k g p hp => (hτ k g).exists_smul hD hp) q j g
  have hu := hT (Blocks.ofWord (K + n) M (unknotWord n)) (Blocks.length_ofWord (by simp; omega))
    (fun k hk => Blocks.getD_ofWord (by simp; omega)) (by
      rw [Blocks.slot_ofWord (by simp; omega)]
      exact sameCycle_unknotWord n)
  have hG₀ : (Blocks.ofWord (K + n) M (unknotWord n)).twist τ q =
      (List.ofFn fun k : Fin (n - 1) => blockTwist τ q (k + (K + n)) (k, true)).reverse.prod := by
    rw [Blocks.twist_ofWord]
    congr 2
    exact List.ext_getElem (by simp) fun i h1 h2 => by simp [unknotWord]
  rw [hG₀] at hu hun
  obtain ⟨s, ε, hsε, hcross⟩ := exists_signTwist hn2 hD.turn_α hD.turn_β hD.turn_δ
    hD.turn_γ (G := fun (j : {j : ℕ // K + n ≤ j ∧ j + n + K < M}) g => blockTwist τ q j g)
    (fun j g => (hs j g).1) (fun j g => (hs j g).2.1) (fun j g => (hs j g).2.2)
    (fun j g b => hG j j.2.1 j.2.2 g b) (fun k => ⟨k + (K + n), by omega, by omega⟩) (by
      intro S _ P U' μ'
      obtain ⟨f, hf, hf1, hf2⟩ := hR S (P * (wordUnit n 1 μ' U' (unknotWord n))⁻¹) μ' U'
      let _ : Algebra R S := f.toAlgebra
      have hfl : algebraMap R S (wordUnit n lam μ U (unknotWord n)) = P :=
        map_wordUnit f hf hf1 hf2
      refine ⟨firstScale P, ?_, fun g g' hg hg' => ?_⟩
      · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one.2 hn0
        exact prod_firstScale P
      · have h1 := isAugmentation_augment (R := R) hf2 hf1 hfl hg
        have h2 := isAugmentation_augment (R := R) hf2 hf1 hfl hg'
        have h3 := h1.eq h2 (isSemifree_dGen (hu.mul (scaleTwist_isValid _ _))) hZ hun hZ0
        refine FreeAlgebra.hom_ext (funext fun p => ?_)
        simpa [augment] using AlgHom.congr_fun h3 (FreeAlgebra.ι R (Gen.a p)))
  exact ⟨s, ε, hsε, fun j hj hj' g => hcross ⟨j, hj, hj'⟩ g⟩

/-- The algebra of the twist of a word whose letters are crossings. -/
private theorem isStableTameIsomorphic_word {R : Type*} [CommRing R] (lam μ U : Rˣ) (hn : Even n)
    {k M : ℕ} {s : OffDiag (Fin n) → ℤˣ} {ε : ℤˣ}
    (h : ∀ b, (D.turn b).mA.map (signTwist ℤ s).φ = (ε : ℤ) • (braidWeight (1 : ℤ) 0 0 1 n).mA ∧
      (D.turn b).mH.map (signTwist ℤ s).φ = (ε : ℤ) • (braidWeight (1 : ℤ) 0 0 1 n).mH)
    {w : List (Fin (n - 1) × Bool)} (h' : ∀ j < w.length, ∀ g,
      signTwist ℤ s * blockTwist τ q (j + k) g * signTwist ℤ s = swapTwist ℤ (outer_ne_inner g))
    (hk : IsKnotWord n w) :
    IsStableTameIsomorphic Gen.deg
      ((Twist.baseChange R ((Blocks.ofWord k M w).twist τ q) * scaleTwist (firstScale
        (wordUnit n lam μ U w))).dGen (D.weight (U : R) μ)) Generator.degree
      (differentialGen n (-lam) (-μ) U 1 w.reverse) := by
  have hA : (D.weight (U : R) μ).mA.map (signTwist R s).φ =
      (ε : ℤ) • (braidWeight (1 : R) μ U μ n).mA :=
    (StepCounts.halfTurn_signTwist (h false).1 (h false).2 1 (μ : R)).trans rfl
  have hH : (D.weight (U : R) μ).mH.map (signTwist R s).φ =
      -((ε : ℤ) • (braidWeight (1 : R) μ U μ n).mH) := by
    have h1 := StepCounts.halfTurn_signTwist (h true).1 (h true).2 (U : R) μ
    rw [← D.mH_weight, Matrix.map_neg _ (map_neg _)] at h1
    exact (neg_eq_iff_eq_neg.1 h1).trans rfl
  have h1 := chainEquiv_dGen_signTwist s ε hA hH
    (Twist.baseChange R ((Blocks.ofWord k M w).twist τ q) *
      scaleTwist (firstScale (wordUnit n lam μ U w)))
  have h2 : signTwist R s * (Twist.baseChange R ((Blocks.ofWord k M w).twist τ q) *
      scaleTwist (firstScale (wordUnit n lam μ U w))) * signTwist R s * scaleTwist (-1) =
      (braidTwist R n (BraidGroup.mk n (FreeGroup.mk w.reverse)) : Twist R (Fin n)) *
        scaleTwist (firstScale (wordUnit n lam μ U w) * -1) := by
    rw [← baseChange_braidTwist, ← signTwist_mul_prod s w _ h', ← Blocks.twist_ofWord, map_mul,
      map_mul, baseChange_signTwist, ← scaleTwist_mul]
    simp only [mul_assoc]
    rw [← mul_assoc (scaleTwist _) (signTwist R s), scaleTwist_mul_signTwist, mul_assoc]
  rw [h2] at h1
  refine isStableTameIsomorphic_trans h1.stableEquiv.isStableTameIsomorphic ?_
  have h3 := isStableTameIsomorphic_braidGen (-lam) (-μ) U 1 (isKnotWord_reverse hk)
    (prod_wordUnit lam μ U hn hk)
  simpa [braidGen] using h3

/-- **The algebra of thin knots.**  The thin knots on an even number of strands have differentials
with the same integers, for all blocks of which the first `K` and the last `K` are empty.  If the
algebra of an unknot is that of one without generators of degree zero, then the algebra of a word is
its knot algebra, read backwards. -/
theorem isStableTameIsomorphic_differentialGen {R : Type} [CommRing R] [CharZero R] (e : R →+* ℤ)
    {lam μ U : Rˣ}
    (hR : ∀ (S : Type) [CommRing S] (a b c : Sˣ), ∃ f : R →+* S, f lam = a ∧ f μ = b ∧ f U = c)
    (hn : Even n) (hn0 : 0 < n) (hq : 2 ≤ q) {K M : ℕ} (hK : 0 < K) (hM : 3 * n + 2 * K ≤ M)
    (hD : D.IsTriangular N)
    {d : Blocks n → SlicedChord n (M * q) → FreeAlgebra R (SlicedChord n (M * q))}
    (h : ∀ β : Blocks n, β.length = M → (∀ k, k < K ∨ M ≤ k + K → β.getD k none = none) →
      (∀ i j, (β.slot M).SameCycle i j) →
      ∃ X Y ξ η, IsThin D q β U μ (wordUnit n lam μ U β.reduceOption) (d β) X Y ξ η)
    {Z : Type*} {degZ : Z → ℕ} {dZ : Z → FreeAlgebra R Z} (hZ : IsSemifree degZ dZ)
    (hZ0 : ∀ z, degZ z ≠ 0)
    (hun : IsStableTameIsomorphic SlicedChord.degree
      (d (Blocks.ofWord (K + n) M (unknotWord n))) degZ dZ)
    {w : List (Fin (n - 1) × Bool)} (hw : w.length + 2 * n + 2 * K ≤ M) (hk : IsKnotWord n w) :
    IsStableTameIsomorphic SlicedChord.degree (d (Blocks.ofWord (K + n) M w)) Generator.degree
      (differentialGen n (-lam) (-μ) U 1 w.reverse) := by
  choose τ hτ using hD.exists_isPassage
  have hT : ∀ β : Blocks n, β.length = M → (∀ k, k < K ∨ M ≤ k + K → β.getD k none = none) →
      (∀ i j, (β.slot M).SameCycle i j) →
      (Twist.baseChange R (β.twist τ q)).IsValid (D.weight (U : R) μ) ∧
        IsStableTameIsomorphic SlicedChord.degree (d β) Gen.deg
          ((Twist.baseChange R (β.twist τ q) * scaleTwist (firstScale
            (wordUnit n lam μ U β.reduceOption))).dGen (D.weight (U : R) μ)) := by
    intro β hβ h0 hβk
    obtain ⟨X, Y, ξ, η, hd⟩ := h β hβ h0 hβk
    exact hd.isStableTameIsomorphic hD hτ hq (by omega) (by rw [hβ]) (h0 _ (by omega))
      (h0 _ (by omega)) e
  have hW : ∀ w : List (Fin (n - 1) × Bool), w.length + n + 2 * K ≤ M →
      (∀ i j, (strandPerm w).SameCycle i j) →
      IsStableTameIsomorphic SlicedChord.degree (d (Blocks.ofWord (K + n) M w)) Gen.deg
        ((Twist.baseChange R ((Blocks.ofWord (K + n) M w).twist τ q) * scaleTwist (firstScale
          (wordUnit n lam μ U w))).dGen (D.weight (U : R) μ)) := by
    intro w hw hk
    have := (hT (Blocks.ofWord (K + n) M w) (Blocks.length_ofWord (by omega))
      (fun k hk => Blocks.getD_ofWord (by omega)) (by rwa [Blocks.slot_ofWord (by omega)])).2
    rwa [Blocks.reduceOption_ofWord] at this
  obtain ⟨s, ε, hsε, hcross⟩ := exists_signTwist_blockTwist hR hn hn0 hM hD hτ
    (fun β hβ h0 hβk => (hT β hβ h0 hβk).1) hZ hZ0 (isStableTameIsomorphic_trans
      (isStableTameIsomorphic_symm (hW _ (by simp; omega) (sameCycle_unknotWord n))) hun)
  refine isStableTameIsomorphic_trans (hW w (by omega) fun i j => by
    rw [strandPerm_eq_toPerm_inv, Equiv.Perm.sameCycle_inv]
    exact hk.2 i j) (isStableTameIsomorphic_word lam μ U hn hsε
      (fun j hj => hcross _ (by omega) (by omega)) hk)

end KnotContact.Thin
