/-
A change of the short chords of a thin knot inside the blocks of its braid word.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.OtherLongChords
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.Passage

/-!
# Other short chords inside the blocks

Inside a block, a short chord at a wide slice bounds its neighbours and products of shorter ones.
These products can be removed: the chord and words in shorter ones together bound the chord before
the step minus its value under the passage.  The chain equivalence class of the differential stays
as it is.

## Main definitions

* `KnotContact.Thin.StepCounts.straight D τ`: the counts after the change.

## Main results

* `KnotContact.Thin.IsThin.exists_straight`: they are the counts of a chain equivalent differential.
-/

noncomputable section

namespace KnotContact.Thin

open NgDGA Windows

/-- The counts for other short chords: each one bounds its neighbour minus its value under the
passage. -/
def StepCounts.straight {n : ℕ} (D : StepCounts n)
    (τ : ℕ → Fin (n - 1) × Bool → Twist ℤ (Fin n)) : StepCounts n :=
  { D with
    short := fun k g p => FreeAlgebra.ι ℤ (p, false) -
      FreeAlgebra.lift ℤ (fun p => FreeAlgebra.ι ℤ (p, true)) ((τ k g).φ (FreeAlgebra.ι ℤ p)) }

section Triangular

variable {R : Type*} [CommRing R] {W ι : Type*} {deg : W → ℕ} {d : W → FreeAlgebra R W}
  {a : ι × Bool → W} {b : ι → W} {rank : ι → ℕ}

/-- The words in the chords `a`, and in the chords `b` of a rank less than `r`. -/
private def words (R : Type*) [CommRing R] (a : ι × Bool → W) (b : ι → W) (rank : ι → ℕ) (r : ℕ) :
    Subalgebra R (FreeAlgebra R W) :=
  Algebra.adjoin R (FreeAlgebra.ι R '' (Set.range a ∪ b '' {q | rank q < r}))

private theorem words_mono {r r' : ℕ} (h : r ≤ r') : words R a b rank r ≤ words R a b rank r' :=
  Algebra.adjoin_mono (Set.image_mono (Set.union_subset_union_right _
    (Set.image_mono fun _ hq => lt_of_lt_of_le hq h)))

private theorem ι_mem_words (c : ι × Bool) {r : ℕ} : FreeAlgebra.ι R (a c) ∈ words R a b rank r :=
  Algebra.subset_adjoin (Set.mem_image_of_mem _ (.inl ⟨c, rfl⟩))

private theorem ι_mem_words_of_lt {q : ι} {r : ℕ} (h : rank q < r) :
    FreeAlgebra.ι R (b q) ∈ words R a b rank r :=
  Algebra.subset_adjoin (Set.mem_image_of_mem _ (.inr ⟨q, h, rfl⟩))

private theorem lift_mem {κ : Type*} {A : Subalgebra R (FreeAlgebra R W)}
    {v : κ → FreeAlgebra R W} (hv : ∀ c, v c ∈ A) (z : FreeAlgebra ℤ κ) :
    FreeAlgebra.lift ℤ v z ∈ A := by
  induction z using FreeAlgebra.induction with
  | grade0 k => simp
  | grade1 c => simpa using hv c
  | mul x y hx hy => simpa using mul_mem hx hy
  | add x y hx hy => simpa using add_mem hx hy

private theorem mem_homog_zero (ha : ∀ c, deg (a c) = 0) {z : FreeAlgebra R W}
    (hz : z ∈ words R a b rank 0) : z ∈ homog R deg 0 := by
  induction hz using Algebra.adjoin_induction with
  | mem z hz =>
    obtain ⟨_, ⟨c, rfl⟩ | ⟨q, hq, rfl⟩, rfl⟩ := hz
    · simpa [ha c] using ι_mem_homog deg (a c)
    · exact absurd hq (Nat.not_lt_zero _)
  | algebraMap r => exact algebraMap_mem_homog r
  | add x y _ _ hx hy => exact add_mem hx hy
  | mul x y _ _ hx hy => simpa using mul_mem_homog hx hy

variable (hd : ∀ x, deg x = 0 → d x = 0) (ha : ∀ c, deg (a c) = 0) {v : ι × Bool → FreeAlgebra R W}
  (hv : ∀ c, v c ∈ words R a b rank 0)

include hd ha hv

/-- The difference of two values of a word in the chords `a` is a boundary if this is so for its
letters. -/
private theorem exists_signedDer_eq_sub {r : ℕ}
    (h : ∀ c : ι × Bool, rank c.1 < r → ∃ e ∈ words R a b rank r, e ∈ homog R deg 1 ∧
      signedDer deg d e = FreeAlgebra.ι R (a c) - v c)
    {z : FreeAlgebra ℤ (ι × Bool)} (hz : z ∈ below ℤ (fun c : ι × Bool => rank c.1) r) :
    ∃ e ∈ words R a b rank r, e ∈ homog R deg 1 ∧
      signedDer deg d e = FreeAlgebra.lift ℤ (FreeAlgebra.ι R ∘ a) z - FreeAlgebra.lift ℤ v z := by
  have h1 (z) : FreeAlgebra.lift ℤ (FreeAlgebra.ι R ∘ a) z ∈ words R a b rank 0 :=
    lift_mem (fun c => ι_mem_words c) z
  have h2 (z) : FreeAlgebra.lift ℤ v z ∈ words R a b rank 0 := lift_mem hv z
  induction hz using Algebra.adjoin_induction with
  | mem z hz =>
    obtain ⟨c, hc, rfl⟩ := hz
    simpa using h c hc
  | algebraMap k => exact ⟨0, zero_mem _, zero_mem _, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨e, he, he', hx⟩ := hx
    obtain ⟨f, hf, hf', hy⟩ := hy
    exact ⟨e + f, add_mem he hf, add_mem he' hf', by rw [map_add, hx, hy, map_add, map_add]; abel⟩
  | mul x y _ _ hx hy =>
    obtain ⟨e, he, he', hx⟩ := hx
    obtain ⟨f, hf, hf', hy⟩ := hy
    have h3 := mem_homog_zero ha (h1 y)
    have h4 := mem_homog_zero ha (h2 x)
    refine ⟨e * FreeAlgebra.lift ℤ (FreeAlgebra.ι R ∘ a) y + FreeAlgebra.lift ℤ v x * f,
      add_mem (mul_mem he (words_mono r.zero_le (h1 y))) (mul_mem (words_mono r.zero_le (h2 x)) hf),
      add_mem (by simpa only [add_zero] using mul_mem_homog he' h3)
        (by simpa only [zero_add] using mul_mem_homog h4 hf'), ?_⟩
    rw [map_add, signedDer_mul_of_mem he', signedDer_mul_of_mem h4,
      signedDer_eq_zero_of_mem_homog_zero hd h3, signedDer_eq_zero_of_mem_homog_zero hd h4, hx, hy,
      map_mul, map_mul]
    simp only [mul_zero, smul_zero, zero_add, pow_zero, one_smul, zero_mul, add_zero, sub_mul,
      mul_sub]
    abel

/-- **Straight chords.**  If the boundaries of the chords `b` are triangular and vanish for the
values `v`, then each of these chords, with a sign and words in the ones of smaller rank, bounds its
neighbour minus the value of the latter. -/
private theorem exists_straight_chord {s : ι → FreeAlgebra ℤ (ι × Bool)} {x y : ι → ℤˣ}
    (hs : ∀ p, s p - ((x p : ℤ) • FreeAlgebra.ι ℤ (p, false) +
      (y p : ℤ) • FreeAlgebra.ι ℤ (p, true)) ∈ below ℤ (fun c : ι × Bool => rank c.1) (rank p))
    (hb : ∀ p, deg (b p) = 1) (hdb : ∀ p, d (b p) = FreeAlgebra.lift ℤ (FreeAlgebra.ι R ∘ a) (s p))
    (hvs : ∀ p, FreeAlgebra.lift ℤ v (s p) = 0)
    (hv' : ∀ p, v (p, true) = FreeAlgebra.ι R (a (p, true))) (p : ι) :
    ∃ z ∈ words R a b rank (rank p), z ∈ homog R deg 1 ∧
      signedDer deg d ((x p : ℤ) • FreeAlgebra.ι R (b p) + z) =
        FreeAlgebra.ι R (a (p, false)) - v (p, false) := by
  induction hr : rank p using Nat.strong_induction_on generalizing p with
  | _ r ih =>
    subst hr
    obtain ⟨e, he, he', h⟩ := exists_signedDer_eq_sub hd ha hv (r := rank p) (fun c hc => by
      obtain ⟨q, _ | _⟩ := c
      · obtain ⟨z, hz, hz', h⟩ := ih _ hc q rfl
        refine ⟨_, add_mem (zsmul_mem (ι_mem_words_of_lt hc) _) (words_mono hc.le hz),
          add_mem (zsmul_mem ?_ _) hz', h⟩
        simpa [hb q] using ι_mem_homog deg (b q)
      · exact ⟨0, zero_mem _, zero_mem _, by simp [hv']⟩) (hs p)
    refine ⟨-((x p : ℤ) • e), neg_mem (zsmul_mem he _), neg_mem (zsmul_mem he' _), ?_⟩
    have h1 := h
    simp only [map_sub, map_add, map_zsmul, FreeAlgebra.lift_ι_apply, hvs, hv', ← hdb,
      Function.comp_apply] at h1
    have h2 : (x p : ℤ) • (x p : ℤ) • (FreeAlgebra.ι R (a (p, false)) - v (p, false)) =
        FreeAlgebra.ι R (a (p, false)) - v (p, false) := by
      rw [smul_smul, Int.units_coe_mul_self, one_smul]
    rw [map_add, map_neg, map_zsmul, map_zsmul, signedDer_ι, ← sub_eq_add_neg, ← smul_sub, h1, ← h2]
    congr 1
    rw [smul_sub]
    abel

end Triangular

variable {n m q : ℕ} {β : Blocks n} {D : StepCounts n} {N : ℤ} {R : Type*} [CommRing R]
  {τ : ℕ → Fin (n - 1) × Bool → Twist ℤ (Fin n)}

/-- The words of a step lie in its arc. -/
private theorem words_le_arc (s : ZMod (2 * m)) (rank : OffDiag (Fin n) → ℕ) (r : ℕ) :
    words R (β.short q s) (SlicedChord.b s) rank r ≤ arc R s 1 := by
  refine Algebra.adjoin_le ?_
  rintro _ ⟨_, ⟨⟨p, _ | _⟩, rfl⟩ | ⟨p, -, rfl⟩, rfl⟩
  · exact Algebra.subset_adjoin (.inl ⟨0, zero_le_one, p, by simp [Blocks.short]⟩)
  · exact Algebra.subset_adjoin (.inl ⟨1, le_rfl, _, by rw [Nat.cast_one]; rfl⟩)
  · exact Algebra.subset_adjoin (.inr ⟨0, zero_lt_one, p, by simp⟩)

/-- The new short chords at the wide slice of a step. -/
private theorem exists_newChord (hD : D.IsTriangular N) (hτ : ∀ k g, D.IsPassage k g (τ k g))
    {d : SlicedChord n m → FreeAlgebra R (SlicedChord n m)}
    (hd : IsSemifree SlicedChord.degree d)
    (hb : ∀ s p g, β.letter q s = some g →
      d (.b s p) = FreeAlgebra.lift ℤ (FreeAlgebra.ι R ∘ β.short q s) (D.short s.val g p))
    (s : ZMod (2 * m)) : ∃ (rank : OffDiag (Fin n) → ℕ) (x : OffDiag (Fin n) → ℤˣ)
      (z : OffDiag (Fin n) → FreeAlgebra R (SlicedChord n m)), ∀ p,
        z p ∈ words R (β.short q s) (SlicedChord.b s) rank (rank p) ∧
        z p ∈ homog R SlicedChord.degree 1 ∧
        signedDer SlicedChord.degree d ((x p : ℤ) • FreeAlgebra.ι R (.b s p) + z p) =
          (β.letter q s).elim (d (.b s p)) fun g => FreeAlgebra.lift ℤ
            (FreeAlgebra.ι R ∘ β.short q s) ((D.straight τ).short s.val g p) := by
  rcases hs : β.letter q s with _ | g
  · exact ⟨0, 1, 0, fun p => ⟨zero_mem _, zero_mem _, by simp⟩⟩
  obtain ⟨rank, h⟩ := hD.short s.val g
  choose x y h using h
  let T := FreeAlgebra.lift ℤ fun p => FreeAlgebra.ι R (β.short q s (p, true))
  let v (c : OffDiag (Fin n) × Bool) : FreeAlgebra R (SlicedChord n m) :=
    T (if c.2 then FreeAlgebra.ι ℤ c.1 else (τ s.val g).φ (FreeAlgebra.ι ℤ c.1))
  have hv (z) : FreeAlgebra.lift ℤ v z = T (FreeAlgebra.lift ℤ (fun c => if c.2 then
      FreeAlgebra.ι ℤ c.1 else (τ s.val g).φ (FreeAlgebra.ι ℤ c.1)) z) := by
    have h1 : FreeAlgebra.lift ℤ v = T.comp (FreeAlgebra.lift ℤ fun c => if c.2 then
        FreeAlgebra.ι ℤ c.1 else (τ s.val g).φ (FreeAlgebra.ι ℤ c.1)) := by
      ext c
      simp [v]
    rw [h1]
    rfl
  have key := exists_straight_chord (a := β.short q s) (b := SlicedChord.b s) (rank := rank)
    (v := v) (s := D.short s.val g) (x := x) (y := y) hd.eq_zero (by rintro ⟨p, _ | _⟩ <;> rfl)
    (fun c => lift_mem (fun p => ι_mem_words (p, true)) _) (fun p => ?_) (fun p => rfl)
    (fun p => hb s p g hs) (fun p => by rw [hv, (hτ s.val g).short, map_zero])
    fun p => by simp [v, T]
  · choose z hz hz' hxz using key
    refine ⟨rank, x, z, fun p => ⟨hz p, hz' p, (hxz p).trans ?_⟩⟩
    have h2 : (FreeAlgebra.lift ℤ (FreeAlgebra.ι R ∘ β.short q s)).comp
        (FreeAlgebra.lift ℤ fun p => FreeAlgebra.ι ℤ (p, true)) = T := by
      ext p
      simp [T]
    have h3 := DFunLike.congr_fun h2 ((τ s.val g).φ (FreeAlgebra.ι ℤ p))
    rw [AlgHom.comp_apply] at h3
    simp [StepCounts.straight, v, h3]
  · refine (Submodule.span_le (p := Subalgebra.toSubmodule (below ℤ _ _))).2 ?_ (h p)
    rintro _ ⟨w, -, hw, rfl⟩
    refine Subalgebra.list_prod_mem _ fun z hz => ?_
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hz
    exact ι_mem_below (hw c hc)

/-- A map that fixes the short chords at narrow slices fixes all words of degree zero. -/
private theorem map_eq_of_mem_homog
    {φ : FreeAlgebra R (SlicedChord n m) →ₐ[R] FreeAlgebra R (SlicedChord n m)}
    (hφ : ∀ s p, φ (FreeAlgebra.ι R (.a s p)) = FreeAlgebra.ι R (.a s p))
    {p : FreeAlgebra R (SlicedChord n m)} (hp : p ∈ homog R SlicedChord.degree 0) : φ p = p := by
  induction hp using Submodule.span_induction with
  | mem p hp =>
    obtain ⟨w, hw, rfl⟩ := hp
    rw [map_list_prod, List.map_map]
    refine congrArg List.prod (List.map_congr_left fun c hc => ?_)
    have h1 := List.sum_eq_zero_iff.1 hw _ (List.mem_map_of_mem hc)
    rcases c with ⟨s, p⟩ | ⟨s, p⟩ | ⟨s, i, j⟩ | ⟨s, i, j⟩
    · exact hφ s p
    all_goals simp [SlicedChord.degree] at h1
  | zero => exact map_zero φ
  | add p q _ _ hp hq => rw [map_add, hp, hq]
  | smul r p _ hp => rw [map_smul, hp]

/-- **Other short chords inside the blocks.**  They make the boundaries of the short chords at wide
slices straight, and change no other counts. -/
theorem IsThin.exists_straight [NeZero m] (hD : D.IsTriangular N)
    (hτ : ∀ k g, D.IsPassage k g (τ k g)) {U μ l : Rˣ}
    {d : SlicedChord n m → FreeAlgebra R (SlicedChord n m)}
    {X Y ξ η : ZMod (2 * m) → Matrix (Fin n) (Fin n) (FreeAlgebra R (SlicedChord n m))}
    (h : IsThin D q β U μ l d X Y ξ η) :
    ∃ d' ξ' η', IsThin (D.straight τ) q β U μ l d' X Y ξ' η' ∧
      ChainEquiv SlicedChord.degree d SlicedChord.degree d' := by
  choose rank x z hz hz' hxz using exists_newChord hD hτ h.isSemifree h.b
  let F : FreeAlgebra R (SlicedChord n m) →ₐ[R] FreeAlgebra R (SlicedChord n m) :=
    FreeAlgebra.lift R fun
      | .b s p => (x s p : ℤ) • FreeAlgebra.ι R (.b s p) + z s p
      | c => FreeAlgebra.ι R c
  have hFb (s : ZMod (2 * m)) (p) : F (FreeAlgebra.ι R (.b s p)) =
      (x s p : ℤ) • FreeAlgebra.ι R (.b s p) + z s p := FreeAlgebra.lift_ι_apply _ _
  have hF0 (c : SlicedChord n m) (hc : ∀ s p, c ≠ .b s p) :
      F (FreeAlgebra.ι R c) = FreeAlgebra.ι R c := by
    cases c <;> simp_all [F]
  let ρ : SlicedChord n m → ℕ
    | .b s p => rank s p + 1
    | _ => 0
  have hF : F ∈ tame R SlicedChord.degree := by
    have h1 (c : SlicedChord n m) : F (FreeAlgebra.ι R c) ∈ homog R SlicedChord.degree c.degree ∧
        ∃ u : Rˣ, F (FreeAlgebra.ι R c) - (u : R) • FreeAlgebra.ι R c ∈ below R ρ (ρ c) := by
      by_cases hc : ∀ s p, c ≠ .b s p
      · rw [hF0 c hc]
        exact ⟨ι_mem_homog _ _, 1, by simp⟩
      push Not at hc
      obtain ⟨s, p, rfl⟩ := hc
      rw [hFb]
      refine ⟨add_mem (zsmul_mem (ι_mem_homog SlicedChord.degree (.b s p)) _) (hz' s p),
        Units.map (Int.castRingHom R) (x s p), ?_⟩
      have h2 : words R (β.short q s) (SlicedChord.b s) (rank s) (rank s p) ≤
          below R ρ (ρ (.b s p)) := by
        refine Algebra.adjoin_mono (Set.image_mono ?_)
        rintro _ (⟨⟨p, _ | _⟩, rfl⟩ | ⟨p', hp', rfl⟩)
        · exact Nat.succ_pos _
        · exact Nat.succ_pos _
        · exact Nat.succ_lt_succ hp'
      simpa [Int.cast_smul_eq_zsmul] using h2 (hz s p)
    exact mem_tame_of_triangular ρ (fun c => (h1 c).1) fun c => (h1 c).2
  obtain ⟨G, hG, hFG, hGF⟩ := exists_tame_inverse hF
  obtain ⟨hd, hc⟩ := h.isSemifree.change hF hG hFG hGF
  have hG0 (c : SlicedChord n m) (hc : ∀ s p, c ≠ .b s p) :
      G (FreeAlgebra.ι R c) = FreeAlgebra.ι R c := by
    have h1 := DFunLike.congr_fun hGF (FreeAlgebra.ι R c)
    rwa [AlgHom.mul_apply, hF0 c hc] at h1
  have hGa (s : ZMod (2 * m)) (p) : G (FreeAlgebra.ι R (.a s p)) = FreeAlgebra.ι R (.a s p) :=
    hG0 _ (by simp)
  have hGb (s : ZMod (2 * m)) (p) : G (FreeAlgebra.ι R (.b s p)) ∈ arc R s 1 := by
    induction hr : rank s p using Nat.strong_induction_on generalizing p with
    | _ r ih =>
      have h1 : words R (β.short q s) (SlicedChord.b s) (rank s) r ≤ (arc R s 1).comap G := by
        refine Algebra.adjoin_le ?_
        rintro _ ⟨_, ⟨c, rfl⟩ | ⟨p', hp', rfl⟩, rfl⟩
        · change G _ ∈ arc R s 1
          rw [Blocks.map_short hGa]
          exact words_le_arc s (rank s) 0 (ι_mem_words c)
        · exact ih _ hp' p' rfl
      have h2 := DFunLike.congr_fun hGF (FreeAlgebra.ι R (.b s p))
      rw [AlgHom.mul_apply, hFb, map_add, map_zsmul, AlgHom.one_apply, ← eq_sub_iff_add_eq] at h2
      have h3 := congrArg (fun y => (x s p : ℤ) • y) h2
      simp only [smul_smul, Int.units_coe_mul_self, one_smul] at h3
      rw [h3]
      exact zsmul_mem (sub_mem (words_le_arc (q := q) (β := β) s (rank s) (r + 1)
        (ι_mem_words_of_lt (by omega))) (h1 (hr ▸ hz s p))) _
  have hGm {s : ZMod (2 * m)} {k : ℕ} {y} (hy : y ∈ arc R s k) : G y ∈ arc R s k := by
    refine (Algebra.adjoin_le ?_ : arc R s k ≤ (arc R s k).comap G) hy
    rintro _ (⟨j, hj, p, rfl⟩ | ⟨j, hj, p, rfl⟩)
    · change G _ ∈ arc R s k
      rw [hGa]
      exact Algebra.subset_adjoin (.inl ⟨j, hj, p, rfl⟩)
    · exact arc_le (by omega) (hGb _ p)
  have hG' {k : ℕ} {y} (hy : y ∈ homog R SlicedChord.degree k) :
      G y ∈ homog R SlicedChord.degree k := map_mem_homog (tame_mem_homog hG) hy
  have hG0' {M : Matrix (Fin n) (Fin n) (FreeAlgebra R (SlicedChord n m))}
      (hM : MatHomog SlicedChord.degree 0 M) : M.map G = M := by
    ext i j
    exact map_eq_of_mem_homog hGa (hM i j)
  have flat {W ζ : ZMod (2 * m) → Matrix (Fin n) (Fin n) (FreeAlgebra R (SlicedChord n m))}
      (h3 : ∀ s, D.long q β l s (W s) (W (s + 1)) + (ζ s).map (signedDer SlicedChord.degree d) = 0)
      (hW : ∀ s, MatHomog SlicedChord.degree 0 (W s)) (s) :
      (D.straight τ).long q β l s (W s) (W (s + 1)) + ((ζ s).map G).map
        (signedDer SlicedChord.degree (conjugate SlicedChord.degree d F G)) = 0 := by
    have h4 : ((ζ s).map G).map
        (signedDer SlicedChord.degree (conjugate SlicedChord.degree d F G)) =
          ((ζ s).map (signedDer SlicedChord.degree d)).map G := by
      ext i j
      have h5 := DFunLike.congr_fun hFG (ζ s i j)
      rw [AlgHom.mul_apply, AlgHom.one_apply] at h5
      simp only [Matrix.map_apply]
      rw [signedDer_conjugate (tame_mem_homog hF) hGF, h5]
    have h5 := congrArg (fun M => M.map G) (h3 s)
    simp only [Matrix.map_add _ (map_add G), StepCounts.map_long hGa, hG0' (hW _)] at h5
    rw [h4]
    exact h5.trans (Matrix.map_zero G (map_zero G))
  refine ⟨_, fun s => (ξ s).map G, fun s => (η s).map G,
    { isSemifree := hd
      b_rest := fun s p hs => ?_
      b := fun s p g hs => ?_
      c := fun s i j => ?_
      e := fun s i j => ?_
      X_mem := h.X_mem
      Y_mem := h.Y_mem
      ξ_mem := fun s i j => hGm (h.ξ_mem s i j)
      η_mem := fun s i j => hGm (h.η_mem s i j)
      X_homog := h.X_homog
      Y_homog := h.Y_homog
      ξ_homog := fun s i j => hG' (h.ξ_homog s i j)
      η_homog := fun s i j => hG' (h.η_homog s i j)
      flat_X := flat h.flat_X h.X_homog
      flat_Y := flat h.flat_Y h.Y_homog
      turn_X := h.turn_X
      turn_Y := h.turn_Y }, hc⟩
  · rw [conjugate, hFb, hxz, hs, Option.elim_none, h.b_rest s p hs, map_sub, map_smul, hGa, hGa]
  · rw [conjugate, hFb, hxz, hs, Option.elim_some, Blocks.map_lift hGa]
  · rw [conjugate, hF0 _ (by simp), signedDer_ι, h.c, map_add,
      map_eq_of_mem_homog hGa (h.X_homog s i j), map_eq_of_mem_homog hGa (h.Y_homog s i j)]
  · have h4 (s : ZMod (2 * m)) : (longChords R s).map G = longChords R (n := n) s := by
      ext i j
      exact hG0 _ (by simp)
    have h5 : (D.long q β l s (longChords R s) (longChords R (s + 1))).map G =
        D.long q β l s (longChords R s) (longChords R (s + 1)) := by
      rw [StepCounts.map_long hGa, h4, h4]
    rw [conjugate, hF0 _ (by simp), signedDer_ι, h.e, map_add, map_add]
    exact congrArg (fun y => y + G (ξ s i j) + G (η s i j)) (congrFun₂ h5 i j)

end KnotContact.Thin
