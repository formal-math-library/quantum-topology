/-
The strips of a trivial thin knot where its strands are at rest.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Top.CoefficientUnits
import Canon.Lemmas.FurtherProofs.KnotContact.Windows.SecondDegree
import Canon.Lemmas.FurtherProofs.KnotContact.Windows.UnknotTests

/-!
# Strips at rest

Where the strands of a thin knot are at rest, a short chord at a wide slice bounds its two
neighbours, each some number of times.  If an integer `k` divides all these numbers for one pair of
strands, then modulo `k` the cords of the pair at different slices have nothing to do with each
other.  Small values of these cords give an augmentation as soon as the half turns over the resting
half vanish, and these are two linear conditions.  So there are many augmentations.  But a trivial
knot has at most one.

## Main result

* `KnotContact.Thin.HasFamilyWords.isUnit_of_dvd`: the numbers have no common divisor.
-/

noncomputable section

namespace KnotContact

open NgDGA Windows Braid

/-- The word `w` with the exponents `a` of `λ`, `μ` and `U`. -/
private abbrev term {X : Type*} (w : List X) (a : Fin 3 → ℤ) : FreeAlgebra Coefficient X :=
  (AddMonoidAlgebra.single (Finsupp.equivFunOnFinite.symm a) 1 : Coefficient) •
    (w.map (FreeAlgebra.ι Coefficient)).prod

/-- A map is the sum of its values on the words that do not go to zero. -/
private theorem map_eq_sum {X A F : Type*} [AddCommGroup A]
    [FunLike F (FreeAlgebra Coefficient X) A] [AddMonoidHomClass F (FreeAlgebra Coefficient X) A]
    (D : F) (P : Finset (List X × (Fin 3 → ℤ))) (u : FreeAlgebra Coefficient X)
    (h : ∀ w a, wordCount w a u ≠ 0 → (w, a) ∉ P → D (term w a) = 0) :
    D u = ∑ x ∈ P, wordCount x.1 x.2 u • D (term x.1 x.2) := by
  classical
  let v := u - ∑ x ∈ P, wordCount x.1 x.2 u • term x.1 x.2
  have h1 (w a) : wordCount w a v = if (w, a) ∈ P then 0 else wordCount w a u := by
    have h2 (x : List X × (Fin 3 → ℤ)) :
        wordCount w a (wordCount x.1 x.2 u • term x.1 x.2) =
          if (w, a) = x then wordCount w a u else 0 := by
      have h3 := wordCount_single_smul w x.1 a x.2 1
      rw [map_zsmul, h3]
      by_cases h4 : (w, a) = x
      · subst h4
        simp
      · rw [if_neg h4, if_neg (fun h5 => h4 (Prod.ext h5.1 h5.2)), smul_zero]
    rw [map_sub, map_sum]
    simp only [h2, Finset.sum_ite_eq]
    split_ifs <;> simp
  have h2 : v ∈ (D : FreeAlgebra Coefficient X →+ A).ker := mem_of_wordCount fun w a hw => by
    rw [h1] at hw
    split_ifs at hw with h3
    · exact absurd rfl hw
    · exact h w a hw h3
  have h3 : D v = 0 := h2
  rw [map_sub, sub_eq_zero, map_sum] at h3
  simpa only [map_zsmul] using h3

/-- Monomials are products of the three units. -/
private theorem single_eq (a : Fin 3 → ℤ) :
    (AddMonoidAlgebra.single (Finsupp.equivFunOnFinite.symm a) 1 : Coefficient) =
      ((∏ i, coefficientUnit i ^ a i : Coefficientˣ) : Coefficient) := by
  let F : Multiplicative (Fin 3 →₀ ℤ) →* Coefficientˣ :=
    (Units.map (AddMonoidAlgebra.of ℤ (Fin 3 →₀ ℤ))).comp toUnits.toMonoidHom
  have h1 : ∏ i, coefficientUnit i ^ a i =
      F (Multiplicative.ofAdd (∑ i, a i • Finsupp.single i 1)) := by
    rw [ofAdd_sum, map_prod]
    exact Finset.prod_congr rfl fun i _ => by rw [ofAdd_zsmul, map_zpow]; rfl
  have h2 : ∑ i, a i • Finsupp.single i (1 : ℤ) = Finsupp.equivFunOnFinite.symm a := by
    ext i
    simp [Finsupp.single_apply]
  rw [h1, h2]
  rfl

open scoped DualNumber

namespace Thin

section SmallMap

variable {n m : ℕ} {A : Type*} [CommRing A] [Algebra Coefficient A]

/-- The cords `p` go to small numbers, the other chords to zero. -/
private def smallMap (p : OffDiag (Fin n)) (t : ZMod (2 * m) → A) :
    FreeAlgebra Coefficient (SlicedChord n m) →ₐ[Coefficient] A[ε] :=
  open Classical in FreeAlgebra.lift Coefficient fun
    | .a s p' => if p' = p then t s • ε else 0
    | _ => 0

variable (p : OffDiag (Fin n)) (t : ZMod (2 * m) → A)

private theorem smallMap_ι {y : SlicedChord n m} (hy : ∀ s, y = .a s p → t s = 0) :
    smallMap p t (FreeAlgebra.ι Coefficient y) = 0 := by
  rcases y with ⟨s, p'⟩ | _ | _ | _
  · simp only [smallMap, FreeAlgebra.lift_ι_apply]
    split_ifs with h
    · rw [hy s (h ▸ rfl), zero_smul]
    · rfl
  all_goals simp [smallMap]

private theorem smallMap_of_mem_homog {k : ℕ} (hk : k ≠ 0)
    {x : FreeAlgebra Coefficient (SlicedChord n m)}
    (hx : x ∈ homog Coefficient SlicedChord.degree k) : smallMap p t x = 0 := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨w, hw, rfl⟩ := hx
    obtain ⟨y, hy, hy'⟩ : ∃ y ∈ w, SlicedChord.degree y ≠ 0 := by
      by_contra! hc
      exact hk (hw.symm.trans (List.sum_eq_zero (by simpa using hc)))
    rw [map_list_prod, List.map_map]
    refine List.prod_eq_zero (List.mem_map.2 ⟨y, hy, smallMap_ι p t fun s hs => ?_⟩)
    exact absurd rfl (hs ▸ hy')
  | zero => exact map_zero _
  | add a b _ _ ha hb => rw [map_add, ha, hb, add_zero]
  | smul r a _ ha => rw [map_smul, ha, smul_zero]

/-- The values are linear in the small numbers. -/
private theorem exists_linear (u : FreeAlgebra Coefficient (SlicedChord n m)) :
    ∃ (c : A) (l : (ZMod (2 * m) → A) →ₗ[A] A), ∀ t,
      smallMap p t u = algebraMap A A[ε] c + l t • ε := by
  induction u using FreeAlgebra.induction with
  | grade0 r => exact ⟨algebraMap _ _ r, 0, fun t => by
      rw [AlgHom.commutes, LinearMap.zero_apply, zero_smul, add_zero]
      rfl⟩
  | grade1 x =>
    rcases x with ⟨s, p'⟩ | ⟨s, p'⟩ | ⟨s, i, j⟩ | ⟨s, i, j⟩
    · by_cases h : p' = p
      · exact ⟨0, LinearMap.proj s, fun t => by simp [smallMap, h]⟩
      · exact ⟨0, 0, fun t => by simp [smallMap, h]⟩
    all_goals exact ⟨0, 0, fun t => by simp [smallMap]⟩
  | mul a b ha hb =>
    obtain ⟨c, l, h⟩ := ha
    obtain ⟨c', l', h'⟩ := hb
    refine ⟨c * c', c • l' + c' • l, fun t => ?_⟩
    rw [map_mul, h, h', map_mul]
    simp only [LinearMap.add_apply, LinearMap.smul_apply, Algebra.smul_def, map_add, map_mul,
      Algebra.algebraMap_self, RingHom.id_apply]
    linear_combination algebraMap A A[ε] (l t) * algebraMap A A[ε] (l' t) *
      DualNumber.eps_mul_eps (R := A)
  | add a b ha hb =>
    obtain ⟨c, l, h⟩ := ha
    obtain ⟨c', l', h'⟩ := hb
    refine ⟨c + c', l + l', fun t => ?_⟩
    rw [map_add, h, h', map_add, LinearMap.add_apply, add_smul]
    abel

end SmallMap

section Family

variable {n M q : ℕ} {A : Type*} [CommRing A] [Algebra Coefficient A]
  {flat : Blocks n → SlicedChord n (M * q) → FreeAlgebra Coefficient (SlicedChord n (M * q))}
  {half : Blocks n → ℤˣ → SlicedChord n (M * q) → FreeAlgebra Coefficient (SlicedChord n (M * q))}
  {β : Blocks n} {p : OffDiag (Fin n)} {t : ZMod (2 * (M * q)) → A}

private theorem smallMap_beside
    (ht : ∀ s, t s ≠ 0 → β.letter q s = none ∧ β.letter q (s - 1) = none)
    {s : ZMod (2 * (M * q))} {g} (hs : β.letter q s = some g) {p' : OffDiag (Fin n)}
    {y : SlicedChord n (M * q)} (hy : y ∈ β.beside q s p') :
    smallMap p t (FreeAlgebra.ι Coefficient y) = 0 := by
  refine smallMap_ι p t fun r hr => ?_
  by_contra h
  have h1 := ht r h
  subst hr
  rcases hy with hy | hy | hy
  · cases hy
    simp [hs] at h1
  · cases hy
  · cases hy
    simp [hs] at h1

/-- Flat discs of a short chord go to zero. -/
private theorem smallMap_flat (h : HasFamilyWords flat half) (hβ : β.IsClosed M)
    (ht : ∀ s, t s ≠ 0 → β.letter q s = none ∧ β.letter q (s - 1) = none)
    {k : ℤ} (hk : (k : A) = 0) (hdvd : ∀ s v, β.letter q s = none →
      k ∣ wordCount [β.short q s (p, v)] (β.flatClass (.b s p) [β.short q s (p, v)])
        (flat β (.b s p))) (s : ZMod (2 * (M * q))) (p' : OffDiag (Fin n)) :
    smallMap p t (flat β (.b s p')) = 0 := by
  classical
  obtain ⟨length, hw⟩ := h.flat_word β hβ
  have hd (c : Coefficient) {w : List (SlicedChord n (M * q))} (y) (hy : y ∈ w)
      (hy' : smallMap p t (FreeAlgebra.ι Coefficient y) = 0) :
      smallMap p t (c • (w.map (FreeAlgebra.ι Coefficient)).prod) = 0 := by
    rw [map_smul, map_list_prod, List.map_map,
      List.prod_eq_zero (List.mem_map.2 ⟨y, hy, hy'⟩), smul_zero]
  let P := Finset.univ.image fun v =>
    ([β.short q s (p', v)], β.flatClass (.b s p') [β.short q s (p', v)])
  refine (map_eq_sum (smallMap p t) P _ fun w a hwa hP => ?_).trans
    (Finset.sum_eq_zero fun x hx => ?_)
  · obtain ⟨h1, rfl, -⟩ := hw _ w a hwa
    cases h1 with
    | refl => exact hd _ _ (List.mem_singleton_self _) (smallMap_ι p t fun _ h => by cases h)
    | short mem =>
      rcases mem with rfl | rfl | hy
      · exact absurd (Finset.mem_image.2 ⟨false, Finset.mem_univ _, rfl⟩) hP
      · exact hd _ _ (List.mem_singleton_self _) (smallMap_ι p t fun _ h => by cases h)
      · cases hy
        exact absurd (Finset.mem_image.2 ⟨true, Finset.mem_univ _, rfl⟩) hP
    | split letter _ _ two_le mem =>
      obtain ⟨y, hy⟩ := List.exists_mem_of_length_pos (by omega : 0 < w.length)
      obtain ⟨p'', -, h2⟩ := mem y hy
      exact hd _ _ hy (smallMap_beside ht letter h2)
  · obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hx
    have hv : β.short q s (p', v) ∈ β.beside q s p' := by
      cases v
      · exact Or.inl rfl
      · exact Or.inr (Or.inr rfl)
    rcases hs : β.letter q s with _ | g
    · by_cases hp : p' = p
      · subst hp
        obtain ⟨c, hc⟩ := hdvd s v hs
        rw [hc, ← Int.cast_smul_eq_zsmul A, Int.cast_mul, hk, zero_mul, zero_smul]
      · refine (congrArg _ (hd _ _ (List.mem_singleton_self _)
          (smallMap_ι p t fun r hr => ?_))).trans (smul_zero _)
        cases v
        · cases hr
          exact absurd rfl hp
        · have : pairMap (β.renumber q s) p' = p' := by simp [Blocks.renumber, hs, pairMap]
          rw [Blocks.short, this] at hr
          cases hr
          exact absurd rfl hp
    · exact (congrArg _ (hd _ _ (List.mem_singleton_self _) (smallMap_beside ht hs hv))).trans
        (smul_zero _)

private theorem flat_eq_zero (h : HasFamilyWords flat half) (hβ : β.IsClosed M)
    {x : SlicedChord n (M * q)} (hx : (∃ s p, x = .a s p) ∨ ∃ s i j, x = .c s i j) :
    flat β x = 0 := by
  obtain ⟨length, hw⟩ := h.flat_word β hβ
  refine ext_wordCount fun w a => ?_
  rw [map_zero]
  by_contra h0
  obtain ⟨h1, -, h2⟩ := hw _ w a h0
  rcases hx with ⟨s, p, rfl⟩ | ⟨s, i, j, rfl⟩ <;> cases h1 <;> simp [SlicedChord.degree] at h2

private theorem half_eq_zero (h : HasFamilyWords flat half) (hβ : β.IsClosed M) (σ : ℤˣ)
    {x : SlicedChord n (M * q)} (hx : ¬ x.IsLong) : half β σ x = 0 := by
  refine ext_wordCount fun w a => ?_
  rw [map_zero]
  by_contra h0
  exact hx (h.half_word β hβ σ x w a h0).1

/-- Half turns go to zero at a slice if they do so at the next one. -/
private theorem smallMap_half_of_succ (h : HasFamilyWords flat half) (hn : 2 ≤ n)
    (hβ : β.IsClosed M)
    (hd : IsSemifree SlicedChord.degree fun x => flat β x + half β 1 x + half β (-1) x)
    (ht : ∀ s, t s ≠ 0 → β.letter q s = none ∧ β.letter q (s - 1) = none)
    (hb : ∀ s p', smallMap p t (flat β (.b s p')) = 0) (σ : ℤˣ) (s : ZMod (2 * (M * q)))
    (hlong : ∀ i j, IsUnit (wordCount [β.long q s i j false]
      (β.flatClass (.e s i j) [β.long q s i j false]) (flat β (.e s i j))))
    (hs : ∀ i j, smallMap p t (half β σ (.c (s + 1) i j)) = 0) (i j : Fin n) :
    smallMap p t (half β σ (.c s i j)) = 0 := by
  classical
  obtain ⟨g, hg⟩ := h.turns β hβ
  obtain ⟨length, hw⟩ := h.flat_word β hβ
  have hn' (k : ℕ) (hk : 0 < k) (hk' : k < 4) : (k : ZMod (2 * n)) ≠ 0 := fun h0 => by
    rw [ZMod.natCast_eq_zero_iff] at h0
    exact absurd (Nat.le_of_dvd hk h0) (by omega)
  have h1 := hd.signedDer_add_signedDer_eq_zero (t := (1 : ZMod (2 * n))) (by simpa using hn' 1)
    (by simpa [one_add_one_eq_two] using hn' 2)
    (by have := hn' 3 (by omega) (by omega); push_cast at this; convert this using 1; ring)
    (fun x => (hg x).1)
    (fun σ x => by simpa using (hg x).2 σ) σ (.e s i j)
  have h2 (u) : smallMap p t (signedDer SlicedChord.degree (flat β) u) = 0 := by
    induction u using FreeAlgebra.induction with
    | grade0 r => simp
    | grade1 x =>
      rw [signedDer_ι]
      rcases x with ⟨s, p'⟩ | ⟨s, p'⟩ | ⟨s, i, j⟩ | ⟨s, i, j⟩
      · rw [flat_eq_zero h hβ (.inl ⟨_, _, rfl⟩), map_zero]
      · exact hb s p'
      · rw [flat_eq_zero h hβ (.inr ⟨_, _, _, rfl⟩), map_zero]
      · refine mem_of_wordCount (S := AddMonoidHom.ker (smallMap p t :
          FreeAlgebra Coefficient (SlicedChord n (M * q)) →+ A[ε])) fun w a hwa => ?_
        have h3 := (hw _ w a hwa).2.2
        exact (map_smul (smallMap p t) _ _).trans ((congrArg _ (smallMap_of_mem_homog p t
          (k := 1) one_ne_zero (Submodule.subset_span
            ⟨w, by simpa [SlicedChord.degree] using h3, rfl⟩))).trans (smul_zero _))
    | mul a b ha hb => simp [signedDer_mul, ha, hb]
    | add a b ha hb => simp [ha, hb]
  have h3 := congrArg (smallMap p t) h1
  rw [map_add, h2, add_zero, map_zero] at h3
  let D : FreeAlgebra Coefficient (SlicedChord n (M * q)) →+ A[ε] :=
    (smallMap p t : _ →+ A[ε]).comp (signedDer SlicedChord.degree (half β σ) :
      _ →+ FreeAlgebra Coefficient (SlicedChord n (M * q)))
  have hshort (r : ZMod (2 * (M * q))) (p') (y) (hy : y ∈ β.beside q r p') : ¬ y.IsLong := by
    rcases hy with hy | hy | hy <;> cases hy <;> exact id
  have hD (c : Coefficient) (u) : D (c • u) = c • smallMap p t
      (signedDer SlicedChord.degree (half β σ) u) := by
    change smallMap p t (signedDer SlicedChord.degree (half β σ) (c • u)) = _
    rw [map_smul, map_smul]
  have h4 := map_eq_sum D {([β.long q s i j false],
    β.flatClass (.e s i j) [β.long q s i j false])} (flat β (.e s i j)) fun w a hwa hP => ?_
  · rw [Finset.sum_singleton, hD, List.map_singleton, List.prod_singleton, signedDer_ι,
      single_eq] at h4
    exact (Units.isUnit _).smul_eq_zero.1 ((hlong i j).smul_eq_zero.1 (h4.symm.trans h3))
  · obtain ⟨h5, rfl, h6⟩ := hw _ w a hwa
    rw [hD]
    refine (congrArg _ ?_).trans (smul_zero _)
    cases h5 with
    | refl => simp [SlicedChord.degree] at h6
    | long mem =>
      rcases mem with rfl | rfl | hy
      · exact absurd (Finset.mem_singleton_self _) hP
      · simp [SlicedChord.degree] at h6
      · cases hy
        rw [List.map_singleton, List.prod_singleton, signedDer_ι, hs]
    | finish letter mem _ =>
      simp [signedDer_mul, half_eq_zero h hβ σ (hshort _ _ _ mem), smallMap_beside ht letter mem]
    | start letter _ mem =>
      simp [signedDer_mul, half_eq_zero h hβ σ (hshort _ _ _ mem), smallMap_beside ht letter mem]

/-- Half turns over the resting half go to zero if those with the cords `p` do so. -/
private theorem smallMap_rest (h : HasFamilyWords flat half) (hβ : β.IsClosed M)
    (hμ : algebraMap Coefficient A (coefficientUnit 1) = -1)
    (hU : algebraMap Coefficient A (coefficientUnit 2) = 1) {σ : ℤˣ}
    (hN : ∀ i, wordCount [] (turnClass σ 1) (half β σ (.c (restSlice (M * q) σ) i i)) =
      wordCount [] (turnClass σ (-1)) (half β σ (.c (restSlice (M * q) σ) i i)))
    (hp : smallMap p t (half β σ (.c (restSlice (M * q) σ) p.1.1 p.1.2)) = 0) (i j : Fin n) :
    smallMap p t (half β σ (.c (restSlice (M * q) σ) i j)) = 0 := by
  classical
  by_cases hij : i = j
  · subst hij
    have hne : (([] : List (SlicedChord n (M * q))), turnClass σ 1) ≠ ([], turnClass σ (-1)) :=
      fun h0 => by simpa [turnClass] using congrFun (congrArg Prod.snd h0) 1
    have h1 := map_eq_sum (smallMap p t) {([], turnClass σ 1), ([], turnClass σ (-1))}
      (half β σ (.c (restSlice (M * q) σ) i i)) fun w a hwa hP => by
        obtain ⟨δ, rfl, ⟨-, rfl⟩ | ⟨s, p', hp', -⟩⟩ := h.rest_word β hβ σ i i w a hwa
        · rcases Int.units_eq_one_or δ with rfl | rfl <;> simp at hP
        · exact absurd (congrArg Prod.fst hp' |>.trans (congrArg Prod.snd hp').symm) p'.2
    have h2 (a : Fin 3 → ℤ) (ha : a 0 = 0) : smallMap p t (term [] a) =
        algebraMap A A[ε] ((-1 : Aˣ) ^ a 1 : Aˣ) := by
      let F := Units.map (algebraMap Coefficient A).toMonoidHom
      have hF1 : F (coefficientUnit 1) = -1 := Units.ext hμ
      have hF2 : F (coefficientUnit 2) = 1 := Units.ext hU
      have h3 : F (∏ i, coefficientUnit i ^ a i) = (-1) ^ a 1 := by
        simp [Fin.prod_univ_three, ha, hF1, hF2]
      rw [← h3, term, List.map_nil, List.prod_nil, map_smul, map_one, single_eq,
        ← Algebra.algebraMap_eq_smul_one]
      rfl
    refine h1.trans ?_
    rw [Finset.sum_pair hne, hN, ← smul_add]
    change _ • (smallMap p t (term [] _) + smallMap p t (term [] _)) = 0
    rw [h2 _ rfl, h2 _ rfl]
    simp [turnClass]
  · by_cases hij' : (i, j) = p.1
    · rw [← hij'] at hp
      exact hp
    · refine (map_eq_sum (smallMap p t) ∅ _ fun w a hwa _ => ?_).trans
        Finset.sum_empty
      obtain ⟨δ, rfl, ⟨h1, -⟩ | ⟨s, p', hp', rfl, -⟩⟩ := h.rest_word β hβ σ i j w a hwa
      · exact absurd h1 hij
      · have h1 := smallMap_ι p t (y := .a s p') fun r hr => by
          cases hr
          exact absurd hp'.symm hij'
        exact (map_smul (smallMap p t) _ _).trans (by simp [h1])

/-- Small maps are augmentations under two linear conditions. -/
private theorem isAugmentation_smallMap (h : HasFamilyWords flat half) (hβ : β.IsClosed M)
    (hm : M * q ≠ 0)
    (hd : IsSemifree SlicedChord.degree fun x => flat β x + half β 1 x + half β (-1) x)
    (hlong : ∀ s i j, IsUnit (wordCount [β.long q s i j false]
      (β.flatClass (.e s i j) [β.long q s i j false]) (flat β (.e s i j))))
    (hN : ∀ σ i, wordCount [] (turnClass σ 1) (half β σ (.c (restSlice (M * q) σ) i i)) =
      wordCount [] (turnClass σ (-1)) (half β σ (.c (restSlice (M * q) σ) i i)))
    (hμ : algebraMap Coefficient A (coefficientUnit 1) = -1)
    (hU : algebraMap Coefficient A (coefficientUnit 2) = 1)
    (ht : ∀ s, t s ≠ 0 → β.letter q s = none ∧ β.letter q (s - 1) = none)
    {k : ℤ} (hk : (k : A) = 0) (hdvd : ∀ s v, β.letter q s = none →
      k ∣ wordCount [β.short q s (p, v)] (β.flatClass (.b s p) [β.short q s (p, v)])
        (flat β (.b s p)))
    (hp : ∀ σ, smallMap p t (half β σ (.c (restSlice (M * q) σ) p.1.1 p.1.2)) = 0) :
    IsAugmentation SlicedChord.degree (fun x => flat β x + half β 1 x + half β (-1) x)
      (smallMap p t) := by
  have hn : 2 ≤ n := by
    have := p.1.1.isLt
    have := p.1.2.isLt
    have := Fin.val_ne_iff.2 p.2
    omega
  have hb := smallMap_flat h hβ ht hk hdvd
  have hc (σ : ℤˣ) (s : ZMod (2 * (M * q))) (i j) : smallMap p t (half β σ (.c s i j)) = 0 := by
    have h1 (l : ℕ) : ∀ i j,
        smallMap p t (half β σ (.c (restSlice (M * q) σ - l) i j)) = 0 := by
      induction l with
      | zero => simpa using smallMap_rest h hβ hμ hU (hN σ) (hp σ)
      | succ l ih =>
        refine smallMap_half_of_succ h hn hβ hd ht hb σ _ (hlong _) ?_
        rwa [show restSlice (M * q) σ - ((l + 1 : ℕ) : ZMod (2 * (M * q))) + 1 =
          restSlice (M * q) σ - l by push_cast; ring]
    have : NeZero (2 * (M * q)) := ⟨by omega⟩
    simpa using h1 (restSlice (M * q) σ - s).val i j
  refine ⟨fun x hx => smallMap_ι p t fun s hs => absurd (hs ▸ rfl) hx, fun x => ?_⟩
  rcases x with ⟨s, p'⟩ | ⟨s, p'⟩ | ⟨s, i, j⟩ | ⟨s, i, j⟩
  · rw [hd.eq_zero _ rfl, map_zero]
  · have h1 (σ) : half β σ (.b s p') = 0 := half_eq_zero h hβ σ id
    simp [hb, h1]
  · simp [hc, flat_eq_zero h hβ]
  · exact smallMap_of_mem_homog p t one_ne_zero (hd.mem_homog (.e s i j))

/-- **The numbers of strips at rest have no common divisor** if the knot is trivial: its algebra is
then stable tame isomorphic to one without generators of degree zero. -/
theorem HasFamilyWords.isUnit_of_dvd (h : HasFamilyWords flat half) (hβ : β.IsClosed M)
    (hm : 4 ≤ M * q)
    (hd : IsSemifree SlicedChord.degree fun x => flat β x + half β 1 x + half β (-1) x)
    (hlong : ∀ s i j, IsUnit (wordCount [β.long q s i j false]
      (β.flatClass (.e s i j) [β.long q s i j false]) (flat β (.e s i j))))
    (hN : ∀ σ i, wordCount [] (turnClass σ 1) (half β σ (.c (restSlice (M * q) σ) i i)) =
      wordCount [] (turnClass σ (-1)) (half β σ (.c (restSlice (M * q) σ) i i)))
    {Z : Type*} {deg : Z → ℕ} {d₀ : Z → FreeAlgebra Coefficient Z} (hd₀ : IsSemifree deg d₀)
    (hdeg : ∀ z, deg z ≠ 0) (hZ : IsStableTameIsomorphic SlicedChord.degree
      (fun x => flat β x + half β 1 x + half β (-1) x) deg d₀) {k : ℤ}
    (hdvd : ∀ s v, β.letter q s = none →
      k ∣ wordCount [β.short q s (p, v)] (β.flatClass (.b s p) [β.short q s (p, v)])
        (flat β (.b s p))) : IsUnit k := by
  by_contra hk
  let A := ZMod k.natAbs
  have : Nontrivial A := ZMod.nontrivial_iff.2 fun h1 => hk (Int.isUnit_iff_natAbs_eq.2 h1)
  obtain ⟨f, hf⟩ := exists_ringHom_coefficientUnit (S := A) ![1, -1, 1]
  let := f.toAlgebra
  have hμ : algebraMap Coefficient A (coefficientUnit 1) = -1 := hf 1
  have hU : algebraMap Coefficient A (coefficientUnit 2) = 1 := hf 2
  have hk0 : (k : A) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 (Int.natAbs_dvd.2 dvd_rfl)
  have hr (i : Fin 3) (l : ℕ) (hl : l ≤ 1) :
      β.letter q ((M * q + i + l : ℕ) : ZMod (2 * (M * q))) = none := by
    have hq : 0 < q := Nat.pos_of_ne_zero (by rintro rfl; omega)
    rw [Blocks.letter, ZMod.val_natCast_of_lt (by omega), List.getD_eq_default]
    rw [hβ.length_eq, Nat.le_div_iff_mul_le hq]
    omega
  let r (i : Fin 3) : ZMod (2 * (M * q)) := (M * q + i + 1 : ℕ)
  have hinj : Function.Injective r := fun i j hij => by
    have h1 := congrArg ZMod.val hij
    rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at h1
    omega
  let T : (Fin 3 → A) →ₗ[A] ZMod (2 * (M * q)) → A :=
    ∑ i, LinearMap.single A (fun _ => A) (r i) ∘ₗ LinearMap.proj i
  have hT (v : Fin 3 → A) (j) : T v (r j) = v j := by
    simp [T, Pi.single_apply, hinj.eq_iff]
  have hT' (v : Fin 3 → A) (s) (hs : T v s ≠ 0) :
      β.letter q s = none ∧ β.letter q (s - 1) = none := by
    obtain ⟨i, rfl⟩ : ∃ i, s = r i := by
      by_contra! h1
      exact hs (by simp [T, h1])
    refine ⟨hr i 1 le_rfl, ?_⟩
    have h1 := hr i 0 zero_le_one
    simpa [r] using h1
  choose c l hl using fun σ : ℤˣ =>
    exists_linear (A := A) p (half β σ (.c (restSlice (M * q) σ) p.1.1 p.1.2))
  have h0 (σ : ℤˣ) :
      smallMap (A := A) p 0 (half β σ (.c (restSlice (M * q) σ) p.1.1 p.1.2)) = 0 := by
    refine (map_eq_sum (smallMap p 0) ∅ _ fun w a hwa _ => ?_).trans Finset.sum_empty
    obtain ⟨δ, rfl, ⟨h1, -⟩ | ⟨s, p', hp', rfl, -⟩⟩ := h.rest_word β hβ σ _ _ w a hwa
    · exact absurd h1 p.2
    · have h1 := smallMap_ι (A := A) p 0 (y := .a s p') fun _ _ => rfl
      exact (map_smul (smallMap p 0) _ _).trans (by simp [h1])
  obtain ⟨v, hv, hv'⟩ : ∃ v : Fin 3 → A, v ≠ 0 ∧ ∀ σ, l σ (T v) = 0 := by
    let L : (Fin 3 → A) →ₗ[A] ℤˣ → A := LinearMap.pi fun σ => l σ ∘ₗ T
    by_contra! h1
    refine absurd (card_le_of_injective A L ((injective_iff_map_eq_zero L).2 fun v hv => ?_))
      (by simp)
    by_contra h2
    obtain ⟨σ, hσ⟩ := h1 v h2
    exact hσ (congrFun hv σ)
  have haug {t : ZMod (2 * (M * q)) → A} (ht) := isAugmentation_smallMap (p := p) (t := t) h hβ
    (by omega) hd hlong hN hμ hU ht hk0 hdvd
  have h1 := (haug (fun s hs => absurd rfl hs) h0).eq (haug (hT' v) fun σ => ?_) hd hd₀ hZ hdeg
  · refine hv (funext fun i => ?_)
    have h2 := DFunLike.congr_fun h1 (FreeAlgebra.ι Coefficient (.a (r i) p))
    simpa [smallMap, hT] using congrArg TrivSqZeroExt.snd h2.symm
  · have h2 := hl σ 0
    rw [h0, map_zero, zero_smul, add_zero] at h2
    rw [hl, ← h2, hv', zero_smul, add_zero]

end Family

end Thin

end KnotContact
